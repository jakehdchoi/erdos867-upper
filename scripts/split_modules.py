#!/usr/bin/env python3
"""Split the single-file proof Erdos867Upper13.lean into Lean modules.

The split is mechanical: every declaration is copied verbatim, apart from
dropping `private` (declarations are now referenced across modules), the
small Lean v4.36.0 port in `port` below, and replacing the formal-conjectures
import with the local copy of the definition in `Erdos867Upper/Defs.lean`.  Generated certificate blocks are distributed
over several modules so that no file exceeds 10,000 lines and each Lean
process checks only a part of the kernel computations.

Usage: split_modules.py <Erdos867Upper13.lean of commit 4420f2c> <output project root>
"""
import pathlib
import re
import sys

# Changes needed to build the Lean v4.33.1 file of commit 4420f2c with Lean
# v4.36.0 and the module system.
SORT_HELPERS = """/-- Insertion into a list sorted by `≤`; the same recursion as `List.orderedInsert`,
restated here so that the kernel can unfold it from importing modules. -/
def insertLe (a : ℤ) : List ℤ → List ℤ
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: insertLe a l

/-- Insertion sort by `≤`; the same recursion as `List.insertionSort`. -/
def sortLe : List ℤ → List ℤ
  | [] => []
  | b :: l => insertLe b (sortLe l)

theorem insertLe_eq (a : ℤ) (l : List ℤ) : insertLe a l = l.orderedInsert (· ≤ ·) a := by
  induction l with
  | nil => simp only [insertLe, List.orderedInsert_nil]
  | cons b l ih => simp only [insertLe, List.orderedInsert_cons, ih]

theorem sortLe_eq (l : List ℤ) : sortLe l = l.insertionSort (· ≤ ·) := by
  induction l with
  | nil => simp only [sortLe, List.insertionSort_nil]
  | cons b l ih => simp only [sortLe, List.insertionSort_cons, ih, insertLe_eq]

theorem mem_sortLe {z : ℤ} {l : List ℤ} : z ∈ sortLe l ↔ z ∈ l := by
  rw [sortLe_eq]; exact List.mem_insertionSort _

"""


def port(text):
    def sub(old, new, count):
        assert text.count(old) == count, old
        return text.replace(old, new)
    # `Nat.strong_induction_on` names its alternative `ind`.
    text = sub("  | h n ih =>", "  | ind n ih =>", 1)
    text = sub("    | h i ih =>", "    | ind i ih =>", 1)
    # Under the module system `List.insertionSort` has no exposed body, so the
    # kernel cannot evaluate it from an importing module; use a local copy of
    # the same recursion, proved equal to it.
    text = sub("def Rule.clause (r : Rule) : List ℤ := (r.raw).insertionSort (· ≤ ·)",
               SORT_HELPERS + "def Rule.clause (r : Rule) : List ℤ := sortLe r.raw", 1)
    text = sub("(List.mem_insertionSort _).mpr hz", "mem_sortLe.mpr hz", 1)
    return text


STEP_CHUNK = 100   # `step` lemmas per module
RULE_CHUNK = 20    # rule-block lemmas per module

src = port(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")).split("\n")
root = pathlib.Path(sys.argv[2])
pkg = root / "Erdos867Upper"


def find(pattern, start=0):
    rx = re.compile(pattern)
    for i in range(start, len(src)):
        if rx.search(src[i]):
            return i
    raise SystemExit(f"pattern not found: {pattern}")


def clean(lines):
    out = []
    for line in lines:
        if line.startswith("private "):
            line = line[len("private "):]
        out.append(line)
    while out and out[0].strip() == "":
        out.pop(0)
    while out and out[-1].strip() == "":
        out.pop()
    return out


def write(name, imports, body, namespace, opens=(), doc=None):
    path = root / (name.replace(".", "/") + ".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    text = ["module", ""]
    text += [f"public import {m}" for m in imports]
    text.append("")
    if doc:
        text += doc + [""]
    text += ["@[expose] public section", ""]
    text += [f"open {o}" for o in ("Finset",) + tuple(o for o in opens if o != "Finset")]
    text += [f"namespace {namespace}", ""]
    text += body
    text += ["", f"end {namespace}", ""]
    path.write_text("\n".join(text), encoding="utf-8")
    modules.append(name)


modules = []
P = "Erdos867Upper"

# Layer: lines after `namespace LTS.U867` up to the first `end LTS.U867`.
ns0 = find(r"^namespace LTS\.U867$")
end0 = find(r"^end LTS\.U867$", ns0)
layer_doc = [src[find(r"^/-! Counting members")]]
write(f"{P}.Layer", ["Mathlib", f"{P}.Defs"], clean(src[ns0 + 1:end0]),
      "LTS.U867", ["Finset"], layer_doc)

# Rules: second U867 block.
ns1 = find(r"^namespace LTS\.U867$", end0 + 1)
end1 = find(r"^end LTS\.U867$", ns1)
rules = clean(src[ns1 + 1:end1])

# rules_ok sits at the start of each parity's model block; move the single
# copy (parity 0) to the end of the rules module.
rok = find(r"^private theorem rules_ok")
rok_end = find(r"^private def r0_0 ", rok)
rules += [""] + clean(src[rok:rok_end])
write(f"{P}.Rules", [f"{P}.Layer"], rules, "LTS.U867", ["Finset"])

# Checker.
cdoc = find(r"^/-! A sound bit-set checker")
cns = find(r"^namespace LTS\.Cert867$", cdoc)
cend = find(r"^end LTS\.Cert867$", cns)
write(f"{P}.Checker", ["Mathlib"], clean(src[cns + 1:cend]), "LTS.Cert867",
      doc=clean(src[cdoc:cns]))

model_modules = []
for p in (0, 1):
    g = find(rf"^def guess{p} ")
    v0 = find(rf"^private theorem valid{p}_0 ", g)
    s0 = find(rf"^private theorem step{p}_0 ", v0)
    rf_ = find(rf"^theorem refute{p} ", s0) - 1   # the set_option line
    assert src[rf_].startswith("set_option maxRecDepth")
    ce = find(r"^end LTS\.Cert867$", rf_)
    base = f"{P}.Cert{p}"
    write(f"{base}.Data", [f"{P}.Checker"], clean(src[g:v0]), "LTS.Cert867")
    write(f"{base}.Base", [f"{base}.Data"], clean(src[v0:s0]), "LTS.Cert867")
    steps = [l for l in src[s0:rf_] if l.strip()]
    assert all(l.startswith(f"private theorem step{p}_") for l in steps)
    step_mods = []
    for k in range(0, len(steps), STEP_CHUNK):
        name = f"{base}.Step{k // STEP_CHUNK}"
        write(name, [f"{base}.Data"], clean(steps[k:k + STEP_CHUNK]), "LTS.Cert867")
        step_mods.append(name)
    write(f"{base}.Refute", [f"{base}.Base"] + step_mods, clean(src[rf_:ce]),
          "LTS.Cert867")

    r0 = find(rf"^private def r{p}_0 ", ce)
    m = find(rf"^theorem model{p} ", r0)
    me = find(r"^end LTS\.U867$", m)
    pairs, cur = [], []
    for line in src[r0:m]:
        cur.append(line)
        if line.startswith(f"private theorem v{p}_"):
            pairs.append(cur)
            cur = []
    assert not "".join(cur).strip()
    blk_mods = []
    for k in range(0, len(pairs), RULE_CHUNK):
        name = f"{P}.Model{p}.Blocks{k // RULE_CHUNK}"
        body = [l for pr in pairs[k:k + RULE_CHUNK] for l in pr]
        write(name, [f"{P}.Rules", f"{base}.Data"], clean(body), "LTS.U867",
              ["LTS.Cert867"])
        blk_mods.append(name)
    write(f"{P}.Model{p}", blk_mods, clean(src[m:me]), "LTS.U867",
          ["LTS.Cert867"])
    model_modules += [f"{P}.Model{p}", f"{base}.Refute"]

# Main results.
ns_last = max(i for i, l in enumerate(src) if l == "namespace LTS.U867")
end_last = find(r"^end LTS\.U867$", ns_last)
top_doc = clean(src[find(r"^/-!$"):find(r"^-/$") + 1])
write(f"{P}.Main", model_modules, clean(src[ns_last + 1:end_last]), "LTS.U867",
      doc=top_doc)

for path in sorted(root.rglob("*.lean")):
    if ".lake" in path.parts:
        continue
    n = path.read_text(encoding="utf-8").count("\n")
    if n > 10000:
        raise SystemExit(f"{path}: {n} lines")
print("\n".join(modules))
