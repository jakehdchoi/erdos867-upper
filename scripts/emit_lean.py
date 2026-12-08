#!/usr/bin/env python3
"""Lean 파일 조립: 수학·규칙(partA/B) + 검사기(Codex 복사, 상수 확장) + 두 홀짝의 데이터와 증명.

사용: python emit_lean.py CODEX_LEAN OUT.lean
입력: ../certs/lean13_par{0,1}.trim.json  (gen_cert.py → trim_cert.py)
"""
import json
import sys

LEAN = "../lean/"
CHUNK_BASE = 32     # 규칙/절 묶음 크기 (initAt 의 32 와 같아야 함)
CHUNK_PACK = 16     # packedAt 묶음 크기
STEP = 8            # RUP 검사 블록 크기
M = 65536           # 압축 변수 범위, 절 번호 필드
DBASE = 1 << 40     # 힌트 자릿수 밑
TZ = 16384          # 마스크 뒤쪽 0 개수 필드


def checker_text(codex_path):
    L = open(codex_path).read().split("\n")
    t = "\n".join(L[499:682])  # 500..682
    t = t.replace("namespace OMA.SharedCert867", "namespace LTS.Cert867").replace("end OMA.SharedCert867", "end LTS.Cert867")
    reps = [
        ("  let a := (offsets >>> (16*i)) % 65536\n  let b := (offsets >>> (16*(i+1))) % 65536",
         "  let a := (offsets >>> (24*i)) % 16777216\n  let b := (offsets >>> (24*(i+1))) % 16777216"),
        ("  if g<256 ∧ back g=n then g else 256+n", "  if g<65536 ∧ back g=n then g else 65536+n"),
        ("def expand (back:ℕ→ℕ) (n:ℕ) := if n<256 then back n else n-256",
         "def expand (back:ℕ→ℕ) (n:ℕ) := if n<65536 then back n else n-65536"),
        ("def decode (a:ℕ) := (a/512) <<< (a%512)", "def decode (a:ℕ) := (a/16384) <<< (a%16384)"),
        ("  let ids:=digits 2097152 256 r.2\n  ids.all (fun j => j%4096-1<n+i) && propFast (decode r.1)\n    (ids.map (fun j => (getMask S n R (j%4096-1),j/4096)))",
         "  let ids:=digits 1099511627776 1024 r.2\n  ids.all (fun j => j%65536-1<n+i) && propFast (decode r.1)\n    (ids.map (fun j => (getMask S n R (j%65536-1),j/65536)))"),
        ("      have small : j%4096-1<n+i :=", "      have small : j%65536-1<n+i :="),
        ("/-- The low nine bits encode the trailing-zero count of the mask. -/",
         "/-- The low fourteen bits encode the trailing-zero count of the mask. -/"),
    ]
    for a, b in reps:
        assert t.count(a) == 1, a
        t = t.replace(a, b)
    return t + "\n"


def ite_tree(bounds, leaf, var="i"):
    """bounds: 정렬된 경계 리스트 [b0=0,b1,...,bk], 조각 j 는 [b_j, b_{j+1}). leaf(j) 문자열."""
    def rec(lo, hi):
        if hi - lo == 1:
            return leaf(lo)
        mid = (lo + hi) // 2
        return "(if %s<%d then %s else %s)" % (var, bounds[mid], rec(lo, mid), rec(mid, hi))
    return rec(0, len(bounds) - 1)


def compaction(origs):
    """원래 변수 번호 → 압축 번호. 연속 구간 별 if-트리 guess / back."""
    os_ = sorted(origs)
    comp = {o: k for k, o in enumerate(os_)}
    segs = []  # (orig_start, comp_start, length)
    for o in os_:
        if segs and segs[-1][0] + segs[-1][2] == o:
            segs[-1] = (segs[-1][0], segs[-1][1], segs[-1][2] + 1)
        else:
            segs.append((o, comp[o], 1))
    gb = [s[0] for s in segs] + [10 ** 9]
    guess = ite_tree(gb, lambda j: "(n-%d)" % (segs[j][0] - segs[j][1]) if segs[j][0] >= segs[j][1] else "(n+%d)" % (segs[j][1] - segs[j][0]), "n")
    bb = [s[1] for s in segs] + [10 ** 9]
    back = ite_tree(bb, lambda j: "(n+%d)" % (segs[j][0] - segs[j][1]), "n")
    # guess 의 맨 앞 조각: n < 첫 경계 → 첫 조각 식이 쓰이지만 back 검사로 걸러짐 (squeeze 가 안전)
    return comp, guess, back


def bitkey(comp, z):
    return 2 * comp[abs(z)] + (0 if z > 0 else 1)


def word(comp, clause):
    w = 0
    for z in clause:
        w |= 1 << bitkey(comp, z)
    return w


def enc_mask(w):
    if w == 0:
        return 0
    tz = (w & -w).bit_length() - 1
    assert tz < TZ
    return (w >> tz) * TZ + tz


def pack_chunks(values, name, p):
    """values 를 CHUNK_PACK 개씩 packedAt 로. 정의 문자열 목록과 디스패치 정의 반환."""
    defs = []
    nchunk = (len(values) + CHUNK_PACK - 1) // CHUNK_PACK
    for c in range(nchunk):
        vs = values[c * CHUNK_PACK:(c + 1) * CHUNK_PACK]
        data, offs, pos = 0, [0], 0
        for v in vs:
            L = v.bit_length()
            data |= v << pos
            pos += L
            offs.append(pos)
        assert pos < (1 << 24)
        off = 0
        for k, o in enumerate(offs):
            off |= o << (24 * k)
        defs.append("private def %s%dp%d (i:ℕ) : ℕ := packedAt 0x%x 0x%x (i%%%d)" % (name, p, c, data, off, CHUNK_PACK))
    bounds = [c * CHUNK_PACK for c in range(nchunk)] + [nchunk * CHUNK_PACK]
    disp = "def %s%d (i:ℕ) : ℕ := %s" % (name, p, ite_tree(bounds, lambda j: "(%s%dp%d i)" % (name, p, j)))
    return defs, disp


def lean_rule(r):
    parts = r.split()
    kind = parts[0]
    a = list(map(int, parts[1:]))
    if kind == ".mono":
        t, j, k = a
        return ".mono %d %d %d" % (t, j - 1, k)
    if kind == ".hit":
        t, j, k = a
        return ".hit %d %d %d" % (t, j - 1, k - 1)
    return r


def block_tree(name_leaf, total, size):
    """block g 0 total 의 증명 항: 크기 size 의 잎들을 block_union 으로 묶음."""
    leaves = []
    k = 0
    while k * size < total:
        leaves.append((k * size, min(size, total - k * size), name_leaf(k)))
        k += 1

    def rec(lo, hi):
        if hi - lo == 1:
            return leaves[lo]
        mid = (lo + hi) // 2
        s1, n1, t1 = rec(lo, mid)
        s2, n2, t2 = rec(mid, hi)
        return (s1, n1 + n2, "(@block_union _ %d %d %d %s %s)" % (s1, n1, n2, t1, t2))
    return rec(0, len(leaves)), leaves


def emit_parity(p, d):
    out = []
    base = d["base"]
    rules = [lean_rule(r) for r in d["rules"]]
    lemmas, hints = d["lemmas"], d["hints"]
    n = len(base)
    origs = set(abs(z) for c in base for z in c) | set(abs(z) for c in lemmas for z in c)
    comp, guess, back = compaction(origs)
    assert len(comp) < M
    out.append("namespace LTS.Cert867\n")
    out.append("def guess%d (n:ℕ) : ℕ := %s" % (p, guess))
    out.append("def back%d (n:ℕ) : ℕ := %s\n" % (p, back))
    nb = (n + CHUNK_BASE - 1) // CHUNK_BASE
    for c in range(nb):
        cl = base[c * CHUNK_BASE:(c + 1) * CHUNK_BASE]
        out.append("def b%d_%d : List (List ℤ) :=\n  [%s]" % (p, c, ",".join("[" + ",".join(map(str, x)) + "]" for x in cl)))
    names = ",".join("b%d_%d" % (p, c) for c in range(nb))
    out.append("def base%d : List (List ℤ) := [%s].flatten" % (p, names))
    out.append("def baseTable%d : Table := #[%s]\n" % (p, names))
    masks = [enc_mask(word(comp, c)) for c in base]
    defs, disp = pack_chunks(masks, "maskTable", p)
    out += defs + [disp, ""]
    learn = [enc_mask(word(comp, l)) for l in lemmas]
    assert learn[-1] == 0
    hv = []
    for i, h in enumerate(hints):
        v = 0
        for k, (ci, pv) in enumerate(h):
            assert ci < n + i
            pk = bitkey(comp, pv) if pv != 0 else 0
            j = (ci + 1) + M * pk
            assert 0 < j < DBASE
            v += j * (DBASE ** k)
        assert len(h) <= 1024
        hv.append(v)
    d1, disp1 = pack_chunks(learn, "learn", p)
    d2, disp2 = pack_chunks(hv, "hints", p)
    out += d1 + [disp1, ""] + d2 + [disp2, ""]
    out.append("private def rows%d (i:ℕ) : ℕ×ℕ := (learn%d i,hints%d i)" % (p, p, p))
    out.append("private def compatible%d := baseOk guess%d back%d baseTable%d maskTable%d" % (p, p, p, p, p))
    out.append("private def good%d := okFast maskTable%d %d rows%d\n" % (p, p, n, p))
    # 기본 절 검사 블록
    (s, tot, term), leaves = block_tree(lambda k: "valid%d_%d" % (p, k), n, CHUNK_BASE)
    for (st, ln, nm) in leaves:
        out.append("private theorem %s : block compatible%d %d %d := by decide +kernel" % (nm, p, st, ln))
    out.append("set_option maxRecDepth 100000 in\ntheorem base_valid%d : block compatible%d 0 %d :=\n  %s\n" % (p, p, n, term))
    last = len(lemmas) - 1
    (s, tot, term), leaves = block_tree(lambda k: "step%d_%d" % (p, k), last + 1, STEP)
    for (st, ln, nm) in leaves:
        out.append("private theorem %s : block good%d %d %d := by decide +kernel" % (nm, p, st, ln))
    out.append("""set_option maxRecDepth 100000 in
theorem refute%d (v:ℕ→Bool) (h:∀c∈base%d,clauseSat v c=true) : False := by
  apply finalFast guess%d back%d baseTable%d maskTable%d %d rows%d %d base_valid%d _ (by decide) v h
  exact %s
""" % (p, p, p, p, p, p, n, p, last, p, term))
    out.append("end LTS.Cert867\n")
    # 규칙 → 절 건전성
    out.append("namespace LTS.U867\nopen LTS.Cert867\n")
    if p == 0:
        out.append("""private theorem rules_ok {A : Finset ℕ} {b par : ℕ} (H : Erdos867.ConsecutiveSumFree A)
    (hp : b%2=par) (h : cost (fun i => (window A i (b+2)).card) < 13) (rs : List Rule) (C : List (List ℤ))
    (good : (rs.all (Rule.valid par) && (rs.map Rule.clause == C)) = true) :
    ∀ c ∈ C, c.any (literal (assignment A b)) = true := by
  obtain ⟨h0,e⟩ := Bool.and_eq_true_iff.mp good
  intro c hc
  rw [← LawfulBEq.eq_of_beq e] at hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  exact rule_sound H b par hp h r (List.all_eq_true.mp h0 r hr)
""")
    for c in range(nb):
        rs = rules[c * CHUNK_BASE:(c + 1) * CHUNK_BASE]
        out.append("private def r%d_%d : List Rule :=\n  [%s]" % (p, c, ",\n   ".join(rs)))
        out.append("private theorem v%d_%d : (r%d_%d.all (Rule.valid %d) && (r%d_%d.map Rule.clause == b%d_%d)) = true := by decide +kernel" % (p, c, p, c, p, p, c, p, c))
    out.append("""theorem model%d {A : Finset ℕ} {b : ℕ} (H : Erdos867.ConsecutiveSumFree A) (hp : b%%2=%d)
    (h : cost (fun i => (window A i (b+2)).card) < 13) :
    ∀ c ∈ base%d, c.any (literal (assignment A b)) = true := by
  intro c hc
  obtain ⟨C,hC,hc'⟩ := List.mem_flatten.mp hc
  have each : ∀ X ∈ [%s], ∀ d ∈ X, d.any (literal (assignment A b)) = true := by
    simp only [List.forall_mem_cons,List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨%s⟩
  exact each C hC c hc'
""" % (p, p, p, names, ",\n      ".join("rules_ok H hp h _ _ v%d_%d" % (p, c) for c in range(nb))))
    out.append("end LTS.U867\n")
    return "\n".join(out)


FINAL = """
namespace LTS.U867

theorem local13 : ∀ A : Finset ℕ, Erdos867.ConsecutiveSumFree A → localCondition A := by
  intro A hA t ht
  by_contra! hsmall
  let b := t-2
  have ht' : b+2=t := by dsimp [b]; omega
  have h : cost (fun i => (window A i (b+2)).card) < 13 := by
    simpa only [ht', cost] using hsmall
  rcases Nat.mod_two_eq_zero_or_one b with hp|hp
  · exact LTS.Cert867.refute0 _ (model0 hA hp h)
  · exact LTS.Cert867.refute1 _ (model1 hA hp h)

/-- Consecutive-sum-free subsets of {1,…,N} have at most
(2/3 − 13/3840)·N + 2·log₄ N + 11000 elements, for every N. -/
theorem erdos867_upper (N : ℕ) (A : Finset ℕ) (hsub : A ⊆ Finset.Icc 1 N)
    (hA : Erdos867.ConsecutiveSumFree A) :
    3840 * A.card ≤ 2547 * N + 3840 * (2 * Nat.log 4 N + 11000) :=
  finish local13 N A hsub hA

theorem erdos867_upper_real (N : ℕ) (A : Finset ℕ) (hsub : A ⊆ Finset.Icc 1 N)
    (hA : Erdos867.ConsecutiveSumFree A) :
    (A.card : ℝ) ≤ (2/3 - 13/3840) * (N : ℝ) + 2 * (Nat.log 4 N : ℝ) + 11000 := by
  have h := erdos867_upper N A hsub hA
  have h' : (3840 : ℝ) * A.card ≤ 2547 * N + 3840 * (2 * (Nat.log 4 N : ℝ) + 11000) := by
    exact_mod_cast h
  linarith

theorem natLog4_le_log (N : ℕ) : (Nat.log 4 N : ℝ) ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  have hp : 4 ^ Nat.log 4 N ≤ N := Nat.pow_log_le_self 4 (by omega)
  have h4 : (1:ℝ) < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9; linarith
  have hl : (Nat.log 4 N : ℝ) * Real.log 4 ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hp)
  have h0 : (0:ℝ) ≤ Nat.log 4 N := by positivity
  nlinarith

/-- The statement proposed as `Erdos867.erdos_867.variants.upper_bound_13_3840`. -/
theorem erdos867_upper_log :
    ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, Erdos867.ConsecutiveSumFree A →
      (A.card : ℝ) ≤ (2 / 3 - 13 / 3840) * (N : ℝ) + C * (Real.log (N : ℝ) + 1) := by
  refine ⟨11000, fun N A hsub hA => ?_⟩
  have h : (3840 : ℝ) * A.card ≤ 2547 * N + 3840 * (2 * (Nat.log 4 N : ℝ) + 11000) := by
    exact_mod_cast erdos867_upper N A hsub hA
  have hl := natLog4_le_log N
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  nlinarith

end LTS.U867
"""


def main(codex_path, out_path):
    parts = [open(LEAN + "partA_math.lean").read(), open(LEAN + "partB_pre.lean").read(),
             open(LEAN + "partB_new.lean").read(), checker_text(codex_path)]
    for p in (0, 1):
        d = json.load(open("../certs/lean13_par%d.trim.json" % p))
        parts.append(emit_parity(p, d))
    parts.append(FINAL)
    txt = "\n".join(parts)
    open(out_path, "w").write(txt)
    print("wrote", out_path, len(txt) // 1024, "KB", txt.count("\n"), "lines")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
