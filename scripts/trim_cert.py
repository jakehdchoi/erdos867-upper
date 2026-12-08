#!/usr/bin/env python3
"""lean13_par*.json 의 보조정리를 역추적으로 다듬고 번호를 다시 매긴다. 결과를 propFast 방식으로 재검사."""
import json, sys

def trim(d):
    nb = len(d["base"]); lem = d["lemmas"]; hs = d["hints"]
    need = {len(lem) - 1}; stack = [len(lem) - 1]
    while stack:
        i = stack.pop()
        for ci, _ in hs[i]:
            if ci >= nb and (ci - nb) not in need:
                need.add(ci - nb); stack.append(ci - nb)
    keep = sorted(need)
    newidx = {nb + old: nb + new for new, old in enumerate(keep)}
    L2, H2 = [], []
    for old in keep:
        L2.append(lem[old])
        H2.append([(newidx.get(ci, ci), pv) for ci, pv in hs[old]])
    return L2, H2

def check(base, lemmas, hints):
    db = [set(c) for c in base]
    for lem, h in zip(lemmas, hints):
        false = set(lem)          # 거짓인 리터럴
        ok = False
        for ci, pv in h:
            assert ci < len(db)
            rest = [x for x in db[ci] if x not in false]
            if not rest:
                ok = True; break
            assert rest == [pv], (rest, pv)
            false.add(-pv)
        assert ok
        db.append(set(lem))
    assert lemmas[-1] == []
    return True

for p in map(int, sys.argv[1:] or ["0", "1"]):
    d = json.load(open("../certs/lean13_par%d.json" % p))
    L2, H2 = trim(d)
    print("par", p, "lemmas", len(d["lemmas"]), "→", len(L2), "hints", sum(map(len, d["hints"])), "→", sum(map(len, H2)), "max", max(map(len, H2)))
    print("  propFast-style check:", check(d["base"], L2, H2))
    d["lemmas"], d["hints"] = L2, H2
    json.dump(d, open("../certs/lean13_par%d.trim.json" % p, "w"))
