#!/usr/bin/env python3
"""규칙 절 + budget 절에서 UNSAT 핵심(core) 추출: 절마다 선택 변수를 두고 가정으로 풀어 core 를 줄인다."""
import json, sys, time
from pysat.solvers import Solver
from cegar_budget import clauses

def main(path, rounds=4):
    d = json.load(open(path))
    par, kw = d["par"], d["kw"]
    cls, vid = clauses(par, **kw)
    bud = [[-vid[("H", i, s)] for i, s in b] for b in d["budgets"]]
    allc = cls + bud
    idx = list(range(len(allc)))
    nv = len(vid)
    for r in range(rounds):
        t0 = time.time()
        S = Solver(name="cadical195")
        sel = {}
        for k, j in enumerate(idx):
            sv = nv + 1 + k
            sel[sv] = j
            S.add_clause(allc[j] + [-sv])
        ok = S.solve(assumptions=list(sel))
        assert not ok
        core = sorted(sel[a] for a in S.get_core())
        nrule = sum(1 for j in core if j < len(cls))
        print("round", r, "core", len(core), "(rules", nrule, "budgets", len(core) - nrule, ")", round(time.time() - t0, 1), "s", flush=True)
        if len(core) == len(idx):
            break
        idx = core
    json.dump({"par": par, "kw": kw, "core": [allc[j] for j in idx], "nvars": nv,
               "vars": {"%s,%d,%d" % k: v for k, v in vid.items()}}, open(path.replace(".json", ".core.json"), "w"))

if __name__ == "__main__":
    main(sys.argv[1])
