#!/usr/bin/env python3
"""cost ≥ C 의 SAT 증명 가능성 점검 (Codex 형식: 규칙 절 + budget 절).

budget 절 = 창 안 구멍 집합 S (cost(S) ≥ C) 에 대해 '모두 구멍일 수는 없다'.
CEGAR: 규칙 + 현재 budget 절을 풀어 해가 나오면 그 해의 구멍들에서 cost ≥ C 인
최소 부분집합을 골라 budget 절로 추가. UNSAT 이 될 때까지 반복.
출력: budget 절 수, 최종 UNSAT 여부.
"""
import json
import sys
import time

from pysat.solvers import Solver

W = {1: 3, 3: 5, 4: 5, 12: 5, 16: 5, 48: 5}


def clauses(par, imax=48, G=6, Kmax=6, pad=6):
    rows = list(range(1, imax + 1))
    width = {i: 4 * i + pad for i in rows}
    vid = {}

    def A(i, s):
        return vid.setdefault(("A", i, s), len(vid) + 1)

    def H(i, s):
        return vid.setdefault(("H", i, s), len(vid) + 1)

    for i in rows:
        for s in range(width[i]):
            A(i, s), H(i, s)
    cls = []
    for i in rows:
        for s in range(width[i]):
            cls.append([-A(i, s), -H(i, s)])
    for i in rows:
        Wd = width[i]
        for k in range(2, Kmax + 1):
            q = i * k
            if q not in width:
                break
            Wq = width[q]

            def chains(start, kk, acc):
                acc2 = acc + start
                if acc2 + (kk - 1) * start + (kk - 1) * kk // 2 >= Wq:
                    return
                if kk == 1:
                    yield [start]
                    return
                for dd in range(1, G + 1):
                    nx = start + dd
                    if nx >= Wd:
                        break
                    for rest in chains(nx, kk - 1, acc2):
                        yield [start] + rest

            for x0 in range(Wd):
                for ch in chains(x0, k, 0):
                    c = []
                    for j, x in enumerate(ch):
                        c.append(-A(i, x))
                        if j + 1 < len(ch):
                            c += [A(i, z) for z in range(x + 1, ch[j + 1])]
                    c.append(-A(q, sum(ch)))
                    cls.append(c)
    fp = lambda i, x, y: [A(i, x), H(i, x), A(i, y), H(i, y)]
    for i in rows:
        Wd = width[i]
        for a in range(Wd - 1):
            cls.append(fp(i, a, a + 1))
        for a in range(Wd - 2):
            if (i * par + a) % 2 == 0:
                cls.append(fp(i, a, a + 2))
        if 2 * i in width:
            W2 = width[2 * i]
            for a in range(Wd):
                if 2 * a + 3 >= W2:
                    break
                for kk in range(3):
                    if a + kk < Wd:
                        cls.append(fp(2 * i, 2 * a + 1, 2 * a + 3) + [A(i, a + kk)])
    return cls, vid


def minimal_subset(holes, C):
    """holes: [(i,s)] (창 안). 가중치 큰 것부터 골라 cost ≥ C 가 되는 최소 집합."""
    hs = sorted(holes, key=lambda p: -W[p[0]])
    out, c = [], 0
    for p in hs:
        if c >= C:
            break
        out.append(p)
        c += W[p[0]]
    return out if c >= C else None


def run(par, C, limit=200000, out=None, **kw):
    cls, vid = clauses(par, **kw)
    S = Solver(name="cadical153", bootstrap_with=cls)
    S.set_phases([-v for k, v in vid.items() if k[0] == "H"])
    win = [(i, s) for i in W for s in range(i - 1, 3 * i + 2)]
    nb, t0 = 0, time.time()
    budgets = []
    while nb < limit:
        if not S.solve():
            if out:
                json.dump({"par": par, "C": C, "budgets": budgets, "kw": kw}, open(out, "w"))
            return {"par": par, "C": C, "unsat": True, "budgets": nb, "clauses": len(cls), "time": round(time.time() - t0, 1)}
        model = set(l for l in S.get_model() if l > 0)
        holes = [p for p in win if vid[("H",) + p] in model]
        sub = minimal_subset(holes, C)
        if sub is None:
            cost = sum(W[p[0]] for p in holes)
            return {"par": par, "C": C, "unsat": False, "cost_found": cost, "budgets": nb}
        cl = [-vid[("H",) + p] for p in sub]
        S.add_clause(cl)
        budgets.append(sub)
        nb += 1
        if nb % 500 == 0:
            print("  budgets", nb, round(time.time() - t0, 1), flush=True)
    return {"par": par, "C": C, "unsat": None, "budgets": nb}


if __name__ == "__main__":
    cfg = json.loads(sys.argv[1]) if len(sys.argv) > 1 else {}
    C = cfg.pop("C", 13)
    out = cfg.pop("out", None)
    pars = cfg.pop("pars", [0, 1])
    for par in pars:
        print(run(par, C, out=(out % par) if out else None, **cfg), flush=True)
