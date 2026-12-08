#!/usr/bin/env python3
"""budget 절 대신 순차 카운터로 cost < 13 을 인코딩.

cost = 3·h1 + 5·P,  h1 = 창 1 구멍 수, P = 창 3,4,12,16,48 구멍 수 합.
cost ≤ 12 ⟺ 금지: P≥3, (P≥2 ∧ h1≥1), (P≥1 ∧ h1≥3), h1≥5.
카운터 변수 c[L][j][k] := 목록 L 의 앞 j 개 위치 중 구멍이 k 개 이상 (정의로 참값이 정해지는 술어).
절 (모두 정의상 참):
  c[j][k] → c[j-1][k] ∨ H(L[j-1])            (j 번째 이전에 이미 k 개, 또는 j 번째가 구멍)
  c[j][k] → c[j-1][k] ∨ c[j-1][k-1]          (k≥2)
  c[0][k] 는 거짓 (k≥1)
  그리고 '방향 반대' 절은 필요 없음: 금지 절은 c 를 거짓으로 만들 수 없게 하는 쪽이 아니라 —
  실제로는 H → c 방향이 필요: 구멍이 많으면 c 가 참이어야 금지 절이 발동.
  따라서 정의상 참인 절:
    c[j-1][k] → c[j][k]
    H(L[j-1]) ∧ c[j-1][k-1] → c[j][k]   (k≥2),   H(L[j-1]) → c[j][1]
  금지 절: ¬c_P[n][3], ¬c_P[n][2] ∨ ¬c_1[m][1], ¬c_P[n][1] ∨ ¬c_1[m][3], ¬c_1[m][5]
"""
import json
import sys
import time

from pysat.solvers import Solver

from cegar_budget import clauses

WIN = lambda i: [(i, s) for s in range(i - 1, 3 * i + 2)]


def counter(vid, lst, K, tag):
    """c[j][k] (j=1..n, k=1..K). 반환: 절 목록, c 함수."""
    cl = []
    c = {}
    for j in range(1, len(lst) + 1):
        for k in range(1, K + 1):
            c[j, k] = vid.setdefault(("C", tag, j, k), len(vid) + 1)
    for j in range(1, len(lst) + 1):
        h = vid[("H",) + lst[j - 1]]
        for k in range(1, K + 1):
            if j > 1:
                cl.append([-c[j - 1, k], c[j, k]])
            if k == 1:
                cl.append([-h, c[j, 1]])
            elif j > 1:
                cl.append([-h, -c[j - 1, k - 1], c[j, k]])
    return cl, (lambda k: c[len(lst), k])


def build(par, **kw):
    cls, vid = clauses(par, **kw)
    L1 = WIN(1)
    LP = [p for i in (3, 4, 12, 16, 48) for p in WIN(i)]
    c1cl, c1 = counter(vid, L1, 5, "1")
    cPcl, cP = counter(vid, LP, 3, "P")
    forb = [[-cP(3)], [-cP(2), -c1(1)], [-cP(1), -c1(3)], [-c1(5)]]
    return cls, c1cl + cPcl + forb, vid


def main(par):
    rules, card, vid = build(par)
    t0 = time.time()
    S = Solver(name="cadical195", bootstrap_with=rules + card, with_proof=True)
    r = S.solve()
    proof = S.get_proof()
    adds = sum(1 for l in proof if not l.startswith("d"))
    print("par", par, "SAT?" , r, "proof adds", adds, "time", round(time.time() - t0, 1), "card clauses", len(card), flush=True)
    # 핵심 (규칙 절만 선택 변수)
    S2 = Solver(name="cadical195")
    for c in card:
        S2.add_clause(c)
    nv = len(vid)
    sel = {}
    for k, c in enumerate(rules):
        sv = nv + 1 + k
        sel[sv] = k
        S2.add_clause(c + [-sv])
    assert not S2.solve(assumptions=list(sel))
    core = sorted(sel[a] for a in S2.get_core())
    for rnd in range(3):
        S3 = Solver(name="cadical195")
        for c in card:
            S3.add_clause(c)
        sel = {}
        for k, j in enumerate(core):
            sv = nv + 1 + k
            sel[sv] = j
            S3.add_clause(rules[j] + [-sv])
        assert not S3.solve(assumptions=list(sel))
        core = sorted(sel[a] for a in S3.get_core())
    S4 = Solver(name="cadical195", bootstrap_with=[rules[j] for j in core] + card, with_proof=True)
    assert not S4.solve()
    adds = sum(1 for l in S4.get_proof() if not l.startswith("d"))
    print("par", par, "rule core", len(core), "→ proof adds", adds, flush=True)
    json.dump({"par": par, "core": [rules[j] for j in core], "card": card,
               "vars": {",".join(map(str, k)): v for k, v in vid.items()}, "nvars": len(vid)},
              open("../certs/counter13_par%d.json" % par, "w"))


if __name__ == "__main__":
    for p in (0, 1):
        main(p)
