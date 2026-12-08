#!/usr/bin/env python3
"""독립 검사기: core 절 집합이 (1) 모두 건전한 규칙 형태이고 (2) UNSAT 임을 RUP 증명으로 확인.

(1) 규칙 형태 검사 — 변수 이름 (A|H, i, s) 로 절을 해석:
  cell  : [¬A(i,s), ¬H(i,s)]
  run   : 행 i 의 원소 x1<..<xk (k≥2) 와 사이 비원소, 그리고 ¬A(k·i, Σx)
  adj   : [A,H at (i,a)] + [A,H at (i,a+1)]  (둘 다 강제 불가)
  even  : 같은 꼴, 간격 2, (i·par + a) 짝수
  lift  : (2i,2a+1),(2i,2a+3) 강제쌍 + A(i, a+k), k∈{0,1,2}
  budget: ¬H 들만, 모두 창 [i-1, 3i+1] 안, cost(가중치 합) ≥ C
(2) RUP: CaDiCaL 의 DRAT 증명에서 각 추가 절이 (원래 절 + 앞선 추가 절) 로 단위 전파 충돌을 내는지 확인.
    삭제는 무시(무시해도 건전). 마지막에 빈 절 확인.
"""
import json
import sys
import time

W = {1: 3, 3: 5, 4: 5, 12: 5, 16: 5, 48: 5}


def classify(cl, name, par, C):
    lits = [(l > 0, name[abs(l)]) for l in cl]
    pos = sorted(n for p, n in lits if p)
    neg = sorted(n for p, n in lits if not p)
    # cell
    if not pos and len(neg) == 2 and neg[0][1:] == neg[1][1:] and {neg[0][0], neg[1][0]} == {"A", "H"}:
        return "cell"
    # budget
    if not pos and all(n[0] == "H" for n in neg):
        tot = 0
        for _, i, s in neg:
            if i not in W or not (i - 1 <= s <= 3 * i + 1):
                return None
            tot += W[i]
        return "budget" if tot >= C and len(set(neg)) == len(neg) else None
    # adj / even / lift : 강제쌍 꼴
    if not neg:
        cells = {}
        for t, i, s in pos:
            cells.setdefault((i, s), set()).add(t)
        full = sorted(k for k, v in cells.items() if v == {"A", "H"})
        extra = [(k, v) for k, v in cells.items() if v != {"A", "H"}]
        if len(full) == 2 and full[0][0] == full[1][0]:
            i, a = full[0]
            d = full[1][1] - a
            if not extra:
                if d == 1:
                    return "adj"
                if d == 2 and (i * par + a) % 2 == 0:
                    return "even"
                return None
            if len(extra) == 1 and extra[0][1] == {"A"} and d == 2 and i % 2 == 0 and a % 2 == 1:
                (ii, ss), _ = extra[0]
                h = i // 2
                aa = (a - 1) // 2
                if ii == h and 0 <= ss - aa <= 2:
                    return "lift"
        return None
    # run: 양의 리터럴은 A 들(사이 비원소), 음의 리터럴은 A 원소들 + 목표 하나
    if all(n[0] == "A" for n in pos) and all(n[0] == "A" for n in neg):
        rows = {}
        for _, i, s in neg:
            rows.setdefault(i, []).append(s)
        # 목표 행 q = k·i, 원소 행 i
        for i, xs in rows.items():
            for q, ts in rows.items():
                if len(ts) != 1:
                    continue
                elems = sorted(xs) if q != i else sorted(set(xs) - {ts[0]})
                if q == i:
                    continue
                k = len(elems)
                if k < 2 or q != k * i or len(rows) != 2:
                    continue
                if sum(elems) != ts[0]:
                    continue
                gaps = sorted(s for _, ii, s in pos if ii == i)
                need = [z for z in range(elems[0], elems[-1] + 1) if z not in elems]
                if gaps == need and all(ii == i for _, ii, _ in pos):
                    return "run"
        return None
    return None


def rup_check(clauses, proof, nvars):
    """간단한 감시 리터럴 단위 전파 RUP 검사."""
    import collections
    db = [list(c) for c in clauses]
    watches = collections.defaultdict(list)
    units = []

    def attach(ci):
        c = db[ci]
        if len(c) == 1:
            units.append(ci)
        else:
            watches[c[0]].append(ci)
            watches[c[1]].append(ci)

    for ci in range(len(db)):
        attach(ci)

    def propagate(assign_lits):
        val = {}
        trail = []

        def setlit(l):
            v = val.get(abs(l))
            if v is None:
                val[abs(l)] = l > 0
                trail.append(l)
                return True
            return v == (l > 0)

        for ci in units:
            if not setlit(db[ci][0]):
                return True
        for l in assign_lits:
            if not setlit(l):
                return True
        qi = 0
        while qi < len(trail):
            l = trail[qi]
            qi += 1
            fl = -l
            ws = watches[fl]
            j = 0
            while j < len(ws):
                ci = ws[j]
                c = db[ci]
                if c[0] == fl:
                    c[0], c[1] = c[1], c[0]
                # c[1] == fl (거짓)
                o = c[0]
                vo = val.get(abs(o))
                if vo is not None and vo == (o > 0):
                    j += 1
                    continue
                found = False
                for k in range(2, len(c)):
                    x = c[k]
                    vx = val.get(abs(x))
                    if vx is None or vx == (x > 0):
                        c[1], c[k] = c[k], c[1]
                        watches[c[1]].append(ci)
                        ws[j] = ws[-1]
                        ws.pop()
                        found = True
                        break
                if found:
                    continue
                if vo is None:
                    setlit(o)
                    j += 1
                else:
                    return True
        return False

    n = 0
    for step in proof:
        if step and step[0] == "d":
            continue
        lemma = step
        if not propagate([-l for l in lemma]):
            return False, n
        n += 1
        if not lemma:
            return True, n
        db.append(list(lemma))
        attach(len(db) - 1)
    return propagate([]), n


def main(path, C=13):
    d = json.load(open(path))
    par = d["par"]
    name = {}
    for k, v in d["vars"].items():
        t, i, s = k.split(",")
        name[v] = (t, int(i), int(s))
    core = d["core"]
    kinds = {}
    bad = 0
    for cl in core:
        k = classify(cl, name, par, C)
        if k is None:
            bad += 1
            if bad <= 5:
                print("UNRECOGNIZED", [(l > 0, name[abs(l)]) for l in cl])
        kinds[k] = kinds.get(k, 0) + 1
    print("rule forms:", kinds, "unrecognized:", bad, flush=True)
    from pysat.solvers import Solver
    t0 = time.time()
    S = Solver(name="cadical195", bootstrap_with=core, with_proof=True)
    assert not S.solve()
    raw = S.get_proof()
    proof = []
    for line in raw:
        parts = line.split()
        if parts[0] == "d":
            proof.append(["d"])
        else:
            proof.append([int(x) for x in parts[:-1]])
    print("proof lines", len(proof), "solve", round(time.time() - t0, 1), "s", flush=True)
    t0 = time.time()
    ok, n = rup_check(core, proof, d["nvars"])
    print("RUP check:", ok, "lemmas checked", n, round(time.time() - t0, 1), "s")
    print("VERDICT", "OK" if ok and bad == 0 else "FAIL")


if __name__ == "__main__":
    main(sys.argv[1])
