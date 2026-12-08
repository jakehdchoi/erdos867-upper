#!/usr/bin/env python3
"""Lean 증명서 데이터 생성 (counter 인코딩 core 기반).

출력 (par 별):
  rules : Lean Rule 생성자 목록 (문자열)
  base  : 각 규칙의 절 = 정렬된 원래 키 리터럴 (Lean Rule.clause 와 정확히 같아야 함)
  proof : 보조정리마다 (절 리터럴, [(절 번호, 피벗 리터럴)...])  — propFast 형식
원래 키:  A(i,s) = 256 i + s + 1,  H(i,s) = 16384 + 256 i + s + 1,
          C(tag,j,k) = 40000 + 8192 tag + 8 j + k   (tag 0 = 창 1 목록, 1 = 창 3,4,12,16,48 목록)
"""
import json
import sys

from pysat.solvers import Solver

WIN = lambda i: [(i, s) for s in range(i - 1, 3 * i + 2)]
L = {0: WIN(1), 1: [p for i in (3, 4, 12, 16, 48) for p in WIN(i)]}
KMAX = {0: 5, 1: 3}


def keyA(i, s): return 256 * i + s + 1
def keyH(i, s): return 16384 + 256 * i + s + 1
def keyC(t, j, k): return 40000 + 8192 * t + 8 * j + k


def orig_key(name):
    p = name.split(",")
    if p[0] == "A": return keyA(int(p[1]), int(p[2]))
    if p[0] == "H": return keyH(int(p[1]), int(p[2]))
    if p[0] == "C":
        t = {"1": 0, "P": 1}[p[1]]
        return keyC(t, int(p[2]), int(p[3]))
    raise ValueError(name)


def to_rule(cl, par):
    """원래 키 리터럴 절 → (Lean 규칙 문자열, 정렬된 raw). 인식 못하면 None."""
    lits = sorted(cl)
    def dec(k):
        if k >= 40000:
            r = k - 40000; t = r // 8192; r %= 8192
            return ("C", t, r // 8, r % 8)
        if k > 16384:
            r = k - 16385; return ("H", r // 256, r % 256)
        r = k - 1; return ("A", r // 256, r % 256)
    pos = [dec(l) for l in lits if l > 0]
    neg = [dec(-l) for l in lits if l < 0]
    # 카운터·금지
    if any(x[0] == "C" for x in pos + neg):
        if not pos and len(neg) == 1 and neg[0][0] == "C":
            _, t, j, k = neg[0]
            if t == 1 and j == len(L[1]) and k == 3: return ".forbid 0", lits
            if t == 0 and j == len(L[0]) and k == 5: return ".forbid 3", lits
        if not pos and len(neg) == 2 and all(x[0] == "C" for x in neg):
            a, b = sorted(neg)
            if a[1] == 0 and b[1] == 1 and a[2] == len(L[0]) and b[2] == len(L[1]):
                if (a[3], b[3]) == (1, 2): return ".forbid 1", lits
                if (a[3], b[3]) == (3, 1): return ".forbid 2", lits
        if len(pos) == 1 and pos[0][0] == "C":
            _, t, j, k = pos[0]
            if len(neg) == 1 and neg[0] == ("C", t, j - 1, k):
                return ".mono %d %d %d" % (t, j, k), lits
            hs = [x for x in neg if x[0] == "H"]
            cs = [x for x in neg if x[0] == "C"]
            if len(hs) == 1 and (hs[0][1], hs[0][2]) == L[t][j - 1]:
                if k == 1 and not cs: return ".hit %d %d %d" % (t, j, k), lits
                if k >= 2 and cs == [("C", t, j - 1, k - 1)]: return ".hit %d %d %d" % (t, j, k), lits
        return None, lits
    # cell
    if not pos and len(neg) == 2 and neg[0][1:] == neg[1][1:] and {neg[0][0], neg[1][0]} == {"A", "H"}:
        return ".cell %d %d" % neg[0][1:], lits
    if not neg:
        cells = {}
        for t, i, s in pos:
            cells.setdefault((i, s), set()).add(t)
        full = sorted(k for k, v in cells.items() if v == {"A", "H"})
        extra = [k for k, v in cells.items() if v != {"A", "H"}]
        if len(full) == 2 and full[0][0] == full[1][0]:
            i, a = full[0]; d = full[1][1] - a
            if not extra and d == 1: return ".adj %d %d" % (i, a), lits
            if not extra and d == 2 and (i * par + a) % 2 == 0: return ".even %d %d" % (i, a), lits
            if len(extra) == 1 and cells[extra[0]] == {"A"} and d == 2 and i % 2 == 0 and a % 2 == 1:
                ii, ss = extra[0]; aa = (a - 1) // 2
                if ii == i // 2 and 0 <= ss - aa <= 2:
                    return ".lift %d %d %d" % (i // 2, aa, ss - aa), lits
        return None, lits
    # run
    if all(x[0] == "A" for x in pos + neg):
        rows = {}
        for _, i, s in neg: rows.setdefault(i, []).append(s)
        if len(rows) == 2:
            (r1, x1), (r2, x2) = rows.items()
            for i, xs, q, ts in ((r1, x1, r2, x2), (r2, x2, r1, x1)):
                if len(ts) == 1 and len(xs) >= 2 and q == len(xs) * i and sum(xs) == ts[0]:
                    xs = sorted(xs); a = xs[0]; n = xs[-1] - a + 1
                    gaps = sorted(s for _, ii, s in pos if ii == i)
                    if gaps == [z for z in range(a, a + n) if z not in xs] and all(ii == i for _, ii, _ in pos):
                        mask = sum(1 << (x - a) for x in xs)
                        return ".run %d %d %d %d" % (i, a, n, mask), lits
    return None, lits


def hints(clauses, proof_lemmas):
    """각 보조정리의 propFast 힌트: 단위 전파 순서 [(절 번호, 피벗 리터럴)] + 마지막 충돌 절 (피벗 0).
    전체 전파를 기록한 뒤, 충돌에 필요한 절만 역추적으로 남긴다."""
    db = [list(c) for c in clauses]
    out = []
    for lem in proof_lemmas:
        val = {}
        reason = {}
        trail = []
        for l in lem:
            val[abs(l)] = l < 0  # 보조정리 리터럴 거짓
            trail.append(-l)
        conflict = None
        changed = True
        # 단순 반복 전파 (규모가 작아 충분)
        while changed and conflict is None:
            changed = False
            for ci, c in enumerate(db):
                unassigned = None; nun = 0; sat = False
                for x in c:
                    v = val.get(abs(x))
                    if v is None:
                        nun += 1; unassigned = x
                        if nun > 1: break
                    elif v == (x > 0):
                        sat = True; break
                if sat or nun > 1: continue
                if nun == 0:
                    conflict = ci; break
                val[abs(unassigned)] = unassigned > 0
                reason[abs(unassigned)] = (ci, unassigned)
                trail.append(unassigned)
                changed = True
        assert conflict is not None, "RUP 실패"
        # 역추적
        need = set(); stack = [conflict]; used = set()
        while stack:
            ci = stack.pop()
            if ci in used: continue
            used.add(ci)
            for x in db[ci]:
                r = reason.get(abs(x))
                if r and r[0] != ci:
                    stack.append(r[0])
        # 전파 순서대로
        seq = [(reason[abs(l)][0], reason[abs(l)][1]) for l in trail if abs(l) in reason and reason[abs(l)][0] in used and reason[abs(l)][1] == l]
        seq.append((conflict, 0))
        out.append(seq)
        db.append(list(lem))
    return out


def main(par):
    d = json.load(open("../certs/counter13_par%d.json" % par))
    name = {v: k for k, v in d["vars"].items()}
    conv = lambda cl: [(1 if l > 0 else -1) * orig_key(name[abs(l)]) for l in cl]
    base = [conv(c) for c in d["core"] + d["card"]]
    rules, sbase = [], []
    for c in base:
        r, lits = to_rule(c, par)
        if r is None:
            print("UNRECOGNIZED", c); sys.exit(1)
        rules.append(r); sbase.append(lits)
    S = Solver(name="cadical195", bootstrap_with=sbase, with_proof=True)
    assert not S.solve()
    lemmas = []
    for line in S.get_proof():
        p = line.split()
        if p[0] == "d": continue
        lemmas.append([int(x) for x in p[:-1]])
    if lemmas[-1] != []: lemmas.append([])
    hs = hints(sbase, lemmas)
    print("par", par, "base", len(sbase), "lemmas", len(lemmas), "max hints", max(len(h) for h in hs),
          "total hints", sum(len(h) for h in hs), flush=True)
    json.dump({"par": par, "rules": rules, "base": sbase, "lemmas": lemmas, "hints": hs},
              open("../certs/lean13_par%d.json" % par, "w"))


if __name__ == "__main__":
    for p in map(int, sys.argv[1:] or ["0", "1"]):
        main(p)
