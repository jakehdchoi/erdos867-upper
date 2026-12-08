#!/usr/bin/env python3
"""PR #5302 (Codex) 국소 조건의 정확한 재현 + 확장.

위치: 행 i (정수 배수), 오프셋 s → 실제 정수 i*b + s  (b = t - 2, par = b % 2).
변수: A[i,s] (원소), H[i,s] (구멍: 원소도 강제도 아님). 둘 다 아니면 '강제'.
규칙 (모두 Lean 의 rule_sound 와 같은 형태, 그대로 건전):
  run : 행 i 에서 사이에 원소 없는 연속 원소 k개(오프셋 x1<..<xk) → 행 k*i 의 오프셋 Σx 는 원소 아님
  adj : (i,a), (i,a+1) 둘 다 강제 불가
  even: 실제 위치 i*b+a 가 짝수면 (i,a), (i,a+2) 둘 다 강제 불가
  lift: (2i,2a+1), (2i,2a+3) 둘 다 강제 → (i,a), (i,a+1), (i,a+2) 중 하나는 원소
셈 창: 행 i 의 오프셋 [i-1, 3i+1]  (= i*t ± (i+1)).
목표: Σ w_i · (창 i 의 구멍 수) 의 최소.
"""
import json
import sys
import time

from ortools.sat.python import cp_model


def rows_needed(count_rows, imax):
    return list(range(1, imax + 1))


def build(count_w, par, imax=64, G=6, Kmax=6, pad=6, time_limit=120, workers=10,
          verbose=False, extra=None, rows=None, lo_pad=None):
    m = cp_model.CpModel()
    rows = sorted(rows) if rows else rows_needed(count_w, imax)
    width = {i: 4 * i + pad for i in rows}   # 오프셋 0 .. width-1
    A, H = {}, {}
    for i in rows:
        for s in range(width[i]):
            A[i, s] = m.NewBoolVar("")
            H[i, s] = m.NewBoolVar("")
            m.AddBoolOr([A[i, s].Not(), H[i, s].Not()])

    def forced_pair(i, x, y):  # (i,x),(i,y) 둘 다 강제 불가
        return [A[i, x], H[i, x], A[i, y], H[i, y]]

    ncl = 0
    # run
    for i in rows:
        W = width[i]
        for k in range(2, Kmax + 1):
            q = i * k
            if q not in width:
                break
            Wq = width[q]

            def chains(start, kk, acc):
                acc2 = acc + start
                # 남은 원소는 start 보다 크므로 합 ≥ acc2 + (kk-1)*start + (kk-1)kk/2
                if acc2 + (kk - 1) * start + (kk - 1) * kk // 2 >= Wq:
                    return
                if kk == 1:
                    yield [start]
                    return
                for dd in range(1, G + 1):
                    nx = start + dd
                    if nx >= W:
                        break
                    for rest in chains(nx, kk - 1, acc2):
                        yield [start] + rest

            for x0 in range(W):
                for ch in chains(x0, k, 0):
                    sm = sum(ch)
                    lits = []
                    for j, x in enumerate(ch):
                        lits.append(A[i, x].Not())
                        if j + 1 < len(ch):
                            for z in range(x + 1, ch[j + 1]):
                                lits.append(A[i, z])
                    m.AddBoolOr(lits + [A[q, sm].Not()])
                    ncl += 1
    # adj, even
    for i in rows:
        W = width[i]
        for a in range(W - 1):
            m.AddBoolOr(forced_pair(i, a, a + 1))
        for a in range(W - 2):
            if (i * par + a) % 2 == 0:
                m.AddBoolOr(forced_pair(i, a, a + 2))
    # lift
    for i in rows:
        if 2 * i not in width:
            continue
        W2 = width[2 * i]
        for a in range(width[i]):
            if 2 * a + 3 >= W2:
                break
            cl = forced_pair(2 * i, 2 * a + 1, 2 * a + 3)
            for kk in range(3):
                if a + kk < width[i]:
                    m.AddBoolOr(cl + [A[i, a + kk]])
    if extra:
        extra(m, A, H, width)
    obj = []
    for i, w in count_w.items():
        for s in range(i - 1, 3 * i + 2):
            obj.append(w * H[i, s])
    m.Minimize(sum(obj))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_workers = workers
    t0 = time.time()
    st = solver.Solve(m)
    ok = st in (cp_model.OPTIMAL, cp_model.FEASIBLE)
    res = {"status": solver.StatusName(st), "obj": solver.ObjectiveValue() if ok else None,
           "bound": solver.BestObjectiveBound(), "time": round(time.time() - t0, 1), "runs": ncl}
    if ok:
        res["holes"] = {i: sum(solver.Value(H[i, s]) for s in range(i - 1, 3 * i + 2)) for i in count_w}
    if verbose and ok:
        for i in sorted(count_w):
            row = "".join("A" if solver.Value(A[i, s]) else ("h" if solver.Value(H[i, s]) else ".") for s in range(width[i]))
            print("%3d %s" % (i, row))
    return res


if __name__ == "__main__":
    cfg = json.loads(sys.argv[1])
    cw = {int(k): v for k, v in cfg.pop("w").items()}
    for par in (0, 1):
        print("par", par, build(cw, par, **cfg), flush=True)
