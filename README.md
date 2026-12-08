# Erdős Problem 867: upper bound (2/3 − 13/3840)·N + O(log N)

A set A = {a₁ < … < a_t} ⊆ {1, …, N} is *consecutive-sum-free* if no sum
aᵢ + aᵢ₊₁ + … + aⱼ with i < j lies in A ([erdosproblems.com/867](https://www.erdosproblems.com/867)).
Coppersmith and Phillips (1996) proved |A| ≤ (2/3 − 1/512)N + log N.

`Erdos867Upper13.lean` proves, in Lean 4 with Mathlib:

```lean
theorem LTS.U867.erdos867_upper (N : ℕ) (A : Finset ℕ) (hsub : A ⊆ Finset.Icc 1 N)
    (hA : Erdos867.ConsecutiveSumFree A) :
    3840 * A.card ≤ 2547 * N + 3840 * (2 * Nat.log 4 N + 11000)

theorem LTS.U867.erdos867_upper_log :
    ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, Erdos867.ConsecutiveSumFree A →
      (A.card : ℝ) ≤ (2 / 3 - 13 / 3840) * (N : ℝ) + C * (Real.log (N : ℝ) + 1)
```

So |A| ≤ (2/3 − 13/3840)·N + O(log N), and 2/3 − 13/3840 = 2547/3840 ≈ 0.663281.
The definition `Erdos867.ConsecutiveSumFree` is the one in
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/867.lean).
`#print axioms` gives `propext, Classical.choice, Quot.sound`. There is no `sorry` and no `native_decide`.

## Checking

Inside a checkout of formal-conjectures with its Mathlib cache (tested with Lean v4.33.1):

```
lake env lean /path/to/Erdos867Upper13.lean
```

This takes about 7 minutes. Peak memory on macOS was 24–36 GB.

## How it works

The proof extends the formalisation of the Coppersmith–Phillips argument in
[Left to Solve PR #5302](https://github.com/lefttosolve2/open-math-agents/pull/5302) (see `NOTICE`).

1. **Local lemma.** For every t ≥ 3, the window cost
   3·|W1| + 5·(|W3| + |W4| + |W12| + |W16| + |W48|) is at least **13**, where Wᵢ are the
   unforced holes near i·t. PR #5302 proves at least 8.
   - The rules are the same: cell, run, adj, even, lift.
   - The cardinality constraint is encoded with sequential hole counters, and their meaning is proved in Lean.
   - A SAT solver produced a reverse-unit-propagation refutation for each parity of t, which the kernel checks with `decide +kernel`. Each refutation has about 1,900 base clauses and 2,400–4,000 lemmas.
2. **Global step.** Summing the local lemma over t ∈ [192q+3, 256q−3] gives
   15·mass(16384q) ≤ 163008q + 30·log₄q + 210, where 163008/245760 = 2547/3840.
   The lowest layer is bounded by the induction 3·mass(n) ≤ 2n + 6·log₄n + 6.

13 is the limit for this rule set and these window weights: CP-SAT finds a configuration of cost exactly 13.

## Scripts

`scripts/` regenerates the certificate and the Lean file (Python, `python-sat`, `ortools`):

| Script | Role |
|---|---|
| `exact_model.py` | CP-SAT model of the local rules; minimum cost |
| `cegar_budget.py`, `core_extract.py`, `rup_check.py` | first certificate with cardinality clauses, and an independent RUP checker |
| `counter_enc.py` | counter encoding and refutation |
| `gen_cert.py`, `trim_cert.py` | conversion to the Lean clause format, with propagation hints |
| `emit_lean.py` | writes the Lean file from the PR #5302 proof and the certificate |

Order: `counter_enc.py` → `gen_cert.py` → `trim_cert.py` → `emit_lean.py <PR #5302 proof file> Erdos867Upper13.lean`.
The scripts read and write `../certs/` relative to their directory.
