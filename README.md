# Erdős Problem 867: upper bound (2/3 − 13/3840)·N + O(log N)

A set A = {a₁ < … < a_t} ⊆ {1, …, N} is *consecutive-sum-free* if no sum
aᵢ + aᵢ₊₁ + … + aⱼ with i < j lies in A ([erdosproblems.com/867](https://www.erdosproblems.com/867)).
Freud (1993) showed that such sets can have more than N/2 + O(1) elements, and
Coppersmith and Phillips (1996) proved

  (13/24)·N − O(1) ≤ max |A| ≤ (2/3 − 1/512)·N + log N.

This repository proves in Lean 4 with Mathlib that the constant 1/512 in the
upper bound can be replaced by 13/3840 (1/512 = 7.5/3840), with an O(log N)
error term. The statements are in [`Challenge.lean`](Challenge.lean):

```lean
theorem Erdos867.upper_bound_explicit (N : ℕ) (A : Finset ℕ) (hsub : A ⊆ Finset.Icc 1 N)
    (hA : ConsecutiveSumFree A) :
    3840 * A.card ≤ 2547 * N + 3840 * (2 * Nat.log 4 N + 11000)

theorem Erdos867.erdos_867.variants.upper_bound_13_3840 :
    ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A →
      (A.card : ℝ) ≤ (2 / 3 - 13 / 3840) * (N : ℝ) + C * (Real.log (N : ℝ) + 1)
```

2547/3840 = 2/3 − 13/3840 ≈ 0.663281. `Erdos867.ConsecutiveSumFree` is copied
verbatim from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/867.lean),
and the second theorem is the statement proposed there as
`erdos_867.variants.upper_bound_13_3840`. The lower bound is not addressed.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`;
there is no `sorry` and no `native_decide`.

## Repository map

- `Challenge.lean`: the definition and the two statements (with `sorry`), importing only Mathlib.
- `Solution.lean`: the same two theorems, proved from `Erdos867Upper/Main.lean`.
- `comparator.json`: the declarations [Comparator](https://github.com/leanprover/comparator) compares.
- `Erdos867Upper/`: the proof development.
  - `Defs.lean`: `ConsecutiveSumFree`, same body as in `Challenge.lean`.
  - `Layer.lean`: forced values, pair layers, the lowest-layer induction and the global count.
  - `Rules.lean`: local rules (cell, run, adj, even, lift), hole counters, and their soundness.
  - `Checker.lean`: a sound bit-set checker for reverse unit propagation (RUP).
  - `Cert0/`, `Cert1/`: the RUP certificate for each parity of t, checked by `decide +kernel` in blocks.
  - `Model0/`, `Model1/`: every certificate clause is an instance of a sound rule.
  - `Main.lean`: the local lemma (window cost ≥ 13) and the final bounds.
- `formalization.yaml`: provenance, sources, automation and review record.
- `scripts/`: the certificate pipeline and the module splitter.

## How it works

The proof extends the Lean formalisation of the Coppersmith–Phillips argument in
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

13 is the limit for this rule set and these window weights: CP-SAT finds a configuration
of cost exactly 13 (a computation outside Lean, not part of the formal proof).

## Checking

Lean `v4.36.0`, Mathlib `v4.36.0`:

```
lake exe cache get
lake build
```

Each module needs about 3 GB of memory and at most about two minutes; the whole
build takes a few minutes on a laptop. `scripts/verify-comparator.sh` (from
PalomarTemplate) runs `lake comparator` with the toolchain's kernels on Linux.

## History and scripts

The proof was first published as a single file, `Erdos867Upper13.lean`, at commit
[`4420f2c`](https://github.com/jakehdchoi/erdos867-upper/tree/4420f2c6b4b84623b75afbff37a154178138fee8)
(Lean v4.33.1, importing Formal Conjectures). `scripts/split_modules.py` turns that file
into the modules here: it copies every declaration, drops `private`, and applies a small
port to Lean v4.36.0 (an induction alternative name, and a local copy of insertion sort,
proved equal to `List.insertionSort`, so that the kernel can evaluate it across modules).

`scripts/` also regenerates the certificate and the single file (Python, `python-sat`, `ortools`):

| Script | Role |
|---|---|
| `exact_model.py` | CP-SAT model of the local rules; minimum cost |
| `cegar_budget.py`, `core_extract.py`, `rup_check.py` | first certificate with cardinality clauses, and an independent RUP checker |
| `counter_enc.py` | counter encoding and refutation |
| `gen_cert.py`, `trim_cert.py` | conversion to the Lean clause format, with propagation hints |
| `emit_lean.py` | writes the single Lean file from the PR #5302 proof and the certificate |
| `split_modules.py` | splits the single file into the modules of this repository |

Order: `counter_enc.py` → `gen_cert.py` → `trim_cert.py` → `emit_lean.py <PR #5302 proof file> Erdos867Upper13.lean`
→ `split_modules.py Erdos867Upper13.lean .`. The certificate scripts read and write `../certs/` relative to their directory.

## Authorship and AI use

The strengthened local lemma, the certificate pipeline and the Lean code were developed
with AI agents (Claude, Anthropic, via Claude Code) under the direction of the maintainer;
the formalization this builds on was produced with an OpenAI Codex agent, as stated in
PR #5302. Every step, including the certificates, is checked by the Lean kernel. There
has been no independent human review of the mathematics. See `formalization.yaml`.

## Licence

Apache License 2.0 (`LICENSE`); see `NOTICE` for the reused code.
