module

public import Erdos867Upper.Model0
public import Erdos867Upper.Cert0.Refute
public import Erdos867Upper.Model1
public import Erdos867Upper.Cert1.Refute

/-!
# Consecutive-sum-free sets: upper bound (2/3 − 13/3840)·N + O(log N)

Builds on the proof in lefttosolve PR #5302 (open-math-agents,
`proofs/Erdos867.erdos_867.variants.coppersmith_phillips_upper_bound.lean`):
the dyadic pair-layer argument and the local rules (runs, adjacent and
two-apart forced values, lift) are reused unchanged. New here: the local
condition is strengthened from cost ≥ 8 to cost ≥ 13. The budget clauses
are replaced by a sequential hole counter, which shrinks the reverse unit
propagation certificate, checked in the kernel for each parity of t.
The lowest layer is bounded by induction, 3·mass(n) ≤ 2n + 6·log₄ n + 6,
so the saving 13·64/(15·16384) = 13/3840 is kept exactly.
-/

@[expose] public section

open Finset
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
