module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Erdős Problem 867: an upper bound (2/3 − 13/3840)·N + O(log N)

A finite set `A = {a₁ < ⋯ < a_t}` of positive integers is *consecutive-sum-free*
if no sum of two or more consecutive elements `aᵢ + aᵢ₊₁ + ⋯ + aⱼ` (with `i < j`)
lies in `A` ([erdosproblems.com/867](https://www.erdosproblems.com/867)).
Erdős asked whether such an `A ⊆ {1, …, N}` must satisfy `|A| ≤ N/2 + O(1)`.
Freud (1993) showed that it need not, and Coppersmith and Phillips (1996) proved

  `(13/24)·N − O(1) ≤ max |A| ≤ (2/3 − 1/512)·N + log N`.

The two theorems below improve the constant `1/512` in the upper bound to
`13/3840` (`1/512 = 7.5/3840`), with an `O(log N)` error term:

* `Erdos867.upper_bound_explicit` is the explicit form
  `3840·|A| ≤ 2547·N + 3840·(2·⌊log₄ N⌋ + 11000)` for every `N`;
* `Erdos867.erdos_867.variants.upper_bound_13_3840` is the asymptotic form
  `|A| ≤ (2/3 − 13/3840)·N + C·(log N + 1)` for some constant `C` and every `N`.
  (`2547/3840 = 2/3 − 13/3840`.) The name and statement are those of the
  corresponding theorem proposed for google-deepmind/formal-conjectures.

The definition `Erdos867.ConsecutiveSumFree` is copied verbatim from
`FormalConjectures/ErdosProblems/867.lean` in formal-conjectures.
-/

@[expose] public section

namespace Erdos867

/-- A finite set of naturals $A=\{a_1<\cdots<a_t\}$ is *consecutive-sum-free* if it has no
solutions to $a_i+a_{i+1}+\cdots+a_j\in A$ with $i<j$; equivalently, whenever an interval
$[m,n]$ contains at least two elements of $A$, the sum of the elements of $A$ lying in
$[m,n]$ is not itself an element of $A$. -/
def ConsecutiveSumFree (A : Finset ℕ) : Prop :=
  ∀ m n : ℕ, 2 ≤ (Finset.Icc m n ∩ A).card → (∑ a ∈ Finset.Icc m n ∩ A, a) ∉ A

/-- Explicit form. For every `N` and every consecutive-sum-free `A ⊆ {1, …, N}`,
`3840·|A| ≤ 2547·N + 3840·(2·⌊log₄ N⌋ + 11000)`, that is,
`|A| ≤ (2/3 − 13/3840)·N + 2·⌊log₄ N⌋ + 11000`. Here `Nat.log 4 N` is the floor of
the base-4 logarithm (`Nat.log 4 0 = 0`). -/
theorem upper_bound_explicit (N : ℕ) (A : Finset ℕ) (hsub : A ⊆ Finset.Icc 1 N)
    (hA : ConsecutiveSumFree A) :
    3840 * A.card ≤ 2547 * N + 3840 * (2 * Nat.log 4 N + 11000) := by
  sorry

/-- Asymptotic form. There is an absolute constant `C` such that every
consecutive-sum-free `A ⊆ {1, …, N}` satisfies
`|A| ≤ (2/3 − 13/3840)·N + C·(log N + 1)`, for every `N` (`Real.log 0 = 0`; the
`+ 1` covers `N ≤ 1`). This improves the constant `1/512` of Coppersmith and
Phillips (1996) to `13/3840`. -/
theorem erdos_867.variants.upper_bound_13_3840 :
    ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A →
      (A.card : ℝ) ≤ (2 / 3 - 13 / 3840) * (N : ℝ) + C * (Real.log (N : ℝ) + 1) := by
  sorry

end Erdos867
