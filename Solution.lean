module

public import Erdos867Upper.Main

/-!
# Proofs of the Challenge statements

`Erdos867.ConsecutiveSumFree` is defined in `Erdos867Upper/Defs.lean` with the
same body as in `Challenge.lean`. The proofs are `LTS.U867.erdos867_upper` and
`LTS.U867.erdos867_upper_log` in `Erdos867Upper/Main.lean`.
-/

@[expose] public section

namespace Erdos867

theorem upper_bound_explicit (N : ℕ) (A : Finset ℕ) (hsub : A ⊆ Finset.Icc 1 N)
    (hA : ConsecutiveSumFree A) :
    3840 * A.card ≤ 2547 * N + 3840 * (2 * Nat.log 4 N + 11000) :=
  LTS.U867.erdos867_upper N A hsub hA

theorem erdos_867.variants.upper_bound_13_3840 :
    ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A →
      (A.card : ℝ) ≤ (2 / 3 - 13 / 3840) * (N : ℝ) + C * (Real.log (N : ℝ) + 1) :=
  LTS.U867.erdos867_upper_log

end Erdos867
