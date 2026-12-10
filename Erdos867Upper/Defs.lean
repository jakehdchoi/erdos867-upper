module

public import Mathlib

/-!
# Consecutive-sum-free sets

The definition below is copied verbatim from formal-conjectures,
`FormalConjectures/ErdosProblems/867.lean`, so that the proof development does
not depend on formal-conjectures. `Challenge.lean` states the same definition.
-/

@[expose] public section

namespace Erdos867

/-- A finite set of naturals $A=\{a_1<\cdots<a_t\}$ is *consecutive-sum-free* if it has no
solutions to $a_i+a_{i+1}+\cdots+a_j\in A$ with $i<j$; equivalently, whenever an interval
$[m,n]$ contains at least two elements of $A$, the sum of the elements of $A$ lying in
$[m,n]$ is not itself an element of $A$. -/
def ConsecutiveSumFree (A : Finset ℕ) : Prop :=
  ∀ m n : ℕ, 2 ≤ (Finset.Icc m n ∩ A).card → (∑ a ∈ Finset.Icc m n ∩ A, a) ∉ A

end Erdos867
