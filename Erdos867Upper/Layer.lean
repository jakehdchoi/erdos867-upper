module

public import Mathlib
public import Erdos867Upper.Defs

/-! Counting members and unforced holes in adjacent dyadic layers. -/

@[expose] public section

open Finset
namespace LTS.U867

def AdjPair (A : Finset ℕ) (a b : ℕ) : Prop :=
  a ∈ A ∧ b ∈ A ∧ a < b ∧ ∀ z ∈ A, a < z → z < b → False

def Forced (A : Finset ℕ) (z : ℕ) : Prop :=
  ∃ a b, AdjPair A a b ∧ a + b = z

def Hole (A : Finset ℕ) (z : ℕ) : Prop :=
  z ∉ A ∧ ¬ Forced A z

theorem forced_out {A : Finset ℕ} (hA : Erdos867.ConsecutiveSumFree A)
    {n : ℕ} (hn : Forced A n) : n ∉ A := by
  obtain ⟨a,b,⟨ha,hb,hab,he⟩,rfl⟩ := hn
  have heq : Icc a b ∩ A = {a,b} := by
    ext z
    simp only [mem_inter, mem_Icc, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨haz,hzb⟩,hz⟩
      by_contra! hn
      exact he z hz (by omega) (by omega)
    · rintro (rfl|rfl) <;> simp [ha,hb,hab.le]
  have h := hA a b
  simpa [heq,hab.ne] using h

theorem pair_separate {A : Finset ℕ} {a b c d : ℕ}
    (h : AdjPair A a b) (g : AdjPair A c d) (hlt : a+b < c+d) :
    b ≤ c := by
  obtain ⟨ha,hb,hab,he⟩ := h
  obtain ⟨hc,hd,hcd,hf⟩ := g
  by_contra! hn
  by_cases hca : a < c
  · exact he c hc hca hn
  by_cases hbd : c < b ∧ b < d
  · exact hf b hb hbd.1 hbd.2
  omega

theorem not_adjacent_forced {A : Finset ℕ} {n : ℕ}
    (h : Forced A n) : ¬ Forced A (n+1) := by
  obtain ⟨a,b,p,rfl⟩ := h
  rintro ⟨c,d,q,e⟩
  have := pair_separate p q (by omega)
  have := p.2.2.1
  have := q.2.2.1
  omega

theorem two_apart {A : Finset ℕ} {n : ℕ}
    (h : Forced A n) (g : Forced A (n+2)) :
    ∃ a, n=2*a+1 ∧ a∈A ∧ a+1∈A ∧ a+2∈A := by
  obtain ⟨a,b,p,rfl⟩ := h
  obtain ⟨c,d,q,e⟩ := g
  have := pair_separate p q (by omega)
  have := p.2.2.1
  have := q.2.2.1
  have hb : b=a+1 := by omega
  have hd : d=a+2 := by omega
  exact ⟨a,by omega,p.1,hb ▸ p.2.1,hd ▸ q.2.1⟩

noncomputable def holes (A : Finset ℕ) (lo hi : ℕ) : Finset ℕ := by
  classical exact (Ioc lo hi).filter (Hole A)

def mass (A : Finset ℕ) (n : ℕ) : ℕ := (A.filter (· ≤ n)).card

theorem pair_layer (A : Finset ℕ) (hA : Erdos867.ConsecutiveSumFree A) (n : ℕ) :
    mass A n + (holes A (n/2) n).card ≤ mass A (n/4) + (n-n/2) + 1 := by
  classical
  let S := (Ioc (n/4) (n/2)) ∩ A
  let T := (Ioc (n/2) n) ∩ A
  let U := holes A (n/2) n
  let F := (Ioc (n/2) n).filter (Forced A)
  have hadd (l m : ℕ) (hlm : l ≤ m) :
      mass A m = mass A l + ((Ioc l m) ∩ A).card := by
    have e : A.filter (· ≤ m) = A.filter (· ≤ l) ∪ (Ioc l m ∩ A) := by
      ext z
      simp only [mem_filter, mem_union, mem_inter, mem_Ioc]
      by_cases ha : z ∈ A <;> simp [ha]; omega
    unfold mass
    rw [e, card_union_of_disjoint]
    exact disjoint_left.mpr (fun z hz hz' =>
      (mem_Ioc.mp (mem_inter.mp hz').1).1.not_ge (mem_filter.mp hz).2)
  have hpart : T.card + U.card + F.card ≤ n-n/2 := by
    have ht : Disjoint T U := disjoint_left.mpr (fun z hz hu =>
      (mem_filter.mp hu).2.1 (mem_inter.mp hz).2)
    have hf : Disjoint (T∪U) F := by
      refine disjoint_left.mpr ?_
      intro z hz h
      rcases mem_union.mp hz with hz|hz
      · exact forced_out hA (mem_filter.mp h).2 (mem_inter.mp hz).2
      · exact (mem_filter.mp hz).2.2 (mem_filter.mp h).2
    rw [← card_union_of_disjoint ht, ← card_union_of_disjoint hf, ← Nat.card_Ioc]
    apply card_le_card
    intro z hz
    rcases mem_union.mp hz with h|h
    · rcases mem_union.mp h with h|h
      · exact (mem_inter.mp h).1
      · exact (mem_filter.mp h).1
    · exact (mem_filter.mp h).1
  have hF : S.card ≤ F.card + 1 := by
    cases hs : S.card with
    | zero => omega
    | succ k =>
      let q := S.orderEmbOfFin hs
      let f (i : Fin k) := q i.castSucc + q i.succ
      have qmem (i : Fin (k+1)) : q i ∈ S := S.orderEmbOfFin_mem hs i
      have qbd (i : Fin (k+1)) := mem_Ioc.mp (mem_inter.mp (qmem i)).1
      have mono : StrictMono f := fun i j hij =>
        Nat.add_lt_add (q.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hij))
          (q.strictMono (Fin.succ_lt_succ_iff.mpr hij))
      have hf (i : Fin k) : f i ∈ F := by
        have hlt := q.strictMono (Fin.castSucc_lt_succ (i := i))
        have h₁ := qbd i.castSucc
        have h₂ := qbd i.succ
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩,
          q i.castSucc,q i.succ,⟨(mem_inter.mp (qmem _)).2,
            (mem_inter.mp (qmem _)).2,hlt,?_⟩,rfl⟩
        intro z hz h₃ h₄
        have hzS : z ∈ S := mem_inter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hz⟩
        have hzr : z ∈ Set.range q := by rw [S.range_orderEmbOfFin hs]; exact hzS
        obtain ⟨j,rfl⟩ := hzr
        have hj₁ := q.lt_iff_lt.mp h₃
        have hj₂ := q.lt_iff_lt.mp h₄
        change i.val < j.val at hj₁
        change j.val < i.val+1 at hj₂
        omega
      have hc : (univ.image f).card ≤ F.card := card_le_card (by
        intro z hz
        obtain ⟨i,_,rfl⟩ := mem_image.mp hz
        exact hf i)
      rw [card_image_of_injective _ mono.injective, card_univ, Fintype.card_fin] at hc
      omega
  have h₁ := hadd (n/2) n (by omega)
  have h₂ := hadd (n/4) (n/2) (by omega)
  change mass A n = mass A (n/2) + T.card at h₁
  change mass A (n/2) = mass A (n/4) + S.card at h₂
  change mass A n + U.card ≤ _
  omega

noncomputable def window (A : Finset ℕ) (i t : ℕ) : Finset ℕ := by
  classical exact (Icc (i*t-(i+1)) (i*t+(i+1))).filter (Hole A)

theorem card_of_width {S : Finset ℕ} {k : ℕ}
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≤ y+k) : S.card ≤ k+1 := by
  by_cases hn : S.Nonempty
  · calc S.card ≤ (Icc (S.min' hn) (S.min' hn+k)).card := card_le_card (by
          intro x hx
          exact mem_Icc.mpr ⟨S.min'_le x hx, h x hx _ (S.min'_mem _)⟩)
         _ = k+1 := by rw [Nat.card_Icc]; omega
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem double_count (A T B : Finset ℕ) (i k : ℕ)
    (cover : ∀ t ∈ T, window A i t ⊆ B)
    (width : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ window A i x, z ∈ window A i y → x ≤ y+k) :
    (∑ t ∈ T, (window A i t).card) ≤ B.card*(k+1) := by
  classical
  have hs (t : ℕ) (ht : t ∈ T) :
      (window A i t).card = ∑ z ∈ B, if z ∈ window A i t then 1 else 0 := by
    rw [sum_boole]
    congr 1
    ext z
    simp only [mem_filter]
    exact ⟨fun hz => ⟨cover t ht hz,hz⟩, And.right⟩
  calc
    _ = ∑ t ∈ T, ∑ z ∈ B, if z ∈ window A i t then 1 else 0 := sum_congr rfl hs
    _ = ∑ z ∈ B, ∑ t ∈ T, if z ∈ window A i t then 1 else 0 := sum_comm
    _ ≤ ∑ _z ∈ B, (k+1) := by
      refine sum_le_sum (fun z _ => ?_)
      rw [sum_boole]
      apply card_of_width
      intro x hx y hy
      obtain ⟨hx,hz⟩ := mem_filter.mp hx
      obtain ⟨hy,hyz⟩ := mem_filter.mp hy
      exact width x hx y hy z hz hyz
    _ = B.card*(k+1) := by simp

theorem holes_split (A : Finset ℕ) {a b c : ℕ} (h₁ : a ≤ b) (h₂ : b ≤ c) :
    (holes A a b).card + (holes A b c).card = (holes A a c).card := by
  classical
  have hj : holes A a b ∪ holes A b c = holes A a c := by
    ext z
    simp only [holes, mem_union, mem_filter, mem_Ioc]
    by_cases h : Hole A z <;> simp [h]; omega
  rw [← hj, card_union_of_disjoint]
  apply disjoint_left.mpr
  intro z hz hz'
  have h := (mem_Ioc.mp (mem_filter.mp hz).1).2
  exact (mem_Ioc.mp (mem_filter.mp hz').1).1.not_ge h

def localCondition (A : Finset ℕ) : Prop :=
  ∀ t ≥ 3, 13 ≤ 3*(window A 1 t).card +
    5*((window A 3 t).card + (window A 4 t).card + (window A 12 t).card +
      (window A 16 t).card + (window A 48 t).card)

theorem mass_base (A : Finset ℕ) (hA : Erdos867.ConsecutiveSumFree A) :
    ∀ n, 3 * mass A n ≤ 2*n + 6 * Nat.log 4 n + 6 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 4
    · have hm : mass A n ≤ n+1 := by
        calc mass A n ≤ (Icc 0 n).card := card_le_card (by
               intro x hx; exact mem_Icc.mpr ⟨Nat.zero_le _, (mem_filter.mp hx).2⟩)
             _ = n+1 := by simp [Nat.card_Icc]
      omega
    · have h4 := ih (n/4) (by omega)
      have hl : Nat.log 4 (n/4) = Nat.log 4 n - 1 := Nat.log_div_base 4 n
      have hp : 0 < Nat.log 4 n := Nat.log_pos (by norm_num) (by omega)
      have hpl := pair_layer A hA n
      omega

theorem period (A : Finset ℕ) (hA : Erdos867.ConsecutiveSumFree A)
    (h : localCondition A) (q : ℕ) (hq : 1 ≤ q) :
    15 * mass A (16384*q) ≤ 163008*q + 30 * Nat.log 4 q + 210 := by
  classical
  let T := Icc (192*q+3) (256*q-3)
  have hcnt : T.card = 64*q-5 := by simp [T, Nat.card_Icc]; omega
  have hw (t i z : ℕ) (hz : z ∈ window A i t) :=
    mem_Icc.mp (mem_filter.mp hz).1
  have mk (i lo hi k : ℕ)
      (geo : ∀ t ∈ T, ∀ z, i*t-(i+1) ≤ z → z ≤ i*t+(i+1) → lo < z ∧ z ≤ hi)
      (width : ∀ x y z : ℕ, i*x-(i+1) ≤ z → z ≤ i*y+(i+1) → x ≤ y+k) :
      (∑ t ∈ T, (window A i t).card) ≤ (holes A lo hi).card*(k+1) := by
    apply double_count
    · intro t ht z hz
      exact mem_filter.mpr ⟨mem_Ioc.mpr (geo t ht _ (hw _ _ _ hz).1 (hw _ _ _ hz).2),
        (mem_filter.mp hz).2⟩
    · exact fun x _ y _ z hx hy => width x y z (hw _ _ _ hx).1 (hw _ _ _ hy).2
  have w₁ := mk 1 (128*q) (256*q) 4 (by
    intro t ht z h₁ h₂; have := mem_Icc.mp ht; omega) (by omega)
  have w₃ := mk 3 (512*q) (768*q) 2 (by
    intro t ht z h₁ h₂; have := mem_Icc.mp ht; omega) (by omega)
  have w₄ := mk 4 (768*q) (1024*q) 2 (by
    intro t ht z h₁ h₂; have := mem_Icc.mp ht; omega) (by omega)
  have w₁₂ := mk 12 (2048*q) (3072*q) 2 (by
    intro t ht z h₁ h₂; have := mem_Icc.mp ht; omega) (by omega)
  have w₁₆ := mk 16 (3072*q) (4096*q) 2 (by
    intro t ht z h₁ h₂; have := mem_Icc.mp ht; omega) (by omega)
  have w₄₈ := mk 48 (8192*q) (16384*q) 2 (by
    intro t ht z h₁ h₂; have := mem_Icc.mp ht; omega) (by omega)
  have hl := sum_le_sum (s := T) (fun t ht => h t (by have := mem_Icc.mp ht; omega))
  simp only [mul_add, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hcnt] at hl
  have s₁ := holes_split A (a := 512*q) (b := 768*q) (c := 1024*q) (by omega) (by omega)
  have s₂ := holes_split A (a := 2048*q) (b := 3072*q) (c := 4096*q) (by omega) (by omega)
  have layers (d : ℕ) := pair_layer A hA (4*d*q)
  have a₀ := layers 4096
  have a₁ := layers 1024
  have a₂ := layers 256
  have a₃ := layers 64
  have a₄ := layers 16
  have a₅ := layers 4
  have a₆ := layers 1
  have base := mass_base A hA q
  norm_num [Nat.mul_div_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at a₀ a₁ a₂ a₃ a₄ a₅ a₆
  simp only [Nat.mul_comm] at w₁ w₃ w₄ w₁₂ w₁₆ w₄₈ s₁ s₂ ⊢
  omega

theorem finish (H : ∀ A : Finset ℕ, Erdos867.ConsecutiveSumFree A → localCondition A)
    (N : ℕ) (A : Finset ℕ) (hsub : A ⊆ Icc 1 N) (hA : Erdos867.ConsecutiveSumFree A) :
    3840 * A.card ≤ 2547 * N + 3840 * (2 * Nat.log 4 N + 11000) := by
  by_cases hN0 : N = 0
  · subst hN0
    have : A = ∅ := by
      ext x; constructor
      · intro hx; have := mem_Icc.mp (hsub hx); omega
      · simp
    simp [this]
  let q := N/16384+1
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hN : N ≤ 16384*q := by dsimp [q]; omega
  have hqN : q ≤ N := by dsimp [q]; omega
  have hc : mass A (16384*q) = A.card := by
    unfold mass
    rw [filter_eq_self.mpr (fun x hx => (mem_Icc.mp (hsub hx)).2.trans hN)]
  have b := period A hA (H A hA) q hq
  rw [hc] at b
  have hl : Nat.log 4 q ≤ Nat.log 4 N := Nat.log_mono_right hqN
  have hq' : 16384 * q ≤ N + 16384 := by dsimp [q]; omega
  omega

end LTS.U867
