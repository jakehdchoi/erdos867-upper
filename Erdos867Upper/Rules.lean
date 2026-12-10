module

public import Erdos867Upper.Layer

@[expose] public section

open Finset
namespace LTS.U867

def literal (v : ℕ → Bool) (z : ℤ) : Bool :=
  if 0 < z then v z.natAbs else !(v z.natAbs)

def key (hole : Bool) (i s : ℕ) : ℕ :=
  (if hole then 16384 else 0) + 256*i+s+1

def pos (hole : Bool) (i s : ℕ) : ℤ := key hole i s

def offsets (a n mask : ℕ) : Finset ℕ :=
  (Ico a (a+n)).filter (fun x => mask.testBit (x-a))

theorem run_forbid {A : Finset ℕ} (H : Erdos867.ConsecutiveSumFree A)
    (b i a n mask : ℕ) (hs : 2 ≤ (offsets a n mask).card)
    (bits : ∀ s, a ≤ s → s<a+n → (i*b+s∈A ↔ s∈offsets a n mask)) :
    (offsets a n mask).card*i*b + (∑ s ∈ offsets a n mask,s) ∉ A := by
  let S := offsets a n mask
  let f (s : ℕ) := i*b+s
  have inj : Function.Injective f := by intro x y h; dsimp [f] at h; omega
  have hn : 0<n := by
    by_contra! hn
    have : n=0 := by omega
    simp [this,offsets] at hs
  have eqn : Icc (i*b+a) (i*b+a+n-1) ∩ A = S.image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨hm,hn'⟩,hx⟩ := (mem_Icc.and Iff.rfl).mp (mem_inter.mp hx)
      have e : i*b+(x-i*b)=x := by omega
      refine mem_image.mpr ⟨x-i*b,(bits _ (by omega) (by omega)).mp (e.symm ▸ hx),e⟩
    · intro hx
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      have hh := mem_Ico.mp (mem_filter.mp hs).1
      exact mem_inter.mpr ⟨mem_Icc.mpr ⟨by dsimp [f]; omega,by dsimp [f]; omega⟩,
        (bits _ hh.1 hh.2).mpr hs⟩
  have hc := H (i*b+a) (i*b+a+n-1)
  rw [eqn,card_image_of_injective _ inj, sum_image (fun _ _ _ _ h => inj h)] at hc
  have he : ∑ s ∈ S, f s = S.card*i*b+∑ s ∈ S,s := by
    change (∑ s ∈ S, (i*b+s)) = _
    rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_assoc]
  rw [he] at hc
  exact hc hs



def cost (f : ℕ → ℕ) : ℕ := 3*f 1+5*(f 3+f 4+f 12+f 16+f 48)

/-! Sequential hole counters. List 0 is window 1, list 1 is windows 3, 4, 12, 16, 48
in this order; the m-th entry is a (row, offset) pair. -/

def elem (t m : ℕ) : ℕ × ℕ :=
  if t = 0 then (1, m) else
  if m < 9 then (3, m+2) else if m < 20 then (4, m-9+3) else if m < 47 then (12, m-20+11)
  else if m < 82 then (16, m-47+15) else (48, m-82+47)

def clen (t : ℕ) : ℕ := if t = 0 then 5 else 181

noncomputable def cnt (A : Finset ℕ) (b t j : ℕ) : ℕ := by
  classical exact ((range j).filter (fun m => Hole A ((elem t m).1*b + (elem t m).2))).card

def ckey (t j k : ℕ) : ℕ := 40000 + 8192*t + 8*j + k

def cpos (t j k : ℕ) : ℤ := ckey t j k

noncomputable def assignment (A : Finset ℕ) (b x : ℕ) : Bool := by
  classical
  let n := (x-1)%16384/256*b + (x-1)%256
  exact if x ≤ 16384 then decide (n∈A) else if x ≤ 32768 then decide (Hole A n)
    else decide ((x-40000)%8 ≤ cnt A b ((x-40000)/8192) ((x-40000)%8192/8))

theorem atKey (A : Finset ℕ) (b i s : ℕ) (hi : i<64) (hs : s<256) (k : Bool) :
    assignment A b (key k i s) =
      (if k then @decide (Hole A (i*b+s)) (Classical.propDecidable _) else decide (i*b+s∈A)) := by
  cases k <;> unfold assignment key <;> dsimp
  · have e : (256*i+s)%16384/256 = i := by omega
    simp [e, Nat.mod_eq_of_lt hs, show 256*i+s+1 ≤ 16384 by omega]
  · have e : (16384+256*i+s)%16384/256 = i := by omega
    have f : (16384+256*i+s)%256 = s := by omega
    simp [e,f,show ¬16384+256*i+s+1 ≤ 16384 by omega, show 16384+256*i+s+1 ≤ 32768 by omega]

theorem atCKey (A : Finset ℕ) (b t j k : ℕ) (ht : t ≤ 1) (hj : j < 1000) (hk : k < 8) :
    assignment A b (ckey t j k) = @decide (k ≤ cnt A b t j) (Classical.propDecidable _) := by
  unfold assignment ckey
  dsimp
  have e₁ : (40000 + 8192*t + 8*j + k - 40000) % 8 = k := by omega
  have e₂ : (40000 + 8192*t + 8*j + k - 40000) / 8192 = t := by omega
  have e₃ : (40000 + 8192*t + 8*j + k - 40000) % 8192 / 8 = j := by omega
  simp [e₁, e₂, e₃, show ¬ 40000 + 8192*t + 8*j + k ≤ 16384 by omega,
    show ¬ 40000 + 8192*t + 8*j + k ≤ 32768 by omega]

theorem pos_pos (k : Bool) (i s : ℕ) : 0 < pos k i s := by
  dsimp [pos,key]; positivity

theorem cpos_pos (t j k : ℕ) : 0 < cpos t j k := by
  dsimp [cpos,ckey]; positivity

theorem valPos (A : Finset ℕ) (b i s : ℕ) (hi : i<64) (hs : s<256) (k : Bool) :
    literal (assignment A b) (pos k i s) = true ↔ (if k then Hole A (i*b+s) else i*b+s∈A) := by
  rw [literal,if_pos (pos_pos ..)]
  change assignment A b (key k i s) = true ↔ _
  rw [atKey _ _ _ _ hi hs]
  cases k <;> simp

theorem valNeg (A : Finset ℕ) (b i s : ℕ) (hi : i<64) (hs : s<256) (k : Bool) :
    literal (assignment A b) (-pos k i s) = true ↔ ¬(if k then Hole A (i*b+s) else i*b+s∈A) := by
  have e : literal (assignment A b) (-pos k i s) = !(literal (assignment A b) (pos k i s)) := by
    simp [literal,pos_pos,Int.natAbs_neg,(pos_pos k i s).le]
  rw [e,← valPos A b i s hi hs k]
  cases literal (assignment A b) (pos k i s) <;> simp

theorem valCPos (A : Finset ℕ) (b t j k : ℕ) (ht : t ≤ 1) (hj : j < 1000) (hk : k < 8) :
    literal (assignment A b) (cpos t j k) = true ↔ k ≤ cnt A b t j := by
  rw [literal,if_pos (cpos_pos ..)]
  change assignment A b (ckey t j k) = true ↔ _
  rw [atCKey _ _ _ _ _ ht hj hk]
  simp

theorem valCNeg (A : Finset ℕ) (b t j k : ℕ) (ht : t ≤ 1) (hj : j < 1000) (hk : k < 8) :
    literal (assignment A b) (-cpos t j k) = true ↔ ¬ k ≤ cnt A b t j := by
  have e : literal (assignment A b) (-cpos t j k) = !(literal (assignment A b) (cpos t j k)) := by
    simp [literal,cpos_pos,Int.natAbs_neg,(cpos_pos t j k).le]
  rw [e,← valCPos A b t j k ht hj hk]
  cases literal (assignment A b) (cpos t j k) <;> simp

theorem cnt_succ (A : Finset ℕ) (b t j : ℕ) :
    cnt A b t (j+1) = cnt A b t j +
      (@ite _ (Hole A ((elem t j).1*b + (elem t j).2)) (Classical.propDecidable _) 1 0) := by
  classical
  unfold cnt
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

theorem block_le (A : Finset ℕ) (b i lo a len : ℕ) (hlo : i ≤ lo+1) (hhi : lo+len ≤ 3*i+2)
    (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ m, a ≤ m → m < a+len → (P m ↔ Hole A (i*b + (m-a+lo)))) :
    ((Ico a (a+len)).filter P).card ≤ (window A i (b+2)).card := by
  classical
  apply card_le_card_of_injOn (fun m => i*b + (m-a+lo))
  · intro m hm
    have hm' := mem_filter.mp hm
    have hr := mem_Ico.mp hm'.1
    have e : i*(b+2) = i*b + 2*i := by ring
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, (hP m hr.1 hr.2).mp hm'.2⟩
    · show i*(b+2)-(i+1) ≤ i*b+(m-a+lo)
      rw [e]; omega
    · show i*b+(m-a+lo) ≤ i*(b+2)+(i+1)
      rw [e]; omega
  · intro x hx y hy hxy
    have := mem_Ico.mp (mem_filter.mp hx).1
    have := mem_Ico.mp (mem_filter.mp hy).1
    simp only at hxy
    omega

theorem cnt0_le (A : Finset ℕ) (b : ℕ) : cnt A b 0 5 ≤ (window A 1 (b+2)).card := by
  classical
  unfold cnt
  rw [range_eq_Ico]
  have := block_le A b 1 0 0 5 (by omega) (by omega)
    (fun m => Hole A ((elem 0 m).1*b + (elem 0 m).2)) (by intro m _ _; simp [elem])
  convert this

theorem cnt1_le (A : Finset ℕ) (b : ℕ) :
    cnt A b 1 181 ≤ (window A 3 (b+2)).card + (window A 4 (b+2)).card +
      (window A 12 (b+2)).card + (window A 16 (b+2)).card + (window A 48 (b+2)).card := by
  classical
  unfold cnt
  let P := fun m => Hole A ((elem 1 m).1*b + (elem 1 m).2)
  have split : range 181 = Ico 0 9 ∪ Ico 9 20 ∪ Ico 20 47 ∪ Ico 47 82 ∪ Ico 82 181 := by
    ext m; simp only [mem_range, mem_union, mem_Ico]; omega
  have h₃ := block_le A b 3 2 0 9 (by omega) (by omega) P (by
    intro m h₁ h₂; simp only [P, elem]; simp [show m < 9 by omega])
  have h₄ := block_le A b 4 3 9 11 (by omega) (by omega) P (by
    intro m h₁ h₂; simp only [P, elem]
    simp [show ¬ m < 9 by omega, show m < 20 by omega])
  have h₁₂ := block_le A b 12 11 20 27 (by omega) (by omega) P (by
    intro m h₁ h₂; simp only [P, elem]
    simp [show ¬ m < 9 by omega, show ¬ m < 20 by omega, show m < 47 by omega])
  have h₁₆ := block_le A b 16 15 47 35 (by omega) (by omega) P (by
    intro m h₁ h₂; simp only [P, elem]
    simp [show ¬ m < 9 by omega, show ¬ m < 20 by omega, show ¬ m < 47 by omega,
      show m < 82 by omega])
  have h₄₈ := block_le A b 48 47 82 99 (by omega) (by omega) P (by
    intro m h₁ h₂; simp only [P, elem]
    simp [show ¬ m < 9 by omega, show ¬ m < 20 by omega, show ¬ m < 47 by omega,
      show ¬ m < 82 by omega])
  change ((range 181).filter P).card ≤ _
  rw [split, filter_union, filter_union, filter_union, filter_union]
  calc _ ≤ _ := card_union_le _ _
    _ ≤ _ := by
      have u₁ := card_union_le ((Ico 0 9).filter P ∪ (Ico 9 20).filter P ∪ (Ico 20 47).filter P)
        ((Ico 47 82).filter P)
      have u₂ := card_union_le ((Ico 0 9).filter P ∪ (Ico 9 20).filter P) ((Ico 20 47).filter P)
      have u₃ := card_union_le ((Ico 0 9).filter P) ((Ico 9 20).filter P)
      simp only [show (0:ℕ)+9 = 9 by rfl, show (9:ℕ)+11 = 20 by rfl, show (20:ℕ)+27 = 47 by rfl,
        show (47:ℕ)+35 = 82 by rfl, show (82:ℕ)+99 = 181 by rfl] at h₃ h₄ h₁₂ h₁₆ h₄₈
      omega

inductive Rule where
  | run (i a n mask : ℕ)
  | adj (i a : ℕ)
  | even (i a : ℕ)
  | lift (i a k : ℕ)
  | cell (i s : ℕ)
  | mono (t j k : ℕ)
  | hit (t j k : ℕ)
  | forbid (m : ℕ)

def Rule.raw : Rule → List ℤ
  | .run i a n mask =>
    ((List.range' a n).map (fun s =>
      if mask.testBit (s-a) then -pos false i s else pos false i s)) ++
      [-pos false ((offsets a n mask).card*i) (∑ s ∈ offsets a n mask, s)]
  | .adj i a => [pos false i a, pos false i (a+1),pos true i a,pos true i (a+1)]
  | .even i a => [pos false i a, pos false i (a+2),pos true i a,pos true i (a+2)]
  | .lift i a k =>
    [pos false (2*i) (2*a+1),pos false (2*i) (2*a+3),
     pos true (2*i) (2*a+1),pos true (2*i) (2*a+3),pos false i (a+k)]
  | .cell i s => [-pos false i s, -pos true i s]
  | .mono t j k => [-cpos t j k, cpos t (j+1) k]
  | .hit t j k =>
    if k = 0 then [-pos true (elem t j).1 (elem t j).2, cpos t (j+1) 1]
    else [-pos true (elem t j).1 (elem t j).2, -cpos t j k, cpos t (j+1) (k+1)]
  | .forbid m =>
    if m = 0 then [-cpos 1 181 3] else if m = 1 then [-cpos 0 5 1, -cpos 1 181 2]
    else if m = 2 then [-cpos 0 5 3, -cpos 1 181 1] else [-cpos 0 5 5]

/-- Insertion into a list sorted by `≤`; the same recursion as `List.orderedInsert`,
restated here so that the kernel can unfold it from importing modules. -/
def insertLe (a : ℤ) : List ℤ → List ℤ
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: insertLe a l

/-- Insertion sort by `≤`; the same recursion as `List.insertionSort`. -/
def sortLe : List ℤ → List ℤ
  | [] => []
  | b :: l => insertLe b (sortLe l)

theorem insertLe_eq (a : ℤ) (l : List ℤ) : insertLe a l = l.orderedInsert (· ≤ ·) a := by
  induction l with
  | nil => simp only [insertLe, List.orderedInsert_nil]
  | cons b l ih => simp only [insertLe, List.orderedInsert_cons, ih]

theorem sortLe_eq (l : List ℤ) : sortLe l = l.insertionSort (· ≤ ·) := by
  induction l with
  | nil => simp only [sortLe, List.insertionSort_nil]
  | cons b l ih => simp only [sortLe, List.insertionSort_cons, ih, insertLe_eq]

theorem mem_sortLe {z : ℤ} {l : List ℤ} : z ∈ sortLe l ↔ z ∈ l := by
  rw [sortLe_eq]; exact List.mem_insertionSort _

def Rule.clause (r : Rule) : List ℤ := sortLe r.raw

def Rule.valid (par : ℕ) : Rule → Bool
  | .run i a n mask =>
    let S := offsets a n mask
    decide (i<64 ∧ a+n≤256 ∧ 2≤S.card ∧ S.card*i<64 ∧ (∑ s ∈ S,s)<256)
  | .adj i a => decide (i<64 ∧ a+1<256)
  | .even i a => decide (i<64 ∧ a+2<256 ∧ (i*par+a)%2=0)
  | .lift i a k => decide (2*i<64 ∧ 2*a+3<256 ∧ k≤2)
  | .cell i s => decide (i<64 ∧ s<256)
  | .mono t j k => decide (t ≤ 1 ∧ j+1 < 1000 ∧ k < 8)
  | .hit t j k => decide (t ≤ 1 ∧ j+1 < 1000 ∧ k+1 < 8 ∧ (elem t j).1 < 64 ∧ (elem t j).2 < 256)
  | .forbid m => decide (m ≤ 3)

theorem rule_sound {A : Finset ℕ} (H : Erdos867.ConsecutiveSumFree A) (b par : ℕ)
    (hp : b%2=par) (hbudget : cost (fun i => (window A i (b+2)).card) < 13)
    (r : Rule) (hr : r.valid par = true) :
    r.clause.any (literal (assignment A b)) = true := by
  classical
  by_contra bad
  have hx (z : ℤ) (hz : z ∈ r.raw) : ¬ literal (assignment A b) z = true :=
    fun h => bad (List.any_eq_true.mpr ⟨z,mem_sortLe.mpr hz,h⟩)
  have hpos (k : Bool) (i s : ℕ) (hi : i<64) (hs : s<256) (h : pos k i s ∈ r.raw) :
      ¬(if k then Hole A (i*b+s) else i*b+s ∈ A) :=
    fun hv => hx _ h ((valPos A b i s hi hs k).mpr hv)
  have hneg (k : Bool) (i s : ℕ) (hi : i<64) (hs : s<256) (h : -pos k i s ∈ r.raw) :
      (if k then Hole A (i*b+s) else i*b+s ∈ A) := by
    by_contra hv
    exact hx _ h ((valNeg A b i s hi hs k).mpr hv)
  have cposF (t j k : ℕ) (ht : t ≤ 1) (hj : j < 1000) (hk : k < 8) (h : cpos t j k ∈ r.raw) :
      ¬ k ≤ cnt A b t j :=
    fun hv => hx _ h ((valCPos A b t j k ht hj hk).mpr hv)
  have cnegF (t j k : ℕ) (ht : t ≤ 1) (hj : j < 1000) (hk : k < 8) (h : -cpos t j k ∈ r.raw) :
      k ≤ cnt A b t j := by
    by_contra hv
    exact hx _ h ((valCNeg A b t j k ht hj hk).mpr hv)
  have forced (i s : ℕ) (hi : i<64) (hs : s<256)
      (h₁ : pos false i s ∈ r.raw) (h₂ : pos true i s ∈ r.raw) : Forced A (i*b+s) := by
    by_contra hf
    exact hpos true i s hi hs h₂ ⟨hpos false i s hi hs h₁,hf⟩
  have c0 := cnt0_le A b
  have c1 := cnt1_le A b
  unfold cost at hbudget
  beta_reduce at hbudget
  cases r with
  | run i a n mask =>
    obtain ⟨hi,hbound,hcard,hout,hout'⟩ := of_decide_eq_true hr
    have hb (s : ℕ) (h₁ : a ≤ s) (h₂ : s<a+n) :
        i*b+s ∈ A ↔ s ∈ offsets a n mask := by
      have hl : s ∈ List.range' a n := List.mem_range'_1.mpr ⟨h₁,h₂⟩
      have hm : (if mask.testBit (s-a) then -pos false i s else pos false i s) ∈
          (Rule.run i a n mask).raw := List.mem_append_left _ (List.mem_map_of_mem hl)
      cases hv : mask.testBit (s-a) with
      | true =>
        simp only [hv,if_true] at hm
        have hs : i*b+s ∈ A := hneg false i s hi (by omega) hm
        simp [offsets,hs,hv,h₁,h₂]
      | false =>
        simp only [hv,Bool.false_eq_true,if_false] at hm
        have hs : i*b+s ∉ A := hpos false i s hi (by omega) hm
        simp [offsets,hs,hv]
    have hs := hneg false _ _ hout hout' (by simp [Rule.raw])
    exact run_forbid H b i a n mask hcard hb hs
  | adj i a =>
    obtain ⟨hi,hs⟩ := of_decide_eq_true hr
    have h₁ := forced i a hi (by omega) (by simp [Rule.raw]) (by simp [Rule.raw])
    have h₂ := forced i (a+1) hi hs (by simp [Rule.raw]) (by simp [Rule.raw])
    exact not_adjacent_forced h₁ (by simpa only [Nat.add_assoc] using h₂)
  | even i a =>
    obtain ⟨hi,hs,he⟩ := of_decide_eq_true hr
    have h₁ := forced i a hi (by omega) (by simp [Rule.raw]) (by simp [Rule.raw])
    have h₂ := forced i (a+2) hi hs (by simp [Rule.raw]) (by simp [Rule.raw])
    obtain ⟨u,hu,_⟩ := two_apart h₁ (by simpa only [Nat.add_assoc] using h₂)
    have hmod : (i*b+a)%2=(i*par+a)%2 := by simp only [Nat.add_mod,Nat.mul_mod,← hp,Nat.mod_mod]
    omega
  | lift i a k =>
    obtain ⟨hi,hs,hk⟩ := of_decide_eq_true hr
    have h₁ := forced (2*i) (2*a+1) hi (by omega) (by simp [Rule.raw]) (by simp [Rule.raw])
    have h₂ := forced (2*i) (2*a+3) hi hs (by simp [Rule.raw]) (by simp [Rule.raw])
    obtain ⟨u,hu,hv₀,hv₁,hv₂⟩ := two_apart h₁ (by simpa only [Nat.add_assoc] using h₂)
    have hno : i*b+(a+k) ∉ A := hpos false i (a+k) (by omega) (by omega) (by simp [Rule.raw])
    have heq : u=i*b+a := by rw [Nat.mul_assoc] at hu; omega
    subst u
    interval_cases k <;> simp_all [Nat.add_assoc]
  | cell i s =>
    obtain ⟨hi,hs⟩ := of_decide_eq_true hr
    have h₁ := hneg false i s hi hs (by simp [Rule.raw])
    have h₂ := hneg true i s hi hs (by simp [Rule.raw])
    simp only [Bool.false_eq_true, if_false, if_true] at h₁ h₂
    exact h₂.1 h₁
  | mono t j k =>
    obtain ⟨ht,hj,hk⟩ := of_decide_eq_true hr
    have h₁ := cnegF t j k ht (by omega) hk (by simp [Rule.raw])
    have h₂ := cposF t (j+1) k ht hj hk (by simp [Rule.raw])
    have e : cnt A b t j ≤ cnt A b t (j+1) := by rw [cnt_succ]; exact Nat.le_add_right _ _
    omega
  | hit t j k =>
    obtain ⟨ht,hj,hk,hi,hs⟩ := of_decide_eq_true hr
    have hh : Hole A ((elem t j).1*b + (elem t j).2) := by
      have := hneg true (elem t j).1 (elem t j).2 hi hs (by
        by_cases k0 : k = 0 <;> simp [Rule.raw, k0])
      simpa using this
    have e := cnt_succ A b t j
    rw [if_pos hh] at e
    by_cases k0 : k = 0
    · subst k0
      have h₂ := cposF t (j+1) 1 ht hj (by omega) (by simp [Rule.raw])
      omega
    · have h₁ := cnegF t j k ht (by omega) (by omega) (by simp [Rule.raw, k0])
      have h₂ := cposF t (j+1) (k+1) ht hj hk (by simp [Rule.raw, k0])
      omega
  | forbid m =>
    have hm := of_decide_eq_true hr
    have cA (k : ℕ) (hk : k < 8) (h : -cpos 0 5 k ∈ (Rule.forbid m).raw) : k ≤ cnt A b 0 5 :=
      cnegF 0 5 k (by omega) (by omega) hk h
    have cB (k : ℕ) (hk : k < 8) (h : -cpos 1 181 k ∈ (Rule.forbid m).raw) : k ≤ cnt A b 1 181 :=
      cnegF 1 181 k (by omega) (by omega) hk h
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl|rfl|rfl|rfl
    · have := cB 3 (by omega) (by simp [Rule.raw]); omega
    · have := cA 1 (by omega) (by simp [Rule.raw])
      have := cB 2 (by omega) (by simp [Rule.raw]); omega
    · have := cA 3 (by omega) (by simp [Rule.raw])
      have := cB 1 (by omega) (by simp [Rule.raw]); omega
    · have := cA 5 (by omega) (by simp [Rule.raw]); omega

theorem rules_ok {A : Finset ℕ} {b par : ℕ} (H : Erdos867.ConsecutiveSumFree A)
    (hp : b%2=par) (h : cost (fun i => (window A i (b+2)).card) < 13) (rs : List Rule) (C : List (List ℤ))
    (good : (rs.all (Rule.valid par) && (rs.map Rule.clause == C)) = true) :
    ∀ c ∈ C, c.any (literal (assignment A b)) = true := by
  obtain ⟨h0,e⟩ := Bool.and_eq_true_iff.mp good
  intro c hc
  rw [← LawfulBEq.eq_of_beq e] at hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  exact rule_sound H b par hp h r (List.all_eq_true.mp h0 r hr)

end LTS.U867
