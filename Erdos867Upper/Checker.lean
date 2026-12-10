module

public import Mathlib

/-! A sound bit-set checker for reverse unit propagation. Each clause is stored
as one integer with two bits per atom (positive and negative). The initial
masks are verified once against the signed clauses, and learned masks are
verified by unit propagation using strictly earlier clauses. -/

@[expose] public section

open Finset
namespace LTS.Cert867

def lit (v:ℕ→Bool) (l:ℤ) := if 0<l then v l.natAbs else !(v l.natAbs)
def clauseSat (v:ℕ→Bool) (c:List ℤ) := c.any (lit v)

/-- Fixed-width little-endian packing for compact, independently checkable
input data. The fuel bounds parsing; correctness depends only on the decoded
clauses and the subsequent mathematical refutation. -/
def digits (base:ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | budget+1,n => if n=0 then [] else n%base :: digits base budget (n/base)

abbrev Table := Array (List (List ℤ))

def initAt (B:Table) (i:ℕ) : List ℤ := ((B[i/32]?).getD [])[i%32]?.getD [1,-1]

def block (f:ℕ→Bool) (start:ℕ) (len:ℕ) := (List.range' start len).all f

theorem block_union {f:ℕ→Bool} {s n m:ℕ} (a:block f s n) (b:block f (s+n) m) :
    block f s (n+m) := by
  unfold block at *
  rw [←List.range'_append_1,List.all_append,a,b]
  rfl

theorem init_sound (B:Table) (v:ℕ→Bool) (s:∀ c∈B.toList.flatten,clauseSat v c=true)
    (i:ℕ) : clauseSat v (initAt B i)=true := by
  have taut : clauseSat v [1,-1]=true := by simp [clauseSat,lit]
  unfold initAt
  cases h:B[i/32]? with
  | none => simpa using taut
  | some row =>
    cases g:row[i%32]? with
    | none => simpa [g] using taut
    | some c =>
      simp only [Option.getD_some,g]
      exact s c (List.mem_flatten.mpr ⟨row,Array.mem_toList_iff.mpr (Array.mem_of_getElem? h),
        List.mem_of_getElem? g⟩)


abbrev Masks := ℕ → ℕ
abbrev ProofTable := ℕ → ℕ × ℕ

/-- Extract one variable-length binary word from a block, using packed 16-bit
start and end offsets. No algebraic assumptions on either integer are needed. -/
def packedAt (data offsets i : ℕ) : ℕ :=
  let a := (offsets >>> (24*i)) % 16777216
  let b := (offsets >>> (24*(i+1))) % 16777216
  (data >>> a) % (1 <<< (b-a))

def squeeze (guess back:ℕ→ℕ) (n:ℕ) :=
  let g:=guess n
  if g<65536 ∧ back g=n then g else 65536+n
def expand (back:ℕ→ℕ) (n:ℕ) := if n<65536 then back n else n-65536

theorem inverse (guess back:ℕ→ℕ) (n:ℕ) : expand back (squeeze guess back n)=n := by
  unfold squeeze
  dsimp only
  split
  · rename_i h
    simp [expand,h.1,h.2]
  · simp [expand]

def key (guess back:ℕ→ℕ) (z:ℤ) := 2*squeeze guess back z.natAbs + (if 0<z then 0 else 1)
def literalValue (back:ℕ→ℕ) (v:ℕ→Bool) (j:ℕ) :=
  if j%2=0 then v (expand back (j/2)) else !(v (expand back (j/2)))
def opposite (j:ℕ) := if j%2=0 then j+1 else j-1
def bit (i:ℕ) := 1 <<< i

def word (guess back:ℕ→ℕ) : List ℤ → ℕ
  | [] => 0
  | l::ls => bit (key guess back l) ||| word guess back ls
def bitSat (back:ℕ→ℕ) (v:ℕ→Bool) (c:ℕ) :=
  ∃j,c.testBit j=true ∧ literalValue back v j=true

theorem key_value (guess back:ℕ→ℕ) (v:ℕ→Bool) (z:ℤ) :
    literalValue back v (key guess back z)=lit v z := by
  have eq : (2*squeeze guess back z.natAbs+1)/2=squeeze guess back z.natAbs := by omega
  by_cases h:0<z <;> simp [literalValue,key,lit,h,Nat.add_mod,eq,inverse]
theorem opposite_value (back:ℕ→ℕ) (v:ℕ→Bool) (j:ℕ) :
    literalValue back v (opposite j) = !(literalValue back v j) := by
  unfold literalValue opposite
  split
  · rename_i h
    rw [if_neg (by omega),show (j+1)/2=j/2 by omega]
  · rename_i h
    rw [if_pos (by omega),show (j-1)/2=j/2 by omega,Bool.not_not]

theorem test_bit (i j:ℕ) : (bit i).testBit j = decide (i=j) := by
  simp [bit,Nat.shiftLeft_eq,Nat.testBit_two_pow]

theorem member_bit (guess back:ℕ→ℕ) {l:ℤ} {s:List ℤ} (h:l∈s) : (word guess back s).testBit (key guess back l)=true := by
  induction s with
  | nil => simp at h
  | cons a s ih =>
    rw [word,Nat.testBit_or,test_bit]
    rcases List.mem_cons.mp h with rfl|ht
    · simp
    · simp [ih ht]

theorem word_sat (guess back:ℕ→ℕ) {v:ℕ→Bool} {c:List ℤ} (h:clauseSat v c=true) : bitSat back v (word guess back c) := by
  obtain ⟨l,hl,vh⟩ := List.any_eq_true.mp h
  exact ⟨key guess back l,member_bit guess back hl,(key_value ..).trans vh⟩

def propFast (seen:ℕ) : List (ℕ×ℕ) → Bool
  | [] => false
  | (c,pivot)::cs =>
    let r:=c ^^^ (c &&& seen)
    if r=0 then true else bit pivot == r && propFast (seen ||| bit (opposite pivot)) cs

theorem fast_sound (back:ℕ→ℕ) (v:ℕ→Bool) (cs:List (ℕ×ℕ)) (sat:∀c∈cs,bitSat back v c.1)
    (seen:ℕ) (no:¬bitSat back v seen) (ok:propFast seen cs=true) : False := by
  induction cs generalizing seen with
  | nil => simp [propFast] at ok
  | cons h cs ih =>
    obtain ⟨c,pivot⟩ := h
    obtain ⟨j,cj,tj⟩ := sat (c,pivot) (by simp)
    have js : seen.testBit j=false := by
      cases h:seen.testBit j
      · rfl
      · exact (no ⟨j,h,tj⟩).elim
    let r:=c ^^^ (c &&& seen)
    have jr : r.testBit j=true := by simp [r,cj,js]
    have nz : r≠0 := by intro e;simp [e] at jr
    change (if r=0 then true else bit pivot == r && propFast (seen ||| bit (opposite pivot)) cs)=true at ok
    rw [if_neg nz,Bool.and_eq_true_iff] at ok
    have rr : bit pivot=r := eq_of_beq ok.1
    have idx : pivot=j := of_decide_eq_true ((test_bit ..).symm.trans ((congrArg (fun n:ℕ => n.testBit j) rr).trans jr))
    apply ih (fun z hz => sat z (by simp [hz])) _ _ ok.2
    rintro ⟨b,test,value⟩
    rw [Nat.testBit_or,Bool.or_eq_true_iff,test_bit,decide_eq_true_eq] at test
    rcases test with h|rfl
    · exact no ⟨b,h,value⟩
    · rw [idx,opposite_value,tj] at value
      contradiction

/-- The low fourteen bits encode the trailing-zero count of the mask. -/
def decode (a:ℕ) := (a/16384) <<< (a%16384)
def baseMask (S:Masks) (i:ℕ) := decode (S i)

def baseOk (guess back:ℕ→ℕ) (B:Table) (S:Masks) (i:ℕ) :=
  word guess back (initAt B i) == baseMask S i

def getMask (S:Masks) (n:ℕ) (R:ProofTable) (j:ℕ) :=
  if j<n then baseMask S j else decode (R (j-n)).1

def okFast (S:Masks) (n:ℕ) (R:ProofTable) (i:ℕ) : Bool :=
  let r:=R i
  let ids:=digits 1099511627776 1024 r.2
  ids.all (fun j => j%65536-1<n+i) && propFast (decode r.1)
    (ids.map (fun j => (getMask S n R (j%65536-1),j/65536)))

theorem finalFast (guess back:ℕ→ℕ) (B:Table) (S:Masks) (n:ℕ) (R:ProofTable) (last:ℕ)
    (initial:block (baseOk guess back B S) 0 n)
    (ok:block (okFast S n R) 0 (last+1)) (empty:(R last).1=0)
    (v:ℕ→Bool) (sat:∀c∈B.toList.flatten,clauseSat v c=true) : False := by
  have base (j:ℕ) (hj:j<n) : bitSat back v (baseMask S j) := by
    have okj := List.all_eq_true.mp initial j (List.mem_range'_1.mpr (by omega))
    have e : word guess back (initAt B j) = baseMask S j := eq_of_beq okj
    exact e ▸ word_sat guess back (init_sound B v sat j)
  have all (i:ℕ) (hi:i ≤ last) : bitSat back v (decode (R i).1) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have valid := List.all_eq_true.mp ok i (List.mem_range'_1.mpr (by omega))
      obtain ⟨bounds,prop⟩ := Bool.and_eq_true_iff.mp valid
      by_contra no
      apply fast_sound back v _ _ _ no prop
      intro c hc
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
      have small : j%65536-1<n+i := of_decide_eq_true (List.all_eq_true.mp bounds j hj)
      dsimp only
      unfold getMask
      split
      · rename_i h;exact base _ h
      · exact ih _ (by omega) (by omega)
  obtain ⟨j,bad,_⟩ := all last (by rfl)
  simp [empty,decode] at bad

end LTS.Cert867
