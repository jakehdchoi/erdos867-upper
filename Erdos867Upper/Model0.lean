module

public import Erdos867Upper.Model0.Blocks0
public import Erdos867Upper.Model0.Blocks1
public import Erdos867Upper.Model0.Blocks2

@[expose] public section

open Finset
open LTS.Cert867
namespace LTS.U867

theorem model0 {A : Finset ℕ} {b : ℕ} (H : Erdos867.ConsecutiveSumFree A) (hp : b%2=0)
    (h : cost (fun i => (window A i (b+2)).card) < 13) :
    ∀ c ∈ base0, c.any (literal (assignment A b)) = true := by
  intro c hc
  obtain ⟨C,hC,hc'⟩ := List.mem_flatten.mp hc
  have each : ∀ X ∈ [b0_0,b0_1,b0_2,b0_3,b0_4,b0_5,b0_6,b0_7,b0_8,b0_9,b0_10,b0_11,b0_12,b0_13,b0_14,b0_15,b0_16,b0_17,b0_18,b0_19,b0_20,b0_21,b0_22,b0_23,b0_24,b0_25,b0_26,b0_27,b0_28,b0_29,b0_30,b0_31,b0_32,b0_33,b0_34,b0_35,b0_36,b0_37,b0_38,b0_39,b0_40,b0_41,b0_42,b0_43,b0_44,b0_45,b0_46,b0_47,b0_48,b0_49,b0_50,b0_51,b0_52,b0_53,b0_54,b0_55,b0_56,b0_57,b0_58,b0_59], ∀ d ∈ X, d.any (literal (assignment A b)) = true := by
    simp only [List.forall_mem_cons,List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨rules_ok H hp h _ _ v0_0,
      rules_ok H hp h _ _ v0_1,
      rules_ok H hp h _ _ v0_2,
      rules_ok H hp h _ _ v0_3,
      rules_ok H hp h _ _ v0_4,
      rules_ok H hp h _ _ v0_5,
      rules_ok H hp h _ _ v0_6,
      rules_ok H hp h _ _ v0_7,
      rules_ok H hp h _ _ v0_8,
      rules_ok H hp h _ _ v0_9,
      rules_ok H hp h _ _ v0_10,
      rules_ok H hp h _ _ v0_11,
      rules_ok H hp h _ _ v0_12,
      rules_ok H hp h _ _ v0_13,
      rules_ok H hp h _ _ v0_14,
      rules_ok H hp h _ _ v0_15,
      rules_ok H hp h _ _ v0_16,
      rules_ok H hp h _ _ v0_17,
      rules_ok H hp h _ _ v0_18,
      rules_ok H hp h _ _ v0_19,
      rules_ok H hp h _ _ v0_20,
      rules_ok H hp h _ _ v0_21,
      rules_ok H hp h _ _ v0_22,
      rules_ok H hp h _ _ v0_23,
      rules_ok H hp h _ _ v0_24,
      rules_ok H hp h _ _ v0_25,
      rules_ok H hp h _ _ v0_26,
      rules_ok H hp h _ _ v0_27,
      rules_ok H hp h _ _ v0_28,
      rules_ok H hp h _ _ v0_29,
      rules_ok H hp h _ _ v0_30,
      rules_ok H hp h _ _ v0_31,
      rules_ok H hp h _ _ v0_32,
      rules_ok H hp h _ _ v0_33,
      rules_ok H hp h _ _ v0_34,
      rules_ok H hp h _ _ v0_35,
      rules_ok H hp h _ _ v0_36,
      rules_ok H hp h _ _ v0_37,
      rules_ok H hp h _ _ v0_38,
      rules_ok H hp h _ _ v0_39,
      rules_ok H hp h _ _ v0_40,
      rules_ok H hp h _ _ v0_41,
      rules_ok H hp h _ _ v0_42,
      rules_ok H hp h _ _ v0_43,
      rules_ok H hp h _ _ v0_44,
      rules_ok H hp h _ _ v0_45,
      rules_ok H hp h _ _ v0_46,
      rules_ok H hp h _ _ v0_47,
      rules_ok H hp h _ _ v0_48,
      rules_ok H hp h _ _ v0_49,
      rules_ok H hp h _ _ v0_50,
      rules_ok H hp h _ _ v0_51,
      rules_ok H hp h _ _ v0_52,
      rules_ok H hp h _ _ v0_53,
      rules_ok H hp h _ _ v0_54,
      rules_ok H hp h _ _ v0_55,
      rules_ok H hp h _ _ v0_56,
      rules_ok H hp h _ _ v0_57,
      rules_ok H hp h _ _ v0_58,
      rules_ok H hp h _ _ v0_59⟩
  exact each C hC c hc'

end LTS.U867
