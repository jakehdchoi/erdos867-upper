module

public import Erdos867Upper.Model1.Blocks0
public import Erdos867Upper.Model1.Blocks1
public import Erdos867Upper.Model1.Blocks2

@[expose] public section

open Finset
open LTS.Cert867
namespace LTS.U867

theorem model1 {A : Finset ℕ} {b : ℕ} (H : Erdos867.ConsecutiveSumFree A) (hp : b%2=1)
    (h : cost (fun i => (window A i (b+2)).card) < 13) :
    ∀ c ∈ base1, c.any (literal (assignment A b)) = true := by
  intro c hc
  obtain ⟨C,hC,hc'⟩ := List.mem_flatten.mp hc
  have each : ∀ X ∈ [b1_0,b1_1,b1_2,b1_3,b1_4,b1_5,b1_6,b1_7,b1_8,b1_9,b1_10,b1_11,b1_12,b1_13,b1_14,b1_15,b1_16,b1_17,b1_18,b1_19,b1_20,b1_21,b1_22,b1_23,b1_24,b1_25,b1_26,b1_27,b1_28,b1_29,b1_30,b1_31,b1_32,b1_33,b1_34,b1_35,b1_36,b1_37,b1_38,b1_39,b1_40,b1_41,b1_42,b1_43,b1_44,b1_45,b1_46,b1_47,b1_48,b1_49,b1_50,b1_51,b1_52,b1_53,b1_54,b1_55,b1_56,b1_57,b1_58,b1_59], ∀ d ∈ X, d.any (literal (assignment A b)) = true := by
    simp only [List.forall_mem_cons,List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨rules_ok H hp h _ _ v1_0,
      rules_ok H hp h _ _ v1_1,
      rules_ok H hp h _ _ v1_2,
      rules_ok H hp h _ _ v1_3,
      rules_ok H hp h _ _ v1_4,
      rules_ok H hp h _ _ v1_5,
      rules_ok H hp h _ _ v1_6,
      rules_ok H hp h _ _ v1_7,
      rules_ok H hp h _ _ v1_8,
      rules_ok H hp h _ _ v1_9,
      rules_ok H hp h _ _ v1_10,
      rules_ok H hp h _ _ v1_11,
      rules_ok H hp h _ _ v1_12,
      rules_ok H hp h _ _ v1_13,
      rules_ok H hp h _ _ v1_14,
      rules_ok H hp h _ _ v1_15,
      rules_ok H hp h _ _ v1_16,
      rules_ok H hp h _ _ v1_17,
      rules_ok H hp h _ _ v1_18,
      rules_ok H hp h _ _ v1_19,
      rules_ok H hp h _ _ v1_20,
      rules_ok H hp h _ _ v1_21,
      rules_ok H hp h _ _ v1_22,
      rules_ok H hp h _ _ v1_23,
      rules_ok H hp h _ _ v1_24,
      rules_ok H hp h _ _ v1_25,
      rules_ok H hp h _ _ v1_26,
      rules_ok H hp h _ _ v1_27,
      rules_ok H hp h _ _ v1_28,
      rules_ok H hp h _ _ v1_29,
      rules_ok H hp h _ _ v1_30,
      rules_ok H hp h _ _ v1_31,
      rules_ok H hp h _ _ v1_32,
      rules_ok H hp h _ _ v1_33,
      rules_ok H hp h _ _ v1_34,
      rules_ok H hp h _ _ v1_35,
      rules_ok H hp h _ _ v1_36,
      rules_ok H hp h _ _ v1_37,
      rules_ok H hp h _ _ v1_38,
      rules_ok H hp h _ _ v1_39,
      rules_ok H hp h _ _ v1_40,
      rules_ok H hp h _ _ v1_41,
      rules_ok H hp h _ _ v1_42,
      rules_ok H hp h _ _ v1_43,
      rules_ok H hp h _ _ v1_44,
      rules_ok H hp h _ _ v1_45,
      rules_ok H hp h _ _ v1_46,
      rules_ok H hp h _ _ v1_47,
      rules_ok H hp h _ _ v1_48,
      rules_ok H hp h _ _ v1_49,
      rules_ok H hp h _ _ v1_50,
      rules_ok H hp h _ _ v1_51,
      rules_ok H hp h _ _ v1_52,
      rules_ok H hp h _ _ v1_53,
      rules_ok H hp h _ _ v1_54,
      rules_ok H hp h _ _ v1_55,
      rules_ok H hp h _ _ v1_56,
      rules_ok H hp h _ _ v1_57,
      rules_ok H hp h _ _ v1_58,
      rules_ok H hp h _ _ v1_59⟩
  exact each C hC c hc'

end LTS.U867
