module

public import Erdos867Upper.Cert1.Data

@[expose] public section

open Finset
namespace LTS.Cert867

theorem step1_300 : block good1 2400 8 := by decide +kernel
theorem step1_301 : block good1 2408 8 := by decide +kernel
theorem step1_302 : block good1 2416 6 := by decide +kernel

end LTS.Cert867
