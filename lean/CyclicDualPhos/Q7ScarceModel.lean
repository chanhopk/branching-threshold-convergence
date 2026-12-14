module
public import CyclicDualPhos.Q5ModeModel
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Physical
open Fraction
/-- Change pool totals only, with the same positive multiplier on all modules. -/
def scalePools {ι : Type} (C : ι → Chemistry) (e : ℝ) (he : 0 < e) (i : ι) : Chemistry :=
  { C i with T := e * (C i).T, ht := mul_pos he (C i).ht }
end CyclicDualPhos.Q5.Physical
