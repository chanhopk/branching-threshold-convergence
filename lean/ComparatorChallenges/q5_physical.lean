module
public import CyclicDualPhos.Q5PhysicalModel

/-! Targets on the entire closed physical class. -/
@[expose] public section
namespace CyclicDualPhos.Q5.Physical
open Fraction
variable {ι : Type} [Fintype ι] [Nonempty ι] (R : Routing ι) (C : ι → Chemistry)
  {S : ℝ}

theorem physical_order (hs : 0 < S) (sing : ∀ i, (C i).pair = false → R.q i = 1)
    (ord : ∀ i, (C i).pair = true → (C i).c₂ ≤ R.q i * (C i).c₁) :
    Limits R C S := by
  sorry

theorem physical_load (hs : 0 < S) (sing : ∀ i, (C i).pair = false → R.q i = 1)
    (small : ∀ i, (C i).pair = true →
      (C i).c₂ * S < R.q i * (C i).c₁ * ((C i).J + S)) :
    Limits R C S := by
  sorry

end CyclicDualPhos.Q5.Physical
