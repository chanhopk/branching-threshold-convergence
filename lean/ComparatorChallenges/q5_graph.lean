module
public import CyclicDualPhos.Q5GraphModel

/-! Physical guarantee without prescribed stationary weights or a solution hypothesis. -/
@[expose] public section
namespace CyclicDualPhos.Q5.Physical
open Fraction

theorem graph_limits {ι : Type} [Fintype ι] [Nonempty ι] (G : Graph ι) (C : ι → Chemistry)
    {S : ℝ} (hs : 0 < S) (sing : ∀ i, (C i).pair = false → G.q i = 1)
    (test : ∀ i, (C i).pair = true →
      (C i).c₂ ≤ G.q i * (C i).c₁ ∨
      (C i).c₂ * S < G.q i * (C i).c₁ * ((C i).J + S)) :
    G.limits C S := by
  sorry

end CyclicDualPhos.Q5.Physical
