module
public import CyclicDualPhos.Q5ModeModel

/-! A genuine failure of convergence on the high-total class. -/
@[expose] public section
namespace CyclicDualPhos.Q5.Physical
open Filter Topology Fraction

theorem no_limit {ι : Type} [Fintype ι] [Nonempty ι]
    {G : Graph ι} {C : ι → Chemistry} {S : ℝ} (hs : 0 < S)
    (sing : ∀ i, (C i).pair = false → G.q i = 1) (grow : G.expands C S) :
    (∃! z, G.steady C S z) ∧ ∃ f, G.sol C S f ∧ ∀ w, ¬ Tendsto f atTop (𝓝 w) := by
  sorry

theorem switch_failure {q d : ℝ} (hq : 0 < q) (hu : q ≤ 1) (bad : q < d) :
    ∃ (n : ℕ) (G : Graph (Fin n)) (C : Fin n → Chemistry) (low high : ℝ),
      (n = 2 ∨ n = 4) ∧ 0 < low ∧ low < high ∧
      (∃ i j, i ≠ j ∧ C i = C j ∧ ∀ k, (C k).pair = true ↔ k = i ∨ k = j) ∧
      (∀ i, (C i).pair = true → G.q i = q ∧ (C i).c₁ = 1 ∧ (C i).c₂ = d) ∧
      (∀ i, (C i).pair = false → G.q i = 1) ∧ G.limits C low ∧
      G.expands C high ∧ (∃! z, G.steady C high z) ∧
      ∃ f, G.sol C high f ∧ ∀ w, ¬ Tendsto f atTop (𝓝 w) := by
  sorry

end CyclicDualPhos.Q5.Physical
