module
public import CyclicDualPhos.Q7ScarceModel
@[expose] public section
namespace CyclicDualPhos.Q5.Physical
open Filter Topology Fraction

theorem scarce_switch {q d : ℝ} (hq : 0 < q) (hu : q ≤ 1) (bad : q < d) :
    ∃ (n : ℕ) (G : Graph (Fin n)) (C : Fin n → Chemistry) (low high ε : ℝ),
      (n = 2 ∨ n = 4) ∧ 0 < low ∧ low < high ∧ 0 < ε ∧
      (∃ i j, i ≠ j ∧ C i = C j ∧ ∀ k, (C k).pair = true ↔ k = i ∨ k = j) ∧
      (∀ i, (C i).pair = true → G.q i = q ∧ (C i).c₁ = 1 ∧ (C i).c₂ = d) ∧
      (∀ i, (C i).pair = false → G.q i = 1) ∧
      ∀ e : ℝ, ∀ he : 0 < e, e < ε →
        G.limits (scalePools C e he) low ∧
        G.expands (scalePools C e he) high ∧
        (∃! z, G.steady (scalePools C e he) high z) ∧
        ∃ f, G.sol (scalePools C e he) high f ∧ ∀ w, ¬ Tendsto f atTop (𝓝 w) := by
  sorry

end CyclicDualPhos.Q5.Physical
