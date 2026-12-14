module
public import CyclicDualPhos.Q5ModeModel

/-! A boundary in the physical equations. No invariant-set, regularity,
eigenvalue, splitting, or time-map hypothesis is imposed on the family. -/
@[expose] public section
namespace CyclicDualPhos.Q5.Physical
open Filter Topology Fraction

theorem physical_escape {ι : Type} [Fintype ι] [Nonempty ι]
    {G : Graph ι} {C : ι → Chemistry} {S : ℝ} (hs : 0 < S)
    (sing : ∀ i, (C i).pair = false → G.q i = 1) (grow : G.expands C S) :
    ¬ G.limits C S ∧ ∃ z f, G.steady C S z ∧ interiorState C z ∧ G.sol C S f ∧
      ¬ Tendsto f atTop (𝓝 z) := by
  sorry

theorem two_totals {q d : ℝ} (hq : 0 < q) (hu : q ≤ 1) (bad : q < d) :
    ∃ (n : ℕ) (G : Graph (Fin n)) (C : Fin n → Chemistry) (low high : ℝ),
      (n = 2 ∨ n = 4) ∧ 0 < low ∧ low < high ∧
      (∃ i j, i ≠ j ∧ C i = C j ∧ ∀ k, (C k).pair = true ↔ k = i ∨ k = j) ∧
      (∀ i, (C i).pair = true → G.q i = q ∧ (C i).c₁ = 1 ∧ (C i).c₂ = d) ∧
      (∀ i, (C i).pair = false → G.q i = 1) ∧
      G.limits C low ∧ ¬ G.limits C high ∧
      ∃ z f, G.steady C high z ∧ interiorState C z ∧ G.sol C high f ∧
        ¬ Tendsto f atTop (𝓝 z) := by
  sorry

theorem universal_iff {q d : ℝ} (hq : 0 < q) (hu : q ≤ 1) (hd : 0 < d) :
    d ≤ q ↔ ∀ (ι : Type) [Fintype ι] [Nonempty ι] (G : Graph ι) (C : ι → Chemistry),
      (∀ i, (C i).pair = false → G.q i = 1) →
      (∀ i, (C i).pair = true → G.q i = q ∧ (C i).c₂ = d * (C i).c₁) →
      ∀ S : ℝ, 0 < S → G.limits C S := by
  sorry

end CyclicDualPhos.Q5.Physical
