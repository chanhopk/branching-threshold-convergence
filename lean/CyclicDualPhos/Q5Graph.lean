module
public import CyclicDualPhos.Q5GraphModel
public import CyclicDualPhos.Q5Physical
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Obtain the stationary weights from ordinary routing fractions. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Physical
open Fraction Matrix

theorem weights {ι : Type} [Fintype ι] [Nonempty ι] (W : ι → ι → ℝ)
    (nn : ∀ i j, 0 ≤ W i j) (tot : ∀ j, (∑ i, W i j) = 1)
    (reach : ∀ j i, Relation.ReflTransGen (fun a b => 0 < W b a) j i) :
    ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ (∀ i, ∑ j, W i j * p j = p i) := by
  classical
  let M : Matrix ι ι ℝ := Matrix.of W
  have left : (1 : ι → ℝ) ᵥ* (M - 1) = 0 := by
    rw [vecMul_sub,vecMul_one,sub_eq_zero]
    funext j
    simp [vecMul,dotProduct,M,tot]
  obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (Matrix.exists_vecMul_eq_zero_iff.mp ⟨_,one_ne_zero,left⟩)
  rw [sub_mulVec,one_mulVec,sub_eq_zero] at h
  let p := fun i => |v i|
  have non (i : ι) : 0 ≤ p i := abs_nonneg _
  have part (i) : p i ≤ ∑ j, W i j * p j := by
    have e : v i = ∑ j, W i j * v j := congrFun h.symm i
    change |v i| ≤ _
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul,abs_of_nonneg (nn i j)]
  have hz : (∑ i, ((∑ j, W i j * p j) - p i)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp_rw [← Finset.sum_mul,tot,one_mul]
    exact sub_self _
  have fix (i : ι) : (∑ j, W i j * p j) = p i :=
    sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sub_nonneg.mpr (part j))).mp hz i (Finset.mem_univ i))
  have some_pos : ∃ j, 0 < p j := by
    by_contra! fail
    apply hv
    funext i
    exact abs_eq_zero.mp (le_antisymm (fail i) (non i))
  obtain ⟨j,hj⟩ := some_pos
  refine ⟨p,fun i => ?_,fix⟩
  induction reach j i with
  | refl => exact hj
  | @tail b c _ bc hb =>
    rw [← fix c]
    exact (mul_pos bc hb).trans_le (Finset.single_le_sum (f := fun l => W c l * p l)
      (fun l _ => mul_nonneg (nn c l) (non l)) (Finset.mem_univ b))

theorem routed {ι : Type} [Fintype ι] [Nonempty ι] (G : Graph ι) :
    ∃ R : Routing ι, R.q = G.q ∧ ∀ f g, rate R f g = G.rate f g := by
  let W := fun i j => G.A i j + G.B i j * G.q j
  have nn (i j) : 0 ≤ W i j := add_nonneg (G.ha i j) (mul_nonneg (G.hb i j) (G.hq j).le)
  have tot (j : ι) : (∑ i, W i j) = 1 := by
    simp only [W,Finset.sum_add_distrib,← Finset.sum_mul,G.split,G.term]
    ring
  have reach (j i) : Relation.ReflTransGen (fun a b => 0 < W b a) j i := by
    induction G.paths j i with
    | refl => exact .refl
    | @tail b c _ bc ih =>
      apply ih.tail
      change 0 < G.A c b + G.B c b * G.q b
      rcases (G.ha c b).eq_or_lt with e | pos
      · rw [← e,zero_add]
        exact mul_pos (by linarith) (G.hq b)
      · exact add_pos_of_pos_of_nonneg pos (mul_nonneg (G.hb c b) (G.hq b).le)
  obtain ⟨p,hp,fix⟩ := weights W nn tot reach
  let A := fun i j => G.A i j * p j
  let B := fun i j => G.B i j * (G.q j * p j)
  have eq (i j) : A i j + B i j = W i j * p j := by unfold A B W; ring
  have ar (j : ι) : (∑ i, A i j) = (1 - G.q j) * p j := by
    simp only [A,← Finset.sum_mul,G.split]
  have br (j : ι) : (∑ i, B i j) = G.q j * p j := by
    simp only [B,← Finset.sum_mul,G.term,one_mul]
  have row (i : ι) : (∑ j, (A i j + B i j)) = p i := by simp_rw [eq,fix]
  have path (j i) : Relation.ReflTransGen (fun a b => 0 < A b a + B b a) j i := by
    induction reach j i with
    | refl => exact .refl
    | @tail b c _ bc ih => exact ih.tail ((mul_pos bc (hp b)).trans_eq (eq c b).symm)
  let R : Routing ι := ⟨p,G.q,A,B,hp,G.hq,G.upper,fun i j => mul_nonneg (G.ha i j) (hp j).le,
    fun i j => mul_nonneg (G.hb i j) (mul_pos (G.hq j) (hp j)).le,ar,br,row,path⟩
  refine ⟨R,rfl,fun f g => ?_⟩
  funext i
  refine Prod.ext ?_ rfl
  dsimp only [rate,Routing.input,Graph.rate,R,Routing.retained,A,B]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have h := hp j
  have hq := G.hq j
  field_simp

theorem graph_limits {ι : Type} [Fintype ι] [Nonempty ι] (G : Graph ι) (C : ι → Chemistry)
    {S : ℝ} (hs : 0 < S) (sing : ∀ i, (C i).pair = false → G.q i = 1)
    (test : ∀ i, (C i).pair = true →
      (C i).c₂ ≤ G.q i * (C i).c₁ ∨
      (C i).c₂ * S < G.q i * (C i).c₁ * ((C i).J + S)) :
    G.limits C S := by
  obtain ⟨R,hq,hr⟩ := routed G
  have all (i) (hi : (C i).pair = true) :
      (C i).c₂ * S < R.q i * (C i).c₁ * ((C i).J + S) := by
    rw [hq]
    rcases test i hi with h|h
    · have h1 := mul_le_mul_of_nonneg_right h hs.le
      have h2 := mul_pos (mul_pos (G.hq i) (C i).first) (C i).hj
      linarith
    · exact h
  have h := physical_load R C hs (by rw [hq]; exact sing) all
  unfold Limits SteadyState Solution at h
  simp_rw [hr] at h
  exact h

end CyclicDualPhos.Q5.Physical
