import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldPhysical

/-! # From visible centres to an open union with bounded mass

This covering lemma is independent of the measure to be estimated.
It spends one extra dyadic level in the grid to leave room for the
quarter-radius neighborhoods. Only finite subadditivity
is used, so large overlaps and repeated site positions are harmless.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldCover

open Electrostatics Resolution.SplitScale RayClusterGrid RayClusterScale RayClusterHessian
open Metric Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {C : ℝ} {S : Set Space} {v : Cell n (L+1)} {x y : Space}

def expand (p : Fin n → Space) (L : ℕ) (S : Set Space) :=
  ⋃ x ∈ S, ball x (reach p x L / 4)

theorem opened (p : Fin n → Space) (L : ℕ) (S : Set Space) : IsOpen (expand p L S) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

theorem deeper (off : ∀ i, x ≠ p i) (h : Visible p q x L C) : Visible p q x (L+1) C := by
  have le := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ L)
  have gp := gap_pos off
  exact ⟨h.linear.trans (mul_le_mul_of_nonneg_right le (norm_nonneg _)),
    h.second.trans (mul_le_mul_of_nonneg_right le
      (mul_nonneg gp.le (norm_nonneg (Resolution.BranchCuspImplicit.H p q x))))⟩

theorem near (off : ∀ i, x ≠ p i) (hx : x ∈ bucket p q v) (hy : y ∈ bucket p q v) :
    ball y (reach p y L / 4) ⊆ closedBall x (reach p x L) := by
  have le := mem_closedBall.mp (short hx hy)
  rw [dist_comm] at le
  have half : dist x y ≤ reach p x L / 2 := by
    exact le.trans_eq (by rw [reach,reach,pow_succ,← mul_assoc,div_mul_eq_div_div])
  have rp := reach_pos off L
  have comp := gap_ratio off
    (show dist x y ≤ 2 * reach p x L by linarith) (centre off L)
  have low : reach p y L ≤ 2 * reach p x L := by
    rw [reach,reach,← mul_div_assoc]
    exact div_le_div_of_nonneg_right comp (by positivity)
  intro z hz
  rw [mem_closedBall]
  rw [mem_ball] at hz
  linarith only [hz,low,half,dist_triangle z y x,dist_comm y x]

private theorem finite_sum {ι : Type} [Fintype ι] (μ : Measure Space) (V : ι → Set Space)
    (A : ℝ≥0∞) (h : ∀ i, μ (V i) ≤ A) :
    μ (⋃ i, V i) ≤ Fintype.card ι * A := by
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype]
  apply (Finset.sum_le_sum (fun i _ => h i)).trans_eq
  simp

theorem bound (μ : Measure Space) (A : ℝ≥0∞) (cp : 0 < C) (cap : Cap C)
    (active : ∃ i, q i ≠ 0) (crit : ∀ x ∈ S, Discriminant.critical p q x)
    (vis : ∀ x ∈ S, Visible p q x L C)
    (fee : ∀ x ∈ S, μ (closedBall x (reach p x L)) ≤ A) :
    μ (expand p L S) ≤ cost n (L+1) * A := by
  let V (u : Cell n (L+1)) := expand p L (S ∩ bucket p q u)
  have sub : expand p L S ⊆ ⋃ u, V u := by
    intro y hy
    obtain ⟨x,hx,near⟩ := mem_iUnion₂.mp hy
    obtain ⟨u,h⟩ := covered cp cap (crit x hx) active (deeper (crit x hx).1 (vis x hx))
    exact mem_iUnion.mpr ⟨u,mem_iUnion₂.mpr ⟨x,⟨hx,h⟩,near⟩⟩
  have amt (u : Cell n (L+1)) : μ (V u) ≤ A := by
    rcases (S ∩ bucket p q u).eq_empty_or_nonempty with h|⟨x,hx⟩
    · unfold V
      rw [h]
      simp [expand]
    apply le_trans _ (fee x hx.1)
    apply measure_mono
    intro y hy
    obtain ⟨z,hz,w⟩ := mem_iUnion₂.mp hy
    exact near (crit x hx.1).1 hx.2 hz.2 w
  rw [← card]
  exact (measure_mono sub).trans (finite_sum μ V A amt)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldCover
