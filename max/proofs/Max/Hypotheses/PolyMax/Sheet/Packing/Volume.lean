import Max.Hypotheses.PolyMax.Sheet.Packing.Compression
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real

/-! # Nearest neighbors and the volume bound for disjoint balls -/

namespace Max.Hypotheses.PolyMax.Sheet.Packing

open Finset MeasureTheory Metric

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

/-- Open balls centered in the unit ball, of radii at most one. -/
theorem volume_bound (A : Finset (Fin n)) (y : Fin n → Space) (s : Fin n → ℝ)
    (bound : ∀ i ∈ A, ‖y i‖ ≤ 1) (pos : ∀ i ∈ A, 0 < s i)
    (small : ∀ i ∈ A, s i ≤ 1)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → s i + s j ≤ dist (y i) (y j)) :
    ∑ i ∈ A, s i ^ 3 ≤ 8 := by
  letI := borel Space
  letI : BorelSpace Space := ⟨rfl⟩
  let μ : Measure Space := Measure.addHaar
  have V : 0 < μ.real (ball (0 : Space) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  have scale (z : Space) {u : ℝ} (hu : 0 < u) :
      μ.real (ball z u) = u ^ 3 * μ.real (ball (0 : Space) 1) := by
    have dim : Module.finrank ℝ Space = 3 := by simp [Space]
    rw [measureReal_def, μ.addHaar_ball_of_pos z hu, dim, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have incl : (⋃ i ∈ A, ball (y i) (s i)) ⊆ ball (0 : Space) 2 := by
    refine Set.iUnion₂_subset fun i hi => ball_subset_ball' ?_
    rw [dist_zero_right]
    linarith [bound i hi, small i hi]
  have disj : (A : Set (Fin n)).PairwiseDisjoint fun i => ball (y i) (s i) :=
    fun i hi j hj ne => ball_disjoint_ball (sep i hi j hj ne)
  have vol := measureReal_mono (μ := μ) incl measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset disj (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne), scale _ (by norm_num)] at vol
  apply le_of_mul_le_mul_right _ V
  rw [Finset.sum_mul]
  calc
    _ = ∑ i ∈ A, μ.real (ball (y i) (s i)) :=
      sum_congr rfl fun i hi => (scale _ (pos i hi)).symm
    _ ≤ _ := by norm_num at vol; exact vol

/-- Use a globally nearest neighbor for each site. -/
def Nearest (p : Fin n → Space) (h : Fin n → Fin n) : Prop :=
  (∀ i, h i ≠ i) ∧ ∀ i j, i ≠ j → dist (p i) (p (h i)) ≤ dist (p i) (p j)

theorem nearest (p : Fin n → Space) (hn : 2 ≤ n) : ∃ h, Nearest p h := by
  have choose (i : Fin n) : ∃ k : Fin n, k ≠ i ∧
      ∀ j, i ≠ j → dist (p i) (p k) ≤ dist (p i) (p j) := by
    have ne : (univ.erase i).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      omega
    obtain ⟨k, hk, le⟩ := exists_min_image _ (fun j => dist (p i) (p j)) ne
    exact ⟨k, (mem_erase.mp hk).1, fun j hj => le j (mem_erase.mpr ⟨hj.symm, mem_univ j⟩)⟩
  choose h hm hd using choose
  exact ⟨h, hm, hd⟩

end
end Max.Hypotheses.PolyMax.Sheet.Packing
