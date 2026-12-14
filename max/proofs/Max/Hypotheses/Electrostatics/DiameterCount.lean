import Max.Hypotheses.Electrostatics.LayerSize
import Max.Hypotheses.Electrostatics.SpanningSites

/-! # A finite bound or an entire line

Inversion folds exterior exceptional points back inside the sphere.
The diameter includes both endpoints, which are fixed by inversion.
-/

namespace Max.Hypotheses.Electrostatics.Diameter.Shell

open Set EuclideanGeometry

set_option autoImplicit false

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype ι] {S : Shell ι V} {q : ι → ℝ}

def segmentZeros (S : Shell ι V) (q : ι → ℝ) : Set ℝ :=
  {t | t ∈ Icc (-S.R) S.R ∧ Exceptional S.p q (t • S.e)}

def axisZeros (S : Shell ι V) (q : ι → ℝ) : Set V :=
  {x | (∃ t : ℝ, x = t • S.e) ∧ Exceptional S.p q x}

theorem segment_bound (unbalanced : ¬ S.Balanced q) :
    (S.segmentZeros q).encard < S.levels.card := by
  by_contra! h
  obtain ⟨s, sub, card⟩ := Set.exists_subset_encard_eq h
  have fin := Set.finite_of_encard_eq_coe card
  rw [fin.encard_eq_coe_toFinset_card] at card
  have size := ENat.coe_inj.mp card
  have samples (i) := sub (fin.mem_toFinset.mp (fin.toFinset.orderEmbOfFin_mem size i))
  exact unbalanced (balanced_of_samples rfl _ (fin.toFinset.orderEmbOfFin size).strictMono
    (fun i => (samples i).1) (fun i => (samples i).2))

variable [Nontrivial ι]

private theorem cover (hp : Function.Injective S.p) (hr : 0 < S.R) :
    let A := (fun t : ℝ => t • S.e) '' S.segmentZeros q
    S.axisZeros q ⊆ A ∪ (inversion 0 S.R '' A) := by
  intro A
  rintro _ ⟨⟨t, rfl⟩, he⟩
  rcases le_or_gt |t| S.R with inside | outside
  · exact Or.inl ⟨t, ⟨abs_le.mp inside, he⟩, rfl⟩
  have rad (i) : dist (0 : V) (S.p i) = S.R := by rw [dist_zero_left, S.radius]
  have hc : Center S.p 0 := fun i j => (rad i).trans (rad j).symm
  have hi := he.inverse hp hc (Classical.arbitrary ι)
  rw [rad] at hi
  refine Or.inr ⟨_, ?_, inversion_inversion 0 hr.ne' _⟩
  have d : dist (t • S.e) 0 = |t| := by
    rw [dist_zero_right, norm_smul, S.unit, mul_one, Real.norm_eq_abs]
  have repr : inversion (0 : V) S.R (t • S.e) = ((S.R / |t|) ^ 2 * t) • S.e := by
    rw [inversion, d, vsub_eq_sub, sub_zero, smul_smul, vadd_eq_add, add_zero]
  refine ⟨_, ⟨?_, repr ▸ hi⟩, repr.symm⟩
  have bound : dist (inversion (0 : V) S.R (t • S.e)) 0 < S.R := by
    rw [dist_inversion_center, d, div_lt_iff₀ (hr.trans outside), sq]
    exact mul_lt_mul_of_pos_left outside hr
  rw [repr, dist_zero_right, norm_smul, S.unit, mul_one, Real.norm_eq_abs] at bound
  exact abs_le.mp bound.le

theorem axis_bound (hp : Function.Injective S.p) (hr : 0 < S.R) (unbalanced : ¬ S.Balanced q) :
    (S.axisZeros q).encard ≤ 2 * ((S.levels.card - 1 : ℕ) : ℕ∞) := by
  have small := segment_bound unbalanced
  have fin := Set.finite_of_encard_le_coe small.le
  have le : (S.segmentZeros q).encard ≤ ((S.levels.card - 1 : ℕ) : ℕ∞) := by
    rw [fin.encard_eq_coe_toFinset_card] at small ⊢
    exact ENat.coe_le_coe.mpr (Nat.le_sub_one_of_lt (ENat.coe_lt_coe.mp small))
  rw [two_mul]
  refine (Set.encard_mono (cover (q := q) hp hr)).trans ((Set.encard_union_le _ _).trans
    (add_le_add ?_ ?_))
  · exact (Set.encard_image_le _ _).trans le
  · exact (Set.encard_image_le _ _).trans ((Set.encard_image_le _ _).trans le)

/-- Infinitude on a line through the center is equivalent to cancellation
of the total charge and first moment on each occupied slice. -/
theorem infinite_iff (hp : Function.Injective S.p) (hq : ∀ i, q i ≠ 0) (hr : 0 < S.R) :
    (S.axisZeros q).Infinite ↔ S.Balanced q := by
  constructor
  · intro hi
    by_contra h
    have bound := axis_bound hp hr h
    rw [two_mul, ← Nat.cast_add] at bound
    exact hi (Set.finite_of_encard_le_coe bound)
  · intro hb
    have unit : S.e ≠ 0 := norm_pos_iff.mp (by rw [S.unit]; norm_num)
    apply (Set.infinite_range_of_injective (smul_left_injective ℝ unit)).mono
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨t, rfl⟩, hb.axis hp hq t⟩

theorem eight_le_of_infinite (hp : Function.Injective S.p) (hq : ∀ i, q i ≠ 0)
    (hr : 0 < S.R) (span : affineSpan ℝ (Set.range S.p) = ⊤)
    (hi : (S.axisZeros q).Infinite) : 8 ≤ Fintype.card ι := by
  have bound := ((infinite_iff hp hq hr).mp hi).size hp hq
  have levels := two_levels span
  omega

end Max.Hypotheses.Electrostatics.Diameter.Shell
