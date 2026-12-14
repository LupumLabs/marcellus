import Mhd.Kyp.RankOne.Storage.Section

/-! Storage enrichment at a pure pencil opening.

The nuclear norm of an invertible real two-by-two matrix locally agrees
with one of two Euclidean seminorms. The polar pairing of that active
seminorm cuts out every linear enrichment that leaves the sparse price
unchanged. The orthogonal condition is global, even though the choice
of the active seminorm is local. -/

namespace Mhd.Kyp.RankOne.Storage

open Matrix RankOneKypCollisionBase RankOneKypRecoveryBounds RankOneKypJointVariation
open RankOneKypStrictTangent RankOneKypSparsePremium
open Filter Set
open scoped Topology

noncomputable section

def orientation (C : Mat2) : ℝ := if C.det < 0 then -1 else 1

def branch (s : ℝ) (C : Mat2) : ℝ :=
  (C 0 0 + s * C 1 1)^2 + (C 0 1 - s * C 1 0)^2

def polarPair (s : ℝ) (C : Mat2) : Mat2 →ₗ[ℝ] ℝ where
  toFun D := (C 0 0 + s * C 1 1) * (D 0 0 + s * D 1 1) +
    (C 0 1 - s * C 1 0) * (D 0 1 - s * D 1 0)
  map_add' X Y := by simp; ring
  map_smul' t X := by simp; ring

private theorem nuclear_sq (C : Mat2) :
    nuclear C ^ 2 = C 0 0 ^ 2 + C 0 1 ^ 2 + C 1 0 ^ 2 + C 1 1 ^ 2 + 2 * |C.det| := by
  rw [nuclear_entries, Real.sq_sqrt (by positivity), det_fin_two]

private theorem branch_bound (C D : Mat2) :
    branch (orientation C) D ≤ nuclear D ^ 2 := by
  rw [nuclear_sq, branch, orientation]
  split
  · have h := neg_le_abs D.det
    rw [det_fin_two] at h ⊢
    linarith only [h]
  · have h := le_abs_self D.det
    rw [det_fin_two] at h ⊢
    linarith only [h]

private theorem active {C D : Mat2} (h : 0 < orientation C * D.det) :
    nuclear D ^ 2 = branch (orientation C) D := by
  rw [nuclear_sq, branch]
  unfold orientation at h ⊢
  split at h
  · rename_i hs
    rw [if_pos hs, abs_of_neg (show D.det < 0 by linarith only [h]), det_fin_two]
    ring
  · rename_i hs
    rw [if_neg hs, abs_of_pos (show 0 < D.det by linarith only [h]), det_fin_two]
    ring

private theorem oriented {C : Mat2} (h : C.det ≠ 0) : 0 < orientation C * C.det := by
  unfold orientation
  split
  · rename_i hs
    simpa using hs
  · rename_i hs
    simpa using (lt_of_le_of_ne (le_of_not_gt hs) (Ne.symm h))

private theorem expand_branch (C D : Mat2) (s t : ℝ) :
    branch s (C - t • D) = branch s C - 2 * t * polarPair s C D + t^2 * branch s D := by
  simp [branch, polarPair]
  ring

theorem polar_self_pos {C : Mat2} (h : C.det ≠ 0) :
    0 < polarPair (orientation C) C C := by
  have hz : 0 < nuclear C ^ 2 := by
    rw [nuclear_sq]
    have := abs_pos.mpr h
    positivity
  rw [active (oriented h)] at hz
  simpa [branch, pow_two, polarPair] using hz

/-- A direction is useless for every scalar amplitude exactly when the
polar pairing vanishes. The determinant hypothesis rules out a tie of
the two quadratic branches. -/
theorem nuclear_flat_iff {C : Mat2} (h : C.det ≠ 0) (D : Mat2) :
    (∀ t : ℝ, nuclear C ≤ nuclear (C - t • D)) ↔ polarPair (orientation C) C D = 0 := by
  let s := orientation C
  let p := polarPair s C D
  constructor
  · intro hmin
    by_contra hp
    have hp' : p ≠ 0 := hp
    have hc : ContinuousAt (fun a : ℝ => s * (C - (a * p) • D).det) 0 := by
      apply Continuous.continuousAt
      exact continuous_const.mul (Continuous.matrix_det (by fun_prop))
    have hdet := continuousAt_const.eventually_lt hc
      (show 0 < s * (C - ((0 : ℝ) * p) • D).det by simpa [s] using oriented h)
    have he : ∀ᶠ a : ℝ in 𝓝 0, a * branch s D < 2 :=
      (show ContinuousAt (fun a : ℝ => a * branch s D) 0 by fun_prop).eventually_lt
        continuousAt_const (by norm_num)
    have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
    obtain ⟨a, ha, hd, ht⟩ := (hpos.and
      ((hdet.and he).filter_mono nhdsWithin_le_nhds)).exists
    change 0 < a at ha
    have hl := pow_le_pow_left₀ (show 0 ≤ nuclear C from Real.sqrt_nonneg _) (hmin (a*p)) 2
    rw [active (oriented h), active hd, expand_branch] at hl
    change branch s C ≤ branch s C - 2*(a*p)*p + (a*p)^2 * branch s D at hl
    have hh := mul_pos (mul_pos ha (sq_pos_of_ne_zero hp')) (sub_pos.mpr ht)
    linarith only [hl, hh]
  intro he t
  have hb := branch_bound C (C - t • D)
  rw [expand_branch, he, ← active (oriented h)] at hb
  have hn : 0 ≤ branch (orientation C) D := by unfold branch; positivity
  have hs : 0 ≤ nuclear (C - t • D) := Real.sqrt_nonneg _
  nlinarith only [hb, hs, mul_nonneg (sq_nonneg t) hn]


/-- At a rank-one target the two orientations tie. Moving only the other
diagonal entry cannot help, even though the selected polar pairing is nonzero. -/
theorem singular_counterexample :
    ∃ C D : Mat2, C.det = 0 ∧ polarPair (orientation C) C D ≠ 0 ∧
      ∀ t : ℝ, nuclear C ≤ nuclear (C - t • D) := by
  refine ⟨!![1, 0; 0, 0], !![0, 0; 0, 1], ?_, ?_, ?_⟩
  · norm_num [det_fin_two]
  · norm_num [polarPair, orientation, det_fin_two]
  intro t
  rw [nuclear_entries, nuclear_entries]
  apply Real.sqrt_le_sqrt
  norm_num [Matrix.sub_apply, Matrix.smul_apply]
  nlinarith only [sq_nonneg t, abs_nonneg t]

variable {r : Root}

/-- The single linear test for whether a subspace improves the sparse price. -/
def score (f : Factors r) : Omitted →ₗ[ℝ] ℝ :=
  (polarPair (orientation (reference f)) (reference f)).comp (weighted f)

def blind (f : Factors r) : Submodule ℝ Omitted := LinearMap.ker (score f)

theorem weighted_surjective (f : Factors r) : Function.Surjective (weighted f) := by
  intro C
  let K := (f.A⁻¹)ᵀ * C * f.B⁻¹
  let X : Mat4 := !![0, K 0 0, K 0 1, 0; K 0 0, 0, 0, K 1 0;
    K 0 1, 0, 0, K 1 1; 0, K 1 0, K 1 1, 0]
  have hs : X.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have ho : off X = K := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨d, hd, _, hv⟩ := variation_surjective r 0 hs
  refine ⟨omitted d.Q, ?_⟩
  change f.Aᵀ * response r (omitted d.Q) * f.B = C
  have hA : f.Aᵀ * (f.A⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, nonsing_inv_mul _ f.ha, transpose_one]
  rw [← variation_off r hd, hv, ho]
  simp only [K, ← Matrix.mul_assoc, hA, Matrix.one_mul, Matrix.mul_assoc C,
    nonsing_inv_mul _ f.hb, Matrix.mul_one]

def perpendicular (f : Factors r) (R : Mat2) : Submodule ℝ Omitted :=
  LinearMap.ker ((polarPair (orientation R) R).comp (weighted f))

theorem perpendicular_dimension (f : Factors r) {R : Mat2} (h : R.det ≠ 0) :
    Module.finrank ℝ (perpendicular f R) = 5 := by
  let g := (polarPair (orientation R) R).comp (weighted f)
  obtain ⟨u, hu⟩ := weighted_surjective f R
  have hpos : 0 < g u := by
    rw [show g u = _ from LinearMap.comp_apply _ _ u, hu]
    exact polar_self_pos h
  have hn : g ≠ 0 := fun hz => hpos.ne' (by rw [hz, LinearMap.zero_apply])
  have hh := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr hn)] at hh
  simp at hh
  change Module.finrank ℝ (LinearMap.ker g) = 5
  omega


theorem blind_dimension (f : Factors r) : Module.finrank ℝ (blind f) = 5 :=
  perpendicular_dimension f (reference_det f)

theorem flat_iff (f : Factors r) (u : Omitted) (m : ℝ) :
    (∀ t : ℝ, sparsePrice r 0 1 m ≤ sectionPrice f 1 m (t • u)) ↔ u ∈ blind f := by
  rw [← zero_section f m]
  simp only [sectionPrice, map_zero, sub_zero, map_smul, one_smul, add_le_add_iff_left,
    mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 by norm_num)]
  exact nuclear_flat_iff (reference_det f) (weighted f u)

theorem silent_dimension (f : Factors r) :
    Module.finrank ℝ (LinearMap.ker (weighted f)) = 2 := by
  have hh := (weighted f).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (weighted_surjective f)] at hh
  simp [Mat2, Module.finrank_matrix] at hh
  omega

/-- Leading costs along actual strict arcs allowing any linear enrichment. -/
def enrichedCosts (r : Root) (m : ℝ) (S : Submodule ℝ Omitted) : Set ℝ :=
  arcLeadingCosts r 0 1 m (fun d => omitted d.Q ∈ S)

theorem lower_iff (f : Factors r) {m : ℝ} (hm : 0 ≤ m) (S : Submodule ℝ Omitted) (b : ℝ) :
    b ∈ lowerBounds (enrichedCosts r m S) ↔ ∀ u ∈ S, b ≤ sectionPrice f 1 m u := by
  constructor
  · intro hb u hu
    refine (section_arc_glb f zero_lt_one hm u).2 ?_
    rintro _ ⟨d, hd, hρ, hf, rfl⟩
    exact hb ⟨d, show omitted d.Q ∈ S by rw [hd]; exact hu, hρ, hf, rfl⟩
  intro h
  rintro _ ⟨d, hd, hρ, hf, rfl⟩
  exact (h _ hd).trans ((section_arc_glb f zero_lt_one hm (omitted d.Q)).1
    ⟨d, rfl, hρ, hf, rfl⟩)

/-- Exactly the subspaces contained in this five-dimensional hyperplane
leave the original four-entry price unchanged. -/
theorem sparse_glb_iff (f : Factors r) {m : ℝ} (hm : 0 ≤ m) (S : Submodule ℝ Omitted) :
    IsGLB (enrichedCosts r m S) (sparsePrice r 0 1 m) ↔ S ≤ blind f := by
  constructor
  · intro h u hu
    apply (flat_iff f u m).mp
    intro t
    exact (lower_iff f hm S _).mp h.1 _ (S.smul_mem t hu)
  intro hs
  constructor
  · rw [lower_iff f hm S]
    intro u hu
    simpa only [one_smul] using (flat_iff f u m).mpr (hs hu) 1
  intro b hb
  rw [← zero_section f m]
  exact (lower_iff f hm S b).mp hb 0 S.zero_mem

/-- Rotating or reflecting either factor cannot change the classification. -/
theorem blind_independent (f g : Factors r) : blind f = blind g := by
  apply le_antisymm
  · exact (sparse_glb_iff g le_rfl _).mp ((sparse_glb_iff f le_rfl _).mpr le_rfl)
  · exact (sparse_glb_iff f le_rfl _).mp ((sparse_glb_iff g le_rfl _).mpr le_rfl)

/-- Failure of the linear test is witnessed by an actual fixed strict arc. -/
theorem strict_improvement_iff (f : Factors r) {m : ℝ} (hm : 0 ≤ m) (S : Submodule ℝ Omitted) :
    (∃ j ∈ enrichedCosts r m S, j < sparsePrice r 0 1 m) ↔ ¬ S ≤ blind f := by
  constructor
  · rintro ⟨j, hj, hlt⟩ hs
    exact hlt.not_ge (((sparse_glb_iff f hm S).mpr hs).1 hj)
  intro hs
  by_contra! hn
  have hb : sparsePrice r 0 1 m ∈ lowerBounds (enrichedCosts r m S) := fun j hj => hn j hj
  apply hs
  intro u hu
  exact (flat_iff f u m).mp fun t => (lower_iff f hm S _).mp hb _ (S.smul_mem t hu)

private theorem entry_bound (C : Mat2) (i j : Fin 2) : |C i j| ≤ nuclear C := by
  have h := nuclear_sq C
  have hn : 0 ≤ nuclear C := Real.sqrt_nonneg _
  have ha : 0 ≤ |C.det| := abs_nonneg _
  rw [← abs_of_nonneg hn, ← sq_le_sq]
  fin_cases i <;> fin_cases j <;>
    nlinarith! only [h, ha, sq_nonneg (C 0 0), sq_nonneg (C 0 1),
      sq_nonneg (C 1 0), sq_nonneg (C 1 1)]

private theorem closest (C : Mat2) (T : Submodule ℝ Mat2) :
    ∃ D ∈ T, ∀ E ∈ T, nuclear (C - D) ≤ nuclear (C - E) := by
  let g := fun D => nuclear (C - D)
  have hg : Continuous g := by
    unfold g nuclear
    fun_prop
  let box := {D : Mat2 | ∀ i j, D i j ∈ Icc (C i j - g 0) (C i j + g 0)}
  have hk : IsCompact box :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  have ht : IsClosed (T : Set Mat2) := T.closed_of_finiteDimensional
  have hc : IsCompact ((T : Set Mat2) ∩ {D | g D ≤ g 0}) := by
    apply hk.of_isClosed_subset (ht.inter (isClosed_le hg continuous_const))
    rintro D ⟨_, hd⟩ i j
    have ha := abs_le.mp ((entry_bound (C - D) i j).trans hd)
    rw [Matrix.sub_apply] at ha
    constructor <;> linarith only [ha.1, ha.2]
  obtain ⟨D, ⟨hd, hd'⟩, hh⟩ := hc.exists_isMinOn ⟨0, T.zero_mem, (le_rfl : g 0 ≤ g 0)⟩ hg.continuousOn
  refine ⟨D, hd, ?_⟩
  intro E he
  rcases le_total (g E) (g 0) with h | h
  · exact hh ⟨he, h⟩
  · exact le_trans hd' h


/-- A closest weighted image always exists, even for a redundant dictionary.
The minimizing section is independent of the requested nonnegative margin. -/
theorem best_section (f : Factors r) (S : Submodule ℝ Omitted) :
    ∃ u ∈ S, ∀ m : ℝ, 0 ≤ m → IsGLB (enrichedCosts r m S) (sectionPrice f 1 m u) := by
  obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := closest (reference f) (S.map (weighted f))
  refine ⟨u, hu, ?_⟩
  intro m hm
  constructor
  · rw [lower_iff f hm S]
    intro v hv
    simp only [sectionPrice, one_smul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (h _ ⟨v, hv, rfl⟩) (by norm_num)) _
  intro b hb
  exact (lower_iff f hm S b).mp hb u hu

private theorem nuclear_zero_iff (C : Mat2) : nuclear C = 0 ↔ C = 0 := by
  constructor
  · intro h
    ext i j
    exact abs_nonpos_iff.mp ((entry_bound C i j).trans_eq h)
  rintro rfl
  simp [nuclear_entries]

theorem full_glb_iff (f : Factors r) {m : ℝ} (hm : 0 ≤ m) (S : Submodule ℝ Omitted) :
    IsGLB (enrichedCosts r m S) (RankOneKypStrictTangent.price r 0 1 m) ↔
      reference f ∈ S.map (weighted f) := by
  constructor
  · intro h
    obtain ⟨u, hu, hb⟩ := best_section f S
    have he := (hb m hm).unique h
    simp only [sectionPrice, one_smul, add_eq_left, mul_eq_zero,
      OfNat.ofNat_ne_zero, false_or, nuclear_zero_iff, sub_eq_zero] at he
    exact ⟨u, hu, he.symm⟩
  rintro ⟨u, hu, he⟩
  constructor
  · rw [lower_iff f hm S]
    intro v _
    unfold sectionPrice
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  intro b hb
  have h := (lower_iff f hm S b).mp hb u hu
  simpa only [sectionPrice, one_smul, he, sub_self, (nuclear_zero_iff 0).mpr rfl,
    mul_zero, add_zero] using h

end
end Mhd.Kyp.RankOne.Storage
