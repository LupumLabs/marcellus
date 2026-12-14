import Navier.Analysis.ShearColumnExteriorEnergy

/-!
# Restriction to a finite strip

Count both conjugates in the projected field. The source has no
exterior part, and neither does the observation.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll

open Pair Set Complex
open scoped InnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {S : Band}

def IsStrip (S : Band) :=
  ∀ j : Index, j ∈ S.waves ↔ |j.1| ≤ 8 ∧ (j.2 = 1 ∨ j.2 = -1)

def signed (v : Sector) (j : Index) : ℂ :=
  if j.2 = 1 then v j.1 else conj (v (-j.1))

def sample (S : Band) : Sector →L[ℝ] S.Field where
  toFun v := WithLp.toLp 2 fun j => signed v j.val
  map_add' x y := by
    ext j
    simp [signed, ite_add_ite]
  map_smul' r x := by
    ext j
    simp [signed, Complex.real_smul]
  cont := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro j
    by_cases h : j.val.2 = 1
    · simp only [signed, h, if_true]
      exact (lp.evalCLM ℝ (fun _ : ℤ => ℂ) 2 j.val.1).continuous
    simp only [signed, if_neg h]
    exact Complex.continuous_conj.comp
      (lp.evalCLM ℝ (fun _ : ℤ => ℂ) 2 (-j.val.1)).continuous

theorem sample_apply (v : Sector) (j : S.waves) : sample S v j = signed v j.val := rfl

theorem signed_pos (v : Sector) (j : ℤ) : signed v (j,1) = v j := by
  simp only [signed, if_true]

theorem signed_neg (v : Sector) (j : ℤ) : signed v (-j,-1) = conj (v j) := by
  simp only [signed, neg_neg, if_neg (by norm_num : (-1 : ℤ) ≠ 1)]

theorem sample_background (strip_eq : IsStrip S) : sample S background = S.base := by
  apply PiLp.ext
  rintro ⟨⟨j,k⟩,h⟩
  rcases (strip_eq _ |>.mp h).2 with hk|hk <;> change k = _ at hk <;> subst k <;>
    by_cases hj : j = 0 <;>
    norm_num [sample_apply, signed, background, base, PiLp.single_apply, Subtype.ext_iff,
      Prod.ext_iff, hj, map_ofNat]

theorem sample_observation (S : Band) (v : Sector) :
    ⟪S.detector,sample S v⟫_ℝ / 2 = (v 1).re := by
  rw [S.observation]
  simp only [sample_apply, Prod.neg_mk, signed_neg, signed_pos, conj_re]
  ring

private theorem sum_strip (strip_eq : IsStrip S) (g : Index → ℝ)
    (flip : ∀ j : ℤ, g (-j,-1) = g (j,1)) :
    ∑ j : S.waves, g j.val = 2 * ∑ j ∈ Finset.Icc (-8 : ℤ) 8, g (j,1) := by
  have eq : S.waves = Finset.Icc (-8 : ℤ) 8 ×ˢ ({1,-1} : Finset ℤ) := by
    ext j
    simp only [strip_eq j, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton, abs_le]
  have rev : ∑ j ∈ Finset.Icc (-8 : ℤ) 8, g (j,-1) =
      ∑ j ∈ Finset.Icc (-8 : ℤ) 8, g (j,1) := by
    symm
    apply Finset.sum_bij (fun j _ => -j)
    · simp only [Finset.mem_Icc]
      omega
    · exact fun _ _ _ _ h => neg_injective h
    · intro j hj
      refine ⟨-j, ?_, neg_neg j⟩
      simp only [Finset.mem_Icc] at *
      omega
    exact fun j _ => (flip j).symm
  rw [Finset.sum_coe_sort, eq, Finset.sum_product]
  norm_num [Finset.sum_add_distrib, rev, two_mul]

theorem sample_norm (strip_eq : IsStrip S) (v : Sector) :
    ‖sample S v‖^2 ≤ 2 * ‖v‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq, sample_apply]
  rw [sum_strip strip_eq (fun j => ‖signed v j‖^2)
    (by intro j; rw [signed_neg, signed_pos, norm_conj])]
  simp only [signed_pos]
  have h := lp.hasSum_inner (𝕜 := ℝ) v v
  simp only [real_inner_self_eq_norm_sq] at h
  exact mul_le_mul_of_nonneg_left
    ((h.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq) (by norm_num)

theorem sample_damping_of_work (strip_eq : IsStrip S) (v w : Sector)
    (work : ∑ j ∈ Finset.Icc (-8 : ℤ) 8, (j : ℝ)^2 * ‖v j‖^2 ≤ ⟪v,w⟫_ℝ) :
    ⟪sample S v,S.damping (sample S v)⟫_ℝ ≤ 2 * ⟪v,w⟫_ℝ := by
  simp only [S.damp, real_inner_self_eq_norm_sq, sample_apply]
  rw [sum_strip strip_eq (fun j => (gap j : ℝ) * ‖signed v j‖^2)
    (by intro j; rw [signed_neg, signed_pos, norm_conj]; norm_num [gap])]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa [signed, gap] using work

theorem sample_damping (strip_eq : IsStrip S) (v w : Sector) (a b s : ℝ)
    (row : ∀ j : ℤ, w j = ((j : ℝ)^2) • v j + advection a b s v j) :
    ⟪sample S v,S.damping (sample S v)⟫_ℝ ≤ 2 * ⟪v,w⟫_ℝ :=
  sample_damping_of_work strip_eq v w (reverse_work v w a b s row _)

theorem sample_source (strip_eq : IsStrip S) (v : Sector) (t : ℝ) :
    ⟪sample S v, S.sourceTest t⟫_ℝ = 2 * ⟪v,sourceSector t⟫_ℝ := by
  rw [sourceTest, sourceSector, real_inner_smul_right, real_inner_smul_right,
    ← sample_background strip_eq, PiLp.inner_apply]
  simp only [sample_apply]
  rw [sum_strip strip_eq (fun j => ⟪signed v j, signed background j⟫_ℝ)
    (by intro j; simp only [signed_neg, signed_pos]; exact Complex.conjLIE.inner_map_map _ _)]
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp [signed, background, lp.inner_single_right]
    ring
  · intro j _ hj
    simp [signed, background, hj]
  norm_num

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.sample_damping' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.sample_damping
