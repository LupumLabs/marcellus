import Max.Hypotheses.PolyMax.Splitting.Generic
import Max.Hypotheses.PolyMax.Splitting.Phase
import Max.Hypotheses.PolyMax.Splitting.SingularAxis
import Max.Hypotheses.PolyMax.Splitting.SingularChart

/-! # A first-order transverse section at a regular direction

When the principal field has no spherical zero, it hits every line.
Rescale a hit to one of two opposite values, both generically regular.
The inverse derivative identifies a transverse disk with the output
quotient by the target line.
-/

namespace Max.Hypotheses.PolyMax

open Filter Topology MeasureTheory

set_option autoImplicit false
noncomputable section

variable {f H : Space → Space} {x : Space} {k : ℕ}

theorem regular_section (a : Principal f x H k) {v b : Space} (hv : v ≠ 0)
    {r : ℝ} (hr : r ≠ 0) (hit : H v = r • b)
    (reg : Function.Bijective (fderiv ℝ H v)) : Nonempty (PowerSection H b) := by
  obtain ⟨E, orth⟩ := Singular.plane hv
  obtain ⟨C, chart⟩ := Singular.chart orth (inner_self_ne_zero.mpr hv)
  obtain ⟨P, ker, inv⟩ := Singular.projection orth (inner_self_ne_zero.mpr hv)
  let D := ContinuousLinearEquiv.ofBijective (fderiv ℝ H v)
    (LinearMap.ker_eq_bot.mpr reg.1) (LinearMap.range_eq_top.mpr reg.2)
  let Q := P.comp D.symm.toContinuousLinearMap
  have qd (y : Space) : Q (D y) = P y := by
    change P (D.symm (D y)) = P y
    rw [D.symm_apply_apply]
  have dv : D v = ((k : ℝ) * r) • b := by
    change fderiv ℝ H v v = _
    rw [a.euler, hit, smul_smul]
  have qb : Q b = 0 := by
    have h := qd v
    rw [dv, map_smul, (ker v).mpr ⟨1, (one_smul ℝ v).symm⟩] at h
    exact (smul_eq_zero.mp h).resolve_left (mul_ne_zero (by exact_mod_cast a.pos.ne') hr)
  refine ⟨C, Q, ?_, 1, Nat.zero_lt_one, ?_⟩
  · intro y
    constructor
    · obtain ⟨u, rfl⟩ := D.surjective y
      rw [qd, ker]
      rintro ⟨t, rfl⟩
      exact ⟨t * ((k : ℝ) * r), by rw [map_smul, dv, smul_smul]⟩
    · rintro ⟨t, rfl⟩
      rw [map_smul, qb, smul_zero]
  · have eq (z : ℂ) : Q (fderiv ℝ H v (E z)) = z :=
      (qd (E z)).trans (E.injective (inv _ (orth z)))
    have hs := (E.toContinuousLinearMap.hasFDerivAt (x := 0)).const_add v
    have hd := ((a.analytic (v + E 0)).differentiableAt.hasFDerivAt).comp 0 hs
    have h := Q.hasFDerivAt.comp 0 hd
    simpa [chart, hit, qb, eq] using h.isLittleO.norm_right

theorem normalized_hit (a : Principal f x H k)
    (nz : ∀ v, v ≠ 0 → H v ≠ 0) {b : Space} (hb : b ≠ 0) :
    ∃ v, v ≠ 0 ∧ (H v = b ∨ H v = -b) := by
  obtain ⟨v, hv, t, ht, hit⟩ := exists_parallel_of_homogeneous a.pos a.analytic a.hom
    a.symm a.trace nz hb
  have hp := inv_pos.mpr (abs_pos.mpr ht)
  refine ⟨((|t|⁻¹ : ℝ) ^ (k : ℝ)⁻¹) • v, smul_ne_zero (Real.rpow_pos_of_pos hp _).ne' hv, ?_⟩
  rw [a.hom, Real.rpow_inv_natCast_pow hp.le a.pos.ne', hit]
  rcases ht.lt_or_gt with hn | hn
  · right
    rw [abs_of_neg hn, inv_neg, neg_smul, inv_smul_smul₀ ht]
  · left
    rw [abs_of_pos hn, inv_smul_smul₀ ht]

/-- Almost every target line admits a first-order section after any fixed
invertible linear change in the output coordinates. -/
theorem ae_regular_section (a : Principal f x H k) (nz : ∀ v, v ≠ 0 → H v ≠ 0)
    (A : Space ≃L[ℝ] Space) : ∀ᵐ e ∂volume, Nonempty (PowerSection H (A.symm e)) := by
  have good (B : Space ≃L[ℝ] Space) :
      ∀ᵐ e ∂volume, ∀ y, B (H y) = e → Function.Bijective (fderiv ℝ H y) := by
    filter_upwards [ae_regular_value (B ∘ H)] with e he
    intro y hy
    have hd := B.hasFDerivAt.comp y (a.analytic y).differentiableAt.hasFDerivAt
    have reg := he y hy hd.differentiableAt
    rw [hd.fderiv] at reg
    have inj : Function.Injective (fderiv ℝ H y) := fun _ _ h => reg.1 (congrArg B h)
    exact ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
  filter_upwards [volume.ae_ne (0 : Space), good A, good (A.trans (ContinuousLinearEquiv.neg ℝ))]
    with e he hpos hneg
  obtain ⟨v, hv, hit⟩ := normalized_hit a nz ((A.symm.map_eq_zero_iff).not.mpr he)
  rcases hit with h | h
  · exact regular_section a hv one_ne_zero (by simpa using h) (hpos v (by simp [h]))
  · refine regular_section a hv (neg_ne_zero.mpr one_ne_zero) (by simpa using h) (hneg v ?_)
    change -(A (H v)) = e
    simp [h]

end
end Max.Hypotheses.PolyMax
