import Max.Hypotheses.PolyMax.Conditioned.Exterior

/-! # A simple inverted root at neutrality

Use the transformed field of Conditioned.Exterior in a fixed dipole
direction. The derivative in inverted space is a scalar identity when
the direction is aligned with the dipole. This local calculation allows
arbitrary radii and strengths and keeps the charge itself as a parameter.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.InfinityJet

open Electrostatics Conditioned.Exterior NormedSpace

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {e : Space}

theorem smooth (p e : Space) : ContDiffAt ℝ 1 (kernel p e) 0 := by
  have y : ContDiffAt ℝ 1 (fun z : Space => z) 0 := contDiffAt_id
  have a : ContDiffAt ℝ 1 (fun z : Space => ⟪p,z⟫) 0 := contDiffAt_const.inner ℝ y
  have b : ContDiffAt ℝ 1 (fun z : Space => ⟪e,z⟫) 0 := contDiffAt_const.inner ℝ y
  have d : ContDiffAt ℝ 1 (fun z => denominator p z) 0 := by
    unfold denominator
    exact (contDiffAt_const.sub (contDiffAt_const.mul a)).add
      (contDiffAt_const.mul (y.norm_sq ℝ))
  have c : ContDiffAt ℝ 1 (fun z => ((Real.sqrt (denominator p z))^3)⁻¹) 0 :=
    ((d.sqrt (by simp [denominator])).pow 3).inv (by simp [denominator])
  have ep : ContDiffAt ℝ 1 (fun _ : Space => ⟪e,p⟫) 0 := contDiffAt_const
  have cp : ContDiffAt ℝ 1 (fun _ : Space => p) 0 := contDiffAt_const
  have k : ContDiffAt ℝ 1 (fun z : Space => ⟪e,p⟫ • z - ⟪e,z⟫ • p) 0 :=
    (ep.smul y).sub (b.smul cp)
  have l : ContDiffAt ℝ 1 (fun z : Space => ((1 - ⟪p,z⟫)/2) • e) 0 :=
    ((contDiffAt_const.sub a).div_const 2).smul contDiffAt_const
  exact c.smul (k.add l)

theorem along (p e v : Space) :
    HasDerivAt (fun t : ℝ => kernel p e (t • v)) (linear p e v) 0 := by
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have P := hasDerivAt_const (0 : ℝ) p
  have E := hasDerivAt_const (0 : ℝ) e
  have D : HasDerivAt (fun t : ℝ => denominator p (t • v)) (-2 * ⟪p,v⟫) 0 := by
    have d := (((P.inner ℝ hv).const_mul 2).const_sub 1).add (hv.norm_sq.const_mul (‖p‖^2))
    simpa [denominator] using! d
  have B := ((hv.const_smul ⟪e,p⟫).sub ((E.inner ℝ hv).smul_const p)).add
    ((((P.inner ℝ hv).const_sub 1).div_const 2).smul_const e)
  have R := ((D.sqrt (by simp [denominator])).pow 3).inv (by simp [denominator])
  convert! R.smul B using 1
  simp [linear,denominator]
  module

def total (p : Fin n → Space) (e : Space) (q : Fin n → ℝ) (y : Space) :=
  ∑ j, q j • kernel (p j) e y

theorem neutral (zero : (∑ j, q j) = 0) : total p e q 0 = 0 := by
  simp [total,kernel,denominator,← Finset.sum_smul,zero]

theorem differential (p : Fin n → Space) (e : Space) (q : Fin n → ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry (total p e)) (q,0) := by
  change ContDiffAt ℝ 1 (fun a : (Fin n → ℝ) × Space =>
    ∑ j, a.1 j • kernel (p j) e a.2) (q,0)
  apply ContDiffAt.sum
  intro j _
  have c : ContDiffAt ℝ 1 (fun a : (Fin n → ℝ) × Space => a.1 j) (q,0) :=
    (contDiff_apply ℝ ℝ j).contDiffAt.comp _ contDiffAt_fst
  exact c.smul ((smooth _ _).comp (f := Prod.snd) (q,(0 : Space)) contDiffAt_snd)

theorem action (he : ‖e‖ = 1) {m : ℝ} (dip : ∑ j, q j • p j = m • e) (v : Space) :
    fderiv ℝ (total p e q) 0 v = m • v := by
  have diff : DifferentiableAt ℝ (total p e q) ((0 : ℝ) • v) := by
    rw [zero_smul]
    apply DifferentiableAt.fun_sum
    exact fun j _ => ((smooth (p j) e).differentiableAt one_ne_zero).const_smul (q j)
  have line : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have rhs : HasDerivAt (fun t : ℝ => total p e q (t • v)) (m • v) 0 := by
    rw [← linear_sum v e he dip]
    exact HasDerivAt.fun_sum fun j _ => (along (p j) e v).const_smul (q j)
  have got := diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) line
  simpa using got.unique rhs

theorem bijective (nz : (∑ j, q j • p j) ≠ 0) :
    ∃ e : Space, Function.Bijective (fderiv ℝ (total p e q) 0) := by
  let d := ∑ j, q j • p j
  have ne : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr nz
  have eq (v : Space) := action (norm_normalize nz) (norm_smul_normalize d).symm v
  refine ⟨NormedSpace.normalize d,fun a b h => ?_,fun y => ⟨‖d‖⁻¹ • y,?_⟩⟩
  · rw [eq,eq] at h
    exact smul_right_injective _ ne h
  rw [eq,smul_inv_smul₀ ne]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.InfinityJet
