import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar.Compact

/-! # The restricted planar field -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V : Submodule ℝ Space} {e v w X : V}

def amp (v X : V) : V := (1 / ‖X‖^3) • v - (3 * ⟪X,v⟫ / ‖X‖^5) • X

theorem coe_amp (v X : V) : (amp v X : Space) = tidal v X := by
  rw [tidal_eq]
  rfl

def difference (e v w X : V) : V := amp v X - amp w (X-e)

theorem zero : difference e v w X = 0 ↔ tidal v X = tidal w (X-e) := by
  rw [difference,sub_eq_zero,← Subtype.coe_inj,coe_amp,coe_amp,Submodule.coe_sub]

private theorem amp_smooth {Y U : V × V → V} {a : V × V} (y : ContDiffAt ℝ 1 Y a)
    (u : ContDiffAt ℝ 1 U a) (hy : Y a ≠ 0) : ContDiffAt ℝ 1 (fun s => amp (U s) (Y s)) a := by
  have rn := y.norm ℝ hy
  have h := norm_ne_zero_iff.mpr hy
  exact ((contDiffAt_const.div (rn.pow 3) (pow_ne_zero 3 h)).smul u).sub
    (((contDiffAt_const.mul (y.inner ℝ u)).div (rn.pow 5) (pow_ne_zero 5 h)).smul y)

theorem smooth (v w : V) (nx : X ≠ 0) (ny : X-e ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry (difference e v)) (w,X) :=
  (amp_smooth contDiffAt_snd contDiffAt_const nx).sub
    (amp_smooth (contDiffAt_snd.sub contDiffAt_const) contDiffAt_fst ny)

private theorem amp_deriv (v : V) (hx : X ≠ 0) :
    HasFDerivAt (fun Z : V => (amp v Z : Space))
      ((fderiv ℝ (tidal v) X).comp V.subtypeL) X := by
  simp_rw [coe_amp]
  exact ((tidal_source v).analytic (Submodule.coe_eq_zero.not.mpr hx)).differentiableAt.hasFDerivAt.comp
    X V.subtypeL.hasFDerivAt

theorem regular_at (dim : Module.finrank ℝ V ≤ 2) (ne : e ≠ 0) (nv : v ≠ 0)
    (hx : X ∈ locus e v w) : Function.Bijective (fderiv ℝ (difference e v w) X) := by
  suffices inj : Function.Injective (fderiv ℝ (difference e v w) X) from
    ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  refine (injective_iff_map_eq_zero _).mpr fun u kill => ?_
  by_contra nu
  have diff : DifferentiableAt ℝ (difference e v w) X :=
    ((smooth v w hx.1 hx.2.1).differentiableAt one_ne_zero).comp X
      (show DifferentiableAt ℝ (fun U : V => (w,U)) X by fun_prop)
  have h := V.subtypeL.hasFDerivAt.comp X diff.hasFDerivAt
  have g := (amp_deriv v hx.1).sub ((amp_deriv w hx.2.1).comp X ((hasFDerivAt_id
    (𝕜 := ℝ) X).sub_const e))
  have eq := DFunLike.congr_fun (h.unique g) u
  rw [ContinuousLinearMap.comp_apply,kill,map_zero] at eq
  have ny : (X : Space)-e ≠ 0 := Submodule.coe_eq_zero.not.mpr hx.2.1
  have nz : (X : Space) ≠ (X : Space)-e := by
    exact fun h => Submodule.coe_eq_zero.not.mpr ne (sub_eq_self.mp h.symm)
  apply nonzero dim X.property (V.sub_mem X.property e.property) v.property u.property
    (Submodule.coe_eq_zero.not.mpr hx.1) ny (Submodule.coe_eq_zero.not.mpr nv)
    (Submodule.coe_eq_zero.not.mpr nu) nz hx.2.2
  exact sub_eq_zero.mp eq.symm

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar
