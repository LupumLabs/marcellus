import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscTangent

/-! # Every physical critical contact gives a critical abscissa

Move along a real vector killed by the spatial derivative at the
observed position. The inverse of the transverse chart forces
nonzero axial speed. In contrast the signed field height has zero
speed. Cancellation gives a zero of the complex scalar derivative.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscZero

open Electrostatics BranchComplexVector BranchPairsRayOscFrame BranchPairsRayOscLift
open BranchPairsRayOscGraph BranchPairsRayOscTangent Filter Topology Metric
open BranchComplexChart (box)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x y c : Space} {C : Frame p q x c L} (D : Lift C)

theorem back (near : dist y x < box p x L) (v : Space) :
    ∀ᶠ t : ℝ in 𝓝 0, D.P.symm (transform C (embed (run x y v t))) =
      embed (run x y v t) := by
  have ct := (emb.hasFDerivAt.comp_hasDerivAt 0 (motion x y v)).continuousAt
  have mem : (emb ∘ run x y v) 0 ∈ D.P.source := by
    rw [D.source,mem_ball,dist_zero_right,Function.comp_apply,run,zero_smul,add_zero]
    exact (size _).trans_lt (by rwa [← dist_eq_norm])
  filter_upwards [ct.eventually (D.P.open_source.mem_nhds mem)] with t ht
  rw [← congrFun D.coe _]
  exact D.P.left_inv ht

theorem flat (crit : Discriminant.critical p q y) (hit : OnLine p q x c y)
    (near : dist y x ≤ box p x L/4) :
    deriv (bias D) (param C y) = 0 := by
  obtain ⟨v,nz,kill⟩ := exists_kernel crit
  have loc := (lower C y).trans near
  have room : dist y x < box p x L := by linarith [D.near.pos]
  have path := lifted C crit.1 kill
  have pt : target C (param C y) = transform C (embed (run x y v 0)) := by
    rw [run,zero_smul,add_zero,BranchPairsRayOscLift.real C hit]
    rfl
  have move := ((BranchComplexInverse.smooth D (cover (C := C) loc)).hasFDerivAt
    |>.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 path pt
  have same := move.unique ((emb.hasFDerivAt.comp_hasDerivAt 0 (motion x y v))
    |>.congr_of_eventuallyEq (back D room v))
  have live : ⟪C.e,v⟫ ≠ 0 := by
    intro h
    rw [h,zero_smul,map_zero] at same
    exact nz (embed_injective (same.symm.trans (map_zero embed).symm))
  have d := smooth D loc
  have height := (d.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 path pt
  have eq := height.unique ((quiet C crit.1 kill).congr_of_eventuallyEq
    ((back D room v).mono (fun _ e => congrArg (response C) e)))
  rw [map_smul] at eq
  have van : fderiv ℂ (pull D) (target C (param C y)) (embed C.e) = 0 :=
    (smul_eq_zero.mp eq).resolve_left live
  have test : HasDerivAt (target C) (embed C.e) (param C y) := by
    simpa only [one_smul] using! (hasDerivAt_id' (param C y)).smul_const (embed C.e)
  exact (d.hasFDerivAt.comp_hasDerivAt _ test).deriv.trans van

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscZero
