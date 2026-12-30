import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionRatio

/-! # Every physical solution determines its transported moment

Both distances are strictly positive at a physical equilibrium.
The desingularized demand formula is used in the necessary direction
only. At the limiting pole its numerator and denominator stay finite.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionSolve

open Electrostatics Challenge.Record FusionData FusionRatio
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a : Data n} {i : Fin n} {x : Space}

private theorem local_eq {e q : ℝ} {y G m : Space} (he : e ≠ 0)
    (hy : y ≠ 0) (hm : y-e • m ≠ 0)
    (eq : (q/‖y‖^3) • y + G + e⁻¹ • (radial m e y - radial m 0 y) = 0) :
    demand e q ‖y‖ y G = m := by
  let u := y-e • m
  let r := ‖y‖
  let t := ‖u‖
  have tr : 0 < t := norm_pos_iff.mpr hm
  have rr : 0 < r := norm_pos_iff.mpr hy
  have scaled : (1/t^3) • u = (1/r^3) • target e q r y G := by
    have h := congrArg (fun w : Space => e • w) eq
    change e • _ = e • (0:Space) at h
    rw [smul_add,smul_inv_smul₀ he,smul_zero,radial,radial,zero_smul,sub_zero] at h
    change e • ((q/r^3) • y + G) + ((1/t^3) • u - (1/r^3) • y) = 0 at h
    rw [target]
    have c : r^3*(1/r^3) = 1 := by field_simp
    linear_combination (norm := module) h + (e * c) • G
  apply recover (s := t/r) he hy (div_pos tr rr) (div_mul_cancel₀ _ rr.ne').symm
  change u = (t/r)^3 • target e q r y G
  rw [div_pow,div_eq_mul_one_div, mul_smul,← scaled,← mul_smul]
  rw [mul_one_div_cancel (pow_ne_zero 3 tr.ne'),one_smul]

def value (a : Data n) (i : Fin n) (y : Space) (r : ℝ) (b : Space := 0) :=
  demand a.2.2.1 (a.2.1 i) r y (rest a.1 a.2.1 i (a.1 i+y) - b)

/-- Every pole-free observation determines the moment once the field value is specified. -/
theorem response (he : a.2.2.1 ≠ 0) (off : ∀ j, x ≠ sites a i j) :
    value a i (x-a.1 i) ‖x-a.1 i‖ (field (sites a i) (load a i) x) = a.2.2.2 := by
  have hy : x ≠ a.1 i := off i.succ
  have hm : x-a.1 i-a.2.2.1 • a.2.2.2 ≠ 0 := by rw [sub_sub,sub_ne_zero]; exact off 0
  rw [value,add_sub_cancel]
  apply local_eq he (sub_ne_zero.mpr hy) hm
  rw [← add_sub_assoc,← divide,sites,load,shift_field]
  abel

theorem solve (hit : Hit a i x) :
    value a i (x-a.1 i) ‖x-a.1 i‖ = a.2.2.2 := by
  simpa only [hit.2.2] using response hit.1 hit.2.1

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionSolve
