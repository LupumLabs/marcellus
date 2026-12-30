import Max.Hypotheses.PolyMax.Witness.Physical
import Max.Hypotheses.PolyMax.Witness.Polar
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # The diagonal of the polarized derivative -/

namespace Max.Hypotheses.PolyMax.Witness

open Lift

set_option autoImplicit false

variable {ι : Type*} [Fintype ι]

private theorem derivative_line (p : ι → Fin 3 → ℝ) (q : ι → ℝ) (x d : Coord ι → ℝ) :
    HasDerivAt (fun t : ℝ => system p q (x + t • d)) (polar p q x x x d) 0 := by
  have coord (i : Coord ι) : HasDerivAt (fun t : ℝ => x i + t * d i) (d i) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (d i)).const_add (x i))
  apply hasDerivAt_pi.mpr
  rintro (j | i)
  · simp only [system, polar, Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    apply HasDerivAt.fun_sum
    intro i _
    convert! (((coord (.inr i)).pow 3).const_mul (q i)).fun_mul
      ((coord (.inl j)).sub_const (p i j)) using 1
    norm_num
    ring
  · simp only [system, polar, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    apply HasDerivAt.sub_const
    apply HasDerivAt.fun_sum
    intro j _
    convert! ((coord (.inr i)).pow 2).fun_mul
      (((coord (.inl j)).sub_const (p i j)).pow 2) using 1
    norm_num
    ring

theorem polar_diagonal (p : ι → Fin 3 → ℝ) (q : ι → ℝ) (x d : Coord ι → ℝ) :
    polar p q x x x d = fderiv ℝ (system p q) x d := by
  have der : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x)
  have comp := (((contDiff_system p q).differentiable one_ne_zero
    (x + (0 : ℝ) • d)).hasFDerivAt).comp_hasDerivAt 0 der
  simpa using (derivative_line p q x d).unique comp

end Max.Hypotheses.PolyMax.Witness
