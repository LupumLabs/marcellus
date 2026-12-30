import Max.Hypotheses.PolyMax.Realization.AngularRank.Quartic
import Max.Hypotheses.PolyMax.Realization.Modes
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Independent rational coordinates for the site angles -/

namespace Max.Hypotheses.PolyMax.Realization.AngularRank

open Modes

set_option autoImplicit false
noncomputable section

variable {i j : Fin 3} {x : Space}

/-- The inverse parameter is defined at every point except the negative
first pole. In particular it covers all sites off the common axis. -/
theorem exists_point (ne : i ≠ j) (unit : ‖x‖ = 1) (flat : OnPlane i j x) (nz : x j ≠ 0) :
    ∃ t, point i j t = x := by
  have sq : x i ^ 2 + x j ^ 2 = 1 := by
    simpa [coord, sq] using congrArg Complex.re (coord_mul_conj ne flat unit)
  have den : 1 + x i ≠ 0 := by
    intro eq
    nlinarith [sq_pos_of_ne_zero nz]
  let t := x j / (1 + x i)
  have d : 1 + t ^ 2 = 2 / (1 + x i) := by
    unfold t
    field_simp
    linear_combination sq
  have hi : point i j t i = x i := by
    simp [point, ne, d]
    unfold t
    field_simp
    linear_combination -sq
  have hj : point i j t j = x j := by
    simp [point, ne.symm, d]
    unfold t
    field_simp
  exact ⟨t, coord_inj ne (Modes.flat _ _ _) flat (by rw [coord, hi, hj, coord])⟩

private def axis (i : Fin 3) : Space := EuclideanSpace.single i 1

private theorem point_eq (i j : Fin 3) (t : ℝ) :
    point i j t = (1+t^2)⁻¹ • ((1-t^2) • axis i + (2*t) • axis j) := by
  ext k
  simp [axis, point]

theorem point_deriv (ne : i ≠ j) (t : ℝ) :
    HasDerivAt (point i j) ((2 / (1+t^2)) • turn i j (point i j t)) t := by
  have h := hasDerivAt_id' t
  have d := ((h.pow 2).const_add 1).inv (by simp; positivity)
  have u := ((h.pow 2).const_sub 1).smul_const (axis i)
  have v := (h.const_mul 2).smul_const (axis j)
  rw [show point i j = _ from funext (point_eq i j)]
  apply (d.fun_smul (u.add v)).congr_deriv
  ext k
  by_cases hi : k = i
  · subst k
    simp [turn, axis, ne, ne.symm]
    field_simp
    ring
  by_cases hj : k = j
  · subst k
    simp [turn, axis, ne, ne.symm]
    field_simp
    ring
  simp [turn, axis, hi, hj]

variable {N : ℕ}

/-- Each index has its own real parameter and a prescribed second axis. -/
def sites (j : Fin N → Fin 3) (t : Fin N → ℝ) (l : Fin N) := point 1 (j l) (t l)

theorem sites_smooth {n : WithTop ℕ∞} (j : Fin N → Fin 3) : ContDiff ℝ n (sites j) := by
  refine contDiff_pi.mpr fun i => ?_
  simp only [sites, point_eq]
  fun_prop (disch := intros; positivity)

theorem sites_unit {j : Fin N → Fin 3} (hj : ∀ l, j l ≠ 1) (t : Fin N → ℝ) :
    ∀ l, ‖sites j t l‖ = 1 := fun l => unit (hj l).symm _

theorem sites_rational (j : Fin N → Fin 3) (v : Fin N → ℚ) :
    ∃ u : Fin N → Fin 3 → ℚ, ∀ l k, (u l k : ℝ) = sites j (fun l => (v l : ℝ)) l k := by
  refine ⟨fun l k => (1 + v l ^ 2)⁻¹ * ((if k = 1 then 1 - v l ^ 2 else 0) +
    (if k = j l then 2 * v l else 0)), fun l k => ?_⟩
  simp only [sites, point, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  split_ifs <;> simp_all

end
end Max.Hypotheses.PolyMax.Realization.AngularRank
