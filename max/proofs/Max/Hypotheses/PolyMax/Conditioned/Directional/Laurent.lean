import Max.Hypotheses.PolyMax.Conditioned.Directional.Kelvin
import Max.Hypotheses.PolyMax.Conditioned.Directional.Model
import Max.Hypotheses.PolyMax.Conditioned.Directional.Taylor

/-! # Clearing a pair of ordinary and inverted Taylor polynomials -/

namespace Max.Hypotheses.PolyMax.Conditioned.Directional

open Finset MvPolynomial

set_option autoImplicit false
noncomputable section

variable {m d : ℕ} {v : Space}

private theorem component_sum {ι : Type} (S : Finset ι) (f : ι → Space) (i : Fin 3) :
    (∑ k ∈ S, f k) i = ∑ k ∈ S, f k i :=
  map_sum (EuclideanSpace.proj i : Space →L[ℝ] ℝ) f S

private theorem homogeneous (M : Space [×m]→L[ℝ] Space) (i : Fin 3) :
    Degree m (fun z => M (fun _ => WithLp.toLp 2 z) i) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let a (r : Fin m → Fin 3) := M fun k => e (r k)
  have prod (r : Fin m → Fin 3) : Degree m (fun z => ∏ k, z (r k)) := by
    refine ⟨∏ k, X (r k), (totalDegree_finsetProd _ _).trans ?_, fun z => by simp⟩
    simp
  have h := Degree.sum (g := fun r z => a r i * ∏ k, z (r k)) univ
    fun r _ => (prod r).scale (a r i)
  apply h.congr
  intro z
  let y : Space := WithLp.toLp 2 z
  have repr : ∑ k, z k • e k = y := by
    simpa only [e, EuclideanSpace.basisFun_repr] using e.sum_repr y
  have expand : M (fun _ => y) = ∑ r : Fin m → Fin 3, (∏ k, z (r k)) • a r := by
    calc
      _ = M (fun _ => ∑ k, z k • e k) := by rw [repr]
      _ = _ := by
        rw [M.map_sum (fun _ k => z k • e k)]
        exact sum_congr rfl fun r _ => M.map_smul_univ (fun j => z (r j)) (fun j => e (r j))
  change _ = M (fun _ => y) i
  rw [expand]
  simp only [component_sum, PiLp.smul_apply, smul_eq_mul, mul_comm]

private theorem norm_sq : Degree 2 (fun z => ‖(WithLp.toLp 2 z : Space)‖^2) := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  exact Degree.sum (g := fun i z => z i ^ 2) _ fun i _ => (Degree.coord i).pow 2

/-- The ordinary and inverted parts use the same center in physical space,
taken as the origin in these functions of displacement. -/
structure Laurent where
  outer : Space → Space
  inner : Space → Space

namespace Laurent

def value (P : Laurent) (v : Space) := P.outer v + ‖v‖⁻¹ • P.inner (flip v)

def trunc (P : Laurent) (d : ℕ) : Laurent :=
  ⟨approx P.outer 0 d, approx P.inner 0 d⟩

private def clearedInner (P : Laurent) (d : ℕ) (v : Space) : Space :=
  ∑ j ∈ range d, (‖v‖^2)^(d-j) • ((j.factorial : ℝ)⁻¹ •
    iteratedFDeriv ℝ j P.inner 0 (fun _ => v))

/-- Clearing by the even power `2d+4` leaves a norm cube in the
inverted part. This keeps both vector terms twice differentiable. -/
def model (P : Laurent) (d : ℕ) : Model (3*d+4) where
  even v := (‖v‖^2)^(d+2) • approx P.outer 0 d v
  odd := P.clearedInner d
  first := by
    intro i
    simp only [approx, component_sum, PiLp.smul_apply, smul_eq_mul]
    refine ((norm_sq.pow (d+2)).mul (e := d) ?_).mono (by omega)
    exact Degree.sum (g := fun j z => (j.factorial : ℝ)⁻¹ *
      iteratedFDeriv ℝ j P.outer 0 (fun _ => WithLp.toLp 2 z) i) _
      fun j hj => ((homogeneous _ _).scale _).mono (mem_range.mp hj).le
  second := by
    intro i
    simp only [clearedInner, component_sum, PiLp.smul_apply, smul_eq_mul]
    refine Degree.sum (g := fun j z => (‖(WithLp.toLp 2 z : Space)‖^2)^(d-j) *
      ((j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j P.inner 0 (fun _ => WithLp.toLp 2 z) i))
      _ fun j hj => ?_
    have lt := mem_range.mp hj
    exact ((norm_sq.pow (d-j)).mul ((homogeneous _ _).scale _)).mono (by omega)

private theorem clear (hv : v ≠ 0) {j : ℕ} (hj : j ≤ d) :
    (‖v‖^2)^(d+2) * ‖v‖⁻¹ * (‖v‖^2)⁻¹ ^ j = ‖v‖^3 * (‖v‖^2)^(d-j) := by
  rw [pow_add, inv_pow, ← Nat.sub_add_cancel hj, pow_add, Nat.add_sub_cancel]
  have pos := norm_ne_zero_iff.mpr hv
  field_simp

theorem model_value (P : Laurent) (d : ℕ) (hv : v ≠ 0) :
    (P.model d).value v = (‖v‖^2)^(d+2) • (P.trunc d).value v := by
  change (‖v‖^2)^(d+2) • approx P.outer 0 d v + ‖v‖^3 • P.clearedInner d v =
    (‖v‖^2)^(d+2) • (approx P.outer 0 d v + ‖v‖⁻¹ • approx P.inner 0 d (flip v))
  rw [smul_add]
  congr 1
  rw [clearedInner, approx, flip_eq, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [(iteratedFDeriv ℝ j P.inner 0).map_smul_univ (fun _ => (‖v‖^2)⁻¹) (fun _ => v),
    prod_const, card_univ, Fintype.card_fin, smul_comm (j.factorial : ℝ)⁻¹ ((‖v‖^2)⁻¹ ^ j),
    smul_smul ‖v‖⁻¹, smul_smul ((‖v‖^2)^(d+2)), ← mul_assoc,
    clear hv (mem_range.mp hj).le, smul_smul (‖v‖^3)]

end Laurent
end
end Max.Hypotheses.PolyMax.Conditioned.Directional
