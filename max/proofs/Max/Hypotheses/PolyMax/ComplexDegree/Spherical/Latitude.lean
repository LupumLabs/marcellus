import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Gram
import Mathlib.Tactic.FinCases

/-! # Rotating a latitude and factoring its linear weights -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Spherical

open Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open scoped ComplexConjugate
attribute [local simp] Matrix.cons_val Matrix.cons_val_two Matrix.cons_val_three

private theorem sq_coordinates (x : Space) : ‖x‖^2 = (x 0)^2 + (x 1)^2 + (x 2)^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,sq_abs,add_assoc]

theorem pole_inner (v : Space) : ⟪pole,v⟫ = v 0 := by
  simp [pole,PiLp.inner_apply]

private def rotate (ζ : ℂ) (v : Space) : Space :=
  !₂[v 0,ζ.re * v 1 - ζ.im * v 2,ζ.im * v 1 + ζ.re * v 2]

private theorem parts (ζ : ℂ) (hζ : ‖ζ‖ = 1) : ζ.re^2 + ζ.im^2 = 1 := by
  rw [sq,sq,← Complex.normSq_apply,← Complex.sq_norm,hζ,one_pow]

private theorem norm_rotate (ζ : ℂ) (hζ : ‖ζ‖ = 1) (v : Space) : ‖rotate ζ v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),sq_coordinates,sq_coordinates]
  simp [rotate]
  linear_combination ((v 1)^2 + (v 2)^2) * parts ζ hζ

private theorem cancel (ζ : ℂ) (hζ : ‖ζ‖ = 1) (v : Space) :
    rotate (conj ζ) (rotate ζ v) = v := by
  ext i
  fin_cases i
  · rfl
  · simp [rotate]
    linear_combination (v 1) * parts ζ hζ
  · simp [rotate]
    linear_combination (v 2) * parts ζ hζ

def spin (ζ : ℂ) (hζ : ‖ζ‖ = 1) : Space ≃ₗᵢ[ℝ] Space where
  toFun := rotate ζ
  invFun := rotate (conj ζ)
  left_inv := cancel ζ hζ
  right_inv := by
    intro v
    simpa using cancel (conj ζ) (by simpa using hζ) v
  map_add' u v := by ext i; fin_cases i <;> simp [rotate] <;> ring
  map_smul' c u := by ext i; fin_cases i <;> simp [rotate] <;> ring
  norm_map' := norm_rotate ζ hζ

def vertical (v w : Space) := (1 + v 0) * (1 + w 0)

def lateral (v w : Space) : ℂ :=
  ⟨v 1 * w 1 + v 2 * w 2, v 1 * w 2 - v 2 * w 1⟩

theorem coordinate_range {v : Space} (h : ‖v‖ = 1) : 0 ≤ 1 + v 0 := by
  have a := abs_real_inner_le_norm pole v
  rw [pole_inner,norm_pole,h,one_mul] at a
  linarith [(abs_le.mp a).1]

theorem factor_spin (ζ : ℂ) (hζ : ‖ζ‖ = 1) {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖ζ * lateral v w + (vertical v w : ℂ)‖^2 =
      2 * vertical v w * (1 + ⟪v,spin ζ hζ w⟫) := by
  have eq : spin ζ hζ w = rotate ζ w := rfl
  have vv := sq_coordinates v
  have ww := sq_coordinates w
  rw [hv] at vv
  rw [hw] at ww
  rw [eq,Complex.sq_norm,Complex.normSq_apply]
  simp [vertical,lateral,rotate,PiLp.inner_apply,Fin.sum_univ_three]
  linear_combination
    ((v 1)^2+(v 2)^2)*((w 1)^2+(w 2)^2)*parts ζ hζ
      - ((w 1)^2+(w 2)^2)*vv - (1-(v 0)^2)*ww

end
end Max.Hypotheses.PolyMax.ComplexDegree.Spherical
