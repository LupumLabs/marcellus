import Max.Hypotheses.PolyMax.Parabola.Arc
import Max.Hypotheses.PolyMax.Projective.Level.Hankel

/-! # The speed of the cubic coefficient at an equilibrium off the plane

Along a curve of quartics with the three rows, parametrized by the third
moment, the derivative of the cubic coefficient at a quartic with four distinct
complex roots is -2/3 times the sum of 1/(Q'(u) S(u)) over the roots. Here S is
the Cauchy transform of charge over the cube of distance. At an equilibrium
without shared root the Hessian is nondegenerate exactly when this sum does
not vanish.

With no condition on the roots the derivative is -2/3 times the ratio of two
Hankel determinants of charge over the fifth power of distance, of sizes three
and four. At an equilibrium without shared root the quartic has a tangent
direction with unit drift of the third moment and zero cubic coefficient
exactly when the determinant of size three vanishes. When the roots are
distinct and none is shared, the determinant of size four is positive. So the
determinant of size three has the sign of the sum over the roots, and the
cubic coefficient moves against it.
-/

namespace Max.Hypotheses.PolyMax.Parabola

open Electrostatics Polynomial Set Filter Topology
open scoped Classical

set_option autoImplicit false
noncomputable section

open Challenge Projective.Moments Finset

variable {n : ℕ} {t c : Fin n → ℝ} {x : Space}

/-- Along a curve of quartics with the three rows, parametrized by the third moment,
that passes through the quartic of x and is differentiable there, the derivative of
the cubic coefficient is -2/3 times the real part of the sum of 1/(Q'(u) S(u)) over
the complex roots of the quartic, when these are distinct. The sum is real by
`Level.residue_conj`. The arc of `crossing` is such a curve. -/
theorem speed {γ : ℝ → Fin (2*1+2) → ℝ} (base : Level.poly 1 (γ (third t c x)) = quartic x)
    (diff : DifferentiableAt ℝ γ (third t c x))
    (lvl : ∀ᶠ s in 𝓝 (third t c x), Level.poly 1 (γ s) ∈ Level.level t c (3/2) 1 s)
    (sep : (quartic x).Separable) :
    HasDerivAt (fun s => γ s 3) (-(2/3) * (Level.residue t c (3/2) (quartic x)).re)
      (third t c x) := by
  have h := Level.speed lvl diff (base.symm ▸ sep)
  rw [base,show -(1/(3/2 : ℝ)) = -(2/3) by norm_num] at h
  exact h

/-- At an equilibrium off the plane whose quartic has four distinct complex roots and
shares none with the Cauchy transform, the Hessian is nondegenerate exactly when the
sum of 1/(Q'(u) S(u)) over the roots does not vanish. -/
theorem regular_iff_speed (h : x ∈ outside t c) (free : Level.Free t c (3/2) (quartic x))
    (sep : (quartic x).Separable) :
    HasNondegenerateHessianAt (potential c (site ∘ t)) x ↔
      Level.residue t c (3/2) (quartic x) ≠ 0 := by
  rw [hessian_iff_drift h,Ne,
    Level.residue_eq_zero_iff (quartic_mem_level h).1 free (by norm_num) sep]
  constructor
  · rintro reg ⟨P,ne,deg,flat⟩
    exact ne (reg P (Nat.le_of_lt_succ deg) flat)
  · intro none P deg flat
    by_contra ne
    exact none ⟨P,ne,Nat.lt_succ_of_le deg,flat⟩

private theorem quint (off : x 2 ≠ 0) (a : ℝ) :
    (quartic x).eval a ^ (3/2+1 : ℝ) = dist x (site a)^5 := by
  rw [Real.rpow_add (positive off a),cube,Real.rpow_one,eval_quartic]
  ring

/-- The Hankel matrix of size k of charge over the fifth power of distance. -/
def quintic (t c : Fin n → ℝ) (x : Space) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun m l => ∑ j, c j * t j ^ ((m : ℕ) + l) / dist x (site (t j)) ^ 5

/-- The Hankel matrix of size three of charge over the fifth power of distance is the
matrix `hankel`. -/
theorem quintic_three (t c : Fin n → ℝ) (x : Space) : quintic t c x 3 = hankel t c x :=
  rfl

/-- Off the plane the Hankel matrices of charge over the fifth power of distance are the
Hankel matrices of the weights of the quartic. -/
theorem quintic_gram (off : x 2 ≠ 0) (k : ℕ) :
    quintic t c x k = Level.gram t c (3/2) (quartic x) k := by
  ext m l
  simp only [quintic,Level.gram,Matrix.of_apply]
  exact sum_congr rfl fun j _ => by rw [quint off]

/-- Along a curve of quartics with the three rows, parametrized by the third moment,
that passes through the quartic of a point x off the plane and is differentiable there,
the Hankel determinant of size four of charge over the fifth power of distance does not
vanish, and the derivative of the cubic coefficient is -2/3 times the ratio of the Hankel
determinants of sizes three and four. -/
theorem speed_hankel {γ : ℝ → Fin (2*1+2) → ℝ} (off : x 2 ≠ 0)
    (base : Level.poly 1 (γ (third t c x)) = quartic x)
    (diff : DifferentiableAt ℝ γ (third t c x))
    (lvl : ∀ᶠ s in 𝓝 (third t c x), Level.poly 1 (γ s) ∈ Level.level t c (3/2) 1 s) :
    (quintic t c x 4).det ≠ 0 ∧
      HasDerivAt (fun s => γ s 3) (-(2/3) * ((hankel t c x).det / (quintic t c x 4).det))
        (third t c x) := by
  have h := Level.speed_gram lvl diff
  rw [base,show -(1/(3/2 : ℝ)) = -(2/3) by norm_num,← quintic_gram off,
    ← quintic_gram off] at h
  exact h

/-- At an equilibrium off the plane whose quartic shares no root with the Cauchy transform,
the quartic has a tangent direction with unit drift of the third moment and zero cubic
coefficient exactly when the determinant of `hankel` vanishes. -/
theorem turn_iff_hankel (h : x ∈ outside t c) (free : Level.Free t c (3/2) (quartic x)) :
    (∃ P, Level.Tangent t c (3/2) 1 (quartic x) P ∧
      Level.drift t c (3/2) (quartic x) P 3 = 1 ∧ P.coeff 3 = 0) ↔
      (hankel t c x).det = 0 := by
  have key := Level.turn_iff_gram (quartic_mem_level h).1 free (by norm_num : (3/2 : ℝ) ≠ 0)
  rw [← quintic_gram h.2] at key
  exact key

/-- At an equilibrium off the plane whose quartic has four distinct complex roots and
shares none with the Cauchy transform, the Hankel determinant of size four of charge over
the fifth power of distance is positive. -/
theorem quintic_pos (h : x ∈ outside t c) (free : Level.Free t c (3/2) (quartic x))
    (sep : (quartic x).Separable) : 0 < (quintic t c x 4).det := by
  have pos := Level.gram_det_sign (quartic_mem_level h).1 free sep
  rw [← quintic_gram h.2] at pos
  simpa using pos

/-- At an equilibrium off the plane whose quartic has four distinct complex roots and
shares none with the Cauchy transform, the determinant of `hankel` is the Hankel
determinant of size four, which is positive by `quintic_pos`, times the real part of the
sum of 1/(Q'(u) S(u)) over the roots. -/
theorem hankel_residue (h : x ∈ outside t c) (free : Level.Free t c (3/2) (quartic x))
    (sep : (quartic x).Separable) :
    (hankel t c x).det =
      (quintic t c x 4).det * (Level.residue t c (3/2) (quartic x)).re := by
  have eq := Level.gram_residue (quartic_mem_level h).1 free (by norm_num) sep
  rw [← quintic_gram h.2,← quintic_gram h.2] at eq
  exact eq

end
end Max.Hypotheses.PolyMax.Parabola
