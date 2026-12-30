import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Interpolate
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Translation divisibility and additive stabilizers

A nonzero rational plane polynomial dividing its translate is fixed by that
translation. The quotient has degree zero and the leading comparison forces the
scalar to be one. Translation invariance in one direction extends along its whole
rational line by univariate interpolation at the nonnegative integers.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Translation

open MvPolynomial ThreeLogZeroAndDeterminantHypotheses Filtration Triangle Interpolate

set_option autoImplicit false
noncomputable section

variable {f g : Plane} {a b : Point}

theorem ext_eval (h : ∀ x, atPoint x f = atPoint x g) : f = g := by
  apply MvPolynomial.funext
  intro z
  have e : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
  simpa [atPoint, e] using h (z 0, z 1)

theorem eval_shift (a x : Point) (f : Plane) :
    atPoint x (translate2 a f) = atPoint (x + a) f := by
  have e : (atPoint x).comp (translate2 a) = atPoint (x + a) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [shift_C, atPoint]
    intro i
    fin_cases i <;> simp [shift_X, atPoint]
  exact DFunLike.congr_fun e f

theorem shift_zero (f : Plane) : translate2 (0 : Point) f = f := by
  apply ext_eval
  intro x
  rw [eval_shift, add_zero]

theorem shift_add (a b : Point) (f : Plane) :
    translate2 a (translate2 b f) = translate2 (a + b) f := by
  apply ext_eval
  intro x
  rw [eval_shift, eval_shift, eval_shift, add_assoc]

def equiv (a : Point) : Plane ≃+* Plane where
  __ := translate2 a
  toFun := translate2 a
  invFun := translate2 (-a)
  left_inv := fun f => by rw [shift_add, neg_add_cancel, shift_zero]
  right_inv := fun f => by rw [shift_add, add_neg_cancel, shift_zero]

theorem irreducible (hf : Irreducible f) (a : Point) : Irreducible (translate2 a f) :=
  hf.map (equiv a)

theorem positive_degree (hf : Irreducible f) : 0 < f.totalDegree := by
  by_contra! bad
  have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero bad)
  have hn : coeff 0 f ≠ 0 := C_ne_zero.mp (e ▸ hf.ne_zero : (C (coeff 0 f) : Plane) ≠ 0)
  exact hf.not_isUnit (e.symm ▸ IsUnit.map C (isUnit_iff_ne_zero.mpr hn))

theorem fixed_of_dvd (hf : f ≠ 0) (h : f ∣ translate2 a f) : translate2 a f = f := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨nz, de⟩ := shift_degree a hf
  have un : u ≠ 0 := fun e => nz (by rw [hu, e, mul_zero])
  rw [hu, totalDegree_mul_of_isDomain hf un] at de
  have he : u = C (coeff 0 u) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  by_contra hne
  have nc : coeff 0 u - 1 ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e, map_one] at he
    exact hne (by rw [hu, he, mul_one])
  have diff : translate2 a f - f = f * C (coeff 0 u - 1) := by
    rw [hu, map_sub, map_one, ← he, mul_sub, mul_one]
  have lt := (shift a f).lower.resolve_left (sub_ne_zero.mpr hne)
  rw [diff, totalDegree_mul_of_isDomain hf (C_ne_zero.mpr nc), totalDegree_C] at lt
  exact lt_irrefl _ lt

/-- Distinct classes of inverse translates are detected by their difference. -/
theorem difference (hf : f ≠ 0) (h : translate2 (-a) f ∣ translate2 (-b) f) :
    translate2 (a - b) f = f := by
  apply fixed_of_dvd hf
  have e := map_dvd (translate2 a) h
  rwa [shift_add, shift_add, add_neg_cancel, shift_zero, ← sub_eq_add_neg] at e

/-- Restriction to x + t a, with a rational parameter t. -/
def line (x a : Point) : Plane →+* Polynomial ℚ :=
  eval₂Hom Polynomial.C
    ![Polynomial.C x.1 + Polynomial.X * Polynomial.C a.1,
      Polynomial.C x.2 + Polynomial.X * Polynomial.C a.2]

theorem eval_line (x a : Point) (t : ℚ) (f : Plane) :
    Polynomial.eval t (line x a f) = atPoint (x + t • a) f := by
  have e : (Polynomial.evalRingHom t).comp (line x a) = atPoint (x + t • a) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [line, atPoint]
    intro i
    fin_cases i <;> simp [line, atPoint] <;> exact mul_comm _ _
  exact DFunLike.congr_fun e f

theorem fixed_nat (h : translate2 a f = f) (x : Point) (n : ℕ) :
    atPoint (x + n • a) f = atPoint x f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc, ← eval_shift, h, ih]

theorem fixed_rat (h : translate2 a f = f) (x : Point) (t : ℚ) :
    atPoint (x + t • a) f = atPoint x f := by
  have e : line x a f = Polynomial.C (atPoint x f) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_
    rintro _ ⟨n, rfl⟩
    change Polynomial.eval _ _ = Polynomial.eval _ _
    rw [eval_line, Polynomial.eval_C, Nat.cast_smul_eq_nsmul, fixed_nat h]
  rw [← eval_line, e, Polynomial.eval_C]

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Translation
