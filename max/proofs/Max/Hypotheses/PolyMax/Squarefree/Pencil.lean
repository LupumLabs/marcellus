import Max.Hypotheses.PolyMax.Squarefree.Separable
import Max.Hypotheses.PolyMax.Squarefree.Complex

/-! # A pencil of parallel lines through a squarefree hypersurface

Translate the multivariate variables by a new variable times a fixed
direction. This is an automorphism of the enlarged polynomial ring, so
squarefreeness survives. A Bézout certificate in the new variable gives
a polynomial exceptional set for the starting point of the line.
-/

namespace Max.Hypotheses.PolyMax.HarmonicForm

open Polynomial Finset

set_option autoImplicit false
noncomputable section

variable {σ : Type*}

/-- Substitution of `x + t v` for the original variables, with `t` the outer
polynomial variable. -/
def pencil (v : σ → ℝ) : MvPolynomial σ ℝ →+* Polynomial (MvPolynomial σ ℝ) :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
    (fun i => C (MvPolynomial.X i) + X * C (MvPolynomial.C (v i)))

private theorem pencil_C (v : σ → ℝ) (a : ℝ) :
    pencil v (MvPolynomial.C a) = C (MvPolynomial.C a) :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem pencil_X (v : σ → ℝ) (i : σ) :
    pencil v (MvPolynomial.X i) = C (MvPolynomial.X i) + X * C (MvPolynomial.C (v i)) :=
  MvPolynomial.eval₂Hom_X' _ _ _

private def shift (v : σ → ℝ) : Polynomial (MvPolynomial σ ℝ) →+* Polynomial (MvPolynomial σ ℝ) :=
  eval₂RingHom (pencil v) X

private theorem shift_C (v : σ → ℝ) (p : MvPolynomial σ ℝ) : shift v (C p) = pencil v p :=
  eval₂_C _ _

private theorem shift_X (v : σ → ℝ) : shift v X = X := eval₂_X _ _

private theorem inverse_shift (v : σ → ℝ) (p : Polynomial (MvPolynomial σ ℝ)) :
    shift (-v) (shift v p) = p := by
  have eq : (shift (-v)).comp (pencil v) = C := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, pencil_C, shift_C, pencil_C]
    · intro i
      simp only [RingHom.comp_apply, pencil_X, map_add, shift_C, map_mul, shift_X,
        pencil_C, Pi.neg_apply, map_neg]
      ring
  have id : (shift (-v)).comp (shift v) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro p
      rw [RingHom.comp_apply, shift_C]
      exact DFunLike.congr_fun eq p
    · rw [RingHom.comp_apply, shift_X, shift_X, RingHom.id_apply]
  exact DFunLike.congr_fun id p

private theorem squarefree_C {R : Type*} [CommRing R] [IsDomain R] {p : R}
    (hp : Squarefree p) : Squarefree (C p) := by
  intro f h
  have bd := natDegree_le_of_dvd ((dvd_mul_right f f).trans h) (C_ne_zero.mpr hp.ne_zero)
  rw [natDegree_C] at bd
  have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero bd)
  rw [eq, ← map_mul, C_dvd_iff_dvd_coeff] at h
  rw [eq]
  exact (hp _ (by simpa using h 0)).map C

theorem pencil_squarefree {p : MvPolynomial σ ℝ} (hp : Squarefree p) (v : σ → ℝ) :
    Squarefree (pencil v p) := by
  intro f h
  rw [← shift_C] at h
  have h' := _root_.map_dvd (shift (-v)) h
  rw [map_mul, inverse_shift] at h'
  have unit := ((squarefree_C hp) _ h').map (shift v)
  rwa [show shift v (shift (-v) f) = f by simpa using inverse_shift (-v) f] at unit

variable [Fintype σ]

private theorem derivative_pencil (v : σ → ℝ) (p : MvPolynomial σ ℝ) :
    derivative (pencil v p) =
      ∑ i, C (MvPolynomial.C (v i)) * pencil v (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [pencil_C]
  | add f g hf hg => simp [hf, hg, mul_add, sum_add_distrib]
  | mul_X f j hf =>
    rw [map_mul, derivative_mul, hf, pencil_X, map_add, derivative_mul,
      derivative_C, derivative_X, derivative_C, one_mul, mul_zero, add_zero, zero_add]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
      pencil_X, mul_add, sum_add_distrib, sum_mul, Pi.single_apply]
    congr 1
    · simp only [mul_assoc]
    · rw [sum_eq_single j]
      · simp [mul_comm]
      · intro i _ hi
        simp [Ne.symm hi]
      · simp

/-- Directional derivative of the complexified real polynomial at a complex point. -/
def directional (p : MvPolynomial σ ℝ) (z : σ → ℂ) (v : σ → ℝ) : ℂ :=
  ∑ i, (v i : ℂ) * MvPolynomial.eval z (lift (MvPolynomial.pderiv i p))

/-- The exceptional set is algebraic and proper. Off it, all complex intersections
along a parallel line are transverse. The direction is arbitrary. -/
theorem pencil_transverse {p : MvPolynomial σ ℝ} (hp : Squarefree p) (v : σ → ℝ) :
    ∃ d : MvPolynomial σ ℝ, d ≠ 0 ∧ ∀ w : σ → ℝ, MvPolynomial.eval w d ≠ 0 →
      ∀ t : ℂ, let z := fun i => (w i : ℂ) + t * v i
               MvPolynomial.eval z (lift p) = 0 → directional p z v ≠ 0 := by
  letI : CharZero (MvPolynomial σ ℝ) := ⟨fun _ _ h => Nat.cast_injective (R := ℝ)
    (MvPolynomial.C_injective σ ℝ (by simpa only [map_natCast] using h))⟩
  obtain ⟨d, hd, a, b, eq⟩ := bezout (pencil_squarefree hp v)
  refine ⟨d, hd, ?_⟩
  intro w hw t z zero dz
  let e := Complex.ofRealHom.comp (MvPolynomial.eval w)
  let u := eval₂RingHom e t
  have ec (p : MvPolynomial σ ℝ) : u (C p) = ↑(MvPolynomial.eval w p) := eval₂_C _ _
  have ex : u X = t := eval₂_X _ _
  have spec : u.comp (pencil v) = (MvPolynomial.eval z).comp lift := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [pencil_C, ec, lift]
    · intro i
      simp [pencil_X, ec, ex, lift, z]
      exact mul_comm _ _
  have spec' (q : MvPolynomial σ ℝ) :
      u (pencil v q) = MvPolynomial.eval z (lift q) := DFunLike.congr_fun spec q
  have du : u (derivative (pencil v p)) = 0 := by
    simpa only [derivative_pencil, map_sum, map_mul, ec, MvPolynomial.eval_C, spec']
      using! dz
  have h := congrArg u eq
  rw [map_add, map_mul, map_mul, du, spec', zero, mul_zero, mul_zero, add_zero, ec] at h
  exact hw (Complex.ofReal_eq_zero.mp h.symm)

end
end Max.Hypotheses.PolyMax.HarmonicForm
