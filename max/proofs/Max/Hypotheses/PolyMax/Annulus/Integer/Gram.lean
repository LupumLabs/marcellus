import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.Basic

/-! # Integer column conditioning by the Gram determinant

For at most four independent integral columns in five coordinates,
the Gram determinant is a nonzero integer. Replacing one column in
the Gram matrix recovers the corresponding coefficient. -/

namespace Max.Hypotheses.PolyMax.Annulus.Integer

open Matrix Finset
open scoped ComplexOrder

set_option autoImplicit false
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {A : Matrix κ ι ℂ} {H : ℝ}

private theorem sign_norm (u : ℤˣ) : ‖((u : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private theorem replacement {B : Matrix ι ι ℂ} {w : ι → ℂ} {V W : ℝ}
    (size : Fintype.card ι ≤ 4) (sv : 1 ≤ V) (sw : 0 ≤ W)
    (hb : ∀ i j, ‖B i j‖ ≤ V) (hw : ∀ i, ‖w i‖ ≤ W) (j : ι) :
    ‖(B.updateCol j w).det‖ ≤ 24 * (W * V ^ 3) := by
  rw [Matrix.det_apply']
  refine (norm_sum_le_of_le _ (n := fun _ => W * V ^ 3) ?_).trans ?_
  · intro σ _
    rw [norm_mul, sign_norm, one_mul, norm_prod, ← mul_prod_erase _ _ (mem_univ j),
      Matrix.updateCol_self]
    apply mul_le_mul (hw _) _ (by positivity) sw
    calc
      _ ≤ ∏ _i ∈ univ.erase j, V := by
        refine prod_le_prod (fun _ _ => norm_nonneg _) (fun i hi => ?_)
        rw [Matrix.updateCol_ne (mem_erase.mp hi).1]
        exact hb _ _
      _ ≤ V ^ 3 := by
        rw [prod_const, card_erase_of_mem (mem_univ _), card_univ]
        exact pow_le_pow_right₀ sv (by omega)
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_perm]
  have h : (Fintype.card ι).factorial ≤ 24 := (Nat.factorial_le size).trans (by decide)
  have : 0 < V := by linarith
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

private theorem gram_lower (ints : ∀ i j, ∃ z : ℤ, A i j = z)
    (li : LinearIndependent ℂ A.col) : 1 ≤ ‖(Aᴴ * A).det‖ := by
  have inj : Function.Injective A.mulVecLin := Matrix.mulVec_injective_iff.mpr li
  have inv : IsUnit (Aᴴ * A) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective (Aᴴ * A).mulVecLin
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_conjTranspose_mul_self]
    exact LinearMap.ker_eq_bot.mpr inj
  have ne := ((Matrix.isUnit_iff_isUnit_det _).mp inv).ne_zero
  choose t ht using ints
  let G : Matrix ι ι ℤ := Matrix.of fun i j => ∑ a, t a i * t a j
  have eq : (Int.castRingHom ℂ).mapMatrix G = Aᴴ * A := by
    ext i j : 1
    simp [RingHom.mapMatrix_apply, G, Matrix.mul_apply, ht]
  have det : (Aᴴ * A).det = (G.det : ℂ) := by
    rw [← eq, ← RingHom.map_det]
    rfl
  rw [det, Complex.norm_intCast]
  rw [det] at ne
  exact_mod_cast Int.one_le_abs (show G.det ≠ 0 from by exact_mod_cast ne)

omit [Fintype ι] [DecidableEq ι] in
private theorem gram_estimate (height : Fintype.card κ ≤ 5)
    (hH : 2 ≤ H) (ha : ∀ i j, ‖A i j‖ ≤ H^4)
    {v : κ → ℂ} {V : ℝ} (sv : 0 ≤ V) (hv : ∀ i, ‖v i‖ ≤ V) (j : ι) :
    ‖(Aᴴ *ᵥ v) j‖ ≤ H^7 * V := by
  have hp : 0 < H := by linarith
  rw [Matrix.mulVec, dotProduct]
  refine (norm_sum_le_of_le _ (n := fun _ => H^4 * V) ?_).trans ?_
  · intro i _
    rw [norm_mul, Matrix.conjTranspose_apply, norm_star]
    exact mul_le_mul (ha _ _) (hv _) (norm_nonneg _) (by positivity)
  rw [sum_const, nsmul_eq_mul, card_univ, ← mul_assoc]
  have step : (Fintype.card κ : ℝ) ≤ H^3 := by
    have pow : (2:ℝ)^3 ≤ H^3 := by gcongr
    exact (show (Fintype.card κ : ℝ) ≤ 5 by exact_mod_cast height).trans (by linarith)
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right step (by positivity)).trans_eq (by ring)) sv

/-- A maximum norm estimate for complex coefficients in a combination
of at most four linearly independent integer columns. -/
theorem coefficient (size : Fintype.card ι ≤ 4) (height : Fintype.card κ ≤ 5)
    (hH : 2 ≤ H) (ha : ∀ i j, ‖A i j‖ ≤ H^4)
    (ints : ∀ i j, ∃ z : ℤ, A i j = z) (li : LinearIndependent ℂ A.col)
    (c : ι → ℂ) (j : ι) :
    ‖c j‖ ≤ H^50 * ‖A *ᵥ c‖ := by
  have hp : 0 < H := by linarith
  let B := Aᴴ * A
  have bound (i j : ι) : ‖B i j‖ ≤ H^11 := by
    have e := gram_estimate height hH ha (v := A.col j) (by positivity : 0 ≤ H^4)
      (fun k => ha k j) i
    exact e.trans_eq (by ring)
  let w := Aᴴ *ᵥ (A *ᵥ c)
  have hw (i : ι) : ‖w i‖ ≤ H^7 * ‖A *ᵥ c‖ :=
    gram_estimate height hH ha (norm_nonneg _) (norm_le_pi_norm _) i
  have det : (B.updateCol j w).det = c j * B.det := by
    have e : w = (fun k => ∑ i, c i • B k i) := by
      unfold w
      rw [Matrix.mulVec_mulVec]
      ext i : 1
      simp only [B, Matrix.mulVec, dotProduct, smul_eq_mul]
      exact sum_congr rfl fun _ _ => mul_comm ..
    rw [e, Matrix.det_updateCol_sum]
    rfl
  have low : 1 ≤ ‖B.det‖ := gram_lower ints li
  calc
    _ ≤ ‖c j‖ * ‖B.det‖ := le_mul_of_one_le_right (norm_nonneg _) low
    _ = ‖(B.updateCol j w).det‖ := by rw [det, norm_mul]
    _ ≤ 24 * ((H^7 * ‖A *ᵥ c‖) * (H^11) ^ 3) :=
      replacement size (one_le_pow₀ (by linarith)) (by positivity) bound hw j
    _ = 24 * (H^40 * ‖A *ᵥ c‖) := by ring
    _ ≤ H^10 * (H^40 * ‖A *ᵥ c‖) := by
      have pow : (2:ℝ)^10 ≤ H^10 := by gcongr
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end
end Max.Hypotheses.PolyMax.Annulus.Integer
