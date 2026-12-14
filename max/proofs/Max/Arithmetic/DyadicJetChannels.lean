import Max.Arithmetic.DyadicJetIntegral
import Max.Arithmetic.DyadicJetInterleave

/-!
# The two paired spectra over the rationals integral at two

The odd channels use independent lower bases. In even order the
fourteen-bit gap permits the coupled elimination. The same denominator
shift is retained in every valuation.
-/

namespace Max.Arithmetic.DyadicJetChannels

open Matrix DyadicJetWeighted DyadicJetIntegral DyadicJetElimination DyadicJetSpectrum

noncomputable section

set_option autoImplicit false

/-- The reduced channels with scalar output rows reversed. -/
def action (n : ℕ) (c : R) (f g : ℕ → R) (x : Vectors R n) : Vectors R n :=
  if (n+1)%2 = 0 then DyadicJetInterleave.action c f x
  else fun i => ((hankel (n+1) f *ᵥ fun j => (x j).1) i,
    (c+4) * (hankel (n+1) g *ᵥ fun j => (x j).2) i)

variable {n s : ℕ}

private theorem residue (c : R) (hc : (c : ℚ) = 64/9) : 128 ∣ c - 64 := by
  have e : (9 : R) * c = 64 := by
    apply Subtype.ext
    change 9 * (c : ℚ) = 64
    norm_num [hc]
  obtain ⟨u, hu⟩ := units (4 : R)
  refine ⟨u⁻¹.val * (-4), ?_⟩
  have h : u.val * (c - 64) = 128 * (-4) := by
    rw [hu]
    linear_combination e
  calc
    _ = u⁻¹.val * (u.val * (c - 64)) := by simp [← mul_assoc]
    _ = _ := by rw [h]; ring

private theorem second (c : R) (hc : (c : ℚ) = 64/9) :
    (c : ℚ) + 4 ≠ 0 ∧ padicValRat 2 ((c : ℚ) + 4) = 2 := by
  have h : padicValNat 2 100 = 2 := DyadicJetEndpoint.valuation_eq (by decide) (by decide)
  have g : padicValNat 2 9 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  rw [hc, show (64/9+4 : ℚ) = (↑(100 : ℕ) : ℚ) / ↑(9 : ℕ) by norm_num,
    padicValRat.div (by norm_num) (by norm_num), padicValRat.of_nat, padicValRat.of_nat, h, g]
  norm_num

private theorem gap {d : Fin (n+1) → R}
    (hd : ∀ i, (d i : ℚ) ≠ 0 ∧ padicValRat 2 (d i : ℚ) = (s : ℤ) - scalar (n+1) i.val)
    (i : Fin n) : d i.castSucc * 2^14 ∣ d i.succ := by
  have h : (14 : ℕ) ≤ padicValRat 2 ((d i.succ : ℚ) / (d i.castSucc : ℚ)) := by
    rw [padicValRat.div (hd _).1 (hd _).1, (hd _).2, (hd _).2]
    have lo := from_scalar i.castSucc.isLt
    have hi := from_scalar i.succ.isLt
    have down := DyadicJetSpectrum.drop i.succ.isLt
    by_cases even : (n+1)%2 = 0 <;> simp [even] at lo hi ⊢ <;> omega
  obtain ⟨q, eq, hq⟩ := lift_dvd (m := 14) h
  have mul : d i.succ = d i.castSucc * q := by
    apply Subtype.ext
    change (d i.succ : ℚ) = (d i.castSucc : ℚ) * (q : ℚ)
    rw [eq, mul_div_cancel₀ _ (hd _).1]
  rw [mul]
  exact mul_dvd_mul_left _ hq

private abbrev Square (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) R

private def both (A B : Square n) (x : Vectors R n) : Vectors R n :=
  fun i => ((A *ᵥ fun j => (x j).1) i, (B *ᵥ fun j => (x j).2) i)

private def bases (A B : Square n) (a : IsUnit A.det) (b : IsUnit B.det) :
    Vectors R n ≃ₗ[R] Vectors R n where
  toFun := both A B
  invFun := both A⁻¹ B⁻¹
  left_inv x := by
    ext i <;> simp [both, mulVec_mulVec, Matrix.nonsing_inv_mul A a, Matrix.nonsing_inv_mul B b]
  right_inv x := by
    ext i <;> simp [both, mulVec_mulVec, Matrix.mul_nonsing_inv A a, Matrix.mul_nonsing_inv B b]
  map_add' x y := by
    ext i <;> simp [both, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    ext i <;> simp [both, mulVec, dotProduct, Finset.mul_sum, mul_left_comm a]

private theorem unit {A : Square n} (low : Lower 128 A) : IsUnit A.det := by
  rw [det_of_lowerTriangular A (fun i j lt => low.above i j lt)]
  simp [low.diag]

private theorem odd (c : R) (f g : ℕ → R) (par : (n+1)%2 ≠ 0)
    {L M : Square n} {d e : Fin (n+1) → R}
    (low : Lower 128 L) (hf : hankel (n+1) f = L * Matrix.diagonal d * Lᵀ)
    (low' : Lower 128 M) (hg : hankel (n+1) g = M * Matrix.diagonal e * Mᵀ) :
    ∃ P Q : Vectors R n ≃ₗ[R] Vectors R n, ∀ x, action n c f g (Q x) =
      P (fun i => (d i * (x i).1, ((c+4)*e i) * (x i).2)) := by
  have l : IsUnit Lᵀ.det := by rw [det_transpose]; exact unit low
  have m : IsUnit Mᵀ.det := by rw [det_transpose]; exact unit low'
  refine ⟨bases L M (unit low) (unit low'), (bases Lᵀ Mᵀ l m).symm, fun x => ?_⟩
  change action n c f g (both Lᵀ⁻¹ Mᵀ⁻¹ x) = both L M _
  have first (A : Square n) (ha : IsUnit Aᵀ.det) (v y : Fin (n+1) → R) :
      (A * Matrix.diagonal v * Aᵀ) *ᵥ (Aᵀ⁻¹ *ᵥ y) = A *ᵥ fun i => v i * y i := by
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ha, Matrix.mul_one,
      ← mulVec_mulVec]
    simp only [show Matrix.diagonal v *ᵥ y = fun i => v i * y i from funext (mulVec_diagonal v y)]
  have eq : (fun i => (c+4)*e i * (x i).2) =
      (c+4) • (fun i => e i * (x i).2) := by ext i; simp [mul_assoc]
  ext i <;> simp only [action, if_neg par, hf, hg, both, first L l, first M m,
    eq, mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- The paired diagonal, including the common clearing exponent s.
The minus channel alone determines both entries at even order. -/
theorem assemble (n s : ℕ) (c : R) (hc : (c : ℚ) = 64/9) (f g : ℕ → R)
    {L M : Matrix (Fin (n+1)) (Fin (n+1)) R} {d e : Fin (n+1) → R}
    (low : Lower 128 L) (hf : hankel (n+1) f = L * Matrix.diagonal d * Lᵀ)
    (hd : ∀ i, (d i : ℚ) ≠ 0 ∧ padicValRat 2 (d i : ℚ) = (s : ℤ) - scalar (n+1) i.val)
    (low' : Lower 128 M) (hg : hankel (n+1) g = M * Matrix.diagonal e * Mᵀ)
    (he : ∀ i, (e i : ℚ) ≠ 0 ∧ padicValRat 2 (e i : ℚ) = (s : ℤ) - scalar (n+1) i.val) :
    ∃ P Q : Vectors R n ≃ₗ[R] Vectors R n, ∃ a b : Fin (n+1) → R,
      (∀ i, (a i : ℚ) ≠ 0 ∧ padicValRat 2 (a i : ℚ) = (s : ℤ) - start (n+1) i.val ∧
        (b i : ℚ) ≠ 0 ∧ padicValRat 2 (b i : ℚ) =
          (s : ℤ) - (start (n+1) i.val - spacing (n+1))) ∧
      ∀ x, action n c f g (Q x) = P (fun i => (a i * (x i).1, b i * (x i).2)) := by
  by_cases even : (n+1)%2 = 0
  · obtain ⟨P, Q, eq⟩ := DyadicJetInterleave.assemble units c (residue c hc) f low hf (gap hd)
    refine ⟨P, Q, fun i => 2 * d i, fun i => 128 * d i, fun i => ?_, ?_⟩
    · have spec := from_scalar i.isLt
      simp [even] at spec
      obtain ⟨ne, val⟩ := hd i
      change 2 * (d i : ℚ) ≠ 0 ∧ padicValRat 2 (2 * (d i : ℚ)) = _ ∧
        128 * (d i : ℚ) ≠ 0 ∧ padicValRat 2 (128 * (d i : ℚ)) = _
      have depth : padicValRat 2 128 = 7 := by
        rw [show (128 : ℚ) = 2^7 by norm_num, padicValRat.pow, two]
        norm_num
      rw [padicValRat.mul (by norm_num) ne, padicValRat.mul (by norm_num) ne, two, depth, val]
      exact ⟨mul_ne_zero (by norm_num) ne, by omega, mul_ne_zero (by norm_num) ne, by omega⟩
    intro x
    rw [action, if_pos even]
    exact eq x
  obtain ⟨P, Q, eq⟩ := odd c f g even low hf low' hg
  refine ⟨P, Q, d, fun i => (c+4)*e i, fun i => ?_, eq⟩
  have spec := from_scalar i.isLt
  simp [even] at spec
  obtain ⟨nz, depth⟩ := second c hc
  obtain ⟨ne, val⟩ := he i
  refine ⟨(hd i).1, (hd i).2.trans (by omega), mul_ne_zero nz ne, ?_⟩
  change padicValRat 2 (((c : ℚ) + 4) * (e i : ℚ)) = _
  rw [padicValRat.mul nz ne, depth, val]
  omega

end
end Max.Arithmetic.DyadicJetChannels
