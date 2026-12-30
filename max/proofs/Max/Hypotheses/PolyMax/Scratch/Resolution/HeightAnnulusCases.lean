import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusEstimate

/-! # The four possible balances at a nonflat root

The small parameter is 2^−(L+48). If the interior unsigned slope
dominates, the derivative lower bound forces a surviving signed
monopole, so the centre force controls the radius squared. Balanced
slopes and a large exterior force also confine the radii. The remaining
case is precisely a weak interior and small centre force, with a strong
exterior derivative. No lower bound on the charge sum is assumed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusCases

open Electrostatics HeightAnnulusSplit HeightAnnulusEstimate BranchSpectrum

set_option autoImplicit false
noncomputable section

def depth (L : ℕ) := L+48

def tol (L : ℕ) := ((2:ℝ)^depth L)⁻¹

theorem positive (L : ℕ) : 0 < tol L := by unfold tol; positivity

theorem price (L : ℕ) : 2^L * tol L = (2:ℝ)⁻¹ ^ 48 := by
  rw [tol,depth,pow_add,mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,inv_pow]

theorem tiny (L : ℕ) : 2^48 * tol L ≤ 1 := by
  rw [tol,← div_eq_mul_inv,div_le_one (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) (by unfold depth; omega)

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c x : Space}
  {A : Finset (Fin n)} {I J S D F r : ℝ}

def Balance (L : ℕ) (I S D F r : ℝ) : Prop :=
  (0 < I ∧ tol L * I * r ≤ F ∧ F ≤ 2 * I * r) ∨
  (0 < S ∧ tol L * S ≤ I ∧ tol L * I ≤ S) ∨
  (0 < S ∧ tol L * S * r ≤ F ∧ F ≤ 2048 * S * r) ∨
  (0 < S ∧ I ≤ tol L * S ∧ F ≤ tol L * S * r ∧ 2*S < 2^(L+4)*D)

theorem balance (rp : 0 < r) (ip : 0 ≤ I) (sp : 0 ≤ S)
    (abs : J ≤ I) (db : D ≤ 4*S)
    (eq : |J*r-F| ≤ 516*(tol L*I+S)*r)
    (strong : I+S < 4*2^L*(16384*tol L*(I+S)+4*J+D)) :
    Balance L I S D F r := by
  have tp := positive L
  have small := tiny L
  have gain : (0:ℝ) < 2^L := by positivity
  have frac : tol L ≤ 1 := by linarith only [small,tp]
  by_cases near : S ≤ tol L * I
  · left
    have si := near.trans (mul_le_of_le_one_left ip frac)
    have im : 2048 * tol L * I < J := by
      by_contra! le
      have smallS := mul_le_mul_of_nonneg_left si (mul_nonneg gain.le tp.le)
      have smallJ := mul_le_mul_of_nonneg_left le gain.le
      have smallD := mul_le_mul_of_nonneg_left (db.trans
        (mul_le_mul_of_nonneg_left near (by norm_num))) gain.le
      have budget := congrArg (fun a : ℝ => a*I) (price L)
      linarith only [strong,smallS,smallJ,smallD,budget,ip,sp]
    have pos : 0 < I := (show 0 ≤ 2048 * tol L * I by positivity).trans_lt (im.trans_le abs)
    have lo := (abs_le.mp eq).2
    have hi := (abs_le.mp eq).1
    have b := mul_le_mul_of_nonneg_right near rp.le
    refine ⟨pos,?_,?_⟩
    · linarith only [lo,b,mul_lt_mul_of_pos_right im rp,show 0 ≤ tol L*I*r by positivity]
    linarith only [hi,b,mul_le_mul_of_nonneg_right abs rp.le,
      mul_le_mul_of_nonneg_right small (show 0 ≤ I*r by positivity),
      show 0 ≤ I*r by positivity]
  have pos : 0 < S := (mul_nonneg tp.le ip).trans_lt (lt_of_not_ge near)
  by_cases far : I ≤ tol L*S
  · have is := far.trans (mul_le_of_le_one_left sp frac)
    by_cases large : tol L*S*r ≤ F
    · right; right; left
      refine ⟨pos,large,?_⟩
      have tie := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left ip frac).trans is) rp.le
      linarith only [(abs_le.mp eq).1,tie,mul_le_mul_of_nonneg_right (abs.trans is) rp.le,
        mul_nonneg sp rp.le]
    right; right; right
    refine ⟨pos,far,le_of_not_ge large,?_⟩
    rw [pow_add]
    have b := mul_le_mul_of_nonneg_left is (mul_nonneg gain.le tp.le)
    have j := mul_le_mul_of_nonneg_left (abs.trans far) gain.le
    have budget := congrArg (fun a : ℝ => a*S) (price L)
    linarith only [strong,b,j,budget,ip,sp]
  exact Or.inr (Or.inl ⟨pos,le_of_not_ge far,le_of_not_ge near⟩)

theorem classify (h : Split A p c x (tol L)) (root : Equilibrium p q x)
    (strong : ¬ Flat p q x L) :
    Balance L (mass A q / dist x c^3) (farSlope A p q c) ‖linear A p q c‖
      ‖force A p q c‖ (dist x c) :=
  balance h.pos (div_nonneg (mass_nonneg A q) (by positivity)) (farSlope_nonneg ..)
    (div_le_div_of_nonneg_right (monopole_le A q) (by positivity)) (linear_bound h q)
    (radial h root) (gain h root.1 strong)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusCases
