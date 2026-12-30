import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexSignal

/-! # Uniform loss measured against the natural quadratic scale

A second root pays the linear part of the reduced disk bound. Hence
all orders pay an exponential factor against the same quadratic scale
in every occupied ball with at least two distinct roots. This uses
neither a lower bound for an individual determinant nor distinct signs.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexCrowd

open Electrostatics Conditioned SplitScale BranchChart BranchChartLine BranchJetDisk
open BranchComplexChart BranchComplexResidual BranchComplexSignal Finset

set_option autoImplicit false
noncomputable section

variable {n L M k J : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x y e : Space} {ρ : ℝ} {T : Finset Space} (C : Param p q x e L M)

include C in
theorem neighbor (hy : Equilibrium p q y) (diff : y ≠ x) (fits : dist x y ≤ radius p x M) :
    gap p x * |eigen p q x e| ≤ 49152*slope p q x*|height x e y| := by
  obtain ⟨D⟩ := exists_lift C
  have near := (norm_height x y C.axis.1).trans fits
  have back := recover C hy fits
  have nz : height x e y ≠ 0 := by
    intro eq
    rw [eq,center] at back
    exact diff back.symm
  have err := error D (show ‖(height x e y : ℂ)‖ ≤ 5*radius p x M by
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith [abs_nonneg (height x e y)])
  rw [physical D near,BranchChartLine.residual,back,hy.2,inner_zero_right,
    Complex.ofReal_zero,zero_sub,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs] at err
  apply le_of_mul_le_mul_right _ (abs_pos.mpr nz)
  linarith only [err]

include C in
theorem price (fits : ρ ≤ radius p x M)
    (roots : ∀ y ∈ T, Equilibrium p q y) (close : ∀ y ∈ T, dist x y ≤ ρ)
    (many : 1 < T.card) :
    gap p x * ceiling p q x e ρ ≤ (2:ℝ)^21 * slope p q x * ρ^2 := by
  have gp := gap_pos C.root.1
  have sp := slope_pos C.live C.root.1
  have other : ∃ y ∈ T, y ≠ x := by
    by_contra! none
    exact many.not_ge (card_le_one.mpr fun a ha b hb => (none a ha).trans (none b hb).symm)
  obtain ⟨y,hy,diff⟩ := other
  have near := (norm_height x y C.axis.1).trans (close y hy)
  have rp := (abs_nonneg _).trans near
  have fee := (neighbor C (roots y hy) diff ((close y hy).trans fits)).trans
    (mul_le_mul_of_nonneg_left near (by positivity))
  rw [ceiling,mul_add,mul_div_cancel₀ _ gp.ne']
  linarith only [mul_le_mul_of_nonneg_right fee rp,mul_nonneg sp.le (sq_nonneg ρ)]

theorem all (rp : 0 < ρ) (fits : ρ ≤ radius p x M)
    (roots : ∀ y ∈ T, Equilibrium p q y) (close : ∀ y ∈ T, dist x y ≤ ρ)
    (many : 1 < T.card) (k : ℕ) :
    2^T.card * (gap p x * ρ^k * |iteratedDeriv k (residual C) 0|) ≤
      2^21 * (k.factorial:ℝ) * slope p q x * ρ^2 := by
  have loss := crowded C rp fits roots close k
  have fee := price C fits roots close many
  linarith only [mul_le_mul_of_nonneg_left loss (gap_pos C.root.1).le,
    mul_le_mul_of_nonneg_left fee (by positivity : (0:ℝ) ≤ k.factorial)]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexCrowd
