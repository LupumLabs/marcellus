import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveChoice
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveBands

/-! # A common first- or second-derivative population at linear cost in J

The actual precision count is
9 n² (4K+289) 2^(3K+333) 4(J+53).
Only the factor 4K+289 uses the full separation exponent 2K+96.
The numerical tests and arbitrary real inputs are unchanged from the
two-derivative annulus estimate.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveReal

open Electrostatics Conditioned SplitScale LiftProject BranchSpectrum BranchHarmonicCover
open HeightAdaptiveCost

set_option autoImplicit false
noncomputable section

variable {n K J : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {T : Finset Space} {S : Set Space}

def slots (n K J : ℕ) := 9*n^2*((4*K+289)*(2^(3*K+333)*(4*(J+53))))

omit [NeZero n] in
theorem pay (n K J : ℕ) : slots n K J ≤ HeightAnnulusCover.cost n (K+87) J := by
  unfold slots HeightAnnulusCover.cost HeightAnnulusBands.short HeightAnnulusBands.grid
    HeightAnnulusBands.price HeightAnnulusCases.depth
  apply Nat.mul_le_mul_left
  rw [show 3*(K+87+25) = (3*K+333)+3 by omega,pow_add _ (3*K+333) 3]
  have a : 4*K+289 ≤ (2*(K+87+48)+1)*8 := by omega
  apply (Nat.mul_le_mul_right _ a).trans_eq
  rw [show (2:ℕ)^3 = 8 by decide]
  ac_rfl

theorem sample (roots : ∀ x ∈ T, Equilibrium p q x)
    (good : ∀ x ∈ T, Good p q K x) (low : ∀ x ∈ T, 1 ≤ (2:ℝ)^J * |relative p q x|) :
    T.card ≤ slots n K J := by
  rcases T.eq_empty_or_nonempty with eq|⟨x,hx⟩
  · simp [eq]
  have live := HeightAnnulusReal.live (low x hx)
  have boxes := HeightAdaptiveChoice.boxes live roots good low
  have bd := HeightAdaptiveBands.count boxes roots
    (fun y hy => HeightAnnulusMixed.test live (roots y hy) (good y hy)) low
  unfold HeightAdaptiveBands.charge HeightAnnulusBands.grid HeightAnnulusBands.price
    HeightAnnulusCases.depth grid at bd
  rwa [show 2*(BranchFlatNormal.level (K+30)+48)+1 = 4*K+289 by
    unfold BranchFlatNormal.level; omega,show 3*(K+86+25) = 3*K+333 by omega] at bd

theorem count (roots : ∀ x ∈ S, Equilibrium p q x)
    (good : ∀ x ∈ S, Good p q K x) (low : ∀ x ∈ S, 1 ≤ (2:ℝ)^J * |relative p q x|) :
    S.encard ≤ slots n K J :=
  HeightAnnulusReal.finite_test S _ fun _ sub => sample (fun x hx => roots x (sub x hx))
    (fun x hx => good x (sub x hx)) (fun x hx => low x (sub x hx))

theorem physical (roots : ∀ x ∈ S, Equilibrium p q x)
    (high : ∀ x ∈ S, 2*slope p q x < 2^(2*K+96)*‖fderiv ℝ (field p q) x‖ ∨
      slope p q x ≤ 2^K*gap p x*‖fderiv ℝ (fderiv ℝ (field p q)) x‖)
    (low : ∀ x ∈ S, 1 ≤ (2:ℝ)^J * |relative p q x|) :
    S.encard ≤ ((9*n^2*((4*K+289)*(2^(3*K+333)*(4*(J+53)))) : ℕ) : ℕ∞) := by
  refine count (K := K) roots ?_ low
  intro x hx
  rw [Good,Flat,not_le,show BranchFlatNormal.level (K+30) = 2*K+96 by
    unfold BranchFlatNormal.level; omega]
  exact high x hx

omit [NeZero n] in
theorem exact_gain (n K J : ℕ) :
    slots n K J * 2^(3*K+30) =
      9*n^2*((4*K+289)*(2^(3*(2*K+121))*(4*(J+53)))) := by
  rw [show 3*(2*K+121) = (3*K+333)+(3*K+30) by omega,pow_add _ (3*K+333) (3*K+30)]
  unfold slots
  ac_rfl

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveReal
