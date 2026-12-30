import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveKernelTest
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveBands
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusReal

/-! # The short-band count at general chart rank

A chart of radius gap / 2^(D+22) allows 4·2^b moment tests per
precision step. The open local estimate is stated in Chart. There
is no requirement that charts at different observations use the
same test, direction, coordinate frame or radial order.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveKernelCover

open Electrostatics SplitScale LiftProject BranchSpectrum HeightAdaptiveKernel
open HeightAnnulusBands HeightAnnulusCover
open HeightAnnulusCases (depth)

set_option autoImplicit false
noncomputable section

variable {n K L D b J : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {T : Finset Space} {S : Set Space}

def slots (n L D b J : ℕ) :=
  9*n^2*((2*depth L+1)*(2^(3*(D+25))*(2^b*(4*(J+53)))))

/-- The remaining local obligation when applying the count at any
new derivative order. The finite sample can omit the centre. -/
def Chart (p : Fin n → Space) (q : Fin n → ℝ) (D b : ℕ) (x : Space) : Prop :=
  ∀ J : ℕ, ∀ T : Finset Space, (∀ y ∈ T, Equilibrium p q y) →
    (∀ y ∈ T, HeightMomentBox.near p x D 2 y) →
    (∀ y ∈ T, 1 ≤ (2:ℝ)^J * |relative p q y|) → T.card ≤ 2^b*(4*(J+53))

def inflate (b J : ℕ) := 2^b*(J+53)-53

omit [NeZero n] in
theorem increase (b J : ℕ) : J ≤ inflate b J := by
  unfold inflate
  have : J+53 ≤ 2^b*(J+53) := Nat.le_mul_of_pos_left _ (by positivity)
  omega

omit [NeZero n] in
theorem pay (b J : ℕ) : price (inflate b J) = 2^b*(4*(J+53)) := by
  have : J+53 ≤ 2^b*(J+53) := Nat.le_mul_of_pos_left _ (by positivity)
  rw [price,inflate,Nat.sub_add_cancel (by omega)]
  ac_rfl

theorem sample (roots : ∀ x ∈ T, Equilibrium p q x)
    (chart : ∀ x ∈ T, Chart p q D b x) (test : ∀ x ∈ T, Test p q L x)
    (low : ∀ x ∈ T, 1 ≤ (2:ℝ)^J * |relative p q x|) :
    T.card ≤ slots n L D b J := by
  have boxes : Boxes p D (inflate b J) T := by
    intro x hx U sub near
    rw [pay]
    exact chart x hx J U (fun y hy => roots y (sub hy)) near (fun y hy => low y (sub hy))
  have weak (x) (hx : x ∈ T) : 1 ≤ (2:ℝ)^inflate b J * |relative p q x| :=
    (low x hx).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (increase b J)) (abs_nonneg _))
  have h := HeightAdaptiveBands.count boxes roots test weak
  rwa [HeightAdaptiveBands.charge,grid,pay] at h

theorem count (roots : ∀ x ∈ S, Equilibrium p q x)
    (chart : ∀ x ∈ S, Chart p q D b x)
    (good : ∀ x ∈ S, ¬ Flat p q x L ∨ Detected p q x K) (threshold : K+10 ≤ L)
    (low : ∀ x ∈ S, 1 ≤ (2:ℝ)^J * |relative p q x|) :
    S.encard ≤ slots n L D b J := by
  apply HeightAnnulusReal.finite_test
  intro T sub
  exact sample (fun x hx => roots x (sub x hx)) (fun x hx => chart x (sub x hx))
    (fun x hx => HeightAdaptiveKernelTest.test (HeightAnnulusReal.live (low x (sub x hx)))
      (roots x (sub x hx)) (good x (sub x hx)) threshold) (fun x hx => low x (sub x hx))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveKernelCover
