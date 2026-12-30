import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexResidual
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetBridge

/-! # Simultaneous real tests on any one transverse chart

A single real reduced coefficient bounds the number of actual roots
in the ball, including any singular ones. Conversely, all derivatives
on the same branch pay the same exponential loss when many roots fit.
No analytic continuation, complex norm bound or determinant witness
is required as input.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexSignal

open Electrostatics Conditioned SplitScale BranchChart BranchChartLine BranchJetDisk
open BranchComplexChart BranchComplexResidual Finset

set_option autoImplicit false
noncomputable section

variable {n L M k J : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} {ρ : ℝ} {T : Finset Space} (C : Param p q x e L M)

include C in
theorem positive (rp : 0 < ρ) : 0 < ceiling p q x e ρ := by
  have gp := gap_pos C.root.1
  have sp := slope_pos C.live C.root.1
  unfold ceiling
  positivity

theorem count (rp : 0 < ρ) (fits : ρ ≤ radius p x M)
    (test : (k.factorial:ℝ)*ceiling p q x e ρ ≤
      2^J * ((5*ρ)^k * |iteratedDeriv k (residual C) 0|))
    (roots : ∀ y ∈ T, Equilibrium p q y) (close : ∀ y ∈ T, dist x y ≤ ρ) :
    T.card ≤ J+3*k := by
  obtain ⟨D⟩ := exists_lift C
  have h := disk D rp fits
  exact BranchJetDisk.count h ((BranchJetBridge.measured h).mpr ⟨positive C rp,test⟩)
    roots close

theorem crowded (rp : 0 < ρ) (fits : ρ ≤ radius p x M)
    (roots : ∀ y ∈ T, Equilibrium p q y) (close : ∀ y ∈ T, dist x y ≤ ρ) (k : ℕ) :
    2^T.card * (ρ^k * |iteratedDeriv k (residual C) 0|) ≤
      (k.factorial:ℝ)*ceiling p q x e ρ := by
  classical
  obtain ⟨D⟩ := exists_lift C
  have h := disk D rp fits
  let U (y : Space) := (height x e y : ℂ)
  have back (y) (hy : y ∈ T) := recover C (roots y hy) ((close y hy).trans fits)
  have inj : Set.InjOn U (T:Set Space) := by
    intro a ha b hb eq
    exact (back a ha).symm.trans ((congrArg (path C)
      (Complex.ofReal_injective eq)).trans (back b hb))
  rw [← card_image_of_injOn inj,← Real.norm_eq_abs,← Complex.norm_real,
    ← BranchJetBridge.derivative h]
  apply BranchJetHolomorphic.coefficient rp h.hol h.bound
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    simpa only [U,Complex.norm_real,Real.norm_eq_abs] using
      (norm_height x a C.axis.1).trans (close a ha)
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  rw [show U a = _ from rfl,h.physical _ ((norm_height x a C.axis.1).trans (close a ha)),
    BranchChartLine.residual,back a ha,(roots a ha).2,inner_zero_right,Complex.ofReal_zero]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexSignal
