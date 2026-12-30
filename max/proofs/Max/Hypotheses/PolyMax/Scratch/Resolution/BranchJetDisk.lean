import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetHolomorphic
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChartLine

/-! # A disk certificate for an actual reduced equilibrium equation

The continuation must agree on the full real interval with the residual
of a physical inverse chart. A bound on its outer complex circle and one
coefficient lower bound then count every root in the ball of radius ρ.
Only the transverse chart is inverted. No determinant test at the counted
points and no uniform lower bound on the axial derivative enter the count.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetDisk

open Electrostatics BranchChart BranchChartLine BranchChartMap SplitScale
open Metric Finset

set_option autoImplicit false
noncomputable section

variable {n L M k J : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e y : Space} {ρ A : ℝ} {f : ℂ → ℂ} {C : Param p q x e L M}

/-- A certificate on the projected equation, including the physical identification. -/
structure Disk (C : Param p q x e L M) (f : ℂ → ℂ) (ρ A : ℝ) : Prop where
  pos : 0 < ρ
  fits : ρ ≤ radius p x M
  physical : ∀ t : ℝ, |t| ≤ ρ → f t = (residual C t : ℂ)
  hol : DifferentiableOn ℂ f (closedBall 0 (5*ρ))
  bound : ∀ z ∈ sphere 0 (5*ρ), ‖f z‖ ≤ A

def Signal (f : ℂ → ℂ) (ρ A : ℝ) (k J : ℕ) : Prop :=
  0 < A ∧ (k.factorial:ℝ)*A ≤ 2^J * ((5*ρ)^k * ‖iteratedDeriv k f 0‖)

theorem recover (C : Param p q x e L M) (hy : Equilibrium p q y)
    (close : dist x y ≤ radius p x M) : path C (height x e y) = y := by
  have src : y ∈ C.P.source := by
    rw [C.source,mem_ball,dist_comm]
    unfold radius at close
    linarith [reach_pos C.root.1 M]
  have eq : C.P y = height x e y • e := by rw [C.coe,coord,hy.2,map_zero,add_zero]
  rw [path,← eq,C.P.left_inv src]

theorem count (h : Disk C f ρ A) (gain : Signal f ρ A k J)
    {T : Finset Space} (roots : ∀ y ∈ T, Equilibrium p q y)
    (close : ∀ y ∈ T, dist x y ≤ ρ) : T.card ≤ J+3*k := by
  classical
  let U (y : Space) := (height x e y : ℂ)
  have back (y) (hy : y ∈ T) := recover C (roots y hy) ((close y hy).trans h.fits)
  have inj : Set.InjOn U (T:Set Space) := by
    intro a ha b hb eq
    exact (back a ha).symm.trans ((congrArg (path C)
      (Complex.ofReal_injective eq)).trans (back b hb))
  rw [← card_image_of_injOn inj]
  apply BranchJetHolomorphic.count h.pos gain.1 h.hol h.bound gain.2
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    simpa only [U,Complex.norm_real,Real.norm_eq_abs] using
      (norm_height x a C.axis.1).trans (close a ha)
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  rw [show U a = _ from rfl,h.physical _ ((norm_height x a C.axis.1).trans (close a ha)),
    BranchChartLine.residual,back a ha,(roots a ha).2,inner_zero_right,Complex.ofReal_zero]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetDisk
