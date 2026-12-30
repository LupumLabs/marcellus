import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendProfile
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendMass

/-! # The first interaction between planar mass and dipole moments

Under d cancellations the first possibly corrected odd degree is
4d−1. Here the signed mass moment and the inverse quadratic form of
the horizontal moment occur with explicit signed coefficients.
Many roots force cancellation of this whole response,
even if its two summands are large.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendLead

open Electrostatics Conditioned SplitScale BranchJetShell BranchJetShellMoment
open BranchBendPlanar BranchBendResponse BranchChartLine Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L M d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} {ρ : ℝ} {T : Finset Space} (C : Param p q x e L M)

def lead (d : ℕ) :=
  let w := horizontal p q x d
  factor (2*d-1) * moment p q x 1 (2*d-1) -
    (2*d:ℕ) * factor d ^ 2 * ⟪w,C.B w⟫

theorem formula (dp : 0 < d) (plane : Planar p x e)
    (low : ∀ j < d, horizontal p q x j = 0) :
    iteratedDeriv (4*d-1) (residual C) 0 / ((4*d-1).factorial:ℝ) = lead C d := by
  have h := quiet C.root.1 C.axis.1 plane low
  rw [show 2*d = (2*d-1)+1 by omega] at h
  have eq := measured C h 1
  rw [response,show 2*d-1+1 = 2*d by omega,
    BranchBendProfile.vector C.root.1 C.axis.1 plane,
    BranchJetShellMoment.odd C.root.1 C.axis.1 plane] at eq
  rw [show 2*(2*d-1)+1 = 4*d-1 by omega,map_smul,real_inner_smul_left,
    real_inner_smul_right,← Nat.cast_add_one,show 2*d-1+1 = 2*d by omega] at eq
  simp only [one_mul,one_pow] at eq
  unfold lead
  dsimp only
  linear_combination eq

theorem crowded (rp : 0 < ρ) (fits : ρ ≤ radius p x M)
    (roots : ∀ y ∈ T, Equilibrium p q y) (close : ∀ y ∈ T, dist x y ≤ ρ)
    (many : 1 < T.card) (dp : 0 < d) (plane : Planar p x e)
    (low : ∀ j < d, horizontal p q x j = 0) :
    2^T.card * gap p x * ρ^(4*d-1) * |lead C d| ≤ 2^21*slope p q x*ρ^2 := by
  rw [← formula C dp plane low,abs_div,abs_of_pos (by positivity :
    (0:ℝ) < (4*d-1).factorial),← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [BranchComplexCrowd.all C rp fits roots close many (4*d-1)]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendLead
