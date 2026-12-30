import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendPlanar
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexCrowd
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetLagrange

/-! # A common signed source test for crowded bent charts

If the first d horizontal dipole moments cancel, every projected
mass moment below index 2d−1 must be exponentially small in the
number of distinct roots observed in the chart. For fewer than 2d
nonzero shell masses, each shell individually pays the product of
its scaled gaps. This is a necessary condition even for singular
companions. It does not assert a lower bound for any gap.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendMass

open Electrostatics Conditioned SplitScale BranchJetShell BranchJetShellMoment
open BranchBendPlanar BranchChartLine Finset

set_option autoImplicit false
noncomputable section

variable {n L M d j : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} {ρ a : ℝ} {T : Finset Space} (C : Param p q x e L M)

include C in
theorem signed (rp : 0 < ρ) (fits : ρ ≤ radius p x M)
    (roots : ∀ y ∈ T, Equilibrium p q y) (close : ∀ y ∈ T, dist x y ≤ ρ)
    (many : 1 < T.card) (plane : Planar p x e)
    (low : ∀ j < d, horizontal p q x j = 0) (hj : j+1 < 2*d) :
    2^T.card * gap p x * |moment p q x ρ j| ≤ 2^21*slope p q x*ρ := by
  let k := 2*j+1
  have absEq := congrArg abs (BranchBendPlanar.reduced C plane low hj ρ)
  change |ρ^k / (k.factorial:ℝ) * iteratedDeriv k (residual C) 0| = _ at absEq
  rw [abs_mul,abs_div,abs_of_pos (pow_pos rp _),abs_of_pos (by positivity :
    (0:ℝ) < k.factorial),abs_mul,abs_mul,abs_of_pos rp] at absEq
  have fee := BranchComplexCrowd.all C rp fits roots close many k
  have gp := gap_pos C.root.1
  have lower : ρ * |moment p q x ρ j| ≤ ρ^k / (k.factorial:ℝ) *
      |iteratedDeriv k (residual C) 0| := by
    rw [absEq]
    exact le_mul_of_one_le_left (by positivity) (gain j)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at lower
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ρ*(k.factorial:ℝ))
  linarith only [fee,mul_le_mul_of_nonneg_left lower
    (by positivity : (0:ℝ) ≤ 2^T.card*gap p x)]

include C in
theorem shell (rp : 0 < ρ) (fits : ρ ≤ radius p x M)
    (roots : ∀ y ∈ T, Equilibrium p q y) (close : ∀ y ∈ T, dist x y ≤ ρ)
    (many : 1 < T.card) (plane : Planar p x e)
    (low : ∀ j < d, horizontal p q x j = 0) (few : (support p q x).card < 2*d)
    (ha : a ∈ support p q x) :
    2^T.card * gap p x * (|mass p q x a| *
      ∏ b ∈ (support p q x).erase a, |a*ρ^2-b*ρ^2|) ≤
      2^21*slope p q x*ρ * ∏ b ∈ (support p q x).erase a, (1+|b*ρ^2|) := by
  have gp := gap_pos C.root.1
  obtain ⟨j,hj,le⟩ := BranchJetLagrange.detect (fun b => b*ρ^2) (mass p q x) ha
  have paid := signed C rp fits roots close many plane low (show j+1 < 2*d by omega)
  apply (mul_le_mul_of_nonneg_left le
    (show (0:ℝ) ≤ 2^T.card*gap p x by positivity)).trans
  rw [← mul_assoc,mul_right_comm]
  exact mul_le_mul_of_nonneg_right paid (prod_nonneg fun _ _ => by positivity)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendMass
