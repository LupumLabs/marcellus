import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRingDisk
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRingChart
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetBridge
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetQuiet

/-! # A controlled ambient jet cannot guarantee an absolute reduced signal

At balance no disk on any of these charts can meet the coefficient
test. For every budget J, a regular four-site example still fails at
every order, every radius and every continuation with bound A ≥ ρ.
The very same example passes the relative test at price two when the
bound tracks the true projected mass instead of the ambient amplitude.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRingTest

open Electrostatics BranchJetRing BranchJetAxis BranchJetDisk BranchJetRadical
open BranchJetRingDisk BranchJetRingChart BranchJetRingPrice BranchJetFit
open BranchJetMeasure BranchJetPrimitive Metric

set_option autoImplicit false
noncomputable section

variable {ε ρ A : ℝ} {f : ℂ → ℂ} {k J : ℕ}

def Ambient (ε : ℝ) : Prop :=
  Witness p (q ε) 0 r (amp p (q ε) 0 t 1) η 1 plane (form p (q ε) 0 r 1) (1/r)

theorem balanced : Ambient 0 ∧ Nonempty (Chart 0) ∧
    ∀ (C : Chart 0) {f ρ A k J}, Disk C f ρ A → ¬ Signal f ρ A k J := by
  refine ⟨cert le_rfl (by norm_num),chart le_rfl (by norm_num),?_⟩
  intro C f ρ A k J disk
  apply BranchJetQuiet.refusal disk
  intro u hu
  rw [exact_width] at hu
  exact (surface C hu).2

theorem restricted (C : Chart ε) (rp : 0 < ρ) (fit : ρ ≤ width) :
    Disk C (continuation ε) ρ (40 * |ε| * ρ) := by
  have h := disk C
  refine ⟨rp,fit.trans h.fits,fun u hu => h.physical u (hu.trans fit),
    h.hol.mono (closedBall_subset_closedBall (by linarith)),?_⟩
  intro z hz
  rw [mem_sphere_iff_norm,sub_zero] at hz
  have small : |(1:ℝ)| * ‖z‖^2 ≤ 1/2 := by
    have le := pow_le_pow_left₀ (norm_nonneg z) (show ‖z‖ ≤ 5*width by linarith) 2
    norm_num [width] at le ⊢
    linarith
  rw [continuation,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (bound small) (by positivity)).trans ?_
  rw [hz]
  norm_num
  exact le_of_eq (by ring)

theorem limit (C : Chart ε) (h : Disk C f ρ A) (test : Signal f ρ A k J) :
    A ≤ 2^J * (40 * |ε| * ρ) :=
  BranchJetBridge.payment h test (restricted C h.pos (h.fits.trans_eq exact_width)) le_rfl

theorem regular_refusal (J : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ Nondegenerate p (q ε) 0 ∧ Ambient ε ∧
      Nonempty (Chart ε) ∧ Signal (continuation ε) width (ceiling ε) 1 2 ∧
      ∀ (C : Chart ε) {f ρ A k}, Disk C f ρ A → ρ ≤ A → ¬ Signal f ρ A k J := by
  let ε : ℝ := 1/(80*2^J)
  have lo : 0 < ε := by unfold ε; positivity
  have hi : ε ≤ 1/4 := by
    unfold ε
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := J)]
  refine ⟨ε,lo,hi,regular lo hi,cert lo.le hi,chart lo.le hi,price lo.ne',?_⟩
  intro C f ρ A k h abs test
  have bad := abs.trans (limit C h test)
  rw [abs_of_pos lo] at bad
  have half : 2^J * (40*ε*ρ) = ρ/2 := by unfold ε; field_simp; ring
  linarith only [bad,half,h.pos]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRingTest
