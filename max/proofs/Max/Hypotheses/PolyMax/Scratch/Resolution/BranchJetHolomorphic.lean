import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith

/-! # A scalar disk count without a derivative floor at the zeros

A holomorphic function bounded by M on the outer circle of radius 5ρ
loses one bit on the disk of radius ρ for every distinct zero there.
If its kth Taylor coefficient has magnitude at least M·2⁻ᴸ/(5ρ)ᵏ,
the number of such zeros is at most L+3k. No multiplicity hypothesis
or choice of first nonzero coefficient is required.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetHolomorphic

open Complex Metric Finset Set

set_option autoImplicit false
noncomputable section

variable {ρ M : ℝ} {f : ℂ → ℂ} {z : ℂ} {T : Finset ℂ} {k L : ℕ}

private theorem split (a : ℂ) (h : f a = 0) (z : ℂ) :
    ‖f z‖ = ‖z-a‖ * ‖dslope f a z‖ := by
  rw [← norm_smul,sub_smul_dslope,h,sub_zero]

theorem shrink (rp : 0 < ρ) (hol : DifferentiableOn ℂ f (closedBall 0 (5*ρ)))
    (bd : ∀ z ∈ sphere 0 (5*ρ), ‖f z‖ ≤ M)
    (near : ∀ a ∈ T, ‖a‖ ≤ ρ) (zero : ∀ a ∈ T, f a = 0) (inside : ‖z‖ ≤ ρ) :
    2^T.card * ‖f z‖ ≤ M := by
  classical
  induction T using Finset.induction_on generalizing f M with
  | empty =>
    simp only [Finset.card_empty,pow_zero,one_mul]
    apply norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hol.diffContOnCl_ball (Set.Subset.refl _))
    · rw [frontier_ball (0:ℂ) (by positivity : 5*ρ ≠ 0)]
      exact bd
    exact subset_closure (mem_ball.mpr (by rw [dist_zero_right]; linarith))
  | @insert a T fresh ih =>
    have ah := near a (mem_insert_self ..)
    have az := zero a (mem_insert_self ..)
    have inner : a ∈ ball (0:ℂ) (5*ρ) := by rw [mem_ball,dist_zero_right]; linarith
    have smooth := (differentiableOn_dslope (closedBall_mem_nhds_of_mem inner)).mpr hol
    have small (y) (hy : y ∈ sphere (0:ℂ) (5*ρ)) : ‖dslope f a y‖ ≤ M/(4*ρ) := by
      have yv := mem_sphere_iff_norm.mp hy
      rw [sub_zero] at yv
      have lower : 4*ρ ≤ ‖y-a‖ := by linarith [norm_sub_norm_le y a]
      rw [le_div_iff₀' (by positivity)]
      exact (mul_le_mul_of_nonneg_right lower (norm_nonneg _)).trans
        ((split a az y).ge.trans (bd y hy))
    have van (y) (hy : y ∈ T) : dslope f a y = 0 := by
      have ne : y ≠ a := fun eq => fresh (eq ▸ hy)
      rw [dslope_of_ne _ ne,slope_def_module,zero _ (mem_insert_of_mem hy),az,
        sub_zero,smul_zero]
    have low := (le_div_iff₀' (by positivity : 0 < 4*ρ)).mp
      (ih smooth small (fun y hy => near _ (mem_insert_of_mem hy)) van)
    have upper : ‖z-a‖ ≤ 2*ρ := by linarith [norm_sub_le z a]
    rw [card_insert_of_notMem fresh,pow_succ,split a az z]
    calc
      _ ≤ 2^T.card * 2 * (2*ρ * ‖dslope f a z‖) := by gcongr
      _ ≤ M := by linarith only [low]

theorem coefficient (rp : 0 < ρ) (hol : DifferentiableOn ℂ f (closedBall 0 (5*ρ)))
    (bd : ∀ z ∈ sphere 0 (5*ρ), ‖f z‖ ≤ M)
    (near : ∀ a ∈ T, ‖a‖ ≤ ρ) (zero : ∀ a ∈ T, f a = 0) (k : ℕ) :
    2^T.card * (ρ^k * ‖iteratedDeriv k f 0‖) ≤ (k.factorial:ℝ)*M := by
  have small (z) (hz : z ∈ sphere (0:ℂ) ρ) : ‖f z‖ ≤ M/2^T.card := by
    rw [le_div_iff₀' (by positivity)]
    apply shrink rp hol bd near zero
    simpa using (mem_sphere_iff_norm.mp hz).le
  have le := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k rp
    (hol.diffContOnCl_ball (closedBall_subset_closedBall (by linarith))) small
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)] at le
  linarith only [le]

theorem count (rp : 0 < ρ) (mp : 0 < M)
    (hol : DifferentiableOn ℂ f (closedBall 0 (5*ρ)))
    (bd : ∀ z ∈ sphere 0 (5*ρ), ‖f z‖ ≤ M)
    (signal : (k.factorial:ℝ)*M ≤ 2^L * ((5*ρ)^k * ‖iteratedDeriv k f 0‖))
    (near : ∀ a ∈ T, ‖a‖ ≤ ρ) (zero : ∀ a ∈ T, f a = 0) :
    T.card ≤ L+3*k := by
  have le := coefficient rp hol bd near zero k
  have pos : 0 < ρ^k * ‖iteratedDeriv k f 0‖ := by
    apply mul_pos (pow_pos rp _)
    by_contra! no
    have eq := le_antisymm no (norm_nonneg _)
    rw [eq,mul_zero,mul_zero] at signal
    exact (show 0 < (k.factorial:ℝ)*M by positivity).not_ge signal
  rw [mul_pow, mul_assoc,← mul_assoc ((2:ℝ)^L)] at signal
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
  apply le_of_mul_le_mul_right _ pos
  rw [pow_add,pow_mul]
  exact (le.trans signal).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (by positivity)) pos.le)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetHolomorphic
