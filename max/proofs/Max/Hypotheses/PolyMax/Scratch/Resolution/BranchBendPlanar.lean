import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendTransfer
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellMoment

/-! # Projected inverse-radius moments on a bent planar branch

The first d horizontal moments cancel precisely the terms needed to
keep the first 2d−1 odd scalar coefficients unchanged. The cancellation
is across radii. Individual shell dipoles may be nonzero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendPlanar

open Electrostatics BranchJetShell BranchJetShellLine BranchJetShellMoment
open BranchChartLine BranchBendForce BranchBendOrder HeightAdaptivePower Finset

set_option autoImplicit false
noncomputable section

variable {n L M d j : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} {a : ℝ}

def horizontal (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j : ℕ) :=
  ∑ a ∈ nodes p x, a^j • dipole p q x a

def profile (a t : ℝ) := PowerKernel.value (3/2) a (t^2)

theorem restriction (off : ∀ i, x ≠ p i) (unit : ‖e‖ = 1) (plane : Planar p x e)
    (q : Fin n → ℝ) :
    transverse p q x e = fun t => ∑ a ∈ nodes p x, profile a t • dipole p q x a := by
  funext t
  rw [transverse,BranchCone.perp,projection off unit plane,decompose off unit plane,
    add_sub_cancel_left]
  rfl

theorem smooth (ap : 0 ≤ a) (k : ℕ) : ContDiff ℝ k (profile a) := by
  exact (show ContDiff ℝ k (fun t : ℝ => 1+a*t^2) by fun_prop).rpow_const_of_ne
    (fun t => by dsimp; positivity)

theorem radial (ap : 0 ≤ a) (j : ℕ) :
    iteratedDeriv (2*j) (profile a) 0 = a^j * iteratedDeriv (2*j) (profile 1) 0 := by
  have eq : profile a = fun t => profile 1 (Real.sqrt a * t) := by
    funext t
    simp [profile,PowerKernel.value,mul_pow,Real.sq_sqrt ap]
  rw [eq,iteratedDeriv_comp_const_mul (smooth (by norm_num : (0:ℝ) ≤ 1) _)]
  simp only [mul_zero,pow_mul,Real.sq_sqrt ap]

theorem even (off : ∀ i, x ≠ p i) (unit : ‖e‖ = 1) (plane : Planar p x e)
    (q : Fin n → ℝ) (j : ℕ) :
    iteratedDeriv (2*j) (transverse p q x e) 0 =
      iteratedDeriv (2*j) (profile 1) 0 • horizontal p q x j := by
  have pos (a) (ha : a ∈ nodes p x) : 0 ≤ a := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    unfold node
    positivity
  have cd (a) (ha : a ∈ nodes p x) :
      ContDiffAt ℝ (2*j:ℕ) (fun t => profile a t • dipole p q x a) 0 :=
    (smooth (pos a ha) (2*j)).contDiffAt.smul contDiffAt_const
  rw [restriction off unit plane,iteratedDeriv_fun_sum cd,horizontal,smul_sum]
  apply sum_congr rfl
  intro a ha
  rw [iteratedDeriv_smul_const (smooth (pos a ha) (2*j)).contDiffAt,radial (pos a ha),
    mul_comm,smul_smul]

theorem odd (off : ∀ i, x ≠ p i) (unit : ‖e‖ = 1) (plane : Planar p x e)
    (q : Fin n → ℝ) (j : ℕ) :
    iteratedDeriv (2*j+1) (transverse p q x e) 0 = 0 := by
  have symm : (fun t => transverse p q x e (-t)) = transverse p q x e := by
    rw [restriction off unit plane]
    simp only [profile,neg_sq]
  have eq := iteratedDeriv_comp_neg (2*j+1) (transverse p q x e) 0
  rw [symm,neg_zero,pow_succ,pow_mul] at eq
  norm_num at eq
  apply smul_right_injective Space (show (2:ℝ) ≠ 0 by norm_num)
  simp only [two_smul ℝ,add_zero]
  exact eq_neg_iff_add_eq_zero.mp eq

theorem quiet (off : ∀ i, x ≠ p i) (unit : ‖e‖ = 1) (plane : Planar p x e)
    (low : ∀ j < d, horizontal p q x j = 0) : Quiet (transverse p q x e) (2*d) := by
  intro k hk
  rcases Nat.even_or_odd k with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [← two_mul,even off unit plane,low j (by omega),smul_zero]
  exact odd off unit plane q j

variable [NeZero n] (C : Param p q x e L M)

theorem reduced (plane : Planar p x e) (low : ∀ j < d, horizontal p q x j = 0)
    (hj : j+1 < 2*d) (R : ℝ) :
    R^(2*j+1) / ((2*j+1).factorial:ℝ) * iteratedDeriv (2*j+1) (residual C) 0 =
      factor j * (R * moment p q x R j) := by
  have h := quiet C.root.1 C.axis.1 plane low
  rw [show 2*d = (2*d-1)+1 by omega] at h
  rw [BranchBendTransfer.transfer C h (by omega)]
  exact BranchJetShellMoment.odd C.root.1 C.axis.1 plane q R j

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendPlanar
