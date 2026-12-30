import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellMoment
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetBridge

/-! # A complex disk paid with the projected masses

The certificate works on the full guaranteed real chart interval and
at every smaller radius. The bound is proportional to its radius and
the sum of absolute values taken after signed shell cancellation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellDisk

open Electrostatics Finset BranchJetShell BranchJetShellLine BranchChartLine
open BranchJetDisk BranchJetRadical SplitScale Metric

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} {ρ a : ℝ}

def load (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  ∑ a ∈ support p q x, |mass p q x a|

def response (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (z : ℂ) :=
  z * ∑ a ∈ support p q x, (mass p q x a : ℂ) * profile a z

def budget (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (ρ : ℝ) :=
  5*ρ * (4*load p q x)

theorem active (live : (support p q x).Nonempty) : 0 < load p q x :=
  sum_pos (fun _ h => abs_pos.mpr (mem_filter.mp h).2) live

theorem actual (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (t : ℝ) :
    response p q x t = (scalar p q x t : ℂ) := by
  rw [response,scalar,Complex.ofReal_mul,Complex.ofReal_sum]
  congr 1
  exact sum_congr rfl fun a ha => by rw [real (nonneg ha),Complex.ofReal_mul]

variable [NeZero n]

theorem room (off : ∀ i, x ≠ p i) (fits : ρ ≤ radius p x M)
    (ha : a ∈ support p q x) {z : ℂ} (near : ‖z‖ ≤ 5*ρ) :
    |a| * ‖z‖^2 ≤ 1/2 := by
  rw [abs_of_nonneg (nonneg ha)]
  obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  have pos := dist_pos.mpr (off i)
  have le : ‖z‖ ≤ dist x (p i)/2 := by
    unfold radius at fits
    linarith [tight off M,nearest p x i]
  rw [node,inv_mul_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) le 2,sq_nonneg (dist x (p i))]

theorem disk (C : Param p q x e L M) (plane : Planar p x e) (balance : Balanced p q x)
    (rp : 0 < ρ) (fits : ρ ≤ radius p x M) :
    Disk C (response p q x) ρ (budget p q x ρ) := by
  refine ⟨rp,fits,?_,?_,?_⟩
  · intro t ht
    rw [actual,reduced C plane balance (ht.trans fits)]
  · intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    apply DifferentiableAt.differentiableWithinAt
    apply (hasDerivAt_id' z).differentiableAt.fun_mul
    apply DifferentiableAt.fun_sum
    exact fun _ ha => (differentiableAt_const _).fun_mul (smooth (room C.root.1 fits ha hz))
  intro z hz
  rw [mem_sphere_iff_norm,sub_zero] at hz
  rw [response,norm_mul,hz,budget,load,mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le ..).trans
  refine sum_le_sum fun a ha => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (bound (room C.root.1 fits ha hz.le)) (abs_nonneg _)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellDisk
