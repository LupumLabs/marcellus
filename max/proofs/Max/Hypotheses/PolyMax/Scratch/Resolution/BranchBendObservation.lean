import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexCrowd
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendCompare

/-! # A pointwise scalar signal measured without solving the inverse chart

One observation on the straight axis suffices. Its axial component
pays the local count after subtracting the measured transverse
correction budget. Only the field and its first derivative at the
observation, and data at the central root, enter this test.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendObservation

open Electrostatics Conditioned SplitScale BranchChart BranchChartLine BranchJetDisk
open BranchComplexChart BranchComplexResidual BranchBendForce BranchBendCompare
open HeightAdaptiveAxial BranchCone Finset

set_option autoImplicit false
noncomputable section

variable {n L M J : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} {ρ t : ℝ} {T : Finset Space} (C : Param p q x e L M)

def spanAt (t : ℝ) := 2*‖C.B‖*‖transverse p q x e t‖

def signal (t : ℝ) :=
  |curve p q x e t| - (‖perp e (fderiv ℝ (field p q) (x+t • e) e)‖ * spanAt C t +
    rate p q x * spanAt C t ^ 2)

theorem lower (near : |t| ≤ radius p x M) : signal C t ≤ |residual C t| := by
  have gp := gap_pos C.root.1
  have sp := slope_pos C.live C.root.1
  have rp : 0 ≤ rate p q x := by unfold rate; positivity
  have off := off_near C.root.1 (show dist x (x+t • e) ≤ 2*reach p x M by
    linarith [distance C near,reach_pos C.root.1 M])
  have bend : ‖offset C t‖ ≤ spanAt C t := bound C near
  have le := (discrepancy C near).trans (add_le_add
    (mul_le_mul_of_nonneg_left bend (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) bend 2) rp))
  rw [tangent off,abs_sub_comm] at le
  unfold signal
  linarith only [le,abs_sub_abs_le_abs_sub (curve p q x e t) (residual C t)]

theorem crowded (rp : 0 < ρ) (fits : ρ ≤ radius p x M)
    (roots : ∀ y ∈ T, Equilibrium p q y) (close : ∀ y ∈ T, dist x y ≤ ρ)
    (near : |t| ≤ ρ) : 2^T.card * signal C t ≤ ceiling p q x e ρ := by
  classical
  obtain ⟨D⟩ := exists_lift C
  have h := disk D rp fits
  let U (y : Space) := (height x e y : ℂ)
  have back (y) (hy : y ∈ T) := recover C (roots y hy) ((close y hy).trans fits)
  have inj : Set.InjOn U (T:Set Space) := by
    intro a ha b hb eq
    exact (back a ha).symm.trans ((congrArg (path C)
      (Complex.ofReal_injective eq)).trans (back b hb))
  rw [← card_image_of_injOn inj]
  apply (mul_le_mul_of_nonneg_left (lower C (near.trans fits))
    (by positivity : (0:ℝ) ≤ 2^(T.image U).card)).trans
  rw [← Real.norm_eq_abs,← Complex.norm_real,← h.physical t near]
  apply BranchJetHolomorphic.shrink rp h.hol h.bound _ _
    (show ‖(t : ℂ)‖ ≤ ρ by simpa [Real.norm_eq_abs] using near)
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    simpa only [U,Complex.norm_real,Real.norm_eq_abs] using
      (norm_height x a C.axis.1).trans (close a ha)
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  rw [show U a = _ from rfl,h.physical _ ((norm_height x a C.axis.1).trans (close a ha)),
    BranchChartLine.residual,back a ha,(roots a ha).2,inner_zero_right,Complex.ofReal_zero]

theorem count (rp : 0 < ρ) (fits : ρ ≤ radius p x M)
    (roots : ∀ y ∈ T, Equilibrium p q y) (close : ∀ y ∈ T, dist x y ≤ ρ)
    (near : |t| ≤ ρ) (test : ceiling p q x e ρ ≤ 2^J * signal C t) : T.card ≤ J := by
  have pos := (BranchComplexSignal.positive C rp).trans_le test
  have pay := (crowded C rp fits roots close near).trans test
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    (le_of_mul_le_mul_right pay (pos_of_mul_pos_right pos (by positivity)))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendObservation
