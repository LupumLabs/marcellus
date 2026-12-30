import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchShift
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Root secants near a weak direction

A weak derivative along e and a lower bound in the perpendicular
plane force every local root secant into a double cone around e. The
same estimate holds on a chord joining a root to a sufficiently small
residual. No derivative lower bound is required along the axis.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCone

open Electrostatics Conditioned SplitScale
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
variable {x y z e v : Space}

/-- Component perpendicular to the unit vector e. -/
def perp (e v : Space) := v - ⟪e,v⟫ • e

/-- The forward half of the cone with sine aperture at most 2^−d. -/
def Forward (e : Space) (d : ℕ) (v : Space) : Prop :=
  0 < ⟪e,v⟫ ∧ (2:ℝ)^d * ‖perp e v‖ ≤ ‖v‖

/-- A derivative bound only in the two-dimensional transverse plane. -/
def Transverse (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (L : ℕ) : Prop :=
  ∀ v, ⟪e,v⟫ = 0 → slope p q x * ‖v‖ ≤ (2:ℝ)^L * ‖fderiv ℝ (field p q) x v‖

/-- A unit vector with small derivative in comparison with the reference slope. -/
def Weak (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (M : ℕ) : Prop :=
  ‖e‖ = 1 ∧ 4*(2:ℝ)^M * ‖fderiv ℝ (field p q) x e‖ < slope p q x

theorem axis (unit : ‖e‖ = 1) (d : ℕ) : Forward e d e := by
  simp [Forward,perp,unit]

theorem projection (unit : ‖e‖ = 1) (v : Space) : ⟪e,perp e v⟫ = 0 := by
  simp [perp,inner_sub_right,real_inner_smul_right,unit]

theorem flip (h : Weak p q x e L) : Weak p q x (-e) L := by
  simpa [Weak] using h

theorem reverse (h : Transverse p q x e L) : Transverse p q x (-e) L :=
  fun v hv => h v (by simpa using hv)

theorem aperture (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (a : Transverse p q x e L) (w : Weak p q x e (L+d))
    (small : (2:ℝ)^(L+d) * ‖fderiv ℝ (field p q) x v‖ ≤ slope p q x * ‖v‖ / 2) :
    (2:ℝ)^d * ‖perp e v‖ ≤ ‖v‖ := by
  let D := fderiv ℝ (field p q) x
  have b : ‖D (perp e v)‖ ≤ ‖D v‖ + ‖v‖ * ‖D e‖ := by
    rw [perp,map_sub,map_smul]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    have le := abs_real_inner_le_norm e v
    rw [w.1,one_mul] at le
    exact add_le_add_right (mul_le_mul_of_nonneg_right le (norm_nonneg _)) _
  have cross := mul_le_mul_of_nonneg_left (a _ (projection w.1 v))
    (by positivity : (0:ℝ) ≤ 2^d)
  have scale := mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ 2^(L+d))
  have along := mul_le_mul_of_nonneg_left w.2.le (norm_nonneg v)
  dsimp only [D] at scale
  rw [pow_add] at small scale along
  have sx := slope_pos active off
  apply le_of_mul_le_mul_left _ sx
  linarith only [scale,small,cross,along,mul_nonneg sx.le (norm_nonneg v)]

theorem orient (hd : 0 < d) (nz : v ≠ 0) (small : (2:ℝ)^d * ‖perp e v‖ ≤ ‖v‖) :
    Forward e d v ∨ Forward e d (-v) := by
  rcases lt_trichotomy ⟪e,v⟫ 0 with neg | eq | pos
  · right
    have opp : perp e (-v) = -perp e v := by
      rw [perp,perp,inner_neg_right,neg_smul]
      abel
    exact ⟨by rwa [inner_neg_right,neg_pos],by rwa [opp,norm_neg,norm_neg]⟩
  · have gt : (1:ℝ) < 2^d := one_lt_pow₀ (by norm_num) hd.ne'
    rw [perp,eq,zero_smul,sub_zero] at small
    exact False.elim ((lt_mul_of_one_lt_left (norm_pos_iff.mpr nz) gt).not_ge small)
  · exact Or.inl ⟨pos,small⟩

variable [NeZero n]

theorem chord (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (a : Transverse p q x e L) (w : Weak p q x e (L+d)) (hd : 0 < d)
    (hy : dist x y ≤ reach p x (L+d)) (hz : dist x z ≤ reach p x (L+d)) (ne : y ≠ z)
    (small : (2:ℝ)^(L+d) * ‖field p q z - field p q y‖ ≤ slope p q x * dist y z / 8) :
    Forward e d (z-y) ∨ Forward e d (y-z) := by
  rw [← neg_sub z y]
  exact orient hd (sub_ne_zero.mpr ne.symm)
    (aperture active off a w (BranchShift.chord active off hy hz small))

theorem ordered (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (a : Transverse p q x e L) (w : Weak p q x e (L+d)) (hd : 0 < d)
    (hy : dist x y ≤ reach p x (L+d)) (hz : dist x z ≤ reach p x (L+d)) (ne : y ≠ z)
    (ry : Equilibrium p q y) (rz : Equilibrium p q z) (le : ⟪e,y⟫ ≤ ⟪e,z⟫) :
    Forward e d (z-y) := by
  have sx := slope_pos active off
  rcases chord active off a w hd hy hz ne (by rw [ry.2,rz.2]; simp; positivity) with h | h
  · exact h
  have lt := h.1
  rw [inner_sub_right] at lt
  linarith

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCone
