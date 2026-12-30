import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedVolume
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedImpulse
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegions

/-! # A pointwise condition on the four linearized fold equations

At the fold let g be the nearest distance, s the unsigned slope and
b the change in strengths for one unit of transfer time. Measure a
spatial change v in units of g and a time change u by |u| slope(b)/s.
Test the three force rows in units of g s and the determinant row
in units of s³. Neither the precision nor the gain involves the total
charge or any global separation ratio.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedGain

open Electrostatics Conditioned JointMixedLinear Resolution.SplitScale
open JointWeakDeletePairs JointMixedTolerance

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q b : Fin n → ℝ}
  {x y : Space} {u δ : ℝ}

def radius (p : Fin n → Space) (q b : Fin n → ℝ) (x : Space) (u : ℝ) (v : Space) :=
  max (‖v‖ / gap p x) (|u| * slope p b x / slope p q x)

def Gain (p : Fin n → Space) (q b : Fin n → ℝ) (x : Space) (m : ℕ) : Prop :=
  ∀ (u : ℝ) (v : Space), radius p q b x u v ≤ (2:ℝ)^m *
    (‖JointMixedImpulse.linear p q b x u v‖ / (gap p x * slope p q x) +
      |JointMixedVolume.linear p q b x u v| / slope p q x ^ 3)

def Band (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (δ : ℝ) : Prop :=
  ‖field p q x‖ ≤ δ * scale p q x ∧ |jac p q x| ≤ δ * slope p q x ^ 3

theorem of_near (h : y ∈ near p q δ) : Band p q y δ := ⟨h.1.2.le,h.2.le⟩

theorem of_fold (f : Equilibrium p q x) (d : jac p q x = 0) : Band p q x 0 := by
  simp [Band,f.2,d]

theorem step (f : Equilibrium p q x) (active : ∃ i, q i ≠ 0)
    (small : radius p q b x u (y-x) ≤ 1/2) :
    Step p q b x y (gap p x) (radius p q b x u (y-x)) u := by
  have gp := gap_pos f.1
  have sp := slope_pos active f.1
  refine ⟨gp,nearest p x,le_trans (by positivity) (le_max_left ..),small,?_,?_⟩
  · rw [dist_comm,dist_eq_norm]
    exact (div_le_iff₀ gp).mp (le_max_left ..)
  exact (div_le_iff₀ sp).mp (le_max_right ..)

private theorem small_force {ρ : ℝ} (h : Step p q b x y (gap p x) ρ u)
    (f : Equilibrium p q x) (active : ∃ i, q i ≠ 0) (pos : 0 ≤ δ)
    (low : Band p (q + u • b) y δ) :
    ‖JointMixedImpulse.linear p q b x u (y-x)‖ / (gap p x * slope p q x) ≤
      24*δ + 1024*ρ^2 := by
  have err := JointMixedImpulse.quadratic h
  rw [f.2,sub_zero,norm_sub_rev] at err
  have up := low.1.trans (mul_le_mul_of_nonneg_left (JointMixedImpulse.neighbor h) pos)
  apply (div_le_iff₀ (mul_pos h.gap (slope_pos active f.1))).mpr
  linarith only [(norm_sub_norm_le ..).trans err,up]

private theorem small_det {ρ : ℝ} (h : Step p q b x y (gap p x) ρ u)
    (d : jac p q x = 0) (active : ∃ i, q i ≠ 0) (pos : 0 ≤ δ)
    (low : Band p (q + u • b) y δ) :
    |JointMixedVolume.linear p q b x u (y-x)| / slope p q x ^ 3 ≤
      1728*δ + 2^39*ρ^2 := by
  have err := JointMixedVolume.quadratic h
  have hx : (J p q x).det = 0 := (JointMixedJacobian.exact_det h.off q).trans d
  have hy : (J p (q+u • b) y).det = jac p (q+u • b) y := JointMixedJacobian.exact_det h.clear _
  rw [hx,sub_zero,hy,abs_sub_comm] at err
  have up := low.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (slope_nonneg ..) h.moving 3) pos)
  apply (div_le_iff₀ (pow_pos (slope_pos active h.off) 3)).mpr
  linarith only [(abs_sub_abs_le_abs_sub ..).trans err,up]

theorem estimate (f : Equilibrium p q x) (d : jac p q x = 0) (active : ∃ i, q i ≠ 0)
    (gain : Gain p q b x m) (pos : 0 ≤ δ) (low : Band p (q + u • b) y δ)
    (small : radius p q b x u (y-x) ≤ 1/2) :
    radius p q b x u (y-x) ≤ (2:ℝ)^m * (2048*δ + 2^40*radius p q b x u (y-x)^2) := by
  have h := step f active small
  apply (gain u (y-x)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [small_force h f active pos low,small_det h d active pos low,pos,
    sq_nonneg (radius p q b x u (y-x))]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedGain
