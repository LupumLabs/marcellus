import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMinimum

/-! # Paying for regularity and displacement

An order-L lower derivative bound relative to the original slope
pays at most 2L+28 error bits. The derivative bound passes to
the whole changed ball. At this radius the old field alone also
rules out any second old root within twice the radius.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteGain

open Electrostatics Conditioned Resolution.SplitScale Resolution.SplitGain
open JointWeakDeleteError

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ}
  {δ : ℝ} {x y : Space}

def Safe (L : ℕ) (δ : ℝ) := (2:ℝ)^(2*L+28) * δ ≤ 1

theorem derivative (safe : Safe L δ) (dp : 0 < δ) : 2 * 2^L * (384 * δ) ≤ 1/2 := by
  have h := (mul_le_mul_of_nonneg_right
    (show (2:ℝ)^(L+11) ≤ 2^(2*L+28) from pow_le_pow_right₀ (by norm_num) (by omega))
    dp.le).trans safe
  rw [pow_add] at h
  linarith only [h]

theorem payment (off : ∀ i, x ≠ p i) (safe : Safe L δ) :
    2 * 2^L * (128 * δ * gap p x) < reach p x L := by
  have gp := gap_pos off
  rw [reach,lt_div_iff₀ (by positivity)]
  have paid := mul_le_mul_of_nonneg_right (show (2:ℝ)^(2*L+28)*δ ≤ 1 from safe) gp.le
  rw [pow_add,pow_mul,show ((2:ℝ)^2)^L = (2^L)^2 by rw [← pow_mul,← pow_mul,Nat.mul_comm]] at paid
  linarith only [paid,gp]

theorem lower (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (gain : Gain p q x L) (near : dist x y ≤ 2 * reach p x L) :
    slope p q x * dist x y ≤ 2 * 2^L * ‖field p q y‖ := by
  have e := Resolution.SplitScale.error active root.1 (centre root.1 L) near
  rw [root.2,sub_zero] at e
  have h := gain (y-x)
  rw [← dist_eq_norm,dist_comm] at h
  have t := mul_le_mul_of_nonneg_left
    (norm_sub_norm_le (fderiv ℝ (field p q) x (y-x)) (field p q y))
    (show (0:ℝ) ≤ 2^L by positivity)
  rw [norm_sub_rev] at t
  linarith only [h,e,t,mul_nonneg (show (0:ℝ) ≤ 2^L by positivity)
    (norm_nonneg (field p q y))]

theorem same (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (gain : Gain p q x L) (near : dist x y ≤ 2 * reach p x L)
    (zero : field p q y = 0) : x = y := by
  have le := lower active root gain near
  rw [zero,norm_zero,mul_zero] at le
  exact dist_le_zero.mp (nonpos_of_mul_nonpos_right le (slope_pos active root.1))

theorem regular (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (gain : Gain p q x L) (near : dist x y ≤ reach p x L)
    (dp : 0 < δ) (safe : Safe L δ) (err : Error p q Q x δ) :
    Function.Bijective (fderiv ℝ (field p Q) y) := by
  have weak := (err y (by linarith [tight off L,reach_pos off L])).2
  have ker : ∀ v, fderiv ℝ (field p Q) y v = 0 → v = 0 := by
    intro v zero
    have cmp := weak v
    rw [zero,zero_sub,norm_neg] at cmp
    have pos := slope_pos active off
    have hi := (nearby active off gain near v).trans (mul_le_mul_of_nonneg_left cmp (by positivity))
    have lo := mul_le_mul_of_nonneg_right (derivative safe dp)
      (mul_nonneg pos.le (norm_nonneg v))
    by_contra ne
    linarith only [hi,lo,mul_pos pos (norm_pos_iff.mpr ne)]
  have inj : Function.Injective (fderiv ℝ (field p Q) y) := by
    intro u v eq
    exact sub_eq_zero.mp (ker (u-v) (by rw [map_sub,eq,sub_self]))
  exact ⟨inj,(LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (field p Q) y).toLinearMap)).mp inj⟩

theorem boundary (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (gain : Gain p q x L) (edge : dist x y = reach p x L)
    (safe : Safe L δ) (err : Error p q Q x δ) :
    ‖field p Q x‖ < ‖field p Q y‖ := by
  have gp := gap_pos root.1
  have pos := slope_pos active root.1
  have rp := reach_pos root.1 L
  have a := (err x (by rw [dist_self]; positivity)).1
  rw [root.2,sub_zero] at a
  have b := (err y (by linarith [tight root.1 L])).1
  rw [norm_sub_rev] at b
  have diff := (norm_sub_norm_le _ _).trans b
  have lo := lower active root gain (y := y) (by linarith)
  rw [edge] at lo
  apply lt_of_mul_lt_mul_left _ (by positivity : (0 : ℝ) ≤ 2 * 2^L)
  have pay := mul_lt_mul_of_pos_right (payment root.1 safe) pos
  have cmp := mul_le_mul_of_nonneg_left (add_le_add a diff)
    (show (0:ℝ) ≤ 2 * 2^L by positivity)
  linarith only [pay,lo,cmp]

theorem persist (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (gain : Gain p q x L) (dp : 0 < δ) (safe : Safe L δ) (err : Error p q Q x δ) :
    ∃ y, dist x y < reach p x L ∧ Nondegenerate p Q y :=
  JointWeakDeleteMinimum.inside (reach_pos root.1 L)
    (fun _ h => off_near root.1 (by linarith [reach_pos root.1 L] :
      dist x _ ≤ 2 * reach p x L))
    (fun _ near => regular active root.1 gain near dp safe err)
    (fun _ edge => boundary active root gain edge safe err)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteGain
