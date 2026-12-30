import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRows

/-! # Identification of the actual spacetime differential at a fold -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDifferential

open Electrostatics Conditioned Resolution.SplitScale Filter Topology
open JointMixedLinear JointMixedRows JointWeakDeleteSpine JointMixedComponent

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ} {w : Input}

def equations (p : Fin n → Space) (q Q : Fin n → ℝ) (w : Input) : Output :=
  (field p (load q Q w.1) w.2,(J p (load q Q w.1) w.2).det)

def derivative (p : Fin n → Space) (q Q : Fin n → ℝ) (w : Input) :=
  rows p (load q Q w.1) (Q-q) w.2

omit [NeZero n] in
theorem zero (s : w ∈ singular p q Q) : equations p q Q w = 0 :=
  Prod.ext s.2.1.2 ((JointMixedJacobian.exact_det s.2.1.1 _).trans s.2.2)

private theorem remainder (s : w ∈ singular p q Q) (live : JointMixedTube.ActiveLine q Q)
    (h : Input) (small : JointMixedGain.radius p (load q Q w.1) (Q-q) w.2 h.1 h.2 ≤ 1/2) :
    ‖equations p q Q (w+h) - equations p q Q w - derivative p q Q w h‖ ≤
      (1024 * (gap p w.2 * slope p (load q Q w.1) w.2) + 2^39 * slope p (load q Q w.1) w.2 ^ 3) *
        (units p (load q Q w.1) (Q-q) w.2 * ‖h‖)^2 := by
  let a := load q Q w.1
  let r := JointMixedGain.radius p a (Q-q) w.2 h.1 h.2
  have live' : ∃ k, a k ≠ 0 := live _ s.1
  have st : Step p a (Q-q) w.2 (w.2+h.2) (gap p w.2) r h.1 := by
    have close : JointMixedGain.radius p a (Q-q) w.2 h.1 (w.2+h.2-w.2) ≤ 1/2 := by
      rw [add_sub_cancel_left]
      exact small
    simpa only [add_sub_cancel_left] using JointMixedGain.step s.2.1 live' close
  have f := JointMixedImpulse.quadratic st
  have d := JointMixedVolume.quadratic st
  rw [add_sub_cancel_left] at f d
  have up : r ≤ units p a (Q-q) w.2 * ‖h‖ := upper p a _ _ s.2.1.1 live' h
  have eq : load q Q (w.1+h.1) = a + h.1 • (Q-q) := by
    simp only [a,load,add_smul,add_assoc]
  let A := 1024 * (gap p w.2 * slope p a w.2)
  let B := 2^39 * slope p a w.2 ^ 3
  have gp := st.gap
  have sp := slope_pos live' st.off
  have ap : 0 ≤ A := by unfold A; positivity
  have bp : 0 ≤ B := by unfold B; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ st.nonneg up 2) (add_nonneg ap bp))
  rw [Prod.norm_def]
  simp only [equations,derivative,JointMixedRows.apply,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,
    Prod.snd_add,eq,Real.norm_eq_abs]
  rw [add_mul]
  exact max_le (f.trans (le_add_of_nonneg_right (mul_nonneg bp (sq_nonneg r))))
    (d.trans (le_add_of_nonneg_left (mul_nonneg ap (sq_nonneg r))))

theorem actual (s : w ∈ singular p q Q) (live : JointMixedTube.ActiveLine q Q) :
    HasFDerivAt (equations p q Q) (derivative p q Q w) w := by
  let a := load q Q w.1
  let B := 1024 * (gap p w.2 * slope p a w.2) + 2^39 * slope p a w.2 ^ 3
  let K := units p a (Q-q) w.2
  have small : ∀ᶠ h : Input in 𝓝 0, K * ‖h‖ < 1/2 :=
    (continuous_const.mul continuous_norm).continuousAt.eventually_lt continuousAt_const
      (by simp)
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have tiny : ∀ᶠ h : Input in 𝓝 0, B*K^2 * ‖h‖ < c :=
    (continuous_const.mul continuous_norm).continuousAt.eventually_lt continuousAt_const
      (by simpa using hc)
  filter_upwards [small,tiny] with h hs ht
  have lo := (upper p a (Q-q) w.2 s.2.1.1 (live _ s.1) h).trans hs.le
  apply (remainder s live h lo).trans
  change B * (K * ‖h‖)^2 ≤ c * ‖h‖
  exact (show B * (K * ‖h‖)^2 = B*K^2*‖h‖*‖h‖ by ring).le.trans
    (mul_le_mul_of_nonneg_right ht.le (norm_nonneg _))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDifferential
