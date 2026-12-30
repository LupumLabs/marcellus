import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceSpeed

/-! # Motion inside a section ball

Follow a displacement in the two free spatial coordinates and in
time. All errors are measured at the central strengths and all
spatial distances use the original nearest pole.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceStep

open Electrostatics Conditioned Resolution.SplitScale Set SignSpread EventModel
open JointMixedSliceMap JointMixedSliceSpeed JointMixedLinear
open JointWeakDeleteSpine

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {a b q Q : Fin n → ℝ}
  {h ρ s t : ℝ} {x y u : Space} {k : Axis}

theorem drift (safe : Safe p a b x h s) :
    s * (gap p x * slope p b x) ≤ slope p a x := by
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right safe.time (slope_nonneg ..)).trans safe.change

theorem step (safe : Safe p a b x h s) (hp : 0 ≤ ρ) (half : ρ ≤ 1/2)
    (close : 2*‖u‖ ≤ ρ * gap p x) (k : Axis) :
    Step p a b x (x+plane k u) (gap p x) ρ (s*u k) := by
  have sp := safe.pos
  refine ⟨gap_pos safe.off,nearest p x,hp,half,?_,?_⟩
  · rw [dist_self_add_right]
    exact (plane_le k u).trans close
  have low : |u k| ≤ ρ * gap p x := by linarith only [coord_le k u,close,norm_nonneg u]
  rw [abs_mul,abs_of_pos sp]
  calc
    _ ≤ s * (ρ * gap p x) * slope p b x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low sp.le) (slope_nonneg ..)
    _ = ρ * (s * (gap p x * slope p b x)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (drift safe) hp

theorem time (safe : Safe p a b x (room t) s) (ht : t ∈ Ioo (0:ℝ) 1)
    (close : 2*‖u‖ ≤ gap p x) (k : Axis) :
    t + s*u k ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨pos,lo,hi⟩ := room_bounds ht
  have lt : |s*u k| < room t := by
    rw [abs_mul,abs_of_pos safe.pos]
    exact (mul_lt_mul_of_pos_left (by linarith only [coord_le k u,close,gap_pos safe.off] :
      |u k| < gap p x) safe.pos).trans_le safe.time
  exact ⟨by linarith only [(abs_lt.mp lt).1,lo],by linarith only [(abs_lt.mp lt).2,hi]⟩

theorem impulse (safe : Safe p a b x h s) (st : Step p a b x y (gap p x) ρ t) :
    ‖s • field p b y - s • field p b x‖ ≤ 260 * slope p a x * ρ := by
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos safe.pos]
  calc
    _ ≤ s * (260 * slope p b x * (ρ * gap p x)) := mul_le_mul_of_nonneg_left
      ((JointMixedImpulse.change st).trans (mul_le_mul_of_nonneg_left st.motion
        (mul_nonneg (by norm_num) (slope_nonneg ..)))) safe.pos.le
    _ = 260 * (s * (gap p x * slope p b x)) * ρ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (drift safe)
      (by norm_num)) st.nonneg

theorem change (safe : Safe p a b x h s) (st : Step p a b x y (gap p x) ρ t) (k : Axis) :
    |(sectionAt p (a+t • b) b y k s).det - (sectionAt p a b x k s).det| ≤
      2^35 * slope p a x ^ 3 * ρ := by
  let σ := slope p a x
  let A := replace k (J p (a+t • b) y) (s • field p b y)
  let B := replace k (J p a x) (s • field p b x)
  have pos : 0 < σ := slope_pos safe.live safe.off
  have v : ‖s • field p b x‖ ≤ σ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos safe.pos]
    exact safe.size
  have drift : ‖s • field p b y - s • field p b x‖ ≤ 260 * σ * ρ := impulse safe st
  have nn := mul_nonneg pos.le st.nonneg
  have high (i j) : |A i j| ≤ 256 * σ := by
    by_cases eq : j = k
    · subst j
      unfold A
      rw [replace,Matrix.updateCol_self]
      apply (coord_le ..).trans
      linarith only [(norm_sub_norm_le ..).trans drift,v,mul_le_mul_of_nonneg_left st.half pos.le,pos]
    unfold A
    rw [replace,Matrix.updateCol_ne eq]
    apply (size st.clear _ _ _).trans
    change 4 * _ ≤ 256 * slope p a x
    linarith only [st.moving,slope_nonneg p a x]
  have low (i j) : |B i j| ≤ 256 * σ := by
    by_cases eq : j = k
    · subst j
      unfold B
      rw [replace,Matrix.updateCol_self]
      exact (coord_le ..).trans (v.trans (by linarith))
    unfold B
    rw [replace,Matrix.updateCol_ne eq]
    exact (size st.off _ _ _).trans (by change 4*σ ≤ _; linarith)
  have err (i j) : |A i j - B i j| ≤ 16384 * σ * ρ := by
    by_cases eq : j = k
    · subst j
      simp only [A,B,replace,Matrix.updateCol_self]
      exact (coord_le i (s • field p b y - s • field p b x)).trans
        (drift.trans (by linarith only [nn]))
    simp only [A,B,replace,Matrix.updateCol_ne eq]
    exact st.change _ _
  rw [physical st.clear,physical safe.off]
  refine (EventDet.lipschitz A B high low err).trans ?_
  change 18 * (16384 * σ * ρ) * (256 * σ)^2 ≤ 2^35 * σ^3 * ρ
  linarith only [mul_nonneg (pow_pos pos 3).le st.nonneg]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceStep
