import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceMap

/-! # Time units for a spatial section

At time t put h = t(1−t). With g the gap and σ the unsigned
slope use hσ / max(gσ, h‖V‖) units of time for one spatial unit.
This leaves room at both ends of the transfer, controls the new
column by σ, and controls its spatial variation even under strong
cancellation of the donor and receiver fields.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceSpeed

open Electrostatics Conditioned Resolution.SplitScale Set JointMixedForm
open JointWeakDeleteSpine JointMixedSliceMap JointMixedTube

set_option autoImplicit false
noncomputable section

def room (t : ℝ) := t*(1-t)

theorem room_bounds {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < room t ∧ room t ≤ t ∧ room t ≤ 1-t :=
  ⟨mul_pos ht.1 (sub_pos.mpr ht.2),mul_le_of_le_one_right ht.1.le (by linarith [ht.1]),
    mul_le_of_le_one_left (sub_nonneg.mpr ht.2.le) ht.2.le⟩

variable {n : ℕ} {p : Fin n → Space} {q Q a b : Fin n → ℝ} {t h s : ℝ} {x : Space}

theorem budget (sign : Aligned q Q) (ht : t ∈ Ioo (0:ℝ) 1) (p : Fin n → Space) (x : Space) :
    room t * slope p (Q-q) x ≤ slope p (load q Q t) x := by
  obtain ⟨hp,lo,hi⟩ := room_bounds ht
  rw [Conditioned.slope,Conditioned.slope,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have e : load q Q t i = (1-t)*q i + t*Q i := by
    simp only [load,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  have w : |load q Q t i| = (1-t)*|q i| + t*|Q i| := by
    rw [e]
    rcases sign i with ⟨u,v⟩|⟨u,v⟩
    · rw [abs_of_nonneg u,abs_of_nonneg v,abs_of_nonneg (add_nonneg
        (mul_nonneg (sub_nonneg.mpr ht.2.le) u) (mul_nonneg ht.1.le v))]
    rw [abs_of_nonpos u,abs_of_nonpos v,abs_of_nonpos (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2.le) u)
      (mul_nonpos_of_nonneg_of_nonpos ht.1.le v))]
    ring
  rw [w,Pi.sub_apply]
  refine (mul_le_mul_of_nonneg_left (abs_sub ..) hp.le).trans ?_
  rw [mul_add,add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_right hi (abs_nonneg _))
    (mul_le_mul_of_nonneg_right lo (abs_nonneg _))

variable [NeZero n]

def span (p : Fin n → Space) (a b : Fin n → ℝ) (x : Space) (h : ℝ) :=
  max (gap p x * slope p a x) ‖h • field p b x‖

def speed (p : Fin n → Space) (a b : Fin n → ℝ) (x : Space) (h : ℝ) :=
  slope p a x / span p a b x h * h

def rate (p : Fin n → Space) (q Q : Fin n → ℝ) (w : Point) :=
  speed p (load q Q w.1) (Q-q) w.2 (room w.1)

structure Safe (p : Fin n → Space) (a b : Fin n → ℝ) (x : Space) (h s : ℝ) : Prop where
  off : ∀ i, x ≠ p i
  live : ∃ i, a i ≠ 0
  pos : 0 < s
  time : s * gap p x ≤ h
  size : s * ‖field p b x‖ ≤ slope p a x
  change : h * slope p b x ≤ slope p a x

theorem positive (off : ∀ i, x ≠ p i) (live : ∃ i, a i ≠ 0) (b : Fin n → ℝ) (h : ℝ) :
    0 < span p a b x h :=
  (mul_pos (gap_pos off) (slope_pos live off)).trans_le (le_max_left ..)

theorem safe (off : ∀ i, x ≠ p i) (live : ∃ i, a i ≠ 0) (hp : 0 < h)
    (change : h * slope p b x ≤ slope p a x) :
    Safe p a b x h (speed p a b x h) := by
  have hi := positive off live b h
  have sp := slope_pos live off
  refine ⟨off,live,by unfold speed; positivity,?_,?_,change⟩
  · rw [speed,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hi]
    exact le_trans (le_of_eq (by ring : _ = h * (gap p x * slope p a x)))
      (mul_le_mul_of_nonneg_left (le_max_left ..) hp.le)
  have le : h * ‖field p b x‖ ≤ span p a b x h := by
    simpa only [span,norm_smul,Real.norm_eq_abs,abs_of_pos hp] using
      (le_max_right (gap p x * slope p a x) ‖h • field p b x‖)
  rw [speed,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hi,mul_assoc]
  exact mul_le_mul_of_nonneg_left le sp.le

theorem usable (sign : Aligned q Q) (live : ActiveLine q Q) {w : Point}
    (ht : w.1 ∈ Ioo (0:ℝ) 1) (off : ∀ i, w.2 ≠ p i) :
    Safe p (load q Q w.1) (Q-q) w.2 (room w.1) (rate p q Q w) :=
  safe off (live _ ht) (room_bounds ht).1 (budget sign ht p w.2)

theorem continuousAt (live : ActiveLine q Q) {w : Point} (ht : w.1 ∈ Ioo (0:ℝ) 1)
    (off : ∀ i, w.2 ≠ p i) : ContinuousAt (rate p q Q) w := by
  have cs : ContinuousAt (fun z : Point => slope p (load q Q z.1) z.2) w := by
    unfold Conditioned.slope load
    fun_prop (disch := exact pow_ne_zero _ (dist_ne_zero.mpr (off _)))
  have cf := (analyticAt_field off (Q-q)).continuousAt.comp (f := Prod.snd) continuousAt_snd
  have ch : ContinuousAt (fun z : Point => room z.1) w := by unfold room; fun_prop
  exact (cs.div (((RayLayers.gap_cont p).continuousAt.comp continuousAt_snd |>.mul cs).max
    (ch.smul cf).norm) (positive off (live _ ht) (Q-q) _).ne').mul ch

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceSpeed
