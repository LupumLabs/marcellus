import Navier.Analysis.ShearColumnPhaseFactors
import Navier.Analysis.ShearColumnPhaseTrial

/-!
# Uniform enclosure on the 256-cell mesh

Each new cell spans four steps of the previously certified heat law.
The imaginary trial has independent nodes and the same interpolation
parameter as the real detector and dual.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

open Replay Replay.Ball

set_option autoImplicit false
noncomputable section
open Set Real

variable {T t : ℝ} {i : ℕ}

theorem step_length (T : ℝ) (i : ℕ) :
    knotAt T count (i+1) - knotAt T count i = T/count := by simp [knotAt,add_mul]

theorem width_ok (peak : LinearPeak T) : dt.Holds (T/count) := by
  norm_num [dt, Holds, count, scale, abs_le]
  constructor <;> linarith only [peak.time.1, peak.time.2]

private theorem rate_ok (peak : LinearPeak T) : frequency.Holds ((count:ℝ)/T) := by
  rw [Holds, ← mul_div_assoc, abs_le]
  rw [le_sub_iff_add_le, le_div_iff₀ (positive peak), sub_le_iff_le_add, div_le_iff₀ (positive peak)]
  norm_num [frequency, count, scale]
  constructor <;> linarith only [peak.time.1, peak.time.2]

private theorem time_ok (peak : LinearPeak T)
    (ht : t ∈ Ioo (knotAt T count i) (knotAt T count (i+1))) : (time i).Holds t := by
  have pos : 0 < T/count := div_pos (positive peak) (by norm_num [count])
  have mem : t / (T/count) ∈ uIcc (i:ℝ) ((i+1:ℕ):ℝ) := by
    rw [uIcc_of_le (by simp)]
    exact ⟨(le_div_iff₀ pos).mpr ht.1.le,(div_le_iff₀ pos).mpr ht.2.le⟩
  simpa only [time, mul_div_cancel₀ _ pos.ne'] using
    (width_ok peak).mul ((holds_whole i).span (holds_whole (i+1)) mem)

private theorem cooling_ok (peak : LinearPeak T)
    (ht : t ∈ Ioo (knotAt T count i) (knotAt T count (i+1))) :
    (cooling i).Holds (exp (-t)) := by
  have same (j : ℕ) : knotAt T cells (4*j) = knotAt T count j := by
    simp only [knotAt, cells, count, Nat.cast_mul, Nat.cast_ofNat]
    ring
  apply (holds_decay peak _).span (holds_decay peak _)
  rw [same, same, uIcc_comm, uIcc_of_le (exp_le_exp.mpr (neg_le_neg (ht.1.trans ht.2).le))]
  exact ⟨exp_le_exp.mpr (neg_le_neg ht.2.le), exp_le_exp.mpr (neg_le_neg ht.1.le)⟩

private theorem reversed (hi : i < count)
    (ht : t ∈ Ioo (knotAt T count i) (knotAt T count (i+1))) :
    T-t ∈ Ioo (knotAt T count (count-(i+1))) (knotAt T count (count-(i+1)+1)) := by
  have e : knotAt T count count = T := by
    rw [knotAt, mul_div_cancel₀ _ (by norm_num [count])]
  simp only [mem_Ioo, knotAt, Nat.cast_sub hi, Nat.cast_succ] at ht e ⊢
  constructor <;> linarith only [ht.1, ht.2, e]

def state (T t : ℝ) (l r : ℕ) (s : ℝ) :=
  actual T t (blend l r false s) (blend l r true s)
    (blend (correction l) (correction r) false s)
    (der T l r false) (der T l r true) (der T (correction l) (correction r) false)

theorem tracks (peak : LinearPeak T) (hi : i < count)
    (ht : t ∈ Ioo (knotAt T count i) (knotAt T count (i+1)))
    (l r : ℕ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (j : ℤ) :
    Tracks (ticks i l r j) (state T t l r s j) := by
  have gap := holds_whole (j.natAbs^2)
  rw [Nat.cast_pow, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs] at gap
  have h := (time_ok peak ht).mul holds_half
  rw [← div_eq_mul_one_div] at h
  have rate (l r : ℕ) (d : Bool) :
      (frequency * (sample r d j - sample l d j)).Holds (der T l r d j) :=
    (rate_ok peak).mul ((holds_center _).sub (holds_center _))
  unfold ticks state
  exact factor_ok (by norm_num [Holds,point,scale]) (by norm_num [Holds,point,scale])
    h (cooling_ok peak (reversed hi ht)) (source_ok (cooling_ok peak ht) j) gap
    (envelope_ok _ _ _ hs) (envelope_ok _ _ _ hs) (envelope_ok _ _ _ hs)
    (rate _ _ _) (rate _ _ _) (rate _ _ _)

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate
