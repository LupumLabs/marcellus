import Navier.Analysis.ShearColumnHeatTicks
import Navier.Analysis.ShearColumnBall
import Navier.Analysis.ShearColumnStencilPrice

/-!
# Full time cells for linear trials

Time runs backwards in the detector, forwards in the velocity. Both
exponentials are bounded at the corresponding pair of mesh knots.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay

set_option autoImplicit false
noncomputable section

open Real Set Ball

variable {T t a b : ℝ} {c : Corner} {i : ℕ}

theorem positive (peak : LinearPeak T) : 0 < T := by linarith only [peak.time.1]

theorem last : knotAt T cells cells = T := by
  rw [knotAt, mul_div_cancel₀ _ (by norm_num [cells])]

theorem step (T : ℝ) (i : ℕ) : knotAt T cells (i+1) - knotAt T cells i = T/cells := by
  simp [knotAt, add_mul]

theorem holds_width (peak : LinearPeak T) : width.Holds (T/cells) := by
  norm_num [width, Holds, cells, scale, abs_le]
  constructor <;> linarith only [peak.time.1, peak.time.2]

private theorem holds_rate (peak : LinearPeak T) : rate.Holds ((cells:ℝ)/T) := by
  rw [Holds, ← mul_div_assoc, abs_le]
  rw [le_sub_iff_add_le, le_div_iff₀ (positive peak), sub_le_iff_le_add, div_le_iff₀ (positive peak)]
  norm_num [rate, cells, scale]
  constructor <;> linarith only [peak.time.1, peak.time.2]

private theorem holds_clock (peak : LinearPeak T)
    (ht : t ∈ Ioo (knotAt T cells i) (knotAt T cells (i+1))) : (clock i).Holds t := by
  have pos : 0 < T/cells := div_pos (positive peak) (by norm_num [cells])
  have mem : t / (T/cells) ∈ uIcc (i:ℝ) ((i+1:ℕ):ℝ) := by
    rw [uIcc_of_le (by simp)]
    exact ⟨(le_div_iff₀ pos).mpr ht.1.le,(div_le_iff₀ pos).mpr ht.2.le⟩
  simpa only [clock, mul_div_cancel₀ _ pos.ne'] using
    (holds_width peak).mul ((holds_whole i).span (holds_whole (i+1)) mem)

theorem holds_decay (peak : LinearPeak T) (i : ℕ) :
    (decay i).Holds (exp (-knotAt T cells i)) := by
  simpa only [Holds, decay, Nat.cast_zero, sub_zero] using decay_ticks peak i

private theorem holds_heat (peak : LinearPeak T)
    (ht : t ∈ Ioo (knotAt T cells i) (knotAt T cells (i+1))) :
    (heat i).Holds (exp (-t)) := by
  apply (holds_decay peak i).span (holds_decay peak (i+1))
  rw [uIcc_comm, uIcc_of_le (exp_le_exp.mpr (neg_le_neg (ht.1.trans ht.2).le))]
  exact ⟨exp_le_exp.mpr (neg_le_neg ht.2.le), exp_le_exp.mpr (neg_le_neg ht.1.le)⟩

private theorem reverse_cell (hi : i < cells)
    (ht : t ∈ Ioo (knotAt T cells i) (knotAt T cells (i+1))) :
    T-t ∈ Ioo (knotAt T cells (cells-(i+1))) (knotAt T cells (cells-(i+1)+1)) := by
  have e := @last T
  simp only [mem_Ioo, knotAt, Nat.cast_sub hi, Nat.cast_succ] at ht e ⊢
  constructor <;> linarith only [ht.1, ht.2, e]

def values (w : ℕ) (dual : Bool) (j : ℤ) := (sample w dual j).center

def blend (l r : ℕ) (dual : Bool) (k : ℝ) :=
  (1-k) • values l dual + k • values r dual

def gradient (T : ℝ) (l r : ℕ) (dual : Bool) :=
  ((cells:ℝ)/T) • (values r dual - values l dual)

theorem off (w : ℕ) (dual : Bool) (j : ℤ) (hj : 6 < |j|) : values w dual j = 0 := by
  have h : ¬j.natAbs ≤ 6 := by
    rw [← Int.natCast_natAbs] at hj
    omega
  simp [values, sample, h, point, Ball.center]

theorem blend_off (l r : ℕ) (d : Bool) (k : ℝ) (j : ℤ) (hj : 6 < |j|) :
    blend l r d k j = 0 := by simp [blend, off _ _ _ hj]

theorem envelope_ok (l r : ℕ) (d : Bool) {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) (j : ℤ) :
    (envelope l r d j).Holds (blend l r d k j) := by
  apply (holds_center _).span (holds_center _)
  simp only [blend, values, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  generalize (sample l d j).center = u
  generalize (sample r d j).center = v
  rcases le_total u v with h|h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith [hk.1,hk.2]
  rw [uIcc_of_ge h]
  constructor <;> nlinarith [hk.1,hk.2]

private theorem slope_ok (peak : LinearPeak T) (l r : ℕ) (d : Bool) (j : ℤ) :
    (slope l r d j).Holds (gradient T l r d j) :=
  (holds_rate peak).mul ((holds_center _).sub (holds_center _))

private theorem holds_two : (whole 2).Holds 2 := by simpa using holds_whole 2

theorem source_ok {e : Ball} (h : e.Holds (exp (-t))) (j : ℤ) :
    (source e j).Holds (sourceRow t j) := by
  unfold source sourceRow
  split
  · simpa using (holds_whole 3).mul h
  simp [Holds, point]

private theorem transport_ok {e : Ball} {x : ℤ → Ball} {X : ℤ → ℝ}
    (ha : c.a.Holds a) (hb : c.b.Holds b) (he : e.Holds (exp (-t)))
    (hx : ∀ j, (x j).Holds (X j)) (j : ℤ) :
    (transport c e x j).Holds (transportRow a b t X j) := by
  have h4 := (he.mul he).mul (he.mul he)
  rw [← exp_add, ← exp_add, show -t + -t + (-t + -t) = -4*t by ring] at h4
  exact ((ha.mul he).mul ((hx _).sub (hx _))).add ((hb.mul h4).mul ((hx _).sub (hx _)))

theorem row_ok (peak : LinearPeak T) (ha : c.a.Holds a) (hb : c.b.Holds b)
    (hi : i < cells) (ht : t ∈ Ioo (knotAt T cells i) (knotAt T cells (i+1)))
    (l r : ℕ) {k m : ℝ} (hk : k ∈ Icc (0:ℝ) 1) (hm : m ∈ Icc (0:ℝ) 1) (j : ℤ) :
    (row c i l r j).Holds (densityRow a b T t (blend l r false k) (blend l r true m)
      (gradient T l r false) (gradient T l r true) j) := by
  have heat := holds_heat peak (reverse_cell hi ht)
  have src := source_ok (holds_heat peak ht) j
  have damp : (whole (j.natAbs^2)).Holds ((j:ℝ)^2) := by
    have h := holds_whole (j.natAbs^2)
    rw [Nat.cast_pow, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs] at h
    exact h
  have x := envelope_ok l r false hk
  have p := envelope_ok l r true hm
  have u := ((slope_ok peak l r false j).add (damp.mul (x j))).sub
    (transport_ok ha hb heat x j)
  have v := (((slope_ok peak l r true j).sub (damp.mul (p j))).sub
    (transport_ok ha hb heat p j)).add src
  have z := u.sub ((holds_two.mul (holds_clock peak ht)).mul v)
  unfold densityRow
  have square {q : Ball} {y : ℝ} (h : q.Holds y) : (q*q*half).Holds (y^2/2) := by
    rw [sq, div_eq_mul_one_div]
    exact (h.mul h).mul holds_half
  exact (holds_two.mul ((src.mul (x j)).sub ((p j).mul u))).add (square z)

theorem terminal_ok (peak : LinearPeak T) (w : ℕ) :
    (terminal w).Holds (∑ k ∈ Finset.range 17,
      endpointRow T (values w false) (values w true) ((k:ℤ)-8)) := by
  have h := holds_decay peak cells
  rw [last] at h
  have mass : (Ball.mk 178035629937 0 3).Holds (massPrice 0.192 T) := by
    simpa only [Holds, Nat.cast_zero, Nat.cast_ofNat, sub_zero] using mass_ticks peak
  have time : horizon.Holds T := by
    norm_num [horizon, Holds, abs_le, scale]
    constructor <;> linarith only [peak.time.1, peak.time.2]
  apply holds_total
  intro i
  let j : ℤ := (i:ℤ)-8
  have src := source_ok h j
  have x := holds_center (sample w false j)
  have z := (src.add ((holds_two.mul mass).mul x)).sub (holds_center (sample w true j))
  simp only [endpointRow, sq]
  exact holds_two.mul (((src.mul x).add (mass.mul (x.mul x))).add
    ((holds_two.mul time).mul (z.mul z)))

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay
