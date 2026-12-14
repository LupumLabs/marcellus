import Navier.StoppedTransport.Physics
import Navier.StoppedTransport.Necessary
import Navier.StoppedTransport.Sufficient
import Navier.StoppedTransport.Limits

/-! A qualified low report permits [0,h], a high report [l,request].
The policies can differ between reports. Each must cover the whole overlap. -/

namespace Navier.StoppedTransport

set_option autoImplicit false
noncomputable section

def Qualified (l h : ℝ) : Prop :=
  0 ≤ l ∧ l ≤ h ∧ h ≤ request ∧ Physical 0 h ∧ Physical l request

variable {a b l h : ℝ}

private theorem low_physical (hh : 0 ≤ h) (hi : h ≤ request) :
    Physical 0 h ↔ lowPolynomial h < 0 := by
  rw [physical_iff_works le_rfl hh hi, ← low_iff hi]
  refine ⟨?_, sufficient le_rfl hh hi⟩
  rintro ⟨p, win⟩
  rcases lt_or_ge h (47/1000) with small | large
  · have mem : (47/1000 : ℝ) ∈ Set.Icc 0 request := by
      constructor <;> norm_num [request]
    exact (low_iff hi).mpr ((low_mono ⟨hh, hi⟩ mem small).trans (by norm_num [lowPolynomial]))
  · exact necessary le_rfl hh large hi win

private theorem high_physical (hl : 0 ≤ l) (hi : l ≤ request) :
    Physical l request ↔ 0 < highPolynomial l := by
  rw [physical_iff_works hl hi le_rfl, ← high_iff hl]
  exact ⟨fun ⟨_, win⟩ => necessary hl hi (by norm_num [request]) le_rfl win,
    sufficient hl hi le_rfl⟩

theorem Limits.order (r : Limits a b) : 0 < a ∧ a < b ∧ b < request := by
  obtain ⟨⟨ha, ua⟩, ⟨hb, ub⟩, _, _⟩ := r
  unfold request
  constructor
  · linarith
  · constructor <;> linarith

/-- A complete decision for any pair of thresholds inside the first request. -/
theorem Limits.qualified_iff (r : Limits a b) :
    Qualified l h ↔ a < l ∧ l ≤ h ∧ h < b := by
  obtain ⟨ha, ab, hb⟩ := r.order
  have left : a ∈ Set.Icc 0 request := ⟨ha.le, (ab.trans hb).le⟩
  have right : b ∈ Set.Icc 0 request := ⟨(ha.trans ab).le, hb.le⟩
  have cond (hl : 0 ≤ l) (lh : l ≤ h) (hi : h ≤ request) :
      Physical 0 h ∧ Physical l request ↔ h < b ∧ a < l := by
    rw [low_physical (hl.trans lh) hi, high_physical hl (lh.trans hi),
      ← low_mono.lt_iff_lt ⟨hl.trans lh, hi⟩ right,
      ← high_mono.lt_iff_lt left ⟨hl, lh.trans hi⟩, r.low, r.high]
  constructor
  · rintro ⟨hl, lh, hi, both⟩
    exact ⟨((cond hl lh hi).mp both).2, lh, ((cond hl lh hi).mp both).1⟩
  · rintro ⟨al, lh, bh⟩
    have hl := (ha.trans al).le
    have hi := (bh.trans hb).le
    exact ⟨hl, lh, hi, (cond hl lh hi).mpr ⟨bh, al⟩⟩

/-- Every smaller nonnegative width works. The limiting width itself fails. -/
theorem Limits.width_iff (r : Limits a b) (w : ℝ) :
    (∃ l h, Qualified l h ∧ h - l = w) ↔ 0 ≤ w ∧ w < b - a := by
  constructor
  · rintro ⟨l, h, good, rfl⟩
    obtain ⟨al, lh, bh⟩ := r.qualified_iff.mp good
    exact ⟨sub_nonneg.mpr lh, sub_lt_sub bh al⟩
  · rintro ⟨hw, room⟩
    refine ⟨(a+b-w)/2, (a+b+w)/2, r.qualified_iff.mpr ?_, by ring⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Keeping the original midpoint costs tolerance on the low report. -/
theorem Limits.centered_iff (r : Limits a b) (δ : ℝ) :
    Qualified (45/1000 - δ) (45/1000 + δ) ↔ 0 ≤ δ ∧ δ < b - 45/1000 := by
  rw [r.qualified_iff]
  have ha := r.left.2
  have hb := r.right.2
  constructor
  · rintro ⟨_, h, e⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h, e⟩
    exact ⟨by linarith, by linarith, by linarith⟩

theorem sharp_overlap : ∃ a b, Limits a b ∧
    ∀ w, (∃ l h, Qualified l h ∧ h - l = w) ↔ 0 ≤ w ∧ w < b - a := by
  obtain ⟨a, b, r⟩ := limits_exist
  exact ⟨a, b, r, r.width_iff⟩

theorem hidden_loss : ¬Physical 0 request := by
  rw [low_physical (by norm_num [request]) le_rfl]
  norm_num [lowPolynomial, request]

end
end Navier.StoppedTransport

/-- info: 'Navier.StoppedTransport.sharp_overlap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.StoppedTransport.sharp_overlap
