import Mhd.Bridges.HallReversal.ColumnRadius

/-! Exact upward column charges and clamped, reversed loss endpoints. -/

namespace Mhd.HallReversal.Check

open Mhd.Generated.HallReversal
open Aeneas Aeneas.Std Result WP

def weight : IncidentOrbit → ℕ
  | .Abrupt => 1000
  | .Critical => 368

def normLo : IncidentOrbit → ℕ
  | .Abrupt => 1000000000
  | .Critical => 626000000

def normHi : IncidentOrbit → ℕ
  | .Abrupt => 1000000000
  | .Critical => 627000000

structure Rounded (o : IncidentOrbit) (c : ColumnSquares) (b : QuarterBound) : Prop where
  orbit : b.orbit = o
  columns : b.columns = c
  charge : ∃ a d, column_radius c.visible c.scale = ok a ∧
    column_radius c.companion c.scale = ok d ∧
    b.field.val = 2 * (1000 * a.val + weight o * d.val)
  lower : b.lower.val = 1000000000000000000 - min 1000000000 (normHi o + b.field.val) ^ 2
  upper : b.upper.val = 1000000000000000000 - (normLo o - b.field.val) ^ 2

theorem scales : FIELD_SCALE.val = 1000000000 ∧ LOSS_SCALE = ok 1000000000000000000#u64 := by
  have e : FIELD_SCALE.val = 1000000000 := by unfold FIELD_SCALE; rfl
  obtain ⟨s, es, vs⟩ := spec_imp_exists (U64.mul_spec (x := FIELD_SCALE) (y := FIELD_SCALE)
    (by rw [e, U64.max_eq]; decide))
  rw [e] at vs
  have eq : s = 1000000000000000000#u64 := by rw [UScalar.eq_equiv, vs]; rfl
  exact ⟨e, by unfold LOSS_SCALE; rw [es, eq]⟩

private theorem defect (v : U64) (h : v.val ≤ 1000000000) :
    ∃ s l, v * v = ok s ∧ 1000000000000000000#u64 - s = ok l ∧
      l.val = 1000000000000000000 - v.val ^ 2 := by
  have hh := Nat.mul_le_mul h h
  obtain ⟨s, es, vs⟩ := spec_imp_exists (U64.mul_spec (x := v) (y := v)
    (hh.trans (by rw [U64.max_eq]; decide)))
  obtain ⟨l, el, vl, _⟩ := spec_imp_exists (U64.sub_spec (x := 1000000000000000000#u64) (y := s)
    (by rw [vs]; exact hh))
  exact ⟨s, l, es, el, by rw [vl, vs, pow_two]; rfl⟩

private theorem capped (f l u : U64) (hl : l.val ≤ 1000000000)
    (hu : u.val ≤ 1000000000) (hf : f.val ≤ 262144000000000) :
    ∃ lo sum hi : U64,
      core.num.U64.saturating_sub l f = lo ∧ lo.val = l.val - f.val ∧
      u + f = ok sum ∧ (if sum < FIELD_SCALE then ok sum else ok FIELD_SCALE) = ok hi ∧
      hi.val = min 1000000000 (u.val + f.val) ∧ lo.val ≤ 1000000000 ∧ hi.val ≤ 1000000000 := by
  let lo := core.num.U64.saturating_sub l f
  have elo : core.num.U64.saturating_sub l f = lo := rfl
  have vlo : lo.val = l.val - f.val := by
    change (BitVec.ofNat 64 (max 0 (l.val - f.val))).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), max_eq_right (by omega)]
  obtain ⟨sum, es, vs⟩ := spec_imp_exists (U64.add_spec (x := u) (y := f)
    (by rw [U64.max_eq]; omega))
  have scale := scales.1
  by_cases h : sum < FIELD_SCALE
  · have : sum.val < FIELD_SCALE.val := h
    exact ⟨lo, sum, sum, elo, vlo, es, if_pos h, by omega, by omega, by omega⟩
  · have : FIELD_SCALE.val ≤ sum.val := le_of_not_gt h
    exact ⟨lo, sum, FIELD_SCALE, elo, vlo, es, if_neg h, by omega, by omega, by omega⟩

theorem quarter_turn_spec (o : IncidentOrbit) (c : ColumnSquares) :
    if c.scale.val = 0 then quarter_turn o c = ok (.Err ())
    else ∃ b, quarter_turn o c = ok (.Ok b) ∧ Rounded o c b := by
  simp only [quarter_turn, enclose, UScalar.eq_equiv, show (0#u32).val = 0 by rfl]
  split
  · rfl
  next hs =>
  obtain ⟨a, ea, ha, _⟩ := column_radius_spec c.visible c.scale (Nat.pos_of_ne_zero hs)
  obtain ⟨d, ed, hd, _⟩ := column_radius_spec c.companion c.scale (Nat.pos_of_ne_zero hs)
  let w := match o with
    | .Abrupt => 1000#u64
    | .Critical => 368#u64
  let l := match o with
    | .Abrupt => FIELD_SCALE
    | .Critical => 626000000#u64
  let u := match o with
    | .Abrupt => FIELD_SCALE
    | .Critical => 627000000#u64
  have ew : w.val = weight o := by cases o <;> rfl
  have el : l.val = normLo o := by cases o; exact scales.1; rfl
  have eu : u.val = normHi o := by cases o; exact scales.1; rfl
  have hw : w.val ≤ 1000 := by rw [ew]; cases o <;> decide
  have hl : l.val ≤ 1000000000 := by rw [el]; cases o <;> decide
  have hu : u.val ≤ 1000000000 := by rw [eu]; cases o <;> decide
  have hwd := Nat.mul_le_mul hw hd
  obtain ⟨x, ex, vx⟩ := spec_imp_exists (U64.mul_spec (x := 1000#u64) (y := a)
    (by rw [U64.max_eq, show (1000#u64).val = 1000 by rfl]; omega))
  change x.val = 1000 * a.val at vx
  obtain ⟨y, ey, vy⟩ := spec_imp_exists (U64.mul_spec (x := w) (y := d)
    (hwd.trans (by rw [U64.max_eq]; decide)))
  obtain ⟨t, et, vt⟩ := spec_imp_exists (U64.add_spec (x := x) (y := y) (by rw [U64.max_eq]; omega))
  obtain ⟨f, ef, vf⟩ := spec_imp_exists (U64.mul_spec (x := 2#u64) (y := t)
    (by rw [U64.max_eq, show (2#u64).val = 2 by rfl]; omega))
  change f.val = 2 * t.val at vf
  obtain ⟨lo, sum, hi, elo, vlo, es, ehi, vhi, hlo, hhi⟩ := capped f l u hl hu (by omega)
  obtain ⟨_, eloSq, evlo, vloSq, lower⟩ := defect hi hhi
  obtain ⟨_, ehiSq, evhi, vhiSq, upper⟩ := defect lo hlo
  refine ⟨⟨o, c, f, eloSq, ehiSq⟩, ?_, rfl, rfl,
    ⟨a, d, ea, ed, by rw [← ew, ← vy, ← vx, ← vt]; exact vf⟩, ?_, ?_⟩
  · cases o <;> dsimp only [w, l, u] at * <;>
      simp only [ea, ed, ex, bind_tc_ok] <;>
      simp only [Aeneas.Std.uncurry, ey, et, ef, lift, elo, es, ehi, evlo, evhi, scales.2, vloSq, vhiSq, bind_tc_ok]
  · rw [vhi, eu] at lower
    exact lower
  · rw [vlo, el] at upper
    exact upper

end Mhd.HallReversal.Check
