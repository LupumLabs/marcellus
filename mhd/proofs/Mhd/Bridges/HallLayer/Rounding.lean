import Mhd.Bridges.HallLayer.Values
import Mhd.Generated.HallRounding
import Mathlib.Data.Real.Basic

/-! Directed rounding of signed prefixes after summing on the common lattice. -/

namespace Mhd.LayerCertificate.Rounding

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HallRounding.rounding

def Contains (a : Range) (r : ℝ) : Prop :=
  (a.lower.val : ℝ) ≤ r * 2^32 ∧ r * 2^32 ≤ a.upper.val

def Fits (a : Range) : Prop :=
  a.lower.val ≤ (2^64 - 1) * 2^32 ∧ a.upper.val ≤ (2^64 - 1) * 2^32

def Sized (s : State) (k : ℕ) : Prop :=
  s.live.lower.val ≤ k * ((2^64 - 1) * 2^32) ∧
  s.live.upper.val ≤ k * ((2^64 - 1) * 2^32) ∧
  s.reference.lower.val ≤ k * ((2^64 - 1) * 2^32) ∧
  s.reference.upper.val ≤ k * ((2^64 - 1) * 2^32)

def low (s : State) : ℤ := (s.live.lower.val : ℤ) - s.reference.upper.val

def high (s : State) : ℤ := (s.live.upper.val : ℤ) - s.reference.lower.val

/-- Each outward endpoint loses strictly less than one whole unit. -/
structure Rounded (s : State) : Prop where
  floor : s.bounds.lower.val * 2^32 ≤ low s
  floor_lt : low s < (s.bounds.lower.val + 1) * 2^32
  ceil : high s ≤ s.bounds.upper.val * 2^32
  ceil_lt : (s.bounds.upper.val - 1) * 2^32 < high s

structure Covers (s : State) (v : ℝ) : Prop extends Rounded s where
  fine_lower : (low s : ℝ) ≤ v * 2^32
  fine_upper : v * 2^32 ≤ (high s : ℝ)
  lower : (s.bounds.lower.val : ℝ) ≤ v
  upper : v ≤ (s.bounds.upper.val : ℝ)
  peak : |v| ≤ s.bounds.peak.val

def initial : State :=
  ⟨⟨0#u128, 0#u128⟩, ⟨0#u128, 0#u128⟩, ⟨0#i128, 0#i128, 0#u128⟩⟩

theorem zero_spec : zero = ok initial := rfl

theorem covers_initial : Covers initial 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [initial, low, high]

theorem sized_initial : Sized initial 0 := by
  simp [Sized, initial]

private theorem cast (x : U128) (hx : x.val ≤ 2^96) :
    (UScalar.hcast .I128 x).val = (x.val : ℤ) := by
  rw [UScalar.hcast_val_eq, show IScalarTy.I128.numBits = 127 + 1 from rfl]
  apply Arith.Int.bmod_pow2_eq_of_inBounds <;> omega

/-- Taking a difference in the unsigned domain avoids a signed overflow even
when both prefix sums exceed the largest signed word. -/
theorem floor_difference_spec (a b : U128) :
    ∃ z, floor_difference a b = ok z ∧ -(2^96) ≤ z.val ∧ z.val ≤ 2^96 ∧
      z.val * 2^32 ≤ (a.val : ℤ) - b.val ∧
      (a.val : ℤ) - b.val < (z.val + 1) * 2^32 := by
  have q : Q = ok 4294967296#u128 := by unfold Q; rfl
  have nq : (4294967296#u128).val ≠ 0 := by decide
  have ha : a.val < 2^128 := a.hmax
  have hb : b.val < 2^128 := b.hmax
  unfold floor_difference
  simp only [UScalar.lt_equiv, q, bind_tc_ok]
  split
  · obtain ⟨d, hd, vd, _⟩ := spec_imp_exists (U128.sub_spec (x := b) (y := a) (by omega))
    obtain ⟨m, hm, vm, _⟩ := spec_imp_exists (U128.sub_spec (x := d) (y := 1#u128)
      (by change 1 ≤ d.val; omega))
    change m.val = d.val - 1 at vm
    obtain ⟨f, hf, vf⟩ := spec_imp_exists (U128.div_spec m nq)
    change f.val = m.val / 2^32 at vf
    obtain ⟨c, hc, vc⟩ := spec_imp_exists (U128.add_spec (x := f) (y := 1#u128)
      (by rw [U128.max_eq]; change f.val + 1 ≤ 2^128 - 1; omega))
    change c.val = f.val + 1 at vc
    have ec := cast c (by omega)
    obtain ⟨z, hz, vz⟩ := spec_imp_exists (HNeg.hNeg.step (UScalar.hcast .I128 c)
      (by rw [ec, IScalar.min, show IScalarTy.I128.numBits = 128 from rfl]; omega))
    refine ⟨z, ?_, by omega⟩
    simp only [hd, hm, hf, hc, lift, bind_tc_ok, hz]
  · obtain ⟨d, hd, vd, _⟩ := spec_imp_exists (U128.sub_spec (x := a) (y := b) (by omega))
    obtain ⟨f, hf, vf⟩ := spec_imp_exists (U128.div_spec d nq)
    change f.val = d.val / 2^32 at vf
    have ef := cast f (by omega)
    refine ⟨UScalar.hcast .I128 f, ?_, by omega⟩
    simp only [hd, hf, bind_tc_ok]

def Peak (s t : State) : Prop :=
  (t.bounds.peak.val : ℤ) =
    max (max (s.bounds.peak.val : ℤ) |t.bounds.lower.val|) |t.bounds.upper.val|

private theorem finish {s : State} {a b l r : Range}
    (ha : add s.live a = ok l) (hb : add s.reference b = ok r) :
    ∃ t, push s a b = ok t ∧ t.live = l ∧ t.reference = r ∧ Rounded t ∧ Peak s t := by
  obtain ⟨x, hx, bx, _, dx, ex⟩ := floor_difference_spec l.lower r.upper
  obtain ⟨y, hy, yl, yu, dy, ey⟩ := floor_difference_spec r.lower l.upper
  obtain ⟨z, hz, vz⟩ := spec_imp_exists (HNeg.hNeg.step y
    (by rw [IScalar.min, show IScalarTy.I128.numBits = 128 from rfl]; omega))
  obtain ⟨i, hi, vi⟩ := magnitude_spec x (by omega)
  obtain ⟨j, hj, vj⟩ := magnitude_spec z (by omega)
  change magnitude x = ok i at hi
  change magnitude z = ok j at hj
  have directed (p : U128) : Rounded ⟨l, r, ⟨x, z, p⟩⟩ := by
    refine ⟨dx, ex, ?_, ?_⟩ <;> dsimp only [high] <;> omega
  simp only [push, ha, hb, hx, hy, hz, hi, hj, bind_tc_ok, UScalar.lt_equiv]
  split <;> simp only [bind_tc_ok] <;> split <;>
    refine ⟨_, rfl, rfl, rfl, directed _, ?_⟩ <;> dsimp only [Peak] <;> omega

private theorem add_total {k : ℕ} (hk : k < 2^32) {sum a : Range}
    (hl : sum.lower.val ≤ k * ((2^64 - 1) * 2^32))
    (hu : sum.upper.val ≤ k * ((2^64 - 1) * 2^32)) (ha : Fits a) :
    ∃ l, add sum a = ok l ∧ l.lower.val ≤ (k + 1) * ((2^64 - 1) * 2^32) ∧
      l.upper.val ≤ (k + 1) * ((2^64 - 1) * 2^32) := by
  obtain ⟨al, au⟩ := ha
  obtain ⟨x, hx, vx⟩ := spec_imp_exists (U128.add_spec (x := sum.lower) (y := a.lower)
    (by rw [U128.max_eq]; omega))
  obtain ⟨y, hy, vy⟩ := spec_imp_exists (U128.add_spec (x := sum.upper) (y := a.upper)
    (by rw [U128.max_eq]; omega))
  refine ⟨⟨x, y⟩, by simp only [add, hx, hy, bind_tc_ok], ?_⟩
  dsimp only
  omega

/-- At most 2^32 links, including the last, fit even at the largest allowed input. -/
theorem push_total {k : ℕ} (hk : k < 2^32) {s : State} (hs : Sized s k)
    {a b : Range} (ha : Fits a) (hb : Fits b) :
    ∃ t, push s a b = ok t ∧ Sized t (k + 1) := by
  obtain ⟨ll, lu, rl, ru⟩ := hs
  obtain ⟨l, hl, ll', lu'⟩ := add_total hk ll lu ha
  obtain ⟨r, hr, rl', ru'⟩ := add_total hk rl ru hb
  obtain ⟨t, ht, el, er, _⟩ := finish hl hr
  exact ⟨t, ht, by unfold Sized; rw [el, er]; exact ⟨ll', lu', rl', ru'⟩⟩

private theorem bind_success {α β : Type} {r : Result α} {f : α → Result β} {b : β} :
    (do let a ← r; f a) = ok b ↔ ∃ a, r = ok a ∧ f a = ok b := by
  cases r <;> simp

private theorem added {a b c : U128} (h : a + b = ok c) : c.val = a.val + b.val := by
  have v := UScalar.add_equiv a b
  rw [h] at v
  exact v.2.1

private theorem add_spec {x y z : Range} (run : add x y = ok z) :
    z.lower.val = x.lower.val + y.lower.val ∧ z.upper.val = x.upper.val + y.upper.val := by
  unfold add at run
  rw [bind_success] at run
  obtain ⟨l, hl, run⟩ := run
  rw [bind_success] at run
  obtain ⟨u, hu, run⟩ := run
  cases run
  exact ⟨added hl, added hu⟩

/-- The fine discrepancies advance without losing any fractional part. Only
the reported interval and the running maximum use the coarser lattice. -/
structure Step (s : State) (a b : Range) (t : State) : Prop where
  lower : low t = low s + ((a.lower.val : ℤ) - b.upper.val)
  upper : high t = high s + ((a.upper.val : ℤ) - b.lower.val)
  rounded : Rounded t
  peak : Peak s t

theorem step_of_push {s t : State} {a b : Range} (run : push s a b = ok t) :
    Step s a b t := by
  have h := run
  unfold push at h
  rw [bind_success] at h
  obtain ⟨l, hl, h⟩ := h
  rw [bind_success] at h
  obtain ⟨r, hr, _⟩ := h
  obtain ⟨u, hu, el, er, rd, pk⟩ := finish hl hr
  rw [run] at hu
  cases hu
  obtain ⟨ll, lu⟩ := add_spec hl
  obtain ⟨rl, ru⟩ := add_spec hr
  refine ⟨?_, ?_, rd, pk⟩ <;> simp only [low, high, el, er] <;> omega

theorem Peak.bounds {s t : State} (h : Peak s t) :
    s.bounds.peak.val ≤ t.bounds.peak.val ∧
    |t.bounds.lower.val| ≤ (t.bounds.peak.val : ℤ) ∧
    |t.bounds.upper.val| ≤ (t.bounds.peak.val : ℤ) := by
  unfold Peak at h
  omega

theorem push_spec {s s' : State} {a b : Range} {v r t : ℝ} (run : push s a b = ok s')
    (hs : Covers s v) (ha : Contains a r) (hb : Contains b t) :
    Covers s' (v + (r - t)) ∧ s.bounds.peak.val ≤ s'.bounds.peak.val := by
  obtain ⟨el, eu, rd, pk⟩ := step_of_push run
  obtain ⟨pp, pl, pu⟩ := pk.bounds
  have lo : (low s' : ℝ) ≤ (v + (r - t)) * 2^32 := by
    rw [el, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, add_mul, sub_mul]
    exact add_le_add hs.fine_lower (sub_le_sub ha.1 hb.2)
  have hi : (v + (r - t)) * 2^32 ≤ (high s' : ℝ) := by
    rw [eu, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, add_mul, sub_mul]
    exact add_le_add hs.fine_upper (sub_le_sub ha.2 hb.1)
  have pos : (0 : ℝ) < 2^32 := by norm_num
  have lower : (s'.bounds.lower.val : ℝ) ≤ v + (r - t) := by
    apply le_of_mul_le_mul_right _ pos
    exact le_trans (by exact_mod_cast rd.floor) lo
  have upper : v + (r - t) ≤ (s'.bounds.upper.val : ℝ) := by
    apply le_of_mul_le_mul_right _ pos
    exact le_trans hi (by exact_mod_cast rd.ceil)
  have bl : |(s'.bounds.lower.val : ℝ)| ≤ s'.bounds.peak.val := by exact_mod_cast pl
  have bu : |(s'.bounds.upper.val : ℝ)| ≤ s'.bounds.peak.val := by exact_mod_cast pu
  exact ⟨⟨rd, lo, hi, lower, upper, abs_le.mpr
    ⟨(abs_le.mp bl).1.trans lower, upper.trans (abs_le.mp bu).2⟩⟩, pp⟩

/-- A prefix with identical exact fine sums rounds to zero at both ends,
even when the sums are fractional in the original units. -/
theorem push_cancel {s t : State} {a b : Range} (run : push s a b = ok t)
    (hl : low s + ((a.lower.val : ℤ) - b.upper.val) = 0)
    (hu : high s + ((a.upper.val : ℤ) - b.lower.val) = 0) :
    t.bounds.lower.val = 0 ∧ t.bounds.upper.val = 0 ∧ t.bounds.peak.val = s.bounds.peak.val := by
  obtain ⟨el, eu, ⟨l, l', u, u'⟩, pk⟩ := step_of_push run
  unfold Peak at pk
  have lo : t.bounds.lower.val = 0 := by omega
  have hi : t.bounds.upper.val = 0 := by omega
  exact ⟨lo, hi, by simpa [lo, hi] using pk⟩

end Mhd.LayerCertificate.Rounding
