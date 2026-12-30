import Mhd.Generated.DriftUpper
import Mhd.Restart.Dyadic

/-! Least outward encodings of nonnegative sums in units of 2^-1074. -/

namespace Mhd.Drift

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.DriftUpper
open Mhd.Checkpoint (units units_strict)
open Mhd.HallCtExactBalanceScalar (binary64Value)

set_option autoImplicit false

/-- Leading bits of the exact accumulator and whether any discarded bit was set. -/
structure Parts (a : ℕ) (s h : U64) (t : Bool) : Prop where
  width : h.val < 2^53
  normal : 0 < s.val → 2^52 ≤ h.val
  lower : h.val * 2^s.val ≤ a
  upper : a < (h.val + 1) * 2^s.val
  sticky : t = true ↔ h.val * 2^s.val < a

/-- A leading-word shift and a nonzero discarded suffix determine the input contract. -/
theorem parts_of_bits {a n : ℕ} {s h : U64} {t : Bool}
    (below : a < 2^n) (top : 0 < n → 2^(n-1) ≤ a)
    (shift : s.val = n - 53) (head : h.val = a / 2^s.val)
    (tail : t = true ↔ ¬2^s.val ∣ a) : Parts a s h t := by
  have pos : 0 < 2^s.val := by positivity
  have decomp : a = h.val * 2^s.val + a % 2^s.val := by
    rw [head, Nat.mul_comm, Nat.div_add_mod]
  have rem := Nat.mod_lt a pos
  constructor
  · rw [head, Nat.div_lt_iff_lt_mul pos, ← pow_add]
    exact below.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · intro big
    rw [head, Nat.le_div_iff_mul_le pos, ← pow_add,
      show 52 + s.val = n - 1 by omega]
    exact top (by omega)
  · omega
  · rw [Nat.add_mul, one_mul]
    omega
  · rw [tail, Nat.dvd_iff_mod_eq_zero]
    omega

/-- A missing word means every finite nonnegative encoding would underestimate. -/
def Ceiling (a : ℕ) (o : Option U64) : Prop :=
  match o with
  | none => ∀ k < 2047 * 2^52, units k < a
  | some w => w.val < 2047 * 2^52 ∧ a ≤ units w.val ∧ ∀ k < w.val, units k < a

private theorem hidden : HIDDEN = ok 4503599627370496#u64 := by
  unfold HIDDEN
  rfl

private theorem large {s : U64} (hs : 2045 < s.val) (h : U64) (t : Bool) :
    encode s h t = ok none := by
  simp only [encode, if_pos (show s > 2045#u64 from hs)]

private theorem pack {s h : U64} {t : Bool} (hs : s.val ≤ 2045)
    (hh : h.val < 2^53) (hn : 0 < s.val → 2^52 ≤ h.val) (ht : s.val = 0 → t = false) :
    ∃ w : U64, w.val = s.val * 2^52 + h.val + (if t then 1 else 0) ∧
      encode s h t = ok (if w.val < 2047 * 2^52 then some w else none) := by
  have hd : 2#u64 * 4503599627370496#u64 = ok 9007199254740992#u64 := by rfl
  have he : (4503599627370496#u64).val = 2^52 := rfl
  obtain ⟨x, ex, vx⟩ := spec_imp_exists (U64.mul_spec (x := s) (y := 4503599627370496#u64)
    (by rw [he, U64.max_eq]; omega))
  rw [he] at vx
  obtain ⟨f, ef, vf⟩ := spec_imp_exists (U64.add_spec (x := x) (y := h)
    (by rw [U64.max_eq]; omega))
  rw [vx] at vf
  obtain ⟨g, eg, vg⟩ := spec_imp_exists (U64.add_spec (x := f) (y := 1#u64)
    (by rw [U64.max_eq]; change f.val + 1 ≤ 18446744073709551615; omega))
  have up : g.val = f.val + 1 := vg
  have high : ¬s > 2045#u64 := not_lt.mpr hs
  have wide : ¬h ≥ 9007199254740992#u64 := not_le.mpr hh
  have cmp (w : U64) : w < INFINITY ↔ w.val < 2047 * 2^52 := by unfold INFINITY; rfl
  simp only [encode, if_neg high, hidden, bind_tc_ok, hd, if_neg wide, ex, ef]
  by_cases hz : s.val = 0
  · have z : s = 0#u64 := by rw [UScalar.eq_equiv]; exact hz
    have under : ¬s > 0#u64 := not_lt.mpr hz.le
    refine ⟨f, by simp only [ht hz, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, vf], ?_⟩
    simp only [if_neg under, if_pos z, ht hz, Bool.false_eq_true, ↓reduceIte, cmp]
    split <;> rfl
  have pos : s > 0#u64 := Nat.pos_of_ne_zero hz
  have nonzero : s ≠ 0#u64 := by rw [ne_eq, UScalar.eq_equiv]; exact hz
  have lower : ¬h < 4503599627370496#u64 := not_lt.mpr (hn (Nat.pos_of_ne_zero hz))
  simp only [if_pos pos, if_neg lower, if_neg nonzero]
  cases t
  · refine ⟨f, by simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, vf], ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, cmp]
    split <;> rfl
  · refine ⟨g, by rw [up, vf]; rfl, ?_⟩
    simp only [↓reduceIte, eg, bind_tc_ok, cmp]
    split <;> rfl

/-- Include the first word of the next binade to cover carry out of the low bits. -/
theorem binade (s h : ℕ) (width : h ≤ 2^53) (normal : 0 < s → 2^52 ≤ h) :
    units (s * 2^52 + h) = h * 2^s := by
  unfold units
  dsimp only
  by_cases carry : h = 2^53
  · rw [show (s * 2^52 + h) / 2^52 = s + 2 by omega,
      show (s * 2^52 + h) % 2^52 = 0 by omega, if_neg (by omega : s + 2 ≠ 0),
      show s + 2 - 1 = s + 1 by omega, add_zero, pow_succ 2 s, ← mul_assoc,
      mul_right_comm (2^52) _ 2, carry]
    rfl
  by_cases sub : h < 2^52
  · have zero : s = 0 := by by_contra hn; exact sub.not_ge (normal (Nat.pos_of_ne_zero hn))
    rw [zero, zero_mul, zero_add, Nat.div_eq_of_lt sub, Nat.mod_eq_of_lt sub, if_pos rfl,
      pow_zero, mul_one]
  rw [show (s * 2^52 + h) / 2^52 = s + 1 by omega,
    show (s * 2^52 + h) % 2^52 = h - 2^52 by omega, if_neg (Nat.succ_ne_zero s),
    Nat.add_sub_cancel, Nat.add_sub_of_le (by omega : 2^52 ≤ h)]

theorem least {a : ℕ} {s h : U64} {t : Bool} (p : Parts a s h t) :
    ∃ o, encode s h t = ok o ∧ Ceiling a o := by
  have floor := binade s.val h.val p.width.le p.normal
  by_cases hs : 2045 < s.val
  · refine ⟨none, large hs h t, fun k hk => ?_⟩
    apply lt_of_lt_of_le _ p.lower
    rw [← floor]
    apply units_strict
    have := p.normal (by omega)
    omega
  have ht : s.val = 0 → t = false := by
    intro hz
    have top := p.upper
    rw [hz, pow_zero, mul_one] at top
    have sticky := p.sticky
    rw [hz, pow_zero, mul_one] at sticky
    cases t with
    | false => rfl
    | true => have := sticky.mp rfl; omega
  obtain ⟨w, word, run⟩ := pack (by omega : s.val ≤ 2045) p.width p.normal ht
  have best : a ≤ units w.val ∧ ∀ k < w.val, units k < a := by
    rw [word]
    by_cases tail : t = true
    · rw [if_pos tail]
      refine ⟨?_, fun k hk => ?_⟩
      · rw [Nat.add_assoc, binade s.val (h.val + 1) p.width
          (fun pos => Nat.le_succ_of_le (p.normal pos))]
        exact p.upper.le
      · have le := units_strict.monotone (Nat.le_of_lt_succ hk)
        rw [floor] at le
        exact lt_of_le_of_lt le (p.sticky.mp tail)
    rw [if_neg tail, Nat.add_zero, floor]
    have eq := le_antisymm p.lower (not_lt.mp (mt p.sticky.mpr tail))
    refine ⟨eq.ge, fun k hk => ?_⟩
    rw [← eq, ← floor]
    exact units_strict hk
  split at run
  · rename_i ok
    exact ⟨_, run, ok, best⟩
  · rename_i no
    exact ⟨_, run, fun k hk => best.2 k (lt_of_lt_of_le hk (not_lt.mp no))⟩

theorem overflow_iff {a : ℕ} {s h : U64} {t : Bool} (p : Parts a s h t) :
    encode s h t = ok none ↔ units (2047 * 2^52 - 1) < a := by
  obtain ⟨o, run, spec⟩ := least p
  rw [run]
  cases o with
  | none => exact iff_of_true rfl (spec _ (by decide))
  | some w =>
    obtain ⟨fin, le, _⟩ := spec
    have hi : w.val ≤ 2047 * 2^52 - 1 := by omega
    exact iff_of_false (by simp) (not_lt.mpr (le.trans (units_strict.monotone hi)))

theorem positive_units (w : U64) (hw : w.val < 2047 * 2^52) :
    binary64Value w = (units w.val : ℝ) * (2 : ℝ)^(-1074 : ℤ) := by
  have sign : w.val < 2^63 := by omega
  have nonneg : 0 ≤ Mhd.Checkpoint.signedUnits w := by
    unfold Mhd.Checkpoint.signedUnits Mhd.Checkpoint.coefficient
    rw [if_pos sign]
    apply mul_nonneg _ (by positivity)
    change 0 ≤ (if Mhd.HallCtExactBalanceScalar.binary64ExponentField w = 0 then
      ((w.val % 2^52 : ℕ) : ℤ) else ((w.val % 2^52 : ℕ) : ℤ) + 2^52)
    split <;> omega
  have mag := Mhd.Checkpoint.magnitude_units w
  rw [Nat.mod_eq_of_lt sign] at mag
  rw [Mhd.Checkpoint.value_in_units, ← mag, ← Int.cast_natCast, Int.natCast_natAbs,
    abs_of_nonneg nonneg]

/-- Successful readout is the least finite covering binary64 value. -/
theorem readout {a : ℕ} {s h w : U64} {t : Bool} (p : Parts a s h t)
    (run : encode s h t = ok (some w)) :
    w.val < 2047 * 2^52 ∧ (a : ℝ) * (2 : ℝ)^(-1074 : ℤ) ≤ binary64Value w ∧
      ∀ k : U64, k.val < w.val → binary64Value k < (a : ℝ) * (2 : ℝ)^(-1074 : ℤ) := by
  obtain ⟨o, run', spec⟩ := least p
  rw [run] at run'
  cases run'
  obtain ⟨fin, high, low⟩ := spec
  have scale : 0 < (2 : ℝ)^(-1074 : ℤ) := zpow_pos (by norm_num) _
  refine ⟨fin, ?_, fun k hk => ?_⟩
  · rw [positive_units _ fin]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr high) scale.le
  · rw [positive_units _ (hk.trans fin)]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (low _ hk)) scale

end Mhd.Drift
