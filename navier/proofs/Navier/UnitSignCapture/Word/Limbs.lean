import Navier.UnitSignCapture.Funs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify

/-! Little-endian limbs of the kernel word: positional value, reads and writes, the length scan
and the order of magnitudes. Ported from the 160-limb kernel of
`Navier.Stokes3ViscosityProducerCapture` (`Representation`, `LimbBasics`, `LimbOrder`). -/

namespace Navier.UnitSignCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierUnitSignCapture

set_option autoImplicit false

/-- The limbs of a word. -/
abbrev Limbs := Array U64 35#usize

/-- The limbs of a full product of two magnitudes. -/
abbrev WideLimbs := Array U64 70#usize

/-- The limb radix `2^64`. -/
abbrev radix : ℕ := 2 ^ 64

/-- The value of the first `n` limbs. -/
def value (xs : List U64) : ℕ → ℕ
  | 0 => 0
  | n + 1 => value xs n + xs[n]!.val * radix ^ n

/-- The magnitude of the limbs of a word. -/
def mag (a : Limbs) : ℕ := value a.val 35

theorem value_zero (xs : List U64) : value xs 0 = 0 := rfl

theorem value_succ (xs : List U64) (n : ℕ) :
    value xs (n + 1) = value xs n + xs[n]!.val * radix ^ n := rfl

theorem digit_lt (x : U64) : x.val < radix := x.hmax

theorem prefix_bound (xs : List U64) (n : ℕ) : value xs n < radix ^ n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    have digit := digit_lt xs[n]!
    rw [value_succ, pow_succ]
    have positive : 0 < radix ^ n := pow_pos (by norm_num) _
    nlinarith

theorem mag_lt (a : Limbs) : mag a < radix ^ 35 := prefix_bound a.val 35

theorem prefix_mono (xs : List U64) {m n : ℕ} (h : m ≤ n) : value xs m ≤ value xs n := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with lt | ge
    · rw [value_succ]
      exact (ih (by omega)).trans (Nat.le_add_right _ _)
    · rw [show m = n + 1 by omega]

/-- Prefix values depend only on the limbs read. -/
theorem value_agree (xs ys : List U64) (n : ℕ) (same : ∀ i < n, xs[i]! = ys[i]!) :
    value xs n = value ys n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [value_succ, value_succ, ih (fun i hi => same i (by omega)), same n (by omega)]

/-- Limbs at and above `n` do not change the value of the first `n`. -/
theorem value_set_above (xs : List U64) (i n : ℕ) (x : U64) (above : n ≤ i) :
    value (xs.set i x) n = value xs n := by
  apply value_agree
  intro j hj
  by_cases inside : j < xs.length
  · rw [getElem!_pos (xs.set i x) j (by simpa using inside), getElem!_pos xs j inside]
    exact List.getElem_set_ne (by omega) (by simpa using inside)
  · rw [getElem!_neg (xs.set i x) j (by simpa using inside), getElem!_neg xs j inside]

/-- Replacing one limb below `n` changes the value by the difference at its weight. -/
theorem value_set_balance (xs : List U64) (i n : ℕ) (x : U64) (inside : i < n)
    (length : n ≤ xs.length) :
    value (xs.set i x) n + xs[i]!.val * radix ^ i = value xs n + x.val * radix ^ i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases before : i < n
    · have hi := ih before (by omega)
      have unchanged : (xs.set i x)[n]! = xs[n]! := by
        rw [getElem!_pos (xs.set i x) n (by simp; omega), getElem!_pos xs n (by omega)]
        exact List.getElem_set_ne (by omega) (by simp; omega)
      rw [value_succ, value_succ, unchanged]
      omega
    · have eq : i = n := by omega
      subst i
      have digit : (xs.set n x)[n]! = x := by
        rw [getElem!_pos (xs.set n x) n (by simp; omega)]
        exact List.getElem_set_self _
      rw [value_succ, value_succ, value_set_above xs n n x le_rfl, digit]
      omega

/-- Writing the limb at the end of a prefix extends it. -/
theorem value_set_next (xs : List U64) (n : ℕ) (x : U64) (inside : n < xs.length) :
    value (xs.set n x) (n + 1) = value xs n + x.val * radix ^ n := by
  have digit : (xs.set n x)[n]! = x := by
    rw [getElem!_pos (xs.set n x) n (by simpa using inside)]
    exact List.getElem_set_self _
  rw [value_succ, value_set_above xs n n x le_rfl, digit]

/-- Zero limbs from `start` on leave the value of every longer prefix unchanged. -/
theorem value_of_zero_above (xs : List U64) {start n : ℕ} (order : start ≤ n)
    (zero : ∀ i, start ≤ i → i < n → xs[i]! = 0#u64) : value xs n = value xs start := by
  induction n with
  | zero => rw [Nat.le_zero.mp order]
  | succ n ih =>
    rcases Nat.lt_or_ge start (n + 1) with lt | ge
    · rw [value_succ, zero n (by omega) (by omega),
        ih (by omega) (fun i h1 h2 => zero i h1 (by omega))]
      simp
    · rw [show start = n + 1 by omega]

theorem value_eq_zero_iff (xs : List U64) (n : ℕ) :
    value xs n = 0 ↔ ∀ i < n, xs[i]! = 0#u64 := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value_succ, Nat.add_eq_zero_iff, ih]
    have nonzero : radix ^ n ≠ 0 := ne_of_gt (pow_pos (by norm_num) _)
    have digitZero : (xs[n]!).val = 0 ↔ xs[n]! = 0#u64 := by
      constructor <;> intro h <;> scalar_tac
    simp only [Nat.mul_eq_zero, nonzero, or_false, digitZero]
    constructor
    · rintro ⟨earlier, last⟩ i inside
      by_cases same : i = n
      · rw [same]; exact last
      · exact earlier i (by omega)
    · intro all
      exact ⟨fun i inside => all i (by omega), all n (by omega)⟩

/-- The value of a prefix splits at its last limb: remainder and quotient by `radix ^ n`. -/
theorem value_succ_mod (xs : List U64) (n : ℕ) :
    value xs (n + 1) % radix ^ n = value xs n := by
  rw [value_succ, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (prefix_bound xs n)]

theorem value_succ_div (xs : List U64) (n : ℕ) :
    value xs (n + 1) / radix ^ n = xs[n]!.val := by
  rw [value_succ, Nat.add_mul_div_right _ _ (pow_pos (by norm_num) _),
    Nat.div_eq_of_lt (prefix_bound xs n), zero_add]

/-- Positional values are injective on the limbs read. -/
theorem value_eq_iff (xs ys : List U64) (n : ℕ) :
    value xs n = value ys n ↔ ∀ i < n, xs[i]! = ys[i]! := by
  constructor
  · intro same
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      have low : value xs n = value ys n := by
        rw [← value_succ_mod xs n, ← value_succ_mod ys n, same]
      have top : xs[n]!.val = ys[n]!.val := by
        rw [← value_succ_div xs n, ← value_succ_div ys n, same]
      intro i hi
      rcases Nat.lt_or_ge i n with lt | ge
      · exact ih low i lt
      · rw [show i = n by omega]
        exact UScalar.eq_of_val_eq top
  · exact value_agree xs ys n

/-- A larger top differing limb gives a larger value. -/
theorem value_lt_of_top (xs ys : List U64) {j n : ℕ} (hj : j < n)
    (above : ∀ i, j < i → i < n → xs[i]! = ys[i]!) (less : xs[j]!.val < ys[j]!.val) :
    value xs n < value ys n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge j n with lt | ge
    · rw [value_succ, value_succ, above n lt (by omega)]
      have := ih lt (fun i h1 h2 => above i h1 (by omega))
      omega
    · have eq : j = n := by omega
      subst j
      rw [value_succ, value_succ]
      have xsSmall := prefix_bound xs n
      have power : 0 < radix ^ n := pow_pos (by norm_num) _
      have gap : (xs[n]!.val + 1) * radix ^ n ≤ ys[n]!.val * radix ^ n :=
        Nat.mul_le_mul_right _ less
      nlinarith

theorem mag_injective {a b : Limbs} (same : mag a = mag b) : a = b := by
  have all := (value_eq_iff a.val b.val 35).mp same
  apply Subtype.ext
  apply List.ext_getElem (by rw [a.length_eq, b.length_eq])
  intro i ha hb
  have hi : i < 35 := by rw [a.length_eq] at ha; exact ha
  have := all i hi
  rwa [getElem!_pos a.val i ha, getElem!_pos b.val i hb] at this

/-- The limb an array holds at an index below its length. -/
theorem read_limb {N : Usize} (a : Array U64 N) (i : Usize) (inside : i.val < N.val) :
    Array.index_usize a i = ok a.val[i.val]! := by
  have bound : i.val < a.val.length := by rw [a.length_eq]; exact inside
  obtain ⟨x, call, same⟩ := spec_imp_exists (Array.index_usize_spec a i bound)
  rw [call, same, getElem!_pos a.val i.val bound]

theorem write_limb {N : Usize} (a : Array U64 N) (i : Usize) (x : U64) (inside : i.val < N.val) :
    Array.update a i x = ok (a.set i x) := by
  obtain ⟨b, call, same⟩ := spec_imp_exists
    (Array.update_spec a i x (by rw [Array.length, a.length_eq]; exact inside))
  rw [call, same]

theorem limbs_repeat (N : Usize) (i : ℕ) : (Array.repeat N 0#u64).val[i]! = 0#u64 := by
  rw [Array.repeat_val]
  by_cases inside : i < N.val
  · rw [getElem!_pos _ i (by simpa using inside), List.getElem_replicate]
  · rw [getElem!_neg _ i (by simpa using inside)]
    rfl

theorem value_repeat (N : Usize) (n : ℕ) : value (Array.repeat N 0#u64).val n = 0 :=
  (value_eq_zero_iff _ n).mpr fun i _ => limbs_repeat N i

/-- The length scan: `n` limbs at most, zero limbs from `n` on, and a nonzero limb below `n`
unless `n = 0`. -/
def LengthMeaning (a : Limbs) (n : Usize) : Prop :=
  n.val ≤ 35 ∧ (∀ i, n.val ≤ i → i < 35 → a.val[i]! = 0#u64) ∧
    (0 < n.val → a.val[n.val - 1]! ≠ 0#u64)

theorem limbs_N : kernel.LIMBS = 35#usize := by
  unfold kernel.LIMBS
  rfl

theorem length_spec (a : Limbs) : kernel.length a ⦃ n => LengthMeaning a n ⦄ := by
  unfold kernel.length kernel.length_loop
  rw [limbs_N]
  apply loop.spec_decr_nat
    (measure := fun n : Usize => n.val)
    (inv := fun n : Usize => n.val ≤ 35 ∧ ∀ i, n.val ≤ i → i < 35 → a.val[i]! = 0#u64)
  · rintro n ⟨bounded, zero⟩
    simp only [kernel.length_loop.body]
    by_cases positive : n > 0#usize
    · rw [if_pos positive]
      have pos : 0 < n.val := by scalar_tac
      obtain ⟨previous, previousCall, previousVal⟩ := spec_imp_exists
        (Usize.sub_spec (x := n) (y := 1#usize) (by scalar_tac))
      have previousIs : previous.val + 1 = n.val := by scalar_tac
      simp only [previousCall, read_limb a previous (by scalar_tac), bind_tc_ok]
      by_cases vanishes : a.val[previous.val]! = 0#u64
      · simp only [vanishes, if_true, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro i hi hi'
        rcases Nat.lt_or_ge i n.val with lt | ge
        · rw [show i = previous.val by omega]; exact vanishes
        · exact zero i ge hi'
      · simp only [vanishes, if_false, spec_ok]
        refine ⟨bounded, zero, fun _ => ?_⟩
        rwa [show n.val - 1 = previous.val by omega]
    · rw [if_neg positive]
      simp only [spec_ok]
      have empty : n.val = 0 := by scalar_tac
      exact ⟨bounded, zero, fun h => absurd h (by omega)⟩
  · exact ⟨by simp, fun i h1 h2 => absurd h2 (by simp at h1; omega)⟩

theorem length_value {a : Limbs} {n : Usize} (meaning : LengthMeaning a n) :
    value a.val n.val = mag a :=
  (value_of_zero_above a.val meaning.1 meaning.2.1).symm

theorem length_zero_iff {a : Limbs} {n : Usize} (meaning : LengthMeaning a n) :
    n.val = 0 ↔ mag a = 0 := by
  constructor
  · intro zero
    rw [← length_value meaning, zero]
    rfl
  · intro zero
    by_contra nonzero
    apply meaning.2.2 (by omega)
    exact (value_eq_zero_iff a.val 35).mp zero _ (by have := meaning.1; omega)

/-- `magnitude_less` decides the order of magnitudes. -/
theorem magnitude_less_spec (a b : Limbs) :
    kernel.magnitude_less a b ⦃ r => r = decide (mag a < mag b) ⦄ := by
  unfold kernel.magnitude_less kernel.magnitude_less_loop
  rw [limbs_N]
  apply loop.spec_decr_nat
    (measure := fun index : Usize => index.val)
    (inv := fun index : Usize => index.val ≤ 35 ∧
      ∀ i, index.val ≤ i → i < 35 → a.val[i]! = b.val[i]!)
  · rintro index ⟨bounded, same⟩
    simp only [kernel.magnitude_less_loop.body]
    by_cases positive : index > 0#usize
    · rw [if_pos positive]
      obtain ⟨previous, previousCall, previousVal⟩ := spec_imp_exists
        (Usize.sub_spec (x := index) (y := 1#usize) (by scalar_tac))
      have previousIs : previous.val + 1 = index.val := by scalar_tac
      have inside : previous.val < 35 := by omega
      simp only [previousCall, read_limb a previous inside, read_limb b previous inside,
        bind_tc_ok]
      have above : ∀ i, previous.val < i → i < 35 → a.val[i]! = b.val[i]! :=
        fun i h1 h2 => same i (by omega) h2
      by_cases differ : a.val[previous.val]! != b.val[previous.val]!
      · simp only [differ, if_true, spec_ok]
        have ne : a.val[previous.val]!.val ≠ b.val[previous.val]!.val := by
          intro h
          exact (bne_iff_ne.mp differ) (UScalar.eq_of_val_eq h)
        apply decide_eq_decide.mpr
        rw [UScalar.lt_equiv]
        constructor
        · intro lt
          exact value_lt_of_top a.val b.val inside above lt
        · intro lt
          by_contra notLt
          have gt : b.val[previous.val]!.val < a.val[previous.val]!.val := by omega
          have more := value_lt_of_top b.val a.val inside
            (fun i h1 h2 => (above i h1 h2).symm) gt
          unfold mag at lt
          omega
      · simp only [differ, Bool.false_eq_true, if_false, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro i h1 h2
        rcases Nat.lt_or_ge i index.val with lt | ge
        · rw [show i = previous.val by omega]
          exact not_not.mp (mt bne_iff_ne.mpr differ)
        · exact same i ge h2
    · rw [if_neg positive]
      simp only [spec_ok]
      have empty : index.val = 0 := by scalar_tac
      have equal : a = b := mag_injective ((value_eq_iff a.val b.val 35).mpr
        fun i hi => same i (by omega) hi)
      simp [equal]
  · exact ⟨by simp, fun i h1 h2 => absurd h2 (by simp at h1; omega)⟩

/-- `magnitude_eq` decides equality of limbs. -/
theorem magnitude_eq_spec (a b : Limbs) :
    kernel.magnitude_eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold kernel.magnitude_eq kernel.magnitude_eq_loop
  apply loop.spec_decr_nat
    (measure := fun index : Usize => 35 - index.val)
    (inv := fun index : Usize => index.val ≤ 35 ∧ ∀ i < index.val, a.val[i]! = b.val[i]!)
  · rintro index ⟨bounded, same⟩
    simp only [kernel.magnitude_eq_loop.body, limbs_N]
    by_cases running : index < 35#usize
    · rw [if_pos running]
      have inside : index.val < 35 := by scalar_tac
      simp only [read_limb a index inside, read_limb b index inside, bind_tc_ok]
      by_cases differ : a.val[index.val]! != b.val[index.val]!
      · simp only [differ, if_true, spec_ok]
        have ne : a ≠ b := fun h => (bne_iff_ne.mp differ) (by rw [h])
        exact ⟨fun h => absurd h (by simp), fun h => absurd h ne⟩
      · obtain ⟨next, nextCall, _⟩ := spec_imp_exists
          (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have nextIs : next.val = index.val + 1 := by scalar_tac
        simp only [differ, Bool.false_eq_true, if_false, nextCall, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro i hi
        rcases Nat.lt_or_ge i index.val with lt | ge
        · exact same i lt
        · rw [show i = index.val by omega]
          exact not_not.mp (mt bne_iff_ne.mpr differ)
    · rw [if_neg running]
      simp only [spec_ok]
      have finished : index.val = 35 := by scalar_tac
      have equal : a = b := mag_injective ((value_eq_iff a.val b.val 35).mpr
        fun i hi => same i (by omega))
      simp only [true_iff]
      exact equal
  · exact ⟨by simp, fun i hi => absurd hi (by simp)⟩

end Navier.UnitSignCapture
