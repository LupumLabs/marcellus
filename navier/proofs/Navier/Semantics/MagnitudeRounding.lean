import Navier.Semantics.BinaryEncoding

/-! Scale selection for exact magnitudes in binary64-product units. -/

namespace Navier.Semantics.MagnitudeRounding

open BinaryEncoding NearestRounding

def minimumShift : Format → Nat
  | .binary32 => 1999
  | .binary64 => 1074

def normalFloor (format : Format) : Nat := minimumShift format + format.fractionBits

def scale (format : Format) (highest : Nat) : Nat := highest - normalFloor format

def denominator (format : Format) (highest : Nat) : Nat := 2 ^ (minimumShift format + scale format highest)

def Magnitude (number highest : Nat) : Prop :=
  (number = 0 ∧ highest = 0) ∨ (2 ^ highest ≤ number ∧ number < 2 ^ (highest + 1))

def Rounded (format : Format) (negative : Bool) (number word : Nat) : Prop :=
  ∃ highest, Magnitude number highest ∧
    if highest > normalFloor format + format.maxScale then
      word = bits format negative format.maxScale (2 * format.hidden)
    else ∃ index, NearestEven number (denominator format highest) index ∧
      word = bits format negative (scale format highest) index

theorem magnitude_unique {number left right : Nat}
    (a : Magnitude number left) (b : Magnitude number right) : left = right := by
  rcases a with ⟨zero, top⟩ | ⟨lower, upper⟩
  · rcases b with ⟨_, other⟩ | ⟨positive, _⟩
    · omega
    · have power_positive := Nat.two_pow_pos right
      omega
  · rcases b with ⟨zero, _⟩ | ⟨other_lower, other_upper⟩
    · have power_positive := Nat.two_pow_pos left
      omega
    · by_contra different
      rcases lt_or_gt_of_ne different with before | after
      · have ordered := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show left + 1 ≤ right by omega)
        omega
      · have ordered := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show right + 1 ≤ left by omega)
        omega

theorem rounded_unique {format : Format} {negative : Bool} {number left right : Nat}
    (a : Rounded format negative number left) (b : Rounded format negative number right) :
    left = right := by
  obtain ⟨first, first_magnitude, a⟩ := a
  obtain ⟨second, second_magnitude, b⟩ := b
  have same := magnitude_unique first_magnitude second_magnitude
  subst second
  split_ifs at a b
  · exact a.trans b.symm
  · obtain ⟨left_index, left_nearest, left_word⟩ := a
    obtain ⟨right_index, right_nearest, right_word⟩ := b
    have same_index := unique (Nat.two_pow_pos _) left_nearest right_nearest
    exact left_word.trans ((congrArg (bits format negative (scale format first)) same_index).trans right_word.symm)

private theorem binade_power (format : Format) (highest : Nat) :
    format.hidden * denominator format highest =
      2 ^ (normalFloor format + scale format highest) := by
  simp only [Format.hidden, denominator, normalFloor, ← pow_add]
  congr 1
  omega

theorem selected_bounds {format : Format} {number highest : Nat}
    (magnitude : Magnitude number highest)
    (within : highest ≤ normalFloor format + format.maxScale) :
    scale format highest ≤ format.maxScale ∧
      number < 2 * format.hidden * denominator format highest ∧
      (scale format highest = 0 ∨ format.hidden * denominator format highest ≤ number) := by
  have scale_bound : scale format highest ≤ format.maxScale := by unfold scale; omega
  have exponent : normalFloor format + scale format highest = max (normalFloor format) highest := by
    unfold scale
    omega
  have upper_power : 2 * format.hidden * denominator format highest =
      2 ^ (max (normalFloor format) highest + 1) := by
    rw [Nat.mul_assoc, binade_power, exponent, pow_succ]
    ring
  refine ⟨scale_bound, ?_, ?_⟩
  · rw [upper_power]
    rcases magnitude with ⟨zero, _⟩ | ⟨_, upper⟩
    · rw [zero]; exact Nat.two_pow_pos _
    · exact lt_of_lt_of_le upper (Nat.pow_le_pow_right (by decide) (by omega))
  · by_cases zero : scale format highest = 0
    · exact Or.inl zero
    · right
      have above : normalFloor format ≤ highest := by unfold scale at zero; omega
      rw [binade_power, exponent, max_eq_right above]
      rcases magnitude with ⟨empty, top⟩ | bounds
      · have impossible : scale format highest = 0 := by simp [scale, top]
        exact False.elim (zero impossible)
      · exact bounds.1

private theorem rounded_bracket {n d k : Nat} (positive : 0 < d) (rounded : NearestEven n d k) :
    n / d ≤ k ∧ k ≤ n / d + 1 := by
  have equation : n = n / d * d + n % d := by simpa only [Nat.mul_comm] using (Nat.div_add_mod n d).symm
  have expected := quotient_spec equation (Nat.mod_lt n positive)
  have same := unique positive rounded expected
  rw [same, quotient]
  split_ifs <;> omega

theorem rounded_valid {format : Format} {number highest index : Nat}
    (magnitude : Magnitude number highest)
    (within : highest ≤ normalFloor format + format.maxScale)
    (rounded : NearestEven number (denominator format highest) index) :
    Valid format (scale format highest) index := by
  obtain ⟨bounded, upper, lower⟩ := selected_bounds magnitude within
  have positive : 0 < denominator format highest := Nat.two_pow_pos _
  obtain ⟨floor_lower, floor_upper⟩ := rounded_bracket positive rounded
  have upper_index : number / denominator format highest < 2 * format.hidden :=
    (Nat.div_lt_iff_lt_mul positive).mpr upper
  refine ⟨bounded, by omega, ?_⟩
  rcases lower with zero | lower
  · exact Or.inl zero
  · right
    have lower_index : format.hidden ≤ number / denominator format highest :=
      (Nat.le_div_iff_mul_le positive).mpr lower
    omega

theorem beyond_range {format : Format} {number highest : Nat}
    (magnitude : Magnitude number highest)
    (outside : normalFloor format + format.maxScale < highest) :
    2 * format.hidden * 2 ^ (minimumShift format + format.maxScale) ≤ number := by
  rcases magnitude with ⟨_, zero⟩ | ⟨lower, _⟩
  · omega
  · have power : 2 * format.hidden * 2 ^ (minimumShift format + format.maxScale) =
        2 ^ (normalFloor format + format.maxScale + 1) := by
      simp only [Format.hidden, normalFloor, ← pow_add, ← pow_succ']
      congr 1
      omega
    rw [power]
    exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) lower

theorem selected_nearest {format : Format} {number highest index : Nat}
    (magnitude : Magnitude number highest)
    (within : highest ≤ normalFloor format + format.maxScale)
    (rounded : NearestEven number (denominator format highest) index)
    (other_scale other_index : Nat) (other_valid : Valid format other_scale other_index) :
    Nat.dist number (index * denominator format highest) ≤
      Nat.dist number (other_index * 2 ^ (minimumShift format + other_scale)) := by
  by_cases coarser : scale format highest ≤ other_scale
  · have point : (other_index * 2 ^ (other_scale - scale format highest)) * denominator format highest =
        other_index * 2 ^ (minimumShift format + other_scale) := by
      simp only [denominator, Nat.mul_assoc, ← pow_add]
      congr 2
      omega
    rw [← point]
    exact nearest rounded _
  · obtain ⟨_, _, lower⟩ := selected_bounds magnitude within
    have normal : format.hidden * denominator format highest ≤ number := by
      rcases lower with zero | lower
      · omega
      · exact lower
    have adjacent : other_scale + 1 ≤ scale format highest := by omega
    have power_bound := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      (show minimumShift format + other_scale + 1 ≤ minimumShift format + scale format highest by omega)
    have smaller : other_index * 2 ^ (minimumShift format + other_scale) ≤
        format.hidden * denominator format highest := by
      have index_bound := Nat.mul_le_mul_right (2 ^ (minimumShift format + other_scale)) other_valid.2.1
      have weighted := Nat.mul_le_mul_left format.hidden power_bound
      rw [pow_succ] at weighted
      unfold denominator
      nlinarith
    have closer : Nat.dist number (format.hidden * denominator format highest) ≤
        Nat.dist number (other_index * 2 ^ (minimumShift format + other_scale)) := by
      unfold Nat.dist
      omega
    exact le_trans (nearest rounded format.hidden) closer

private theorem carry_iff {number divisor hidden index : Nat} (positive : 0 < divisor)
    (upper : number < 2 * hidden * divisor) (rounded : NearestEven number divisor index) :
    index = 2 * hidden ↔ 4 * hidden * divisor ≤ 2 * number + divisor := by
  have distance : Nat.dist number (2 * hidden * divisor) = 2 * hidden * divisor - number :=
    Nat.dist_eq_sub_of_le (Nat.le_of_lt upper)
  have difference := Nat.sub_add_cancel (Nat.le_of_lt upper)
  constructor
  · intro same
    have bound := rounded.1
    rw [same, distance] at bound
    nlinarith
  · intro threshold
    apply unique positive rounded
    refine ⟨?_, fun _ => by omega⟩
    rw [distance]
    nlinarith

def OverflowMagnitude (format : Format) (number : Nat) : Prop :=
  4 * format.hidden * 2 ^ (minimumShift format + format.maxScale) ≤
    2 * number + 2 ^ (minimumShift format + format.maxScale)

theorem rounded_overflow_iff {format : Format} {negative : Bool} {number word : Nat}
    (rounded : Rounded format negative number word) :
    word % format.signBit = format.infinity ↔ OverflowMagnitude format number := by
  obtain ⟨highest, magnitude, result⟩ := rounded
  split_ifs at result with outside
  · have valid : Valid format format.maxScale (2 * format.hidden) :=
      ⟨Nat.le_refl _, Nat.le_refl _, Or.inr (by omega)⟩
    rw [result, bits_magnitude negative valid, overflow_iff valid]
    have large := beyond_range magnitude outside
    simp only [true_and, true_iff]
    unfold OverflowMagnitude
    calc
      4 * format.hidden * 2 ^ (minimumShift format + format.maxScale) =
          2 * (2 * format.hidden * 2 ^ (minimumShift format + format.maxScale)) := by ring
      _ ≤ 2 * number := Nat.mul_le_mul_left 2 large
      _ ≤ 2 * number + 2 ^ (minimumShift format + format.maxScale) := Nat.le_add_right _ _
  · obtain ⟨index, nearest, word_eq⟩ := result
    have within : highest ≤ normalFloor format + format.maxScale := by omega
    have valid := rounded_valid magnitude within nearest
    obtain ⟨scale_bound, upper, _⟩ := selected_bounds magnitude within
    rw [word_eq, bits_magnitude negative valid, overflow_iff valid]
    have positive : 0 < denominator format highest := Nat.two_pow_pos _
    constructor
    · rintro ⟨last, carry⟩
      have threshold := (carry_iff positive upper nearest).mp carry
      simpa only [OverflowMagnitude, denominator, last] using threshold
    · intro threshold
      have last : scale format highest = format.maxScale := by
        by_contra different
        have below : scale format highest + 1 ≤ format.maxScale := by omega
        have spaced := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
          (show minimumShift format + scale format highest + 1 ≤ minimumShift format + format.maxScale by omega)
        rw [pow_succ] at spaced
        have weighted := Nat.mul_le_mul_left format.hidden spaced
        have hidden_positive : 0 < format.hidden := Nat.two_pow_pos _
        have maximum_positive : 0 < 2 ^ (minimumShift format + format.maxScale) := Nat.two_pow_pos _
        unfold denominator at upper
        unfold OverflowMagnitude at threshold
        nlinarith
      refine ⟨last, (carry_iff positive upper nearest).mpr ?_⟩
      simpa only [OverflowMagnitude, denominator, last] using threshold

theorem rounded_range {format : Format} {negative : Bool} {number word : Nat}
    (rounded : Rounded format negative number word) : word % format.signBit ≤ format.infinity := by
  obtain ⟨highest, magnitude, result⟩ := rounded
  split_ifs at result with outside
  · have valid : Valid format format.maxScale (2 * format.hidden) :=
      ⟨Nat.le_refl _, Nat.le_refl _, Or.inr (by omega)⟩
    rw [result, bits_magnitude negative valid]
    exact magnitude_bound valid
  · obtain ⟨index, nearest, word_eq⟩ := result
    have valid := rounded_valid magnitude (by omega) nearest
    rw [word_eq, bits_magnitude negative valid]
    exact magnitude_bound valid

theorem finite_nearest {format : Format} {negative : Bool} {number word output : Nat}
    (rounded : Rounded format negative number word)
    (finite : decode format (word % format.signBit) = some output)
    (other_scale other_index other_output : Nat)
    (other_valid : Valid format other_scale other_index)
    (other_finite : decode format (magnitudeBits format other_scale other_index) = some other_output) :
    Nat.dist number (output * 2 ^ minimumShift format) ≤
      Nat.dist number (other_output * 2 ^ minimumShift format) := by
  obtain ⟨highest, magnitude, result⟩ := rounded
  split_ifs at result with outside
  · have valid : Valid format format.maxScale (2 * format.hidden) :=
      ⟨Nat.le_refl _, Nat.le_refl _, Or.inr (by omega)⟩
    rw [result, bits_magnitude negative valid, encode_decode valid] at finite
    simp at finite
  · obtain ⟨index, nearest, word_eq⟩ := result
    have within : highest ≤ normalFloor format + format.maxScale := by omega
    have valid := rounded_valid magnitude within nearest
    rw [word_eq, bits_magnitude negative valid, encode_decode valid] at finite
    split_ifs at finite with overflow
    have exact_output := Option.some.inj finite
    rw [encode_decode other_valid] at other_finite
    split_ifs at other_finite with other_overflow
    have exact_other := Option.some.inj other_finite
    have selection := selected_nearest magnitude within nearest other_scale other_index other_valid
    rw [← exact_output, ← exact_other]
    simpa only [denominator, pow_add, Nat.mul_assoc, Nat.mul_comm (2 ^ minimumShift format)] using selection

theorem finite_nearest_word {format : Format} {negative : Bool} {number word output other other_output : Nat}
    (rounded : Rounded format negative number word)
    (finite : decode format (word % format.signBit) = some output)
    (other_finite : decode format other = some other_output) :
    Nat.dist number (output * 2 ^ minimumShift format) ≤
      Nat.dist number (other_output * 2 ^ minimumShift format) := by
  obtain ⟨other_scale, other_index, valid, raw, _⟩ := decode_point other_finite
  rw [raw] at other_finite
  exact finite_nearest rounded finite other_scale other_index other_output valid other_finite

end Navier.Semantics.MagnitudeRounding

/-- info: 'Navier.Semantics.MagnitudeRounding.magnitude_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MagnitudeRounding.magnitude_unique

/-- info: 'Navier.Semantics.MagnitudeRounding.rounded_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MagnitudeRounding.rounded_unique

/-- info: 'Navier.Semantics.MagnitudeRounding.selected_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MagnitudeRounding.selected_bounds

/-- info: 'Navier.Semantics.MagnitudeRounding.rounded_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MagnitudeRounding.rounded_valid

/-- info: 'Navier.Semantics.MagnitudeRounding.beyond_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MagnitudeRounding.beyond_range

/-- info: 'Navier.Semantics.MagnitudeRounding.selected_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MagnitudeRounding.selected_nearest

/-- info: 'Navier.Semantics.MagnitudeRounding.rounded_overflow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MagnitudeRounding.rounded_overflow_iff

/-- info: 'Navier.Semantics.MagnitudeRounding.rounded_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MagnitudeRounding.rounded_range

/-- info: 'Navier.Semantics.MagnitudeRounding.finite_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MagnitudeRounding.finite_nearest

/-- info: 'Navier.Semantics.MagnitudeRounding.finite_nearest_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MagnitudeRounding.finite_nearest_word
