import Mathlib.Data.Rat.Floor
import Navier.FreeSurfaceResponseCurl.GraphFlux.Rounding

/-! Directed Q96 RMS words from exact graph powers, and outward expansion by
the rounded bound on the normalization remainder. -/

namespace Navier.FreeSurfaceResponseCurl.GraphStress.Rounding

set_option autoImplicit false
set_option warningAsError true

private theorem scale_power (a b d : ℤ) :
    (2 : ℝ) ^ 96 * ((((2 ^ 96 * a : ℤ) : ℝ) +
      ((2 ^ 96 * b : ℤ) : ℝ) * Real.sqrt 2) / (d : ℝ)) =
    (2 : ℝ) ^ 192 * (((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (d : ℝ)) := by
  push_cast
  rw [show (2 : ℝ) ^ 192 = 2 ^ 96 * 2 ^ 96 by rw [← pow_add]]
  ring

/-- A squared Q96 word has the Q192 scale. -/
def q192Lower (a b d : ℤ) : ℤ := GraphFlux.q96Lower (2 ^ 96 * a) (2 ^ 96 * b) d

def q192Upper (a b d : ℤ) : ℤ := GraphFlux.q96Upper (2 ^ 96 * a) (2 ^ 96 * b) d

theorem q192Lower_eq_floor (a b d : ℤ) (hd : 0 < d) :
    q192Lower a b d = ⌊(2 : ℝ) ^ 192 * (((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (d : ℝ))⌋ := by
  rw [q192Lower, GraphFlux.q96Lower_eq_floor _ _ _ hd, scale_power]

theorem q192Upper_eq_ceil (a b d : ℤ) (hd : 0 < d) :
    q192Upper a b d = ⌈(2 : ℝ) ^ 192 * (((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (d : ℝ))⌉ := by
  rw [q192Upper, GraphFlux.q96Upper_eq_ceil _ _ _ hd, scale_power]

def rmsLowerWord (floorPowerWord : ℤ) : ℤ := Nat.sqrt floorPowerWord.toNat

def rmsUpperWord (floorPowerWord ceilPowerWord : ℤ) : ℤ :=
  let lower := rmsLowerWord floorPowerWord
  if lower ^ 2 = ceilPowerWord then lower else lower + 1

private theorem lower_square_bounds (x : ℝ) (hx : 0 ≤ x) :
    ((rmsLowerWord ⌊x⌋ : ℤ) : ℝ) ^ 2 ≤ x ∧ x < (((rmsLowerWord ⌊x⌋ : ℤ) : ℝ) + 1) ^ 2 := by
  have floor_nat : (⌊x⌋.toNat : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx)
  have low : rmsLowerWord ⌊x⌋ ^ 2 ≤ ⌊x⌋ := calc
    _ ≤ (⌊x⌋.toNat : ℤ) := by
      unfold rmsLowerWord
      exact_mod_cast Nat.sqrt_le' ⌊x⌋.toNat
    _ = _ := floor_nat
  have high : ⌊x⌋ < (rmsLowerWord ⌊x⌋ + 1) ^ 2 := calc
    _ = (⌊x⌋.toNat : ℤ) := floor_nat.symm
    _ < _ := by
      unfold rmsLowerWord
      have bound := Nat.lt_succ_sqrt' ⌊x⌋.toNat
      rw [Nat.succ_eq_add_one] at bound
      exact_mod_cast bound
  exact ⟨by exact_mod_cast Int.le_floor.mp low, by exact_mod_cast Int.floor_lt.mp high⟩

/-- Root rounding uses the ceiling power word to detect exact squares. -/
theorem rmsWords_eq_floor_ceil (x : ℝ) (hx : 0 ≤ x) :
    rmsLowerWord ⌊x⌋ = ⌊Real.sqrt x⌋ ∧ rmsUpperWord ⌊x⌋ ⌈x⌉ = ⌈Real.sqrt x⌉ := by
  obtain ⟨square_low, square_high⟩ := lower_square_bounds x hx
  have nonnegative : (0 : ℝ) ≤ (rmsLowerWord ⌊x⌋ : ℝ) := by
    unfold rmsLowerWord
    positivity
  have lower : (rmsLowerWord ⌊x⌋ : ℝ) ≤ Real.sqrt x :=
    (sq_le_sq₀ nonnegative (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt hx])
  have upper : Real.sqrt x < (rmsLowerWord ⌊x⌋ : ℝ) + 1 :=
    (sq_lt_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp (by rwa [Real.sq_sqrt hx])
  constructor
  · exact (Int.floor_eq_iff.mpr ⟨lower, upper⟩).symm
  · by_cases exact_square : rmsLowerWord ⌊x⌋ ^ 2 = ⌈x⌉
    · have x_eq : x = (rmsLowerWord ⌊x⌋ : ℝ) ^ 2 := le_antisymm
        (by have bound := Int.le_ceil x; rw [← exact_square, Int.cast_pow] at bound; exact bound)
        square_low
      have root_eq : Real.sqrt x = (rmsLowerWord ⌊x⌋ : ℝ) := calc
        Real.sqrt x = Real.sqrt ((rmsLowerWord ⌊x⌋ : ℝ) ^ 2) := congrArg Real.sqrt x_eq
        _ = _ := Real.sqrt_sq nonnegative
      simp [rmsUpperWord, exact_square, root_eq]
    · have strict_lower : (rmsLowerWord ⌊x⌋ : ℝ) < Real.sqrt x := by
        apply lt_of_le_of_ne lower
        intro eq
        apply exact_square
        have x_eq : x = (rmsLowerWord ⌊x⌋ : ℝ) ^ 2 := by rw [eq, Real.sq_sqrt hx]
        conv_rhs => rw [x_eq, ← Int.cast_pow, Int.ceil_intCast]
      simp only [rmsUpperWord, if_neg exact_square, eq_comm (a := rmsLowerWord ⌊x⌋ + 1)]
      apply Int.ceil_eq_iff.mpr
      push_cast
      exact ⟨by linarith, upper.le⟩

def rmsLower (a b d : ℤ) : ℤ := rmsLowerWord (q192Lower a b d)

def rmsUpper (a b d : ℤ) : ℤ := rmsUpperWord (q192Lower a b d) (q192Upper a b d)

theorem rms_words_eq_of_ratio (a b d a' b' d' : ℤ) (hd : 0 < d) (hd' : 0 < d')
    (h : ((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (d : ℝ) =
      ((a' : ℝ) + (b' : ℝ) * Real.sqrt 2) / (d' : ℝ)) :
    (rmsLower a b d, rmsUpper a b d) = (rmsLower a' b' d', rmsUpper a' b' d') := by
  simp only [rmsLower, rmsUpper, q192Lower_eq_floor _ _ _ hd, q192Upper_eq_ceil _ _ _ hd,
    q192Lower_eq_floor _ _ _ hd', q192Upper_eq_ceil _ _ _ hd', h]

theorem rms_encloses (a b d : ℤ) (hd : 0 < d)
    (hn : 0 ≤ ((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (d : ℝ)) :
    (rmsLower a b d : ℝ) / 2 ^ 96 ≤ Real.sqrt (((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (d : ℝ)) ∧
    Real.sqrt (((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (d : ℝ)) ≤ (rmsUpper a b d : ℝ) / 2 ^ 96 := by
  let power := ((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (d : ℝ)
  have root_scale : Real.sqrt (2 ^ 192 * power) = 2 ^ 96 * Real.sqrt power := by
    rw [show (2 : ℝ) ^ 192 = (2 ^ 96) ^ 2 by rw [← pow_mul],
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  obtain ⟨lower, upper⟩ := rmsWords_eq_floor_ceil (2 ^ 192 * power) (mul_nonneg (by positivity) hn)
  change (rmsLower a b d : ℝ) / 2 ^ 96 ≤ Real.sqrt power ∧
    Real.sqrt power ≤ (rmsUpper a b d : ℝ) / 2 ^ 96
  constructor
  · rw [div_le_iff₀ (by positivity), rmsLower, q192Lower_eq_floor _ _ _ hd, lower, root_scale, mul_comm]
    exact Int.floor_le _
  · rw [le_div_iff₀ (by positivity), rmsUpper, q192Lower_eq_floor _ _ _ hd,
      q192Upper_eq_ceil _ _ _ hd, upper, root_scale, mul_comm]
    exact Int.le_ceil _

def remainderWord (scaledUpper : ℚ) : ℤ := ⌈scaledUpper⌉

theorem remainderWord_encloses (errorPa : ℝ) (scaledUpper : ℚ)
    (h : (2 : ℝ) ^ 96 * errorPa ≤ (scaledUpper : ℝ)) :
    errorPa ≤ (remainderWord scaledUpper : ℝ) / 2 ^ 96 := by
  rw [le_div_iff₀ (by positivity), mul_comm, remainderWord, ← Rat.ceil_cast (α := ℝ)]
  exact h.trans (Int.le_ceil _)

def expandLower (proxy error : ℤ) : ℤ := max 0 (proxy - error)

def expandUpper (proxy error : ℤ) : ℤ := proxy + error

theorem expanded_encloses (proxyLower proxyUpper error : ℤ) (proxy actual : ℝ)
    (hactual : 0 ≤ actual)
    (hproxy : (proxyLower : ℝ) / 2 ^ 96 ≤ proxy ∧ proxy ≤ (proxyUpper : ℝ) / 2 ^ 96)
    (herror : |actual - proxy| ≤ (error : ℝ) / 2 ^ 96) :
    (expandLower proxyLower error : ℝ) / 2 ^ 96 ≤ actual ∧
    actual ≤ (expandUpper proxyUpper error : ℝ) / 2 ^ 96 := by
  rw [abs_le] at herror
  constructor
  · rw [expandLower, Int.cast_max, Int.cast_zero, ← max_div_div_right (by positivity), zero_div]
    apply max_le hactual
    rw [Int.cast_sub, sub_div]
    linarith [hproxy.1, herror.1]
  · rw [expandUpper, Int.cast_add, add_div]
    linarith [hproxy.2, herror.2]

private theorem lower_word_nine : rmsLowerWord 9 = 3 := by
  change (Nat.sqrt 9 : ℤ) = 3
  norm_num

theorem rms_exact_square_control : (rmsLowerWord 9, rmsUpperWord 9 9) = (3, 3) := by
  norm_num [lower_word_nine, rmsUpperWord]

private theorem scale_div_cancel (x : ℝ) (n : ℕ) :
    (2 : ℝ) ^ n * (x / (((2 : ℤ) ^ n : ℤ) : ℝ)) = x := by
  push_cast
  field_simp

/-- A positive remainder may have a zero lower power word after cancellation. -/
theorem rms_positive_radical_control :
    (rmsLower 19601 (-13860) (2 ^ 192), rmsUpper 19601 (-13860) (2 ^ 192)) = (0, 1) := by
  have h192 : (0 : ℤ) < 2 ^ 192 := by positivity
  have h96 : (0 : ℤ) < 2 ^ 96 := by positivity
  have words : (q192Lower 19601 (-13860) (2 ^ 192), q192Upper 19601 (-13860) (2 ^ 192)) =
      (GraphFlux.q96Lower 19601 (-13860) (2 ^ 96), GraphFlux.q96Upper 19601 (-13860) (2 ^ 96)) := by
    simp only [q192Lower_eq_floor _ _ _ h192, q192Upper_eq_ceil _ _ _ h192,
      GraphFlux.q96Lower_eq_floor _ _ _ h96, GraphFlux.q96Upper_eq_ceil _ _ _ h96, scale_div_cancel]
  have result := words.trans GraphFlux.q96_near_cancellation_control
  have lower := congrArg Prod.fst result
  have upper := congrArg Prod.snd result
  change q192Lower 19601 (-13860) (2 ^ 192) = 0 at lower
  change q192Upper 19601 (-13860) (2 ^ 192) = 1 at upper
  rw [rmsLower, rmsUpper, lower, upper]
  decide

theorem rms_above_square_control : (rmsLowerWord 9, rmsUpperWord 9 10) = (3, 4) := by
  norm_num [lower_word_nine, rmsUpperWord]

end Navier.FreeSurfaceResponseCurl.GraphStress.Rounding
