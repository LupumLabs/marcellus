import Navier.HangingFaceFlux.WordLattice.Optimum

/-! W5, in the `ℤ` and `ℚ` models of the relative test. Definitions:
`FloorPasses`, `AllowancePasses`, `RationalPasses`, `roundAmplitude`; neither test is in the
kernel. Proved: `pairing_shift`, `pairing_of_admitted_rat`, `int_dual_nonpos`, `rat_dual_le`,
`rat_dual_peak`, `int_dual_gap`, `int_dual_gap_sharp`, `floorPasses_iff`,
`roundAmplitude_word_iff`, `pairing_bound`, `floor_test_fits`; without word bounds
`floorPasses_of_rational`, `allowancePasses_of_rational`; with word bounds
`wordOptimum_floorPasses`, `wordOptimum_allowancePasses`. Witnesses in `Controls`:
`no_uniform_factor`, `quant_witness`, `blind_witness`, `saturation_control`,
`amplitude_range_control`. -/

namespace Navier.HangingFaceFlux.WordLattice

variable {α : Type*} [CommRing α]

theorem pairing_shift (q c : Patch α) (k : α) : pairing q (shift c k) = pairing q c := by
  simp only [pairing, shift]
  ring

/-- Arithmetic only. For `|P| ≤ 12` no integer amplitude gives a positive dual numerator. -/
theorem int_dual_nonpos {P : ℤ} (hP : |P| ≤ 12) (a : ℤ) : a * P - 12 * a * a ≤ 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hP
  rcases lt_trichotomy a 0 with h | h | h
  · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ -a) (by linarith : (0 : ℤ) ≤ P - 12 * a)]
  · simp [h]
  · nlinarith [mul_nonneg h.le (by linarith : (0 : ℤ) ≤ 12 * a - P)]

/-- Arithmetic only. Over rational amplitudes the dual numerator is at most `P² / 48`. -/
theorem rat_dual_le (P t : ℚ) : t * P - 12 * t * t ≤ P ^ 2 / 48 := by
  nlinarith [sq_nonneg (24 * t - P)]

theorem rat_dual_peak (P : ℚ) : P / 24 * P - 12 * (P / 24) * (P / 24) = P ^ 2 / 48 := by
  ring

/-- Nearest integer to `P / 24`, ties upward. -/
def roundAmplitude (P : ℤ) : ℤ := (P + 12) / 24

/-- Arithmetic only. The rounded amplitude is within `3` of the rational peak:
`P² ≤ 48 (â P - 12 â²) + 144`. -/
theorem int_dual_gap (P : ℤ) :
    P ^ 2 ≤ 48 * (roundAmplitude P * P - 12 * roundAmplitude P * roundAmplitude P) + 144 := by
  have h : -11 ≤ 24 * roundAmplitude P - P ∧ 24 * roundAmplitude P - P ≤ 12 := by
    unfold roundAmplitude
    omega
  nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 12 - (24 * roundAmplitude P - P))
    (by linarith : (0 : ℤ) ≤ 12 + (24 * roundAmplitude P - P))]

/-- The amplitude gap `3` is attained at `P = 12`: the peak is `3`, every integer amplitude
gives at most `0`. -/
theorem int_dual_gap_sharp (a : ℤ) : a * 12 - 12 * a * a ≤ 0 ∧ (12 : ℚ) ^ 2 / 48 = 3 :=
  ⟨int_dual_nonpos (by norm_num) a, by norm_num⟩

/-- The floor test: `48 · 256² · mismatch ≤ factor² · P² + 96 · 256²` with
`P = pairing q c`. Integer arithmetic only. -/
def FloorPasses (q c : Patch ℤ) (factor : ℤ) : Prop :=
  48 * (256 * 256) * mismatch q c ≤ factor * factor * (pairing q c * pairing q c) +
    96 * (256 * 256)

/-- The allowance test:
`mismatch · 256² ≤ factor² · max 0 (dual q c amplitude) + 3 · factor² + 2 · 256²`. Integer
arithmetic only. -/
def AllowancePasses (q c : Patch ℤ) (factor amplitude : ℤ) : Prop :=
  mismatch q c * (256 * 256) ≤
    factor * factor * max 0 (dual q c amplitude) + 3 * factor * factor + 2 * (256 * 256)

/-- The rational test: `48 · 256² · mismatch ≤ factor² · P²` with
`P = pairing q.cast c`, over `ℚ`. -/
def RationalPasses (q : Patch ℤ) (c : Patch ℚ) (factor : ℤ) : Prop :=
  48 * (256 * 256) * mismatch q.cast c ≤ (factor : ℚ) * factor * (pairing q.cast c) ^ 2

instance (q c : Patch ℤ) (factor : ℤ) : Decidable (FloorPasses q c factor) := by
  unfold FloorPasses; infer_instance

instance (q c : Patch ℤ) (factor amplitude : ℤ) :
    Decidable (AllowancePasses q c factor amplitude) := by
  unfold AllowancePasses; infer_instance

/-- `FloorPasses q c F` iff the mismatch is at most
`(F / 256)² · (P² / 48) + 2`. -/
theorem floorPasses_iff (q c : Patch ℤ) (F : ℤ) :
    FloorPasses q c F ↔ ((mismatch q c : ℤ) : ℚ) ≤
      ((F : ℚ) / 256) ^ 2 * (((pairing q c : ℤ) : ℚ) ^ 2 / 48) + 2 := by
  unfold FloorPasses
  have e : ((F : ℚ) / 256) ^ 2 * (((pairing q c : ℤ) : ℚ) ^ 2 / 48) =
      ((F : ℚ) * F * (((pairing q c : ℤ) : ℚ) * ((pairing q c : ℤ) : ℚ))) / 3145728 := by ring
  rw [e]
  constructor
  · intro h
    have h' : ((48 * (256 * 256) * mismatch q c : ℤ) : ℚ) ≤
        ((F * F * (pairing q c * pairing q c) + 96 * (256 * 256) : ℤ) : ℚ) := by exact_mod_cast h
    push_cast at h'
    linarith
  · intro h
    have h' : ((48 * (256 * 256) * mismatch q c : ℤ) : ℚ) ≤
        ((F * F * (pairing q c * pairing q c) + 96 * (256 * 256) : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h'

variable {d : Data} {q c₀ : Patch ℤ}

/-- For an admitted integer `c₀`, every admitted rational candidate
has the pairing of `c₀`. -/
theorem pairing_of_admitted_rat (h₀ : Admitted d c₀) {c : Patch ℚ} (h : Admitted d c) :
    pairing q.cast c = ((pairing q c₀ : ℤ) : ℚ) := by
  rw [eq_shift_of_admitted_rat (admitted_cast h₀) h, pairing_shift, pairing_cast]

private theorem floor_of_bound {M P F : ℤ} {m : ℚ} (hb : (M : ℚ) ≤ m + 2)
    (hr : 48 * (256 * 256) * m ≤ (F : ℚ) * F * (P : ℚ) ^ 2) :
    48 * (256 * 256) * M ≤ F * F * (P * P) + 96 * (256 * 256) := by
  have goal : ((48 * (256 * 256) * M : ℤ) : ℚ) ≤ ((F * F * (P * P) + 96 * (256 * 256) : ℤ) : ℚ) :=
    by push_cast; nlinarith
  exact_mod_cast goal

private theorem allowance_of_floor {M P F : ℤ}
    (fp : 48 * (256 * 256) * M ≤ F * F * (P * P) + 96 * (256 * 256)) :
    M * (256 * 256) ≤ F * F * max 0 (roundAmplitude P * P - 12 * roundAmplitude P *
      roundAmplitude P) + 3 * F * F + 2 * (256 * 256) := by
  set a := roundAmplitude P
  have g := int_dual_gap P
  have hF : 0 ≤ F * F := mul_self_nonneg F
  have hmax : a * P - 12 * a * a ≤ max 0 (a * P - 12 * a * a) := le_max_right _ _
  have m1 : F * F * P ^ 2 ≤ F * F * (48 * (a * P - 12 * a * a) + 144) :=
    mul_le_mul_of_nonneg_left g hF
  have m2 : F * F * (a * P - 12 * a * a) ≤ F * F * max 0 (a * P - 12 * a * a) :=
    mul_le_mul_of_nonneg_left hmax hF
  nlinarith

/-- W5, the floor test, without word bounds. Given an admitted integer
candidate `c₀`, if some admitted rational candidate passes the rational test with factor `F`,
`latticeOptimum q c₀` passes `FloorPasses` with factor `F`. `latticeOptimum` can leave the word
box (`saturation_control`); for word candidates see `wordOptimum_floorPasses`. -/
theorem floorPasses_of_rational (h₀ : Admitted d c₀) {c : Patch ℚ} (h : Admitted d c) {F : ℤ}
    (hr : RationalPasses q c F) : FloorPasses q (latticeOptimum q c₀) F := by
  unfold RationalPasses at hr
  rw [pairing_of_admitted_rat h₀ h] at hr
  unfold FloorPasses
  rw [show pairing q (latticeOptimum q c₀) = pairing q c₀ from pairing_shift _ _ _]
  exact floor_of_bound (latticeOptimum_le_add_two h₀ h) hr

/-- W5, the allowance test, without word bounds on the circulation
or the amplitude. Given an admitted integer candidate `c₀`, if some admitted rational candidate
passes the rational test with factor `F`, `latticeOptimum q c₀` passes `AllowancePasses` with
factor `F` and the integer amplitude
`roundAmplitude P`, which can exceed `i32` (`amplitude_range_control`). For the `i32` interface
see `wordOptimum_allowancePasses`. -/
theorem allowancePasses_of_rational (h₀ : Admitted d c₀) {c : Patch ℚ} (h : Admitted d c)
    {F : ℤ} (hr : RationalPasses q c F) :
    AllowancePasses q (latticeOptimum q c₀) F (roundAmplitude (pairing q c₀)) := by
  have fp := floorPasses_of_rational h₀ h hr
  unfold FloorPasses at fp
  unfold AllowancePasses dual
  rw [show pairing q (latticeOptimum q c₀) = pairing q c₀ from pairing_shift _ _ _] at fp ⊢
  exact allowance_of_floor fp

/-- The rounded amplitude is an `i32` word iff `-24 · 2³¹ - 12 ≤ P ≤ 24 · 2³¹ - 13`. -/
theorem roundAmplitude_word_iff (P : ℤ) :
    wordLo ≤ roundAmplitude P ∧ roundAmplitude P ≤ wordHi ↔
      -24 * 2 ^ 31 - 12 ≤ P ∧ P ≤ 24 * 2 ^ 31 - 13 := by
  unfold roundAmplitude wordLo wordHi
  norm_num
  omega

/-- W5, the floor test, with word bounds. For data with even fine
sources, if an admitted rational candidate with every face in `[lo, hi]` passes the rational
test with factor `F`, then `wordOptimum` is an admitted candidate with every face in
`[lo, hi]` and passes `FloorPasses` with factor `F`. -/
theorem wordOptimum_floorPasses {lo hi : ℤ} (he : FineEven d) {c : Patch ℚ} (h : Admitted d c)
    (hin : c.InQ lo hi) {F : ℤ} (hr : RationalPasses q c F) :
    (wordOptimum lo hi d q).In lo hi ∧ Admitted d (wordOptimum lo hi d q) ∧
      FloorPasses q (wordOptimum lo hi d q) F := by
  obtain ⟨w1, w2⟩ := wordOptimum_of_rational_in_box (q := q) he h hin
  have hc := (rational_in_box he h hin).1
  have h₀ : Admitted d (family d 0) := family_admitted he hc 0
  refine ⟨w1, w2, ?_⟩
  unfold RationalPasses at hr
  rw [pairing_of_admitted_rat h₀ h] at hr
  unfold FloorPasses
  rw [wordOptimum_eq_shift, pairing_shift]
  rw [← wordOptimum_eq_shift]
  exact floor_of_bound (wordOptimum_le_add_two he h hin) hr

/-- W5, the allowance test, with word bounds on the circulation and
the amplitude. Under the hypotheses of `wordOptimum_floorPasses`, if the pairing `P` of
`wordOptimum` satisfies `-24 · 2³¹ - 12 ≤ P ≤ 24 · 2³¹ - 13`, the amplitude `roundAmplitude P`
is an `i32` word and `wordOptimum` passes `AllowancePasses` with factor `F` and that
amplitude. -/
theorem wordOptimum_allowancePasses {lo hi : ℤ} (he : FineEven d) {c : Patch ℚ}
    (h : Admitted d c) (hin : c.InQ lo hi) {F : ℤ} (hr : RationalPasses q c F)
    (hP : -24 * 2 ^ 31 - 12 ≤ pairing q (wordOptimum lo hi d q) ∧
      pairing q (wordOptimum lo hi d q) ≤ 24 * 2 ^ 31 - 13) :
    wordLo ≤ roundAmplitude (pairing q (wordOptimum lo hi d q)) ∧
      roundAmplitude (pairing q (wordOptimum lo hi d q)) ≤ wordHi ∧
      AllowancePasses q (wordOptimum lo hi d q) F
        (roundAmplitude (pairing q (wordOptimum lo hi d q))) := by
  obtain ⟨-, -, fp⟩ := wordOptimum_floorPasses he h hin hr
  unfold FloorPasses at fp
  refine ⟨((roundAmplitude_word_iff _).2 hP).1, ((roundAmplitude_word_iff _).2 hP).2, ?_⟩
  unfold AllowancePasses dual
  exact allowance_of_floor fp

/-- With words for target and candidate, `|P| ≤ 30 (2³² - 1)`. -/
theorem pairing_bound {q c : Patch ℤ} (hq : q.In wordLo wordHi) (hc : c.In wordLo wordHi) :
    -30 * (2 ^ 32 - 1) ≤ pairing q c ∧ pairing q c ≤ 30 * (2 ^ 32 - 1) := by
  simp only [Patch.In, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    wordLo, wordHi] at hq hc
  unfold pairing
  omega

/-- Arithmetic only. For a `u16` factor, `|P| ≤ 30 (2³² - 1)` and a mismatch in `[0, 2⁷⁰]`,
both sides of `FloorPasses` lie below `2¹²⁷`, so an `i128` const fn can evaluate them. -/
theorem floor_test_fits {F P M : ℤ} (hF : 0 ≤ F ∧ F ≤ 2 ^ 16 - 1)
    (hP : -30 * (2 ^ 32 - 1) ≤ P ∧ P ≤ 30 * (2 ^ 32 - 1)) (hM : 0 ≤ M ∧ M ≤ 2 ^ 70) :
    48 * (256 * 256) * M < 2 ^ 127 ∧ 0 ≤ F * F * (P * P) + 96 * (256 * 256) ∧
      F * F * (P * P) + 96 * (256 * 256) < 2 ^ 127 := by
  have hFF : F * F ≤ (2 ^ 16 - 1) * (2 ^ 16 - 1) := by nlinarith
  have hPP : P * P ≤ (30 * (2 ^ 32 - 1)) * (30 * (2 ^ 32 - 1)) := by nlinarith
  have h0 : 0 ≤ F * F * (P * P) := mul_nonneg (mul_self_nonneg F) (mul_self_nonneg P)
  have hprod : F * F * (P * P) ≤
      (2 ^ 16 - 1) * (2 ^ 16 - 1) * ((30 * (2 ^ 32 - 1)) * (30 * (2 ^ 32 - 1))) :=
    mul_le_mul hFF hPP (mul_self_nonneg P) (by norm_num)
  refine ⟨by nlinarith, by linarith, ?_⟩
  calc F * F * (P * P) + 96 * (256 * 256)
      ≤ (2 ^ 16 - 1) * (2 ^ 16 - 1) * ((30 * (2 ^ 32 - 1)) * (30 * (2 ^ 32 - 1))) +
        96 * (256 * 256) := by linarith
    _ < 2 ^ 127 := by norm_num

end Navier.HangingFaceFlux.WordLattice
