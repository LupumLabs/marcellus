import Navier.HangingFaceFlux.WordLattice.Budget
import Navier.HangingFaceFlux.WordLattice.Drift

/-! Exact witnesses in the `ℤ` and `ℚ` models: `admission_obstructions`,
`exterior_control` (W3); `tie_witness` (W4); `blind_witness`, `quant_witness`,
`no_uniform_factor`, `saturation_control`, `amplitude_range_control` (W5). Finite facts are
closed by kernel evaluation. -/

namespace Navier.HangingFaceFlux.WordLattice

def zeroData : Data := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def zeroFaces : Faces ℤ := ⟨0, 0, 0, 0⟩

def zeroPatch : Patch ℤ := ⟨zeroFaces, zeroFaces, zeroFaces, zeroFaces, zeroFaces⟩

theorem zeroPatch_admitted : Admitted zeroData zeroPatch := by decide

/-! ## W3 witnesses -/

/-- Fine sources `1` and `-1`: compatible, every other condition holds. -/
def oddData : Data := { zeroData with lower_left_source := 1, lower_right_source := -1 }

/-- The forced coarse east word is `2³¹`; every other condition holds. -/
def coarseRangeData : Data :=
  { zeroData with
    coarse_source := 2 ^ 31 - 1
    coarse_west := 1
    lower_right_east := 2 ^ 30
    upper_right_east := 2 ^ 30
    upper_right_north := 2 ^ 30
    upper_left_north := 2 ^ 30 }

/-- The circulation interval is `[2³¹ - 1, -2³¹]`, empty; every other condition holds. -/
def circulationData : Data :=
  { zeroData with
    coarse_source := -2 ^ 31
    lower_left_south := -2 ^ 31
    upper_left_north := 2 ^ 31 - 1
    lower_right_east := -2 ^ 31
    upper_right_east := -2 ^ 31
    upper_right_north := -2 ^ 31
    lower_right_south := 2 ^ 31 - 1 }

/-- Each witness has `i32` exterior words, admits a rational candidate, admits no `i32`
candidate, and fails exactly one of the four conditions of `exists_word_candidate_iff`. -/
theorem admission_obstructions :
    (oddData.ExteriorIn wordLo wordHi ∧ (∃ c : Patch ℚ, Admitted oddData c) ∧
      ¬ (∃ c : Patch ℤ, c.In wordLo wordHi ∧ Admitted oddData c) ∧ ¬ FineEven oddData ∧
      wordLo ≤ coarseEast oddData ∧ coarseEast oddData ≤ wordHi ∧
      circLo wordLo wordHi oddData ≤ circHi wordLo wordHi oddData) ∧
    (coarseRangeData.ExteriorIn wordLo wordHi ∧ (∃ c : Patch ℚ, Admitted coarseRangeData c) ∧
      ¬ (∃ c : Patch ℤ, c.In wordLo wordHi ∧ Admitted coarseRangeData c) ∧
      FineEven coarseRangeData ∧ coarseEast coarseRangeData = 2 ^ 31 ∧
      circLo wordLo wordHi coarseRangeData ≤ circHi wordLo wordHi coarseRangeData) ∧
    (circulationData.ExteriorIn wordLo wordHi ∧ (∃ c : Patch ℚ, Admitted circulationData c) ∧
      ¬ (∃ c : Patch ℤ, c.In wordLo wordHi ∧ Admitted circulationData c) ∧
      FineEven circulationData ∧ wordLo ≤ coarseEast circulationData ∧
      coarseEast circulationData ≤ wordHi ∧ circLo wordLo wordHi circulationData = 2 ^ 31 - 1 ∧
      circHi wordLo wordHi circulationData = -2 ^ 31) := by
  have h1 : oddData.ExteriorIn wordLo wordHi := by unfold Data.ExteriorIn; decide +kernel
  have h2 : coarseRangeData.ExteriorIn wordLo wordHi := by unfold Data.ExteriorIn; decide +kernel
  have h3 : circulationData.ExteriorIn wordLo wordHi := by unfold Data.ExteriorIn; decide +kernel
  have c1 : Compatible oddData := by decide +kernel
  have c2 : Compatible coarseRangeData := by decide +kernel
  have c3 : Compatible circulationData := by decide +kernel
  refine ⟨⟨h1, exists_rational_candidate_iff.2 c1, ?_, ?_⟩,
    ⟨h2, exists_rational_candidate_iff.2 c2, ?_, ?_⟩,
    ⟨h3, exists_rational_candidate_iff.2 c3, ?_, ?_⟩⟩
  · rw [exists_word_candidate_iff h1]
    decide +kernel
  · decide +kernel
  · rw [exists_word_candidate_iff h2]
    decide +kernel
  · decide +kernel
  · rw [exists_word_candidate_iff h3]
    decide +kernel
  · decide +kernel

/-- Coarse south and north words `2`, every other data word zero. -/
def exteriorData : Data :=
  { zeroData with
    coarse_south := 2
    coarse_north := 2 }

/-- Without its premise `Data.ExteriorIn lo hi`, `exists_word_candidate_iff` fails. In the box
`[-1, 1]`, `exteriorData` meets the four conditions of its right side, with `coarseEast = 0`
and circulation interval `[-1, 1]`, its exterior words are not all in the box, and no admitted
integer patch has every face in the box. -/
theorem exterior_control :
    FineEven exteriorData ∧ Compatible exteriorData ∧ coarseEast exteriorData = 0 ∧
      circLo (-1) 1 exteriorData = -1 ∧ circHi (-1) 1 exteriorData = 1 ∧
      ¬ exteriorData.ExteriorIn (-1) 1 ∧
      ¬ ∃ c : Patch ℤ, c.In (-1) 1 ∧ Admitted exteriorData c := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by unfold Data.ExteriorIn; decide, ?_⟩
  rintro ⟨c, hin, h⟩
  have hs : c.coarse.south = 2 := by
    have := h.2.2.2.2.2.2.1
    simpa [exteriorData, zeroData] using this
  have := (hin c.coarse (by simp)).2.2.2.2.2.1
  omega

/-! ## W4 witness -/

/-- Lower-left east target word `-4`, every other target word and every data word zero. -/
def tieTarget : Patch ℤ := { zeroPatch with lower_left := ⟨0, -4, 0, 0⟩ }

/-- The rational optimum sits at circulation `1/2`, inside the word box, with mismatch `14`.
Both neighbours `0` and `1` have mismatch `16`, every admitted integer candidate has at least
`16`, and the facewise rounding of the rational optimum is not admitted. -/
theorem tie_witness :
    slope tieTarget zeroPatch = -8 ∧
      mismatch tieTarget.cast (rationalOptimum tieTarget zeroPatch) = 14 ∧
      (rationalOptimum tieTarget zeroPatch).InQ wordLo wordHi ∧
      mismatch tieTarget zeroPatch = 16 ∧ mismatch tieTarget (shift zeroPatch 1) = 16 ∧
      latticeOptimum tieTarget zeroPatch = shift zeroPatch 1 ∧
      (∀ c : Patch ℤ, Admitted zeroData c → 16 ≤ mismatch tieTarget c) ∧
      ¬ Admitted zeroData (rationalOptimum tieTarget zeroPatch).round := by
  have hs : slope tieTarget zeroPatch = -8 := by decide
  refine ⟨hs, ?_, ?_, by decide, by decide, by decide, fun c hc => ?_, ?_⟩
  · rw [rationalOptimum_mismatch, hs]
    have : mismatch tieTarget zeroPatch = 16 := by decide
    rw [this]
    norm_num
  · rw [rationalOptimum, hs]
    simp only [Patch.InQ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      shift, Patch.cast, Patch.map, Faces.map, zeroPatch, zeroFaces, wordLo, wordHi]
    norm_num
  · have l := latticeOptimum_le (q := tieTarget) zeroPatch_admitted hc
    have : mismatch tieTarget (latticeOptimum tieTarget zeroPatch) = 16 := by decide
    omega
  · rw [round_rationalOptimum_admitted_iff zeroPatch_admitted, hs]
    decide

/-! ## W5 witnesses -/

/-- Coarse south target word `1`: the fixed witness does not see it. -/
def blindTarget : Patch ℤ := { zeroPatch with coarse := ⟨0, 0, 1, 0⟩ }

/-- Lower-left west target word `1`: pairing `3`. -/
def quantTarget : Patch ℤ := { zeroPatch with lower_left := ⟨1, 0, 0, 0⟩ }

/-- Blind witness. Every admitted rational candidate has mismatch at least `4` and pairing `0`,
so no rational amplitude gives a positive dual numerator, and no admitted integer candidate
passes the relative test for any factor and integer amplitude, or `FloorPasses` for any
factor. -/
theorem blind_witness :
    (∀ c : Patch ℚ, Admitted zeroData c →
      4 ≤ mismatch blindTarget.cast c ∧ pairing blindTarget.cast c = 0 ∧
        ∀ t : ℚ, dual blindTarget.cast c t ≤ 0) ∧
    ∀ c : Patch ℤ, Admitted zeroData c → ∀ F a : ℤ,
      ¬ RelativePasses blindTarget c F a ∧ ¬ FloorPasses blindTarget c F := by
  have hm : mismatch blindTarget zeroPatch = 4 := by decide
  have hs : slope blindTarget zeroPatch = 0 := by decide
  have hp : pairing blindTarget zeroPatch = 0 := by decide
  refine ⟨fun c hc => ?_, fun c hc F a => ?_⟩
  · have o := rationalOptimum_le (q := blindTarget) zeroPatch_admitted hc
    rw [rationalOptimum_mismatch, hm, hs] at o
    have p := pairing_of_admitted_rat (q := blindTarget) zeroPatch_admitted hc
    rw [hp] at p
    refine ⟨by push_cast at o; linarith, by exact_mod_cast p, fun t => ?_⟩
    unfold dual
    rw [p]
    push_cast
    nlinarith [sq_nonneg t]
  · have l := latticeOptimum_le (q := blindTarget) zeroPatch_admitted hc
    have : mismatch blindTarget (latticeOptimum blindTarget zeroPatch) = 4 := by decide
    have p : pairing blindTarget c = 0 := by
      rw [eq_shift_of_admitted zeroPatch_admitted hc, pairing_shift, hp]
    have hd : dual blindTarget c a ≤ 0 := by
      unfold dual
      rw [p]
      nlinarith [sq_nonneg a]
    unfold RelativePasses FloorPasses
    rw [max_eq_left hd, p]
    omega

/-- Amplitude witness. Every admitted integer candidate has mismatch at least `1` and pairing
`3`, so no integer amplitude gives a positive dual numerator and no admitted integer candidate
passes the relative test for any factor and amplitude. The rational optimum, mismatch `31/32`,
passes the rational test with factor `582` and not with `581`. The lattice optimum is a word
candidate and passes `FloorPasses` for every factor. -/
theorem quant_witness :
    (∀ c : Patch ℤ, Admitted zeroData c →
      1 ≤ mismatch quantTarget c ∧ pairing quantTarget c = 3 ∧
        ∀ F a : ℤ, ¬ RelativePasses quantTarget c F a) ∧
    mismatch quantTarget.cast (rationalOptimum quantTarget zeroPatch) = 31 / 32 ∧
    RationalPasses quantTarget (rationalOptimum quantTarget zeroPatch) 582 ∧
    ¬ RationalPasses quantTarget (rationalOptimum quantTarget zeroPatch) 581 ∧
    (latticeOptimum quantTarget zeroPatch).In wordLo wordHi ∧
    ∀ F : ℤ, FloorPasses quantTarget (latticeOptimum quantTarget zeroPatch) F := by
  have hm : mismatch quantTarget zeroPatch = 1 := by decide
  have hs : slope quantTarget zeroPatch = 1 := by decide
  have hp : pairing quantTarget zeroPatch = 3 := by decide
  have hr : mismatch quantTarget.cast (rationalOptimum quantTarget zeroPatch) = 31 / 32 := by
    rw [rationalOptimum_mismatch, hm, hs]
    norm_num
  have hrp : pairing quantTarget.cast (rationalOptimum quantTarget zeroPatch) = 3 := by
    rw [pairing_of_admitted_rat zeroPatch_admitted (rationalOptimum_admitted zeroPatch_admitted),
      hp]
    norm_num
  refine ⟨fun c hc => ?_, hr, ?_, ?_, by unfold Patch.In; decide +kernel, fun F => ?_⟩
  · have l := latticeOptimum_le (q := quantTarget) zeroPatch_admitted hc
    have : mismatch quantTarget (latticeOptimum quantTarget zeroPatch) = 1 := by decide
    have p : pairing quantTarget c = 3 := by
      rw [eq_shift_of_admitted zeroPatch_admitted hc, pairing_shift, hp]
    refine ⟨by omega, p, fun F a => ?_⟩
    have hd : dual quantTarget c a ≤ 0 := by
      unfold dual
      rw [p]
      exact int_dual_nonpos (by norm_num) a
    unfold RelativePasses
    rw [max_eq_left hd]
    omega
  · unfold RationalPasses
    rw [hr, hrp]
    norm_num
  · unfold RationalPasses
    rw [hr, hrp]
    norm_num
  · have : mismatch quantTarget (latticeOptimum quantTarget zeroPatch) = 1 := by decide
    have p : pairing quantTarget (latticeOptimum quantTarget zeroPatch) = 3 := by decide
    unfold FloorPasses
    rw [this, p]
    nlinarith [mul_self_nonneg F]

/-- W5 as stated is false. No integer factor, in particular no `u16` factor, lets some admitted
`i32` candidate pass the relative test, with any integer amplitude, for every `i32` target and
data set that admits an `i32` candidate. -/
theorem no_uniform_factor :
    ¬ ∃ F : ℤ, ∀ (d : Data) (q : Patch ℤ), q.In wordLo wordHi →
      (∃ c : Patch ℤ, c.In wordLo wordHi ∧ Admitted d c) →
        ∃ c : Patch ℤ, c.In wordLo wordHi ∧ Admitted d c ∧ ∃ a : ℤ, RelativePasses q c F a := by
  rintro ⟨F, h⟩
  have hq : quantTarget.In wordLo wordHi := by unfold Patch.In; decide +kernel
  have hz : zeroPatch.In wordLo wordHi := by unfold Patch.In; decide +kernel
  obtain ⟨c, _, hc, a, ha⟩ := h zeroData quantTarget hq ⟨zeroPatch, hz, zeroPatch_admitted⟩
  exact (quant_witness.1 c hc).2.2 F a ha

/-! ## W5 word-range controls -/

/-- Exterior west and east words at `i32::MAX`, every other data word zero. -/
def satData : Data :=
  { zeroData with
    coarse_west := wordHi
    lower_right_east := wordHi
    upper_right_east := wordHi }

/-- The only word candidate of `satData`, with the lower-left east and lower-right west words
lowered by `16`. -/
def satTarget : Patch ℤ :=
  { family satData 0 with
    lower_left := ⟨wordHi, wordHi - 16, 0, 0⟩
    lower_right := ⟨wordHi - 16, wordHi, 0, 0⟩ }

private theorem satData_exterior : satData.ExteriorIn wordLo wordHi := by
  unfold Data.ExteriorIn; decide +kernel

private theorem satData_unique {c : Patch ℤ} (hin : c.In wordLo wordHi)
    (h : Admitted satData c) : c = family satData 0 := by
  obtain ⟨-, -, -, -, k, h1, h2, rfl⟩ := (word_candidate_iff satData_exterior c).1 ⟨hin, h⟩
  have lo : circLo wordLo wordHi satData = 0 := by decide +kernel
  have hi : circHi wordLo wordHi satData = 0 := by decide +kernel
  rw [show k = 0 by omega]

/-- Saturation control. `family satData 0`, every west and east word at
`i32::MAX`, is the only admitted word candidate, with mismatch `512`. `rationalOptimum` and
`latticeOptimum`, at circulation `4`, are outside the word box; the rational optimum has mismatch
`384` and passes the rational test with factor `448`. The only admitted rational candidate in
the word box is the cast of `family satData 0`, which fails the rational test with factor
`448`. No admitted word candidate passes `FloorPasses` with factor `448`, nor
`AllowancePasses` with factor `448` and any integer amplitude. -/
theorem saturation_control :
    (∀ c : Patch ℤ, c.In wordLo wordHi → Admitted satData c → c = family satData 0) ∧
      mismatch satTarget (family satData 0) = 512 ∧ slope satTarget (family satData 0) = -64 ∧
      latticeOptimum satTarget (family satData 0) = shift (family satData 0) 4 ∧
      ¬ (latticeOptimum satTarget (family satData 0)).In wordLo wordHi ∧
      ¬ (rationalOptimum satTarget (family satData 0)).InQ wordLo wordHi ∧
      mismatch satTarget.cast (rationalOptimum satTarget (family satData 0)) = 384 ∧
      RationalPasses satTarget (rationalOptimum satTarget (family satData 0)) 448 ∧
      ¬ RationalPasses satTarget (family satData 0).cast 448 ∧
      wordOptimum wordLo wordHi satData satTarget = family satData 0 ∧
      (∀ c : Patch ℚ, Admitted satData c → c.InQ wordLo wordHi → c = (family satData 0).cast) ∧
      ∀ c : Patch ℤ, c.In wordLo wordHi → Admitted satData c →
        ¬ FloorPasses satTarget c 448 ∧ ∀ a : ℤ, ¬ AllowancePasses satTarget c 448 a := by
  have hm : mismatch satTarget (family satData 0) = 512 := by decide +kernel
  have hs : slope satTarget (family satData 0) = -64 := by decide +kernel
  have hp : pairing satTarget (family satData 0) = -80 := by decide +kernel
  have h₀ : Admitted satData (family satData 0) := by decide +kernel
  have hr : mismatch satTarget.cast (rationalOptimum satTarget (family satData 0)) = 384 := by
    rw [rationalOptimum_mismatch, hm, hs]
    norm_num
  have hrp : pairing satTarget.cast (rationalOptimum satTarget (family satData 0)) = -80 := by
    rw [pairing_of_admitted_rat h₀ (rationalOptimum_admitted h₀), hp]
    norm_num
  refine ⟨fun c hin h => satData_unique hin h, hm, hs, by decide +kernel,
    by unfold Patch.In; decide +kernel, ?_, hr, ?_, ?_, by decide +kernel, fun c h hin => ?_,
    fun c hin h => ?_⟩
  · rw [rationalOptimum, hs]
    simp only [Patch.InQ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      shift, Patch.cast, Patch.map, Faces.map, family, satData, zeroData, coarseEast, offsetA,
      offsetB, offsetC, wordLo, wordHi]
    norm_num
  · unfold RationalPasses
    rw [hr, hrp]
    norm_num
  · unfold RationalPasses
    rw [mismatch_cast, pairing_cast, hm, hp]
    norm_num
  · have he : FineEven satData := by decide
    obtain ⟨-, e, -, -, h3, h4, -⟩ := rational_in_box he h hin
    have lo : circLo wordLo wordHi satData = 0 := by decide +kernel
    have hi : circHi wordLo wordHi satData = 0 := by decide +kernel
    rw [lo] at h3
    rw [hi] at h4
    have hx : c.lower_left.north = 0 := by push_cast at h3 h4; linarith
    rw [e, hx, shift_zero]
  · rw [satData_unique hin h]
    refine ⟨by unfold FloorPasses; rw [hm, hp]; norm_num, fun a => ?_⟩
    unfold AllowancePasses dual
    rw [hm, hp]
    have hd : max 0 (a * -80 - 12 * a * a) ≤ 133 :=
      max_le (by norm_num) (by nlinarith [sq_nonneg (24 * a + 80)])
    omega

/-- Exterior west and east words at `i32::MIN`, every other data word zero. -/
def ampData : Data :=
  { zeroData with
    coarse_west := wordLo
    lower_right_east := wordLo
    upper_right_east := wordLo }

def maxFaces : Faces ℤ := ⟨wordHi, wordHi, 0, 0⟩

/-- Every west and east target word at `i32::MAX`, every south and north word zero. -/
def ampTarget : Patch ℤ := ⟨maxFaces, maxFaces, maxFaces, maxFaces, maxFaces⟩

private theorem ampData_exterior : ampData.ExteriorIn wordLo wordHi := by
  unfold Data.ExteriorIn; decide +kernel

/-- Amplitude range control. `family ampData 0`, every west and east word at `i32::MIN`, is the
only admitted word candidate and is the rational optimum. It passes the rational test and
`FloorPasses` with factor `320`. Its pairing is `128849018850`, so the rounded amplitude
`5368709119` is not an `i32` word, and no `i32` amplitude lets it pass `AllowancePasses` with
factor `320`. -/
theorem amplitude_range_control :
    (∀ c : Patch ℤ, c.In wordLo wordHi → Admitted ampData c → c = family ampData 0) ∧
      rationalOptimum ampTarget (family ampData 0) = (family ampData 0).cast ∧
      RationalPasses ampTarget (family ampData 0).cast 320 ∧
      FloorPasses ampTarget (family ampData 0) 320 ∧
      pairing ampTarget (family ampData 0) = 128849018850 ∧
      roundAmplitude (pairing ampTarget (family ampData 0)) = 5368709119 ∧
      ∀ a : ℤ, wordLo ≤ a → a ≤ wordHi → ¬ AllowancePasses ampTarget (family ampData 0) 320 a := by
  have hm : mismatch ampTarget (family ampData 0) = 442721857562870808600 := by decide +kernel
  have hs : slope ampTarget (family ampData 0) = 0 := by decide +kernel
  have hp : pairing ampTarget (family ampData 0) = 128849018850 := by decide +kernel
  refine ⟨fun c hin h => ?_, ?_, ?_, ?_, hp, by rw [hp]; decide +kernel, fun a h1 h2 => ?_⟩
  · obtain ⟨-, -, -, -, k, k1, k2, rfl⟩ := (word_candidate_iff ampData_exterior c).1 ⟨hin, h⟩
    have lo : circLo wordLo wordHi ampData = 0 := by decide +kernel
    have hi : circHi wordLo wordHi ampData = 0 := by decide +kernel
    rw [show k = 0 by omega]
  · rw [rationalOptimum, hs]
    simpa using shift_zero (family ampData 0).cast
  · unfold RationalPasses
    rw [mismatch_cast, pairing_cast, hm, hp]
    norm_num
  · unfold FloorPasses
    rw [hm, hp]
    norm_num
  · unfold AllowancePasses dual
    rw [hm, hp]
    simp only [wordLo, wordHi] at h1 h2
    have top : a * 128849018850 - 12 * a * a ≤
        (2 ^ 31 - 1) * 128849018850 - 12 * (2 ^ 31 - 1) * (2 ^ 31 - 1) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 2 ^ 31 - 1 - a)
        (by linarith : (0 : ℤ) ≤ 128849018850 - 12 * (2 ^ 31 - 1 + a))]
    have hd : max 0 (a * 128849018850 - 12 * a * a) ≤
        (2 ^ 31 - 1) * 128849018850 - 12 * (2 ^ 31 - 1) * (2 ^ 31 - 1) :=
      max_le (by norm_num) top
    intro hall
    have : (442721857562870808600 : ℤ) * (256 * 256) ≤ 320 * 320 *
        ((2 ^ 31 - 1) * 128849018850 - 12 * (2 ^ 31 - 1) * (2 ^ 31 - 1)) + 3 * 320 * 320 +
          2 * (256 * 256) := by nlinarith
    norm_num at this

end Navier.HangingFaceFlux.WordLattice
