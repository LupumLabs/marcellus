import Navier.HangingFaceFlux.WordLattice.Model

/-! W3, in the `ℤ` and `ℚ` models of `admitted`. Proved:
`exists_word_candidate_iff` and `word_candidate_iff`, both with the premise
`Data.ExteriorIn lo hi`; `exists_rational_candidate_iff`; `family_admitted`, `family_in_iff`,
`eq_family_of_admitted`, `eq_shift_of_admitted`, `eq_shift_of_admitted_rat`; `rational_in_box`;
`coarseEast_of_parent`. Witnesses in `Controls`: `admission_obstructions`,
`exterior_control`. -/

namespace Navier.HangingFaceFlux.WordLattice

variable {d : Data} {lo hi : ℤ}

/-- The coarse east word forced by the coarse source and the three coarse exterior words. -/
def coarseEast (d : Data) : ℤ :=
  d.coarse_source + d.coarse_west - d.coarse_north + d.coarse_south

/-- The fine sources sum to twice the exterior net of the east block. -/
def Compatible (d : Data) : Prop :=
  d.lower_left_source + d.lower_right_source + d.upper_right_source + d.upper_left_source =
    2 * (d.lower_right_east + d.upper_right_east + d.upper_right_north + d.upper_left_north -
      d.lower_left_south - d.lower_right_south - 2 * coarseEast d)

/-- The four fine source words are even. -/
def FineEven (d : Data) : Prop :=
  d.lower_left_source % 2 = 0 ∧ d.lower_right_source % 2 = 0 ∧
    d.upper_right_source % 2 = 0 ∧ d.upper_left_source % 2 = 0

instance : DecidablePred Compatible := fun d => by unfold Compatible; infer_instance
instance : DecidablePred FineEven := fun d => by unfold FineEven; infer_instance

def offsetA (d : Data) : ℤ := d.lower_left_source / 2 + coarseEast d + d.lower_left_south

def offsetB (d : Data) : ℤ :=
  offsetA d + d.lower_right_source / 2 - d.lower_right_east + d.lower_right_south

def offsetC (d : Data) : ℤ := d.upper_left_source / 2 + coarseEast d - d.upper_left_north

/-- The integer patch of the circulation family with lower-left north word `k`, admitted under
`FineEven` and `Compatible` (`family_admitted`). -/
def family (d : Data) (k : ℤ) : Patch ℤ :=
  ⟨⟨d.coarse_west, coarseEast d, d.coarse_south, d.coarse_north⟩,
    ⟨coarseEast d, offsetA d - k, d.lower_left_south, k⟩,
    ⟨offsetA d - k, d.lower_right_east, d.lower_right_south, offsetB d - k⟩,
    ⟨offsetC d + k, d.upper_right_east, offsetB d - k, d.upper_right_north⟩,
    ⟨coarseEast d, offsetC d + k, k, d.upper_left_north⟩⟩

/-- Lower end of the circulation interval of `family_in_iff`. -/
def circLo (lo hi : ℤ) (d : Data) : ℤ :=
  max (max lo (offsetA d - hi)) (max (offsetB d - hi) (lo - offsetC d))

/-- Upper end of the circulation interval of `family_in_iff`. -/
def circHi (lo hi : ℤ) (d : Data) : ℤ :=
  min (min hi (offsetA d - lo)) (min (offsetB d - lo) (hi - offsetC d))

theorem family_admitted (he : FineEven d) (hc : Compatible d) (k : ℤ) :
    Admitted d (family d k) := by
  unfold FineEven Compatible coarseEast at *
  simp only [Admitted, family, net, offsetA, offsetB, offsetC, coarseEast, Int.cast_id, and_true]
  omega

theorem shift_family (d : Data) (j k : ℤ) : shift (family d j) k = family d (j + k) := by
  ext <;> simp only [shift, family] <;> ring

theorem fineEven_of_admitted {c : Patch ℤ} (h : Admitted d c) : FineEven d := by
  simp only [Admitted, net, Int.cast_id] at h
  unfold FineEven
  omega

theorem compatible_of_admitted {c : Patch ℤ} (h : Admitted d c) : Compatible d := by
  simp only [Admitted, net, Int.cast_id] at h
  unfold Compatible coarseEast
  omega

/-- Every admitted integer candidate is the family member at its own lower-left north word. -/
theorem eq_family_of_admitted {c : Patch ℤ} (h : Admitted d c) :
    c = family d c.lower_left.north := by
  simp only [Admitted, net, Int.cast_id] at h
  obtain ⟨h0, h1, h2, h3, h4, e0, e1, e2, e3, e4, e5, e6, e7, e8, i0, i1, i2, i3, i4, i5⟩ := h
  ext <;> simp only [family, offsetA, offsetB, offsetC, coarseEast] <;> omega

/-- Two admitted integer candidates differ by a circulation. -/
theorem eq_shift_of_admitted {c₀ c : Patch ℤ} (h₀ : Admitted d c₀) (h : Admitted d c) :
    c = shift c₀ (c.lower_left.north - c₀.lower_left.north) := by
  rw [eq_family_of_admitted h₀, shift_family, eq_family_of_admitted h]
  simp [family]

theorem family_in_iff (hd : d.ExteriorIn lo hi) (k : ℤ) :
    (family d k).In lo hi ↔
      lo ≤ coarseEast d ∧ coarseEast d ≤ hi ∧ circLo lo hi d ≤ k ∧ k ≤ circHi lo hi d := by
  simp only [Data.ExteriorIn, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hd
  simp only [Patch.In, family, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, circLo, circHi]
  omega

/-- W3, characterization. For data whose nine exterior words lie in `[lo, hi]`, some candidate
with every face in `[lo, hi]` is admitted iff the fine sources are even and compatible, the
coarse east word lies in `[lo, hi]`, and the circulation interval is nonempty. -/
theorem exists_word_candidate_iff (hd : d.ExteriorIn lo hi) :
    (∃ c : Patch ℤ, c.In lo hi ∧ Admitted d c) ↔
      FineEven d ∧ Compatible d ∧ lo ≤ coarseEast d ∧ coarseEast d ≤ hi ∧
        circLo lo hi d ≤ circHi lo hi d := by
  constructor
  · rintro ⟨c, hin, hc⟩
    have hf := eq_family_of_admitted hc
    rw [hf, family_in_iff hd] at hin
    obtain ⟨h1, h2, h3, h4⟩ := hin
    exact ⟨fineEven_of_admitted hc, compatible_of_admitted hc, h1, h2, h3.trans h4⟩
  · rintro ⟨he, hc, h1, h2, h3⟩
    exact ⟨family d (circLo lo hi d), (family_in_iff hd _).2 ⟨h1, h2, le_rfl, h3⟩,
      family_admitted he hc _⟩

/-- For data whose exterior words lie in `[lo, hi]`, an integer patch is an admitted candidate
with every face in `[lo, hi]` iff the fine sources are even and compatible, the coarse east word
lies in `[lo, hi]`, and the patch is `family d k` with `circLo ≤ k ≤ circHi`. -/
theorem word_candidate_iff (hd : d.ExteriorIn lo hi) (c : Patch ℤ) :
    c.In lo hi ∧ Admitted d c ↔ FineEven d ∧ Compatible d ∧ lo ≤ coarseEast d ∧
      coarseEast d ≤ hi ∧ ∃ k, circLo lo hi d ≤ k ∧ k ≤ circHi lo hi d ∧ c = family d k := by
  constructor
  · rintro ⟨hin, hc⟩
    have hf := eq_family_of_admitted hc
    rw [hf, family_in_iff hd] at hin
    exact ⟨fineEven_of_admitted hc, compatible_of_admitted hc, hin.1, hin.2.1, _, hin.2.2.1,
      hin.2.2.2, hf⟩
  · rintro ⟨he, hc, h1, h2, k, hk1, hk2, rfl⟩
    exact ⟨(family_in_iff hd k).2 ⟨h1, h2, hk1, hk2⟩, family_admitted he hc k⟩

/-! ## The rational model -/

/-- The rational patch of the circulation family with lower-left north face `x`. -/
def familyQ (d : Data) (x : ℚ) : Patch ℚ :=
  let e0 : ℚ := coarseEast d
  let A : ℚ := (d.lower_left_source : ℚ) / 2 + e0 + d.lower_left_south
  let B : ℚ := A + (d.lower_right_source : ℚ) / 2 - d.lower_right_east + d.lower_right_south
  let C : ℚ := (d.upper_left_source : ℚ) / 2 + e0 - d.upper_left_north
  ⟨⟨d.coarse_west, e0, d.coarse_south, d.coarse_north⟩, ⟨e0, A - x, d.lower_left_south, x⟩,
    ⟨A - x, d.lower_right_east, d.lower_right_south, B - x⟩,
    ⟨C + x, d.upper_right_east, B - x, d.upper_right_north⟩, ⟨e0, C + x, x, d.upper_left_north⟩⟩

/-- Some rational patch is admitted iff the data are
compatible. -/
theorem exists_rational_candidate_iff : (∃ c : Patch ℚ, Admitted d c) ↔ Compatible d := by
  constructor
  · rintro ⟨c, h⟩
    simp only [Admitted, net] at h
    obtain ⟨h0, h1, h2, h3, h4, e0, e1, e2, e3, e4, e5, e6, e7, e8, i0, i1, i2, i3, i4, i5⟩ := h
    unfold Compatible coarseEast
    have : ((d.lower_left_source + d.lower_right_source + d.upper_right_source +
        d.upper_left_source : ℤ) : ℚ) = ((2 * (d.lower_right_east + d.upper_right_east +
        d.upper_right_north + d.upper_left_north - d.lower_left_south - d.lower_right_south -
        2 * (d.coarse_source + d.coarse_west - d.coarse_north + d.coarse_south)) : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast this
  · intro hc
    unfold Compatible at hc
    refine ⟨familyQ d 0, ?_⟩
    have hq : ((d.lower_left_source + d.lower_right_source + d.upper_right_source +
        d.upper_left_source : ℤ) : ℚ) = ((2 * (d.lower_right_east + d.upper_right_east +
        d.upper_right_north + d.upper_left_north - d.lower_left_south - d.lower_right_south -
        2 * coarseEast d)) : ℤ) := by exact_mod_cast hc
    simp only [coarseEast] at hq
    push_cast at hq
    simp only [Admitted, familyQ, net, coarseEast]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | linarith | simp

/-- Two admitted rational candidates differ by a circulation. -/
theorem eq_shift_of_admitted_rat {c₀ c : Patch ℚ} (h₀ : Admitted d c₀) (h : Admitted d c) :
    c = shift c₀ (c.lower_left.north - c₀.lower_left.north) := by
  simp only [Admitted, net] at h₀ h
  obtain ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, b5, b6, b7, b8, j0, j1, j2, j3, j4, j5⟩ := h₀
  obtain ⟨h0, h1, h2, h3, h4, e0, e1, e2, e3, e4, e5, e6, e7, e8, i0, i1, i2, i3, i4, i5⟩ := h
  ext <;> simp only [shift] <;> linarith

/-- An admitted rational candidate with every face in `[lo, hi]`, for data with even fine
sources: the data are compatible, the candidate is `family d 0` shifted by its lower-left north
face, that face lies in `[circLo, circHi]`, and the coarse east and nine exterior words lie in
`[lo, hi]`. -/
theorem rational_in_box (he : FineEven d) {c : Patch ℚ} (h : Admitted d c)
    (hin : c.InQ lo hi) :
    Compatible d ∧ c = shift (family d 0).cast c.lower_left.north ∧ lo ≤ coarseEast d ∧
      coarseEast d ≤ hi ∧ ((circLo lo hi d : ℤ) : ℚ) ≤ c.lower_left.north ∧
      c.lower_left.north ≤ ((circHi lo hi d : ℤ) : ℚ) ∧ d.ExteriorIn lo hi := by
  have hc : Compatible d := exists_rational_candidate_iff.1 ⟨c, h⟩
  have e := eq_shift_of_admitted_rat (admitted_cast (family_admitted he hc 0)) h
  have hn : (family d 0).cast.lower_left.north = 0 := by
    simp [family, Patch.cast, Patch.map, Faces.map]
  rw [hn, sub_zero] at e
  refine ⟨hc, e, ?_⟩
  rw [e] at hin
  simp only [Patch.InQ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    shift, family, Patch.cast, Patch.map, Faces.map] at hin
  push_cast at hin
  casesm* _ ∧ _
  refine ⟨by exact_mod_cast (by linarith : ((lo : ℤ) : ℚ) ≤ (coarseEast d : ℚ)),
    by exact_mod_cast (by linarith : (coarseEast d : ℚ) ≤ ((hi : ℤ) : ℚ)), ?_, ?_, ?_⟩
  · simp only [circLo, Int.cast_max, Int.cast_sub, max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · simp only [circHi, Int.cast_min, Int.cast_sub, le_min_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · simp only [Data.ExteriorIn, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
      ⟨?_, ?_⟩⟩ <;> (rw [← @Int.cast_le ℚ]; linarith)

/-- In a request built from a west parent as `repair_request` builds it, the forced coarse
east word is that parent's east word. -/
theorem coarseEast_of_parent (d : Data) (west : Faces ℤ) (hs : d.coarse_source = net west)
    (hw : d.coarse_west = west.west) (hS : d.coarse_south = west.south)
    (hn : d.coarse_north = west.north) : coarseEast d = west.east := by
  simp only [coarseEast, hs, hw, hS, hn, net]
  ring

end Navier.HangingFaceFlux.WordLattice
