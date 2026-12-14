import Mathlib.Tactic

/-! Plain models of the arithmetic of `src/cartesian/rt0_repair.rs` over any
commutative ring, with the proved lemmas `shift_zero`, `shift_shift`, `admitted_shift`,
`cast_shift`, `mismatch_cast`, `pairing_cast`, `admitted_cast`. Over `ℤ` the definitions follow
the Rust formulas term by term, without word bounds; `Patch.In`, `Patch.InQ` and
`Data.ExteriorIn` are the word-box predicates. Models, not the captured kernel. -/

namespace Navier.HangingFaceFlux.WordLattice

/-- Four face normals in the order and orientation of `Rt0Faces`. -/
@[ext] structure Faces (α : Type*) where
  west : α
  east : α
  south : α
  north : α
  deriving DecidableEq

/-- Five cells in the order of `Rt0Patch`. -/
@[ext] structure Patch (α : Type*) where
  coarse : Faces α
  lower_left : Faces α
  lower_right : Faces α
  upper_right : Faces α
  upper_left : Faces α
  deriving DecidableEq

/-- The fourteen words of `Rt0PatchData`, without word bounds. -/
structure Data where
  coarse_source : ℤ
  lower_left_source : ℤ
  lower_right_source : ℤ
  upper_right_source : ℤ
  upper_left_source : ℤ
  coarse_west : ℤ
  coarse_south : ℤ
  coarse_north : ℤ
  lower_right_east : ℤ
  upper_right_east : ℤ
  lower_left_south : ℤ
  lower_right_south : ℤ
  upper_left_north : ℤ
  upper_right_north : ℤ
  deriving DecidableEq

variable {α : Type*} [CommRing α]

def Faces.map {β : Type*} (f : α → β) (x : Faces α) : Faces β :=
  ⟨f x.west, f x.east, f x.south, f x.north⟩

def Patch.map {β : Type*} (f : α → β) (p : Patch α) : Patch β :=
  ⟨p.coarse.map f, p.lower_left.map f, p.lower_right.map f, p.upper_right.map f,
    p.upper_left.map f⟩

/-- A word patch read in the rational model. -/
def Patch.cast (p : Patch ℤ) : Patch ℚ := p.map (Int.cast : ℤ → ℚ)

/-- `net`. -/
def net (x : Faces α) : α := x.east - x.west + x.north - x.south

/-- `admitted`: cell sources with fine nets doubled, exterior words and interface equalities. -/
def Admitted (d : Data) (c : Patch α) : Prop :=
  net c.coarse = d.coarse_source ∧
  2 * net c.lower_left = d.lower_left_source ∧
  2 * net c.lower_right = d.lower_right_source ∧
  2 * net c.upper_right = d.upper_right_source ∧
  2 * net c.upper_left = d.upper_left_source ∧
  c.coarse.west = d.coarse_west ∧ c.coarse.south = d.coarse_south ∧
  c.coarse.north = d.coarse_north ∧ c.lower_right.east = d.lower_right_east ∧
  c.upper_right.east = d.upper_right_east ∧ c.lower_left.south = d.lower_left_south ∧
  c.lower_right.south = d.lower_right_south ∧ c.upper_left.north = d.upper_left_north ∧
  c.upper_right.north = d.upper_right_north ∧
  c.coarse.east = c.lower_left.west ∧ c.coarse.east = c.upper_left.west ∧
  c.lower_left.east = c.lower_right.west ∧ c.upper_left.east = c.upper_right.west ∧
  c.lower_left.north = c.upper_left.south ∧ c.lower_right.north = c.upper_right.south

instance (d : Data) (c : Patch ℤ) : Decidable (Admitted d c) := by
  unfold Admitted net
  infer_instance

/-- `segment_form`. -/
def segment (first last : α) : α := first * first + first * last + last * last

/-- `cell_form`: target minus candidate on each face. -/
def cellForm (q c : Faces α) : α :=
  segment (q.west - c.west) (q.east - c.east) + segment (q.south - c.south) (q.north - c.north)

/-- `mismatch_numerator`, over `RT0_SQUARED_MISMATCH_DENOMINATOR`. -/
def mismatch (q c : Patch α) : α :=
  4 * cellForm q.coarse c.coarse + cellForm q.lower_left c.lower_left +
    cellForm q.lower_right c.lower_right + cellForm q.upper_right c.upper_right +
    cellForm q.upper_left c.upper_left

/-- The `pairing` of `dual_numerator`. -/
def pairing (q c : Patch α) : α :=
  4 * ((q.coarse.west - c.coarse.west) + 2 * (q.coarse.east - c.coarse.east)) +
    3 * ((q.lower_left.west - c.lower_left.west) + (q.lower_left.east - c.lower_left.east)) +
    (2 * (q.lower_right.west - c.lower_right.west) + (q.lower_right.east - c.lower_right.east)) +
    (2 * (q.upper_right.west - c.upper_right.west) + (q.upper_right.east - c.upper_right.east)) +
    3 * ((q.upper_left.west - c.upper_left.west) + (q.upper_left.east - c.upper_left.east))

/-- `dual_numerator`. -/
def dual (q c : Patch α) (a : α) : α := a * pairing q c - 12 * a * a

/-- The relative test of `verify_rt0_repair` for a factor over `RT0_FACTOR_SCALE` and a signed
amplitude, without the word bounds of `u16` and `i32`. -/
def RelativePasses (q c : Patch ℤ) (factor amplitude : ℤ) : Prop :=
  mismatch q c * (256 * 256) ≤ factor * factor * max 0 (dual q c amplitude)

instance (q c : Patch ℤ) (factor amplitude : ℤ) :
    Decidable (RelativePasses q c factor amplitude) := by
  unfold RelativePasses
  infer_instance

/-- The circulation of the four children: `k` is added to the interface words lower-left north
and upper-left east and subtracted from lower-left east and lower-right north, on both faces of
each interface. Admission is kept (`admitted_shift`). -/
def shift (c : Patch α) (k : α) : Patch α :=
  ⟨c.coarse,
    { c.lower_left with east := c.lower_left.east - k, north := c.lower_left.north + k },
    { c.lower_right with west := c.lower_right.west - k, north := c.lower_right.north - k },
    { c.upper_right with west := c.upper_right.west + k, south := c.upper_right.south - k },
    { c.upper_left with east := c.upper_left.east + k, south := c.upper_left.south + k }⟩

/-- Every face lies in `[lo, hi]`. -/
def Patch.In (lo hi : ℤ) (c : Patch ℤ) : Prop :=
  ∀ x ∈ [c.coarse, c.lower_left, c.lower_right, c.upper_right, c.upper_left],
    lo ≤ x.west ∧ x.west ≤ hi ∧ lo ≤ x.east ∧ x.east ≤ hi ∧ lo ≤ x.south ∧ x.south ≤ hi ∧
      lo ≤ x.north ∧ x.north ≤ hi

/-- Every face of a rational patch lies in `[lo, hi]`. -/
def Patch.InQ (lo hi : ℤ) (c : Patch ℚ) : Prop :=
  ∀ x ∈ [c.coarse, c.lower_left, c.lower_right, c.upper_right, c.upper_left],
    (lo : ℚ) ≤ x.west ∧ x.west ≤ hi ∧ (lo : ℚ) ≤ x.east ∧ x.east ≤ hi ∧ (lo : ℚ) ≤ x.south ∧
      x.south ≤ hi ∧ (lo : ℚ) ≤ x.north ∧ x.north ≤ hi

/-- The nine exterior words lie in `[lo, hi]`. The sources are not constrained. -/
def Data.ExteriorIn (lo hi : ℤ) (d : Data) : Prop :=
  ∀ x ∈ [d.coarse_west, d.coarse_south, d.coarse_north, d.lower_right_east, d.upper_right_east,
    d.lower_left_south, d.lower_right_south, d.upper_left_north, d.upper_right_north],
    lo ≤ x ∧ x ≤ hi

/-- Bounds of `i32`. -/
def wordLo : ℤ := -2 ^ 31
def wordHi : ℤ := 2 ^ 31 - 1

theorem shift_zero (c : Patch α) : shift c 0 = c := by
  simp [shift]

theorem shift_shift (c : Patch α) (j k : α) : shift (shift c j) k = shift c (j + k) := by
  ext <;> simp only [shift] <;> ring

theorem admitted_shift {d : Data} {c : Patch α} (h : Admitted d c) (k : α) :
    Admitted d (shift c k) := by
  obtain ⟨h0, h1, h2, h3, h4, rest⟩ := h
  simp only [Admitted, shift, net] at *
  refine ⟨h0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h1]; ring
  · rw [← h2]; ring
  · rw [← h3]; ring
  · rw [← h4]; ring
  · obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, i0, i1, i2, i3, i4, i5⟩ := rest
    refine ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, i0, i1, ?_, ?_, ?_, ?_⟩
    · rw [i2]
    · rw [i3]
    · rw [i4]
    · rw [i5]

theorem cast_shift (c : Patch ℤ) (k : ℤ) : (shift c k).cast = shift c.cast (k : ℚ) := by
  simp [shift, Patch.cast, Patch.map, Faces.map]

theorem mismatch_cast (q c : Patch ℤ) : mismatch q.cast c.cast = ((mismatch q c : ℤ) : ℚ) := by
  simp [mismatch, cellForm, segment, Patch.cast, Patch.map, Faces.map]

theorem pairing_cast (q c : Patch ℤ) : pairing q.cast c.cast = ((pairing q c : ℤ) : ℚ) := by
  simp [pairing, Patch.cast, Patch.map, Faces.map]

theorem admitted_cast {d : Data} {c : Patch ℤ} (h : Admitted d c) : Admitted d c.cast := by
  simp only [Admitted, net, Patch.cast, Patch.map, Faces.map] at *
  obtain ⟨h0, h1, h2, h3, h4, e0, e1, e2, e3, e4, e5, e6, e7, e8, i0, i1, i2, i3, i4, i5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact_mod_cast h0 | exact_mod_cast h1 | exact_mod_cast h2 | exact_mod_cast h3
    | exact_mod_cast h4 | exact_mod_cast e0 | exact_mod_cast e1 | exact_mod_cast e2
    | exact_mod_cast e3 | exact_mod_cast e4 | exact_mod_cast e5 | exact_mod_cast e6
    | exact_mod_cast e7 | exact_mod_cast e8 | exact_mod_cast i0 | exact_mod_cast i1
    | exact_mod_cast i2 | exact_mod_cast i3 | exact_mod_cast i4 | exact_mod_cast i5

end Navier.HangingFaceFlux.WordLattice
