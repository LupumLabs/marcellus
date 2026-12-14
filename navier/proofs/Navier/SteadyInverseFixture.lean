import Navier.Arithmetic.FourierInverse

/-!
# Fixed Fourier profile of the archived cyclic-sine inverse

The coordinate order is wavevector lexicographic, with the zero wave deleted,
and then vector component. The stored inverse is row-major.
-/

namespace Navier.SteadyInverseFixture

open FiniteFourierInverseReplay

abbrev Mode := Fin 124
abbrev Coordinate := Mode × Fin 3
abbrev Wave := Fin 3 → ℤ

def coordinateIndex (i : Coordinate) : Fin 372 :=
  ⟨i.1.val * 3 + i.2.val, by have := i.1.isLt; have := i.2.isLt; omega⟩

def coordinateAt (i : Fin 372) : Coordinate :=
  (⟨i.val / 3, by omega⟩, ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩)

@[simp] theorem coordinateAt_index (i : Coordinate) : coordinateAt (coordinateIndex i) = i := by
  rcases i with ⟨m, c⟩
  apply Prod.ext <;> apply Fin.ext <;>
    simp only [coordinateIndex, coordinateAt] <;> omega

@[simp] theorem coordinateIndex_at (i : Fin 372) : coordinateIndex (coordinateAt i) = i := by
  apply Fin.ext
  simp only [coordinateIndex, coordinateAt]
  omega

def wave (mode : Mode) (axis : Fin 3) : ℤ :=
  let ordinal := if mode.val < 62 then mode.val else mode.val + 1
  let stride := 5 ^ (2 - axis.val)
  ((ordinal / stride % 5 : ℕ) : ℤ) - 2

def modeWeight (k : Mode) : ℤ := ∑ i, wave k i ^ 2

theorem modeWeight_pos : ∀ k : Mode, 0 < modeWeight k := by decide

theorem modeWeight_mul_quotient :
    ∀ k : Mode, (360 / modeWeight k) * modeWeight k = (360 : ℤ) := by decide

theorem wave_rev_apply : ∀ (k : Mode) (i : Fin 3), wave k.rev i = -wave k i := by decide

def weight (i : Coordinate) : ℕ := (modeWeight i.1).toNat

theorem weight_pos (i : Coordinate) : 0 < weight i := by
  have := modeWeight_pos i.1
  unfold weight
  omega

theorem weight_dvd (i : Coordinate) : weight i ∣ 360 := by
  suffices h : ∀ m : Mode, (modeWeight m).toNat ∣ 360 from h i.1
  decide

def integerLeray (k : Mode) : Matrix (Fin 3) (Fin 3) ℤ := fun i j =>
  (if i = j then 360 else 0) - (360 / modeWeight k) * wave k i * wave k j

def sineSign (positive : Bool) : ℤ := if positive then 1 else -1

def shift (c : Fin 3) (positive : Bool) : Wave := fun i =>
  if i = c + 2 then sineSign positive else 0

def integerCoupling (k : Mode) (c : Fin 3) (positive : Bool) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => sineSign positive *
    ((if i = j then wave k c else 0) + if i = c then shift c positive j else 0)

/-- The common denominator is `2 · 360²`, one factor 360 for each Leray symbol. -/
def jacobianBlockNumerator (out k : Mode) : Matrix (Fin 3) (Fin 3) ℤ :=
  (if out = k then (259200 * modeWeight k) • (1 : Matrix (Fin 3) (Fin 3) ℤ) else 0) +
    ∑ c : Fin 3, ∑ positive : Bool,
      if wave out = wave k + shift c positive then
        integerLeray out * integerCoupling k c positive * integerLeray k
      else 0

def jacobianNumerator : Matrix Coordinate Coordinate ℤ := fun i j =>
  jacobianBlockNumerator i.1 j.1 i.2 j.2

theorem wave_injective : Function.Injective wave := by
  intro k l h
  have h₀ := congrFun h (0 : Fin 3)
  have h₁ := congrFun h (1 : Fin 3)
  have h₂ := congrFun h (2 : Fin 3)
  apply Fin.ext
  simp only [wave] at h₀ h₁ h₂
  norm_num at h₀ h₁ h₂
  split_ifs at h₀ h₁ h₂ <;> omega

theorem wave_ne_zero (m : Mode) : wave m ≠ 0 := by
  intro h
  have hz : modeWeight m = 0 := by simp [modeWeight, h]
  exact (modeWeight_pos m).ne' hz

abbrev CachedMatrix := Vector (Vector ℤ 372) 372

/-- Materialize an integer matrix once for exact executable replay. -/
def cacheMatrix (M : Matrix Coordinate Coordinate ℤ) : CachedMatrix :=
  Vector.ofFn fun i => Vector.ofFn fun j => M (coordinateAt i) (coordinateAt j)

def cachedEntry (rows : CachedMatrix) : Matrix Coordinate Coordinate ℤ :=
  fun i j => (rows[(coordinateIndex i).val])[(coordinateIndex j).val]

@[simp] theorem cachedEntry_cacheMatrix (M : Matrix Coordinate Coordinate ℤ) :
    cachedEntry (cacheMatrix M) = M := by
  funext i j
  simp [cachedEntry, cacheMatrix]

/-- Cache the nonzero support of each column before multiplying by the inverse candidate. -/
def cacheSparseProduct (P H : Matrix Coordinate Coordinate ℤ) : CachedMatrix :=
  let columns := Vector.ofFn fun j : Fin 372 =>
    Finset.univ.filter fun i => H i (coordinateAt j) ≠ 0
  cacheMatrix fun i j => ∑ k ∈ columns[(coordinateIndex j).val], P i k * H k j

@[simp] theorem cachedEntry_cacheSparseProduct (P H : Matrix Coordinate Coordinate ℤ) :
    cachedEntry (cacheSparseProduct P H) = P * H := by
  funext i j
  simp only [cacheSparseProduct, cachedEntry_cacheMatrix, Vector.getElem_ofFn,
    Matrix.mul_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : H k j = 0 <;> simp [h]

def inverseScale : ℕ := 2 ^ 30

def archiveBytes : ℕ := 16 + 4 * 372 * 372

/-- Little-endian value with zero extension. Validate the field length separately. -/
def readLE (raw : ByteArray) (start width : ℕ) : ℕ :=
  (List.range width).foldl (fun total i =>
    total + (raw[start + i]?.getD 0).toNat * 256 ^ i) 0

abbrev hasCanonicalHeader (raw : ByteArray) : Prop :=
  16 ≤ raw.size ∧ readLE raw 0 4 = 2 ∧ readLE raw 4 4 = 372 ∧ readLE raw 8 8 = inverseScale

theorem short_header {raw : ByteArray} (short : raw.size < 16) : ¬ hasCanonicalHeader raw :=
  fun h => (Nat.not_le_of_gt short) h.1

-- The high scale bytes are zero. A truncated but otherwise valid prefix still fails.
private def headerExample : ByteArray :=
  ⟨#[2, 0, 0, 0, 116, 1, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0]⟩

#guard decide (hasCanonicalHeader headerExample)
#guard (List.range 16).all fun n => !decide (hasCanonicalHeader (headerExample.extract 0 n))
#guard !decide (hasCanonicalHeader (headerExample.set! 8 1))

structure Archive where
  raw : ByteArray
  size_eq : raw.size = archiveBytes
  header : hasCanonicalHeader raw

def decode (raw : ByteArray) : Except String Archive :=
  if size_eq : raw.size = archiveBytes then
    if header : hasCanonicalHeader raw then
      .ok ⟨raw, size_eq, header⟩
    else .error "unexpected cutoff, dimension or inverse scale"
  else .error "unexpected inverse payload size"

def Archive.numerator (archive : Archive) : Matrix Coordinate Coordinate ℤ := fun i j =>
  let offset := 16 + 4 * ((coordinateIndex i).val * 372 + (coordinateIndex j).val)
  let unsigned := readLE archive.raw offset 4
  if unsigned < 2 ^ 31 then (unsigned : ℤ) else (unsigned : ℤ) - 2 ^ 32

def Archive.scan (archive : Archive) : Bounds :=
  let candidate := cacheMatrix archive.numerator
  let jacobian := cacheMatrix jacobianNumerator
  let product := cacheSparseProduct (cachedEntry candidate) (cachedEntry jacobian)
  let remainders := cacheMatrix fun i j =>
    (Q : ℤ) * (D : ℤ) * (if i = j then 1 else 0) - cachedEntry product i j
  scanEntries (fun i j => (cachedEntry remainders i j).natAbs * weight i * (W / weight j))
    (inverseEntry (cachedEntry candidate) weight)

theorem Archive.scan_eq (archive : Archive) :
    archive.scan = scanBounds archive.numerator jacobianNumerator weight := by
  simp only [Archive.scan, cachedEntry_cacheMatrix, cachedEntry_cacheSparseProduct,
    Matrix.mul_apply, scanBounds]
  rfl

theorem Archive.replay_of_scan (archive : Archive)
    (he : archive.scan.residualPass) (ha : archive.scan.inversePass) :
    Replay archive.numerator jacobianNumerator weight archive.scan := by
  rw [archive.scan_eq] at he ha ⊢
  exact replay_of_scanBounds _ _ _ weight_pos weight_dvd he ha

structure CheckedArchive (archive : Archive) where
  bounds : Bounds
  replay : Replay archive.numerator jacobianNumerator weight bounds

/-- Recompute the exact row and column bounds and check both finite comparisons. -/
def Archive.check (archive : Archive) : Option (CheckedArchive archive) :=
  let bounds := archive.scan
  if h : bounds.residualPass ∧ bounds.inversePass then
    some ⟨bounds, archive.replay_of_scan h.1 h.2⟩
  else none

end Navier.SteadyInverseFixture
