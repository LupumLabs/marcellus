import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessPacked

/-! Bounded, zero-extended signed coefficient vectors for kernel replay. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessDigits

/-- One little-endian vector. The lane encoding is offset binary with `width` bits. -/
structure Vector where
  size : ℕ
  width : ℕ
  data : ℕ
  positive : 0 < width

def Vector.at (v : Vector) (i : ℕ) : ℤ :=
  if i < v.size then packedMantissa v.data v.width i else 0

theorem Vector.outside (v : Vector) (i : ℕ) (h : v.size ≤ i) : v.at i = 0 := by
  simp [Vector.at, not_lt.mpr h]

/-- Extract a shape-checked run from the declared support. -/
def Vector.slice (v : Vector) (first size : ℕ) (_ : first+size ≤ v.size) : Vector :=
  ⟨size, v.width, v.data >>> (v.width*first), v.positive⟩

theorem Vector.slice_at (v : Vector) (first size : ℕ) (h : first+size ≤ v.size) (i : ℕ)
    (hi : i < size) : (v.slice first size h).at i = v.at (first+i) := by
  have hb : first+i < v.size := by omega
  simp [Vector.slice, Vector.at, hi, hb, packedMantissa, Nat.mul_add, Nat.shiftRight_add]

theorem Vector.within (v : Vector) (n : ℕ) :
    WitnessPacked.within (2^(v.width-1)) v.at n = true := by
  apply (WitnessPacked.within_iff ..).mpr
  intro i hi
  by_cases h : i < v.size
  · have hw : v.width-1+1 = v.width := by have := v.positive; omega
    have hb := (WitnessPacked.within_iff ..).mp
      (WitnessPacked.within_mantissa v.data (v.width-1) v.size) i h
    rw [hw] at hb
    simpa [Vector.at, h] using hb
  · simp [Vector.at, h]

/-- Compare an executable prefix without constructing a list of finite indices. -/
def all (p : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec true (fun i ok => ok && p i) n

theorem all_iff (p : ℕ → Bool) (n : ℕ) : all p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [all]
  | succ n ih =>
    change (all p n && p n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, hlast⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hn | rfl
      · exact h i hn
      · exact hlast
    · intro h
      exact ⟨fun i hi => h i (hi.trans (Nat.lt_succ_self n)), h n (Nat.lt_succ_self n)⟩

theorem prefix_eq (n : ℕ) (a b : ℕ → ℤ) (h : all (fun i => a i == b i) n = true)
    (i : ℕ) (hi : i < n) : a i = b i := by
  simpa using (all_iff ..).mp h i hi

theorem Vector.eq_of_same_prefix {u v : Vector} (hsize : u.size = v.size)
    (h : all (fun i => u.at i == v.at i) u.size = true) : u.at = v.at := by
  funext i
  by_cases hi : i < u.size
  · exact prefix_eq _ _ _ h _ hi
  · rw [u.outside i (Nat.le_of_not_lt hi), v.outside i (hsize ▸ Nat.le_of_not_lt hi)]

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessDigits
