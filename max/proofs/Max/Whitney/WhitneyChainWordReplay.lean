import Max.Whitney.WhitneyChainKernelEval
import Max.Whitney.WhitneyChainKernelSoundness
import Max.Whitney.WhitneyPatchChartReplay

/-! Bind the captured slice operations to the exact entries of the registered blocks. -/

namespace Max.WhitneyChainWordReplay

open Aeneas Aeneas.Std Result Matrix
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel (Rational)
open WhitneyChainKernelSoundness (entry dotValue energyValue checked_dot_sound
  energy_from_sound balanced_column_sound)
open WhitneyChainKernelEval (dotRun energyRun balanceRun)
open EllipsoidCurlVerifiedChecks (Exact)
open EllipsoidCurlReplay (ReplayVec ReplayMat)

set_option autoImplicit false

private structure Packed {n : ℕ} (f : Fin n → ℚ) where
  value : ∀ i, Exact (f i)
  bounded : n ≤ Usize.max

private def pack {n : ℕ} {f : Fin n → ℚ} (words : ReplayVec f) : Option (Packed f) := do
  if h : n ≤ UScalar.cMax .Usize then
    have bound : n ≤ Usize.max := by
      simpa [UScalar.rMax, Usize.rMax, Usize.max, Usize.numBits] using
        h.trans (UScalar.cMax_le_rMax .Usize)
    return ⟨← WhitneyPatchChartReplay.collect words, bound⟩
  else none

private def Packed.slice {n : ℕ} {f : Fin n → ℚ} (p : Packed f) : Slice Rational :=
  ⟨List.ofFn fun i => (p.value i).word, by simpa using p.bounded⟩

@[simp] private theorem Packed.length {n : ℕ} {f : Fin n → ℚ} (p : Packed f) :
    p.slice.length = n := by
  simp [Packed.slice, Slice.length]

@[simp] private theorem Packed.get {n : ℕ} {f : Fin n → ℚ} (p : Packed f) (i : Fin n) :
    entry p.slice i.val = f i := by
  simp [entry, Packed.slice, i.isLt, (p.value i).exact]

private theorem dotValue_eq {m n : ℕ} {left : Fin m → ℚ} {right x : Fin n → ℚ}
    (l : Packed left) (r : Packed right) (offset stride : ℕ) (index : Fin n → Fin m)
    (location : ∀ i, offset + i.val * stride = (index i).val) (values : ∀ i, left (index i) = x i) :
    dotValue l.slice offset stride r.slice = x ⬝ᵥ right := by
  rw [dotValue, Packed.length, ← Fin.sum_univ_eq_sum_range, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [location i, l.get, values i, r.get]

private def strided {m n : ℕ} {left : Fin m → ℚ} {right x : Fin n → ℚ}
    (l : Packed left) (r : Packed right) (offset stride : Usize) (index : Fin n → Fin m)
    (location : ∀ i, offset.val + i.val * stride.val = (index i).val)
    (values : ∀ i, left (index i) = x i) : Option (Exact (x ⬝ᵥ right)) :=
  let run := dotRun l.slice offset stride r.slice
  match h : run.val with
  | ok (some out) =>
    have addresses : ∀ i < r.slice.length, offset.val + i * stride.val < l.slice.length := by
      simp only [Packed.length]
      intro i hi
      rw [location ⟨i, hi⟩]
      exact (index ⟨i, hi⟩).isLt
    let spec := checked_dot_sound l.slice offset stride r.slice addresses (run.property.symm.trans h)
    some ⟨out, spec.1, spec.2.trans (dotValue_eq l r offset.val stride.val index location values)⟩
  | _ => none

/-- Replay one contiguous row in the same order as the Rust verifier. -/
def dot {n : ℕ} {x y : Fin n → ℚ} (left : ReplayVec x) (right : ReplayVec y) :
    Option (Exact (x ⬝ᵥ y)) := do
  strided (← pack left) (← pack right) 0#usize 1#usize id (by simp) (fun _ => rfl)

private def flat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : Fin (m * n) → ℚ :=
  fun i => let (r, c) := finProdFinEquiv.symm i; A r c

private def packMatrix {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} (words : ReplayMat A) :
    Option (Packed (flat A)) :=
  pack fun i => words (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

private theorem flat_at {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) (j : Fin n) :
    flat A (finProdFinEquiv (i, j)) = A i j := by
  simp [flat]

/-- Replay a column from row-major storage using the matrix width as stride. -/
def columnDot {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {x : Fin m → ℚ}
    (matrix : ReplayMat A) (column : Fin n) (right : ReplayVec x) :
    Option (Exact ((fun i => A i column) ⬝ᵥ x)) := do
  let l ← packMatrix matrix
  let r ← pack right
  if hn : n ≤ UScalar.cMax .Usize then
    let offset := Usize.ofNat column.val (column.isLt.le.trans hn)
    let stride := Usize.ofNat n hn
    strided l r offset stride (fun i => finProdFinEquiv (i, column))
      (by intro i; simp [offset, stride, finProdFinEquiv, Nat.mul_comm])
      (fun i => flat_at A i column)
  else none

private theorem energyValue_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} {x : Fin n → ℚ}
    (l : Packed (flat A)) (r : Packed x) :
    energyValue l.slice r.slice = x ⬝ᵥ (A *ᵥ x) := by
  rw [energyValue, Packed.length, ← Fin.sum_univ_eq_sum_range, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [r.get]
  congr 1
  exact dotValue_eq l r (i.val * n) 1 (fun j => finProdFinEquiv (i, j))
    (by intro j; simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm])
    (fun j => flat_at A i j)

/-- Continue the captured energy accumulator with all rows of the next block. -/
def energyFrom {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} {x : Fin n → ℚ} {base : ℚ}
    (initial : Exact base) (gram : ReplayMat A) (field : ReplayVec x) :
    Option (Exact (base + x ⬝ᵥ (A *ᵥ x))) := do
  let a ← packMatrix gram
  let z ← pack field
  let run := energyRun initial.word a.slice z.slice
  match h : run.val with
  | ok (some out) =>
    let spec := energy_from_sound initial.word a.slice z.slice initial.valid (by simp)
      (run.property.symm.trans h)
    some ⟨out, spec.1, by simpa only [initial.exact, energyValue_eq a z] using spec.2⟩
  | _ => none

/-- Check the stationarity row with the net outgoing-minus-incoming reaction. -/
def balance {a w r : ℚ} (action : Exact a) (work : Exact w) (reaction : Exact r) :
    Option (PLift (a = w + r)) :=
  let run := balanceRun action.word work.word reaction.word
  match h : run.val with
  | ok (some true) => some ⟨by
    simpa only [action.exact, work.exact, reaction.exact] using
      balanced_column_sound work.valid reaction.valid (run.property.symm.trans h)⟩
  | _ => none

end Max.WhitneyChainWordReplay
