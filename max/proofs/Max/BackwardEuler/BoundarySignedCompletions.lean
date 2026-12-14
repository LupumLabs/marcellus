import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The signed passive paths have two original coordinates per vertex. Finite indices are
zero-based, so the changed seam has left endpoint `2 * m - 2`. All energies use the
unit Euclidean metric in these coordinates. -/

namespace Max.BoundarySignedCompletions

open Finset
open scoped BigOperators

set_option autoImplicit false

noncomputable section

abbrev Channel (n : ℕ) := Fin n → ℝ
abbrev Pair (n : ℕ) := Channel n × Channel n
abbrev Port (n : ℕ) := Sum (Fin n) (Fin n)

def coordinate {n : ℕ} (x : Pair n) : Port n → ℝ := Sum.elim x.1 x.2

def channelEnergy {n : ℕ} (u : Channel n) : ℝ := ∑ i, (u i) ^ 2

def energy {n : ℕ} (x : Pair n) : ℝ := ∑ i, (coordinate x i) ^ 2

theorem energy_channels {n : ℕ} (x : Pair n) :
    energy x = channelEnergy x.1 + channelEnergy x.2 := by
  simp [energy, channelEnergy, Fintype.sum_sum_type, coordinate]

def dot {n : ℕ} (x y : Pair n) : ℝ := ∑ i, coordinate x i * coordinate y i

private theorem dot_channels {n : ℕ} (x y : Pair n) :
    dot x y = (∑ i, x.1 i * y.1 i) + ∑ i, x.2 i * y.2 i := by
  simp [dot, Fintype.sum_sum_type, coordinate]

private theorem dot_self {n : ℕ} (x : Pair n) : dot x x = energy x := by
  simp [dot, energy, pow_two]

private theorem dot_sq_le {n : ℕ} (x y : Pair n) :
    (dot x y) ^ 2 ≤ energy x * energy y :=
  Finset.sum_mul_sq_le_sq_mul_sq univ (coordinate x) (coordinate y)

def vertices (m : ℕ) : ℕ := m ^ 2

def cutoff (m : ℕ) : ℕ := 2 * m - 1

private theorem vertices_pos {m : ℕ} (hm : 2 ≤ m) : 0 < vertices m := by
  unfold vertices
  positivity

def firstVertex {m : ℕ} (hm : 2 ≤ m) : Fin (vertices m) := ⟨0, vertices_pos hm⟩

def lastVertex {m : ℕ} (hm : 2 ≤ m) : Fin (vertices m) :=
  ⟨vertices m - 1, by have := vertices_pos hm; omega⟩

/-- The product of signs to the left of a vertex. -/
def prefixSign (m : ℕ) (negative : Bool) (i : Fin (vertices m)) : ℝ :=
  if negative ∧ cutoff m ≤ i.val then -1 else 1

/-- Sign of the seam to the right of its left endpoint. -/
def seamSign (m : ℕ) (negative : Bool) (i : Fin (vertices m)) : ℝ :=
  if negative ∧ i.val + 1 = cutoff m then -1 else 1

private theorem prefixSign_sq (m : ℕ) (negative : Bool) (i : Fin (vertices m)) :
    (prefixSign m negative i) ^ 2 = 1 := by
  unfold prefixSign
  split <;> norm_num

private theorem seamSign_sq (m : ℕ) (negative : Bool) (i : Fin (vertices m)) :
    (seamSign m negative i) ^ 2 = 1 := by
  unfold seamSign
  split <;> norm_num

private theorem prefixSign_first {m : ℕ} (hm : 2 ≤ m) (negative : Bool) :
    prefixSign m negative (firstVertex hm) = 1 := by
  have h : ¬ cutoff m ≤ (firstVertex hm).val := by
    change ¬ (2 * m - 1 ≤ 0)
    omega
  simp [prefixSign, h]

theorem seamSign_prefixSign (m : ℕ) (negative : Bool) (i : Fin (vertices m))
    (hi : i.val + 1 < vertices m) :
    seamSign m negative i = prefixSign m negative i * prefixSign m negative ⟨i.val + 1, hi⟩ := by
  cases negative
  · simp [seamSign, prefixSign]
  · simp only [seamSign, prefixSign, true_and]
    split_ifs <;> norm_num <;> omega

/-- The original vertex-owned residual rows, with a zero value beyond the last vertex. -/
def defect (m : ℕ) (negative : Bool) (x : Pair (vertices m)) : Pair (vertices m) :=
  (fun i => x.1 i -
    if hi : i.val + 1 < vertices m then seamSign m negative i * x.1 ⟨i.val + 1, hi⟩ else 0, x.2)

def target {m : ℕ} (hm : 2 ≤ m) (x : Pair (vertices m)) : ℝ :=
  x.1 (firstVertex hm) / (m : ℝ) + x.2 (firstVertex hm) / 2

private theorem defect_zero (m : ℕ) (negative : Bool) :
    defect m negative 0 = 0 := by
  apply Prod.ext
  · funext i
    change 0 - (if hi : i.val + 1 < vertices m then seamSign m negative i * 0 else 0) = 0
    split <;> simp
  · rfl

private def suffix (n k : ℕ) : Finset (Fin n) := univ.filter (fun i => k ≤ i.val)

private def tailSum {n : ℕ} (f : Channel n) (k : ℕ) : ℝ := ∑ i ∈ suffix n k, f i

private theorem suffix_card (n k : ℕ) : (suffix n k).card = n - k := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (p := fun i => i.val < k)
  simp only [not_lt, Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at h
  unfold suffix
  omega

private theorem tailSum_step {n : ℕ} (f : Channel n) (i : Fin n) :
    tailSum f i.val = f i + tailSum f (i.val + 1) := by
  have h : i ∉ suffix n (i.val + 1) := by simp [suffix]
  unfold tailSum
  rw [← sum_insert h]
  congr 1
  ext j
  simp only [suffix, mem_filter, mem_univ, true_and, mem_insert]
  rw [Fin.ext_iff]
  omega

private theorem tailSum_end {n k : ℕ} (f : Channel n) (h : n ≤ k) :
    tailSum f k = 0 := by
  unfold tailSum
  have he : suffix n k = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hi' : k ≤ i.val := (Finset.mem_filter.mp hi).2
    have := i.isLt
    omega
  rw [he, sum_empty]

/-- Back substitution expressed by a signed suffix sum. -/
def solve (m : ℕ) (negative : Bool) (b : Pair (vertices m)) : Pair (vertices m) :=
  (fun i => prefixSign m negative i *
    tailSum (fun j => prefixSign m negative j * b.1 j) i.val, b.2)

theorem defect_solve (m : ℕ) (negative : Bool) (b : Pair (vertices m)) :
    defect m negative (solve m negative b) = b := by
  apply Prod.ext
  · funext i
    simp only [defect, solve]
    rw [tailSum_step _ i]
    split
    · rename_i hi
      rw [seamSign_prefixSign m negative i hi]
      let p := prefixSign m negative i
      let q := prefixSign m negative ⟨i.val + 1, hi⟩
      let z := tailSum (fun j => prefixSign m negative j * b.1 j) (i.val + 1)
      change p * (p * b.1 i + z) - p * q * (q * z) = b.1 i
      have hp : p ^ 2 = 1 := prefixSign_sq m negative i
      have hq : q ^ 2 = 1 := prefixSign_sq m negative _
      calc
        _ = p ^ 2 * b.1 i + p * (1 - q ^ 2) * z := by ring
        _ = _ := by rw [hp, hq]; ring
    · rename_i hi
      rw [tailSum_end _ (by omega : vertices m ≤ i.val + 1)]
      simp only [add_zero, sub_zero, ← mul_assoc, ← pow_two, prefixSign_sq, one_mul]
  · rfl

theorem defect_bijective (m : ℕ) (negative : Bool) :
    Function.Bijective (defect m negative) := by
  refine ⟨?_, Function.RightInverse.surjective (fun b => defect_solve m negative b)⟩
  intro x y hxy
  apply Prod.ext
  · funext i
    have hpoint (j : Fin (vertices m)) : (defect m negative x).1 j = (defect m negative y).1 j :=
      congrArg (fun b : Pair (vertices m) => b.1 j) hxy
    have all : ∀ d (j : Fin (vertices m)), vertices m - j.val = d → x.1 j = y.1 j := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro j hj
        specialize hpoint j
        simp only [defect] at hpoint
        by_cases hn : j.val + 1 < vertices m
        · simp only [dif_pos hn] at hpoint
          rw [ih (vertices m - (j.val + 1)) (by omega) ⟨j.val + 1, hn⟩ rfl] at hpoint
          exact sub_left_injective hpoint
        · simpa [dif_neg hn] using hpoint
    exact all _ i rfl
  · have hsecond := congrArg (fun b : Pair (vertices m) => b.2) hxy
    exact hsecond

/-- The recovered state obeys the actual bidiagonal inverse recurrence. -/
theorem solve_recurrence (m : ℕ) (negative : Bool) (b : Pair (vertices m))
    (i : Fin (vertices m)) :
    (solve m negative b).1 i = b.1 i +
      if hi : i.val + 1 < vertices m then
        seamSign m negative i * (solve m negative b).1 ⟨i.val + 1, hi⟩ else 0 := by
  have h := congrArg (fun z : Pair (vertices m) => z.1 i) (defect_solve m negative b)
  exact sub_eq_iff_eq_add.mp h

private theorem solve_defect (m : ℕ) (negative : Bool) (x : Pair (vertices m)) :
    solve m negative (defect m negative x) = x :=
  (defect_bijective m negative).1 (defect_solve m negative (defect m negative x))

def unitAt {n : ℕ} (j : Fin n) (a : ℝ) : Channel n :=
  fun i => if i = j then a else 0

private theorem channelEnergy_unitAt {n : ℕ} (j : Fin n) (a : ℝ) :
    channelEnergy (unitAt j a) = a ^ 2 := by
  simp [channelEnergy, unitAt, apply_ite (fun y : ℝ => y ^ 2)]

private theorem channelEnergy_zero (n : ℕ) : channelEnergy (0 : Channel n) = 0 := by
  simp [channelEnergy]

/-- The full row on the original residual coordinates. -/
def fullRow {m : ℕ} (hm : 2 ≤ m) (negative : Bool) : Pair (vertices m) :=
  (fun i => prefixSign m negative i / (m : ℝ), unitAt (firstVertex hm) (1 / 2))

theorem target_solve {m : ℕ} (hm : 2 ≤ m) (negative : Bool) (b : Pair (vertices m)) :
    target hm (solve m negative b) = dot (fullRow hm negative) b := by
  rw [dot_channels]
  simp only [target, solve, fullRow, prefixSign_first, one_mul]
  have h : suffix (vertices m) (firstVertex hm).val = univ := by simp [firstVertex, suffix]
  have hs : (∑ i, unitAt (firstVertex hm) (1 / 2) i * b.2 i) =
      1 / 2 * b.2 (firstVertex hm) := by simp [unitAt, ite_mul]
  simp only [tailSum, h, hs]
  rw [div_eq_mul_inv, Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · ring

theorem full_factor {m : ℕ} (hm : 2 ≤ m) (negative : Bool) (x : Pair (vertices m)) :
    target hm x = dot (fullRow hm negative) (defect m negative x) := by
  rw [← target_solve, solve_defect]

private theorem fullRow_energy {m : ℕ} (hm : 2 ≤ m) (negative : Bool) :
    energy (fullRow hm negative) = 5 / 4 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [energy_channels]
  change channelEnergy (fun i => prefixSign m negative i / (m : ℝ)) +
    channelEnergy (unitAt (firstVertex hm) (1 / 2)) = 5 / 4
  rw [channelEnergy_unitAt]
  simp only [channelEnergy, div_pow, prefixSign_sq, sum_const, nsmul_eq_mul]
  rw [card_univ, Fintype.card_fin, vertices, Nat.cast_pow]
  field_simp
  ring

/-- The exact squared Euclidean gain, attained on the full row itself as a residual. -/
theorem full_squared_gain {m : ℕ} (hm : 2 ≤ m) (negative : Bool) :
    IsLeast {g : ℝ | ∀ x, (target hm x) ^ 2 ≤ g * energy (defect m negative x)} (5 / 4) := by
  refine ⟨?_, ?_⟩
  · intro x
    rw [full_factor hm negative, ← fullRow_energy hm negative]
    exact dot_sq_le _ _
  · intro g hg
    have h := hg (solve m negative (fullRow hm negative))
    rw [target_solve, dot_self, defect_solve, fullRow_energy] at h
    nlinarith

private theorem vertices_split {m : ℕ} (hm : 2 ≤ m) :
    vertices m = (m - 1) ^ 2 + cutoff m := by
  have hm' : m - 1 + 1 = m := by omega
  have hc : cutoff m = 2 * (m - 1) + 1 := by unfold cutoff; omega
  calc
    vertices m = (m - 1 + 1) ^ 2 := by rw [hm', vertices]
    _ = (m - 1) ^ 2 + (2 * (m - 1) + 1) := by ring
    _ = _ := by rw [hc]

private theorem shared_count {m : ℕ} (hm : 2 ≤ m) :
    ((suffix (vertices m) (cutoff m)).card : ℝ) = ((m : ℝ) - 1) ^ 2 := by
  have hcount : (suffix (vertices m) (cutoff m)).card = (m - 1) ^ 2 := by
    rw [suffix_card, vertices_split hm, Nat.add_sub_cancel]
  rw [hcount, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]

/-- The shared original residual, supported on the one-based vertices `2*m` through `m^2`. -/
def sharedResidual (m : ℕ) : Pair (vertices m) :=
  (fun i => if cutoff m ≤ i.val then 1 / ((m : ℝ) - 1) else 0, 0)

theorem shared_residual_unit {m : ℕ} (hm : 2 ≤ m) : energy (sharedResidual m) = 1 := by
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [energy_channels]
  change channelEnergy (sharedResidual m).1 + channelEnergy (0 : Channel (vertices m)) = 1
  rw [channelEnergy_zero, add_zero]
  simp only [sharedResidual, channelEnergy,
    apply_ite (fun y : ℝ => y ^ 2), zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [← Finset.sum_filter, ← suffix, sum_const, nsmul_eq_mul, shared_count hm]
  field_simp

theorem shared_target {m : ℕ} (hm : 2 ≤ m) (negative : Bool) :
    target hm (solve m negative (sharedResidual m)) =
      (if negative then -1 else 1) * (((m : ℝ) - 1) / (m : ℝ)) := by
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [target_solve, dot_channels]
  simp only [fullRow, sharedResidual, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
  have heq (i : Fin (vertices m)) :
      prefixSign m negative i / (m : ℝ) *
        (if cutoff m ≤ i.val then 1 / ((m : ℝ) - 1) else 0) =
      if cutoff m ≤ i.val then
        (if negative then (-1 : ℝ) else 1) / (m : ℝ) * (1 / ((m : ℝ) - 1)) else 0 := by
    by_cases hi : cutoff m ≤ i.val <;> simp [prefixSign, hi]
  simp only [heq]
  rw [← Finset.sum_filter, ← suffix, sum_const, nsmul_eq_mul, shared_count hm]
  field_simp

def mask {n : ℕ} (keep : Fin n → Prop) [DecidablePred keep] (b : Pair n) : Pair n :=
  (fun i => if keep i then b.1 i else 0, fun i => if keep i then b.2 i else 0)

def retain {n : ℕ} (k : ℕ) (b : Pair n) : Pair n := mask (fun i => i.val < k) b

/-- First `k` vertex-owned original rows, their incident seam signs, and the readout.
The coordinate conventions and Euclidean metrics are shared by construction. -/
structure Record (n : ℕ) where
  rows : Pair n → Pair n
  seams : Channel n
  readout : Pair n → ℝ

def record {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (negative : Bool) : Record (vertices m) :=
  ⟨fun x => retain k (defect m negative x),
    fun i => if i.val < k ∧ i.val + 1 < vertices m then seamSign m negative i else 0, target hm⟩

theorem record_agreement {m k : ℕ} (hm : 2 ≤ m) (h : k < cutoff m) :
    record hm k false = record hm k true := by
  have hs (i : Fin (vertices m)) (hi : i.val < k) :
      seamSign m false i = seamSign m true i := by
    have hne : i.val + 1 ≠ cutoff m := by omega
    simp [seamSign, hne]
  have hrows : (fun x => retain k (defect m false x)) =
      (fun x => retain k (defect m true x)) := by
    funext x
    apply Prod.ext
    · funext i
      simp only [retain, mask]
      split
      · rename_i hi
        simp only [defect, hs i hi]
      · rfl
    · rfl
  have hseams : (fun i : Fin (vertices m) => if i.val < k ∧ i.val + 1 < vertices m then
        seamSign m false i else 0) =
      (fun i : Fin (vertices m) => if i.val < k ∧ i.val + 1 < vertices m then
        seamSign m true i else 0) := by
    funext i
    split
    · rename_i hi
      exact hs i hi.1
    · rfl
  unfold record
  rw [hrows, hseams]

theorem common_prediction_error {m : ℕ} (hm : 2 ≤ m) (prediction : ℝ) :
    ((m : ℝ) - 1) / (m : ℝ) ≤
      max |target hm (solve m false (sharedResidual m)) - prediction|
          |target hm (solve m true (sharedResidual m)) - prediction| := by
  rw [shared_target hm false, shared_target hm true]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
  by_cases hp : 0 ≤ prediction
  · apply le_trans _ (le_max_right _ _)
    apply le_trans _ (neg_le_abs _)
    linarith
  · apply le_trans _ (le_max_left _ _)
    apply le_trans _ (le_abs_self _)
    linarith

/-- Any rule on the record and the entire original residual incurs the same obstruction. -/
theorem record_prediction_error {m k : ℕ} (hm : 2 ≤ m) (h : k < cutoff m)
    (predict : Record (vertices m) → Pair (vertices m) → ℝ) :
    ((m : ℝ) - 1) / (m : ℝ) ≤
      max |target hm (solve m false (sharedResidual m)) -
        predict (record hm k false) (defect m false (solve m false (sharedResidual m)))|
        |target hm (solve m true (sharedResidual m)) -
        predict (record hm k true) (defect m true (solve m true (sharedResidual m)))| := by
  rw [defect_solve, defect_solve, ← record_agreement hm h]
  exact common_prediction_error hm _

private def previous {n : ℕ} (i : Fin n) : Fin n :=
  ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩

/-- Connect the first port at a vertex to the second port at its right neighbor.
The two unpaired endpoints are locally terminated. -/
def mate {n : ℕ} : Port n → Port n
  | .inl i => if hi : i.val + 1 < n then .inr ⟨i.val + 1, hi⟩ else .inl i
  | .inr i => if 0 < i.val then .inl (previous i) else .inr i

theorem mate_involutive (n : ℕ) : Function.Involutive (@mate n) := by
  intro p
  cases p with
  | inl i =>
    by_cases hi : i.val + 1 < n
    · rw [mate, dif_pos hi]
      have hp : previous (⟨i.val + 1, hi⟩ : Fin n) = i := by
        apply Fin.ext
        simp [previous]
      simp [mate, hp]
    · simp [mate, hi]
  | inr i =>
    by_cases hi : 0 < i.val
    · have hv : (previous i).val + 1 = i.val := by simp [previous]; omega
      have hp : (previous i).val + 1 < n := hv ▸ i.isLt
      rw [mate, if_pos hi, mate, dif_pos hp]
      congr 1
      exact Fin.ext hv
    · simp [mate, hi]

private def returnSign (m : ℕ) (negative : Bool) : Port (vertices m) → ℝ
  | .inl i => if i.val + 1 < vertices m then seamSign m negative i else 1
  | .inr i => if 0 < i.val then seamSign m negative (previous i) else 1

private theorem returnSign_sq (m : ℕ) (negative : Bool) (i : Port (vertices m)) :
    returnSign m negative i ^ 2 = 1 := by
  cases i <;> simp [returnSign, apply_ite (fun a : ℝ => a ^ 2), seamSign_sq]

/-- The signed permutation implementing the registered nearest-neighbor seams. -/
def signedReturn (m : ℕ) (negative : Bool) (x : Pair (vertices m)) : Pair (vertices m) :=
  (fun i => returnSign m negative (.inl i) * coordinate x (mate (.inl i)),
   fun i => returnSign m negative (.inr i) * coordinate x (mate (.inr i)))

theorem return_energy (m : ℕ) (negative : Bool) (x : Pair (vertices m)) :
    energy (signedReturn m negative x) = energy x := by
  have h (p : Port (vertices m)) :
      (coordinate (signedReturn m negative x) p) ^ 2 = (coordinate x (mate p)) ^ 2 := by
    cases p <;>
      change (returnSign m negative _ * coordinate x (mate _)) ^ 2 = _ <;>
      rw [mul_pow, returnSign_sq, one_mul]
  simp only [energy, h]
  let p : Equiv.Perm (Port (vertices m)) := ⟨mate, mate, mate_involutive _, mate_involutive _⟩
  exact Equiv.sum_comp p
    (fun i => (coordinate x i) ^ 2)

/-- The root outputs the scalar target and routes the exterior input to its unpaired port.
Every other vertex copies its first incoming coordinate to its second outgoing port. -/
def openScatter {m : ℕ} (hm : 2 ≤ m) (z : ℝ × Pair (vertices m)) :
    ℝ × Pair (vertices m) :=
  (target hm z.2, (0, fun i => if i = firstVertex hm then z.1 else z.2.1 i))

def scatteringEnergy {n : ℕ} (z : ℝ × Pair n) : ℝ := z.1 ^ 2 + energy z.2

private theorem channelEnergy_split {n : ℕ} (j : Fin n) (u : Channel n) :
    channelEnergy u = (u j) ^ 2 + ∑ i ∈ univ.erase j, (u i) ^ 2 := by
  rw [channelEnergy, add_comm]
  exact (Finset.sum_erase_add _ _ (mem_univ j)).symm

theorem root_row_energy {m : ℕ} (hm : 2 ≤ m) :
    (1 / (m : ℝ)) ^ 2 + (1 / 2 : ℝ) ^ 2 ≤ 1 / 2 := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hd : (1 : ℝ) / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm'
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (1 : ℝ) / (m : ℝ)) hd 2
  linarith

private theorem target_contract {m : ℕ} (hm : 2 ≤ m) (x : Pair (vertices m)) :
    (target hm x) ^ 2 ≤ 1 / 2 * ((x.1 (firstVertex hm)) ^ 2 + (x.2 (firstVertex hm)) ^ 2) := by
  let u := x.1 (firstVertex hm)
  let v := x.2 (firstVertex hm)
  let c := (1 : ℝ) / (m : ℝ)
  calc
    (target hm x) ^ 2 = (c * u + 1 / 2 * v) ^ 2 := by dsimp [target, c, u, v]; ring
    _ ≤ (c ^ 2 + (1 / 2 : ℝ) ^ 2) * (u ^ 2 + v ^ 2) := by
      nlinarith [sq_nonneg (c * v - 1 / 2 * u)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (root_row_energy hm) (by positivity)

/-- Contractivity in the declared original exterior and interior Euclidean energies. -/
theorem child_contractive {m : ℕ} (hm : 2 ≤ m) (z : ℝ × Pair (vertices m)) :
    scatteringEnergy (openScatter hm z) ≤ scatteringEnergy z := by
  have hsecond :
      channelEnergy (openScatter hm z).2.2 =
        z.1 ^ 2 + ∑ i ∈ univ.erase (firstVertex hm), (z.2.1 i) ^ 2 := by
    rw [channelEnergy_split (firstVertex hm)]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp [openScatter, (Finset.mem_erase.mp hi).1]
  unfold scatteringEnergy
  rw [energy_channels, energy_channels, hsecond,
    channelEnergy_split (firstVertex hm) z.2.1, channelEnergy_split (firstVertex hm) z.2.2]
  change (target hm z.2) ^ 2 + (channelEnergy (0 : Channel (vertices m)) + _) ≤ _
  rw [channelEnergy_zero, zero_add]
  have htail : 0 ≤ ∑ i ∈ univ.erase (firstVertex hm), (z.2.2 i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith [target_contract hm z.2, sq_nonneg (z.2.1 (firstVertex hm)),
    sq_nonneg (z.2.2 (firstVertex hm))]

private theorem successor_ne_first {m : ℕ} (hm : 2 ≤ m) (i : Fin (vertices m))
    (hi : i.val + 1 < vertices m) : (⟨i.val + 1, hi⟩ : Fin (vertices m)) ≠ firstVertex hm := by
  intro he
  have hv := congrArg Fin.val he
  change i.val + 1 = 0 at hv
  omega

/-- Closing the signed seams gives the original defect \(I-U S_{ii}\). -/
theorem closed_defect {m : ℕ} (hm : 2 ≤ m) (negative : Bool) (x : Pair (vertices m)) :
    defect m negative x = x - signedReturn m negative (openScatter hm (0, x)).2 := by
  apply Prod.ext
  · funext i
    by_cases hi : i.val + 1 < vertices m
    · simp [defect, signedReturn, mate, returnSign, coordinate, openScatter, hi,
        successor_ne_first hm i hi]
    · simp [defect, signedReturn, mate, returnSign, coordinate, openScatter, hi]
  · funext i
    by_cases hi : 0 < i.val
    · simp [defect, signedReturn, mate, returnSign, coordinate, openScatter, hi]
    · have hf : i = firstVertex hm := by
        apply Fin.ext
        change i.val = 0
        omega
      simp [defect, signedReturn, mate, returnSign, coordinate, openScatter, hf, firstVertex]

theorem ordinary_drive {m : ℕ} (hm : 2 ≤ m) (negative : Bool) (a : ℝ) :
    signedReturn m negative (openScatter hm (a, 0)).2 = (0, unitAt (firstVertex hm) a) ∧
    target hm (solve m negative (0, unitAt (firstVertex hm) a)) = a / 2 := by
  constructor
  · apply Prod.ext
    · funext i
      by_cases hi : i.val + 1 < vertices m
      · simp [signedReturn, mate, returnSign, coordinate, openScatter, hi,
          successor_ne_first hm i hi]
      · simp [signedReturn, mate, returnSign, coordinate, openScatter, hi]
    · funext i
      by_cases hi : 0 < i.val
      · have hf : i ≠ firstVertex hm := by
          intro he
          have hv := congrArg Fin.val he
          change i.val = 0 at hv
          omega
        simp [signedReturn, mate, returnSign, coordinate, openScatter, hi, unitAt, hf]
      · simp [signedReturn, mate, returnSign, coordinate, openScatter, hi, unitAt]
  · simp [target, solve, tailSum, unitAt]

def lastResidual {m : ℕ} (hm : 2 ≤ m) : Pair (vertices m) := (unitAt (lastVertex hm) 1, 0)

def lastState {m : ℕ} (hm : 2 ≤ m) (negative : Bool) : Pair (vertices m) :=
  (fun i => prefixSign m negative i * prefixSign m negative (lastVertex hm), 0)

/-- The last first-channel unit residual lifts to a state of squared size `m^2`. -/
theorem last_residual_witness {m : ℕ} (hm : 2 ≤ m) (negative : Bool) :
    defect m negative (lastState hm negative) = lastResidual hm ∧
    energy (lastResidual hm) = 1 ∧ energy (lastState hm negative) = (vertices m : ℝ) := by
  have hn := vertices_pos hm
  refine ⟨?_, ?_, ?_⟩
  · apply Prod.ext
    · funext i
      simp only [defect, lastState, lastResidual, unitAt]
      by_cases hi : i.val + 1 < vertices m
      · have hz : i ≠ lastVertex hm := by
          intro he
          have hv := congrArg Fin.val he
          change i.val = vertices m - 1 at hv
          omega
        rw [if_neg hz, dif_pos hi, seamSign_prefixSign m negative i hi]
        let p := prefixSign m negative i
        let q := prefixSign m negative ⟨i.val + 1, hi⟩
        let l := prefixSign m negative (lastVertex hm)
        have hq : q ^ 2 = 1 := prefixSign_sq m negative _
        change p * l - p * q * (q * l) = 0
        calc
          _ = p * l * (1 - q ^ 2) := by ring
          _ = _ := by rw [hq]; ring
      · have hz : i = lastVertex hm := by
          apply Fin.ext
          change i.val = vertices m - 1
          have := i.isLt
          omega
        rw [dif_neg hi, if_pos hz, hz, sub_zero, ← pow_two, prefixSign_sq]
    · rfl
  · rw [energy_channels]
    change channelEnergy (unitAt (lastVertex hm) 1) + channelEnergy (0 : Channel (vertices m)) = 1
    rw [channelEnergy_unitAt, channelEnergy_zero]; norm_num
  · rw [energy_channels]
    change channelEnergy (fun i => prefixSign m negative i * prefixSign m negative (lastVertex hm)) +
      channelEnergy (0 : Channel (vertices m)) = _
    rw [channelEnergy_zero, add_zero]
    simp [channelEnergy, mul_pow, prefixSign_sq]

private theorem channelEnergy_nonneg {n : ℕ} (u : Channel n) : 0 ≤ channelEnergy u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem solve_row_bound (m : ℕ) (negative : Bool) (b : Pair (vertices m))
    (i : Fin (vertices m)) :
    ((solve m negative b).1 i) ^ 2 ≤ (vertices m : ℝ) * channelEnergy b.1 := by
  simp only [solve, mul_pow, prefixSign_sq, one_mul, tailSum]
  calc
    _ ≤ (∑ j ∈ suffix (vertices m) i.val, (prefixSign m negative j) ^ 2) *
        ∑ j ∈ suffix (vertices m) i.val, (b.1 j) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ (prefixSign m negative) b.1
    _ ≤ _ := by
      simp only [prefixSign_sq, sum_const, nsmul_eq_mul, mul_one]
      apply mul_le_mul
      · rw [suffix_card]
        exact_mod_cast Nat.sub_le (vertices m) i.val
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => sq_nonneg _
      · exact Finset.sum_nonneg fun j _ => sq_nonneg _
      · positivity

/-- An explicit positive lower singular-gap certificate in squared form. -/
theorem positive_gap {m : ℕ} (hm : 2 ≤ m) (negative : Bool) (x : Pair (vertices m)) :
    1 / (vertices m : ℝ) ^ 2 * energy x ≤ energy (defect m negative x) := by
  let b := defect m negative x
  have hn : (1 : ℝ) ≤ (vertices m : ℝ) := by
    exact_mod_cast (vertices_pos hm)
  have hi : (0 : ℝ) < (vertices m : ℝ) := by exact_mod_cast vertices_pos hm
  have hsum : channelEnergy (solve m negative b).1 ≤ (vertices m : ℝ) ^ 2 * channelEnergy b.1 := by
    change (∑ i, ((solve m negative b).1 i) ^ 2) ≤ _
    calc
      _ ≤ ∑ _ : Fin (vertices m), (vertices m : ℝ) * channelEnergy b.1 :=
        Finset.sum_le_sum fun i _ => solve_row_bound m negative b i
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hv : channelEnergy b.2 ≤ (vertices m : ℝ) ^ 2 * channelEnergy b.2 := by
    have hs : (1 : ℝ) ≤ (vertices m : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((vertices m : ℝ) - 1)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (channelEnergy_nonneg b.2)
  have hbound : energy x ≤ (vertices m : ℝ) ^ 2 * energy b := by
    rw [← solve_defect m negative x, energy_channels, energy_channels]
    have h := add_le_add hsum hv
    exact h.trans_eq (by ring)
  rw [div_mul_eq_mul_div, one_mul]
  exact (div_le_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hbound)

/-- The terminal residual bounds every certified squared gap above by `1 / m^2`. -/
theorem gap_upper {m : ℕ} (hm : 2 ≤ m) (negative : Bool) {g : ℝ}
    (hg : ∀ x, g * energy x ≤ energy (defect m negative x)) : g ≤ 1 / (vertices m : ℝ) := by
  obtain ⟨hb, hr, hx⟩ := last_residual_witness hm negative
  have h := hg (lastState hm negative)
  rw [hb, hr, hx] at h
  exact (le_div_iff₀ (by exact_mod_cast vertices_pos hm)).2 h

private theorem energy_nonneg {n : ℕ} (b : Pair n) : 0 ≤ energy b := by
  rw [energy_channels]
  exact add_nonneg (channelEnergy_nonneg _) (channelEnergy_nonneg _)

private theorem retain_idempotent {n : ℕ} (k : ℕ) (b : Pair n) :
    retain k (retain k b) = retain k b := by
  apply Prod.ext <;> funext i <;> by_cases h : i.val < k <;> simp [retain, mask, h]

private theorem retain_omit {n : ℕ} (k : ℕ) (b : Pair n) :
    retain k (mask (fun i => k ≤ i.val) b) = 0 := by
  apply Prod.ext <;> funext i <;> by_cases h : i.val < k <;> simp [retain, mask, h, not_le.mpr]

private theorem dot_retain {n : ℕ} (k : ℕ) (w b : Pair n) :
    dot w b - dot w (retain k b) = dot (mask (fun i => k ≤ i.val) w) b := by
  rw [dot_channels, dot_channels, dot_channels]
  calc
    _ = (∑ i, (w.1 i * b.1 i - w.1 i * (retain k b).1 i)) +
        ∑ i, (w.2 i * b.2 i - w.2 i * (retain k b).2 i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      ring
    _ = _ := by
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
        by_cases h : i.val < k <;> simp [retain, mask, h, not_le.mpr, not_lt.mp]

/-- The coefficients of the full residual row that a prefix predictor must omit. -/
def tailRow {m : ℕ} (hm : 2 ≤ m) (negative : Bool) (k : ℕ) : Pair (vertices m) :=
  mask (fun i => k ≤ i.val) (fullRow hm negative)

theorem tailRow_energy {m k : ℕ} (hm : 2 ≤ m) (negative : Bool) (hk : 1 ≤ k) :
    energy (tailRow hm negative k) = ((vertices m - k : ℕ) : ℝ) / (m : ℝ) ^ 2 := by
  have hz : (tailRow hm negative k).2 = 0 := by
    funext i
    by_cases hi : k ≤ i.val
    · have hne : i ≠ firstVertex hm := by
        intro he
        have hv := congrArg Fin.val he
        change i.val = 0 at hv
        omega
      simp [tailRow, mask, fullRow, unitAt, hi, hne]
    · simp [tailRow, mask, hi]
  rw [energy_channels, hz, channelEnergy_zero, add_zero]
  simp only [tailRow, mask, fullRow, channelEnergy, apply_ite (fun y : ℝ => y ^ 2),
    div_pow, prefixSign_sq, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [← Finset.sum_filter, ← suffix, sum_const, nsmul_eq_mul, suffix_card]
  ring

/-- Agreement on the retained original coordinates determines the prediction. -/
def Supported {n : ℕ} (k : ℕ) (predict : Pair n → ℝ) : Prop :=
  ∀ b, predict b = predict (retain k b)

/-- Even among arbitrary supported predictors, the truncated row gives the exact
optimal squared residual-relative error for every nonempty prefix. -/
theorem optimal_prefix_squared_error {m k : ℕ} (hm : 2 ≤ m) (negative : Bool) (hk : 1 ≤ k) :
    IsLeast {g : ℝ | ∃ predict : Pair (vertices m) → ℝ, Supported k predict ∧
      ∀ x, (target hm x - predict (defect m negative x)) ^ 2 ≤ g * energy (defect m negative x)}
      (((vertices m - k : ℕ) : ℝ) / (m : ℝ) ^ 2) := by
  refine ⟨⟨fun b => dot (fullRow hm negative) (retain k b), ?_, ?_⟩, ?_⟩
  · intro b
    simp only [retain_idempotent]
  · intro x
    rw [full_factor hm negative, dot_retain, ← tailRow_energy hm negative hk]
    exact dot_sq_le _ _
  · rintro g ⟨predict, hs, hbound⟩
    have hg0 : 0 ≤ g := by
      have h := hbound (solve m negative (fullRow hm negative))
      rw [defect_solve, fullRow_energy] at h
      nlinarith [sq_nonneg (target hm (solve m negative (fullRow hm negative)) -
        predict (fullRow hm negative))]
    have hp0 : predict 0 = 0 := by
      have h := hbound 0
      have ht : target hm (0 : Pair (vertices m)) = 0 := by simp [target]
      have he : energy (0 : Pair (vertices m)) = 0 := by simp [energy_channels, channelEnergy_zero]
      rw [ht, defect_zero, he, mul_zero] at h
      nlinarith
    rw [← tailRow_energy hm negative hk]
    let b := tailRow hm negative k
    change energy b ≤ g
    by_cases hzero : energy b = 0
    · simpa only [hzero] using hg0
    · have hpos : 0 < energy b := lt_of_le_of_ne (energy_nonneg b) (Ne.symm hzero)
      have hret : retain k b = 0 := retain_omit k (fullRow hm negative)
      have hd : dot (fullRow hm negative) b = energy b := by
        have he := dot_retain k (fullRow hm negative) b
        have hdz : dot (fullRow hm negative) 0 = 0 := by simp [dot_channels]
        rw [hret, hdz, sub_zero] at he
        exact he.trans (dot_self b)
      have h := hbound (solve m negative b)
      rw [defect_solve, target_solve, hs b, hret, hp0, sub_zero, hd] at h
      exact le_of_mul_le_mul_right (by simpa only [pow_two] using h) hpos

/-- Every fixed prefix misses the changed seam of some pair whose common-prediction
lower bound exceeds any prescribed tolerance below one. -/
theorem fixed_prefix_below_one (k : ℕ) {ε : ℝ} (hε : ε < 1) :
    ∃ m, 2 ≤ m ∧ k < cutoff m ∧ ε < ((m : ℝ) - 1) / (m : ℝ) := by
  obtain ⟨m, h⟩ := exists_nat_gt (max (1 / (1 - ε)) ((k : ℝ) + 2))
  have hk : k + 2 < m := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) h)
  have hm : 2 ≤ m := by omega
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine ⟨m, hm, ?_, ?_⟩
  · unfold cutoff
    omega
  · have he := (div_lt_iff₀ (sub_pos.mpr hε)).1 (lt_of_le_of_lt (le_max_left _ _) h)
    apply (lt_div_iff₀ hm0).2
    nlinarith

theorem changed_seam {m : ℕ} (hm : 2 ≤ m) :
    ∃ i : Fin (vertices m), i.val = 2 * m - 2 ∧ i.val + 1 < vertices m ∧
      seamSign m false i = 1 ∧ seamSign m true i = -1 ∧
      ∀ j, j ≠ i → seamSign m true j = 1 := by
  have hcut : cutoff m < vertices m := by
    rw [vertices_split hm]
    have hm' : 0 < m - 1 := by omega
    have hpow : 0 < (m - 1) ^ 2 := by positivity
    omega
  let i : Fin (vertices m) := ⟨2 * m - 2, by unfold cutoff at hcut; omega⟩
  have hi : i.val + 1 = cutoff m := by dsimp [i, cutoff]; omega
  refine ⟨i, rfl, hi ▸ hcut, by simp [seamSign], by simp [seamSign, hi], ?_⟩
  intro j hj
  have hne : j.val + 1 ≠ cutoff m := by
    intro he
    apply hj
    exact Fin.ext (by omega)
  simp [seamSign, hne]

end

end Max.BoundarySignedCompletions

/-- info: 'Max.BoundarySignedCompletions.defect_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundarySignedCompletions.defect_bijective

/-- info: 'Max.BoundarySignedCompletions.full_squared_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundarySignedCompletions.full_squared_gain

/-- info: 'Max.BoundarySignedCompletions.shared_residual_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundarySignedCompletions.shared_residual_unit

/-- info: 'Max.BoundarySignedCompletions.record_prediction_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundarySignedCompletions.record_prediction_error

/-- info: 'Max.BoundarySignedCompletions.return_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundarySignedCompletions.return_energy

/-- info: 'Max.BoundarySignedCompletions.child_contractive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundarySignedCompletions.child_contractive

/-- info: 'Max.BoundarySignedCompletions.closed_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundarySignedCompletions.closed_defect

/-- info: 'Max.BoundarySignedCompletions.positive_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundarySignedCompletions.positive_gap

/-- info: 'Max.BoundarySignedCompletions.gap_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundarySignedCompletions.gap_upper

/-- info: 'Max.BoundarySignedCompletions.optimal_prefix_squared_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundarySignedCompletions.optimal_prefix_squared_error

/-- info: 'Max.BoundarySignedCompletions.fixed_prefix_below_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundarySignedCompletions.fixed_prefix_below_one
