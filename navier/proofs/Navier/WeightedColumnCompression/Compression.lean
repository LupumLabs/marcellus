import Navier.PathOccupation.Occupation

/-! Finite weighted column compression for checked interior matrices. The
ordered suffix and its identification with a reached history are supplied by
the caller. The missing wall mass stays outside the interior under the
absorbing-wall convention. -/

noncomputable section

namespace Navier.WeightedColumnCompression.Compression

open scoped BigOperators Matrix
open Navier.PathOccupation.Occupation (Interior Mesh weight weight_nonneg)

/-- A full same-mesh evolution with a certified upper bound on its weighted
column excess. Charge is dimensionless compression, independent of elapsed time. -/
structure Evolution (n : ℕ) (mesh : Mesh) where
  kernel : Matrix (Interior n) (Interior n) ℝ
  charge : ℝ
  nonnegative : ∀ i j, 0 ≤ kernel i j
  charge_nonneg : 0 ≤ charge
  column_le : ∀ j, (weight mesh ᵥ* kernel) j ≤ (1 + charge) * weight mesh j

/-- Mesh labels follow the backward row, starting at the query. The forward
column remap carries the shifted weight to the uniform weight. The reverse
remap carries the uniform weight to the shifted weight. Both exact remaps
have zero elapsed time and zero charge. An evolution uses an elapsed fraction
and can have zero charge at a positive fraction. -/
inductive Step (n : ℕ) : Mesh → Mesh → Type where
  | forwardRemap : Step n .shifted .uniform
  | backwardRemap : Step n .uniform .shifted
  | evolve {mesh : Mesh} (evolution : Evolution n mesh) (θ : ℝ)
      (nonneg : 0 ≤ θ) (le_one : θ ≤ 1) : Step n mesh mesh

def Step.full {n : ℕ} {mesh : Mesh} (evolution : Evolution n mesh) : Step n mesh mesh :=
  .evolve evolution 1 zero_le_one le_rfl

def Step.kernel {n : ℕ} : {later earlier : Mesh} → Step n later earlier →
    Matrix (Interior n) (Interior n) ℝ
  | _, _, .forwardRemap => Navier.PathOccupation.Occupation.forward n
  | _, _, .backwardRemap => Navier.PathOccupation.Occupation.backward n
  | _, _, .evolve evolution θ _ _ => 1 + θ • (evolution.kernel - 1)

def Step.charge {n : ℕ} : {later earlier : Mesh} → Step n later earlier → ℝ
  | _, _, .forwardRemap => 0
  | _, _, .backwardRemap => 0
  | _, _, .evolve evolution θ _ _ => θ * evolution.charge

theorem Step.partial_kernel_convex {n : ℕ} {mesh : Mesh} (evolution : Evolution n mesh)
    {θ : ℝ} (nonneg : 0 ≤ θ) (le_one : θ ≤ 1) :
    (Step.evolve evolution θ nonneg le_one).kernel =
      (1 - θ) • (1 : Matrix (Interior n) (Interior n) ℝ) + θ • evolution.kernel := by
  ext i j
  simp only [Step.kernel, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

@[simp] theorem Step.partial_kernel_zero {n : ℕ} {mesh : Mesh} (evolution : Evolution n mesh) :
    (Step.evolve evolution 0 le_rfl zero_le_one).kernel = 1 := by
  simp [Step.kernel]

@[simp] theorem Step.partial_charge_zero {n : ℕ} {mesh : Mesh} (evolution : Evolution n mesh) :
    (Step.evolve evolution 0 le_rfl zero_le_one).charge = 0 :=
  zero_mul _

@[simp] theorem Step.full_kernel {n : ℕ} {mesh : Mesh} (evolution : Evolution n mesh) :
    (Step.full evolution).kernel = evolution.kernel := by
  change 1 + (1 : ℝ) • (evolution.kernel - 1) = evolution.kernel
  rw [one_smul, add_comm, sub_add_cancel]

@[simp] theorem Step.full_charge {n : ℕ} {mesh : Mesh} (evolution : Evolution n mesh) :
    (Step.full evolution).charge = evolution.charge :=
  one_mul _

theorem Step.nonnegative {n : ℕ} {later earlier : Mesh} (step : Step n later earlier)
    (i j : Interior n) : 0 ≤ step.kernel i j := by
  cases step with
  | forwardRemap => exact Navier.PathOccupation.Occupation.forward_nonneg i j
  | backwardRemap => exact Navier.PathOccupation.Occupation.backward_nonneg i j
  | evolve evolution _ nonneg le_one =>
    rw [partial_kernel_convex]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have identity_nonneg : 0 ≤ (1 : Matrix (Interior n) (Interior n) ℝ) i j := by
      rw [Matrix.one_apply]
      split_ifs <;> norm_num
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr le_one) identity_nonneg)
      (mul_nonneg nonneg (evolution.nonnegative i j))

theorem Step.charge_nonneg {n : ℕ} {later earlier : Mesh} (step : Step n later earlier) :
    0 ≤ step.charge := by
  cases step with
  | forwardRemap | backwardRemap => exact le_rfl
  | evolve evolution _ nonneg _ => exact mul_nonneg nonneg evolution.charge_nonneg

theorem Step.column_le {n : ℕ} {later earlier : Mesh} (step : Step n later earlier)
    (j : Interior n) : (weight later ᵥ* step.kernel) j ≤ (1 + step.charge) * weight earlier j := by
  cases step with
  | forwardRemap => simpa [kernel, charge] using Navier.PathOccupation.Occupation.forward_occupation j
  | backwardRemap => simpa [kernel, charge] using Navier.PathOccupation.Occupation.backward_occupation j
  | evolve evolution θ nonneg _ =>
    simp only [partial_kernel_convex, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one]
    change (1 - θ) * weight _ j + θ * ((weight _) ᵥ* evolution.kernel) j ≤
      (1 + θ * evolution.charge) * weight _ j
    calc
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (evolution.column_le j) nonneg) _
      _ = _ := by ring

/-- The first factor acts on the query row. Each subsequent step acts on
the mesh of the previous step's resulting row. -/
inductive Path (n : ℕ) : Mesh → Mesh → Type where
  | nil (mesh : Mesh) : Path n mesh mesh
  | cons {later middle earlier : Mesh} :
      Step n later middle → Path n middle earlier → Path n later earlier

def Path.carry {n : ℕ} : {later earlier : Mesh} → Path n later earlier →
    (Interior n → ℝ) → (Interior n → ℝ)
  | _, _, .nil _, row => row
  | _, _, .cons step tail, row => tail.carry (row ᵥ* step.kernel)

def Path.charge {n : ℕ} : {later earlier : Mesh} → Path n later earlier → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons step tail => step.charge + tail.charge

def Path.gain {n : ℕ} : {later earlier : Mesh} → Path n later earlier → ℝ
  | _, _, .nil _ => 1
  | _, _, .cons step tail => (1 + step.charge) * tail.gain

/-- Join two consecutive backward segments in row action order. -/
def Path.append {n : ℕ} {earlier : Mesh} : {later middle : Mesh} →
    Path n later middle → Path n middle earlier → Path n later earlier
  | _, _, .nil _, tail => tail
  | _, _, .cons step head, tail => .cons step (head.append tail)

theorem Path.charge_nonneg {n : ℕ} {later earlier : Mesh} (path : Path n later earlier) :
    0 ≤ path.charge := by
  induction path with
  | nil => exact le_rfl
  | cons step _ ih => exact add_nonneg step.charge_nonneg ih

theorem Path.charge_append {n : ℕ} {later middle earlier : Mesh}
    (head : Path n later middle) (tail : Path n middle earlier) :
    (head.append tail).charge = head.charge + tail.charge := by
  induction head with
  | nil => simp [append, charge]
  | cons step head ih => simp [append, charge, ih, add_assoc]

/-- A full run budget covers the segment between any two labelled cuts. -/
theorem Path.charge_segment_le {n : ℕ} {cutoff query cut start : Mesh}
    (fromCutoff : Path n cutoff query) (segment : Path n query cut) (toStart : Path n cut start) :
    segment.charge ≤ (fromCutoff.append (segment.append toStart)).charge := by
  rw [charge_append, charge_append]
  linarith [fromCutoff.charge_nonneg, toStart.charge_nonneg]

/-- Shortening the query's first backward step can only lower its charge. -/
theorem Path.partial_charge_le {n : ℕ} {query cut : Mesh} (tail : Path n query cut)
    (evolution : Evolution n query) {θ : ℝ} (nonneg : 0 ≤ θ) (le_one : θ ≤ 1) :
    (Path.cons (.evolve evolution θ nonneg le_one) tail).charge ≤
      (Path.cons (.full evolution) tail).charge :=
  add_le_add_left (mul_le_mul_of_nonneg_right le_one evolution.charge_nonneg) _

theorem Path.carry_nonneg {n : ℕ} {later earlier : Mesh} (path : Path n later earlier)
    (row : Interior n → ℝ) (nonneg : ∀ i, 0 ≤ row i) (j : Interior n) :
    0 ≤ path.carry row j := by
  induction path generalizing row with
  | nil => exact nonneg j
  | cons step _ ih =>
    refine ih _ fun k => ?_
    unfold Matrix.vecMul dotProduct
    exact Finset.sum_nonneg fun i _ => mul_nonneg (nonneg i) (step.nonnegative i k)

theorem Path.carry_le {n : ℕ} {later earlier : Mesh} (path : Path n later earlier)
    (row : Interior n → ℝ) {C : ℝ} (scale_nonneg : 0 ≤ C)
    (start : ∀ i, |row i| ≤ C * weight later i) (j : Interior n) :
    |path.carry row j| ≤ (C * path.gain) * weight earlier j := by
  induction path generalizing row C with
  | nil => simpa [carry, gain] using start j
  | cons step _ ih =>
    have step_gain_nonneg : 0 ≤ 1 + step.charge := by linarith [step.charge_nonneg]
    have next := Navier.PathOccupation.Occupation.weighted_carry_le
      step.nonnegative step.column_le row scale_nonneg start
    simpa only [carry, gain, mul_assoc] using
      ih (row ᵥ* step.kernel) (mul_nonneg scale_nonneg step_gain_nonneg) next

/-- Occupation transports the terminal absolute weights before summing over
the requested interior set on the earlier mesh. -/
def Path.occupation {n : ℕ} {later earlier : Mesh} (path : Path n later earlier)
    (terminal : Interior n → ℝ) (nodes : Finset (Interior n)) : ℝ :=
  ∑ i ∈ nodes, path.carry (fun j => |terminal j|) i

theorem Path.occupation_nonneg {n : ℕ} {later earlier : Mesh} (path : Path n later earlier)
    (terminal : Interior n → ℝ) (nodes : Finset (Interior n)) :
    0 ≤ path.occupation terminal nodes :=
  Finset.sum_nonneg fun i _ => path.carry_nonneg _ (fun j => abs_nonneg (terminal j)) i

/-- The product bound holds for any terminal trace and any earlier interior
set. For an outgoing uniform cut the summands are the uniform weights. For
an earlier shifted trace they are the shifted weights. -/
theorem Path.occupation_le_gain {n : ℕ} {later earlier : Mesh} (path : Path n later earlier)
    (terminal : Interior n → ℝ) (nodes : Finset (Interior n)) {h : ℝ} (width : 0 ≤ h)
    (hats : ∀ i, |terminal i| ≤ (7 / 16) * h * weight later i) :
    path.occupation terminal nodes ≤ ((7 / 16) * h * path.gain) * ∑ i ∈ nodes, weight earlier i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have bound := path.carry_le (fun j => |terminal j|) (by positivity : 0 ≤ (7 / 16) * h)
    (fun j => by simpa only [abs_abs] using hats j) i
  rwa [abs_of_nonneg (path.carry_nonneg _ (fun j => abs_nonneg (terminal j)) i)] at bound

theorem Path.gain_le_inv_one_sub_charge {n : ℕ} {later earlier : Mesh} (path : Path n later earlier)
    (small : path.charge < 1) : path.gain ≤ 1 / (1 - path.charge) := by
  induction path with
  | nil => norm_num [gain, charge]
  | cons step tail ih =>
    change step.charge + tail.charge < 1 at small
    have step_nonneg := step.charge_nonneg
    have tail_small : tail.charge < 1 := by linarith
    have step_gain_nonneg : 0 ≤ 1 + step.charge := by linarith
    have remainder : (1 + step.charge) * (1 - (step.charge + tail.charge)) ≤ 1 - tail.charge := by
      nlinarith only [sq_nonneg step.charge, mul_nonneg step_nonneg tail.charge_nonneg]
    calc
      _ ≤ (1 + step.charge) * (1 / (1 - tail.charge)) :=
        mul_le_mul_of_nonneg_left (ih tail_small) step_gain_nonneg
      _ = (1 + step.charge) / (1 - tail.charge) := mul_one_div _ _
      _ ≤ _ := (div_le_div_iff₀ (sub_pos.mpr tail_small) (sub_pos.mpr small)).mpr (by simpa)

/-- A charge sum of at most `1/64` suffices for the `4/9` weighted cap. -/
theorem Path.occupation_le_of_charge_le {n : ℕ} {later earlier : Mesh} (path : Path n later earlier)
    (terminal : Interior n → ℝ) (nodes : Finset (Interior n)) {h : ℝ} (width : 0 ≤ h)
    (hats : ∀ i, |terminal i| ≤ (7 / 16) * h * weight later i) (paid : path.charge ≤ 1 / 64) :
    path.occupation terminal nodes ≤ (4 / 9) * h * ∑ i ∈ nodes, weight earlier i := by
  have gain_le : path.gain ≤ 64 / 63 := by
    calc
      _ ≤ 1 / (1 - path.charge) := path.gain_le_inv_one_sub_charge (by linarith)
      _ ≤ 1 / (1 - 1 / 64) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      _ = _ := by norm_num
  have weights_nonneg : 0 ≤ ∑ i ∈ nodes, weight earlier i :=
    Finset.sum_nonneg fun i _ => weight_nonneg earlier i
  calc
    _ ≤ _ := path.occupation_le_gain terminal nodes width hats
    _ ≤ (((7 / 16) * h) * (64 / 63)) * ∑ i ∈ nodes, weight earlier i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left gain_le (by positivity)) weights_nonneg
    _ = _ := by ring

/-- At the two-label seam the weighted reverse first column is exactly one.
The same column with unit weights is `13/12` for `Navier.PathOccupation.Occupation.backward`. -/
theorem weighted_reverse_first :
    ((weight .uniform : Interior 0 → ℝ) ᵥ* (Step.backwardRemap (n := 0)).kernel) 0 = 1 := by
  change (∑ i : Fin 2, weight .uniform i * Navier.PathOccupation.Occupation.backward 0 i 0) = _
  rw [Fin.sum_univ_two]
  norm_num [weight, Navier.PathOccupation.Occupation.backward]

end Navier.WeightedColumnCompression.Compression
