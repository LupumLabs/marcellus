import Max.Remeshing.RemeshingWriteHalo

/-!
# A path mass with a slowly extendible trace

The coarse field is indexed by a finite path. Its mass is the squared value at
the first vertex plus the squared weighted differences along the path. This
model uses a weighted recurrence in place of Whitney curl incidence.
-/

namespace Max.RemeshingHaloExtensionObstruction

open LinearMap (BilinForm)
open PassiveFeedback (IsMetric)
open scoped BigOperators

set_option autoImplicit false

abbrev Coarse (n : ℕ) := Fin (n + 1) → ℚ

def head (n : ℕ) : Coarse n →ₗ[ℚ] ℚ := LinearMap.proj 0

def recurrence (n : ℕ) : Coarse n →ₗ[ℚ] (Fin n → ℚ) :=
  LinearMap.pi fun i => LinearMap.proj i.succ - (1 / 2 : ℚ) • LinearMap.proj i.castSucc

@[simp] theorem head_apply {n : ℕ} (x : Coarse n) : head n x = x 0 := rfl

theorem recurrence_apply {n : ℕ} (x : Coarse n) (i : Fin n) :
    recurrence n x i = x i.succ - x i.castSucc / 2 := by
  change x i.succ - (1 / 2 : ℚ) * x i.castSucc = _
  ring

def mode (n : ℕ) : Coarse n := fun i => (1 / 2 : ℚ) ^ i.val

@[simp] theorem mode_head (n : ℕ) : mode n 0 = 1 := by simp [mode]

theorem mode_pos {n : ℕ} (i : Fin (n + 1)) : 0 < mode n i :=
  pow_pos (by norm_num) _

theorem mode_succ {n : ℕ} (i : Fin n) : mode n i.succ = mode n i.castSucc / 2 := by
  simp only [mode, Fin.val_succ, Fin.val_castSucc, pow_succ]
  ring

@[simp] theorem recurrence_mode (n : ℕ) : recurrence n (mode n) = 0 := by
  funext i
  rw [recurrence_apply, mode_succ, sub_self]
  rfl

/-- Every homogeneous correction is fixed by its first coordinate. -/
theorem eq_smul_mode_of_recurrence_zero {n : ℕ} {x : Coarse n}
    (h : recurrence n x = 0) : x = x 0 • mode n := by
  funext i
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have row : x i.succ = x i.castSucc / 2 := by
      have eq := congrFun h i
      rw [recurrence_apply] at eq
      exact sub_eq_zero.mp eq
    rw [row, ih, Pi.smul_apply, Pi.smul_apply, mode_succ]
    simp only [smul_eq_mul]
    ring

/-- A homogeneous correction is also fixed by its value at any single coordinate. -/
theorem eq_smul_mode_of_recurrence_zero_of_copy {n : ℕ} {x : Coarse n}
    (h : recurrence n x = 0) (i : Fin (n + 1)) {z : ℚ} (copy : x i = z * mode n i) :
    x = z • mode n := by
  have fixed := eq_smul_mode_of_recurrence_zero h
  have atRow := congrFun fixed i
  change x i = x 0 * mode n i at atRow
  have scalar := mul_right_cancel₀ (mode_pos i).ne' (atRow.symm.trans copy)
  rwa [scalar] at fixed

def scalarMass : BilinForm ℚ ℚ := LinearMap.mul ℚ ℚ

@[simp] theorem scalarMass_apply (x y : ℚ) : scalarMass x y = x * y := rfl

def coarseMass (n : ℕ) : BilinForm ℚ (Coarse n) :=
  scalarMass.comp (head n) (head n) +
    ∑ i : Fin n, scalarMass.comp ((LinearMap.proj i).comp (recurrence n))
      ((LinearMap.proj i).comp (recurrence n))

theorem coarseMass_apply {n : ℕ} (x y : Coarse n) :
    coarseMass n x y = x 0 * y 0 + ∑ i : Fin n, recurrence n x i * recurrence n y i := by
  simp [coarseMass, LinearMap.sum_apply]

theorem coarseMass_symm {n : ℕ} (x y : Coarse n) : coarseMass n x y = coarseMass n y x := by
  simp only [coarseMass_apply]
  rw [mul_comm (x 0) (y 0)]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => mul_comm (recurrence n x i) (recurrence n y i))

/-- The mass equation has a load supported at the initial coordinate alone. -/
@[simp] theorem coarseMass_mode_left {n : ℕ} (x : Coarse n) :
    coarseMass n (mode n) x = x 0 := by
  simp [coarseMass_apply]

@[simp] theorem coarseMass_mode_right {n : ℕ} (x : Coarse n) :
    coarseMass n x (mode n) = x 0 := by
  rw [coarseMass_symm, coarseMass_mode_left]

theorem coarseMass_mode_smul {n : ℕ} (z : ℚ) :
    coarseMass n (z • mode n) (z • mode n) = z ^ 2 := by
  simp [pow_two]

def coefficientSquare {n : ℕ} (x : Coarse n) : ℚ := ∑ i, (x i) ^ 2

theorem coefficientSquare_nonneg {n : ℕ} (x : Coarse n) : 0 ≤ coefficientSquare x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Uniform spectral bounds obtained by summing the two scalar square inequalities. -/
theorem coarseMass_bounds {n : ℕ} (x : Coarse n) :
    coefficientSquare x / 4 ≤ coarseMass n x x ∧
    coarseMass n x x ≤ (9 / 4) * coefficientSquare x := by
  have first := Fin.sum_univ_succ (fun i : Fin (n + 1) => (x i) ^ 2)
  have last := Fin.sum_univ_castSucc (fun i : Fin (n + 1) => (x i) ^ 2)
  have lower : ∑ i : Fin n, ((1 / 2 : ℚ) * (x i.succ) ^ 2 - (1 / 4 : ℚ) *
      (x i.castSucc) ^ 2) ≤ ∑ i : Fin n, recurrence n x i * recurrence n x i := by
    apply Finset.sum_le_sum
    intro i _
    rw [recurrence_apply]
    nlinarith [sq_nonneg (x i.succ - x i.castSucc)]
  have upper : ∑ i : Fin n, recurrence n x i * recurrence n x i ≤
      ∑ i : Fin n, ((3 / 2 : ℚ) * (x i.succ) ^ 2 + (3 / 4 : ℚ) * (x i.castSucc) ^ 2) := by
    apply Finset.sum_le_sum
    intro i _
    rw [recurrence_apply]
    nlinarith [sq_nonneg (x i.succ + x i.castSucc)]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at lower
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at upper
  simp only [coarseMass_apply, coefficientSquare]
  constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x (Fin.last n))]

theorem coarseMass_nonneg {n : ℕ} (x : Coarse n) : 0 ≤ coarseMass n x x :=
  (div_nonneg (coefficientSquare_nonneg x) (by norm_num)).trans (coarseMass_bounds x).1

theorem coarseMetric (n : ℕ) : IsMetric (coarseMass n) := by
  refine ⟨⟨coarseMass_symm⟩, fun x hx => ?_⟩
  have someNonzero : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := someNonzero
  have bound : (x i) ^ 2 ≤ coefficientSquare x :=
    Finset.single_le_sum (fun (j : Fin (n + 1)) _ => sq_nonneg (x j)) (Finset.mem_univ i)
  exact (div_pos ((sq_pos_of_ne_zero hi).trans_le bound) (by norm_num)).trans_le (coarseMass_bounds x).1

def coordinate {n : ℕ} (i : Fin (n + 1)) : Coarse n := fun j => if j = i then 1 else 0

private theorem recurrence_coordinate_zero {n : ℕ} {i : Fin (n + 1)} {k : Fin n}
    (upper : k.succ ≠ i) (lower : k.castSucc ≠ i) : recurrence n (coordinate i) k = 0 := by
  simp [recurrence_apply, coordinate, upper, lower]

/-- In the original coefficient basis the mass has bandwidth one. -/
theorem coarseMass_far {n : ℕ} {i j : Fin (n + 1)}
    (separated : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    coarseMass n (coordinate i) (coordinate j) = 0 := by
  rw [coarseMass_apply]
  have first : coordinate i 0 * coordinate j 0 = 0 := by
    by_cases hi : (0 : Fin (n + 1)) = i
    · have hj : (0 : Fin (n + 1)) ≠ j := by
        intro hj
        subst i
        subst j
        simp at separated
      simp [coordinate, hj]
    · simp [coordinate, hi]
  rw [first, zero_add]
  apply Finset.sum_eq_zero
  intro k _
  have disjoint : (k.succ ≠ i ∧ k.castSucc ≠ i) ∨ (k.succ ≠ j ∧ k.castSucc ≠ j) := by
    have close {u : Fin (n + 1)} (incident : k.succ = u ∨ k.castSucc = u) :
        k.val ≤ u.val ∧ u.val ≤ k.val + 1 := by
      rcases incident with rfl | rfl
      · change k.val ≤ k.val + 1 ∧ k.val + 1 ≤ k.val + 1
        omega
      · change k.val ≤ k.val ∧ k.val ≤ k.val + 1
        omega
    by_contra! overlap
    have hi := close (or_iff_not_imp_left.mpr overlap.1)
    have hj := close (or_iff_not_imp_left.mpr overlap.2)
    omega
  rcases disjoint with ⟨hi, hi'⟩ | ⟨hj, hj'⟩
  · rw [recurrence_coordinate_zero hi hi', zero_mul]
  · rw [recurrence_coordinate_zero hj hj', mul_zero]

theorem coarseMass_adjacent {n : ℕ} (i : Fin n) :
    coarseMass n (coordinate i.castSucc) (coordinate i.succ) = -1 / 2 := by
  rw [coarseMass_apply]
  have first : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  simp only [coordinate, if_neg first, mul_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · have distinct : i.succ ≠ i.castSucc := by
      simp [Fin.ext_iff]
    norm_num [recurrence_apply, coordinate, distinct, Ne.symm distinct]
  · intro k _ hk
    have lower : k.castSucc ≠ i.castSucc := by
      simpa [Fin.ext_iff] using hk
    have upper : k.succ ≠ i.succ := by
      simpa [Fin.ext_iff] using hk
    by_cases crossing : k.succ = i.castSucc
    · have separated : k.castSucc ≠ i.succ := by
        intro reversed
        have forwardVal := congrArg Fin.val crossing
        have reversedVal := congrArg Fin.val reversed
        change k.val + 1 = i.val at forwardVal
        change k.val = i.val + 1 at reversedVal
        omega
      rw [recurrence_coordinate_zero upper separated, mul_zero]
    · rw [recurrence_coordinate_zero crossing lower, zero_mul]
  · simp

/-- Each path step is an off-diagonal nonzero entry of the original mass. -/
inductive Reaches (n : ℕ) : ℕ → Fin (n + 1) → Prop
  | seed : Reaches n 0 0
  | step {k : ℕ} {i j : Fin (n + 1)} : Reaches n k i → i ≠ j →
      coarseMass n (coordinate i) (coordinate j) ≠ 0 → Reaches n (k + 1) j

/-- The coefficient index is exactly its distance from the localized load. -/
theorem reaches_iff_within_radius {n r : ℕ} (i : Fin (n + 1)) :
    (∃ k ≤ r, Reaches n k i) ↔ i.val ≤ r := by
  have pathLength {k : ℕ} {j : Fin (n + 1)} (path : Reaches n k j) : j.val ≤ k := by
    induction path with
    | seed => rfl
    | @step k i j _ _ edge ih =>
      have close : j.val ≤ i.val + 1 := by
        by_contra! far
        exact edge (coarseMass_far (Or.inl far))
      exact close.trans (Nat.succ_le_succ ih)
  have directPath (j : Fin (n + 1)) : Reaches n j.val j := by
    induction j using Fin.induction with
    | zero => exact .seed
    | succ i ih =>
      refine .step ih (j := i.succ) (by simp [Fin.ext_iff]) ?_
      rw [coarseMass_adjacent]
      norm_num
  constructor
  · rintro ⟨k, hkr, path⟩
    exact (pathLength path).trans hkr
  · intro inside
    exact ⟨i.val, inside, directPath i⟩

/-- The raw discarded projection tail. At an interior cut only one weighted
difference survives. -/
def discardedTail (n r : ℕ) : Coarse n := fun i => if r < i.val then mode n i else 0

theorem discardedTail_recurrence (n r : ℕ) (i : Fin n) :
    recurrence n (discardedTail n r) i = if i.val = r then mode n i.succ else 0 := by
  by_cases atCut : i.val = r
  · rw [if_pos atCut, recurrence_apply]
    simp [discardedTail, atCut]
  · rw [if_neg atCut, recurrence_apply]
    by_cases outside : r < i.val
    · have nextOutside : r < i.val + 1 := by omega
      simp [discardedTail, outside, nextOutside, mode_succ]
    · have nextInside : ¬ r < i.val + 1 := by omega
      simp [discardedTail, outside, nextInside]

/-- Before requiring closedness the discarded energy decays at the rate
`4 ^ (-(r+1))` in the original mass. -/
theorem discardedTail_energy {n r : ℕ} (nonempty : r < n) :
    coarseMass n (discardedTail n r) (discardedTail n r) = (1 / 4 : ℚ) ^ (r + 1) := by
  simp only [coarseMass_apply]
  have headZero : discardedTail n r 0 = 0 := by simp [discardedTail]
  rw [headZero, zero_mul, zero_add, Finset.sum_eq_single (⟨r, nonempty⟩ : Fin n)]
  · simp only [discardedTail_recurrence, ↓reduceIte, mode, Fin.val_succ]
    rw [← mul_pow]
    norm_num
  · intro j _ hj
    have ne : j.val ≠ r := fun eq => hj (Fin.ext eq)
    simp [discardedTail_recurrence, ne]
  · simp

theorem discardedTail_eq_zero {n r : ℕ} (covered : n ≤ r) : discardedTail n r = 0 := by
  funext i
  have inside : ¬ r < i.val := by have := i.isLt; omega
  simp [discardedTail, inside]

end Max.RemeshingHaloExtensionObstruction

/-- info: 'Max.RemeshingHaloExtensionObstruction.coarseMass_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingHaloExtensionObstruction.coarseMass_bounds

/-- info: 'Max.RemeshingHaloExtensionObstruction.reaches_iff_within_radius' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingHaloExtensionObstruction.reaches_iff_within_radius

/-- info: 'Max.RemeshingHaloExtensionObstruction.discardedTail_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingHaloExtensionObstruction.discardedTail_energy
