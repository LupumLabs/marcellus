import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Localized mass-projection tails

The Richardson iterates are polynomials in the mass matrix applied to the load.
Their support is controlled by the edge graph, and their approximation error
controls the sum of squared coefficients on the entire copied set.
-/

namespace Max.RemeshingMassProjectionTail

open Matrix
open scoped BigOperators

set_option autoImplicit false

variable {K E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype E]

/-- Begin at zero and use the upper mass bound as the Richardson denominator. -/
def richardson (M : Matrix E E K) (b : K) (h : E → K) : ℕ → E → K
  | 0 => 0
  | k + 1 => richardson M b h k + b⁻¹ • (h - M.mulVec (richardson M b h k))

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem dotProduct_self_eq (x : E → K) : x ⬝ᵥ x = ∑ i, (x i) ^ 2 := by
  simp only [dotProduct, pow_two]

private theorem mulVec_sq_le {M : Matrix E E K} {b : K} (hb : 0 < b)
    (symmetric : M.IsSymm) (nonnegative : ∀ x, 0 ≤ x ⬝ᵥ M.mulVec x)
    (upper : ∀ x, x ⬝ᵥ M.mulVec x ≤ b * ∑ i, (x i) ^ 2) (x : E → K) :
    (∑ i, (M.mulVec x i) ^ 2) ≤ b * (x ⬝ᵥ M.mulVec x) := by
  let y := M.mulVec x
  have cross : x ⬝ᵥ M.mulVec y = ∑ i, (y i) ^ 2 := by
    calc
      _ = y ⬝ᵥ M.mulVec x := by
        simpa only [symmetric.eq] using Matrix.dotProduct_transpose_mulVec M x y
      _ = _ := dotProduct_self_eq y
  have self : y ⬝ᵥ M.mulVec x = ∑ i, (y i) ^ 2 := dotProduct_self_eq y
  -- Test the mass at b x - M x and use the upper bound at M x.
  have positive := nonnegative (b • x - y)
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, cross, self] at positive
  apply (mul_le_mul_iff_right₀ hb).mp
  change b * (∑ i, (y i) ^ 2) ≤ b * (b * (x ⬝ᵥ M.mulVec x))
  nlinarith only [positive, upper y]

private theorem richardson_step_sq_le {M : Matrix E E K} {a b : K} (ha : 0 < a)
    (hb : 0 < b) (symmetric : M.IsSymm)
    (lower : ∀ x, a * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ M.mulVec x)
    (upper : ∀ x, x ⬝ᵥ M.mulVec x ≤ b * ∑ i, (x i) ^ 2) (x : E → K) :
    (∑ i, ((x - b⁻¹ • M.mulVec x) i) ^ 2) ≤ (1 - a / b) * ∑ i, (x i) ^ 2 := by
  have nonnegative (z : E → K) : 0 ≤ z ⬝ᵥ M.mulVec z :=
    (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (lower z)
  have hinv : 0 ≤ b⁻¹ := inv_nonneg.mpr hb.le
  have scaledUpper :
      b⁻¹ * (b⁻¹ * ∑ i, (M.mulVec x i) ^ 2) ≤ b⁻¹ * (x ⬝ᵥ M.mulVec x) := by
    have bound := mulVec_sq_le hb symmetric nonnegative upper x
    calc
      _ ≤ b⁻¹ * (b⁻¹ * (b * (x ⬝ᵥ M.mulVec x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound hinv) hinv
      _ = _ := by rw [← mul_assoc b⁻¹ b, inv_mul_cancel₀ hb.ne', one_mul]
  have scaledLower := mul_le_mul_of_nonneg_left (lower x) hinv
  calc
    _ = (∑ i, (x i) ^ 2) - 2 * b⁻¹ * (x ⬝ᵥ M.mulVec x) +
        b⁻¹ * (b⁻¹ * ∑ i, (M.mulVec x i) ^ 2) := by
      rw [← dotProduct_self_eq (x - b⁻¹ • M.mulVec x), sub_dotProduct, dotProduct_sub,
        dotProduct_sub]
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm (M.mulVec x) x]
      rw [dotProduct_self_eq x, dotProduct_self_eq (M.mulVec x)]
      ring
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      nlinarith only [scaledUpper, scaledLower]

/-- The Euclidean squared error contracts with a rate expressed in the coefficient field. -/
theorem richardson_error_le {M : Matrix E E K} {a b : K} (ha : 0 < a) (hab : a ≤ b)
    (symmetric : M.IsSymm)
    (lower : ∀ x, a * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ M.mulVec x)
    (upper : ∀ x, x ⬝ᵥ M.mulVec x ≤ b * ∑ i, (x i) ^ 2) (q : E → K) (k : ℕ) :
    (∑ i, ((q - richardson M b (M.mulVec q) k) i) ^ 2) ≤
      (1 - a / b) ^ k * ∑ i, (q i) ^ 2 := by
  have hb := ha.trans_le hab
  have rate : 0 ≤ 1 - a / b := sub_nonneg.mpr ((div_le_one hb).mpr hab)
  induction k with
  | zero => simp [richardson]
  | succ k ih =>
    rw [richardson, sub_add_eq_sub_sub, ← Matrix.mulVec_sub, pow_succ', mul_assoc]
    exact (richardson_step_sq_le ha hb symmetric lower upper _).trans
      (mul_le_mul_of_nonneg_left ih rate)

/-- Reachability in at most the indicated number of steps from a set of vertices. -/
def reach {V : Type*} (adj : V → V → Prop) (seed : Set V) : ℕ → Set V
  | 0 => seed
  | k + 1 => reach adj seed k ∪ {i | ∃ j ∈ reach adj seed k, adj j i}

private theorem seed_subset_reach {V : Type*} (adj : V → V → Prop) (seed : Set V) (k : ℕ) :
    seed ⊆ reach adj seed k := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih => exact fun _ hi => Or.inl (ih hi)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- After `k + 1` iterations only the seed and its first `k` edge layers can be nonzero. -/
theorem richardson_supported {M : Matrix E E K} {b : K} {h : E → K}
    {adj : E → E → Prop} {seed : Set E}
    (sparse : ∀ i j, i ≠ j → ¬ adj j i → M i j = 0)
    (load : ∀ i ∉ seed, h i = 0) (k : ℕ) :
    ∀ i ∉ reach adj seed k, richardson M b h (k + 1) i = 0 := by
  induction k with
  | zero =>
    intro i hi
    simp [richardson, load i hi]
  | succ k ih =>
    intro i hi
    have outside : i ∉ reach adj seed k := fun h => hi (Or.inl h)
    have zeroLoad : h i = 0 := load i (fun hs => outside (seed_subset_reach adj seed k hs))
    have zeroMass : M.mulVec (richardson M b h (k + 1)) i = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      change M i j * richardson M b h (k + 1) j = 0
      by_cases hj : j ∈ reach adj seed k
      · have different : i ≠ j := by
          rintro rfl
          exact outside hj
        rw [sparse i j different (fun conn => hi (Or.inr ⟨j, hj, conn⟩)), zero_mul]
      · rw [ih j hj, mul_zero]
    rw [richardson, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ih i outside, zeroLoad, zeroMass,
      sub_self, smul_zero, add_zero]

private theorem copied_sum_le (copied : Finset E) (x : E → K) :
    (∑ i ∈ copied, (x i) ^ 2) ≤ ∑ i, (x i) ^ 2 :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- One estimate controls all copied coefficients of any solution of the localized mass equation. -/
theorem copied_tail_le {M : Matrix E E K} {a b : K} (ha : 0 < a) (hab : a ≤ b)
    (symmetric : M.IsSymm)
    (lower : ∀ x, a * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ M.mulVec x)
    (upper : ∀ x, x ⬝ᵥ M.mulVec x ≤ b * ∑ i, (x i) ^ 2)
    {adj : E → E → Prop} {seed : Set E}
    (sparse : ∀ i j, i ≠ j → ¬ adj j i → M i j = 0)
    (q : E → K) (load : ∀ i ∉ seed, M.mulVec q i = 0) (k : ℕ) (copied : Finset E)
    (outside : ∀ i ∈ copied, i ∉ reach adj seed k) :
    (∑ i ∈ copied, (q i) ^ 2) ≤ (1 - a / b) ^ (k + 1) * ∑ i, (q i) ^ 2 := by
  let error := q - richardson M b (M.mulVec q) (k + 1)
  calc
    _ = ∑ i ∈ copied, (error i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [error, Pi.sub_apply, richardson_supported sparse load k i (outside i hi), sub_zero]
    _ ≤ ∑ i, (error i) ^ 2 := copied_sum_le copied error
    _ ≤ _ := richardson_error_le ha hab symmetric lower upper q (k + 1)

section Incidence

variable {F : Type*}

/-- The edges incident to at least one seed face. -/
def seedEdges (incident : F → E → Prop) (seed : Set F) : Set E :=
  {i | ∃ c ∈ seed, incident c i}

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype E] in
/-- Cell loads that vanish on unsplit faces assemble to a load supported on seed edges. -/
theorem assembled_load_zero_off_seed [Fintype F] (incident : F → E → Prop) (seed : Set F)
    (localLoad : F → E → K) (localSupport : ∀ c i, ¬ incident c i → localLoad c i = 0)
    (zeroOutside : ∀ c ∉ seed, ∀ i, localLoad c i = 0) :
    ∀ i ∉ seedEdges incident seed, (∑ c, localLoad c i) = 0 := by
  intro i hi
  apply Finset.sum_eq_zero
  intro c _
  by_cases hc : c ∈ seed
  · exact localSupport c i (fun contains => hi ⟨c, hc, contains⟩)
  · exact zeroOutside c hc i

/-- An edge-graph step may use any face containing the two edges. -/
def coCell (incident : F → E → Prop) (i j : E) : Prop :=
  ∃ c, incident c i ∧ incident c j

/-- Adjacent faces share a full edge of the mesh. -/
def faceAdjacent (incident : F → E → Prop) (c d : F) : Prop :=
  c ≠ d ∧ ∃ i, incident c i ∧ incident d i

omit [Fintype E] in
private theorem incident_face_reach_succ {incident : F → E → Prop} {seed : Set F}
    {c d : F} {i : E} {k : ℕ} (reached : c ∈ reach (faceAdjacent incident) seed k)
    (hc : incident c i) (hd : incident d i) :
    d ∈ reach (faceAdjacent incident) seed (k + 1) := by
  by_cases same : c = d
  · subst d
    exact Or.inl reached
  · exact Or.inr ⟨c, reached, same, i, hc, hd⟩

omit [Fintype E] in
/-- Every face touching an edge reached in `k` steps is reached in `k + 1` dual steps. -/
theorem face_reach_of_edge_reach (incident : F → E → Prop) (seed : Set F)
    {i : E} {c : F} {k : ℕ} (edge : i ∈ reach (coCell incident) (seedEdges incident seed) k)
    (contains : incident c i) : c ∈ reach (faceAdjacent incident) seed (k + 1) := by
  induction k generalizing i c with
  | zero =>
    obtain ⟨d, hd, hdi⟩ := edge
    exact incident_face_reach_succ (k := 0) hd hdi contains
  | succ k ih =>
    rcases edge with h | ⟨j, hj, d, hdj, hdi⟩
    · exact Or.inl (ih h contains)
    · exact incident_face_reach_succ (ih hj hdj) hdi contains

/-- A copied edge can be witnessed by any incident face outside the writable radius. -/
theorem face_copied_tail_le {M : Matrix E E K} {a b : K} (ha : 0 < a) (hab : a ≤ b)
    (symmetric : M.IsSymm)
    (lower : ∀ x, a * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ M.mulVec x)
    (upper : ∀ x, x ⬝ᵥ M.mulVec x ≤ b * ∑ i, (x i) ^ 2)
    (incident : F → E → Prop) (seed : Set F)
    (sparse : ∀ i j, i ≠ j → ¬ coCell incident j i → M i j = 0)
    (q : E → K) (load : ∀ i ∉ seedEdges incident seed, M.mulVec q i = 0)
    (r : ℕ) (copied : Finset E)
    (outside : ∀ i ∈ copied, ∃ c, incident c i ∧ c ∉ reach (faceAdjacent incident) seed r) :
    (∑ i ∈ copied, (q i) ^ 2) ≤ (1 - a / b) ^ r * ∑ i, (q i) ^ 2 := by
  cases r with
  | zero => simpa only [pow_zero, one_mul] using copied_sum_le copied q
  | succ k =>
    apply copied_tail_le ha hab symmetric lower upper sparse q load k copied
    intro i hi reached
    obtain ⟨c, contains, far⟩ := outside i hi
    exact far (face_reach_of_edge_reach incident seed reached contains)

end Incidence

end Max.RemeshingMassProjectionTail

/-- info: 'Max.RemeshingMassProjectionTail.richardson_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMassProjectionTail.richardson_error_le

/-- info: 'Max.RemeshingMassProjectionTail.richardson_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMassProjectionTail.richardson_supported

/-- info: 'Max.RemeshingMassProjectionTail.copied_tail_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMassProjectionTail.copied_tail_le

/-- info: 'Max.RemeshingMassProjectionTail.assembled_load_zero_off_seed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMassProjectionTail.assembled_load_zero_off_seed

/-- info: 'Max.RemeshingMassProjectionTail.face_reach_of_edge_reach' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMassProjectionTail.face_reach_of_edge_reach

/-- info: 'Max.RemeshingMassProjectionTail.face_copied_tail_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMassProjectionTail.face_copied_tail_le
