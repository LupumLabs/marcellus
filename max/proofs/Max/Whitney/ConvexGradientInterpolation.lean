import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite smooth convex interpolation with uncertain gradients

The finite specification uses one corrected gradient at every site and one height
per site. Every ordered pair constrains the same table. A nonnegative balanced
edge weighting cancels the heights, and a box minimizer gives a lower bound on
the resulting convex quadratic. A strictly positive bound excludes every real
correction. The theorems here address the finite ordered-pair model.
-/

namespace Max.ConvexGradientInterpolation

open scoped BigOperators

set_option autoImplicit false

abbrev Table (n d : ℕ) (K : Type*) := Fin n → Fin d → K
abbrev Weights (n : ℕ) (K : Type*) := Fin n → Fin n → K

structure Input (n d : ℕ) (K : Type*) where
  L : K
  x : Table n d K
  lo : Table n d K
  hi : Table n d K

variable {n d : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Input.edge (p : Input n d K) (g : Table n d K) (i j : Fin n) : K :=
  ∑ c, (g i c * (p.x j c - p.x i c) + (g i c - g j c) ^ 2 / (2 * p.L))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem Input.edge_eq (p : Input n d K) (g : Table n d K) (i j : Fin n) :
    p.edge g i j = (∑ c, g i c * (p.x j c - p.x i c)) +
      (∑ c, (g i c - g j c) ^ 2) / (2 * p.L) := by
  simp only [Input.edge, Finset.sum_add_distrib, Finset.sum_div]

def Input.InBox (p : Input n d K) (g : Table n d K) : Prop :=
  ∀ i c, p.lo i c ≤ g i c ∧ g i c ≤ p.hi i c

def Input.Rows (p : Input n d K) (g : Table n d K) (h : Fin n → K) : Prop :=
  ∀ i j, p.edge g i j ≤ h j - h i

/-- Heights and gradients are shared by all ordered-pair rows. -/
def Input.Feasible (p : Input n d K) : Prop :=
  0 < p.L ∧ ∃ g h, p.InBox g ∧ p.Rows g h

def Balanced (A : Weights n K) : Prop := ∀ i, ∑ j, A i j = ∑ j, A j i

def Input.objective (p : Input n d K) (A : Weights n K) (g : Table n d K) : K :=
  ∑ i, ∑ j, A i j * p.edge g i j

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem balanced_height_sum {A : Weights n K} (balance : Balanced A) (h : Fin n → K) :
    ∑ i, ∑ j, A i j * (h j - h i) = 0 := by
  have same : (∑ j, (∑ i, A i j) * h j) = ∑ i, (∑ j, A i j) * h i :=
    Finset.sum_congr rfl fun i _ => congrArg (· * h i) (balance i).symm
  simp only [Finset.sum_mul] at same
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => A i j * h j), same, sub_self]

theorem Input.objective_nonpos {p : Input n d K} {A : Weights n K}
    {g : Table n d K} {h : Fin n → K} (nonneg : ∀ i j, 0 ≤ A i j)
    (balance : Balanced A) (rows : p.Rows g h) : p.objective A g ≤ 0 := by
  calc
    p.objective A g ≤ ∑ i, ∑ j, A i j * (h j - h i) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (rows i j) (nonneg i j)
    _ = 0 := balanced_height_sum balance h

private def Input.outCoeff (p : Input n d K) (A : Weights n K) (m : Table n d K)
    (i j : Fin n) (c : Fin d) : K :=
  A i j * (p.x j c - p.x i c + (m i c - m j c) / p.L)

private def Input.inCoeff (p : Input n d K) (A : Weights n K) (m : Table n d K)
    (i j : Fin n) (c : Fin d) : K := A i j * ((m j c - m i c) / p.L)

/-- Partial derivative of the weighted objective in the corrected coordinate `(i,c)`. -/
def Input.partialSlope (p : Input n d K) (A : Weights n K) (m : Table n d K)
    (i : Fin n) (c : Fin d) : K :=
  (∑ j, p.outCoeff A m i j c) + ∑ j, p.inCoeff A m j i c

/-- The remainder after subtracting the exact first-order change at a proposed minimizer. -/
def Input.residual (p : Input n d K) (A : Weights n K) (e : Table n d K) : K :=
  ∑ i, ∑ j, A i j * ∑ c, (e i c - e j c) ^ 2 / (2 * p.L)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_by_source (f : Fin n → Fin n → Fin d → K) (e : Table n d K) :
    (∑ i, ∑ j, ∑ c, f i j c * e i c) = ∑ i, ∑ c, (∑ j, f i j c) * e i c := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_by_target (f : Fin n → Fin n → Fin d → K) (e : Table n d K) :
    (∑ i, ∑ j, ∑ c, f i j c * e j c) = ∑ j, ∑ c, (∑ i, f i j c) * e j c := by
  rw [Finset.sum_comm]
  exact sum_by_source (fun j i c => f i j c) e

private theorem Input.edge_expansion (p : Input n d K) (Lpos : 0 < p.L) (A : Weights n K)
    (m e : Table n d K) (i j : Fin n) :
    A i j * p.edge (m + e) i j =
      A i j * p.edge m i j + (∑ c, p.outCoeff A m i j c * e i c) +
      (∑ c, p.inCoeff A m i j c * e j c) + A i j * ∑ c, (e i c - e j c) ^ 2 / (2 * p.L) := by
  simp only [Input.edge, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Pi.add_apply, Input.outCoeff, Input.inCoeff]
  field_simp [Lpos.ne']
  ring

/-- Exact quadratic expansion for any displacement of all table entries at once. -/
theorem Input.objective_expansion (p : Input n d K) (Lpos : 0 < p.L) (A : Weights n K)
    (m e : Table n d K) :
    p.objective A (m + e) = p.objective A m +
      (∑ i, ∑ c, p.partialSlope A m i c * e i c) + p.residual A e := by
  unfold Input.objective Input.residual
  simp_rw [p.edge_expansion Lpos A m e]
  simp only [Finset.sum_add_distrib, sum_by_source, sum_by_target, Input.partialSlope, add_mul]
  ring

/-- The two implications allow the feasible directions at every coordinate. At a
singleton neither implication has a strict premise, and in the interior both apply. -/
def Input.BoxSigns (p : Input n d K) (A : Weights n K) (m : Table n d K) : Prop :=
  ∀ i c, (p.lo i c < m i c → p.partialSlope A m i c ≤ 0) ∧
    (m i c < p.hi i c → 0 ≤ p.partialSlope A m i c)

theorem Input.linear_nonneg {p : Input n d K} {A : Weights n K} {m g : Table n d K}
    (signs : p.BoxSigns A m) (box : p.InBox g) :
    0 ≤ ∑ i, ∑ c, p.partialSlope A m i c * (g - m) i c := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro c _
  change 0 ≤ p.partialSlope A m i c * (g i c - m i c)
  rcases lt_trichotomy (g i c) (m i c) with hl | he | hg
  · exact mul_nonneg_of_nonpos_of_nonpos ((signs i c).1 ((box i c).1.trans_lt hl)) (sub_nonpos.mpr hl.le)
  · simp [he]
  · exact mul_nonneg ((signs i c).2 (hg.trans_le (box i c).2)) (sub_nonneg.mpr hg.le)

theorem Input.residual_nonneg {p : Input n d K} (Lpos : 0 < p.L) {A : Weights n K}
    (nonneg : ∀ i j, 0 ≤ A i j) (e : Table n d K) : 0 ≤ p.residual A e :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (nonneg i j)
    (Finset.sum_nonneg fun c _ => div_nonneg (sq_nonneg _) (by positivity))

/-- The box signs give a global lower bound with its full nonnegative quadratic remainder. -/
theorem Input.box_lower_bound {p : Input n d K} {A : Weights n K} {m g : Table n d K}
    (Lpos : 0 < p.L) (signs : p.BoxSigns A m) (box : p.InBox g) :
    p.objective A m + p.residual A (g - m) ≤ p.objective A g := by
  have expand := p.objective_expansion Lpos A m (g - m)
  rw [add_sub_cancel] at expand
  linarith [p.linear_nonneg signs box]

theorem Input.strict_exclusion {p : Input n d K} {A : Weights n K} {m : Table n d K}
    (nonneg : ∀ i j, 0 ≤ A i j) (balance : Balanced A)
    (signs : p.BoxSigns A m) (margin : 0 < p.objective A m) : ¬ p.Feasible := by
  rintro ⟨Lpos, g, h, box, rows⟩
  have low := p.box_lower_bound Lpos signs box
  have high := p.objective_nonpos nonneg balance rows
  linarith [p.residual_nonneg Lpos nonneg (g - m)]

/-- At zero minimum, feasible corrections have the same displacement on both ends
of each positive-weight edge. Anchored coordinates can propagate this equality. -/
theorem Input.equal_displacement_on_support {p : Input n d K} {A : Weights n K}
    {m g : Table n d K} {h : Fin n → K} (Lpos : 0 < p.L) (nonneg : ∀ i j, 0 ≤ A i j)
    (balance : Balanced A) (signs : p.BoxSigns A m) (minimum : 0 ≤ p.objective A m)
    (box : p.InBox g) (rows : p.Rows g h) {i j : Fin n} (active : 0 < A i j) (c : Fin d) :
    (g - m) i c = (g - m) j c := by
  let e := g - m
  have sqTerm (u v : Fin n) (q : Fin d) : 0 ≤ (e u q - e v q) ^ 2 / (2 * p.L) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have edgeTerm (u v : Fin n) : 0 ≤ A u v * ∑ q, (e u q - e v q) ^ 2 / (2 * p.L) :=
    mul_nonneg (nonneg u v) (Finset.sum_nonneg fun q _ => sqTerm u v q)
  have total : p.residual A e = 0 := le_antisymm
    (by linarith [p.box_lower_bound Lpos signs box, p.objective_nonpos nonneg balance rows])
    (p.residual_nonneg Lpos nonneg e)
  have bySite := (Finset.sum_eq_zero_iff_of_nonneg
    (fun u _ => Finset.sum_nonneg fun v _ => edgeTerm u v)).mp total i (Finset.mem_univ _)
  have byEdge := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => edgeTerm i v)).mp bySite j (Finset.mem_univ _)
  have byCoord := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sqTerm i j q)).mp
    ((mul_eq_zero.mp byEdge).resolve_left active.ne') c (Finset.mem_univ _)
  by_contra neq
  exact (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr neq)) (by positivity)).ne' byCoord

/-- Opposing rows at identical drives fix both the gradient and the height. -/
theorem Input.duplicate_agreement {p : Input n d K} {g : Table n d K} {h : Fin n → K}
    (Lpos : 0 < p.L) (rows : p.Rows g h) {i j : Fin n} (same : p.x i = p.x j) :
    g i = g j ∧ h i = h j := by
  let cost := ∑ c, (g i c - g j c) ^ 2 / (2 * p.L)
  have terms (c : Fin d) : 0 ≤ (g i c - g j c) ^ 2 / (2 * p.L) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have nonneg : 0 ≤ cost := Finset.sum_nonneg fun c _ => terms c
  have forward : p.edge g i j = cost := by simp [Input.edge, same, cost]
  have backward : p.edge g j i = cost := by
    simp only [Input.edge, same, sub_self, mul_zero, zero_add, cost]
    apply Finset.sum_congr rfl
    intro c _
    rw [sub_sq_comm]
  have hij := rows i j
  have hji := rows j i
  rw [forward] at hij
  rw [backward] at hji
  have zero : cost = 0 := by linarith
  refine ⟨?_, by linarith⟩
  funext c
  have zeroTerm := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => terms q)).mp zero c (Finset.mem_univ _)
  by_contra neq
  exact (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr neq)) (by positivity)).ne' zeroTerm

theorem Input.duplicate_conflict {p : Input n d K} {i j : Fin n} {c : Fin d}
    (same : p.x i = p.x j) (disjoint : p.hi j c < p.lo i c) : ¬ p.Feasible := by
  rintro ⟨Lpos, g, h, box, rows⟩
  have equal := congrFun (p.duplicate_agreement Lpos rows same).1 c
  linarith [(box i c).1, (box j c).2]

/-- Rational certificates bind every coordinate to its value in the real ordered-pair model. -/
def realTable (g : Table n d ℚ) : Table n d ℝ := fun i c => g i c

def Input.toReal (p : Input n d ℚ) : Input n d ℝ :=
  ⟨p.L, realTable p.x, realTable p.lo, realTable p.hi⟩

/-- Two distinct original labels with the same drive and disjoint intervals on
one coordinate. The rational input must have positive smoothness and ordered endpoints. -/
def Input.checkDuplicateConflict (p : Input n d ℚ) (i j : Fin n) (c : Fin d) : Bool :=
  decide (0 < p.L ∧ (∀ u q, p.lo u q ≤ p.hi u q) ∧ i ≠ j ∧
    (∀ q, p.x i q = p.x j q) ∧ p.hi j c < p.lo i c)

theorem Input.checkDuplicateConflict_sound {p : Input n d ℚ} {i j : Fin n} {c : Fin d}
    (checked : p.checkDuplicateConflict i j c = true) : ¬ p.toReal.Feasible := by
  obtain ⟨_, _, _, same, disjoint⟩ := of_decide_eq_true checked
  apply p.toReal.duplicate_conflict (i := i) (j := j) (c := c)
  · funext q
    change (p.x i q : ℝ) = p.x j q
    exact_mod_cast same q
  · change (p.hi j c : ℝ) < p.lo i c
    exact_mod_cast disjoint

@[simp] theorem Input.edge_toReal (p : Input n d ℚ) (g : Table n d ℚ) (i j : Fin n) :
    p.toReal.edge (realTable g) i j = (p.edge g i j : ℝ) := by
  simp [Input.toReal, realTable, Input.edge]

@[simp] theorem Input.objective_toReal (p : Input n d ℚ) (A : Weights n ℚ) (g : Table n d ℚ) :
    p.toReal.objective (realTable A) (realTable g) = (p.objective A g : ℝ) := by
  simp [Input.objective, realTable]

@[simp] theorem Input.partialSlope_toReal (p : Input n d ℚ) (A : Weights n ℚ) (m : Table n d ℚ)
    (i : Fin n) (c : Fin d) :
    p.toReal.partialSlope (realTable A) (realTable m) i c = (p.partialSlope A m i c : ℝ) := by
  simp [Input.partialSlope, Input.outCoeff, Input.inCoeff, Input.toReal, realTable]

@[simp] theorem Input.inBox_toReal (p : Input n d ℚ) (g : Table n d ℚ) :
    p.toReal.InBox (realTable g) ↔ p.InBox g := by
  simp [Input.InBox, Input.toReal, realTable]

@[simp] theorem Input.boxSigns_toReal (p : Input n d ℚ) (A : Weights n ℚ) (m : Table n d ℚ) :
    p.toReal.BoxSigns (realTable A) (realTable m) ↔ p.BoxSigns A m := by
  simp only [Input.BoxSigns, Input.partialSlope_toReal]
  change (∀ i c, ((p.lo i c : ℝ) < m i c → (p.partialSlope A m i c : ℝ) ≤ 0) ∧
    ((m i c : ℝ) < p.hi i c → 0 ≤ (p.partialSlope A m i c : ℝ))) ↔ _
  norm_cast

/-- Replay of the box and every ordered-pair inequality for one rational table. -/
def Input.checkAccept (p : Input n d ℚ) (g : Table n d ℚ) (h : Fin n → ℚ) : Bool :=
  @decide (0 < p.L ∧ p.InBox g ∧ p.Rows g h) (by unfold Input.InBox Input.Rows; infer_instance)

theorem Input.checkAccept_spec (p : Input n d ℚ) (g : Table n d ℚ) (h : Fin n → ℚ) :
    p.checkAccept g h = true ↔ 0 < p.toReal.L ∧ p.toReal.InBox (realTable g) ∧
      p.toReal.Rows (realTable g) (fun i => h i) := by
  simp only [Input.checkAccept, decide_eq_true_eq, Input.InBox, Input.Rows, Input.edge_toReal]
  change (0 < p.L ∧ (∀ i c, p.lo i c ≤ g i c ∧ g i c ≤ p.hi i c) ∧
    ∀ i j, p.edge g i j ≤ h j - h i) ↔
    (0 < (p.L : ℝ) ∧ (∀ i c, (p.lo i c : ℝ) ≤ g i c ∧ (g i c : ℝ) ≤ p.hi i c) ∧
    ∀ i j, (p.edge g i j : ℝ) ≤ (h j : ℝ) - (h i : ℝ))
  norm_cast

theorem Input.checkAccept_sound {p : Input n d ℚ} {g : Table n d ℚ} {h : Fin n → ℚ}
    (checked : p.checkAccept g h = true) : p.toReal.Feasible := by
  obtain ⟨Lpos, box, rows⟩ := (p.checkAccept_spec g h).mp checked
  exact ⟨Lpos, realTable g, fun i => h i, box, rows⟩

/-- A supplied nonzero circulation on distinct sites and a strictly positive lower bound. -/
def Input.RejectWitness (p : Input n d K) (A : Weights n K) (m : Table n d K) (γ : K) : Prop :=
  0 < p.L ∧ (∀ i j, 0 ≤ A i j) ∧ Balanced A ∧ (∀ i, A i i = 0) ∧
  (∃ i j, 0 < A i j) ∧ p.InBox m ∧ p.BoxSigns A m ∧ 0 < γ ∧ γ ≤ p.objective A m

/-- A false result means this particular rejection witness failed replay. -/
def Input.checkReject (p : Input n d ℚ) (A : Weights n ℚ) (m : Table n d ℚ) (γ : ℚ) : Bool :=
  @decide (p.RejectWitness A m γ) (by
    unfold Input.RejectWitness Balanced Input.InBox Input.BoxSigns
    infer_instance)

theorem Input.checkReject_spec (p : Input n d ℚ) (A : Weights n ℚ) (m : Table n d ℚ) (γ : ℚ) :
    p.checkReject A m γ = true ↔ p.RejectWitness A m γ := by simp [Input.checkReject]

theorem Input.rejectWitness_toReal {p : Input n d ℚ} {A : Weights n ℚ} {m : Table n d ℚ} {γ : ℚ}
    (valid : p.RejectWitness A m γ) : p.toReal.RejectWitness (realTable A) (realTable m) γ := by
  obtain ⟨Lpos, nonneg, balance, diagonal, active, box, signs, positive, bound⟩ := valid
  refine ⟨?_, ?_, ?_, ?_, ?_, (p.inBox_toReal m).mpr box, (p.boxSigns_toReal A m).mpr signs,
    by exact_mod_cast positive, ?_⟩
  · change 0 < (p.L : ℝ)
    exact_mod_cast Lpos
  · intro i j
    change 0 ≤ (A i j : ℝ)
    exact_mod_cast nonneg i j
  · intro i
    change ∑ j, (A i j : ℝ) = ∑ j, (A j i : ℝ)
    simpa only [Rat.cast_sum] using congrArg (fun r : ℚ => (r : ℝ)) (balance i)
  · intro i
    change (A i i : ℝ) = 0
    exact_mod_cast diagonal i
  · obtain ⟨i, j, h⟩ := active
    refine ⟨i, j, ?_⟩
    change 0 < (A i j : ℝ)
    exact_mod_cast h
  · rw [Input.objective_toReal]
    exact_mod_cast bound

/-- A successful witness proves the value at its candidate is the global minimum
over the real box, including irrational corrections. -/
theorem Input.checkReject_minimum {p : Input n d ℚ} {A : Weights n ℚ} {m : Table n d ℚ} {γ : ℚ}
    (checked : p.checkReject A m γ = true) :
    p.toReal.InBox (realTable m) ∧ ∀ g, p.toReal.InBox g →
      (p.objective A m : ℝ) ≤ p.toReal.objective (realTable A) g := by
  obtain ⟨Lpos, nonneg, _, _, _, box, signs, _, _⟩ :=
    p.rejectWitness_toReal ((p.checkReject_spec A m γ).mp checked)
  refine ⟨box, fun g hg => ?_⟩
  rw [← Input.objective_toReal]
  linarith [p.toReal.box_lower_bound Lpos signs hg, p.toReal.residual_nonneg Lpos nonneg (g - realTable m)]

theorem Input.checkReject_sound {p : Input n d ℚ} {A : Weights n ℚ} {m : Table n d ℚ} {γ : ℚ}
    (checked : p.checkReject A m γ = true) : ¬ p.toReal.Feasible := by
  obtain ⟨_, nonneg, balance, _, _, _, signs, positive, bound⟩ :=
    p.rejectWitness_toReal ((p.checkReject_spec A m γ).mp checked)
  exact p.toReal.strict_exclusion nonneg balance signs (positive.trans_le bound)

end Max.ConvexGradientInterpolation

/-- info: 'Max.ConvexGradientInterpolation.Input.objective_expansion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ConvexGradientInterpolation.Input.objective_expansion

/-- info: 'Max.ConvexGradientInterpolation.Input.equal_displacement_on_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ConvexGradientInterpolation.Input.equal_displacement_on_support

/-- info: 'Max.ConvexGradientInterpolation.Input.checkAccept_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ConvexGradientInterpolation.Input.checkAccept_sound

/-- info: 'Max.ConvexGradientInterpolation.Input.checkReject_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ConvexGradientInterpolation.Input.checkReject_sound
