import Max.Heat.BranchHeatFiberEvidence
import Max.Heat.BranchHeatRealProjection
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Exact coefficient-pair signs for a selected real square-root embedding. -/

namespace Max.BranchHeatQuadraticOracle

open BranchHeatVirtualSubstitution (Sign sgn radical radical_correct)
open BranchHeatVirtualSubstitution.Param (Column Oracle)
open Polynomial

set_option autoImplicit false

/-- The nonnegative rational radicand selects its nonnegative real square root. -/
structure Radicand where
  value : ℚ
  nonnegative : 0 ≤ value

/-- A rational expression in the selected square root. Addition and multiplication
work for every admitted radicand, including zero and rational squares. -/
structure Pair (d : Radicand) where
  constant : ℚ
  radicalCoeff : ℚ

/-- Scalar inputs for the fixed degree-four evaluator, in increasing degree order. -/
structure Coefficients where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ
  c4 : ℚ

def Coefficients.ofColumn (p : Column) : Coefficients :=
  ⟨p.val.coeff 0, p.val.coeff 1, p.val.coeff 2, p.val.coeff 3, p.val.coeff 4⟩

namespace Pair

variable {d : Radicand}

noncomputable def eval (x : Pair d) : ℝ :=
  (x.constant : ℝ) + (x.radicalCoeff : ℝ) * Real.sqrt (d.value : ℝ)

def ofRat (q : ℚ) : Pair d := ⟨q, 0⟩

def add (x y : Pair d) : Pair d :=
  ⟨x.constant + y.constant, x.radicalCoeff + y.radicalCoeff⟩

def mul (x y : Pair d) : Pair d :=
  ⟨x.constant * y.constant + x.radicalCoeff * y.radicalCoeff * d.value,
    x.constant * y.radicalCoeff + x.radicalCoeff * y.constant⟩

@[simp] theorem eval_ofRat (q : ℚ) : (ofRat (d := d) q).eval = q := by simp [ofRat, eval]

@[simp] theorem eval_add (x y : Pair d) : (x.add y).eval = x.eval + y.eval := by
  push_cast [add, eval]
  ring

@[simp] theorem eval_mul (x y : Pair d) : (x.mul y).eval = x.eval * y.eval := by
  have square : (Real.sqrt (d.value : ℝ)) ^ 2 = (d.value : ℝ) :=
    Real.sq_sqrt (by exact_mod_cast d.nonnegative)
  push_cast [mul, eval]
  linear_combination -(x.radicalCoeff : ℝ) * (y.radicalCoeff : ℝ) * square

private def ratSign (x : ℚ) : Sign :=
  if x < 0 then .neg else if x = 0 then .zero else .pos

private theorem ratSign_cast (x : ℚ) : ratSign x = sgn (x : ℝ) := by
  simp [ratSign, sgn]

/-- Form the norm only when testing cancellation between nonzero terms of opposite sign. -/
def sign (x : Pair d) : Sign :=
  let base := ratSign d.value
  let u := ratSign x.constant
  let v := ratSign x.radicalCoeff
  let normSign :=
    if base ≠ .zero ∧ u ≠ .zero ∧ v ≠ .zero ∧ u ≠ v then
      ratSign (x.constant ^ 2 - x.radicalCoeff ^ 2 * d.value)
    else .zero
  radical base u v normSign

theorem sign_correct (x : Pair d) : x.sign = sgn x.eval := by
  have normSign : ratSign (x.constant ^ 2 - x.radicalCoeff ^ 2 * d.value) =
      sgn ((x.constant : ℝ) ^ 2 - (x.radicalCoeff : ℝ) ^ 2 * (d.value : ℝ)) := by
    rw [ratSign_cast]
    push_cast
    rfl
  have full :
      x.sign = radical (ratSign d.value) (ratSign x.constant) (ratSign x.radicalCoeff)
        (ratSign (x.constant ^ 2 - x.radicalCoeff ^ 2 * d.value)) := by
    unfold sign
    dsimp only
    generalize ratSign d.value = base
    generalize ratSign x.constant = u
    generalize ratSign x.radicalCoeff = v
    cases base <;> cases u <;> cases v <;> simp [radical]
  rw [full, ratSign_cast d.value, ratSign_cast x.constant, ratSign_cast x.radicalCoeff, normSign]
  exact radical_correct (by exact_mod_cast d.nonnegative) _ _

/-- Four coefficient-pair multiplies in the supplied embedding suffice for every sign column. -/
def columnValue (z : Pair d) (p : Coefficients) : Pair d :=
  let step := fun acc c => (acc.mul z).add (ofRat c)
  step (step (step (step (ofRat p.c4) p.c3) p.c2) p.c1) p.c0

theorem columnValue_correct (z : Pair d) (p : Column) :
    (z.columnValue (Coefficients.ofColumn p)).eval =
      BranchHeatVirtualSubstitution.Param.value z.eval p.val := by
  rw [BranchHeatVirtualSubstitution.Param.value]
  change (z.columnValue (Coefficients.ofColumn p)).eval = p.val.eval₂ (Rat.castHom ℝ) z.eval
  rw [Polynomial.eval₂_eq_sum_range' (Rat.castHom ℝ) (Nat.lt_succ_of_le p.property) z.eval]
  norm_num [columnValue, Coefficients.ofColumn, Finset.sum_range_succ]
  ring

/-- This supplies the shared virtual-substitution kernel with signs in the
selected embedding. Inner root coordinates are implicit in that kernel. -/
def oracle (z : Pair d) : Oracle := fun p => (z.columnValue (Coefficients.ofColumn p)).sign

theorem oracle_correct (z : Pair d) :
    z.oracle = BranchHeatVirtualSubstitution.Param.actual z.eval := by
  funext p
  simp [oracle, sign_correct, columnValue_correct, BranchHeatVirtualSubstitution.Param.actual]

private def subRat (x : Pair d) (q : ℚ) : Pair d := ⟨x.constant - q, x.radicalCoeff⟩

@[simp] private theorem eval_subRat (x : Pair d) (q : ℚ) : (x.subRat q).eval = x.eval - q := by
  push_cast [subRat, eval]
  ring

private theorem sign_eq_pos (x : ℝ) : sgn x = .pos ↔ 0 < x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [BranchHeatVirtualSubstitution.sgn_neg h, h.not_gt]
  · simp
  · simp [BranchHeatVirtualSubstitution.sgn_pos h, h]

private theorem sign_eq_neg (x : ℝ) : sgn x = .neg ↔ x < 0 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [BranchHeatVirtualSubstitution.sgn_neg h, h]
  · simp
  · simp [BranchHeatVirtualSubstitution.sgn_pos h, h.not_gt]

private theorem sign_eq_zero (x : ℝ) : sgn x = .zero ↔ x = 0 := by
  by_cases neg : x < 0
  · simp [sgn, neg, neg.ne]
  · simp [sgn, neg]

/-- Check interval membership and the defining equation in the same embedding.
Root uniqueness comes from the outer cover. -/
def matchesSection (z : Pair d) (p : Coefficients) (lo hi : ℚ) : Bool :=
  decide ((z.subRat lo).sign = .pos) && decide ((z.subRat hi).sign = .neg) &&
    decide ((z.columnValue p).sign = .zero)

theorem matchesSection_correct (z : Pair d) (p : Column) (lo hi : ℚ) :
    z.matchesSection (Coefficients.ofColumn p) lo hi = true ↔
      ((lo : ℝ) < z.eval ∧ z.eval < (hi : ℝ)) ∧
        BranchHeatVirtualSubstitution.Param.value z.eval p.val = 0 := by
  simp [matchesSection, sign_correct, columnValue_correct, sign_eq_pos, sign_eq_neg,
    sign_eq_zero, sub_pos, sub_neg]

/-- A verified isolated root supplies the same signs as the named outer section. -/
theorem oracle_of_unique_root (z : Pair d) (p : Column) (lo hi : ℚ) (selected : ℝ)
    (unique : ∀ x : ℝ, ((lo : ℝ) < x ∧ x < (hi : ℝ)) ∧
      BranchHeatVirtualSubstitution.Param.value x p.val = 0 → x = selected)
    (checked : z.matchesSection (Coefficients.ofColumn p) lo hi = true) :
    z.oracle = BranchHeatVirtualSubstitution.Param.actual selected := by
  rw [oracle_correct, unique _ ((matchesSection_correct z p lo hi).mp checked)]

/-- The local evidence verdict refers to the same isolated section as the outer cover. -/
theorem check_fiber_at_unique_root (z : Pair d) (p : Column) (lo hi : ℚ) (selected : ℝ)
    (unique : ∀ x : ℝ, ((lo : ℝ) < x ∧ x < (hi : ℝ)) ∧
      BranchHeatVirtualSubstitution.Param.value x p.val = 0 → x = selected)
    (checked : z.matchesSection (Coefficients.ofColumn p) lo hi = true)
    (fiber : BranchHeatFiberEvidence.Fiber) (evidence : BranchHeatFiberEvidence.Evidence) :
    (BranchHeatFiberEvidence.check fiber z.oracle evidence).Claim fiber selected := by
  apply BranchHeatFiberEvidence.check_sound
  intro column _
  exact congrFun (z.oracle_of_unique_root p lo hi selected unique checked) column

end Pair

section Controls

private def four : Radicand := ⟨4, by decide⟩
private def two : Radicand := ⟨2, by decide⟩

/-- The two pairs have zero norm. Only the opposite-sign pair cancels in this embedding. -/
theorem zero_norm_cases : (⟨2, -1⟩ : Pair four).sign = .zero ∧
    (⟨2, 1⟩ : Pair four).sign = .pos := by decide +kernel

private def linearColumn : Coefficients := ⟨0, 1, 0, 0, 0⟩
private def rootColumn : Coefficients := ⟨-2, 0, 1, 0, 0⟩

/-- Both selected arguments solve the same polynomial and have different signs. -/
theorem conjugate_choices :
    ((⟨0, 1⟩ : Pair two).columnValue rootColumn).sign = .zero ∧
    ((⟨0, -1⟩ : Pair two).columnValue rootColumn).sign = .zero ∧
    ((⟨0, 1⟩ : Pair two).columnValue linearColumn).sign = .pos ∧
    ((⟨0, -1⟩ : Pair two).columnValue linearColumn).sign = .neg := by decide +kernel

/-- Open interval membership selects one of the two roots. -/
theorem opposite_section_refused :
    (⟨0, 1⟩ : Pair two).matchesSection rootColumn 0 2 = true ∧
    (⟨0, -1⟩ : Pair two).matchesSection rootColumn 0 2 = false ∧
    (⟨0, -1⟩ : Pair two).matchesSection rootColumn (-2) 0 = true := by decide +kernel

end Controls

section Pell

/-- The prefix of the expansion of `(1 + √2)^k` in the selected embedding. -/
def pell : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 =>
      let (p, q) := pell k
      (p + 2 * q, p + q)

theorem pell_norm (k : ℕ) : (pell k).1 ^ 2 - 2 * (pell k).2 ^ 2 = (-1 : ℤ) ^ k := by
  induction k with
  | zero => norm_num [pell]
  | succ k ih =>
    simp only [pell, pow_succ (-1 : ℤ) k]
    linear_combination -ih

private theorem pell_nonnegative (k : ℕ) : 0 < (pell k).1 ∧ 0 ≤ (pell k).2 := by
  induction k with
  | zero => norm_num [pell]
  | succ k ih =>
    simp only [pell]
    constructor <;> linarith [ih.1, ih.2]

/-- A recurrence witness determines the sign by parity. Its invariant is a
proof about the wide norm, so replay need not form those products. -/
theorem pell_difference_sign (k : ℕ) :
    sgn ((pell k).1 - (pell k).2 * Real.sqrt 2) =
      if k % 2 = 0 then .pos else .neg := by
  have ppos : (0 : ℝ) < (pell k).1 := by exact_mod_cast (pell_nonnegative k).1
  have qnonneg : (0 : ℝ) ≤ (pell k).2 := by exact_mod_cast (pell_nonnegative k).2
  have positive : 0 < (pell k).1 + (pell k).2 * Real.sqrt 2 :=
    add_pos_of_pos_of_nonneg ppos (mul_nonneg qnonneg (Real.sqrt_nonneg _))
  have invariant : ((pell k).1 : ℝ) ^ 2 - 2 * ((pell k).2 : ℝ) ^ 2 = (-1 : ℝ) ^ k := by
    exact_mod_cast pell_norm k
  calc
    _ = sgn (((pell k).1 + (pell k).2 * Real.sqrt 2) *
          ((pell k).1 - (pell k).2 * Real.sqrt 2)) := (BranchHeatVirtualSubstitution.sgn_scale positive _).symm
    _ = sgn ((-1 : ℝ)^k) := by
      congr 1
      have sqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linear_combination invariant - ((pell k).2 : ℝ)^2 * sqrt_sq
    _ = _ := by
      rw [neg_one_pow_eq_pow_mod_two]
      rcases Nat.mod_two_eq_zero_or_one k with zero | one
      · simp [zero, BranchHeatVirtualSubstitution.sgn_pos (by norm_num : (0 : ℝ) < 1)]
      · simp [one, BranchHeatVirtualSubstitution.sgn_neg (by norm_num : (-1 : ℝ) < 0)]

/-- At unit scale, drop `√(1/8)`, and compliance `1/2`, the Pell baseline meets
the floor exactly for even indices. -/
theorem pell_floor_iff (k : ℕ) (positive : 0 < k) :
    BranchHeatRealProjection.floorPower ⟨1, by decide⟩ (1 / 2) (Real.sqrt (1 / 8)) ≤
      (2 * (pell k).1 - (pell k).2) / (4 * (pell k).2) ↔
      k % 2 = 0 := by
  have sqrtTwo : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have drop : Real.sqrt (1 / 8) = Real.sqrt 2 / 4 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [div_pow, sqrtTwo, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    norm_num
  have floor : BranchHeatRealProjection.floorPower ⟨1, by decide⟩ (1 / 2) (Real.sqrt (1 / 8)) =
      Real.sqrt 2 / 2 - 1 / 4 := by
    rw [BranchHeatRealProjection.floorPower, drop]
    norm_num
    nlinarith only [sqrtTwo]
  rw [floor]
  have qpos : (0 : ℝ) < (pell k).2 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    have pos : (0 : ℤ) < (pell (n+1)).2 := by
      simpa only [pell] using add_pos_of_pos_of_nonneg (pell_nonnegative n).1 (pell_nonnegative n).2
    exact_mod_cast pos
  rw [le_div_iff₀ (by positivity)]
  have rewrite :
      (Real.sqrt 2 / 2 - 1 / 4) * (4 * (pell k).2) ≤ 2 * (pell k).1 - (pell k).2 ↔
        0 ≤ (pell k).1 - (pell k).2 * Real.sqrt 2 := by
    constructor <;> intro h <;> linarith only [h]
  rw [rewrite]
  have signs := pell_difference_sign k
  by_cases parity : k % 2 = 0
  · rw [if_pos parity] at signs
    simp only [parity, iff_true]
    by_contra negative
    rw [BranchHeatVirtualSubstitution.sgn_neg (lt_of_not_ge negative)] at signs
    exact Sign.noConfusion signs
  · rw [if_neg parity] at signs
    simp only [parity, iff_false]
    intro nonnegative
    rcases nonnegative.eq_or_lt with h | h
    · simp [← h] at signs
    · rw [BranchHeatVirtualSubstitution.sgn_pos h] at signs
      exact Sign.noConfusion signs

private def width (x : ℤ) : ℕ := x.natAbs.log2 + 1

private def controlWidths (k : ℕ) : ℕ × ℕ :=
  let (p, q) := pell k
  (max (width p) (width q), max (width (p ^ 2)) (width (2 * q ^ 2)))

#guard decide (controlWidths 1649 = (2096, 4192))
#guard decide (controlWidths 1650 = (2098, 4195))

end Pell

end Max.BranchHeatQuadraticOracle

/-- info: 'Max.BranchHeatQuadraticOracle.Pair.oracle_of_unique_root' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatQuadraticOracle.Pair.oracle_of_unique_root

/-- info: 'Max.BranchHeatQuadraticOracle.conjugate_choices' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatQuadraticOracle.conjugate_choices

/-- info: 'Max.BranchHeatQuadraticOracle.pell_floor_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatQuadraticOracle.pell_floor_iff
