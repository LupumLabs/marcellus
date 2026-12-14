import Max.Fracture.FrozenPatchMomentCertificates
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

/-! # Sharp next-step heat bounds for an unknown signed support

For the unknown-drive capture `(8, 5, 29/8)`, quartic slacks give the sharp heat
bounds at update one and zero voltage. Equality exposes the drive nodes.
-/

namespace Max.FrozenPatchUnknownSupport

open Max.FrozenPatchMomentCertificates
open Polynomial
open scoped BigOperators
set_option autoImplicit false

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The measured mass and first two signed-drive moments in the unknown-drive control. -/
structure MatchesCapture (e g : ι → ℝ) : Prop where
  mass : moment e g 0 = 8
  first : moment e g 1 = 5
  second : moment e g 2 = 29 / 8

/-- Heat at zero terminal voltage after one declared material update. -/
abbrev heat (e g : ι → ℝ) : ℝ := weightedEval e g (heatPolynomial 1 0)

def lowerHeat : ℝ := 20939 / 9216

def upperHeat : ℝ := 2871 / 1024

def lowerPolynomial : ℝ[X] :=
  C (-35 / 128) * X ^ 2 + C (13475 / 13824) * X + C (-2783 / 13824)

def upperPolynomial : ℝ[X] :=
  C (35 / 64) * X ^ 2 + C (841 / 8192)

def lowerSlack : ℝ[X] := C (1 / 2) * (1 - X) * (X - C (11 / 24)) ^ 2 * (X + C (23 / 12))

def upperSlack : ℝ[X] := C (1 / 2) * (X ^ 2 - C (29 / 64)) ^ 2

theorem lowerSlack_identity : heatPolynomial 1 0 - lowerPolynomial = lowerSlack := by
  apply Polynomial.funext
  intro x
  simp only [lowerPolynomial, lowerSlack, eval_sub, heatPolynomial_at, pow_one,
    zero_add, eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_one]
  ring

theorem upperSlack_identity : upperPolynomial - heatPolynomial 1 0 = upperSlack := by
  apply Polynomial.funext
  intro x
  simp only [upperPolynomial, upperSlack, eval_sub, heatPolynomial_at, pow_one,
    zero_add, eval_mul, eval_add, eval_pow, eval_C, eval_X]
  ring

private theorem weightedEval_C_mul_X_pow (e g : ι → ℝ) (a : ℝ) (k : ℕ) :
    weightedEval e g (C a * X ^ k) = a * moment e g k := by
  rw [← smul_eq_C_mul, map_smul, weightedEval_X_pow, smul_eq_mul]

private theorem weightedEval_quadratic (e g : ι → ℝ) (a b c : ℝ) :
    weightedEval e g (C a * X ^ 2 + C b * X + C c) =
      a * moment e g 2 + b * moment e g 1 + c * moment e g 0 := by
  rw [show C a * X ^ 2 + C b * X + C c =
    C a * X ^ 2 + C b * X ^ 1 + C c * X ^ 0 by simp]
  simp only [map_add, weightedEval_C_mul_X_pow]

theorem lowerPolynomial_eval {e g : ι → ℝ} (hc : MatchesCapture e g) :
    weightedEval e g lowerPolynomial = lowerHeat := by
  rw [lowerPolynomial, weightedEval_quadratic, hc.mass, hc.first, hc.second]
  norm_num [lowerHeat]

theorem upperPolynomial_eval {e g : ι → ℝ} (hc : MatchesCapture e g) :
    weightedEval e g upperPolynomial = upperHeat := by
  unfold upperPolynomial
  rw [show C (35 / 64 : ℝ) * X ^ 2 + C (841 / 8192) =
    C (35 / 64) * X ^ 2 + C 0 * X + C (841 / 8192) by simp]
  rw [weightedEval_quadratic, hc.mass, hc.first, hc.second]
  norm_num [upperHeat]

theorem heat_sub_lower {e g : ι → ℝ} (hc : MatchesCapture e g) :
    heat e g - lowerHeat = weightedEval e g lowerSlack := by
  rw [← lowerSlack_identity, map_sub, lowerPolynomial_eval hc]

theorem upper_sub_heat {e g : ι → ℝ} (hc : MatchesCapture e g) :
    upperHeat - heat e g = weightedEval e g upperSlack := by
  rw [← upperSlack_identity, map_sub, upperPolynomial_eval hc]

theorem heat_eq_second_sub_fourth (e g : ι → ℝ) :
    heat e g = moment e g 2 - moment e g 4 / 2 := by
  have hpoly : heatPolynomial 1 0 = X ^ 2 - C (1 / 2) * X ^ 4 := by
    apply Polynomial.funext
    intro x
    simp only [heatPolynomial_at, pow_one, zero_add, eval_sub, eval_mul,
      eval_pow, eval_X, eval_C]
    ring
  rw [heat, hpoly, map_sub, weightedEval_X_pow, weightedEval_C_mul_X_pow]
  ring

theorem lowerSlack_nonneg {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ lowerSlack.eval x := by
  simp only [lowerSlack, eval_mul, eval_C, eval_sub, eval_one, eval_X, eval_pow, eval_add]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.2))
    (sq_nonneg _)) (by linarith only [hx.1])

theorem upperSlack_nonneg (x : ℝ) : 0 ≤ upperSlack.eval x := by
  simp only [upperSlack, eval_mul, eval_C, eval_sub, eval_X, eval_pow]
  exact mul_nonneg (by norm_num) (sq_nonneg _)

/-- The lower quartic slack vanishes only at the interior node and the right boundary. -/
theorem lowerSlack_eq_zero_iff {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    lowerSlack.eval x = 0 ↔ x = 11 / 24 ∨ x = 1 := by
  have last : x + 23 / 12 ≠ 0 := by linarith only [hx.1]
  simp only [lowerSlack, eval_mul, eval_C, eval_sub, eval_one, eval_X, eval_pow, eval_add,
    mul_eq_zero, last, or_false, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), sub_eq_zero]
  norm_num
  exact or_comm.trans (or_congr_right eq_comm)

private theorem sqrt29_sq : (Real.sqrt 29) ^ 2 = 29 := Real.sq_sqrt (by norm_num)

private theorem sqrt29_lt_six : Real.sqrt 29 < 6 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

private theorem five_lt_sqrt29 : 5 < Real.sqrt 29 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

/-- The upper quartic slack vanishes at two distinct, interior algebraic nodes. -/
theorem upperSlack_eq_zero_iff (x : ℝ) :
    upperSlack.eval x = 0 ↔ x = -(Real.sqrt 29 / 8) ∨ x = Real.sqrt 29 / 8 := by
  simp only [upperSlack, eval_mul, eval_C, eval_sub, eval_X, eval_pow, mul_eq_zero,
    pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), sub_eq_zero]
  norm_num
  rw [← show (Real.sqrt 29 / 8) ^ 2 = 29 / 64 by rw [div_pow, sqrt29_sq]; norm_num,
    sq_eq_sq_iff_eq_or_eq_neg, or_comm]

/-- Each bound holds for every finite nonnegative state on the closed support. -/
theorem heat_bounds {e g : ι → ℝ} (hc : MatchesCapture e g)
    (hs : ∀ i, e i ∈ Set.Icc (-1 : ℝ) 1) (hg : ∀ i, 0 ≤ g i) :
    lowerHeat ≤ heat e g ∧ heat e g ≤ upperHeat := by
  constructor
  · apply sub_nonneg.mp
    rw [heat_sub_lower hc]
    exact weightedEval_nonnegative hg (fun i => lowerSlack_nonneg (hs i))
  · apply sub_nonneg.mp
    rw [upper_sub_heat hc]
    exact weightedEval_nonnegative hg (fun i => upperSlack_nonneg (e i))

theorem fourth_moment_bounds {e g : ι → ℝ} (hc : MatchesCapture e g)
    (hs : ∀ i, e i ∈ Set.Icc (-1 : ℝ) 1) (hg : ∀ i, 0 ≤ g i) :
    841 / 512 ≤ moment e g 4 ∧ moment e g 4 ≤ 12469 / 4608 := by
  obtain ⟨hl, hu⟩ := heat_bounds hc hs hg
  rw [heat_eq_second_sub_fourth, hc.second, lowerHeat] at hl
  rw [heat_eq_second_sub_fourth, hc.second, upperHeat] at hu
  exact ⟨by linarith only [hu], by linarith only [hl]⟩

theorem heat_eq_lower_iff {e g : ι → ℝ} (hc : MatchesCapture e g)
    (hs : ∀ i, e i ∈ Set.Icc (-1 : ℝ) 1) (hg : ∀ i, 0 < g i) :
    heat e g = lowerHeat ↔ ∀ i, e i = 11 / 24 ∨ e i = 1 := by
  rw [← sub_eq_zero, heat_sub_lower hc, weightedEval_eq_zero_iff_of_positive hg
    (fun i => lowerSlack_nonneg (hs i))]
  exact forall_congr' (fun i => lowerSlack_eq_zero_iff (hs i))

theorem heat_eq_upper_iff {e g : ι → ℝ} (hc : MatchesCapture e g)
    (hg : ∀ i, 0 < g i) :
    heat e g = upperHeat ↔ ∀ i, e i = -(Real.sqrt 29 / 8) ∨ e i = Real.sqrt 29 / 8 := by
  rw [eq_comm, ← sub_eq_zero, upper_sub_heat hc,
    weightedEval_eq_zero_iff_of_positive hg (fun i => upperSlack_nonneg (e i))]
  exact forall_congr' (fun i => upperSlack_eq_zero_iff (e i))

/-- The captured variance is positive, so the support cannot be a singleton. -/
theorem not_constant {e g : ι → ℝ} (hc : MatchesCapture e g) (x : ℝ) :
    ¬ ∀ i, e i = x := by
  intro he
  have hmass := hc.mass
  have hfirst := hc.first
  have hsecond := hc.second
  simp only [moment, he, pow_zero, pow_one, mul_one, ← Finset.sum_mul] at hmass hfirst hsecond
  rw [hmass] at hfirst hsecond
  have hx : x = 5 / 8 := by linarith only [hfirst]
  rw [hx] at hsecond
  norm_num at hsecond

theorem lowerHeat_lt_of_open_support {e g : ι → ℝ} (hc : MatchesCapture e g)
    (hs : ∀ i, e i ∈ Set.Ioo (-1 : ℝ) 1) (hg : ∀ i, 0 < g i) :
    lowerHeat < heat e g := by
  have closed : ∀ i, e i ∈ Set.Icc (-1 : ℝ) 1 := fun i => Set.Ioo_subset_Icc_self (hs i)
  refine (heat_bounds hc closed (fun i => (hg i).le)).1.lt_of_ne ?_
  intro he
  have he' := (heat_eq_lower_iff hc closed hg).mp he.symm
  exact not_constant hc (11 / 24) (fun i => (he' i).resolve_right (hs i).2.ne)

theorem heat_lt_upper_of_rational_nodes {e g : ι → ℝ} (hc : MatchesCapture e g)
    (hg : ∀ i, 0 < g i) (hr : ∀ i, ∃ q : ℚ, (q : ℝ) = e i) :
    heat e g < upperHeat := by
  have hbound : heat e g ≤ upperHeat := by
    apply sub_nonneg.mp
    rw [upper_sub_heat hc]
    exact weightedEval_nonnegative (fun i => (hg i).le) (fun i => upperSlack_nonneg (e i))
  refine hbound.lt_of_ne ?_
  intro he
  have hsqrt : Irrational (Real.sqrt 29) := by
    exact Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 29)
  have hpos : Irrational (Real.sqrt 29 / 8) :=
    by simpa using hsqrt.div_ratCast (by norm_num : (8 : ℚ) ≠ 0)
  have hneg : Irrational (-(Real.sqrt 29 / 8)) := hpos.neg
  apply not_constant hc 0
  intro i
  obtain ⟨q, hq⟩ := hr i
  rcases (heat_eq_upper_iff hc hg).mp he i with h | h
  · exact (hneg ⟨q, hq.trans h⟩).elim
  · exact (hpos ⟨q, hq.trans h⟩).elim

def lowerNodes : Fin 2 → ℝ := ![11 / 24, 1]

def lowerWeights : Fin 2 → ℝ := ![72 / 13, 32 / 13]

def upperNodes : Fin 2 → ℝ := ![-(Real.sqrt 29 / 8), Real.sqrt 29 / 8]

def upperWeights : Fin 2 → ℝ := ![4 - 20 / Real.sqrt 29, 4 + 20 / Real.sqrt 29]

private theorem injective_fin_two {e : Fin 2 → ℝ} (hne : e 0 ≠ e 1) :
    Function.Injective e := by
  intro i j he
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hne he).elim
  · exact (hne he.symm).elim
  · rfl

theorem lowerWitness :
    Function.Injective lowerNodes ∧ (∀ i, lowerNodes i ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ i, 0 < lowerWeights i) ∧ MatchesCapture lowerNodes lowerWeights ∧
      heat lowerNodes lowerWeights = lowerHeat := by
  have inj : Function.Injective lowerNodes := injective_fin_two (by norm_num [lowerNodes])
  have hs : ∀ i, lowerNodes i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i
    fin_cases i <;> norm_num [lowerNodes]
  have hg : ∀ i, 0 < lowerWeights i := by
    intro i
    fin_cases i <;> norm_num [lowerWeights]
  have hc : MatchesCapture lowerNodes lowerWeights := by
    constructor <;> norm_num [moment, Fin.sum_univ_two, lowerNodes, lowerWeights]
  exact ⟨inj, hs, hg, hc, (heat_eq_lower_iff hc hs hg).mpr
    (by intro i; fin_cases i <;> simp [lowerNodes])⟩

theorem upperWitness :
    Function.Injective upperNodes ∧ (∀ i, upperNodes i ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ i, 0 < upperWeights i) ∧ MatchesCapture upperNodes upperWeights ∧
      heat upperNodes upperWeights = upperHeat := by
  have hroot : 0 < Real.sqrt 29 := by linarith only [five_lt_sqrt29]
  have hinv : 20 / Real.sqrt 29 < 4 :=
    (div_lt_iff₀ hroot).mpr (by linarith only [five_lt_sqrt29])
  have inj : Function.Injective upperNodes := by
    apply injective_fin_two
    change -(Real.sqrt 29 / 8) ≠ Real.sqrt 29 / 8
    exact ne_of_lt (by linarith only [hroot])
  have hs : ∀ i, upperNodes i ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [Fin.forall_fin_two]
    change ((-1 : ℝ) < -(Real.sqrt 29 / 8) ∧ -(Real.sqrt 29 / 8) < 1) ∧
      ((-1 : ℝ) < Real.sqrt 29 / 8 ∧ Real.sqrt 29 / 8 < 1)
    constructor <;> constructor <;> linarith only [hroot, sqrt29_lt_six]
  have hg : ∀ i, 0 < upperWeights i := by
    rw [Fin.forall_fin_two]
    exact ⟨sub_pos.mpr hinv, by change 0 < 4 + 20 / Real.sqrt 29; positivity⟩
  have hc : MatchesCapture upperNodes upperWeights := by
    constructor
    · simp [moment, Fin.sum_univ_two, upperWeights]
      ring
    · simp only [moment, Fin.sum_univ_two, pow_one, upperNodes, upperWeights,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hroot.ne']
      ring
    · have hsq : (Real.sqrt 29 / 8) ^ 2 = 29 / 64 := by
        rw [div_pow, sqrt29_sq]
        norm_num
      simp only [moment, Fin.sum_univ_two, upperNodes, upperWeights, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_sq, hsq]
      ring
  exact ⟨inj, hs, hg, hc, (heat_eq_upper_iff hc hg).mpr
    (by intro i; fin_cases i <;> simp [upperNodes])⟩

private theorem range_eq_pair {e g : ι → ℝ} (hc : MatchesCapture e g) {a b : ℝ}
    (hs : ∀ i, e i = a ∨ e i = b) : Set.range e = {a, b} := by
  have ha : a ∈ Set.range e := by
    by_contra absent
    exact not_constant hc b (fun i => (hs i).resolve_left (fun hi => absent ⟨i, hi⟩))
  have hb : b ∈ Set.range e := by
    by_contra absent
    exact not_constant hc a (fun i => (hs i).resolve_right (fun hi => absent ⟨i, hi⟩))
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact hs i
  · rintro (rfl | rfl)
    · exact ha
    · exact hb

theorem lower_endpoint_support {e g : ι → ℝ} (hc : MatchesCapture e g)
    (hs : ∀ i, e i ∈ Set.Icc (-1 : ℝ) 1) (hg : ∀ i, 0 < g i) (h : heat e g = lowerHeat) :
    Set.range e = {11 / 24, 1} :=
  range_eq_pair hc ((heat_eq_lower_iff hc hs hg).mp h)

theorem upper_endpoint_support {e g : ι → ℝ} (hc : MatchesCapture e g) (hg : ∀ i, 0 < g i)
    (h : heat e g = upperHeat) : Set.range e = {-(Real.sqrt 29 / 8), Real.sqrt 29 / 8} :=
  range_eq_pair hc ((heat_eq_upper_iff hc hg).mp h)

private theorem card_le_two_of_pair {e : ι → ℝ} (inj : Function.Injective e) {a b : ℝ}
    (hs : ∀ i, e i = a ∨ e i = b) : Fintype.card ι ≤ 2 := by
  classical
  let nodes : Finset ℝ := {a, b}
  let f (i : ι) : nodes := ⟨e i, by simpa [nodes] using hs i⟩
  have hf : Function.Injective f := fun _ _ h => inj (congrArg Subtype.val h)
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe] at hcard
  exact hcard.trans (by simpa [nodes] using Finset.card_insert_le a ({b} : Finset ℝ))

theorem heat_strict_bounds_of_more_than_two {e g : ι → ℝ} (hc : MatchesCapture e g)
    (hs : ∀ i, e i ∈ Set.Icc (-1 : ℝ) 1) (hg : ∀ i, 0 < g i)
    (inj : Function.Injective e) (large : 2 < Fintype.card ι) :
    lowerHeat < heat e g ∧ heat e g < upperHeat := by
  obtain ⟨hl, hu⟩ := heat_bounds hc hs (fun i => (hg i).le)
  constructor
  · refine hl.lt_of_ne (fun eq => (not_le_of_gt large) ?_)
    exact card_le_two_of_pair inj ((heat_eq_lower_iff hc hs hg).mp eq.symm)
  · refine hu.lt_of_ne (fun eq => (not_le_of_gt large) ?_)
    exact card_le_two_of_pair inj ((heat_eq_upper_iff hc hg).mp eq)

theorem one_atom_impossible (e g : Fin 1 → ℝ) : ¬ MatchesCapture e g :=
  fun hc => not_constant hc (e 0) (by intro i; fin_cases i; rfl)

section TwoAtoms

/-- The lower drive is the captured mean minus the positive free parameter. -/
def parameterNodes (t : ℝ) : Fin 2 → ℝ := ![5 / 8 - t, 5 / 8 + 1 / (16 * t)]

def parameterWeights (t : ℝ) : Fin 2 → ℝ := ![8 / (16 * t ^ 2 + 1), 128 * t ^ 2 / (16 * t ^ 2 + 1)]

def nodeSum (t : ℝ) : ℝ := parameterNodes t 0 + parameterNodes t 1

theorem nodeSum_eq (t : ℝ) : nodeSum t = 5 / 4 - t + 1 / (16 * t) := by
  change (5 / 8 - t) + (5 / 8 + 1 / (16 * t)) = _
  ring

private theorem rightNode_margin {t : ℝ} (ht : 0 < t) :
    (1 - parameterNodes t 1) * (16 * t) = 6 * t - 1 := by
  change (1 - (5 / 8 + 1 / (16 * t))) * (16 * t) = _
  field_simp [ht.ne']
  ring

theorem parameterNodes_closed_iff {t : ℝ} (ht : 0 < t) :
    (∀ i, parameterNodes t i ∈ Set.Icc (-1 : ℝ) 1) ↔ t ∈ Set.Icc (1 / 6) (13 / 8) := by
  have ht16 : 0 < 16 * t := by positivity
  have right : parameterNodes t 1 ≤ 1 ↔ 1 / 6 ≤ t := by
    rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right ht16, rightNode_margin ht]
    constructor <;> intro h <;> linarith only [h]
  have zlower : -1 < parameterNodes t 1 := by
    change (-1 : ℝ) < 5 / 8 + 1 / (16 * t)
    linarith only [show 0 < 1 / (16 * t) by positivity]
  rw [Fin.forall_fin_two]
  change ((-1 : ℝ) ≤ 5 / 8 - t ∧ 5 / 8 - t ≤ 1) ∧
    ((-1 : ℝ) ≤ parameterNodes t 1 ∧ parameterNodes t 1 ≤ 1) ↔
    1 / 6 ≤ t ∧ t ≤ 13 / 8
  rw [right]
  constructor
  · intro h
    exact ⟨h.2.2, by linarith only [h.1.1]⟩
  · intro h
    exact ⟨⟨by linarith only [h.2], by linarith only [ht]⟩, zlower.le, h.1⟩

theorem parameterNodes_open_iff {t : ℝ} (ht : 0 < t) :
    (∀ i, parameterNodes t i ∈ Set.Ioo (-1 : ℝ) 1) ↔ t ∈ Set.Ioo (1 / 6) (13 / 8) := by
  have ht16 : 0 < 16 * t := by positivity
  have right : parameterNodes t 1 < 1 ↔ 1 / 6 < t := by
    rw [← sub_pos, ← mul_pos_iff_of_pos_right ht16, rightNode_margin ht]
    constructor <;> intro h <;> linarith only [h]
  have zlower : -1 < parameterNodes t 1 := by
    change (-1 : ℝ) < 5 / 8 + 1 / (16 * t)
    linarith only [show 0 < 1 / (16 * t) by positivity]
  rw [Fin.forall_fin_two]
  change ((-1 : ℝ) < 5 / 8 - t ∧ 5 / 8 - t < 1) ∧
    ((-1 : ℝ) < parameterNodes t 1 ∧ parameterNodes t 1 < 1) ↔
    1 / 6 < t ∧ t < 13 / 8
  rw [right]
  constructor
  · intro h
    exact ⟨h.2.2, by linarith only [h.1.1]⟩
  · intro h
    exact ⟨⟨by linarith only [h.2], by linarith only [ht]⟩, zlower, h.1⟩

theorem parameter_fit {t : ℝ} (ht : 0 < t) :
    parameterNodes t 0 < parameterNodes t 1 ∧
      (∀ i, 0 < parameterWeights t i) ∧ MatchesCapture (parameterNodes t) (parameterWeights t) := by
  have hd : 0 < 16 * t ^ 2 + 1 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · change 5 / 8 - t < 5 / 8 + 1 / (16 * t)
    linarith only [ht, show 0 < 1 / (16 * t) by positivity]
  · rw [Fin.forall_fin_two]
    change 0 < 8 / (16 * t ^ 2 + 1) ∧ 0 < 128 * t ^ 2 / (16 * t ^ 2 + 1)
    constructor <;> positivity
  · constructor <;> simp [moment, Fin.sum_univ_two, parameterNodes, parameterWeights] <;>
      field_simp [ht.ne', hd.ne'] <;> ring

/-- The quadratic vanishing at the two drives gives a moment recurrence. -/
theorem two_atom_recurrence (e g : Fin 2 → ℝ) (k : ℕ) :
    moment e g (k + 2) = (e 0 + e 1) * moment e g (k + 1) - e 0 * e 1 * moment e g k := by
  simp only [moment, Fin.sum_univ_two, pow_add]
  ring

theorem two_atom_product {e g : Fin 2 → ℝ} (hc : MatchesCapture e g) :
    e 0 * e 1 = 5 * (e 0 + e 1) / 8 - 29 / 64 := by
  have step : (29 / 8 : ℝ) = (e 0 + e 1) * 5 - e 0 * e 1 * 8 := by
    simpa only [zero_add, hc.mass, hc.first, hc.second] using two_atom_recurrence e g 0
  nlinarith only [step]

theorem two_atom_third_moment {e g : Fin 2 → ℝ} (hc : MatchesCapture e g) :
    moment e g 3 = (e 0 + e 1) / 2 + 145 / 64 := by
  calc
    moment e g 3 = (e 0 + e 1) * moment e g 2 - e 0 * e 1 * moment e g 1 :=
      two_atom_recurrence e g 1
    _ = _ := by rw [hc.second, hc.first, two_atom_product hc]; ring

theorem two_atom_fourth_moment {e g : Fin 2 → ℝ} (hc : MatchesCapture e g) :
    moment e g 4 = 841 / 512 + (e 0 + e 1) ^ 2 / 2 := by
  calc
    moment e g 4 = (e 0 + e 1) * moment e g 3 - e 0 * e 1 * moment e g 2 :=
      two_atom_recurrence e g 2
    _ = _ := by rw [hc.second, two_atom_third_moment hc, two_atom_product hc]; ring

theorem two_atom_heat {e g : Fin 2 → ℝ} (hc : MatchesCapture e g) :
    heat e g = upperHeat - (e 0 + e 1) ^ 2 / 4 := by
  rw [heat_eq_second_sub_fourth, hc.second, two_atom_fourth_moment hc, upperHeat]
  ring

private theorem ordered_two_atom_parameter {e g : Fin 2 → ℝ}
    (hord : e 0 < e 1) (hg : ∀ i, 0 < g i) (hc : MatchesCapture e g) :
    ∃ t > 0, e = parameterNodes t ∧ g = parameterWeights t := by
  let t := 5 / 8 - e 0
  have hmass : g 0 + g 1 = 8 := by
    simpa only [moment, Fin.sum_univ_two, pow_zero, mul_one] using hc.mass
  have hfirst : g 0 * e 0 + g 1 * e 1 = 5 := by
    simpa only [moment, Fin.sum_univ_two, pow_one] using hc.first
  have ht : 0 < t := by
    dsimp [t]
    have hpos := mul_pos (hg 1) (sub_pos.mpr hord)
    nlinarith only [hfirst, congrArg (fun x : ℝ => x * e 0) hmass, hpos]
  have ht16 : 0 < 16 * t := by positivity
  have hz : e 1 = 5 / 8 + 1 / (16 * t) := by
    have hprod : (e 1 - 5 / 8) * (16 * t) = 1 := by
      dsimp [t]
      nlinarith only [two_atom_product hc]
    have := (eq_div_iff ht16.ne').mpr hprod
    linarith only [this]
  have hu : e 0 = 5 / 8 - t := by dsimp [t]; ring
  refine ⟨t, ht, funext (Fin.forall_fin_two.mpr ⟨hu, hz⟩), ?_⟩
  have hgap : (16 * t) * (e 1 - e 0) = 16 * t ^ 2 + 1 := by
    rw [hz, hu]
    field_simp [ht.ne']
    ring
  have hrhs : 16 * t * (8 * e 1 - 5) = 8 := by
    rw [hz]
    field_simp [ht.ne']
    ring
  have hweight : (e 1 - e 0) * g 0 = 8 * e 1 - 5 := by
    nlinarith only [hfirst, congrArg (fun x : ℝ => x * e 1) hmass]
  have hd : 0 < 16 * t ^ 2 + 1 := by positivity
  have hg0 : g 0 = 8 / (16 * t ^ 2 + 1) := by
    apply (eq_div_iff hd.ne').mpr
    calc
      g 0 * (16 * t ^ 2 + 1) = (16 * t) * ((e 1 - e 0) * g 0) := by rw [← hgap]; ring
      _ = 8 := by rw [hweight, hrhs]
  have hg1 : g 1 = 128 * t ^ 2 / (16 * t ^ 2 + 1) := by
    apply (eq_div_iff hd.ne').mpr
    have h0 := (eq_div_iff hd.ne').mp hg0
    nlinarith only [h0, congrArg (fun x : ℝ => x * (16 * t ^ 2 + 1)) hmass]
  exact funext (Fin.forall_fin_two.mpr ⟨hg0, hg1⟩)

/-- The parameter interval characterizes every ordered two-atom fit on the closed support. -/
theorem ordered_two_atom_closed_iff {e g : Fin 2 → ℝ} :
    (e 0 < e 1 ∧ (∀ i, e i ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ i, 0 < g i) ∧ MatchesCapture e g) ↔
      ∃ t ∈ Set.Icc (1 / 6) (13 / 8), e = parameterNodes t ∧ g = parameterWeights t := by
  constructor
  · rintro ⟨hord, hs, hg, hc⟩
    obtain ⟨t, ht, rfl, rfl⟩ := ordered_two_atom_parameter hord hg hc
    exact ⟨t, (parameterNodes_closed_iff ht).mp hs, rfl, rfl⟩
  · rintro ⟨t, ht, rfl, rfl⟩
    have hpos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    obtain ⟨hord, hg, hc⟩ := parameter_fit hpos
    exact ⟨hord, (parameterNodes_closed_iff hpos).mpr ht, hg, hc⟩

theorem ordered_two_atom_open_iff {e g : Fin 2 → ℝ} :
    (e 0 < e 1 ∧ (∀ i, e i ∈ Set.Ioo (-1 : ℝ) 1) ∧ (∀ i, 0 < g i) ∧ MatchesCapture e g) ↔
      ∃ t ∈ Set.Ioo (1 / 6) (13 / 8), e = parameterNodes t ∧ g = parameterWeights t := by
  constructor
  · rintro ⟨hord, hs, hg, hc⟩
    obtain ⟨t, ht, rfl, rfl⟩ := ordered_two_atom_parameter hord hg hc
    exact ⟨t, (parameterNodes_open_iff ht).mp hs, rfl, rfl⟩
  · rintro ⟨t, ht, rfl, rfl⟩
    have hpos : 0 < t := lt_trans (by norm_num) ht.1
    obtain ⟨hord, hg, hc⟩ := parameter_fit hpos
    exact ⟨hord, (parameterNodes_open_iff hpos).mpr ht, hg, hc⟩

end TwoAtoms

section HeatImage

theorem nodeSum_strictAntiOn : StrictAntiOn nodeSum (Set.Ioi 0) := by
  intro t ht u _ htu
  rw [nodeSum_eq, nodeSum_eq]
  have htpos : 0 < t := ht
  have h16 : 16 * t < 16 * u := mul_lt_mul_of_pos_left htu (by norm_num)
  have hinv := one_div_lt_one_div_of_lt (show 0 < 16 * t by positivity) h16
  linarith only [htu, hinv]

private theorem nodeSum_left : nodeSum (1 / 6) = 35 / 24 := by norm_num [nodeSum_eq]

private theorem nodeSum_right : nodeSum (13 / 8) = -35 / 104 := by norm_num [nodeSum_eq]

private theorem nodeSum_continuousOn : ContinuousOn nodeSum (Set.Icc (1 / 6) (13 / 8)) := by
  rw [show nodeSum = fun t => 5 / 4 - t + 1 / (16 * t) from funext nodeSum_eq]
  apply ContinuousOn.add (continuousOn_const.sub continuousOn_id)
  apply ContinuousOn.div continuousOn_const (continuousOn_const.mul continuousOn_id)
  intro t ht
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  change (16 : ℝ) * t ≠ 0
  exact mul_ne_zero (by norm_num) htpos.ne'

theorem nodeSum_closed_image :
    nodeSum '' Set.Icc (1 / 6) (13 / 8) = Set.Icc (-35 / 104) (35 / 24) := by
  have hleft : (1 / 6 : ℝ) ∈ Set.Ioi 0 := by norm_num
  have hright : (13 / 8 : ℝ) ∈ Set.Ioi 0 := by norm_num
  apply Set.Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have hpos : t ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le hleft ht.1
    rw [← nodeSum_left, ← nodeSum_right]
    exact ⟨nodeSum_strictAntiOn.antitoneOn hpos hright ht.2,
      nodeSum_strictAntiOn.antitoneOn hleft hpos ht.1⟩
  · rw [← nodeSum_left, ← nodeSum_right]
    exact intermediate_value_Icc' (by norm_num) nodeSum_continuousOn

private theorem parameter_realizes_heat {H : ℝ} (hH : H ∈ Set.Icc lowerHeat upperHeat) :
    ∃ t ∈ Set.Icc (1 / 6) (13 / 8),
      heat (parameterNodes t) (parameterWeights t) = H ∧
      (lowerHeat < H → t ∈ Set.Ioo (1 / 6) (13 / 8)) := by
  let s := 2 * Real.sqrt (upperHeat - H)
  have hsnonneg : 0 ≤ s := by dsimp [s]; positivity
  have hssq : s ^ 2 = 4 * (upperHeat - H) := by
    dsimp [s]
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hH.2)]
    ring
  have hgap : upperHeat - lowerHeat = (35 / 24 : ℝ) ^ 2 / 4 := by norm_num [lowerHeat, upperHeat]
  have hsupper : s ≤ 35 / 24 :=
    (sq_le_sq₀ hsnonneg (by norm_num)).mp (by nlinarith only [hssq, hgap, hH.1])
  have hsimage : s ∈ nodeSum '' Set.Icc (1 / 6) (13 / 8) := by
    rw [nodeSum_closed_image]
    exact ⟨by linarith only [hsnonneg], hsupper⟩
  obtain ⟨t, ht, hts⟩ := hsimage
  refine ⟨t, ht, ?_, ?_⟩
  · have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    rw [two_atom_heat (parameter_fit htpos).2.2, ← nodeSum, hts, hssq]
    ring
  · intro hlt
    have hslt : s < 35 / 24 :=
      (sq_lt_sq₀ hsnonneg (by norm_num)).mp (by nlinarith only [hssq, hgap, hlt])
    have hl : (1 / 6 : ℝ) ≠ t := by
      intro eq
      rw [← eq, nodeSum_left] at hts
      linarith only [hslt, hts]
    have hu : t ≠ 13 / 8 := by
      intro eq
      rw [eq, nodeSum_right] at hts
      linarith only [hsnonneg, hts]
    exact ⟨ht.1.lt_of_ne hl, ht.2.lt_of_ne hu⟩

/-- Heat values represented by exactly `n` distinct positive atoms in the given support. -/
def heatImage (support : Set ℝ) (n : ℕ) : Set ℝ :=
  {H | ∃ e g : Fin n → ℝ, Function.Injective e ∧ (∀ i, e i ∈ support) ∧
    (∀ i, 0 < g i) ∧ MatchesCapture e g ∧ heat e g = H}

def heatImageAtMost (support : Set ℝ) (m : ℕ) : Set ℝ :=
  {H | ∃ n ≤ m, H ∈ heatImage support n}

theorem heat_bounds_open {e g : ι → ℝ} (hc : MatchesCapture e g)
    (hs : ∀ i, e i ∈ Set.Ioo (-1 : ℝ) 1) (hg : ∀ i, 0 < g i) :
    heat e g ∈ Set.Ioc lowerHeat upperHeat :=
  ⟨lowerHeat_lt_of_open_support hc hs hg,
    (heat_bounds hc (fun i => Set.Ioo_subset_Icc_self (hs i)) (fun i => (hg i).le)).2⟩

/-- Every heat between the closed-support endpoints has a fit with exactly two atoms. -/
theorem heatImage_exactly_two_closed :
    heatImage (Set.Icc (-1 : ℝ) 1) 2 = Set.Icc lowerHeat upperHeat := by
  apply Set.Subset.antisymm
  · rintro _ ⟨e, g, _, hs, hg, hc, rfl⟩
    exact heat_bounds hc hs (fun i => (hg i).le)
  · intro H hH
    obtain ⟨t, ht, hheat, _⟩ := parameter_realizes_heat hH
    have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    obtain ⟨hord, hg, hc⟩ := parameter_fit htpos
    exact ⟨parameterNodes t, parameterWeights t, injective_fin_two hord.ne,
      (parameterNodes_closed_iff htpos).mpr ht, hg, hc, hheat⟩

/-- Interior drives realize every heat above the lower endpoint up to the upper endpoint. -/
theorem heatImage_exactly_two_open :
    heatImage (Set.Ioo (-1 : ℝ) 1) 2 = Set.Ioc lowerHeat upperHeat := by
  apply Set.Subset.antisymm
  · rintro _ ⟨e, g, _, hs, hg, hc, rfl⟩
    exact heat_bounds_open hc hs hg
  · intro H hH
    obtain ⟨t, ht, hheat, hopen⟩ := parameter_realizes_heat ⟨hH.1.le, hH.2⟩
    have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    obtain ⟨hord, hg, hc⟩ := parameter_fit htpos
    exact ⟨parameterNodes t, parameterWeights t, injective_fin_two hord.ne,
      (parameterNodes_open_iff htpos).mpr (hopen hH.1), hg, hc, hheat⟩

theorem heatImage_at_most_closed {m : ℕ} (hm : 2 ≤ m) :
    heatImageAtMost (Set.Icc (-1 : ℝ) 1) m = Set.Icc lowerHeat upperHeat := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, _, e, g, _, hs, hg, hc, rfl⟩
    exact heat_bounds hc hs (fun i => (hg i).le)
  · intro H hH
    exact ⟨2, hm, heatImage_exactly_two_closed.symm ▸ hH⟩

theorem heatImage_at_most_open {m : ℕ} (hm : 2 ≤ m) :
    heatImageAtMost (Set.Ioo (-1 : ℝ) 1) m = Set.Ioc lowerHeat upperHeat := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, _, e, g, _, hs, hg, hc, rfl⟩
    exact heat_bounds_open hc hs hg
  · intro H hH
    exact ⟨2, hm, heatImage_exactly_two_open.symm ▸ hH⟩

end HeatImage


end

end Max.FrozenPatchUnknownSupport

/-- info: 'Max.FrozenPatchUnknownSupport.heat_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchUnknownSupport.heat_bounds

/-- info: 'Max.FrozenPatchUnknownSupport.heat_lt_upper_of_rational_nodes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchUnknownSupport.heat_lt_upper_of_rational_nodes

/-- info: 'Max.FrozenPatchUnknownSupport.heatImage_exactly_two_closed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchUnknownSupport.heatImage_exactly_two_closed

/-- info: 'Max.FrozenPatchUnknownSupport.heatImage_exactly_two_open' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchUnknownSupport.heatImage_exactly_two_open
