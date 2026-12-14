import Max.Fracture.CollectiveFractureNativeAdvance
import Max.Fracture.CollectiveFractureNativeArithmetic
import Max.Fracture.CollectiveFractureNativeCover
import Max.Fracture.CollectiveFractureNativeOperations
import Max.Fracture.CollectiveFractureNativeOrdered
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! Real lower-envelope semantics for the checks of native fracture messages. -/

namespace Max.CollectiveFracture.NativeEnvelope

open Aeneas.Std Result
open MaxCollectiveFractureSource MaxCollectiveFractureSource.collective_fracture
open Max.CollectiveFractureNativeInterval
open NativeTrace NativeAdvance NativeArithmetic NativeCover NativeOperations

set_option autoImplicit false

private def envelopeValues (trace : Trace) (env : collective_fracture.Envelope) (x : ℝ) : Set ℝ :=
  Set.range fun i : Fin (branchCount env) => polynomialValue (branchAt trace env i.val) x

/-- Pointwise minimum of the represented whole-line branch polynomials. -/
noncomputable def envelopeValue (trace : Trace) (env : collective_fracture.Envelope) (x : ℝ) : ℝ :=
  sInf (envelopeValues trace env x)

/-- A nonempty envelope of valid full-line responses with certified cell winners. -/
structure EnvelopeValid (trace : Trace) (env : collective_fracture.Envelope) : Prop where
  positive : 0 < branchCount env
  branch : ∀ i, i < branchCount env → PolyValid (branchAt trace env i)
  partition : Partition (coverCellAt trace env) (coverCellCount env)
  cell : ∀ i, i < coverCellCount env →
    (coverCellAt trace env i).winner.val < branchCount env ∧
    ∀ x, Within (cellLower (coverCellAt trace env) i) (coverCellAt trace env i).upper x →
      polynomialValue (branchAt trace env (coverCellAt trace env i).winner.val) x =
        envelopeValue trace env x

/-- The displacement meets the hard-anchor condition whenever one is prescribed. -/
def Prescribed (anchor : Option Rational) (x : ℝ) : Prop :=
  ∀ a, anchor = some a → x = (rationalValue a : ℝ)

theorem envelope_le_branch (trace : Trace) (env : collective_fracture.Envelope) (x : ℝ)
    {i : Nat} (hi : i < branchCount env) :
    envelopeValue trace env x ≤ polynomialValue (branchAt trace env i) x :=
  csInf_le (Set.finite_range _).bddBelow ⟨⟨i, hi⟩, rfl⟩

theorem envelope_attained {trace : Trace} {env : collective_fracture.Envelope}
    (nonempty : 0 < branchCount env) (x : ℝ) :
    ∃ i, i < branchCount env ∧ polynomialValue (branchAt trace env i) x = envelopeValue trace env x := by
  have occupied : (envelopeValues trace env x).Nonempty := ⟨_, ⟨⟨0, nonempty⟩, rfl⟩⟩
  obtain ⟨i, winning⟩ := occupied.csInf_mem (Set.finite_range _)
  exact ⟨i.val, i.isLt, winning⟩

@[simp] theorem envelope_zero (trace : Trace) (x : ℝ) : envelopeValue trace .Zero x = 0 := by
  obtain ⟨i, _, winning⟩ := envelope_attained (env := .Zero) (trace := trace) (by simp) x
  rw [← winning]
  simp [branchAt, polynomialValue_coefficients, Polynomial.ZERO]

theorem zero_valid (trace : Trace) : EnvelopeValid trace .Zero := by
  refine ⟨by simp, fun _ _ => NativeTrace.zero_valid, ⟨by decide, ?_⟩, ?_⟩
  · intro i hi
    have : i = 0 := by simpa [coverCellCount] using hi
    subst i
    change CellBounds none none (0 + 1 = 1)
    exact ⟨by simp [EndValid], by simp, by simp⟩
  · simp [coverCellAt, branchAt, polynomialValue_coefficients, Polynomial.ZERO]

private structure StageValues (trace : Trace) (stage : Stage) : Prop where
  valid : EnvelopeValid trace (.Stage stage)
  kept : KeptInside trace stage
  lower : ∀ x i, i < stage.candidates.len.val →
    envelopeValue trace (.Stage stage) x ≤ polynomialValue (candidateAt trace stage i) x

private theorem covered_stage {trace : Trace} {stage : Stage} (shape : StageShape trace stage)
    (every : ∀ i, i < stage.candidates.len.val → PolyValid (candidateAt trace stage i))
    (run : check_cover trace stage = ok (.Ok ())) : StageValues trace stage := by
  obtain ⟨inside, partition, cells⟩ :=
    check_cover_sound shape (fun i hi => (every i hi).denominator) run
  refine ⟨⟨shape.kept_nonempty, fun i hi => every _ (inside i hi), partition, ?_⟩,
    inside, ?_⟩
  · intro i hi
    obtain ⟨winner, compares⟩ := cells i hi
    refine ⟨winner, fun x within => le_antisymm ?_ (envelope_le_branch _ _ _ winner)⟩
    obtain ⟨j, hj, attained⟩ := envelope_attained (trace := trace) (env := .Stage stage)
      shape.kept_nonempty x
    rw [← attained]
    exact compares x within (keptAt trace stage j) (inside j hj)
  · intro x j hj
    obtain ⟨i, hi, within⟩ := partition.exists_within x
    obtain ⟨winner, compares⟩ := cells i hi
    exact (envelope_le_branch _ _ _ winner).trans (compares x within j hj)

private theorem cartesian_index {n m k : Nat} (hm : 0 < m) (hk : k < n * m) :
    ∃ i j, i < n ∧ j < m ∧ i * m + j = k := by
  refine ⟨k / m, k % m, (Nat.div_lt_iff_lt_mul hm).mpr hk, Nat.mod_lt _ hm, ?_⟩
  rw [Nat.mul_comm, Nat.div_add_mod]

private theorem cartesian_bound {m n i j : Nat} (hi : i < n) (hj : j < m) :
    i * m + j < n * m := by
  calc
    i * m + j < i * m + m := Nat.add_lt_add_left hj _
    _ = (i + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ n * m := Nat.mul_le_mul_right _ hi

/-- The checked Cartesian sums and cover preserve exact pointwise addition. -/
theorem check_add_value {trace : Trace} {stage : Stage} {left right : collective_fracture.Envelope}
    {fuel remaining : Usize} (run : check_add trace stage left right fuel = ok (.Ok remaining))
    (leftValid : EnvelopeValid trace left) (rightValid : EnvelopeValid trace right) :
    EnvelopeValid trace (.Stage stage) ∧ ∀ x,
      envelopeValue trace (.Stage stage) x = envelopeValue trace left x + envelopeValue trace right x := by
  have checked := check_add_sound run
  have splitIndex (k : Nat) (hk : k < stage.candidates.len.val) :
      ∃ i j, i < branchCount left ∧ j < branchCount right ∧ i * branchCount right + j = k :=
    cartesian_index rightValid.positive (checked.count ▸ hk)
  have every (k : Nat) (hk : k < stage.candidates.len.val) : PolyValid (candidateAt trace stage k) := by
    obtain ⟨i, j, hi, hj, equal⟩ := splitIndex k hk
    exact equal ▸ (checked.rows i hi j hj).1
  have cover := covered_stage checked.shape every checked.cover
  have rowValue {i j : Nat} (hi : i < branchCount left) (hj : j < branchCount right) (x : ℝ) :
      polynomialValue (candidateAt trace stage (i * branchCount right + j)) x =
        polynomialValue (branchAt trace left i) x + polynomialValue (branchAt trace right j) x := by
    obtain ⟨valid, add⟩ := checked.rows i hi j hj
    exact sum_matches_sound (leftValid.branch i hi).denominator (rightValid.branch j hj).denominator
      valid.denominator add x
  refine ⟨cover.valid, fun x => le_antisymm ?_ ?_⟩
  · obtain ⟨i, hi, leftWinner⟩ := envelope_attained leftValid.positive x
    obtain ⟨j, hj, rightWinner⟩ := envelope_attained rightValid.positive x
    have mem : i * branchCount right + j < stage.candidates.len.val :=
      checked.count.symm ▸ cartesian_bound hi hj
    have lower := cover.lower x _ mem
    rwa [rowValue hi hj, leftWinner, rightWinner] at lower
  · obtain ⟨out, hOut, winning⟩ := envelope_attained cover.valid.positive x
    obtain ⟨i, j, hi, hj, equal⟩ := splitIndex (keptAt trace stage out) (cover.kept out hOut)
    rw [← winning]
    change _ ≤ polynomialValue (candidateAt trace stage (keptAt trace stage out)) x
    rw [← equal, rowValue hi hj]
    exact add_le_add (envelope_le_branch trace left x hi) (envelope_le_branch trace right x hj)

/-- The encountered sums give exactly the pointwise sum of the two source envelopes. -/
theorem check_ordered_add_value {trace : Trace} {join : OrderedJoin}
    {left right : collective_fracture.Envelope} {fuel remaining : Usize}
    (run : ordered.check_add trace join left right fuel = ok (.Ok remaining))
    (leftValid : EnvelopeValid trace left) (rightValid : EnvelopeValid trace right) :
    EnvelopeValid trace (.Ordered join) ∧ ∀ x,
      envelopeValue trace (.Ordered join) x =
        envelopeValue trace left x + envelopeValue trace right x := by
  have checked := NativeOrdered.check_add_sound run leftValid.partition rightValid.partition
  let out : collective_fracture.Envelope := .Ordered join
  let winner (env : collective_fracture.Envelope) (i : Nat) :=
    (coverCellAt trace env i).winner.val
  have sumAt {i l r : Nat} (hl : l < coverCellCount left) (hr : r < coverCellCount right)
      (row : NativeOrdered.OrderedCellChecks trace join left right i l r) (x : ℝ) :
      polynomialValue (branchAt trace out (winner out i)) x =
        polynomialValue (branchAt trace left (winner left l)) x +
        polynomialValue (branchAt trace right (winner right r)) x :=
    sum_matches_sound
      (leftValid.branch _ (leftValid.cell l hl).1).denominator
      (rightValid.branch _ (rightValid.cell r hr).1).denominator row.valid.denominator row.sum x
  have every (j : Nat) (hj : j < branchCount out) :
      PolyValid (branchAt trace out j) ∧ ∀ x,
        envelopeValue trace left x + envelopeValue trace right x ≤
          polynomialValue (branchAt trace out j) x := by
    obtain ⟨i, hi, eq⟩ := checked.used j hj
    obtain ⟨l, r, hl, hr, row⟩ := checked.cell i hi
    change winner out i = j at eq
    rw [← eq]
    refine ⟨row.valid, fun x => ?_⟩
    rw [sumAt hl hr row x]
    exact add_le_add (envelope_le_branch _ _ _ (leftValid.cell l hl).1)
      (envelope_le_branch _ _ _ (rightValid.cell r hr).1)
  have onCell (i : Nat) (hi : i < coverCellCount out) :
      winner out i < branchCount out ∧
      ∀ x, Within (cellLower (coverCellAt trace out) i) (coverCellAt trace out i).upper x →
        polynomialValue (branchAt trace out (winner out i)) x =
          envelopeValue trace left x + envelopeValue trace right x := by
    obtain ⟨l, r, hl, hr, row⟩ := checked.cell i hi
    refine ⟨row.winner, fun x within => ?_⟩
    obtain ⟨inLeft, inRight⟩ := row.within x within
    rw [sumAt hl hr row x, (leftValid.cell l hl).2 x inLeft, (rightValid.cell r hr).2 x inRight]
  have equalValue (x : ℝ) :
      envelopeValue trace out x = envelopeValue trace left x + envelopeValue trace right x := by
    apply le_antisymm
    · obtain ⟨i, hi, within⟩ := checked.partition.exists_within x
      obtain ⟨index, sum⟩ := onCell i hi
      exact (envelope_le_branch _ _ _ index).trans_eq (sum x within)
    · obtain ⟨j, hj, attained⟩ := envelope_attained checked.positive x
      exact ((every j hj).2 x).trans_eq attained
  refine ⟨⟨checked.positive, fun j hj => (every j hj).1, checked.partition, ?_⟩, equalValue⟩
  intro i hi
  obtain ⟨index, sum⟩ := onCell i hi
  exact ⟨index, fun x within => (sum x within).trans (equalValue x).symm⟩

theorem check_join_value {trace : Trace} {join : Join}
    {left right out : collective_fracture.Envelope} {fuel remaining : Usize}
    (run : check_join trace join left right fuel = ok (.Ok (out, remaining)))
    (leftValid : EnvelopeValid trace left) (rightValid : EnvelopeValid trace right) :
    EnvelopeValid trace out ∧ ∀ x,
      envelopeValue trace out x = envelopeValue trace left x + envelopeValue trace right x := by
  have unpack {env : collective_fracture.Envelope}
      {tested : Result (core.result.Result Usize Fault)}
      (h : (do
        let result ← tested
        match result with
        | .Ok fuel => ok (core.result.Result.Ok (env, fuel))
        | .Err fault => ok (.Err fault)) = ok (.Ok (out, remaining))) :
      env = out ∧ tested = ok (.Ok remaining) := by
    obtain ⟨result, checked, h⟩ := ReplayLogic.bind_accept h
    cases result with
    | Err fault => cases h
    | Ok fuel =>
      cases h
      exact ⟨rfl, checked⟩
  cases join with
  | Cartesian stage =>
    simp only [check_join, bind_assoc_eq, bind_tc_ok] at run
    obtain ⟨rfl, checked⟩ := unpack
      (env := .Stage stage) (tested := check_add trace stage left right fuel) run
    exact check_add_value checked leftValid rightValid
  | Ordered join =>
    simp only [check_join, bind_assoc_eq, bind_tc_ok] at run
    obtain ⟨rfl, checked⟩ := unpack
      (env := .Ordered join) (tested := ordered.check_add trace join left right fuel) run
    exact check_ordered_add_value checked leftValid rightValid

private theorem convex_of_valid {p : Polynomial} (valid : PolyValid p) : ConvexBranch p := by
  rcases lt_or_eq_of_le valid.quadratic with strict | flat
  · exact Or.inl strict
  · exact Or.inr ⟨flat.symm, valid.flat flat.symm⟩

/-- A checked root or reset minimum lower-bounds the admitted envelope. -/
theorem check_minimum_value {trace : Trace} {env : collective_fracture.Envelope}
    {anchor : Option Rational} {minimum : Rational}
    (run : check_minimum trace env anchor minimum = ok (.Ok ()))
    (valid : EnvelopeValid trace env) (anchorDen : ∀ a, anchor = some a → 0 < a.denominator.val) :
    0 < minimum.denominator.val ∧ ∀ x, Prescribed anchor x →
      (rationalValue minimum : ℝ) ≤ envelopeValue trace env x := by
  obtain ⟨positive, every⟩ := check_minimum_sound run
  refine ⟨positive, fun x prescribed => ?_⟩
  obtain ⟨i, hi, winning⟩ := envelope_attained valid.positive x
  obtain ⟨difference, checked, sign⟩ := every i hi
  rw [← winning]
  exact score_difference_lower (valid.branch i hi).denominator (convex_of_valid (valid.branch i hi))
    anchorDen positive checked sign x prescribed

private theorem advance_candidates {trace : Trace} {stage : Stage} {env : collective_fracture.Envelope}
    {anchor : Option Rational} {spring : ParentSpring} {minimum : Rational}
    (checked : AdvanceChecks trace stage env anchor spring minimum) :
    ∀ i, i < stage.candidates.len.val → PolyValid (candidateAt trace stage i) := by
  intro i hi
  by_cases reset : i = retainedCount env anchor
  · rw [reset]
    exact checked.reset_valid
  rw [checked.count] at hi
  have retained : i < retainedCount env anchor := by omega
  cases anchor with
  | none => exact (checked.retained i retained).1
  | some a =>
    have eq : i = 0 := by
      change i < 1 at retained
      omega
    rw [eq]
    exact checked.retained.1

/-- The checked message lower-bounds the cost of every feasible child displacement
through the prescribed physical capped spring. -/
theorem check_advance_value {trace : Trace} {stage : Stage} {env : collective_fracture.Envelope}
    {vertex : Vertex} {spring : ParentSpring} {minimum : Rational} {fuel remaining : Usize}
    (run : check_advance trace stage env vertex spring minimum fuel = ok (.Ok remaining))
    (minimumRun : check_minimum trace env vertex.anchor minimum = ok (.Ok ()))
    (valid : EnvelopeValid trace env)
    (anchorDen : ∀ a, vertex.anchor = some a → 0 < a.denominator.val)
    (stiffnessNum : 0 < spring.stiffness.numerator.val)
    (stiffnessDen : 0 < spring.stiffness.denominator.val)
    (chargeDen : 0 < spring.charge.denominator.val) :
    EnvelopeValid trace (.Stage stage) ∧ ∀ x y, Prescribed vertex.anchor y →
      envelopeValue trace (.Stage stage) x ≤ envelopeValue trace env y +
        min ((rationalValue spring.stiffness : ℝ) * (x - y)^2 / 2) (rationalValue spring.charge : ℝ) := by
  have checked := check_advance_sound run
  have cover := covered_stage checked.shape (advance_candidates checked) checked.cover
  obtain ⟨minimumDen, minimumLower⟩ := check_minimum_value minimumRun valid anchorDen
  refine ⟨cover.valid, fun x y prescribed => ?_⟩
  have minimumBound := minimumLower y prescribed
  have resetIndex : retainedCount env vertex.anchor < stage.candidates.len.val := by
    rw [checked.count]
    exact Nat.lt_succ_self _
  have resetLower := cover.lower x _ resetIndex
  rw [cap_matches_sound checked.reset_valid.denominator chargeDen minimumDen checked.reset] at resetLower
  have broken : envelopeValue trace (.Stage stage) x ≤
      envelopeValue trace env y + (rationalValue spring.charge : ℝ) := by
    linarith only [resetLower, minimumBound]
  have intact : envelopeValue trace (.Stage stage) x ≤ envelopeValue trace env y +
      (rationalValue spring.stiffness : ℝ) * (x - y)^2 / 2 := by
    have rows := checked.retained
    cases anchor : vertex.anchor with
    | none =>
      rw [anchor] at rows
      obtain ⟨i, hi, winning⟩ := envelope_attained valid.positive y
      obtain ⟨rowValid, rowRun⟩ := rows i hi
      have retainedIndex : i < stage.candidates.len.val := by
        rw [checked.count, anchor]
        exact hi.trans (Nat.lt_succ_self _)
      have inputRow := valid.branch i hi
      have compare := (retain_matches_sound inputRow.denominator inputRow.quadratic rowValid.denominator
        stiffnessNum stiffnessDen rowRun x).1 y
      rw [winning] at compare
      exact (cover.lower x i retainedIndex).trans compare
    | some a =>
      rw [anchor] at rows
      obtain ⟨rowValid, rowRun⟩ := rows
      have retainedIndex : 0 < stage.candidates.len.val := checked.shape.candidates_nonempty
      have transfer := anchor_matches_sound (anchorDen a anchor) stiffnessDen minimumDen
        rowValid.denominator rowRun x
      have eq := prescribed a anchor
      rw [← eq] at transfer
      have keepLower := cover.lower x 0 retainedIndex
      rw [transfer] at keepLower
      linarith only [keepLower, minimumBound]
  rw [add_min]
  exact le_min intact broken

end Max.CollectiveFracture.NativeEnvelope
