import Max.Heat.BranchHeatFiberEvidence

/-! Exact controls for blocker coverage and branch validation at a selected real section. -/

namespace Max.BranchHeatFiberEvidence

open BranchHeatVirtualSubstitution
open BranchHeatVirtualSubstitution.Param
open Polynomial
open private resolve seedEntries selectorKey position enabledEntries checkBlockers rejectsAtom
  checkConstant origin from Max.Heat.BranchHeatFiberEvidence

set_option autoImplicit false

noncomputable section

private def retained : ℝ := Real.sqrt (1 / 8)

private theorem retained_sq : retained ^ 2 = 1 / 8 := Real.sq_sqrt (by norm_num)

private theorem retained_lt_half : retained < 1 / 2 := by
  by_contra! lower
  nlinarith [mul_nonneg (sub_nonneg.mpr lower) (show 0 ≤ retained + 1 / 2 by linarith), retained_sq]

@[simp] private theorem value_X (t : ℝ) : value t (X : ℚ[X]) = t := by simp [value]

private def affine (b : ℚ) (c : ℚ[X]) (degree : c.natDegree ≤ 2) : Family :=
  ⟨0, C b, c, by simp, degree, by simp⟩

private theorem event_degree : (C (8 : ℚ) * X ^ 2).natDegree ≤ 2 := by
  exact (natDegree_C_mul_le ..).trans (by simp)

-- Opposite closed atoms encode the equality x + 1/2 - 8t² = 0.
private def upper : Requirement :=
  ⟨affine 1 (C (1 / 2) - C 8 * X ^ 2) ((natDegree_sub_le ..).trans (max_le (by simp) event_degree)), false⟩

private def lower : Requirement :=
  ⟨affine (-1) (C 8 * X ^ 2 - C (1 / 2)) ((natDegree_sub_le ..).trans (max_le event_degree (by simp))), false⟩

private def cap : Requirement :=
  ⟨affine 1 (X - 1) ((natDegree_sub_le ..).trans (by simp)), false⟩

-- The atom holds everywhere, and its unguarded quadratic formula would give 1/2.
private def noRealRoot : Requirement :=
  ⟨⟨-1, C 1, C (-5 / 4), by simp, by simp, by norm_num⟩, false⟩

private def known : Fiber :=
  ⟨[positiveCompliance, upper, lower, cap, noRealRoot], by simp⟩

private def linearPoint (seed : ℕ) : CandidateKey := ⟨seed, .linear, .point⟩
private def linearGerm (seed : ℕ) : CandidateKey := ⟨seed, .linear, .rightGerm⟩

private theorem known_fiber (x : ℝ) :
    feasibleAt (known.atoms.map (fun p => p.specialize retained)) x ↔ x = 1 / 2 := by
  simp [known, feasibleAt, Requirement.specialize, Family.specialize, Quad.eval, positiveCompliance,
    upper, lower, affine, cap, noRealRoot, retained_sq]
  constructor
  · rintro ⟨_, hi, lo, _, _⟩
    linarith
  · rintro rfl
    norm_num
    linarith [retained_lt_half]

private theorem bitSign (strict : Bool) (x : ℝ) :
    acceptBit strict (sgn x) = true ↔ (if strict then x < 0 else x ≤ 0) := by
  rw [← accepts_sgn]
  cases strict <;> cases sgn x <;> simp [acceptBit, accepts]

private theorem upperPoint_enabled : (Selector.linear upper.q false).guard (actual retained) := by
  norm_num [Selector.guard, upper, affine]

private theorem upperPoint_resolves :
    resolve known.atoms (linearPoint 1) = some (.linear upper.q false) := by
  norm_num [resolve, known, linearPoint, seedEntries, selectorKey, position, selectors, upper, affine]

example : check known (actual retained) (.fit (linearPoint 1)) = .fit := by
  simp only [check, upperPoint_resolves]
  have hp : feasibleAt (known.atoms.map (fun p => p.specialize retained)) (1 / 2) :=
    (known_fiber _).mpr rfl
  have coord : (RootChoice.linear (upper.q.specialize retained)).coord = 1 / 2 := by
    norm_num [RootChoice.coord, upper, affine, Family.specialize, retained_sq]
  have rootEnabled : (RootChoice.linear (upper.q.specialize retained)).enabled :=
    (guard_correct (Selector.linear upper.q false) retained).mp upperPoint_enabled
  have hAll : ∀ p ∈ known.atoms,
      acceptBit p.strict ((Selector.linear upper.q false).test (actual retained) p.q) = true := by
    intro p h
    rw [test_correct _ _ upperPoint_enabled]
    change acceptBit p.strict ((RootChoice.linear (upper.q.specialize retained)).signAt _) = true
    rw [RootChoice.signAt_correct _ rootEnabled, coord, bitSign]
    exact hp (p.specialize retained) (List.mem_map_of_mem h)
  simp [upperPoint_enabled, List.all_eq_true.mpr hAll]

private theorem upperPoint_in_inventory : linearPoint 1 ∈ inventory known (actual retained) := by
  refine List.mem_map.mpr ⟨(linearPoint 1, .linear upper.q false), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
  · let seed : Fin known.atoms.length := ⟨1, by decide⟩
    exact List.mem_flatMap.mpr ⟨seed, List.mem_finRange seed, by
      norm_num [seed, known, linearPoint, seedEntries, selectorKey, position, selectors, upper, affine]⟩
  · exact decide_eq_true upperPoint_enabled

-- Both seed points at the isolated equality were omitted.
private def incomplete : List Blocker :=
  [⟨linearPoint 0, 0⟩, ⟨linearGerm 0, 2⟩, ⟨linearGerm 1, 1⟩, ⟨linearGerm 2, 1⟩,
   ⟨linearPoint 3, 1⟩, ⟨linearGerm 3, 3⟩]

example : check known (actual retained) (.blockers incomplete) = .rejected := by
  cases h : check known (actual retained) (.blockers incomplete) with
  | fit =>
    simp only [check] at h
    split at h <;> contradiction
  | excluded =>
    have keys := checked_blocker_keys h
    have decisive := upperPoint_in_inventory
    rw [← keys] at decisive
    norm_num [incomplete, linearPoint, linearGerm] at decisive
    cases decisive
  | rejected => rfl

example : check known (actual retained) (.fit ⟨4, .quadratic true, .point⟩) = .rejected := by
  have resolved : resolve known.atoms ⟨4, .quadratic true, .point⟩ =
      some (.quadratic noRealRoot.q true false) := by
    norm_num [resolve, known, seedEntries, selectorKey, position, selectors, noRealRoot]
  have disabled : ¬ (Selector.quadratic noRealRoot.q true false).guard (actual retained) := by
    rw [guard_correct]
    norm_num [Selector.sample, Candidate.enabled, RootChoice.enabled, Quad.disc, Family.specialize,
      noRealRoot]
  simp [check, resolved, disabled]

private def strictZero : Requirement := ⟨affine 0 0 (by simp), true⟩
private def empty : Fiber := ⟨[positiveCompliance, strictZero], by simp⟩

private theorem empty_inventory : enabledEntries empty.atoms (actual retained) =
    [(linearPoint 0, .linear positiveCompliance.q false),
     (linearGerm 0, .linear positiveCompliance.q true)] := by
  unfold enabledEntries
  have indices : List.finRange empty.atoms.length = [⟨0, by decide⟩, ⟨1, by decide⟩] := by decide
  rw [indices]
  norm_num [seedEntries, selectorKey, position, selectors, Selector.guard, empty, linearPoint,
    linearGerm, positiveCompliance, strictZero, affine]
  simp [Selector.guard]

private theorem sgn_neg_one : sgn (-1 : ℝ) = .neg := sgn_neg (by norm_num)

private def openUnit : Fiber :=
  ⟨[positiveCompliance, ⟨affine 1 (C (-1)) (by simp), true⟩], by simp⟩

/-- The open fiber `0 < x < 1` needs a right germ as a fit witness. -/
theorem open_fiber_fits_by_germ :
    check openUnit (actual 0) (.fit (linearGerm 0)) = .fit ∧
      check openUnit (actual 0) (.fit (linearPoint 0)) = .rejected := by
  have entries : seedEntries 0 positiveCompliance =
      [(linearPoint 0, .linear positiveCompliance.q false),
       (linearGerm 0, .linear positiveCompliance.q true)] := by
    norm_num [seedEntries, selectorKey, position, selectors, positiveCompliance, linearPoint, linearGerm]
    rfl
  have point : resolve openUnit.atoms (linearPoint 0) = some (.linear positiveCompliance.q false) := by
    change ((seedEntries 0 positiveCompliance).find? fun e => decide (e.1 = linearPoint 0)).map Prod.snd = _
    rw [entries]
    rfl
  have germ : resolve openUnit.atoms (linearGerm 0) = some (.linear positiveCompliance.q true) := by
    change ((seedEntries 0 positiveCompliance).find? fun e => decide (e.1 = linearGerm 0)).map Prod.snd = _
    rw [entries]
    rfl
  simp only [check, point, germ]
  norm_num [openUnit, Selector.guard, Selector.test, Selector.code,
    Expression.run, linearCode, actual, linCol, positiveCompliance, affine, Family.derivative,
    leadingCode, lex, acceptBit, sgn_neg_one, show Sign.neg ≠ Sign.zero by decide]

example : check empty (actual retained) (.blockers [⟨linearPoint 0, 0⟩, ⟨linearGerm 0, 1⟩]) =
    .excluded := by
  simp only [check, empty_inventory]
  simp [checkBlockers, rejectsAtom, empty, strictZero, Selector.test,
    Selector.code, Expression.run, linearCode, actual, linCol, positiveCompliance, affine,
    Family.derivative, leadingCode, lex, acceptBit]

-- The second row names the passing positivity atom as a blocker for its right germ.
example : check empty (actual retained) (.blockers [⟨linearPoint 0, 0⟩, ⟨linearGerm 0, 0⟩]) =
    .rejected := by
  simp only [check, empty_inventory]
  norm_num [checkBlockers, rejectsAtom, empty, Selector.test, Selector.code,
    Expression.run, linearCode, actual, linCol, positiveCompliance, Family.derivative,
    leadingCode, lex, acceptBit, sgn_neg_one]
  simp

example : check empty (actual retained) (.constantRefutation 1) = .excluded := by
  simp [check, checkConstant, empty, strictZero, affine, origin, Selector.test, Selector.code,
    Expression.run, linearCode, actual, linCol, positiveCompliance, acceptBit]

end

end Max.BranchHeatFiberEvidence
