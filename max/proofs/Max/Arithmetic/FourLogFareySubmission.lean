import Max.Arithmetic.FourLogFareySearch
import Max.Arithmetic.FourLogWordSubmission

/-!. Complete construction on the captured Rust input domain. -/

namespace Max.Arithmetic.FourLogSubmission

open Aeneas Aeneas.Std Result MaxArithClosureSource CertVerdict
open FourLogProducer FourLogSeed FourLogDescentRefinement FourLogReduction

set_option autoImplicit false

variable {p q c : Array I128 4#usize}

private def submit (s : Seed (vector p) (vector q) (vector c))
    (budget : four_log.FourLogBudget) (result : Option Terms)
    (eq : Farey.solve s (caps budget.base_heights) budget.max_exponent.val
      budget.max_height_product.val = result) : Option Certificate :=
  match result with
  | none => none
  | some t => some (Certificate.ofOptimum p q c budget t (by
      have spec := Farey.solve_spec s (caps budget.base_heights) budget.max_exponent.val
        budget.max_height_product.val
      rw [eq] at spec
      exact spec.1))

/-- Invalid input is a preparation error. For valid inputs, none proves
infeasibility for the six-minor and span verifiers at the supplied budget. -/
def constructExact (p q c : Array I128 4#usize) (budget : four_log.FourLogBudget) :
    Except InputError (Option Certificate) :=
  match prepare (vector p) (vector q) (vector c) with
  | .error e => .error e
  | .ok s => .ok (submit s budget _ rfl)

theorem constructExact_spec (p q c : Array I128 4#usize) (budget : four_log.FourLogBudget) :
    match constructExact p q c budget with
    | .error e => prepare (vector p) (vector q) (vector c) = .error e ∧
        ∀ w, ¬ Replays p q c budget w
    | .ok none => ∀ w, ¬ Replays p q c budget w
    | .ok (some d) => d.Optimal p q c budget := by
  unfold constructExact
  cases he : prepare (vector p) (vector q) (vector c) with
  | error e => exact ⟨rfl, invalid_excludes he⟩
  | ok s =>
    let h := caps budget.base_heights
    let E := budget.max_exponent.val
    let J := budget.max_height_product.val
    have spec := Farey.solve_spec s h E J
    generalize hx : Farey.solve s h E J = o at spec
    have eq : submit s budget _ rfl = submit s budget o hx := by subst o; rfl
    simp only [eq]
    cases o with
    | none => exact fun w hr => spec ⟨exactTerms w, hr.wordFits⟩
    | some t => exact Certificate.optimal s.rank spec.1 spec.2

/-- No exponent-scan budget or assumption on the input plane is needed. -/
theorem constructExact_iff (p q c : Array I128 4#usize) (budget : four_log.FourLogBudget) :
    (∃ d, constructExact p q c budget = .ok (some d)) ↔ ∃ w, Replays p q c budget w := by
  have spec := constructExact_spec p q c budget
  cases eq : constructExact p q c budget with
  | error e =>
    rw [eq] at spec
    exact iff_of_false (by simp) (not_exists.mpr spec.2)
  | ok result =>
    rw [eq] at spec
    cases result with
    | none => exact iff_of_false (by simp) (not_exists.mpr spec)
    | some d =>
      obtain ⟨plane, out, hv, hs⟩ := spec.1
      exact iff_of_true ⟨d, rfl⟩ ⟨d.terms, plane, d.i, d.j, out, hv, hs⟩

/-- Agreement is about existence. Different minimizing lifts may tie. -/
theorem constructExact_agrees (p q c : Array I128 4#usize) (budget : four_log.FourLogBudget)
    {limit : ℕ} (enough : 4 * budget.max_exponent.val ^ 2 ≤ limit) :
    (∃ d, constructExact p q c budget = .ok (some d)) ↔
      ∃ d, construct p q c budget limit = .ok (.found d) :=
  (constructExact_iff ..).trans (construct_iff p q c budget enough).symm

/-- Even the most negative signed coordinate has magnitude at most 2^127.
The cover is built at most once, independently of the exponent cap. -/
theorem cover_bound (c : Array I128 4#usize) (m : FourLogProjection.Vector4) :
    (Farey.cover (vector c) m).length ≤ 2033 := by
  have bound : supNorm (vector c) ≤ 2 ^ 127 := by
    apply Finset.sup_le
    intro i _
    have h : FourLogWidth.fits (vector c i) := (c.val[i.val]?.getD 0#i128).hBounds
    unfold FourLogWidth.fits at h
    omega
  apply (Farey.cover_length _ _).trans
  have log : (supNorm (vector c)).log2 ≤ 127 := by
    by_contra! ht
    have pow : 2 ^ 128 ≤ supNorm (vector c) := (Nat.le_log2 (by
      intro hz
      simp [hz] at ht)).mp ht
    omega
  omega

end Max.Arithmetic.FourLogSubmission
