import Max.Heat.BranchHeatRealDecision
import Max.Heat.BranchHeatRootCover

/-! # Apply a full compliance root cover to a reconstructed heat query -/

namespace Max.BranchHeatCoveredDecision

open BranchHeatRealDecision (Query at_compliance requirements)
open BranchHeatRealProjection (Domain Transcript heat)
open BranchHeatRootCover (Columns VerifiedCover exists_verifiedCover realEval signsAt)
open BranchHeatVirtualSubstitution (Sign sgn)
open BranchHeatVirtualSubstitution.Param (Column Oracle Requirement actual evaluate evaluate_congr
  queriedColumns value value_C)
open Polynomial

set_option autoImplicit false

noncomputable section

private def toSign : SignType → Sign
  | .neg => .neg
  | .zero => .zero
  | .pos => .pos

private theorem toSign_real (x : ℝ) : toSign (SignType.sign x) = sgn x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [sign_neg h, BranchHeatVirtualSubstitution.sgn_neg h]
    rfl
  · subst x
    simp [sign_zero, toSign]
  · rw [sign_pos h, BranchHeatVirtualSubstitution.sgn_pos h]
    rfl

private theorem toSign_rat (x : ℚ) : toSign (SignType.sign x) = sgn (x : ℝ) := by
  rw [← toSign_real]
  simp only [sign_apply, Rat.cast_pos, Rat.cast_lt_zero]

private theorem realEval_value (p : ℚ[X]) (a : ℝ) : realEval p a = value a p :=
  (Polynomial.eval₂_eq_eval_map (Rat.castHom ℝ)).symm

/-- A root cover registers every nonconstant generated column. Constants use their coefficient. -/
def Binds {k : ℕ} (cols : Columns k) (program : List Requirement) : Prop :=
  ∀ c ∈ queriedColumns program, c.val.natDegree ≠ 0 → ∃ i, cols i = c.val

def columnList (program : List Requirement) : List ℚ[X] :=
  ((queriedColumns program).map Subtype.val).filter (fun p => decide (p.natDegree ≠ 0))

theorem columnList_binds (program : List Requirement) : Binds (columnList program).get program := by
  intro c hc hdegree
  apply List.mem_iff_get.mp
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨c, hc, rfl⟩, decide_eq_true hdegree⟩

theorem columnList_nonzero (program : List Requirement) (i : Fin (columnList program).length) :
    (columnList program).get i ≠ 0 := by
  have member := List.get_mem (columnList program) i
  have degree := of_decide_eq_true (List.mem_filter.mp member).2
  intro eq
  exact degree (eq ▸ Polynomial.natDegree_zero)

private def columnIndex {k : ℕ} (cols : Columns k) (c : Column) : Option (Fin k) :=
  (List.finRange k).find? (fun i => decide (cols i = c.val))

private def oracle {k : ℕ} (cols : Columns k) (signs : Fin k → SignType) : Oracle :=
  fun c => if c.val.natDegree = 0 then toSign (SignType.sign (c.val.coeff 0)) else
    match columnIndex cols c with
    | some i => toSign (signs i)
    | none => .zero

private theorem oracle_correct {k : ℕ} {cols : Columns k} {program : List Requirement}
    (binds : Binds cols program) (a : ℝ) (c : Column) (used : c ∈ queriedColumns program) :
    oracle cols (signsAt cols a) c = actual a c := by
  by_cases constant : c.val.natDegree = 0
  · have eq : value a c.val = (c.val.coeff 0 : ℝ) :=
      (congrArg (value a) (eq_C_of_natDegree_eq_zero constant)).trans (value_C _ _)
    simp only [oracle, if_pos constant, actual, eq, toSign_rat]
  · unfold oracle
    rw [if_neg constant]
    cases hIndex : columnIndex cols c with
    | none =>
      obtain ⟨i, eq⟩ := binds c used constant
      exact False.elim ((List.find?_eq_none.mp hIndex i (List.mem_finRange i)) (by simp [eq]))
    | some i =>
      have found : decide (cols i = c.val) = true :=
        List.find?_some (p := fun j => decide (cols j = c.val)) hIndex
      have eq := of_decide_eq_true found
      simp only [signsAt, eq, realEval_value, toSign_real, actual]

/-- The cover and its column binding belong to one specific transcript and query. -/
structure BoundCover {n : ℕ} (t : Transcript n) (query : Query) where
  columnCount : ℕ
  columns : Columns columnCount
  rootCount : ℕ
  checked : VerifiedCover columns rootCount
  binding : Binds columns (requirements t query)

theorem cover_exists {n : ℕ} (t : Transcript n) (query : Query) : Nonempty (BoundCover t query) := by
  let program := requirements t query
  obtain ⟨count, ⟨checked⟩⟩ := exists_verifiedCover (columnList program).get (columnList_nonzero program)
  exact ⟨⟨(columnList program).length, (columnList program).get, count, checked, columnList_binds program⟩⟩

/-- The finite decision consumes checked root counts, including every zero section. -/
def admits {n : ℕ} {t : Transcript n} {query : Query} (cover : BoundCover t query) : Bool :=
  cover.checked.anyCell (fun signs => evaluate (requirements t query) (oracle cover.columns signs))

theorem admits_iff {n : ℕ} {t : Transcript n} {query : Query} (cover : BoundCover t query) :
    admits cover = true ↔
      ∃ a z b, Domain a z ∧ t.Fits a z b ∧ query.allows (heat t.scale z) := by
  rw [admits, cover.checked.anyCell_correct]
  apply exists_congr
  intro a
  rw [evaluate_congr _ _ (actual a) (fun c h => oracle_correct cover.binding a c h)]
  exact at_compliance t query a

/-- The existing rational projection, including word-backed fits, embeds into the real query. -/
theorem upper_of_rejected_above {n : ℕ} {r : BranchHeatProjection.Readings n}
    {scale : BranchHeatProjection.HeatScale} {limit : BranchHeatRealDecision.Limit}
    (cover : BoundCover (Transcript.ofRational scale r) (.above limit))
    (rejected : admits cover = false) {p : BranchHeatProjection.Coordinates}
    (fit : r.Projected scale p) : p.heat scale ≤ limit.watts := by
  by_contra! above
  obtain ⟨b, hb⟩ := (r.projected_iff scale p).mp fit
  have accepted := (admits_iff cover).mpr ⟨p.compliance, p.drop, b,
    BranchHeatRealProjection.domain_of_rational p,
    (Transcript.ofRational_fits r scale p b).mpr hb, by
      change (limit.watts : ℝ) < heat scale p.drop
      rw [BranchHeatRealProjection.heat_of_rational]
      exact_mod_cast above⟩
  rw [rejected] at accepted
  contradiction

end

end Max.BranchHeatCoveredDecision

/-- info: 'Max.BranchHeatCoveredDecision.admits_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatCoveredDecision.admits_iff

/-- info: 'Max.BranchHeatCoveredDecision.cover_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatCoveredDecision.cover_exists

/-- info: 'Max.BranchHeatCoveredDecision.upper_of_rejected_above' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatCoveredDecision.upper_of_rejected_above
