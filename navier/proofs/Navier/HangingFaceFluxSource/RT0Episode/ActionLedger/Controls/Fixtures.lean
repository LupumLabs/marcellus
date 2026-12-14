import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Controls.Topology

/-! Exact ledgers on the original and translated periodic patches. The vacuum
obstruction uses every compatible cumulative prefix with the submitted support.
The bootstrap uses the four signed groups of its single simultaneous phase. -/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Controls

open Navier.HangingFaceFlux.RepairContract.OldOptimum (Side)
open scoped BigOperators

variable {R : Type*}

private def normalQuad (w e s n : R) : Side → R
  | .west => w
  | .east => e
  | .south => s
  | .north => n

def obstructionSides [Ring R] : SideValues R :=
  ![normalQuad (-1) (-1) 0 0, normalQuad (-1) 0 0 0, normalQuad 0 (-1) 0 0,
    normalQuad (-1) (-1) 0 0, normalQuad (-1) (-1) 0 0]

def obstructionLedger [Field R] : Ledger R := fromDepartures obstructionSides

def obstructionStart [Field R] : Cell → R := ![0, 1 / 2, 0, 0, 0]

def obstructionFinish [Field R] : Cell → R := ![0, 0, 1 / 2, 0, 0]

def massAfter [AddCommGroup R] (initial : Cell → R) (d : Ledger R) (c : Cell) : R :=
  initial c + balance d c

theorem obstruction_matches [Field R] : Matches (obstructionLedger : Ledger R) obstructionSides where
  depart _ := rfl
  arrive e := by fin_cases e <;> rfl

def bootstrapSides [Ring R] : SideValues R :=
  ![normalQuad 8 7 0 0, normalQuad 7 10 0 (-5), normalQuad 10 8 0 0,
    normalQuad 0 8 0 0, normalQuad 7 0 (-5) 0]

def bootstrapLedger [Field R] : Ledger R := fromDepartures bootstrapSides

def bootstrapStart [Semiring R] : Cell → R := ![0, 0, 0, 4, 0]

def bootstrapFinish [Semiring R] : Cell → R := ![1, 1, 1, 0, 1]

theorem bootstrap_matches [Field R] : Matches (bootstrapLedger : Ledger R) bootstrapSides where
  depart _ := rfl
  arrive e := by fin_cases e <;> rfl

/-- Restricting the simultaneous field to any actual trace group still gives an RT₀ trace. -/
theorem bootstrap_group_matches [Field R] (g : Group) :
    Matches (groupPart (bootstrapLedger : Ledger R) g) (groupSides bootstrapSides g) :=
  bootstrap_matches.group g

theorem bootstrap_groups_sum [Field R] (e : Edge) :
    (∑ g, groupPart (bootstrapLedger : Ledger R) g e) = bootstrapLedger e := by
  simp [groupPart]

section Ordered

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem obstruction_ledger_eq : (obstructionLedger : Ledger R) =
    ![-1 / 2, -1 / 2, -1 / 2, -1 / 2, 0, -1 / 2, 0, 0, 0, 0, 0] := by
  funext e
  fin_cases e <;> simp [obstructionLedger, fromDepartures, obstructionSides, normalQuad,
    length, segment, Axis.departSide, Matrix.cons_val] <;> norm_num

theorem obstruction_endpoint_balance :
    massAfter (obstructionStart : Cell → R) obstructionLedger = obstructionFinish := by
  funext c
  fin_cases c <;> simp [massAfter, balance_components, obstruction_ledger_eq, obstructionStart,
    obstructionFinish, Matrix.cons_val] <;> norm_num

theorem obstruction_endpoints_nonneg (c : Cell) :
    0 ≤ (obstructionStart c : R) ∧ 0 ≤ (obstructionFinish c : R) := by
  fin_cases c <;> norm_num [obstructionStart, obstructionFinish]

/-- A submitted signed ledger constrains each admissible cumulative prefix and remainder. -/
structure PrefixOf (total cumulative : Ledger R) : Prop where
  compatible : Compatible cumulative
  remainderCompatible : Compatible (total - cumulative)
  disabled : ∀ e, total e = 0 → cumulative e = 0
  prefixSign : ∀ e, 0 ≤ cumulative e * total e
  remainderSign : ∀ e, 0 ≤ (total e - cumulative e) * total e

def obstructionWeight : Cell → R := ![1, 0, 0, 2, 2]

/-- Only the coarse ties and the zero-total rule are needed for this invariant. -/
theorem obstruction_invariant {d : Ledger R} (h : PrefixOf obstructionLedger d) :
    (∑ c, obstructionWeight c * massAfter obstructionStart d c) = 0 := by
  have h01 := (coarse_ties h.compatible).1
  have h23 := (coarse_ties h.compatible).2
  have h7 := h.disabled 7 (by simp [obstruction_ledger_eq, Matrix.cons_val])
  have h8 := h.disabled 8 (by simp [obstruction_ledger_eq, Matrix.cons_val])
  have h9 := h.disabled 9 (by simp [obstruction_ledger_eq, Matrix.cons_val])
  have h10 := h.disabled 10 (by simp [obstruction_ledger_eq, Matrix.cons_val])
  simp [obstructionWeight, massAfter, obstructionStart, balance_components, Fin.sum_univ_succ,
    h7, h8, h9, h10]
  linarith only [h01, h23]

/-- Every nonnegative admissible cumulative prefix leaves W, UR, and UL in vacuum. -/
theorem obstruction_forces_vacuum {d : Ledger R} (h : PrefixOf obstructionLedger d)
    (hm : ∀ c, 0 ≤ massAfter obstructionStart d c) :
    massAfter obstructionStart d 0 = 0 ∧ massAfter obstructionStart d 3 = 0 ∧
      massAfter obstructionStart d 4 = 0 := by
  have hz := obstruction_invariant h
  simp [obstructionWeight, Fin.sum_univ_succ] at hz
  exact ⟨by linarith only [hz, hm 0, hm 3, hm 4],
    by linarith only [hz, hm 0, hm 3, hm 4], by linarith only [hz, hm 0, hm 3, hm 4]⟩

theorem obstruction_exact_field_support (c : Cell) : 0 < localForm (obstructionSides : SideValues R) c := by
  fin_cases c <;> norm_num [localForm, width, originalCell, obstructionSides, normalQuad]

/-- The compatible, balanced ledger has no admissible prefix wet on its entire field support. -/
theorem obstruction_no_wet_prefix : ¬ ∃ d : Ledger R, PrefixOf obstructionLedger d ∧
    (∀ c, 0 ≤ massAfter obstructionStart d c) ∧
    ∀ c, 0 < localForm (obstructionSides : SideValues R) c → 0 < massAfter obstructionStart d c := by
  rintro ⟨d, hp, hm, wet⟩
  exact (ne_of_gt (wet 0 (obstruction_exact_field_support 0))) (obstruction_forces_vacuum hp hm).1

theorem bootstrap_ledger_eq : (bootstrapLedger : Ledger R) =
    ![4, 4, 7 / 2, 7 / 2, 5, 0, 0, 0, 0, -5 / 2, 0] := by
  funext e
  fin_cases e <;> simp [bootstrapLedger, fromDepartures, bootstrapSides, normalQuad, length,
    segment, Axis.departSide, Matrix.cons_val] <;> norm_num

theorem bootstrap_balance : balance (bootstrapLedger : Ledger R) = ![1, 1, 1, -4, 1] := by
  funext c
  fin_cases c <;> simp [balance_components, bootstrap_ledger_eq, Matrix.cons_val] <;> norm_num

theorem bootstrap_endpoint_balance :
    massAfter (bootstrapStart : Cell → R) bootstrapLedger = bootstrapFinish := by
  funext c
  fin_cases c <;> norm_num [massAfter, bootstrap_balance, bootstrapStart, bootstrapFinish]

theorem bootstrap_wet_at_endpoint (c : Cell) :
    0 ≤ (bootstrapStart c : R) ∧ 0 ≤ (bootstrapFinish c : R) ∧
    0 < (bootstrapStart c : R) + bootstrapFinish c := by
  fin_cases c <;> norm_num [bootstrapStart, bootstrapFinish]

theorem bootstrap_forms : localForm (bootstrapSides : SideValues R) =
    ![169 / 3, 61 / 12, 61 / 12, 4 / 3, 37 / 24] := by
  funext c
  fin_cases c <;> norm_num [localForm, width, originalCell, bootstrapSides, normalQuad]

/-- The report lists A, B, E, C, D. This is LL, LR, UR, UL, W in the shared indexing. -/
def bootstrapReportOrder : Fin 5 → Cell := ![1, 2, 3, 4, 0]

theorem bootstrap_report_forms : (fun i => localForm (bootstrapSides : SideValues R)
    (bootstrapReportOrder i)) = ![61 / 12, 61 / 12, 4 / 3, 37 / 24, 169 / 3] := by
  funext i
  fin_cases i <;> simp [bootstrap_forms, bootstrapReportOrder, Matrix.cons_val]

theorem bootstrap_price :
    (∑ c, localForm (bootstrapSides : SideValues R) c *
      (5 / (bootstrapStart c + bootstrapFinish c))) = 2735 / 8 := by
  norm_num [Fin.sum_univ_succ, bootstrap_forms, bootstrapStart, bootstrapFinish]

end Ordered

theorem obstruction_edge_support : ∀ e : Edge, (obstructionLedger e : ℚ) ≠ 0 ↔
    e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 5 := by
  decide +kernel

def BootstrapGroupActive (g : Group) : Prop :=
  ∃ e : Edge, traceGroup e = g ∧ (bootstrapLedger e : ℚ) ≠ 0

instance (g : Group) : Decidable (BootstrapGroupActive g) := by
  unfold BootstrapGroupActive
  infer_instance

theorem bootstrap_active_groups : ∀ g, BootstrapGroupActive g ↔ g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 7 := by
  decide +kernel

/-- B for the merge, D for the periodic split, A for A to B and C for C to A. -/
private def dryInput : Group → Cell := ![2, 0, 1, 0, 0, 0, 0, 4, 0]

theorem bootstrap_group_has_dry_input : ∀ g, BootstrapGroupActive g →
    (bootstrapStart (dryInput g) : ℚ) = 0 ∧
      balance (groupPart (bootstrapLedger : Ledger ℚ) g) (dryInput g) < 0 := by
  decide +kernel

/-- Each submitted group consumes a dry cell at the initial state. -/
theorem bootstrap_no_initially_enabled (g : Group) (hg : BootstrapGroupActive g) :
    ¬ ∀ c, balance (groupPart (bootstrapLedger : Ledger ℚ) g) c < 0 →
      0 < (bootstrapStart c : ℚ) := by
  obtain ⟨dry, consumes⟩ := bootstrap_group_has_dry_input g hg
  intro enabled
  simpa [dry] using enabled (dryInput g) consumes

/-- Even an arbitrarily small positive first firing of one actual group gives negative mass. -/
theorem bootstrap_no_sequential_first_step (g : Group) (hg : BootstrapGroupActive g)
    {amount : ℚ} (ha : 0 < amount) :
    ¬ ∀ c, 0 ≤ bootstrapStart c + amount * balance (groupPart bootstrapLedger g) c := by
  obtain ⟨dry, consumes⟩ := bootstrap_group_has_dry_input g hg
  intro h
  have neg := mul_neg_of_pos_of_neg ha consumes
  exact (not_le_of_gt neg) (by simpa [dry] using h (dryInput g))

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Controls
