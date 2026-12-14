import Navier.Semantics.RadauTank

/-! An exact first fine half-step for the scalar funding model. The normalized
quadratic rate fixes both derivatives, and the scalar equation is z' = v - z.
A reservation binds the planned midpoint to its common-boundary predecessor.
Publication settles the actual stage energies in a midpoint receipt. Applying
these results to an execution requires linking its committed stages and
predecessor to the authorized occurrence. -/

namespace Navier.Semantics.RadauPrefixFunding

set_option autoImplicit false

open RadauTank (StageWaves Snapshot)

/-- The compact plan for the first fine half-step of a macro window of length h. -/
structure Plan where
  h : ℚ
  positive : 0 < h
  halfTransfer : ℚ
  firstSlope : ℚ

def Plan.slopes (p : Plan) : StageWaves :=
  ![p.firstSlope, 8 * p.halfTransfer / p.h - 3 * p.firstSlope]

private def stageOutputs (s r : ℚ) (k : StageWaves) : StageWaves :=
  ![r + s * (5 / 12 * k 0 - 1 / 12 * k 1), r + s * (3 / 4 * k 0 + 1 / 4 * k 1)]

def Plan.outputs (p : Plan) (r : ℚ) : StageWaves :=
  stageOutputs (p.h / 2) r p.slopes

def Plan.inputs (p : Plan) (r : ℚ) : StageWaves :=
  fun i => p.outputs r i + p.slopes i

theorem Plan.input_sub_output (p : Plan) (r : ℚ) (i : Fin 2) :
    p.inputs r i - p.outputs r i = p.slopes i := by
  unfold inputs
  ring

def Plan.endpoint (p : Plan) (r : ℚ) : ℚ :=
  p.outputs r 1

theorem Plan.halfTransfer_eq_quadrature (p : Plan) :
    p.halfTransfer = (p.h / 2) * (3 / 4 * p.slopes 0 + 1 / 4 * p.slopes 1) := by
  change p.halfTransfer =
    (p.h / 2) * (3 / 4 * p.firstSlope + 1 / 4 * (8 * p.halfTransfer / p.h - 3 * p.firstSlope))
  field_simp [p.positive.ne']
  ring

theorem Plan.outputs_eq (p : Plan) (r : ℚ) :
    p.outputs r = ![r + p.h * p.firstSlope / 3 - p.halfTransfer / 3, r + p.halfTransfer] := by
  funext i
  fin_cases i
  · change r + (p.h / 2) *
      (5 / 12 * p.firstSlope - 1 / 12 * (8 * p.halfTransfer / p.h - 3 * p.firstSlope)) =
      r + p.h * p.firstSlope / 3 - p.halfTransfer / 3
    field_simp [p.positive.ne']
    ring
  · change r + (p.h / 2) * (3 / 4 * p.slopes 0 + 1 / 4 * p.slopes 1) = r + p.halfTransfer
    rw [← p.halfTransfer_eq_quadrature]

theorem Plan.inputs_eq (p : Plan) (r : ℚ) :
    p.inputs r = ![r + (1 + p.h / 3) * p.firstSlope - p.halfTransfer / 3,
      r + p.halfTransfer + 8 * p.halfTransfer / p.h - 3 * p.firstSlope] := by
  funext i
  change p.outputs r i + p.slopes i = _
  rw [p.outputs_eq]
  fin_cases i
  · change r + p.h * p.firstSlope / 3 - p.halfTransfer / 3 + p.firstSlope =
      r + (1 + p.h / 3) * p.firstSlope - p.halfTransfer / 3
    ring
  · change r + p.halfTransfer + (8 * p.halfTransfer / p.h - 3 * p.firstSlope) =
      r + p.halfTransfer + 8 * p.halfTransfer / p.h - 3 * p.firstSlope
    ring

theorem Plan.endpoint_eq (p : Plan) (r : ℚ) : p.endpoint r = r + p.halfTransfer := by
  rw [endpoint, p.outputs_eq]
  rfl

structure Quadratic where
  quadratic : ℚ
  linear : ℚ
  constant : ℚ

def Quadratic.eval (q : Quadratic) (θ : ℚ) : ℚ :=
  q.quadratic * θ ^ 2 + q.linear * θ + q.constant

private def Quadratic.primitive (q : Quadratic) (θ : ℚ) : ℚ :=
  q.quadratic * θ ^ 3 / 3 + q.linear * θ ^ 2 / 2 + q.constant * θ

/-- The exact integral over the first half, using the normalized time coordinate. -/
def Quadratic.halfTransfer (q : Quadratic) (h : ℚ) : ℚ :=
  h * (q.primitive (1 / 2) - q.primitive 0)

theorem Quadratic.halfTransfer_eq_quadrature (q : Quadratic) (h : ℚ) :
    q.halfTransfer h = (h / 2) * (3 / 4 * q.eval (1 / 6) + 1 / 4 * q.eval (1 / 2)) := by
  unfold halfTransfer primitive eval
  ring

def Quadratic.prefix (q : Quadratic) (h : ℚ) (hh : 0 < h) : Plan :=
  ⟨h, hh, q.halfTransfer h, q.eval (1 / 6)⟩

theorem Quadratic.prefix_slopes (q : Quadratic) (h : ℚ) (hh : 0 < h) :
    (q.prefix h hh).slopes = ![q.eval (1 / 6), q.eval (1 / 2)] := by
  have recovered : 8 * q.halfTransfer h / h - 3 * q.eval (1 / 6) = q.eval (1 / 2) := by
    rw [q.halfTransfer_eq_quadrature]
    field_simp [hh.ne']
    ring
  simp only [Quadratic.prefix, Plan.slopes, recovered]

def Plan.debit (p : Plan) (r : ℚ) : ℚ :=
  RadauTank.energy (p.h / 2) (p.inputs r)

def Plan.credit (p : Plan) (r : ℚ) : ℚ :=
  RadauTank.energy (p.h / 2) (p.outputs r)

def Plan.work (p : Plan) (r : ℚ) : ℚ :=
  p.credit r - p.debit r

private theorem halfEnergy_eq (h : ℚ) (u : StageWaves) :
    RadauTank.energy (h / 2) u = h * (3 * u 0 ^ 2 + u 1 ^ 2) / 8 := by
  change (h / 2) * (3 / 4 * u 0 ^ 2 + 1 / 4 * u 1 ^ 2) = _
  ring

theorem Plan.debit_eq (p : Plan) (r : ℚ) :
    p.debit r = p.h * (3 * p.inputs r 0 ^ 2 + p.inputs r 1 ^ 2) / 8 :=
  halfEnergy_eq _ _

theorem Plan.credit_eq (p : Plan) (r : ℚ) :
    p.credit r = p.h * (3 * p.outputs r 0 ^ 2 + p.outputs r 1 ^ 2) / 8 :=
  halfEnergy_eq _ _

theorem Plan.credit_nonneg (p : Plan) (r : ℚ) : 0 ≤ p.credit r :=
  RadauTank.energy_nonneg (by linarith [p.positive]) _

/-- Bounds on the two planned squared inputs supply a certified hold. -/
theorem Plan.debit_le_of_sq_bounds (p : Plan) (r M₁ M₂ : ℚ)
    (first : p.inputs r 0 ^ 2 ≤ M₁) (second : p.inputs r 1 ^ 2 ≤ M₂) :
    p.debit r ≤ p.h * (3 * M₁ + M₂) / 8 := by
  rw [p.debit_eq]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left first (by norm_num)) second) p.positive.le)
    (by norm_num)

theorem Plan.passivity_balance (p : Plan) (r : ℚ) :
    p.endpoint r ^ 2 - r ^ 2 + p.work r =
      -RadauTank.energy (p.h / 2) p.slopes -
      (p.h / 2) ^ 2 * (p.slopes 0 - p.slopes 1) ^ 2 / 16 := by
  rw [work, p.credit_eq, p.debit_eq, halfEnergy_eq]
  simp only [endpoint, inputs, outputs, stageOutputs, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- An upper hold for this plan and predecessor, funded before midpoint credit. -/
structure Authorization (p : Plan) (start : Snapshot ℚ ℚ .commonBoundary)
    (other hold : ℚ) : Prop where
  other_nonneg : 0 ≤ other
  covers_debit : p.debit start.fine ≤ hold
  funded : hold ≤ start.storage - other

/-- The exact debit is both a necessary and sufficient hold at this cut. -/
theorem exact_authorization_iff (p : Plan) (start : Snapshot ℚ ℚ .commonBoundary) (other : ℚ) :
    Authorization p start other (p.debit start.fine) ↔
      0 ≤ other ∧ p.debit start.fine ≤ start.storage - other :=
  ⟨fun a => ⟨a.other_nonneg, a.funded⟩, fun h => ⟨h.1, le_rfl, h.2⟩⟩

/-- Every admitted hold implies pre-credit funding of the actual debit. -/
theorem Authorization.actual_funded {p : Plan} {start : Snapshot ℚ ℚ .commonBoundary}
    {other hold : ℚ} (a : Authorization p start other hold) :
    p.debit start.fine ≤ start.storage - other :=
  a.covers_debit.trans a.funded

/-- A midpoint receipt derives its charges and state from the actual plan and predecessor. -/
structure Receipt (p : Plan) (start : Snapshot ℚ ℚ .commonBoundary) (other : ℚ) : Type where
  private mk ::
  other_nonneg : 0 ≤ other
  funded_before_credit : p.debit start.fine ≤ start.storage - other

namespace Receipt

variable {p : Plan} {start : Snapshot ℚ ℚ .commonBoundary} {other : ℚ}

def elapsed (_ : Receipt p start other) : ℚ := p.h / 2
def debit (_ : Receipt p start other) : ℚ := p.debit start.fine
def credit (_ : Receipt p start other) : ℚ := p.credit start.fine
def work (_ : Receipt p start other) : ℚ := p.work start.fine

def snapshot (receipt : Receipt p start other) : Snapshot ℚ ℚ .fineMidpoint :=
  ⟨start.coarse, p.endpoint start.fine, start.storage - receipt.debit + receipt.credit, by
    have funded := receipt.funded_before_credit
    have other_nonneg := receipt.other_nonneg
    have credit_nonneg := p.credit_nonneg start.fine
    unfold debit credit
    linarith⟩

theorem physical_midpoint (receipt : Receipt p start other) :
    receipt.elapsed = p.h / 2 ∧ receipt.snapshot.coarse = start.coarse ∧
      receipt.snapshot.fine = start.fine + p.halfTransfer :=
  ⟨rfl, rfl, p.endpoint_eq start.fine⟩

theorem storage_eq (receipt : Receipt p start other) :
    receipt.snapshot.storage = start.storage - receipt.debit + receipt.credit := rfl

theorem work_eq_storage_change (receipt : Receipt p start other) :
    receipt.snapshot.storage - start.storage = receipt.work := by
  rw [receipt.storage_eq]
  unfold debit credit work Plan.work
  ring

end Receipt

namespace Authorization

variable {p : Plan} {start : Snapshot ℚ ℚ .commonBoundary} {other hold : ℚ}

def publish (a : Authorization p start other hold) : Receipt p start other :=
  ⟨a.other_nonneg, a.actual_funded⟩

theorem publish_eq {anotherHold : ℚ} (a : Authorization p start other hold)
    (b : Authorization p start other anotherHold) : a.publish = b.publish :=
  rfl

/-- The owner supplies the publication outcome for this authorized occurrence. -/
def resolve (a : Authorization p start other hold) (published : Bool) :
    Except (Snapshot ℚ ℚ .commonBoundary) (Receipt p start other) :=
  if published then .ok a.publish else .error start

def available (_ : Authorization p start other hold) : ℚ := start.storage - other - hold
def unspent (_ : Authorization p start other hold) : ℚ := hold - p.debit start.fine

theorem cancel_releases_hold (a : Authorization p start other hold) :
    a.resolve false = .error start ∧ start.storage - other = a.available + hold := by
  refine ⟨rfl, ?_⟩
  unfold available
  ring

theorem resolve_storage_change (a : Authorization p start other hold) (published : Bool) :
    (match a.resolve published with
      | .error before => before.storage
      | .ok receipt => receipt.snapshot.storage) - start.storage =
    (match a.resolve published with
      | .error _ => 0
      | .ok receipt => receipt.work) := by
  cases published
  · exact sub_self _
  · exact a.publish.work_eq_storage_change

theorem unspent_nonneg (a : Authorization p start other hold) : 0 ≤ a.unspent :=
  sub_nonneg.mpr a.covers_debit

/-- Scalar balance while the unused part of the hold is still reserved. Its
release increases spendability by exactly the unused amount. -/
theorem available_with_unspent_held (a : Authorization p start other hold) :
    a.publish.snapshot.storage - other - a.unspent = a.available + a.publish.credit := by
  rw [a.publish.storage_eq]
  unfold unspent available Receipt.debit
  ring

theorem publish_releases_unspent (a : Authorization p start other hold) :
    a.publish.snapshot.storage - other = a.available + a.publish.credit + a.unspent := by
  linarith only [a.available_with_unspent_held]

/-- A full ordinary hold can keep the unpaid tail funded after the actual debit. -/
theorem retained_tail_funded (a : Authorization p start other hold) (tail : ℚ)
    (covered : p.debit start.fine + tail ≤ hold) :
    tail ≤ a.unspent ∧ a.unspent ≤ a.publish.snapshot.storage - other := by
  constructor
  · change tail ≤ hold - p.debit start.fine
    linarith only [covered]
  · have available_nonneg : 0 ≤ a.available := sub_nonneg.mpr a.funded
    have credit_nonneg := p.credit_nonneg start.fine
    have balance := a.available_with_unspent_held
    change a.publish.snapshot.storage - other - a.unspent =
      a.available + p.credit start.fine at balance
    linarith only [available_nonneg, credit_nonneg, balance]

end Authorization

namespace Controls

private def reportProfile (t : ℚ) : Quadratic := ⟨6 * t, 276 - 6 * t, 139 + t⟩

private def cheap : Plan := (reportProfile (-95)).prefix (6 / 55) (by decide +kernel)
private def expensive : Plan := (reportProfile (-97)).prefix (6 / 55) (by decide +kernel)

private def equalityStart : Snapshot ℚ ℚ .commonBoundary :=
  ⟨32, 150, 4956789549 / 665500, by decide +kernel⟩

/-- These two first cuts have the same transfer and endpoint. The cheaper plan
passes at exact equality and its hold cannot authorize the changed plan. -/
theorem changed_plan_refused_at_equality :
    cheap.halfTransfer = expensive.halfTransfer ∧
    cheap.endpoint equalityStart.fine = expensive.endpoint equalityStart.fine ∧
    cheap.slopes 0 ≠ expensive.slopes 0 ∧
    cheap.debit equalityStart.fine = equalityStart.storage ∧
    Authorization cheap equalityStart 0 equalityStart.storage ∧
    ¬ Authorization expensive equalityStart 0 equalityStart.storage := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨le_rfl, by decide +kernel, by decide +kernel⟩, ?_⟩
  intro a
  exact (by decide +kernel : equalityStart.storage < expensive.debit equalityStart.fine).not_ge
    a.covers_debit

private def surplusStart : Snapshot ℚ ℚ .commonBoundary :=
  ⟨32, 150, 4959571869 / 665500, by decide +kernel⟩

private theorem surplusHold : Authorization cheap surplusStart 0 surplusStart.storage :=
  ⟨le_rfl, by decide +kernel, by decide +kernel⟩

theorem larger_hold_settles_cheaper_plan :
    expensive.debit surplusStart.fine = surplusStart.storage ∧
    surplusHold.unspent = 139116 / 33275 ∧
    surplusHold.publish.debit = 4956789549 / 665500 ∧
    surplusHold.publish.snapshot.storage = 871095829 / 665500 ∧
    surplusHold.publish.work = -18583982 / 3025 ∧
    surplusHold.resolve false = .error surplusStart := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, rfl⟩

private def constantStart : Snapshot ℚ ℚ .commonBoundary :=
  ⟨1, 1, 1 / 8, by decide +kernel⟩

private def zeroProfile : Plan := (⟨0, 0, 0⟩ : Quadratic).prefix (1 / 8) (by decide +kernel)

private theorem firstHold : Authorization zeroProfile constantStart 0 (1 / 16) :=
  ⟨le_rfl, by decide +kernel, by decide +kernel⟩

theorem midpoint_credit_cannot_fund_its_debit :
    zeroProfile.credit constantStart.fine = zeroProfile.debit constantStart.fine ∧
    ¬ ∃ hold, Authorization zeroProfile constantStart constantStart.storage hold := by
  refine ⟨by decide +kernel, ?_⟩
  rintro ⟨_, a⟩
  exact (by decide +kernel :
    constantStart.storage - constantStart.storage < zeroProfile.debit constantStart.fine).not_ge
    a.actual_funded

private def tiedOutputs : RadauTank.EndpointWaves :=
  ⟨stageOutputs zeroProfile.h constantStart.coarse (fun _ => 0),
    stageOutputs (zeroProfile.h / 2) firstHold.publish.snapshot.fine (fun _ => 0)⟩

private def tiedPlan : RadauTank.Plan :=
  ⟨zeroProfile.h, zeroProfile.positive, zeroProfile.inputs constantStart.fine, tiedOutputs⟩

/-- The tied endpoint groups the two zero-derivative batches. Their inputs
equal their outputs. The whole debit is due before any of that credit. -/
theorem atomic_tie_refused :
    firstHold.publish.debit = 1 / 16 ∧
    firstHold.publish.credit = 1 / 16 ∧
    firstHold.publish.snapshot.storage = 1 / 8 ∧
    tiedPlan.endCharge = 3 / 16 ∧
    tiedOutputs.energy tiedPlan.h = tiedPlan.endCharge ∧
    firstHold.publish.snapshot.storage < tiedPlan.endCharge := by
  decide +kernel

theorem atomic_tie_cannot_use_its_credit (solvers : RadauTank.LocalSolvers ℚ ℚ) :
    ¬ ∃ c : RadauTank.Checkpoint solvers .endpoint,
      c.plan = tiedPlan ∧ c.accepted = firstHold.publish.snapshot := by
  rintro ⟨c, plan, predecessor⟩
  have funded := c.funded
  rw [plan, predecessor] at funded
  exact atomic_tie_refused.2.2.2.2.2.not_ge funded

end Controls
end Navier.Semantics.RadauPrefixFunding
