import Max.BackwardEuler.BackwardEulerMomentAnchors

/-!
# Replay on a fixed sparse Euler instance

The caller fixes the rows, scale, horizon and replay profile independently of the
law. Replay checks the support and regenerates the target before asking the
directed anchor checker to verify a symbolic exact law.
-/

namespace Max.BackwardEulerMomentBoundedReplay

open Max.BackwardEulerMomentAnchors
open Max.BackwardEulerMomentEnclosure (powerWithCount power_multiplications)
open scoped BigOperators NNReal

set_option autoImplicit false

variable {m n : ℕ}

private def taylorState (span : ℚ) (order : ℕ) : ℚ × ℚ :=
  order.fold (fun i _ (term, total) =>
    let next := term * span / ((i + 1 : ℕ) : ℚ)
    (next, total + next)) (1, 1)

private theorem taylorState_spec (span : ℚ) (order : ℕ) :
    (taylorState span order).1 = span ^ order / (order.factorial : ℚ) ∧
    (taylorState span order).2 = ∑ i ∈ Finset.range (order + 1), span ^ i / (i.factorial : ℚ) := by
  induction order with
  | zero => simp [taylorState]
  | succ k ih =>
    have term : (taylorState span k).1 * span / ((k + 1 : ℕ) : ℚ) =
        span ^ (k + 1) / ((k + 1).factorial : ℚ) := by
      rw [ih.1, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      field_simp
    have step : taylorState span (k + 1) =
        (span ^ (k + 1) / ((k + 1).factorial : ℚ),
          (taylorState span k).2 + span ^ (k + 1) / ((k + 1).factorial : ℚ)) := by
      rw [taylorState, Nat.fold_succ]
      exact congrArg (fun z : ℚ => (z, (taylorState span k).2 + z)) term
    rw [step, Finset.sum_range_succ, ih.2]
    exact ⟨rfl, rfl⟩

/-- The Taylor sum is computed by `order` rational recurrence steps. -/
def taylorSum (span : ℚ) (order : ℕ) : ℚ := (taylorState span order).2

theorem taylorSum_eq (span : ℚ) (order : ℕ) :
    taylorSum span order = ∑ i ∈ Finset.range (order + 1), span ^ i / (i.factorial : ℚ) :=
  (taylorState_spec span order).2

theorem taylorSum_cast (span : ℚ) (order : ℕ) :
    (taylorSum span order : ℝ) =
      ∑ i ∈ Finset.range (order + 1), (span : ℝ) ^ i / (i.factorial : ℝ) := by
  rw [taylorSum_eq]
  push_cast
  rfl

theorem taylorSum_pos {span : ℚ} (hs : 0 ≤ span) (order : ℕ) : 0 < taylorSum span order := by
  rw [taylorSum_eq]
  refine Finset.sum_pos' (fun i _ => by positivity) ⟨0, by simp, by simp⟩

theorem taylorSum_mono {span : ℚ} (hs : 0 ≤ span) : Monotone (taylorSum span) := by
  intro a b order
  rw [taylorSum_eq, taylorSum_eq]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ order))
  intro i _ _
  positivity

/-- Reciprocal comparison tests the same cutoff without materializing a node product. -/
theorem taylor_cutoff_iff {span : ℚ} (hs : 0 ≤ span) (order : ℕ) (node : ℚ) :
    (taylorSum span order)⁻¹ ≤ node ↔ 1 ≤ node * taylorSum span order := by
  rw [← one_div, div_le_iff₀ (taylorSum_pos hs order)]

inductive Horizon where
  | rational (base : ℚ)
  | taylor (span : ℚ)

namespace Horizon

def scalar : Horizon → ℚ
  | .rational base => base
  | .taylor span => span

def cutoff (h : Horizon) (order : ℕ) : ℚ :=
  match h with
  | .rational base => base
  | .taylor span => (taylorSum span order)⁻¹

def Valid (h : Horizon) (order : ℕ) : Prop :=
  match h with
  | .rational base => 0 ≤ base ∧ base ≤ 1 ∧ order = 0
  | .taylor span => 0 < span

instance (h : Horizon) (order : ℕ) : Decidable (h.Valid order) := by
  cases h <;> unfold Valid <;> infer_instance

theorem cutoff_nonneg {h : Horizon} {order : ℕ} (valid : h.Valid order) : 0 ≤ h.cutoff order := by
  cases h with
  | rational base => exact valid.1
  | taylor span => exact (inv_pos.mpr (taylorSum_pos (show 0 < span from valid).le order)).le

theorem deadline_le_cutoff {span : ℚ} (hs : 0 ≤ span) (order : ℕ) :
    Real.exp (-(span : ℝ)) ≤ ((Horizon.taylor span).cutoff order : ℝ) := by
  have sumPos := taylorSum_pos hs order
  apply Max.LossRelative.exp_neg_le_of_taylor_lower (by exact_mod_cast hs)
    (by exact_mod_cast (inv_pos.mpr sumPos).le)
  rw [← taylorSum_cast span order]
  change 1 ≤ (((taylorSum span order)⁻¹ : ℚ) : ℝ) * _
  exact_mod_cast (taylor_cutoff_iff hs order _).mp le_rfl

end Horizon

/-- The request fixes the row count, their order, the exact target scale and the horizon. -/
structure Request (m : ℕ) where
  degrees : Vector ℕ m
  gamma : ℚ
  horizon : Horizon

def Request.degree (request : Request m) (i : Fin m) : ℕ := request.degrees[i]

def Request.target (request : Request m) (i : Fin m) : ℚ :=
  (1 + request.gamma * request.degree i)⁻¹

/-- Matrix shapes depend on the request dimension and the submitted node count. -/
structure Submission (n m : ℕ) where
  nodes : Vector ℚ n
  anchors : Certificate n m
  taylorOrder : ℕ

def Submission.node (submission : Submission n m) (j : Fin n) : ℚ := submission.nodes[j]

/-- These caps are set by the caller. Rational arithmetic uses exact Lean rationals. -/
structure Profile extends Limits where
  maxTaylorOrder : ℕ
  maxPowerProducts : ℕ

/-- Worst-case directed multiplications for one enclosure per degree and physical node. -/
def Request.powerBudget (request : Request m) (n : ℕ) : ℕ :=
  n * ∑ i : Fin m, 2 * (request.degree i).log2

theorem Request.powerProducts_le (request : Request m) (precision : ℕ) {base : ℚ}
    (table : NodeTable n base) :
    (∑ i : Fin m, ∑ j : Fin n,
      (powerWithCount precision (table.node j) (table.node_nonneg j) (table.node_le_one j)
        (request.degree i)).2) ≤ request.powerBudget n := by
  unfold powerBudget
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ ≤ ∑ _j : Fin n, 2 * (request.degree i).log2 := Finset.sum_le_sum fun j _ => by
      rw [Nat.log2_eq_log_two]
      exact power_multiplications _ _ _ _ _
    _ = _ := by simp

theorem Request.powerBudget_le (request : Request m) {degreeBits : ℕ}
    (degreesFit : ∀ i, (request.degree i).log2 < degreeBits) :
    request.powerBudget n ≤ n * m * (2 * degreeBits) := by
  unfold powerBudget
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ _i : Fin m, 2 * degreeBits := Finset.sum_le_sum fun i _ =>
      Nat.mul_le_mul_left _ (degreesFit i).le
    _ = _ := by simp

private def strictMonoDecidable {α : Type} [Preorder α] [DecidableRel ((· < ·) : α → α → Prop)]
    {k : ℕ} (values : Fin k → α) : Decidable (StrictMono values) := by
  cases k with
  | zero => exact isTrue fun {i} _ => Fin.elim0 i
  | succ k => exact decidable_of_iff _ Fin.strictMono_iff_lt_succ.symm

def Request.Valid (request : Request m) (order : ℕ) : Prop :=
  0 < request.gamma ∧ (∀ i, 0 < request.degree i) ∧ StrictMono request.degree ∧
    request.horizon.Valid order

instance (request : Request m) (order : ℕ) : Decidable (request.Valid order) := by
  letI := strictMonoDecidable request.degree
  unfold Request.Valid
  infer_instance

def Submission.ValidNodes (submission : Submission n m) : Prop :=
  StrictMono submission.node ∧ ∀ j, 0 ≤ submission.node j ∧ submission.node j ≤ 1

instance (submission : Submission n m) : Decidable submission.ValidNodes := by
  letI := strictMonoDecidable submission.node
  unfold Submission.ValidNodes
  infer_instance

/-- Dimension, node count, precision and Taylor order are guarded before any row scans. -/
def Profile.Shape (profile : Profile) (submission : Submission n m) : Prop :=
  0 < m ∧ m ≤ profile.maxMoments ∧ m + 1 ≤ n ∧ n ≤ 2 * m ∧ n ≤ profile.maxNodes ∧
    submission.anchors.precision ≤ profile.maxPrecision ∧ submission.taylorOrder ≤ profile.maxTaylorOrder

instance (profile : Profile) (submission : Submission n m) : Decidable (profile.Shape submission) := by
  unfold Profile.Shape
  infer_instance

private def scalarFits (bits : ℕ) (value : ℚ) : Prop :=
  (max value.num.natAbs value.den).log2 < bits

private instance (bits : ℕ) (value : ℚ) : Decidable (scalarFits bits value) := by
  unfold scalarFits
  infer_instance

/-- Raw scalars are bounded before they are used to generate the target or cutoff. -/
def Profile.Inputs (profile : Profile) (request : Request m) (submission : Submission n m) : Prop :=
  (∀ i, (request.degree i).log2 < profile.maxDegreeBits) ∧
    scalarFits profile.maxInputBits request.gamma ∧ scalarFits profile.maxInputBits request.horizon.scalar ∧
    ∀ j, scalarFits profile.maxInputBits (submission.node j)

instance (profile : Profile) (request : Request m) (submission : Submission n m) :
    Decidable (profile.Inputs request submission) := by
  unfold Profile.Inputs
  infer_instance

def Request.Support (request : Request m) (submission : Submission n m) : Prop :=
  ∀ j, request.horizon.cutoff submission.taylorOrder ≤ submission.node j

private def checkedTable {submission : Submission n m} {base : ℚ}
    (nonneg : 0 ≤ base) (nodes : submission.ValidNodes)
    (support : ∀ j, base ≤ submission.node j) : NodeTable n base where
  node := submission.node
  ordered := nodes.1
  base_nonneg := nonneg
  support j := ⟨support j, (nodes.2 j).2⟩

/-- A successful replay contains evidence for the exact requested rows on the submitted nodes. -/
structure Acceptance (profile : Profile) (request : Request m) (submission : Submission n m) : Type where
  shape : profile.Shape submission
  inputBounds : profile.Inputs request submission
  powerBudget : request.powerBudget n ≤ profile.maxPowerProducts
  valid : request.Valid submission.taylorOrder
  nodes : submission.ValidNodes
  support : request.Support submission
  checked : submission.anchors.check profile.toLimits
    (checkedTable (Horizon.cutoff_nonneg valid.2.2.2) nodes support) request.degree request.target = true

def Acceptance.table {profile : Profile} {request : Request m} {submission : Submission n m}
    (accepted : Acceptance profile request submission) :
    NodeTable n (request.horizon.cutoff submission.taylorOrder) :=
  checkedTable (Horizon.cutoff_nonneg accepted.valid.2.2.2) accepted.nodes accepted.support

theorem Acceptance.operandBounds {profile : Profile} {request : Request m} {submission : Submission n m}
    (accepted : Acceptance profile request submission) :
    submission.anchors.withinLimits profile.toLimits accepted.table request.degree request.target = true :=
  ((submission.anchors.check_iff profile.toLimits accepted.table request.degree request.target).mp
    accepted.checked).1

theorem Acceptance.exactLaw {profile : Profile} {request : Request m} {submission : Submission n m}
    (accepted : Acceptance profile request submission) :
    submission.anchors.ExactLaw accepted.table request.degree request.target :=
  Certificate.check_sound accepted.checked

theorem Acceptance.powerProducts_le {profile : Profile} {request : Request m} {submission : Submission n m}
    (accepted : Acceptance profile request submission) :
    (∑ i : Fin m, ∑ j : Fin n,
      (powerWithCount submission.anchors.precision (submission.node j)
        (accepted.nodes.2 j).1 (accepted.nodes.2 j).2 (request.degree i)).2) ≤ profile.maxPowerProducts :=
  (request.powerProducts_le submission.anchors.precision accepted.table).trans accepted.powerBudget

/-- A positive law on distinct supported nodes lies strictly above every lower-endpoint power. -/
theorem Acceptance.cutoff_power_lt_target {profile : Profile} {request : Request m}
    {submission : Submission n m} (accepted : Acceptance profile request submission) (i : Fin m) :
    (request.horizon.cutoff submission.taylorOrder) ^ request.degree i < request.target i := by
  let b := request.horizon.cutoff submission.taylorOrder
  let d := request.degree i
  let w := submission.anchors.mass accepted.table request.degree request.target
  have law := accepted.exactLaw
  have enough : 1 < n := by
    obtain ⟨hm, _, hn, _⟩ := accepted.shape
    omega
  let first : Fin n := ⟨0, by omega⟩
  let second : Fin n := ⟨1, enough⟩
  have next : first < second := by change (0 : ℕ) < 1; decide
  have higher : b < submission.node second :=
    (accepted.support first).trans_lt (accepted.nodes.1 next)
  have nonneg : 0 ≤ b := accepted.table.base_nonneg
  have each (j : Fin n) : w j * b ^ d ≤ w j * (submission.node j) ^ d :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg (accepted.support j) d) (law.mass_pos j).le
  have strict : w second * b ^ d < w second * (submission.node second) ^ d :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ higher nonneg (accepted.valid.2.1 i).ne') (law.mass_pos second)
  have sum := Finset.sum_lt_sum (fun j _ => each j) ⟨second, Finset.mem_univ _, strict⟩
  rw [← Finset.sum_mul, show (∑ j, w j) = 1 from law.normalized, one_mul] at sum
  exact sum.trans_eq (law.moments i)

inductive Refusal where
  | profile
  | invalidRequest
  | invalidNodes
  | support
  | fit
deriving DecidableEq

private def require (fact : Prop) [Decidable fact] (reason : Refusal) : Except Refusal (PLift fact) :=
  if h : fact then .ok ⟨h⟩ else .error reason

/-- Replay regenerates the target and cutoff from the request before checking the fitted law. -/
def replay (profile : Profile) (request : Request m) (submission : Submission n m) :
    Except Refusal (Acceptance profile request submission) := do
  let ⟨shape⟩ ← require (profile.Shape submission) .profile
  let ⟨inputBounds⟩ ← require (profile.Inputs request submission) .profile
  let ⟨powerBudget⟩ ← require (request.powerBudget n ≤ profile.maxPowerProducts) .profile
  let ⟨valid⟩ ← require (request.Valid submission.taylorOrder) .invalidRequest
  let ⟨nodes⟩ ← require submission.ValidNodes .invalidNodes
  let cutoff := request.horizon.cutoff submission.taylorOrder
  if support : ∀ j, cutoff ≤ submission.node j then
    let table : NodeTable n cutoff := checkedTable (Horizon.cutoff_nonneg valid.2.2.2) nodes support
    let targets := Vector.ofFn request.target
    let target (i : Fin m) := targets[i.val]'i.isLt
    if checked : submission.anchors.check profile.toLimits table request.degree target = true then
      .ok ⟨shape, inputBounds, powerBudget, valid, nodes, support,
        by simpa only [target, targets, Vector.getElem_ofFn] using checked⟩
    else if submission.anchors.withinLimits profile.toLimits table request.degree target then
      .error .fit
    else .error .profile
  else .error .support

theorem replay_eq_ok {profile : Profile} {request : Request m} {submission : Submission n m}
    (accepted : Acceptance profile request submission) : replay profile request submission = .ok accepted := by
  cases accepted with
  | mk shape inputBounds powerBudget valid nodes support checked =>
    have above : ∀ j, request.horizon.cutoff submission.taylorOrder ≤ submission.node j := support
    simp [replay, require, shape, inputBounds, powerBudget, valid, nodes, above, checked, bind, Except.bind]

theorem Acceptance.exactFlow_window {profile : Profile} {request : Request m} {submission : Submission n m}
    (accepted : Acceptance profile request submission) {N : Type*} [Fintype N] [DecidableEq N]
    {L : Matrix N N ℝ} (psd : L.PosSemidef) (h H : ℝ≥0) {rate : ℝ} (ratePositive : 0 < rate)
    {span : ℚ} (horizon : request.horizon = .taylor span)
    (step : (request.gamma : ℝ) = (h : ℝ) * rate) (deadline : (span : ℝ) = (H : ℝ) * rate)
    (cover : ∀ i, psd.isHermitian.eigenvalues i = 0 ∨
      ∃ j : Fin m, psd.isHermitian.eigenvalues i = (request.degree j : ℝ) * rate) :
    Max.LossRelative.implicitEuler L h ∈ convexHull ℝ (Max.LossRelative.exactFlow L '' Set.Iic H) := by
  have validHorizon := accepted.valid.2.2.2
  rw [horizon] at validHorizon
  have nonneg : 0 ≤ span := (show 0 < span from validHorizon).le
  have lower := Horizon.deadline_le_cutoff nonneg submission.taylorOrder
  rw [deadline, ← horizon] at lower
  refine accepted.exactLaw.exactFlow_window psd h H ratePositive cover (fun j => ?_) (fun i => ?_)
  · exact lower.trans (by exact_mod_cast accepted.support j)
  · simp only [Request.target, Rat.cast_inv, Rat.cast_add, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast, step]
    rw [mul_assoc, mul_comm rate]

namespace Controls

private def refusal {α : Type} : Except Refusal α → Option Refusal
  | .ok _ => none
  | .error reason => some reason

private def oneRow : Profile := ⟨⟨2, 1, 128, 64, 63⟩, 1, 8⟩

private def supportSpan : ℚ := (2 ^ 80 + 1) / 2 ^ 80

private def supportRequest : Request 1 := ⟨#v[1], 1 / 2, .taylor supportSpan⟩

private def supportRecord : Submission 2 1 where
  nodes := #v[(2 ^ 50 + 1) / 2 ^ 51, 1]
  anchors := ⟨1, !![1, 1; 1 / 2, 1], !![2, -2; -1, 2], 1 / 8, 52⟩
  taylorOrder := 1

theorem reciprocal_support_record_accepts :
    (replay oneRow supportRequest supportRecord).toOption.isSome = true := by decide +kernel

private theorem support_product_den :
    (supportRecord.node 0 * taylorSum supportSpan 1).den = 2 ^ 131 := by decide +kernel

/-- The passing support comparison does not need a literal product with a 128-bit denominator. -/
theorem literal_support_product_does_not_fit (a b : ℤ) (positive : 0 < b) (width : b < 2 ^ 128) :
    supportRecord.node 0 * taylorSum supportSpan 1 ≠ Rat.divInt a b := by
  intro eq
  have divides := Rat.den_dvd a b
  rw [← eq, support_product_den] at divides
  have lower := Int.le_of_dvd positive divides
  norm_num at lower width
  omega

example :
    refusal (replay oneRow {supportRequest with horizon := .taylor (1 / 2)} supportRecord) = some .support ∧
    refusal (replay oneRow {supportRequest with gamma := 1} supportRecord) = some .fit ∧
    refusal (replay oneRow {supportRequest with degrees := #v[2]} supportRecord) = some .fit ∧
    refusal (replay oneRow supportRequest {supportRecord with nodes := #v[1, 1]}) = some .invalidNodes := by
  decide +kernel

example :
    refusal (replay {oneRow with maxNodes := 1} supportRequest supportRecord) = some .profile ∧
    refusal (replay {oneRow with maxMoments := 0} supportRequest supportRecord) = some .profile ∧
    refusal (replay {oneRow with maxTaylorOrder := 0} supportRequest supportRecord) = some .profile := by
  decide +kernel

private def boundaryRequest : Request 1 := ⟨#v[1], 1, .rational (1 / 2)⟩

/-- The singleton at the cutoff solves this moment, but the fitted law requires two distinct nodes. -/
theorem zero_margin_no_replay {n : ℕ} (profile : Profile) (submission : Submission n 1) :
    ¬ Nonempty (Acceptance profile boundaryRequest submission) := by
  rintro ⟨accepted⟩
  have strict := accepted.cutoff_power_lt_target 0
  change (1 / 2 : ℚ) ^ 1 < (1 + 1 * 1)⁻¹ at strict
  norm_num at strict

private def mixed : Submission 4 2 where
  nodes := #v[0, 1 / 3, 2 / 3, 1]
  anchors := {
    mix := !![1, 0, 0; 0, 0, 1 / 2; 0, 0, 1 / 2; 0, 1, 0]
    fitted := !![1, 1, 1; 0, 1, 1 / 2; 0, 1, 9 / 32]
    inverse := !![1, -(23 / 7), 16 / 7; 0, -(9 / 7), 16 / 7; 0, 32 / 7, -(32 / 7)]
    radius := 1 / 48
    precision := 12 }
  taylorOrder := 0

example :
    let profile : Profile := ⟨⟨4, 2, 12, 2, 12⟩, 0, 8⟩
    let request : Request 2 := ⟨#v[1, 2], 1, .rational 0⟩
    (replay profile request mixed).toOption.isSome = true ∧
    refusal (replay profile {request with degrees := #v[2, 1]} mixed) = some .invalidRequest ∧
    refusal (replay profile {request with degrees := #v[1, 1]} mixed) = some .invalidRequest := by
  decide +kernel

private def binaryDegreeRequest : Request 1 := ⟨#v[2 ^ 64], 1, .rational (1 / 4)⟩

private def binaryDegreeRecord : Submission 2 1 where
  nodes := #v[1 / 2, 1]
  anchors := ⟨1, !![1, 1; 0, 1], !![1, -1; 0, 1], 1 / 2 ^ 65, 72⟩
  taylorOrder := 0

example :
    let profile : Profile := ⟨⟨2, 1, 96, 65, 72⟩, 0, 256⟩
    (replay profile binaryDegreeRequest binaryDegreeRecord).toOption.isSome = true ∧
    refusal (replay {profile with maxPowerProducts := 255} binaryDegreeRequest binaryDegreeRecord) = some .profile := by
  decide +kernel

private def highOrderRequest : Request 1 := ⟨#v[1], 8885000, .taylor 16⟩

private def highOrderRecord : Submission 2 1 where
  nodes := #v[1 / 8885400, 1]
  anchors := ⟨1, !![1, 1; 3867 / 34359738368, 1],
    !![34359738368 / 34359734501, -(34359738368 / 34359734501);
      -(3867 / 34359734501), 34359738368 / 34359734501], 1 / 2 ^ 38, 52⟩
  taylorOrder := 33

theorem higher_order_record_accepts :
    (replay {oneRow with maxTaylorOrder := 33} highOrderRequest highOrderRecord).toOption.isSome = true := by
  decide +kernel

/-- The physical cutoff has strict slack at a rational base that already contains the target. -/
theorem higher_order_physical_slack :
    Real.exp (-(16 : ℝ)) < (1 / 8885400 : ℝ) ∧
      highOrderRequest.target 0 ∈ Set.Icc (1 / 8885400) 1 := by
  constructor
  · refine (Horizon.deadline_le_cutoff (span := 16) (by norm_num) 33).trans_lt ?_
    change (((taylorSum 16 33)⁻¹ : ℚ) : ℝ) < 1 / 8885400
    have h : (taylorSum 16 33)⁻¹ < (1 / 8885400 : ℚ) := by decide +kernel
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr h
  · decide +kernel

/-- Even with exact rational arithmetic, an order cap of 32 precludes this instance. -/
theorem no_replay_at_order32 {n : ℕ} (profile : Profile) (cap : profile.maxTaylorOrder ≤ 32)
    (submission : Submission n 1) : ¬ Nonempty (Acceptance profile highOrderRequest submission) := by
  rintro ⟨accepted⟩
  obtain ⟨_, _, _, _, _, _, orderBound⟩ := accepted.shape
  have order := orderBound.trans cap
  have tail := taylorSum_mono (span := 16) (by norm_num) order
  have small : taylorSum 16 32 < 8885001 := by decide +kernel
  have tooHigh : (1 / 8885001 : ℚ) < (taylorSum 16 submission.taylorOrder)⁻¹ := by
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (taylorSum_pos (span := 16) (by norm_num) _) (tail.trans_lt small)
  have needed := accepted.cutoff_power_lt_target 0
  change (taylorSum 16 submission.taylorOrder)⁻¹ ^ 1 < (1 + 8885000 * 1 : ℚ)⁻¹ at needed
  norm_num [one_div] at needed
  exact (not_lt_of_gt tooHigh) needed

end Controls

/-- info: 'Max.BackwardEulerMomentBoundedReplay.Acceptance.exactFlow_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Acceptance.exactFlow_window

/-- info: 'Max.BackwardEulerMomentBoundedReplay.Controls.no_replay_at_order32' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.no_replay_at_order32

end Max.BackwardEulerMomentBoundedReplay
