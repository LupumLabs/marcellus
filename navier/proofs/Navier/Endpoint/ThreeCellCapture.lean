import Navier.Arithmetic.OwnedEndpoint
import Navier.Endpoint.Stability
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! First-cell capture on three equal periodic cells with both stored face rates one.
The endpoint audit concerns the unperturbed nominal time. A separately supplied
schedule bounds one transfer from the second cell to the first. -/

namespace Navier.Endpoint.ThreeCellCapture

open Aeneas Aeneas.Std Navier.SourceProofs

private def unitRate : NonnegativeWord :=
  ⟨4607182418800017408#u64, by norm_num [Word.Admitted, Word.exponent, Word.fraction]⟩

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
private theorem unitRate_decode : decode unitRate.val = 1 := by
  norm_num [decode, unitRate, Word.magnitude, Word.exponent, Word.fraction]

abbrev plant : Ring := ⟨3, le_rfl, by decide, unitRate, unitRate⟩

abbrev Cells := Fin 3 → ℝ

noncomputable section

def mean (x : Cells) : ℝ := (∑ i, x i) / 3

theorem generator_apply (x : Cells) (i : Fin 3) :
    plant.generator x i = (∑ j, x j) - 3 * x i := by
  rw [Ring.generator_apply]
  simp only [plant, Ring.outgoing, unitRate_decode, Rat.cast_add, Rat.cast_one, one_mul,
    Fin.sum_univ_three]
  fin_cases i
  · change x 2 + x 1 - (1 + 1) * x 0 = x 0 + x 1 + x 2 - 3 * x 0
    ring
  · change x 0 + x 2 - (1 + 1) * x 1 = x 0 + x 1 + x 2 - 3 * x 1
    ring
  · change x 1 + x 0 - (1 + 1) * x 2 = x 0 + x 1 + x 2 - 3 * x 2
    ring

private theorem cell_derivative (x : Cells) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun v => plant.endpoint v x i) ((∑ j, x j) - 3 * plant.endpoint t x i) t := by
  have h := (ContinuousLinearMap.proj i : Cells →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    (plant.endpoint_ode t x)
  change HasDerivAt (fun v => plant.endpoint v x i) (plant.generator (plant.endpoint t x) i) t at h
  rw [generator_apply] at h
  simpa only [plant.endpoint_mass t x] using h

/-- Explicit solution of the actual stored-rate three-cell endpoint. -/
theorem endpoint_formula (x : Cells) (i : Fin 3) (t : ℝ) :
    plant.endpoint t x i = mean x + (x i - mean x) * Real.exp (-3 * t) := by
  let f := fun v => (plant.endpoint v x i - mean x) * Real.exp (3 * v)
  have conserved (v : ℝ) : HasDerivAt f 0 v := by
    have ex : HasDerivAt (fun u : ℝ => Real.exp (3 * u)) (Real.exp (3 * v) * 3) v := by
      simpa using ((hasDerivAt_id v).const_mul 3).exp
    apply (((cell_derivative x i v).sub_const (mean x)).mul ex).congr_deriv
    unfold mean
    ring
  have constant := is_const_of_deriv_eq_zero (fun v => (conserved v).differentiableAt)
    (fun v => (conserved v).deriv) t 0
  simp only [f, mul_zero, Real.exp_zero, mul_one, plant.endpoint_zero] at constant
  rw [show -3 * t = -(3 * t) by ring, Real.exp_neg]
  have rearranged := (eq_div_iff (Real.exp_ne_zero (3 * t))).2 constant
  rw [div_eq_mul_inv] at rearranged
  linarith

def slope (x : Cells) : ℝ := |(∑ j, x j) - 3 * x 0|

theorem clock_bound (x : Cells) {a b t : ℝ} (ha : 0 ≤ a) (atCut : t ∈ Set.Icc a b) :
    |plant.endpoint t x 0 - plant.endpoint a x 0| ≤ slope x * (b - a) := by
  let derivAt := fun v => ((∑ j, x j) - 3 * x 0) * Real.exp (-3 * v)
  have hder (v : ℝ) : HasDerivAt (fun u => plant.endpoint u x 0) (derivAt v) v := by
    apply (cell_derivative x 0 v).congr_deriv
    rw [endpoint_formula]
    unfold derivAt mean
    ring
  have bound (v : ℝ) (hv : v ∈ Set.Ico a b) : ‖derivAt v‖ ≤ slope x := by
    change |((∑ j, x j) - 3 * x 0) * Real.exp (-3 * v)| ≤ slope x
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    apply mul_le_of_le_one_right (abs_nonneg _)
    exact Real.exp_le_one_iff.mpr (by linarith [hv.1])
  have estimate := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun v (_ : v ∈ Set.Icc a b) => (hder v).hasDerivWithinAt) bound t atCut
  exact estimate.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right atCut.2 _) (abs_nonneg _))

def transfer (p : ℝ) : Cells := ![p, -p, 0]

theorem transfer_response (p age : ℝ) :
    plant.endpoint age (transfer p) 0 = p * Real.exp (-3 * age) := by
  rw [endpoint_formula]
  simp [mean, transfer, Fin.sum_univ_three]

structure Pulse where
  time : ℝ
  amount : ℝ

/-- An absent pulse and one pulse in the closed timing and amplitude windows are permitted. -/
def Permitted (l u P : ℝ) : Option Pulse → Prop
  | none => True
  | some q => q.time ∈ Set.Icc l u ∧ q.amount ∈ Set.Icc 0 P

def contribution (t : ℝ) : Option Pulse → ℝ
  | none => 0
  | some q => if q.time ≤ t then q.amount * Real.exp (-3 * (t - q.time)) else 0

/-- An admitted transfer at capture occurs before sampling. Its source is the actual
baseline field at the event, and the same ring propagates the transferred field. -/
def capture (x : Cells) (t : ℝ) : Option Pulse → ℝ
  | none => plant.endpoint t x 0
  | some q => if q.time ≤ t then
      plant.endpoint (t - q.time) (plant.endpoint q.time x + transfer q.amount) 0
    else plant.endpoint t x 0

theorem capture_eq (x : Cells) (t : ℝ) (pulse : Option Pulse) :
    capture x t pulse = plant.endpoint t x 0 + contribution t pulse := by
  cases pulse with
  | none => simp [capture, contribution]
  | some q =>
    by_cases entered : q.time ≤ t
    · simp only [capture, contribution, if_pos entered]
      have add (age : ℝ) (y z : Cells) :
          plant.endpoint age (y + z) = plant.endpoint age y + plant.endpoint age z :=
        map_add (NormedSpace.exp (age • plant.generator)) y z
      rw [add, Pi.add_apply, transfer_response, ← plant.endpoint_add, add_sub_cancel]
    · simp [capture, contribution, entered]

theorem quarter_exponential : (2 : ℝ) ≤ Real.exp (3/4) :=
  (by norm_num : (2 : ℝ) ≤ 1 + 3/4 + (3/4)^2/2).trans
    (Real.quadratic_le_exp_of_nonneg (by norm_num))

theorem attenuation_bound (k : Nat) {age : ℝ} (complete : (k : ℝ)/4 ≤ age) :
    Real.exp (-3 * age) ≤ 1 / (2 : ℝ)^k := by
  rw [show -3 * age = -(3 * age) by ring, Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    (2 : ℝ)^k ≤ Real.exp (3/4)^k := pow_le_pow_left₀ (by norm_num) quarter_exponential _
    _ = Real.exp ((k : ℝ) * (3/4)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (3 * age) := Real.exp_le_exp.mpr (by linarith)

def halfSteps (a u : ℝ) : Nat := ⌊4 * max 0 (a - u)⌋₊

def pendingBound (a b l u P : ℝ) : ℝ :=
  if b < l then 0 else P / (2 : ℝ) ^ halfSteps a u

theorem contribution_bounds {a b l u P t : ℝ} (atCut : t ∈ Set.Icc a b) (nonneg : 0 ≤ P)
    {pulse : Option Pulse} (allowed : Permitted l u P pulse) :
    0 ≤ contribution t pulse ∧ contribution t pulse ≤ pendingBound a b l u P := by
  have margin : 0 ≤ pendingBound a b l u P := by unfold pendingBound; split <;> positivity
  cases pulse with
  | none => exact ⟨le_rfl, margin⟩
  | some q =>
    obtain ⟨⟨earliest, latest⟩, ⟨positive, bounded⟩⟩ := allowed
    by_cases entered : q.time ≤ t
    · have overlap : ¬ b < l := not_lt.mpr (earliest.trans (entered.trans atCut.2))
      have gap : max 0 (a-u) ≤ t-q.time := max_le (sub_nonneg.mpr entered)
        (sub_le_sub atCut.1 latest)
      have floor := Nat.floor_le (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (le_max_left 0 (a-u)))
      have complete : (halfSteps a u : ℝ)/4 ≤ t-q.time := by unfold halfSteps; linarith
      simp only [contribution, if_pos entered, pendingBound, if_neg overlap]
      refine ⟨mul_nonneg positive (Real.exp_nonneg _), ?_⟩
      simpa only [mul_one_div] using
        mul_le_mul bounded (attenuation_bound _ complete) (Real.exp_nonneg _) nonneg
    · simpa only [contribution, if_neg entered] using And.intro (le_rfl (a := (0 : ℝ))) margin

private theorem enclosure_of_margin {x candidate : Cells} {a b E t margin : ℝ} (ha : 0 ≤ a)
    (atCut : t ∈ Set.Icc a b) {pulse : Option Pulse} (audited : distance candidate (plant.endpoint a x) ≤ E)
    (bounded : 0 ≤ contribution t pulse ∧ contribution t pulse ≤ margin) :
    candidate 0 - E - slope x * (b-a) ≤ capture x t pulse ∧
      capture x t pulse ≤ candidate 0 + E + slope x * (b-a) + margin := by
  have cell : |candidate 0 - plant.endpoint a x 0| ≤ distance candidate (plant.endpoint a x) :=
    Finset.single_le_sum (f := fun i => |candidate i - plant.endpoint a x i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ 0)
  obtain ⟨errLo, errHi⟩ := abs_le.mp (cell.trans audited)
  obtain ⟨clockLo, clockHi⟩ := abs_le.mp (clock_bound x ha atCut)
  obtain ⟨pulseLo, pulseHi⟩ := bounded
  rw [capture_eq]
  constructor <;> linarith

/-- Continuous enclosure for the exact nominal candidate, including a possible pulse at capture. -/
theorem enclosure {x candidate : Cells} {a b l u P E t : ℝ} (ha : 0 ≤ a)
    (atCut : t ∈ Set.Icc a b) (nonneg : 0 ≤ P) {pulse : Option Pulse} (allowed : Permitted l u P pulse)
    (audited : distance candidate (plant.endpoint a x) ≤ E) :
    candidate 0 - E - slope x * (b-a) ≤ capture x t pulse ∧
      capture x t pulse ≤ candidate 0 + E + slope x * (b-a) + pendingBound a b l u P :=
  enclosure_of_margin ha atCut audited (contribution_bounds atCut nonneg allowed)

/-- One amount quantum, or one elapsed tick, is exactly 1/1024 in its respective unit. -/
def grid (n : Nat) : ℝ := n / 1024

def slopeQuanta (q : Fin 3 → Nat) : Nat := ((∑ i, (q i : ℤ)) - 3 * (q 0 : ℤ)).natAbs

def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d

theorem ceilDiv_le_iff {n d r : Nat} (hd : 0 < d) : ceilDiv n d ≤ r ↔ n ≤ d * r :=
  ceilDiv_le_iff_le_mul hd

theorem ceilDiv_upper (n d : Nat) (hd : 0 < d) : (n : ℝ) / d ≤ ceilDiv n d := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hd : 0 < (d : ℝ))).mpr
  rw [mul_comm]
  exact_mod_cast (ceilDiv_le_iff hd).mp (le_rfl (a := ceilDiv n d))

def clockQuanta (q : Fin 3 → Nat) (a b : Nat) : Nat := ceilDiv (slopeQuanta q * (b-a)) 1024

def pendingQuanta (a b l u p : Nat) : Nat :=
  if b < l then 0 else ceilDiv p (2 ^ ((a-u) / 256))

private theorem grid_le {n m : Nat} : grid n ≤ grid m ↔ n ≤ m := by
  simp only [grid, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 1024), Nat.cast_le]
private theorem grid_lt {n m : Nat} : grid n < grid m ↔ n < m := by
  simp only [grid, div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 1024), Nat.cast_lt]

private theorem grid_sub {n m : Nat} (h : m ≤ n) : grid (n-m) = grid n - grid m := by
  rw [grid, Nat.cast_sub h, sub_div]
  rfl

theorem slope_grid (q : Fin 3 → Nat) : slope (fun i => grid (q i)) = grid (slopeQuanta q) := by
  have total : (∑ i, (q i : ℝ)/1024) = (∑ i, (q i : ℝ))/1024 := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp only [slope, grid, slopeQuanta, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_sum,
    Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, total]
  rw [show (∑ i, (q i : ℝ)) / 1024 - 3 * ((q 0 : ℝ) / 1024) =
    ((∑ i, (q i : ℝ)) - 3 * (q 0 : ℝ)) / 1024 by ring, abs_div]
  norm_num

theorem slopeQuanta_eq_absDiff (q : Fin 3 → Nat) :
    slopeQuanta q = if q 1 + q 2 ≤ 2 * q 0 then 2 * q 0 - (q 1 + q 2)
      else q 1 + q 2 - 2 * q 0 := by
  simp only [slopeQuanta, Fin.sum_univ_three]
  split <;> omega

theorem clockQuanta_upper (q : Fin 3 → Nat) {a b : Nat} (order : a ≤ b) :
    slope (fun i => grid (q i)) * (grid b - grid a) ≤ grid (clockQuanta q a b) := by
  rw [slope_grid, ← grid_sub order]
  have up := ceilDiv_upper (slopeQuanta q * (b-a)) 1024 (by decide)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at up
  unfold grid clockQuanta
  calc
    _ = ((slopeQuanta q : ℝ) * ((b-a : Nat) : ℝ) / 1024) / 1024 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right up (by norm_num)

theorem clock_intermediates_u64 (q : Fin 3 → Nat) (a b e : Nat)
    (amounts : ∀ i, q i ≤ 65535) (ticks : b ≤ 4294967295) (error : e ≤ 65535) :
    slopeQuanta q * (b-a) < 2^64 ∧ clockQuanta q a b + e < 2^64 := by
  have signed : slopeQuanta q ≤ 131070 := by
    rw [slopeQuanta_eq_absDiff]
    have h0 := amounts 0
    have h1 := amounts 1
    have h2 := amounts 2
    split <;> omega
  have product := Nat.mul_le_mul signed ((Nat.sub_le b a).trans ticks)
  have rounded : clockQuanta q a b ≤ 131070 * 4294967295 := by
    apply (ceilDiv_le_iff (by decide : 0 < 1024)).mpr
    omega
  constructor <;> omega

theorem halfSteps_grid (a u : Nat) : halfSteps (grid a) (grid u) = (a-u) / 256 := by
  by_cases order : u ≤ a
  · rw [halfSteps, max_eq_right (sub_nonneg.mpr (grid_le.mpr order)), ← grid_sub order]
    rw [show 4 * grid (a-u) = ((a-u : Nat) : ℝ) / 256 by unfold grid; ring]
    exact Nat.floor_div_eq_div (K := ℝ) (a-u) 256
  · have rev := le_of_not_ge order
    simp [halfSteps, max_eq_left (sub_nonpos.mpr (grid_le.mpr rev)), Nat.sub_eq_zero_of_le rev]

theorem pendingQuanta_upper (a b l u p : Nat) :
    pendingBound (grid a) (grid b) (grid l) (grid u) (grid p) ≤ grid (pendingQuanta a b l u p) := by
  simp only [pendingBound, pendingQuanta, grid_lt, halfSteps_grid]
  split
  · simp [grid]
  · let k := (a-u) / 256
    have up := ceilDiv_upper p (2^k) (by positivity)
    simp only [Nat.cast_pow, Nat.cast_ofNat] at up
    change ((p : ℝ) / 1024) / (2 : ℝ)^k ≤ (ceilDiv p (2^k) : ℝ) / 1024
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right up (by norm_num)

inductive Pending where
  | none
  | possible (earliest latest maximum : Nat)

def Pending.upper (a b : Nat) : Pending → Nat
  | .none => 0
  | .possible l u p => pendingQuanta a b l u p

/-- A no-touch qualification allows a future pulse strictly after this capture. -/
def Pending.admits (t : ℝ) (pending : Pending) (pulse : Option Pulse) : Prop :=
  match pending with
  | .none => match pulse with
    | Option.none => True
    | some q => t < q.time
  | .possible l u p => Permitted (grid l) (grid u) (grid p) pulse

theorem Pending.bounds (pending : Pending) {a b : Nat} {t : ℝ} (atCut : t ∈ Set.Icc (grid a) (grid b))
    {pulse : Option Pulse} (allowed : pending.admits t pulse) :
    0 ≤ contribution t pulse ∧ contribution t pulse ≤ grid (pending.upper a b) := by
  cases pending with
  | none =>
    cases pulse with
    | none => simp [contribution, Pending.upper, grid]
    | some q =>
      change t < q.time at allowed
      simp [contribution, not_le.mpr allowed, Pending.upper, grid]
  | possible l u p =>
    change Permitted (grid l) (grid u) (grid p) pulse at allowed
    obtain ⟨lo, hi⟩ := contribution_bounds atCut (by unfold grid; positivity) allowed
    exact ⟨lo, hi.trans (pendingQuanta_upper a b l u p)⟩

/-- Tighten both integer endpoints before comparing the decoded candidate. Checked word
overflow, subtraction underflow and reversed intervals each refuse the nominal band. -/
def nominalBand (low high error clock pending : Nat) : Option (Nat × Nat) :=
  let symmetric := error + clock
  let lower := low + symmetric
  let margin := symmetric + pending
  if lower ≤ 65535 ∧ margin ≤ high ∧ lower ≤ high - margin then some (lower, high-margin) else none

/-- The candidate can be any decoded finite amount, including values between grid points. -/
def accepts (first : ℝ) : Option (Nat × Nat) → Prop
  | none => False
  | some (lower, upper) => first ∈ Set.Icc (grid lower) (grid upper)

private theorem nominalBand_bounds {c : ℝ} {lo hi e clock pending : Nat}
    (passed : accepts c (nominalBand lo hi e clock pending)) :
    grid lo + grid e + grid clock ≤ c ∧ c + grid e + grid clock + grid pending ≤ grid hi := by
  dsimp only [nominalBand] at passed
  split at passed
  · rename_i h
    change grid (lo + (e + clock)) ≤ c ∧ c ≤ grid (hi - (e + clock + pending)) at passed
    have add (j k : Nat) : grid (j+k) = grid j + grid k := by simp [grid, add_div]
    rw [grid_sub h.2.1] at passed
    simp only [add] at passed
    exact ⟨by linarith [passed.1], by linarith [passed.2]⟩
  · exact False.elim passed

theorem accepts_sound (q : Fin 3 → Nat) (candidate : Cells) (E a b low high : Nat) (pending : Pending)
    {t : ℝ} (atCut : t ∈ Set.Icc (grid a) (grid b)) {pulse : Option Pulse}
    (allowed : pending.admits t pulse)
    (audited : distance candidate (plant.endpoint (grid a) (fun i => grid (q i))) ≤ grid E)
    (passed : accepts (candidate 0) (nominalBand low high E (clockQuanta q a b) (pending.upper a b))) :
    capture (fun i => grid (q i)) t pulse ∈ Set.Icc (grid low) (grid high) := by
  have order := grid_le.mp (atCut.1.trans atCut.2)
  obtain ⟨lo, hi⟩ := enclosure_of_margin (by unfold grid; positivity) atCut audited
    (pending.bounds atCut allowed)
  have clock := clockQuanta_upper q order
  obtain ⟨left, right⟩ := nominalBand_bounds passed
  exact ⟨by linarith, by linarith⟩

section Native

open Aeneas.Std.Result NavierArithmeticSource Navier.SourceProofs.Arithmetic
open reference.transport.periodic reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit reference.transport.periodic.audit.endpoint

private theorem ring_eq {r : Ring} (size : r.cells = 3)
    (right : r.right.val = unitRate.val) (left : r.left.val = unitRate.val) : r = plant := by
  rcases r with ⟨n, minimum, maximum, ratesR, ratesL⟩
  change n = 3 at size
  subst n
  exact congrArg₂ (fun rr ll => Ring.mk 3 minimum maximum rr ll) (Subtype.ext right) (Subtype.ext left)

private theorem transport_audit {r : Ring} (same : r = plant) (candidate source : Slice Std.U64) (a E : ℝ)
    (audited : distance (RhsAudit.storedField candidate r.cells)
      (r.endpoint a (RhsAudit.storedField source r.cells)) ≤ E) :
    distance (RhsAudit.storedField candidate 3) (plant.endpoint a (RhsAudit.storedField source 3)) ≤ E := by
  subst r
  exact audited

/-- Consume a certified word-level Navier endpoint result. The caller supplies the
source and exact decoded candidate, elapsed ticks and submitted absolute limit. -/
theorem nominal_of_within (model : Periodic) (valid : PeriodicAdmission.ValidInput model)
    (candidate : Slice Std.U64) (word limitWord : Std.U64) (duration : reference.duration.Duration)
    (limit : EndpointLimit) (budget next : reference.rhs.AuditBudget) (work remain : EndpointBudget)
    (report : EndpointReport) (a E : Nat)
    (admittedTime : reference.duration.Duration.from_bits word = ok (.Ok duration))
    (admittedLimit : EndpointLimit.from_bits limitWord = ok (.Ok limit))
    (returned : model.assess_endpoint candidate duration limit budget work = ok (.Ok report, next, remain))
    (within : report.conclusion = .WithinLimit)
    (size : model.source.val.length = 3) (right : model.right_rate.bits = 4607182418800017408#u64)
    (left : model.left_rate.bits = 4607182418800017408#u64)
    (timeGrid : (Word.magnitude word : ℝ) / 2^1074 = grid a)
    (limitGrid : (Word.magnitude limitWord : ℝ) / 2^1074 ≤ grid E) :
    distance (RhsAudit.storedField candidate 3)
      (plant.endpoint (grid a) (RhsAudit.storedField (PeriodicCapture.bits model.source) 3)) ≤ grid E := by
  obtain ⟨rounded, admitted, _, _, time, limitBits, _, _, _, bound⟩ :=
    OwnedEndpoint.successful_error model valid candidate word duration limitWord limit budget next work remain
      report admittedTime admittedLimit returned within
  let r := RhsAudit.inputRing (PeriodicAudit.inputWords model rounded.values) admitted
  have same : r = plant := ring_eq (by simpa [r, RhsAudit.inputRing, PeriodicAudit.inputWords,
    PeriodicCapture.bits] using size) right left
  have native := transport_audit same candidate (PeriodicCapture.bits model.source) _ _ bound
  rw [AffineTime.elapsed, time, timeGrid, EndpointLimits.realLimit, limitBits] at native
  exact native.trans limitGrid

end Native

/-- A positive pulse too small to fill one dyadic divisor still costs one amount quantum.
The result permits bounded implementations to stop increasing an already large divisor. -/
theorem ceilDiv_eq_one {n d : Nat} (positive : 0 < n) (within : n ≤ d) : ceilDiv n d = 1 := by
  have hd := positive.trans_le within
  have upper := (ceilDiv_le_iff (n := n) (r := 1) hd).mpr (by simpa using within)
  have lower : ¬ ceilDiv n d ≤ 0 := by
    rw [ceilDiv_le_iff hd, Nat.mul_zero]
    omega
  omega

/-- Exact meaning of the adapter's checked u16 shift, including oversize shifts and zero. -/
theorem ceilDiv_checked_shift (p k : Nat) (word : p < 2^16) :
    ceilDiv p (2^k) = if p = 0 then 0 else (if k < 16 then (p-1) >>> k else 0) + 1 := by
  have hd : 0 < 2^k := by positivity
  cases p with
  | zero =>
    simp only [if_true]
    exact Nat.eq_zero_of_le_zero ((ceilDiv_le_iff hd).mpr (by simp))
  | succ n =>
    simp only [Nat.succ_ne_zero, if_false, Nat.add_one_sub_one]
    by_cases small : k < 16
    · rw [if_pos small, Nat.shiftRight_eq_div_pow, ceilDiv,
        show n+1+2^k-1 = n+2^k by omega, Nat.add_div_right n hd]
    · rw [if_neg small, ceilDiv_eq_one (Nat.succ_pos n) (word.le.trans
        (pow_le_pow_right₀ (by decide : 1 ≤ (2:Nat)) (by omega : 16 ≤ k)))]

/-- The latest touch can coincide with earliest capture. The full amplitude is attainable. -/
theorem coincident_boundary (a b l p : Nat) (ordered : l ≤ a) (window : a ≤ b) :
    pendingQuanta a b l a p = p ∧ grid a ∈ Set.Icc (grid a) (grid b) ∧
    Permitted (grid l) (grid a) (grid p) (some ⟨grid a, grid p⟩) ∧
    contribution (grid a) (some ⟨grid a, grid p⟩) = grid p := by
  refine ⟨by simp [pendingQuanta, not_lt_of_ge (ordered.trans window), ceilDiv],
    ⟨le_rfl, grid_le.mpr window⟩, ⟨⟨grid_le.mpr ordered, le_rfl⟩, ⟨?_, le_rfl⟩⟩, by simp [contribution]⟩
  unfold grid
  positivity

theorem strictly_later_window {a b l u p : Nat} (later : b < l) {t : ℝ}
    (atCut : t ∈ Set.Icc (grid a) (grid b)) {pulse : Option Pulse}
    (allowed : Permitted (grid l) (grid u) (grid p) pulse) :
    pendingQuanta a b l u p = 0 ∧ contribution t pulse = 0 := by
  have bounded := contribution_bounds atCut (by unfold grid; positivity) allowed
  rw [pendingBound, if_pos (grid_lt.mpr later)] at bounded
  exact ⟨by simp [pendingQuanta, later], bounded.2.antisymm bounded.1⟩

theorem upper_equality_refuses_error {lo hi c e clock pending : Nat}
    (edge : c + clock + pending = hi) (positive : 0 < e) :
    ¬ accepts (grid c) (nominalBand lo hi e clock pending) := by
  intro passed
  have upper := (nominalBand_bounds passed).2
  have rounded : 0 < grid e := by unfold grid; positivity
  rw [← edge] at upper
  simp only [grid, Nat.cast_add, add_div] at upper rounded
  linarith

/-- At one quantum past upper-bound equality, the same inclusive band refuses admission. -/
theorem boundary_error_example :
    let pending := pendingQuanta 512 512 0 0 1024
    accepts 1 (nominalBand 768 1280 0 0 pending) ∧ ¬ accepts 1 (nominalBand 768 1280 1 0 pending) := by
  change (grid 768 ≤ 1 ∧ 1 ≤ grid 1024) ∧ ¬ (grid 769 ≤ 1 ∧ 1 ≤ grid 1023)
  norm_num [grid]

theorem off_grid_upper_refused {extra : ℝ} (positive : 0 < extra) :
    ¬ accepts (1 + extra) (nominalBand 768 1280 0 0 (pendingQuanta 512 512 0 0 1024)) := by
  change ¬ (grid 768 ≤ 1 + extra ∧ 1 + extra ≤ grid 1024)
  rintro ⟨_, upper⟩
  norm_num [grid] at upper
  linarith

end
end Navier.Endpoint.ThreeCellCapture

/-- info: 'Navier.Endpoint.ThreeCellCapture.endpoint_formula' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.ThreeCellCapture.endpoint_formula

/-- info: 'Navier.Endpoint.ThreeCellCapture.clock_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.ThreeCellCapture.clock_bound

/-- info: 'Navier.Endpoint.ThreeCellCapture.capture_eq' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.ThreeCellCapture.capture_eq

/-- info: 'Navier.Endpoint.ThreeCellCapture.quarter_exponential' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.ThreeCellCapture.quarter_exponential

/-- info: 'Navier.Endpoint.ThreeCellCapture.halfSteps_grid' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.ThreeCellCapture.halfSteps_grid

/-- info: 'Navier.Endpoint.ThreeCellCapture.slopeQuanta_eq_absDiff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.ThreeCellCapture.slopeQuanta_eq_absDiff

/-- info: 'Navier.Endpoint.ThreeCellCapture.clock_intermediates_u64' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.ThreeCellCapture.clock_intermediates_u64

/-- info: 'Navier.Endpoint.ThreeCellCapture.ceilDiv_checked_shift' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.ThreeCellCapture.ceilDiv_checked_shift

/-- info: 'Navier.Endpoint.ThreeCellCapture.accepts_sound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.ThreeCellCapture.accepts_sound

/-- info: 'Navier.Endpoint.ThreeCellCapture.nominal_of_within' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.ThreeCellCapture.nominal_of_within

/-- info: 'Navier.Endpoint.ThreeCellCapture.coincident_boundary' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.ThreeCellCapture.coincident_boundary

/-- info: 'Navier.Endpoint.ThreeCellCapture.strictly_later_window' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.ThreeCellCapture.strictly_later_window

/-- info: 'Navier.Endpoint.ThreeCellCapture.boundary_error_example' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.ThreeCellCapture.boundary_error_example

/-- info: 'Navier.Endpoint.ThreeCellCapture.off_grid_upper_refused' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.ThreeCellCapture.off_grid_upper_refused
