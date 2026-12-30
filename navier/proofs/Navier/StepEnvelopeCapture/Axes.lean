import Navier.StepEnvelopeCapture.Policy
import Navier.StepLimit.Forms

/-! Per-axis bounds for transport and both diffusion operators. The
rounded stencil inputs need no relative-error bound. -/

namespace Navier.StepEnvelopeCapture

open Aeneas Aeneas.Std Result WP NavierStepEnvelopeCapture
open Navier.StepReciprocalCapture Navier.StepLimit Navier.StaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 4096
noncomputable section

/-- A nonnegative measurement and the word or directed result supplied to the policy. -/
structure Magnitude where
  stored : Amount
  value : ℝ
  nonneg : 0 ≤ value
  covers : Covers stored value

theorem magnitude (w : U64) (live : w.val < infinity) :
    ∃ m : Magnitude, decode w = ok m.stored ∧ m.value = seconds w := by
  by_cases empty : w.val = 0
  · obtain ⟨p, run, _⟩ := spec_imp_exists (StepSignificandCapture.decode_spec w live)
    have eq : w = 0#u64 := by scalar_tac
    refine ⟨⟨.zero, 0, le_rfl, le_rfl⟩, ?_, ?_⟩
    · simp only [decode, run, bind_tc_ok, if_pos empty]
    · rw [eq, seconds, show Navier.SourceProofs.Word.magnitude 0#u64 = 0 by decide]
      simp
  obtain ⟨a, run, v⟩ := positive w empty live
  exact ⟨⟨.finite a, a.value, a.pos.le, le_rfl⟩, run, v⟩

structure Axis where
  spacing : Positive
  /-- Absent if the reciprocal overflows. -/
  inverse : Option Positive

def Axis.gradient (a : Axis) : ℝ := (a.inverse.map Positive.value).getD 0

theorem Axis.gradient_nonneg (a : Axis) : 0 ≤ a.gradient := by
  unfold gradient
  cases a.inverse with
  | none => exact le_rfl
  | some g => exact g.pos.le

def Axis.transport (a : Axis) (u : ℝ) : ℝ :=
  max (u / a.spacing.value) (a.gradient * u)

def Axis.coefficient (a : Axis) (k rounded : ℝ) : ℝ :=
  max (k / a.spacing.value / a.spacing.value) rounded

theorem advection_spec (h : Hints) (a : Axis) (u : Magnitude)
    {s : Amount} {x : ℝ} (hx : 0 ≤ x) (hs : Covers s x) :
    envelope.advection (arithmetic h) s u.stored (.finite a.spacing)
      (a.inverse.map Amount.finite) ⦃ b => Covers b (x + a.transport u.value) ⦄ := by
  obtain ⟨q, run, exactRate⟩ := spec_imp_exists
    (div_spec a.spacing u.nonneg u.covers le_rfl)
  have q0 := div_nonneg u.nonneg a.spacing.pos.le
  cases inv : a.inverse with
  | none =>
    have zero : a.gradient = 0 := by simp [Axis.gradient, inv]
    simp only [envelope.advection, arithmetic, run, bind_tc_ok, Option.map_none,
      Axis.transport, zero, zero_mul, max_eq_left q0]
    exact add_spec hx q0 hs exactRate
  | some g =>
    obtain ⟨p, productRun, stencil⟩ := spec_imp_exists
      (mul_spec g g.pos.le u.nonneg le_rfl u.covers)
    obtain ⟨m, choose, term⟩ := spec_imp_exists
      (max_spec q0 (mul_nonneg g.pos.le u.nonneg) exactRate stencil)
    have grad : a.gradient = g.value := by simp [Axis.gradient, inv]
    simp only [envelope.advection, arithmetic, run, bind_tc_ok, Option.map_some, productRun,
      choose, Axis.transport, grad]
    exact add_spec hx (q0.trans (le_max_left _ _)) hs term

theorem diffusion_spec (h : Hints) (a : Axis) (k rounded : Magnitude)
    {s : Amount} {x : ℝ} (hx : 0 ≤ x) (hs : Covers s x) :
    envelope.diffusion (arithmetic h) s k.stored (.finite a.spacing) rounded.stored
      ⦃ b => Covers b (x + a.coefficient k.value rounded.value) ⦄ := by
  have pos := a.spacing.pos.le
  obtain ⟨p, first, once⟩ := spec_imp_exists (div_spec a.spacing k.nonneg k.covers le_rfl)
  have p0 := div_nonneg k.nonneg pos
  obtain ⟨q, second, twice⟩ := spec_imp_exists (div_spec a.spacing p0 once le_rfl)
  have q0 := div_nonneg p0 pos
  obtain ⟨m, choose, term⟩ := spec_imp_exists (max_spec q0 rounded.nonneg twice rounded.covers)
  simp only [envelope.diffusion, arithmetic, first, second, choose, bind_tc_ok]
  exact add_spec hx (q0.trans (le_max_left _ _)) hs term


/-- Fold in axis order. With the identity representation this counts
sums. With the square root it counts sums of squares via hypot. -/
theorem accumulate {ι : Type} (repr : ℝ → ℝ) (update : Amount → ι → Result Amount)
    (f : ι → ℝ) (nonneg : ∀ i, 0 ≤ f i)
    (next : ∀ i s x, 0 ≤ x → Covers s (repr x) →
      update s i ⦃ t => Covers t (repr (x + f i)) ⦄)
    (l : List ι) {s : Amount} {x : ℝ} (hx : 0 ≤ x) (hs : Covers s (repr x)) :
    l.foldlM update s ⦃ t => Covers t (repr (x + (l.map f).sum)) ⦄ := by
  induction l generalizing s x with
  | nil =>
    simp only [List.map_nil, List.sum_nil, add_zero]
    change ok s ⦃ t => Covers t (repr x) ⦄
    rw [spec_ok]
    exact hs
  | cons i l ih =>
    obtain ⟨t, run, le⟩ := spec_imp_exists (next i s x hx hs)
    simp only [List.foldlM_cons, run, bind_tc_ok, List.map_cons, List.sum_cons, ← add_assoc]
    exact ih (add_nonneg hx (nonneg i)) le

variable {n : ℕ}

theorem axes_sum (repr : ℝ → ℝ) (zero : repr 0 = 0) (update : Amount → Fin n → Result Amount)
    (f : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ f i)
    (next : ∀ i s x, 0 ≤ x → Covers s (repr x) →
      update s i ⦃ t => Covers t (repr (x + f i)) ⦄) :
    (List.finRange n).foldlM update .zero ⦃ t => Covers t (repr (∑ i, f i)) ⦄ := by
  have start : Covers .zero (repr 0) := by rw [zero]; exact le_rfl
  have all := accumulate repr update f nonneg next (List.finRange n) le_rfl start
  rw [zero_add, ← List.sum_toFinset f (List.nodup_finRange n), List.toFinset_finRange] at all
  exact all

def advect (h : Hints) (a : Fin n → Axis) (u : Fin n → Magnitude) : Result Amount :=
  (List.finRange n).foldlM (fun sum i => envelope.advection (arithmetic h) sum (u i).stored
    (.finite (a i).spacing) ((a i).inverse.map Amount.finite)) .zero

def transportRate (a : Fin n → Axis) (u : Fin n → Magnitude) : ℝ :=
  ∑ i, (a i).transport (u i).value

theorem advect_spec (h : Hints) (a : Fin n → Axis) (u : Fin n → Magnitude) :
    advect h a u ⦃ b => Covers b (transportRate a u) ⦄ := by
  unfold advect transportRate
  refine axes_sum id rfl _ (fun i => (a i).transport (u i).value) ?_
    (fun i _ _ => advection_spec h (a i) (u i))
  exact fun i => (div_nonneg (u i).nonneg (a i).spacing.pos.le).trans (le_max_left _ _)

def diffuse (h : Hints) (a : Fin n → Axis) (k : Magnitude) (r : Fin n → Magnitude) :
    Result Amount := do
  let v ← (List.finRange n).foldlM (fun sum i => envelope.diffusion (arithmetic h) sum
    k.stored (.finite (a i).spacing) (r i).stored) Amount.zero
  let four ← decode 4616189618054758400#u64
  product four v

def diffusionRate (a : Fin n → Axis) (k : Magnitude) (r : Fin n → Magnitude) : ℝ :=
  4 * ∑ i, (a i).coefficient k.value (r i).value

theorem diffuse_spec (h : Hints) (a : Fin n → Axis) (k : Magnitude) (r : Fin n → Magnitude) :
    diffuse h a k r ⦃ b => Covers b (diffusionRate a k r) ⦄ := by
  let f := fun i => (a i).coefficient k.value (r i).value
  have nonneg : ∀ i, 0 ≤ f i := fun i => (r i).nonneg.trans (le_max_right _ _)
  obtain ⟨v, run, le⟩ := spec_imp_exists (axes_sum id rfl (fun sum i =>
    envelope.diffusion (arithmetic h) sum k.stored (.finite (a i).spacing) (r i).stored)
    f nonneg (fun i _ _ => diffusion_spec h (a i) k (r i)))
  obtain ⟨four, load, value⟩ := positive 4616189618054758400#u64 (by decide) (by decide)
  have eq : four.value = 4 := by
    rw [value, seconds, show Navier.SourceProofs.Word.magnitude 4616189618054758400#u64 =
      4 * 2 ^ 1074 by decide]
    norm_num
  simp only [diffuse, run, load, bind_tc_ok]
  exact mul_spec four (by norm_num : (0:ℝ) ≤ 4) (Finset.sum_nonneg fun i _ => nonneg i) eq.ge le


/-- Match the reciprocal mesh of the frozen-mode proof. The second
bound also covers the finite rounded gradient in each stencil. -/
theorem transport_bounds {C : Type} (m : Mesh (Fin n) C) (a : Fin n → Axis)
    (u : Fin n → Magnitude) (spacing : ∀ i, m.g i = 1 / (a i).spacing.value) :
    advective m (fun i => (u i).value) ≤ transportRate a u ∧
      ∑ i, (a i).gradient * (u i).value ≤ transportRate a u := by
  constructor
  · apply Finset.sum_le_sum
    intro i _
    rw [spacing, abs_of_pos (one_div_pos.mpr (a i).spacing.pos), one_div, inv_mul_eq_div]
    exact le_max_left _ _
  · exact Finset.sum_le_sum fun i _ => le_max_right _ _

theorem diffusion_bounds {C : Type} (m : Mesh (Fin n) C) (a : Fin n → Axis)
    (k : Magnitude) (r : Fin n → Magnitude) (spacing : ∀ i, m.g i = 1 / (a i).spacing.value) :
    viscous m k.value ≤ diffusionRate a k r ∧ 4 * ∑ i, (r i).value ≤ diffusionRate a k r := by
  unfold diffusionRate
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [spacing, show k.value * (1 / (a i).spacing.value)^2 =
      k.value / (a i).spacing.value / (a i).spacing.value by ring]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => le_max_right _ _) (by norm_num)

end
/-- info: 'Navier.StepEnvelopeCapture.advect_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms advect_spec

/-- info: 'Navier.StepEnvelopeCapture.diffuse_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diffuse_spec

/-- info: 'Navier.StepEnvelopeCapture.transport_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transport_bounds

/-- info: 'Navier.StepEnvelopeCapture.diffusion_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diffusion_bounds

end Navier.StepEnvelopeCapture
