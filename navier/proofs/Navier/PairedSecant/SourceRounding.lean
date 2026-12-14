import Navier.Arithmetic.Rounding
import Navier.PairedSecant.PhaseDiscrepancy
import Navier.PairedSecant.PhaseStability
import Navier.PairedSecant.Window

/-! Bind captured register rounding and its signed phase to a frozen incoming window. -/

namespace Navier.PairedSecant.SourceRounding

open Aeneas NavierArithmeticSource
open Navier.SourceProofs.Arithmetic Navier.SourceProofs.Inventory
open PhaseDiscrepancy

noncomputable section

/-- The captured magnitude quotient supplies the residual of its exact nonnegative input ratio. -/
theorem div_round_ties_even_phase {N : Aeneas.Std.Usize} (numerator : reference.Register N)
    (denominator : reference.NonZeroRegister N) (positive : 0 < denote denominator) (quantum : ℝ) :
    let n := denote numerator
    let d := denote denominator
    let θ := quotientPhase (n / d) (n % d) d
    ∃ returned, reference.Register.div_round_ties_even numerator denominator = .ok returned ∧
      θ ∈ Set.Ico (0 : ℝ) 1 ∧
        quantum * (denote returned : ℝ) = quantum * ((n : ℝ) / d) + quantum * residual θ := by
  obtain ⟨returned, call, nearest⟩ := div_round_ties_even_exact numerator denominator positive
  have reduced := Nat.mod_lt (denote numerator) positive
  have ratio : denote numerator = denote numerator / denote denominator * denote denominator +
      denote numerator % denote denominator := by
    simpa only [Nat.mul_comm] using (Nat.div_add_mod (denote numerator) (denote denominator)).symm
  refine ⟨returned, call, quotientPhase_mem_Ico reduced, ?_⟩
  rw [residual_eq_nearestEven ratio reduced nearest]
  ring

def signedValue (sign : reference.encoding.Sign) (magnitude : ℝ) : ℝ :=
  match sign with
  | .Positive => magnitude
  | .Negative => -magnitude

def signedPhase (sign : reference.encoding.Sign) (phase : ℝ) : ℝ :=
  match sign with
  | .Positive => phase
  | .Negative => if phase = 0 then 0 else 1 - phase

private theorem signedPhase_valid (sign : reference.encoding.Sign) {phase : ℝ}
    (valid : phase ∈ Set.Ico (0 : ℝ) 1) : signedPhase sign phase ∈ Set.Ico (0 : ℝ) 1 := by
  cases sign with
  | Positive => exact valid
  | Negative =>
    unfold signedPhase
    by_cases zero : phase = 0
    · simp [zero, Set.mem_Ico]
    · obtain ⟨lower, upper⟩ := valid
      have pos := lt_of_le_of_ne lower (Ne.symm zero)
      rw [if_neg zero, Set.mem_Ico]
      exact ⟨by linarith, by linarith⟩

private theorem residual_signedPhase (sign : reference.encoding.Sign) (phase : ℝ) :
    residual (signedPhase sign phase) = signedValue sign (residual phase) := by
  cases sign with
  | Positive => rfl
  | Negative =>
    unfold signedPhase signedValue PhaseDiscrepancy.residual
    split_ifs <;> linarith

/-- Interpret the captured magnitude quotient at the supplied sign, including both ties and zero. -/
theorem div_round_ties_even_signed_phase {N : Aeneas.Std.Usize} (numerator : reference.Register N)
    (denominator : reference.NonZeroRegister N) (positive : 0 < denote denominator)
    (sign : reference.encoding.Sign) (quantum : ℝ) :
    let n := denote numerator
    let d := denote denominator
    let θ := signedPhase sign (quotientPhase (n / d) (n % d) d)
    ∃ returned, reference.Register.div_round_ties_even numerator denominator = .ok returned ∧
      θ ∈ Set.Ico (0 : ℝ) 1 ∧
        signedValue sign (quantum * (denote returned : ℝ)) =
          signedValue sign (quantum * ((n : ℝ) / d)) + quantum * residual θ := by
  obtain ⟨returned, call, valid, value⟩ := div_round_ties_even_phase numerator denominator positive quantum
  refine ⟨returned, call, signedPhase_valid sign valid, ?_⟩
  rw [residual_signedPhase, value]
  cases sign <;> simp only [signedValue]
  ring

/-- The signed period-two phase of the exact encoded register ratio. -/
def registerPhase {N : Aeneas.Std.Usize} (numerator : reference.Register N)
    (denominator : reference.NonZeroRegister N) (sign : reference.encoding.Sign) : ℝ :=
  let n := denote numerator
  let d := denote denominator
  signedPhase sign (quotientPhase (n / d) (n % d) d)

/-- The signed ratio must encode the flux on the rounded incoming stencil. A phase array
using that same ratio at the face gives the exact captured flux in the frozen window. -/
theorem div_round_ties_even_window_face {N : Aeneas.Std.Usize} {ι : Type*}
    (mesh : ι → Option (Window.InteriorFace ι)) (nonlinearity : ℝ) (rounded : ι → ℝ)
    {i : ι} {face : Window.InteriorFace ι} (interior : mesh i = some face)
    {quantum : ℝ} (quantum_pos : 0 < quantum) (numerator : reference.Register N)
    (denominator : reference.NonZeroRegister N) (positive : 0 < denote denominator)
    (sign : reference.encoding.Sign)
    (encoded : signedValue sign ((denote numerator : ℝ) / denote denominator) =
      Window.idealFluxes mesh nonlinearity rounded i / quantum) :
    let θ := registerPhase numerator denominator sign
    ∃ returned, reference.Register.div_round_ties_even numerator denominator = .ok returned ∧
      θ ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ phase : ι → ℝ, phase i = θ →
        signedValue sign (quantum * (denote returned : ℝ)) =
          Window.roundedFluxes mesh nonlinearity quantum rounded (fun j ↦ residual (phase j)) i := by
  obtain ⟨returned, call, valid, value⟩ := div_round_ties_even_signed_phase
    numerator denominator positive sign quantum
  have scale_sign (ratio : ℝ) : signedValue sign (quantum * ratio) =
      quantum * signedValue sign ratio := by
    cases sign <;> simp [signedValue]
  have flux_value : signedValue sign (quantum * ((denote numerator : ℝ) / denote denominator)) =
      Window.idealFluxes mesh nonlinearity rounded i := by
    rw [scale_sign, encoded, ← mul_div_assoc, mul_div_cancel_left₀ _ quantum_pos.ne']
  refine ⟨returned, call, valid, ?_⟩
  intro phase phase_i
  simpa only [Window.roundedFluxes, Window.onInterior, interior, Option.elim_some, phase_i,
    registerPhase, flux_value] using value

/-- The frozen window phases have the exact register phase on interior faces and zero at endpoints. -/
def windowPhase {N : Aeneas.Std.Usize} {ι : Type*} (mesh : ι → Option (Window.InteriorFace ι))
    (numerators : ι → reference.Register N) (denominators : ι → reference.NonZeroRegister N)
    (signs : ι → reference.encoding.Sign) : ι → ℝ :=
  Window.onInterior mesh fun i _ ↦ registerPhase (numerators i) (denominators i) (signs i)

/-- Assemble the shared flux array and its phases from exact encodings of the same incoming state.
Only interior faces use the register data. The flux is zero at every endpoint. -/
theorem div_round_ties_even_window {N : Aeneas.Std.Usize} {ι : Type*}
    (mesh : ι → Option (Window.InteriorFace ι)) (nonlinearity : ℝ) (rounded : ι → ℝ)
    {quantum : ℝ} (quantum_pos : 0 < quantum) (numerators : ι → reference.Register N)
    (denominators : ι → reference.NonZeroRegister N) (signs : ι → reference.encoding.Sign)
    (positive : ∀ i face, mesh i = some face → 0 < denote (denominators i))
    (encoded : ∀ i face, mesh i = some face →
      signedValue (signs i) ((denote (numerators i) : ℝ) / denote (denominators i)) =
        Window.idealFluxes mesh nonlinearity rounded i / quantum) :
    let phase := windowPhase mesh numerators denominators signs
    ∃ words : ι → reference.Register N,
      (∀ i face, mesh i = some face →
        reference.Register.div_round_ties_even (numerators i) (denominators i) = .ok (words i)) ∧
      (∀ i, phase i ∈ Set.Ico (0 : ℝ) 1) ∧
      Window.onInterior mesh (fun i _ ↦ signedValue (signs i) (quantum * (denote (words i) : ℝ))) =
        Window.roundedFluxes mesh nonlinearity quantum rounded (fun i ↦ residual (phase i)) := by
  let phase := windowPhase mesh numerators denominators signs
  have one (i : ι) : ∃ word : reference.Register N,
      (∀ face, mesh i = some face →
        reference.Register.div_round_ties_even (numerators i) (denominators i) = .ok word) ∧
      phase i ∈ Set.Ico (0 : ℝ) 1 ∧
      (mesh i).elim 0 (fun _ ↦ signedValue (signs i) (quantum * (denote word : ℝ))) =
        Window.roundedFluxes mesh nonlinearity quantum rounded (fun j ↦ residual (phase j)) i := by
    cases found : mesh i with
    | none =>
      refine ⟨numerators i, ?_, ?_, ?_⟩
      · intro _ interior
        cases interior
      · simp [phase, windowPhase, Window.onInterior, found, Set.mem_Ico]
      · simp [Window.roundedFluxes, Window.idealFluxes, Window.onInterior, found]
    | some face =>
      obtain ⟨word, call, valid, value⟩ := div_round_ties_even_window_face mesh nonlinearity
        rounded found quantum_pos (numerators i) (denominators i) (positive i face found)
        (signs i) (encoded i face found)
      have phase_i : phase i = registerPhase (numerators i) (denominators i) (signs i) := by
        simp only [phase, windowPhase, Window.onInterior, found, Option.elim_some]
      refine ⟨word, fun _ _ ↦ call, ?_, ?_⟩
      · rwa [phase_i]
      · simpa only [Option.elim_some] using value phase phase_i
  choose words calls valid values using one
  exact ⟨words, calls, valid, funext values⟩

/-- The phase residual is the frozen evolution source, with zero residual at endpoints. -/
theorem evolution_windowPhase {N : Aeneas.Std.Usize} {ι : Type*} [DecidableEq ι]
    (mesh : ι → Option (Window.InteriorFace ι)) (nonlinearity elapsed : ℝ) (rounded ideal : ι → ℝ)
    (numerators : ι → reference.Register N) (denominators : ι → reference.NonZeroRegister N)
    (signs : ι → reference.encoding.Sign) :
    let source : ι → ℝ := fun i ↦ residual (windowPhase mesh numerators denominators signs i)
    Window.evolution mesh nonlinearity elapsed rounded ideal source =
      .evolution (Window.secantMatrix mesh nonlinearity elapsed rounded ideal) elapsed source := by
  intro source
  have masked : Window.onInterior mesh (fun i _ ↦ source i) = source := by
    have zero : residual 0 = 0 := by norm_num [PhaseDiscrepancy.residual]
    funext i
    cases found : mesh i <;> simp [source, windowPhase, Window.onInterior, found, zero]
  rw [Window.evolution, masked]

/-- The flat and oscillating incoming midpoint stencils give the same nearest-even word
at this quantum, with different residuals. -/
theorem midpoint_stale_operand_residual :
    let h := PhaseStability.spacing 0
    let quantum : ℝ := 1 / 32
    let mesh : ℕ → Option (Window.InteriorFace ℕ) := fun i ↦
      if i = 4 then some ⟨PhaseStability.midpointFace 0, 3, 5⟩ else none
    let ratio (nodes : ℕ → ℝ) := Window.idealFluxes mesh (1 / 20) nodes 4 / quantum
    ratio (PhaseStability.flat h) = 4 ∧ ratio (PhaseStability.oscillating h) = 4 - 63 / 1280 ∧
      Navier.Semantics.NearestRounding.quotient 4 0 1 = 4 ∧
      Navier.Semantics.NearestRounding.quotient 3 1217 1280 = 4 ∧
      residual (quotientPhase 4 0 1) = 0 ∧ residual (quotientPhase 3 1217 1280) = 63 / 1280 := by
  dsimp only
  refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
  · norm_num [Window.idealFluxes, Window.onInterior, Window.InteriorFace.stencil, FluxSecant.flux,
      FluxSecant.numericalFlux, FluxSecant.leftDensity, FluxSecant.rightDensity, FluxSecant.shape,
      PhaseStability.midpointFace, PhaseStability.flat, PhaseStability.spacing]
  · norm_num [Window.idealFluxes, Window.onInterior, Window.InteriorFace.stencil, FluxSecant.flux,
      FluxSecant.numericalFlux, FluxSecant.leftDensity, FluxSecant.rightDensity, FluxSecant.shape,
      PhaseStability.midpointFace, PhaseStability.oscillating, PhaseStability.flat,
      PhaseStability.spacing]
  · norm_num [quotientPhase, PhaseDiscrepancy.residual]
  · norm_num [quotientPhase, PhaseDiscrepancy.residual]

end

end Navier.PairedSecant.SourceRounding

/-- info: 'Navier.PairedSecant.SourceRounding.div_round_ties_even_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.SourceRounding.div_round_ties_even_phase

/-- info: 'Navier.PairedSecant.SourceRounding.div_round_ties_even_signed_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.SourceRounding.div_round_ties_even_signed_phase

/-- info: 'Navier.PairedSecant.SourceRounding.div_round_ties_even_window_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.SourceRounding.div_round_ties_even_window_face

/-- info: 'Navier.PairedSecant.SourceRounding.div_round_ties_even_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.SourceRounding.div_round_ties_even_window

/-- info: 'Navier.PairedSecant.SourceRounding.evolution_windowPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.SourceRounding.evolution_windowPhase

/-- info: 'Navier.PairedSecant.SourceRounding.midpoint_stale_operand_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.SourceRounding.midpoint_stale_operand_residual
