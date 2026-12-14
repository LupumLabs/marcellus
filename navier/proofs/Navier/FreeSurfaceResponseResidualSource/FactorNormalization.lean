import Navier.FreeSurfaceResponseResidualSource.FactorAssembly
import Navier.FreeSurfaceResponse.ResidualScaling

/-! Rational views of the actual integer-cleared factor and denominator calls.
The scalar slots are the stored source inputs; their original physical-word
contact is separate. No parameter replacement or arithmetic-fit premise is used. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Arithmetic (denote)

namespace Navier.FreeSurfaceResponseResidualSource.FactorNormalization

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open free_surface.response.residual
open Navier.FreeSurfaceResponse
abbrev Inputs := assembly.Inputs
abbrev Factors := assembly.Factors

def scalar (inputs : Inputs) (index : Fin 8) : ℚ := FactorAssembly.inputValue inputs index

abbrev H (inputs : Inputs) : ℚ := scalar inputs 0
abbrev R (inputs : Inputs) : ℚ := scalar inputs 1
abbrev U (inputs : Inputs) : ℚ := scalar inputs 2
abbrev G (inputs : Inputs) : ℚ := scalar inputs 3
abbrev C (inputs : Inputs) : ℚ := scalar inputs 4
abbrev Z (inputs : Inputs) : ℚ := scalar inputs 5
abbrev D (inputs : Inputs) : ℚ := scalar inputs 6
abbrev S (inputs : Inputs) : ℚ := scalar inputs 7

abbrev L : ℚ := ResidualScaling.basisScale
abbrev P : ℚ := ResidualScaling.primitiveScale
abbrev M : ℚ := ResidualScaling.momentScale

def modeValue (mode : U64) : ℚ := mode.val

theorem scalar_nonnegative (inputs : Inputs) (index : Fin 8) : 0 ≤ scalar inputs index := by
  unfold scalar
  positivity

theorem catalogue_division (mode : U64) (allowed : mode.val = 1 ∨ mode.val = 4 ∨ mode.val = 5) :
    ((20 / mode.val : Nat) : ℚ) = 20 / modeValue mode := by
  rcases allowed with value | value | value <;> norm_num [modeValue, value]

theorem catalogue_nonzero (mode : U64) (allowed : mode.val = 1 ∨ mode.val = 4 ∨ mode.val = 5) :
    modeValue mode ≠ 0 := by
  rcases allowed with value | value | value <;> norm_num [modeValue, value]

def poloidalMonomial (inputs : Inputs) (mode : U64) (index : Fin 7) : ℚ :=
  match index.val with
  | 0 => modeValue mode*H inputs^4*R inputs*Z inputs^2*S inputs^3
  | 1 => P*H inputs^2*R inputs*S inputs^7
  | 2 => 4*modeValue mode*P*H inputs^2*U inputs*Z inputs^2*D inputs*S inputs^4
  | 3 => P^2*U inputs*D inputs*S inputs^4
  | 4 => modeValue mode*H inputs^2*U inputs*Z inputs^2*D inputs
  | 5 => modeValue mode*P^2*H inputs^3*Z inputs^2*D inputs*S inputs
  | _ => P^2*H inputs^2*Z inputs*D inputs*S inputs^6

def transverseMonomial (inputs : Inputs) (mode : U64) (index : Fin 4) : ℚ :=
  match index.val with
  | 0 => modeValue mode*H inputs^2*R inputs*Z inputs^2*S inputs^3
  | 1 => modeValue mode*P*U inputs*Z inputs^2*D inputs*S inputs^4
  | 2 => modeValue mode^2*H inputs^2*U inputs*Z inputs^4*D inputs
  | _ => P*H inputs*Z inputs*D inputs*S inputs^5

theorem poloidal_monomial (inputs : Inputs) (mode : U64) (index : Fin 7) :
    (FactorAssembly.poloidalValue inputs mode index : ℚ) = poloidalMonomial inputs mode index := by
  fin_cases index <;> norm_num [FactorAssembly.poloidalValue, poloidalMonomial,
    scalar, H, R, U, G, C, Z, D, S, modeValue, P, ResidualScaling.primitiveScale]

theorem transverse_monomial (inputs : Inputs) (mode : U64) (index : Fin 4) :
    (FactorAssembly.transverseValue inputs mode index : ℚ) = transverseMonomial inputs mode index := by
  fin_cases index <;> norm_num [FactorAssembly.transverseValue, transverseMonomial,
    scalar, H, R, U, G, C, Z, D, S, modeValue, P, ResidualScaling.primitiveScale]

structure RationalFactors (inputs : Inputs) (mode : U64) (factors : Factors) : Prop where
  catalogue : mode.val = 1 ∨ mode.val = 4 ∨ mode.val = 5
  p : ∀ index, (denote (FactorAssembly.poloidalRegister factors index) : ℚ) =
    poloidalMonomial inputs mode index
  t : ∀ index, (denote (FactorAssembly.transverseRegister factors index) : ℚ) =
    transverseMonomial inputs mode index
  s4 : (denote factors.s4 : ℚ) = S inputs^4
  a : (denote factors.a : ℚ) = modeValue mode*H inputs^2*Z inputs^2
  k : (denote factors.k : ℚ) = R inputs*G inputs*S inputs+C inputs*modeValue mode*Z inputs^2
  s3 : (denote factors.s3 : ℚ) = S inputs^3
  charge_p : (denote factors.charge_p : ℚ) =
    (20/modeValue mode)*(4*S inputs^4+modeValue mode*Z inputs^2*H inputs^2)
  charge_t : (denote factors.charge_t : ℚ) =
    (20/modeValue mode)*2*H inputs^2*S inputs^6*P^2
  charge_k : (denote factors.charge_k : ℚ) =
    40*U inputs*Z inputs^2*H inputs^3*S inputs^13*P^4*
      (R inputs*G inputs*S inputs+C inputs*modeValue mode*Z inputs^2)

/-- Every field is a rational view of the accepted actual factor meaning. -/
theorem factors_meaning (inputs : Inputs) (mode : U64) (factors : Factors)
    (actual : FactorAssembly.FactorsMeaning inputs mode factors) : RationalFactors inputs mode factors := by
  refine ⟨actual.mode, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro index
    exact (congrArg (fun value : Nat => (value : ℚ)) (actual.p index)).trans (poloidal_monomial inputs mode index)
  · intro index
    exact (congrArg (fun value : Nat => (value : ℚ)) (actual.t index)).trans (transverse_monomial inputs mode index)
  · simpa only [S, scalar, Nat.cast_pow] using congrArg (fun value : Nat => (value : ℚ)) actual.s4
  · simpa only [H, Z, scalar, modeValue, Nat.cast_mul, Nat.cast_pow] using
      congrArg (fun value : Nat => (value : ℚ)) actual.a
  · simpa only [R, G, S, C, Z, scalar, modeValue, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using
      congrArg (fun value : Nat => (value : ℚ)) actual.k
  · simpa only [S, scalar, Nat.cast_pow] using congrArg (fun value : Nat => (value : ℚ)) actual.s3
  · have equation := congrArg (fun value : Nat => (value : ℚ)) actual.charge_p
    push_cast at equation
    rw [catalogue_division mode actual.mode] at equation
    rw [equation]
    dsimp [scalar, H, Z, S, modeValue]
    ring
  · have equation := congrArg (fun value : Nat => (value : ℚ)) actual.charge_t
    push_cast at equation
    rw [catalogue_division mode actual.mode] at equation
    rw [equation]
    norm_num [scalar, H, S, modeValue, P, ResidualScaling.primitiveScale]
    ring
  · have equation := congrArg (fun value : Nat => (value : ℚ)) actual.charge_k
    push_cast at equation
    rw [equation]
    norm_num [scalar, H, R, U, G, C, Z, S, modeValue, P, ResidualScaling.primitiveScale]
    ring

theorem factors_successful (inputs : Inputs) (mode : U64) (factors : Factors)
    (called : assembly.factors inputs mode = ok (.Ok factors)) : RationalFactors inputs mode factors :=
  factors_meaning inputs mode factors (FactorAssembly.factors_successful inputs mode factors called)

def denominatorQ (inputs : Inputs) : ℚ :=
  ResidualScaling.chargeDenominator L (D inputs) (U inputs) (Z inputs) (H inputs) (S inputs) P M

/-- The denominator is identified through its actual successful source call. -/
theorem denominator_successful (inputs : Inputs) (output : reference.Register 160#usize)
    (called : assembly.denominator inputs = ok (.Ok output)) : (denote output : ℚ) = denominatorQ inputs := by
  have equation := congrArg (fun value : Nat => (value : ℚ))
    (FactorAssembly.denominator_successful inputs output called)
  rw [equation]
  norm_num [FactorAssembly.denominatorValue, denominatorQ, ResidualScaling.chargeDenominator,
    scalar, H, U, Z, D, S, L, P, M, ResidualScaling.basisScale,
    ResidualScaling.primitiveScale, ResidualScaling.momentScale]
  ring

structure NonzeroInputs (inputs : Inputs) : Prop where
  height : H inputs ≠ 0
  viscosity : U inputs ≠ 0
  wavenumber : Z inputs ≠ 0
  duration : D inputs ≠ 0
  scale : S inputs ≠ 0

theorem denominator_positive (inputs : Inputs) (nonzero : NonzeroInputs inputs) : 0 < denominatorQ inputs := by
  have height : 0 < H inputs := lt_of_le_of_ne (scalar_nonnegative inputs 0) (Ne.symm nonzero.height)
  have viscosity : 0 < U inputs := lt_of_le_of_ne (scalar_nonnegative inputs 2) (Ne.symm nonzero.viscosity)
  have wavenumber : 0 < Z inputs := lt_of_le_of_ne (scalar_nonnegative inputs 5) (Ne.symm nonzero.wavenumber)
  have duration : 0 < D inputs := lt_of_le_of_ne (scalar_nonnegative inputs 6) (Ne.symm nonzero.duration)
  have scale : 0 < S inputs := lt_of_le_of_ne (scalar_nonnegative inputs 7) (Ne.symm nonzero.scale)
  dsimp [denominatorQ, ResidualScaling.chargeDenominator, L, P, M,
    ResidualScaling.basisScale, ResidualScaling.primitiveScale, ResidualScaling.momentScale]
  positivity

theorem actual_denominator_positive (inputs : Inputs) (output : reference.Register 160#usize)
    (called : assembly.denominator inputs = ok (.Ok output)) (nonzero : NonzeroInputs inputs) :
    0 < (denote output : ℚ) := by
  rw [denominator_successful inputs output called]
  exact denominator_positive inputs nonzero

end
end Navier.FreeSurfaceResponseResidualSource.FactorNormalization
