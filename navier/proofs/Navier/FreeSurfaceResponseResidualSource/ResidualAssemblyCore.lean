import Navier.FreeSurfaceResponseResidualSource.PrimitiveAssembly
import Navier.FreeSurfaceResponseResidualSource.FactorAssembly

/-! Shared exact reads and rational views of signed assembly arithmetic.
Capacity remains a permitted result of every checked operation. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.ResidualAssemblyCore

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual

noncomputable section

abbrev Integer64 := arithmetic.Integer 64#usize

def readAt {α : Type} {N : Usize} (words : Array α N) (index : Fin N.val) : α :=
  words.val[index.val]'(by rw [words.property]; exact index.isLt)

theorem readAt_call {α : Type} {N : Usize} (words : Array α N) (index : Usize)
    (bound : index.val < N.val) :
    Array.index_usize words index = ok (readAt words ⟨index.val, bound⟩) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec words index (by simpa using bound))
  have equal : value = readAt words ⟨index.val, bound⟩ := same
  simpa only [equal] using called

def rational {N : Usize} (value : arithmetic.Integer N) : ℚ :=
  SignedArithmetic.denote value

def natural {N : Usize} (value : NavierArithmeticSource.reference.Register N) : ℤ :=
  Navier.SourceProofs.Arithmetic.denote value

def pFactor (factors : assembly.Factors) (index : Fin 7) : ℤ :=
  natural (FactorAssembly.poloidalRegister factors index)

def tFactor (factors : assembly.Factors) (index : Fin 4) : ℤ :=
  natural (FactorAssembly.transverseRegister factors index)

def inputValue (inputs : assembly.Inputs) (index : Fin 8) : ℤ :=
  FactorAssembly.inputValue inputs index

theorem pFactor_call (factors : assembly.Factors) (index : Usize) (bound : index.val < 7) :
    Array.index_usize factors.p index =
      ok (FactorAssembly.poloidalRegister factors ⟨index.val, bound⟩) := by
  exact readAt_call factors.p index bound

theorem tFactor_call (factors : assembly.Factors) (index : Usize) (bound : index.val < 4) :
    Array.index_usize factors.t index =
      ok (FactorAssembly.transverseRegister factors ⟨index.val, bound⟩) := by
  exact readAt_call factors.t index bound

theorem inputValue_call (inputs : assembly.Inputs) (index : Usize) (bound : index.val < 8) :
    Array.index_usize inputs.values index =
      ok (FactorAssembly.inputRegister inputs ⟨index.val, bound⟩) := by
  exact readAt_call inputs.values index bound

theorem stored_coefficient {N : Usize} (polynomial : PrimitiveAssembly.Polynomial N)
    (time depth : Usize) (time_bound : time.val < 3) (depth_bound : depth.val < N.val) :
    SignedArithmetic.denote
      (readAt (readAt polynomial ⟨time.val, time_bound⟩) ⟨depth.val, depth_bound⟩) =
      PrimitiveAssembly.coefficientValue polynomial time.val depth.val 0 false := by
  simp only [PrimitiveAssembly.coefficientValue, Bool.toNat_false, Nat.add_zero,
    dif_pos time_bound, dif_pos depth_bound, Bool.false_eq_true, ↓reduceIte,
    Nat.descFactorial_zero, Nat.cast_one, mul_one]
  rfl

theorem add_rational_spec {N : Usize} (left right : arithmetic.Integer N) :
    arithmetic.Integer.add left right ⦃ returned => SignedArithmetic.Meaning
      (fun output => rational output = rational left + rational right) returned ⦄ := by
  obtain ⟨returned, called, meaning⟩ := spec_imp_exists (SignedArithmetic.add_spec left right)
  rw [called, spec_ok]
  cases returned with
  | Err _ => trivial
  | Ok output =>
    dsimp only [SignedArithmetic.Meaning, rational] at *
    exact_mod_cast meaning

theorem subtract_rational_spec {N : Usize} (left right : arithmetic.Integer N) :
    arithmetic.Integer.subtract left right ⦃ returned => SignedArithmetic.Meaning
      (fun output => rational output = rational left - rational right) returned ⦄ := by
  obtain ⟨returned, called, meaning⟩ := spec_imp_exists (SignedArithmetic.subtract_spec left right)
  rw [called, spec_ok]
  cases returned with
  | Err _ => trivial
  | Ok output =>
    dsimp only [SignedArithmetic.Meaning, rational] at *
    exact_mod_cast meaning

theorem scale_rational_spec {N M : Usize} (input : arithmetic.Integer N)
    (factor : NavierArithmeticSource.reference.Register M) :
    arithmetic.Integer.scale 64#usize input factor ⦃ returned => SignedArithmetic.Meaning
      (fun output => rational output = rational input * (natural factor : ℚ)) returned ⦄ := by
  obtain ⟨returned, called, meaning⟩ := spec_imp_exists (SignedArithmetic.scale_spec 64#usize input factor)
  rw [called, spec_ok]
  cases returned with
  | Err _ => trivial
  | Ok output =>
    dsimp only [SignedArithmetic.Meaning, rational, natural] at *
    exact_mod_cast meaning

theorem scale_word_rational_spec {N : Usize} (input : arithmetic.Integer N) (factor : U64) :
    arithmetic.Integer.scale_word input factor ⦃ returned => SignedArithmetic.Meaning
      (fun output => rational output = rational input * factor.val) returned ⦄ := by
  obtain ⟨returned, called, meaning⟩ := spec_imp_exists (SignedArithmetic.scale_word_spec input factor)
  rw [called, spec_ok]
  cases returned with
  | Err _ => trivial
  | Ok output =>
    dsimp only [SignedArithmetic.Meaning, rational] at *
    exact_mod_cast meaning

end
end Navier.FreeSurfaceResponseResidualSource.ResidualAssemblyCore
