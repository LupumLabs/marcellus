import Navier.FreeSurfaceResponsePiecewiseChargeSource.Funs
import Navier.FreeSurfaceResponseResidualSource.SignedArithmetic
import Navier.FreeSurfaceResponseDetailSource.ArrayFacts

/-! Exact integer and coefficient meanings for the emitted cell-charge words.
These definitions contain no arithmetic-success or physical-solution premise.
-/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.WordMeaning

open Navier.FreeSurfaceResponseDetailSource.ArrayFacts

set_option autoImplicit false
set_option warningAsError true

abbrev Integer (N : Usize) := free_surface.response.residual.arithmetic.Integer N
abbrev Register (N : Usize) := reference.Register N
abbrev Context := free_surface.response.piecewise_flow.charge.arithmetic.Context
abbrev Refusal := free_surface.response.piecewise_flow.charge.ChargeRefusal

abbrev natDenote {N : Usize} (value : Register N) : ℕ :=
  Navier.SourceProofs.Arithmetic.denote value

abbrev intDenote {N : Usize} (value : Integer N) : ℤ :=
  Navier.FreeSurfaceResponseResidualSource.SignedArithmetic.denote value

abbrev Row (N : Usize) := Array (Integer N) 10#usize
abbrev Tensor (N : Usize) := Array (Row N) 3#usize
abbrev Raw := Tensor 16#usize
abbrev Flux := Tensor 160#usize
abbrev TimeValues := Array (Integer 16#usize) 3#usize

def rowInteger {N : Usize} (value : Row N) (space : Fin 10) : ℤ :=
  intDenote (entry value space)

def tensorInteger {N : Usize} (value : Tensor N) (time : Fin 3) (space : Fin 10) : ℤ :=
  rowInteger (entry value time) space

def timeInteger (value : TimeValues) (time : Fin 3) : ℤ :=
  intDenote (entry value time)

def rowRational {N : Usize} (value : Row N) (space : Fin 10) : ℚ :=
  rowInteger value space

def tensorRational {N : Usize} (value : Tensor N) (index : Fin 3 × Fin 10) : ℚ :=
  tensorInteger value index.1 index.2

def timeRational (value : TimeValues) (time : Fin 3) : ℚ :=
  timeInteger value time

end Navier.FreeSurfaceResponsePiecewiseChargeSource.WordMeaning
