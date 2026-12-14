import Navier.Source.Types
import Span.Model

/-! NonZero uses Minerva's model; binary64 exposes only its stored representation.
Rust core and native binary64 representation correspondence remain external.
-/

open Aeneas Aeneas.Std Result
open MinervaExtract (NonZeroModel)

namespace NavierSource

@[rust_fun "core::f64::{f64}::to_bits"]
def core.f64.F64.to_bits (value : F64) : Result Std.U64 := ok value.bits

@[rust_fun
  "core::num::niche_types::{core::clone::Clone<core::num::niche_types::NonZeroU64Inner>}::clone"]
def core.num.niche_types.NonZeroU64Inner.Insts.CoreCloneClone.clone
    (value : core.num.niche_types.NonZeroU64Inner) :
    Result core.num.niche_types.NonZeroU64Inner :=
  ok value

@[rust_fun
  "core::num::nonzero::{core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>}::new"]
def core.num.nonzero.NonZero.new
    {T : Type} {Clause0_NonZeroInner : Type}
    (_zeroable : core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner)
    [model : NonZeroModel T Clause0_NonZeroInner] (value : T) :
    Result (Option (core.num.nonzero.NonZero T Clause0_NonZeroInner)) :=
  ok (model.mk? value)

@[rust_fun
  "core::num::nonzero::{core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>}::get"]
def core.num.nonzero.NonZero.get
    {T : Type} {Clause0_NonZeroInner : Type}
    (_zeroable : core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner)
    [model : NonZeroModel T Clause0_NonZeroInner]
    (value : core.num.nonzero.NonZero T Clause0_NonZeroInner) : Result T :=
  ok (model.denote value)

end NavierSource
