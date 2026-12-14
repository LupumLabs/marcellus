import Navier.EpisodeProducerSource.Funs

open Aeneas Aeneas.Std Result
set_option autoImplicit false

namespace Navier.GuardedRunCallerSource.OptionMapBridge

/-- [core::option::{core::option::Option<T>}::map]:
    Source: '/rustc/library/core/src/option.rs', lines 1157:4-1159:53
    Name pattern: [core::option::{core::option::Option<@T>}::map]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::map"]
def unitMap
  {T : Type} {U : Type} {F : Type} (opsfunctionFnOnceFTupleTUInst :
  core.ops.function.FnOnce F T U) (self : Option T) (f : F) :
  Result (Option U)
  := do
  match self with
  | none => ok none
  | some x => let t ← opsfunctionFnOnceFTupleTUInst.call_once f x
              ok (some t)

/-- [core::option::{core::option::Option<T>}::map]:
    Source: '/rustc/library/core/src/option.rs', lines 1157:4-1159:53
    Name pattern: [core::option::{core::option::Option<@T>}::map]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::map"]
def expectedMap
  {T : Type} {U : Type} {F : Type} (opsfunctionFnOnceFTupleTUInst :
  core.ops.function.FnOnce F T U) (self : Option T) (f : F) :
  Result (Option U)
  := do
  let (o, b) ←
    match self with
    | none => ok (none, true)
    | some x =>
      do
      let t ← opsfunctionFnOnceFTupleTUInst.call_once f x
      ok (some t, false)
  if b
  then ok o
  else ok o

theorem expected_map_eq_canonical :
    @expectedMap = @NavierEpisodeProducerSource.core.option.Option.map := rfl

theorem unit_map_eq_expected : @unitMap = @expectedMap := by
  funext T U F inst self f
  cases self with
  | none => rfl
  | some value =>
    simp only [unitMap, expectedMap]
    cases inst.call_once f value <;> simp

theorem unit_map_eq_canonical :
    @unitMap = @NavierEpisodeProducerSource.core.option.Option.map :=
  unit_map_eq_expected.trans expected_map_eq_canonical

end Navier.GuardedRunCallerSource.OptionMapBridge
