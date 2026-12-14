import Lean
import CentreCheck

/-! The extern and implementation audit of the native residual checker.

`walk` visits every constant reachable from `residOk`, `residReport` and the executable's `main`,
as in `TubeAudit.lean`: through the values of definitions, opaques and instances, the constructors
and recursors of inductives and the target of every `@[csimp]` replacement. The guard asserts the
list of `@[extern]`, `@[implemented_by]` and `@[csimp]` met, each in an allowed core namespace and
declared in `Init`. A second guard reads the lane's `Centre*.lean` files of this slice and the
executable and finds none of the forbidden words. -/

open Lean Meta

namespace CentreAudit

/-- The roots of the walk. -/
def roots : List Name :=
  [``Navier.Stokes3Analytic.CentreFacts.residOk,
    ``Navier.Stokes3Analytic.CentreFacts.residReport, `main]

/-- The constants a constant's compiled code may call. -/
def next (env : Environment) (n : Name) : List Name :=
  let cs := Compiler.CSimp.ext.getState env
  let rep := match cs.map.find? n with
    | some e => [e.toDeclName]
    | none => []
  let ib := (Compiler.getImplementedBy? env n).toList
  let body := match env.find? n with
    | some (.defnInfo v) => v.value.getUsedConstants.toList
    | some (.opaqueInfo v) => v.value.getUsedConstants.toList
    | some (.inductInfo v) => v.ctors
    | some (.ctorInfo v) => [v.induct]
    | some (.recInfo v) => v.all
    | _ => []
  rep ++ ib ++ body

/-- The tags of a constant: `extern`, `implemented_by` and `csimp`. -/
def tags (env : Environment) (n : Name) : List String :=
  let cs := Compiler.CSimp.ext.getState env
  (if isExtern env n then ["extern"] else []) ++
    (match Compiler.getImplementedBy? env n with
      | some m => [s!"implemented_by {m}"]
      | none => []) ++
    (match cs.map.find? n with
      | some e => [s!"csimp {e.toDeclName}"]
      | none => [])

/-- The reachable constants, by a worklist. -/
partial def walk (env : Environment) : List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then walk env rest seen
    else walk env (next env n ++ rest) (seen.insert n)

/-- The namespaces allowed for a tagged constant: the brief's core types and runtime, and the
core `List`, the compiler's forms of well-founded recursion (`WellFounded`, `Acc`), the version
strings and `panicCore`. -/
def allowedNs : List Name :=
  [`Nat, `Int, `UInt8, `UInt16, `UInt32, `UInt64, `USize, `Array, `ByteArray, `String, `Char,
    `IO, `EIO, `BaseIO, `Task, `ST, `EStateM, `System, `List, `WellFounded, `Acc, `Lean.version,
    `Lean.getGithash, `panicCore]

/-- A tagged constant is in an allowed namespace and declared in `Init`. -/
def allowed (env : Environment) (n : Name) : Bool :=
  let u := (privateToUserName? n).getD n
  allowedNs.any (fun p => p.isPrefixOf u) &&
    match env.getModuleIdxFor? n with
    | some i => (`Init).isPrefixOf (env.header.moduleNames[i.toNat]!)
    | none => false

/-- The audit lines: count, then each tagged constant with its tags, module and verdict. -/
def report : CoreM (List String) := do
  let env ← getEnv
  let seen := walk env roots {}
  let tagged := (seen.toList.filter fun n => !(tags env n).isEmpty).toArray.qsort
    (fun a b => a.toString < b.toString)
  let lines := tagged.toList.map fun n =>
    let m := match env.getModuleIdxFor? n with
      | some i => toString (env.header.moduleNames[i.toNat]!)
      | none => "here"
    s!"{n} [{String.intercalate ", " (tags env n)}] {m} {if allowed env n then "ok" else "OUTSIDE"}"
  return s!"reachable {seen.size}, tagged {tagged.size}, outside {(tagged.filter fun n => !allowed env n).size}" :: lines

end CentreAudit

/-- info: reachable 1364, tagged 121, outside 0
Acc.rec [csimp Acc.recC] Init.WF ok
Array.emptyWithCapacity [extern] Init.Prelude ok
Array.foldlM [implemented_by Array.foldlMUnsafe] Init.Data.Array.Basic ok
Array.foldrM [implemented_by Array.foldrMUnsafe] Init.Data.Array.Basic ok
Array.getInternal [extern] Init.Prelude ok
Array.mk [extern] Init.Prelude ok
Array.push [extern] Init.Prelude ok
Array.size [extern] Init.Prelude ok
Array.toList [extern] Init.Prelude ok
Array.uget [extern] Init.Data.Array.Basic ok
ByteArray.append [csimp ByteArray.fastAppend] Init.Data.ByteArray.Bootstrap ok
ByteArray.copySlice [extern] Init.Data.ByteArray.Basic ok
ByteArray.data [extern] Init.Prelude ok
ByteArray.emptyWithCapacity [extern] Init.Prelude ok
ByteArray.get [extern] Init.Data.ByteArray.Basic ok
ByteArray.mk [extern] Init.Prelude ok
ByteArray.push [extern] Init.Prelude ok
ByteArray.size [extern] Init.Prelude ok
Char.ofNatAux [extern] Init.Prelude ok
IO.getStderr [extern] Init.System.IO ok
IO.getStdout [extern] Init.System.IO ok
IO.monoNanosNow [extern] Init.System.IO ok
Int.add [extern] Init.Data.Int.Basic ok
Int.decEq [extern] Init.Data.Int.Basic ok
Int.decLe [extern] Init.Data.Int.Basic ok
Int.decLt [extern] Init.Data.Int.Basic ok
Int.decNonneg [extern] Init.Data.Int.Basic ok
Int.divExact [extern] Init.Data.Int.DivMod.Basic ok
Int.ediv [extern] Init.Data.Int.DivMod.Basic ok
Int.mul [extern] Init.Data.Int.Basic ok
Int.natAbs [extern] Init.Data.Int.Basic ok
Int.neg [extern] Init.Data.Int.Basic ok
Int.negSucc [extern] Init.Data.Int.Basic ok
Int.ofNat [extern] Init.Data.Int.Basic ok
Int.sub [extern] Init.Data.Int.Basic ok
Lean.getGithash [extern] Init.Meta.Defs ok
Lean.version.getIsRelease [extern] Init.Meta.Defs ok
Lean.version.getSpecialDesc [extern] Init.Meta.Defs ok
List.append [csimp List.appendTR] Init.Prelude ok
List.flatMap [csimp List.flatMapTR] Init.Prelude ok
List.flatten [csimp List.flattenTR] Init.Prelude ok
List.foldr [csimp List.foldrTR] Init.Data.List.Basic ok
List.length [csimp List.lengthTR] Init.Prelude ok
List.map [csimp List.mapTR] Init.Prelude ok
Nat.add [extern] Init.Prelude ok
Nat.beq [extern] Init.Prelude ok
Nat.ble [extern] Init.Prelude ok
Nat.decEq [extern] Init.Prelude ok
Nat.decLe [extern] Init.Prelude ok
Nat.decLt [extern] Init.Prelude ok
Nat.div [extern] Init.Prelude ok
Nat.divExact [extern] Init.Data.Nat.Div.Basic ok
Nat.gcd [extern] Init.Data.Nat.Gcd ok
Nat.gcd._unary [extern] Init.Data.Nat.Gcd ok
Nat.land [extern] Init.Data.Nat.Bitwise.Basic ok
Nat.log2 [extern] Init.Data.Nat.Log2 ok
Nat.lor [extern] Init.Data.Nat.Bitwise.Basic ok
Nat.mod [extern] Init.Prelude ok
Nat.modCore [extern] Init.Prelude ok
Nat.mul [extern] Init.Prelude ok
Nat.pow [extern] Init.Prelude ok
Nat.pred [extern] Init.Prelude ok
Nat.rec [csimp Nat.recCompiled] Init.Prelude ok
Nat.repr [implemented_by Nat.reprFast] Init.Data.Repr ok
Nat.shiftLeft [extern] Init.Data.Nat.Bitwise.Basic ok
Nat.shiftRight [extern] Init.Data.Nat.Bitwise.Basic ok
Nat.sub [extern] Init.Prelude ok
String.Internal.append [extern] Init.Data.String.Bootstrap ok
String.Pos.next [extern] Init.Data.String.Basic ok
String.Slice.Pos.next [csimp String.Slice.Pos.nextFast] Init.Data.String.Basic ok
String.append [extern] Init.Data.String.Defs ok
String.decEq [extern] Init.Prelude ok
String.decodeChar [extern] Init.Data.String.Basic ok
String.extract [extern] Init.Data.String.Basic ok
String.getUTF8Byte [extern] Init.Data.String.PosRaw ok
String.length [extern] Init.Data.String.Length ok
String.ofByteArray [extern] Init.Prelude ok
String.ofList [extern] Init.Prelude ok
String.push [extern] Init.Data.String.Bootstrap ok
String.toByteArray [extern] Init.Prelude ok
String.toList [extern] Init.Data.String.Basic ok
String.utf8ByteSize [extern] Init.Prelude ok
String.utf8EncodeChar [csimp String.utf8EncodeCharFast] Init.Prelude ok
System.Platform.getNumBits [extern] Init.Prelude ok
UInt32.decEq [extern] Init.Prelude ok
UInt32.decLe [extern] Init.Prelude ok
UInt32.decLt [extern] Init.Prelude ok
UInt32.lor [extern] Init.Data.UInt.Basic ok
UInt32.mod [extern] Init.Data.UInt.Basic ok
UInt32.ofBitVec [extern] Init.Prelude ok
UInt32.ofNat [extern] Init.Data.UInt.BasicAux ok
UInt32.ofNatLT [extern] Init.Prelude ok
UInt32.shiftLeft [extern] Init.Data.UInt.Basic ok
UInt32.shiftRight [extern] Init.Data.UInt.Basic ok
UInt32.toBitVec [extern] Init.Prelude ok
UInt32.toNat [extern] Init.Prelude ok
UInt32.toUInt8 [extern] Init.Data.UInt.BasicAux ok
UInt8.decEq [extern] Init.Prelude ok
UInt8.land [extern] Init.Data.UInt.Basic ok
UInt8.lor [extern] Init.Data.UInt.Basic ok
UInt8.ofBitVec [extern] Init.Prelude ok
UInt8.ofNat [extern] Init.Prelude ok
UInt8.toBitVec [extern] Init.Prelude ok
UInt8.toNat [extern] Init.Data.UInt.BasicAux ok
UInt8.toUInt32 [extern] Init.Data.UInt.BasicAux ok
USize.add [extern] Init.Data.UInt.BasicAux ok
USize.decEq [extern] Init.Prelude ok
USize.ofBitVec [extern] Init.Prelude ok
USize.ofNat [extern] Init.Data.UInt.BasicAux ok
USize.ofNatLT [extern] Init.Prelude ok
USize.repr [extern] Init.Data.Repr ok
USize.sub [extern] Init.Data.UInt.BasicAux ok
USize.toBitVec [extern] Init.Prelude ok
USize.toNat [extern] Init.Data.UInt.BasicAux ok
WellFounded.extrinsicFix [implemented_by _private.Init.WFExtrinsicFix.0.WellFounded.opaqueFix] Init.WFExtrinsicFix ok
WellFounded.extrinsicFix₃ [implemented_by WellFounded.opaqueFix₃] Init.WFExtrinsicFix ok
WellFounded.fix [csimp WellFounded.fixC] Init.WF ok
WellFounded.fixF [csimp WellFounded.fixFC] Init.WF ok
_private.Init.Meta.Defs.0.Lean.version.getMajor [extern] Init.Meta.Defs ok
_private.Init.Meta.Defs.0.Lean.version.getMinor [extern] Init.Meta.Defs ok
_private.Init.Meta.Defs.0.Lean.version.getPatch [extern] Init.Meta.Defs ok -/
#guard_msgs in
#eval do
  for l in ← CentreAudit.report do IO.println l

/-- The forbidden words in a file. -/
def CentreAudit.forbidden (s : String) : List String :=
  ["native_decide", "ofReduceBool", "sorry", "implemented" ++ "_by", "ex" ++ "tern"].filter fun w =>
    1 < (s.splitOn w).length

/-- info: files 5, with a forbidden word 0 -/
#guard_msgs in
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let here := System.FilePath.mk (← getFileName)
  let root := here.parent.getD "."
  let lane := root / "Navier" / "Stokes3Analytic"
  let files : List System.FilePath := [lane / "CentreFacts.lean", lane / "CentreFactsSound.lean",
    lane / "CentreResid.lean", lane / "CentreResidSound.lean", root / "CentreCheck.lean"]
  let mut bad := 0
  for f in files do
    let w := CentreAudit.forbidden (← IO.FS.readFile f)
    unless w.isEmpty do
      bad := bad + 1
      IO.println s!"{f}: {w}"
  IO.println s!"files {files.length}, with a forbidden word {bad}"
