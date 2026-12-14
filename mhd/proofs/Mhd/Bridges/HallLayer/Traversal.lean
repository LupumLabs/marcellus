import Mhd.Bridges.HallLayer.Copies
import Mhd.Bridges.HallLayer.Material
import Mhd.Bridges.HallLayer.Walk

/-! Lift local callback contracts to complete physical comparisons. -/

namespace Mhd.LayerCertificate.Primitive

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallWalk.walk Mhd.Generated.HallCopies.copies
open Mhd.Generated.HallPrimitive.enclosure Mhd.Generated.HallBinding
open Mhd.HallLayer Mhd.HallLayer.Resistance
open HallCtExactBalanceScalar (binary64Value)

/-- The polled reads are local assumptions. The scan determines their indices. -/
def Compared (buf : ℕ → U64) (x total : ℕ) : Prop :=
  ∃ (E T : Type) (fr : core.ops.function.Fn T (Usize × Usize)
        (core.result.Result (U64 × U64) E)) (read : T) (n sites : Usize),
    n.val = x ∧ sites.val = total ∧ Reads fr read n sites buf ∧
    copies fr n sites read = ok (.Ok none)

variable {S : Type} {buf : ℕ → U64} {p : Profile} {ny nz : ℕ}

theorem Compared.line (h : Compared buf p.n.val (p.n.val * ny * nz))
    (j : Site p.n.val ny nz) : buf (offset j).val = buf j.1.val := by
  obtain ⟨_, _, _, _, _, _, hx, hs, reads, run⟩ := h
  exact copies_cartesian hx hs (by have := p.extent; omega) reads run j

/-- A reported component is identified by its anchor, never by material parity. -/
inductive Reported : WalkResult S → ℕ → S → Prop where
  | odd (a) : Reported (.Odd a) 0 a
  | even (a b) : Reported (.Even a b) 0 a
  | second (a b) : Reported (.Even a b) 1 b

/-- Success of the extracted walk with contracts on single callback invocations. -/
def Walked (x : ℕ) (initial : S) (visit : S → ℕ → S → Prop)
    (accept : S → Prop) (chains : WalkResult S) : Prop :=
  ∃ (E T U : Type) (cs : core.marker.Copy S)
    (fs : core.ops.function.Fn T (S × Usize × Usize) (core.result.Result S E))
    (cf : core.marker.Copy T)
    (fg : core.ops.function.Fn U (Usize × S) (core.result.Result Unit E))
    (cg : core.marker.Copy U) (step : T) (finish : U) (n : Usize),
    n.val = x ∧ walk cs fs cf fg cg n initial step finish = ok (.Ok chains) ∧
    (∀ s i j t, fs.call step (s, i, j) = ok (.Ok t) → visit s j.val t) ∧
    (∀ a s, fg.call finish (a, s) = ok (.Ok ()) → accept s)

theorem Walked.complete {x start : ℕ} {initial out : S} {visit : S → ℕ → S → Prop}
    {accept : S → Prop} {chains : WalkResult S}
    (h : Walked x initial visit accept chains) (report : Reported chains start out) :
    Walk.Complete x initial (fun s _ j t ↦ visit s j t) (fun _ s ↦ accept s) start out := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, run, step, finish⟩ := h
  have done := Walk.spec (R := fun s _ j t ↦ visit s j t) (F := fun _ s ↦ accept s)
    run step finish
  cases report with
  | odd => exact done.2
  | even => exact done.2.1
  | second => exact done.2.2

def visit (p : Profile) (buf : ℕ → U64) (s : Drift) (site : ℕ) (t : Drift) : Prop :=
  ∃ (j : U32) (x : number.Number) (a b : Band),
    j.val = site ∧ readWord (buf site) = ok (some x) ∧
    reciprocal x p.scale a.lower a.upper = ok true ∧
    sample p j = ok b ∧ push s a b = ok t

variable {chains : WalkResult Drift} {limit start : ℕ} {d : Drift}

def Scanned (p : Profile) (buf : ℕ → U64) (limit : ℕ) (chains : WalkResult Drift) : Prop :=
  Walked p.n.val ⟨0#i128, 0#i128, 0#u128⟩ (visit p buf) (fun s ↦ s.peak.val ≤ limit) chains

theorem Scanned.trace (scan : Scanned p buf limit chains) (report : Reported chains start d) :
    d.peak.val ≤ limit ∧ Nonempty (Run p (fun i ↦ buf i.val) start d) := by
  obtain ⟨valid, finish, state, first, last, steps⟩ := Walked.complete scan report
  exact ⟨finish, ⟨⟨valid, state, first, last, steps⟩⟩⟩

/-- The reported component comes from the full walk and the same buffer
whose tangential copies passed the extracted comparison. -/
theorem traversed_pairing {H : ℝ → ℝ} {spacing : U64}
    (copies : Compared buf p.n.val (p.n.val * ny * nz))
    (scan : Scanned p buf limit chains) (report : Reported chains start d)
    (mat : Material p H) (hd : 0 < binary64Value spacing)
    (y : Fin ny) (z : Fin nz) {f g u v q t : ℕ → ℝ}
    (hu : Solution (Chain.count p.n.val)
      (live p (fun x ↦ buf (offset (x, y, z)).val) (binary64Value spacing) start) f u q)
    (hv : Solution (Chain.count p.n.val)
      (reference p H (binary64Value spacing) start) g v t) :
    let N := Chain.count p.n.val
    d.peak.val ≤ limit ∧
    |∑ i ∈ Finset.range N, (u i * g i - f i * v i)| ≤
      factor p (binary64Value spacing) d *
        (∑ i ∈ Finset.range N, |f i|) * (∑ i ∈ Finset.range N, |g i|) := by
  obtain ⟨bound, ⟨run⟩⟩ := scan.trace report
  exact ⟨bound, prepared_pairing (buf := fun i ↦ buf i.val) run mat hd
    (Compared.line (p := p) copies) y z hu hv⟩

end Mhd.LayerCertificate.Primitive
