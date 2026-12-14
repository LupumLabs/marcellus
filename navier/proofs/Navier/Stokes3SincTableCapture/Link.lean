import Navier.Stokes3SincTableCapture.Products
import Navier.Stokes3PiPilot.Composition
import Navier.Stokes3PressureFoldCapture.Fold

/-! Link stored axis words from the exact sinc producer to the actual normal
row's unshifted and shifted lookups. -/

open Aeneas Aeneas.Std Result
open NavierStokes3SincTableCapture.cartesian.stokes3.certificate.observation.row
open Navier.Stokes3ProjectionBoxCapture (Endpoints word endpoint boxBound encloses)
open NavierStokes3PressureFoldCapture (lookupIndex sinc_at_returns)
open Navier.Stokes3Analytic
open Navier.Stokes3Analytic.Observation.HeatRowPhase

namespace NavierStokes3SincTableCapture

set_option autoImplicit false
set_option maxHeartbeats 450000

local notation "FoldFrame" => NavierStokes3PressureFoldCapture.cartesian.stokes3.certificate.observation.row.kernel.Frame
local notation "sincAt" => NavierStokes3PressureFoldCapture.cartesian.stokes3.certificate.observation.row.kernel.sinc_at
local notation "Span" => NavierStokes3PiPilot.cartesian.stokes3.stress.patch.TurnSpan3
local notation "singleSinc" => NavierStokes3PiPilot.cartesian.stokes3.certificate.observation.row.sinc_fixed
local notation "makePi" => NavierStokes3PiPilot.cartesian.stokes3.certificate.observation.row.pi_fixed

/-- Both captures read the same Rust structure. Copy its fields verbatim,
including the actual two input vectors and the extents used by `sinc_at`. -/
def productFrame (frame : FoldFrame) : kernel.Frame where
  scale := frame.scale
  period := frame.period
  half := frame.half
  adjugate := frame.adjugate
  determinant := frame.determinant
  axis := frame.axis
  component := frame.component
  support := frame.support
  values := frame.values
  sinc := frame.sinc
  extent := frame.extent
  viscous := frame.viscous
  decay := frame.decay

noncomputable def spanValue (span : Span) : ℝ := (span.numerator.val : ℝ) / (span.denominator.val : ℝ)

abbrev table (frame : FoldFrame) (s : Fin 2) : AxisTable := word frame.sinc s

abbrev extent (frame : FoldFrame) (s : Fin 2) : ℤ := (word frame.extent s).val

/-- Exact table origin required from the Rust inclusive-range initializer.
Each successful element is sourced at the signed physical mode `i - E`,
using the same emitted pi words, and is the actual stored pair. -/
def AxisOrigins (frame : FoldFrame) (spans : Fin 2 → Span) : Prop :=
  ∀ (s : Fin 2) (i : Fin (table frame s).val.length), ∃ n : I64,
    n.val = (i.val : ℤ) - extent frame s ∧
    singleSinc n (spans s) Navier.Stokes3PiPilot.piWords = ok (.Ok ((table frame s).val.get i))

private theorem widened_encloses (x : AxisWord) (v : ℝ)
    (h : Navier.Stokes3PiPilot.SincContains x v) : encloses (widen x) ((2 : ℝ)^48 * v) := by
  change ((core.convert.num.FromI128I64.from (word x (0 : Fin 2))).val : ℝ) ≤ (2 : ℝ)^48 * v ∧
    (2 : ℝ)^48 * v ≤ ((core.convert.num.FromI128I64.from (word x (1 : Fin 2))).val : ℝ)
  simp only [core.convert.num.FromI128I64.from_val_eq]
  have T : (2 : ℝ)^48 = 281474976710656 := by norm_num
  have pos : (0 : ℝ) < 281474976710656 := by norm_num
  change ((word x (0 : Fin 2)).val : ℝ) / 281474976710656 ≤ v ∧
    v ≤ ((word x (1 : Fin 2)).val : ℝ) / 281474976710656 at h
  rw [T, mul_comm (281474976710656 : ℝ) v]
  exact ⟨(div_le_iff₀ pos).mp h.1, (le_div_iff₀ pos).mp h.2⟩

private theorem axis_encloses (frame : FoldFrame) (spans : Fin 2 → Span)
    (positive : ∀ s, 0 < (spans s).numerator.val ∧ 0 < (spans s).denominator.val)
    (origin : AxisOrigins frame spans) (s : Fin 2) (j : Fin (table frame s).val.length)
    {m : ℤ} (jMeaning : (j.val : ℤ) = m + extent frame s) :
    encloses (widen ((table frame s).val.get j))
      ((2 : ℝ)^48 * Real.sinc (Real.pi * (m : ℝ) * spanValue (spans s))) := by
  obtain ⟨n, nMeaning, nCall⟩ := origin s j
  have allCall : (do
      let pi ← makePi
      match pi with
      | .Ok words => singleSinc n (spans s) words
      | .Err refusal => ok (.Err refusal)) = ok (.Ok ((table frame s).val.get j)) := by
    rw [Navier.Stokes3PiPilot.pi_fixed_exact]
    exact nCall
  have h := Navier.Stokes3PiPilot.sinc_after_pi_fixed_encloses n (spans s) ((table frame s).val.get j)
    (positive s).1 (positive s).2 allCall
  have nExact : n.val = m := by omega
  apply widened_encloses
  simpa only [spanValue, nExact, mul_div_assoc] using h

private theorem axis_index (xs : AxisTable) (e n : ℤ) (size : (xs.val.length : ℤ) = 2*e+1)
    (inside : |n| ≤ e) : ∃ i : Fin xs.val.length, (i.val : ℤ) = n + e := by
  have fit := abs_le.mp inside
  have lo : 0 ≤ n + e := by omega
  have hi : n + e < (xs.val.length : ℤ) := by omega
  exact ⟨⟨(n+e).toNat,(Int.toNat_lt lo).mpr hi⟩, Int.toNat_of_nonneg lo⟩

/-- These facts supply both the unshifted `tableWord` premise of
`normal_seed_to_checked_projection` and the shifted `Admitted.window`
premise of the same pressure fold. The same returned slice supplies all
windows, including zero and negative modes. -/
theorem sinc_products_supply_normal_windows (frame : FoldFrame) (spans : Fin 2 → Span)
    (positive : ∀ s, 0 < (spans s).numerator.val ∧ 0 < (spans s).denominator.val)
    (origin : AxisOrigins frame spans)
    (size : ∀ s, ((table frame s).val.length : ℤ) = 2 * extent frame s + 1)
    (fit : ∀ s, AxisCap (table frame s))
    (budget : (table frame 0).val.length * (table frame 1).val.length ≤ 2^20)
    (L : Lengths) (a : Fin 3) (outward : Bool) (plane : ℝ) (start : Fin 2 → ℝ)
    (nonneg : ∀ j, 0 ≤ spanValue (spans j)) :
    let P := Trace.Patch.ofTurns L a outward plane start (fun j => spanValue (spans j)) nonneg
    ∃ matrix : ProductTable, kernel.sinc_products (productFrame frame) = ok matrix ∧
      let products := alloc.vec.Vec.deref matrix
      (products.val.length : ℤ) = (2 * extent frame 0 + 1) * (2 * extent frame 1 + 1) ∧
      products.val.length ≤ 2^20 ∧
      ∀ (l : Mode) (k : Fin products.val.length),
        |l (Trace.tangent a 0)| ≤ extent frame 0 → |l (Trace.tangent a 1)| ≤ extent frame 1 →
        (k.val : ℤ) = lookupIndex frame (l (Trace.tangent a 0)) (l (Trace.tangent a 1)) →
        boxBound (products.val.get k) q48 ∧ encloses (products.val.get k) ((2 : ℝ)^48 * symbol L P l) := by
  intro P
  obtain ⟨matrix, call, length, entry⟩ := sinc_products_returns (productFrame frame) budget fit
  refine ⟨matrix, call, ?_, ?_, ?_⟩
  · change (matrix.val.length : ℤ) = _
    have sizeInZ : (matrix.val.length : ℤ) =
        ((table frame 0).val.length : ℤ) * ((table frame 1).val.length : ℤ) := by exact_mod_cast length
    rw [sizeInZ, size 0, size 1]
  · exact length ▸ budget
  · intro l k hb hc index
    let b := l (Trace.tangent a 0)
    let c := l (Trace.tangent a 1)
    obtain ⟨i, iVal⟩ := axis_index (table frame 0) (extent frame 0) b (size 0) hb
    obtain ⟨j, jVal⟩ := axis_index (table frame 1) (extent frame 1) c (size 1) hc
    have offset : k.val = i.val * (table frame 1).val.length + j.val := by
      apply Int.ofNat_inj.mp
      push_cast
      rw [iVal, jVal, size 1]
      simpa only [lookupIndex, add_assoc, b, c] using index
    change boxBound (matrix.val.get k) q48 ∧ encloses (matrix.val.get k) _
    rw [entry i j k offset]
    obtain ⟨_,_,_,bounded,exactProduct⟩ := cell_encloses
      (widen ((table frame 0).val.get i)) (widen ((table frame 1).val.get j)) (fit 0 i) (fit 1 j)
    refine ⟨bounded, ?_⟩
    rw [show P = Trace.Patch.ofTurns L a outward plane start (fun j => spanValue (spans j)) nonneg from rfl,
      symbol_ofTurns]
    exact exactProduct _ _ (axis_encloses frame spans positive origin 0 i iVal)
      (axis_encloses frame spans positive origin 1 j jVal)

/-- info: 'NavierStokes3SincTableCapture.sinc_products_supply_normal_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinc_products_supply_normal_windows

end NavierStokes3SincTableCapture
