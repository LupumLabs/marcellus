import Navier.XPatchPressureLaplacianCapture.Funs
import Navier.XPatchPressureStencilCapture.Read
import Navier.Grid3.FaceTable

open Aeneas Aeneas.Std Result WP
open NavierXPatchPressureLaplacianCapture
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)
open Navier.SourceProofs.Arithmetic.FiniteDecoding (finite_decoded_return)
open Navier.SourceProofs.Arithmetic.Signed (decoded_signed scaledFinite)
open Navier.SourceProofs.Arithmetic.DecodedProduct (scaledMagnitude)
open NavierStokes3DyadicProductCapture
  (NormalizedEndpoints Contains subtract_root_outward sum_enclosure_outward multiply_enclosure_outward)
open NavierStokes3DyadicShiftCapture (NormalizedWord value)

namespace Navier.XPatchPressureLaplacianCapture

open cartesian.grid3 (Axis3 Grid3)
open cartesian.stokes3 (PeriodicStokes3)
open cartesian.stokes3.radau (PreparedRadauTransport3)
open cartesian.stokes3.certificate.dyadic (Dyadic Enclosure)
open cartesian.stokes3.certificate.patch_pressure
open Navier.Grid3.FaceTable (Cells axisPosition wordOfFin wordOfFin_val neighbor neighbor_source)
open Navier.Grid3 (AdmittedIntegerLayout)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

noncomputable section

private theorem bind_ok {T U : Type} (call : Result T) (next : T → Result U) (out : U)
    (actual : (do let result ← call; next result) = ok out) :
    ∃ result, call = ok result ∧ next result = ok out := by
  cases call with
  | fail e => cases actual
  | div => cases actual
  | ok result => exact ⟨result, rfl, actual⟩

private theorem refusal_impossible {T E F : Type} (convert : core.convert.From F E)
    (reason : E) (out : T)
    (actual : (do let e ← convert.from reason; ok (.Err e : core.result.Result T F)) = ok (.Ok out)) :
    False := by
  obtain ⟨_, _, impossible⟩ := bind_ok (convert.from reason) _ _ actual
  cases impossible

private theorem branch_ok {T E : Type} (item : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok item : core.result.Result T E) =
      ok (.Continue item) := rfl

private theorem branch_err {T E : Type} (reason : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err reason : core.result.Result T E) =
      ok (.Break (.Err reason)) := rfl

private theorem option_some {T E : Type} (word : T) (error : E) :
    NavierXPatchPressureLaplacianCapture.core.option.Option.ok_or (some word) error =
      ok (.Ok word) := rfl

macro "refused_at " reason:term " in " premise:ident : tactic =>
  `(tactic| (
    simp only [bind_tc_ok, branch_err,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at $premise:ident
    first
    | exact False.elim (refusal_impossible (core.convert.FromSame _) $reason _ $premise)
    | exact False.elim (refusal_impossible Error.Insts.CoreConvertFromCertificateRefusal $reason _ $premise)))

/-- A normalized emitted enclosure of a rational, with its signed value. -/
def Represents (x : Enclosure) (r : ℚ) : Prop := NormalizedEndpoints x ∧ Contains x r

private theorem subtract_rep {x y out : Enclosure} {r s : ℚ} (xr : Represents x r)
    (ys : Represents y s) (actual : Enclosure.subtract x y = ok (.Ok out)) :
    Represents out (r - s) :=
  subtract_root_outward xr.1 ys.1 xr.2 ys.2 actual

private theorem sum_rep {x y out : Enclosure} {r s : ℚ} (xr : Represents x r)
    (ys : Represents y s) (actual : Enclosure.sum x y = ok (.Ok out)) :
    Represents out (r + s) :=
  sum_enclosure_outward xr.1 ys.1 xr.2 ys.2 actual

private theorem multiply_rep {x y out : Enclosure} {r s : ℚ} (xr : Represents x r)
    (ys : Represents y s) (actual : Enclosure.multiply x y = ok (.Ok out)) :
    Represents out (r * s) :=
  multiply_enclosure_outward xr.1 ys.1 xr.2 ys.2 actual

/-- The native sequence keeps the two signed differences, then applies the coefficient
and adds into the previous sum. -/
theorem add_term_outward {sum coefficient center back front out : Enclosure}
    {s k p b f : ℚ} (hs : Represents sum s) (hk : Represents coefficient k)
    (hp : Represents center p) (hb : Represents back b) (hf : Represents front f)
    (actual : add_laplacian_term sum coefficient center back front = ok (.Ok out)) :
    Represents out (s + k * ((p - b) + (p - f))) := by
  unfold add_laplacian_term at actual
  obtain ⟨status, backward, actual⟩ := bind_ok (Enclosure.subtract center back) _ _ actual
  cases status
  case Err reason => refused_at reason in actual
  case' Ok x => simp only [bind_tc_ok, branch_ok] at actual
  obtain ⟨status, forward, actual⟩ := bind_ok (Enclosure.subtract center front) _ _ actual
  cases status
  case Err reason => refused_at reason in actual
  case' Ok y => simp only [bind_tc_ok, branch_ok] at actual
  obtain ⟨status, added, actual⟩ := bind_ok (Enclosure.sum x y) _ _ actual
  cases status
  case Err reason => refused_at reason in actual
  case' Ok d => simp only [bind_tc_ok, branch_ok] at actual
  obtain ⟨status, multiplied, actual⟩ := bind_ok (Enclosure.multiply coefficient d) _ _ actual
  cases status
  case Err reason => refused_at reason in actual
  case' Ok v => simp only [bind_tc_ok, branch_ok] at actual
  exact sum_rep hs (multiply_rep hk
    (sum_rep (subtract_rep hp hb backward) (subtract_rep hp hf forward) added) multiplied) actual

private theorem array_read {T : Type} {n : Usize} (a : Array T n) (i : Usize)
    (inside : i.val < a.val.length) :
    Array.index_usize a i = ok (a.val[i.val]'inside) := by
  obtain ⟨v, called, same⟩ :=
    spec_imp_exists (Array.index_usize_spec a i (by simpa only [Array.length] using inside))
  simpa only [same] using called

private theorem axis_index_call (axis : Axis3) :
    cartesian.grid3.Axis3.index axis = ok (wordOfFin 3#usize (axisPosition axis)) := by
  cases axis <;> rfl

private theorem axis_slot (operator : PeriodicStokes3) (axis : Axis3) :
    (axisPosition axis).val < operator.inverse_spacing.val.length := by
  rw [operator.inverse_spacing.property]
  exact (axisPosition axis).isLt

/-- The original word retained in the operator's canonical component slot. -/
def inverseWord (operator : PeriodicStokes3) (axis : Axis3) : U64 :=
  (operator.inverse_spacing.val[(axisPosition axis).val]'(axis_slot operator axis)).bits

private theorem positive_decodes (word : F64) (decoded : binary64.Finite)
    (actual : positive_word word = ok (some decoded)) :
    binary64.Finite.from_bits word.bits = ok (some decoded) ∧ 0 < rationalWord word.bits := by
  unfold positive_word at actual
  have bits : core.f64.F64.to_bits word = ok word.bits := rfl
  simp only [bits, bind_tc_ok] at actual
  obtain ⟨status, called, rest⟩ := bind_ok (binary64.Finite.from_bits word.bits) _ _ actual
  cases status with
  | none => cases rest
  | some value =>
    have chosen :
        (if value.negative then none else
          if value.magnitude.significand != 0#u64 then some value else none) = some decoded := by
      change (do
        let choice ← (if value.negative then ok false else ok (value.magnitude.significand != 0#u64))
        core.bool.Bool.then_some choice value) = ok (some decoded) at rest
      by_cases negative : value.negative = true
      · simp [negative, core.bool.Bool.then_some] at rest
      · simp only [Bool.not_eq_true] at negative
        rw [negative] at rest ⊢
        simpa [core.bool.Bool.then_some] using rest
    by_cases negative : value.negative = true
    · simp [negative] at chosen
    · have sign : value.negative = false := Bool.eq_false_of_not_eq_true negative
      by_cases zero : value.magnitude.significand = 0#u64
      · simp [sign, zero] at chosen
      · simp [sign, zero] at chosen
        subst decoded
        refine ⟨called, ?_⟩
        have represented := decoded_signed word.bits value (finite_decoded_return _ _ called)
        have signValue : scaledFinite value = (scaledMagnitude value.magnitude : Int) := by
          simp [scaledFinite, sign]
        rw [rationalWord, ← represented, signValue]
        apply div_pos
        · have sigpos : 0 < value.magnitude.significand.val := by scalar_tac
          exact_mod_cast (Nat.mul_pos sigpos (Nat.pow_pos (by decide : 0 < (2 : Nat))))
        · positivity

/-- Successful coefficient evaluation squares the exact selected stored binary64 word. -/
theorem axis_coefficient_outward (operator : PeriodicStokes3) (axis : Axis3)
    (out : Enclosure) (actual : axis_coefficient operator axis = ok (.Ok out)) :
    0 < rationalWord (inverseWord operator axis) ∧
      Represents out (rationalWord (inverseWord operator axis) ^ 2) := by
  let word := operator.inverse_spacing.val[(axisPosition axis).val]'(axis_slot operator axis)
  have atIndex : Array.index_usize operator.inverse_spacing (wordOfFin 3#usize (axisPosition axis)) = ok word := by
    let index := wordOfFin 3#usize (axisPosition axis)
    have fits : index.val < operator.inverse_spacing.val.length := by
      simpa only [index, wordOfFin_val] using axis_slot operator axis
    simpa only [index, wordOfFin_val, word] using array_read operator.inverse_spacing index fits
  unfold axis_coefficient at actual
  simp only [axis_index_call, atIndex, bind_tc_ok] at actual
  obtain ⟨status, positiveCall, rest⟩ := bind_ok (positive_word word) _ _ actual
  cases status with
  | none => cases rest
  | some decoded =>
    simp only [option_some, bind_tc_ok, branch_ok] at rest
    obtain ⟨status, pointCall, rest⟩ := bind_ok (finite_point decoded) _ _ rest
    cases status
    case Err reason => refused_at reason in rest
    case' Ok point => simp only [bind_tc_ok, branch_ok] at rest
    obtain ⟨status, squareCall, rest⟩ := bind_ok (Enclosure.multiply point point) _ _ rest
    cases status
    case Err reason => refused_at reason in rest
    case' Ok square => simp only [bind_tc_ok, branch_ok] at rest
    have same : square = out := core.result.Result.Ok.inj (Result.ok.inj rest)
    subst out
    obtain ⟨decodedCall, isPositive⟩ := positive_decodes word decoded positiveCall
    obtain ⟨normal, lo, hi⟩ :=
      Navier.XPatchPressureStencilCapture.Binary64.finite_point_exact word.bits decoded point
        decodedCall pointCall
    have pointRepresents : Represents point (rationalWord word.bits) := ⟨normal, lo.le, hi.ge⟩
    refine ⟨isPositive, ?_⟩
    simpa only [inverseWord, word, pow_two] using multiply_rep pointRepresents pointRepresents squareCall

/-- The coefficient root follows the prepared candidate to its own velocity operator
and returns three outward inverse-spacing squares in its native order. -/
theorem laplacian_coefficients_outward (prepared : PreparedRadauTransport3)
    (out : Array Enclosure 3#usize) (actual : laplacian_coefficients prepared = ok (.Ok out)) :
    let op := prepared.candidate.velocity.operator
    ∃ x y z, out = Array.make 3#usize [x, y, z] ∧
      (0 < rationalWord (inverseWord op .X) ∧ Represents x (rationalWord (inverseWord op .X) ^ 2)) ∧
      (0 < rationalWord (inverseWord op .Y) ∧ Represents y (rationalWord (inverseWord op .Y) ^ 2)) ∧
      (0 < rationalWord (inverseWord op .Z) ∧ Represents z (rationalWord (inverseWord op .Z) ^ 2)) := by
  let op := prepared.candidate.velocity.operator
  unfold laplacian_coefficients at actual
  simp only [PreparedRadauTransport3.impl.candidate, cartesian.stokes3.StokesFrame3.impl.velocity,
    cartesian.stokes3.FaceVelocity3.impl.operator, bind_tc_ok] at actual
  obtain ⟨status, xCalled, actual⟩ := bind_ok (axis_coefficient prepared.candidate.velocity.operator .X) _ _ actual
  cases status
  case Err reason => refused_at reason in actual
  case' Ok x => simp only [bind_tc_ok, branch_ok] at actual
  obtain ⟨status, yCalled, actual⟩ := bind_ok (axis_coefficient prepared.candidate.velocity.operator .Y) _ _ actual
  cases status
  case Err reason => refused_at reason in actual
  case' Ok y => simp only [bind_tc_ok, branch_ok] at actual
  obtain ⟨status, zCalled, actual⟩ := bind_ok (axis_coefficient prepared.candidate.velocity.operator .Z) _ _ actual
  cases status
  case Err reason => refused_at reason in actual
  case' Ok z => simp only [bind_tc_ok, branch_ok] at actual
  exact ⟨x, y, z, (core.result.Result.Ok.inj (Result.ok.inj actual)).symm,
    axis_coefficient_outward op .X x xCalled, axis_coefficient_outward op .Y y yCalled,
    axis_coefficient_outward op .Z z zCalled⟩

/-- The supplier admits exactly one row per cell in each of its three slices. -/
structure FieldLengths (grid : Grid3) (fields : Fields) : Prop where
  endpoint : fields.endpoint.val.length = grid.layout.cells.val
  reference : fields.reference.val.length = grid.layout.cells.val
  dual : fields.dual.val.length = grid.layout.cells.val

def residualAt {grid : Grid3} {fields : Fields} (fit : FieldLengths grid fields)
    (cell : Cells grid.layout) : ℚ :=
  rationalWord (fields.endpoint.val[cell.val]'(by rw [fit.endpoint]; exact cell.isLt)).bits -
    rationalWord (fields.reference.val[cell.val]'(by rw [fit.reference]; exact cell.isLt))

def dualAt {grid : Grid3} {fields : Fields} (fit : FieldLengths grid fields)
    (cell : Cells grid.layout) : ℚ :=
  rationalWord (fields.dual.val[cell.val]'(by rw [fit.dual]; exact cell.isLt))

/-- The two output slots hold the residual field first and the scaled dual second. -/
def RepresentsPair (a : Array Enclosure 2#usize) (p w : ℚ) : Prop :=
  ∃ x y, a = Array.make 2#usize [x, y] ∧ Represents x p ∧ Represents y w

private theorem read_rep {grid : Grid3} {fields : Fields} (fit : FieldLengths grid fields)
    (cell : Cells grid.layout) (a : Array Enclosure 2#usize)
    (actual : Fields.read fields (wordOfFin grid.layout.cells cell) = ok (.Ok a)) :
    RepresentsPair a (residualAt fit cell) (dualAt fit cell) := by
  have hp : (wordOfFin grid.layout.cells cell).val < fields.endpoint.val.length := by
    simpa only [wordOfFin_val, fit.endpoint] using cell.isLt
  have hr : (wordOfFin grid.layout.cells cell).val < fields.reference.val.length := by
    simpa only [wordOfFin_val, fit.reference] using cell.isLt
  have hw : (wordOfFin grid.layout.cells cell).val < fields.dual.val.length := by
    simpa only [wordOfFin_val, fit.dual] using cell.isLt
  obtain ⟨p, w, exactly, np, pc, nw, wl, wh⟩ :=
    Navier.XPatchPressureStencilCapture.Read.read_encloses fields _ a hp hr hw actual
  refine ⟨p, w, exactly, ⟨np, ?_⟩, ⟨nw, ?_⟩⟩
  · simpa only [wordOfFin_val, residualAt] using pc
  · exact ⟨by simpa only [wordOfFin_val, dualAt] using wl.le,
      by simpa only [wordOfFin_val, dualAt] using wh.ge⟩

private theorem pair_first {T : Type} (x y : T) :
    Array.index_usize (Array.make 2#usize [x, y]) 0#usize = ok x := rfl

private theorem pair_second {T : Type} (x y : T) :
    Array.index_usize (Array.make 2#usize [x, y]) 1#usize = ok y := rfl

private theorem triple_first {T : Type} (x y z : T) :
    Array.index_usize (Array.make 3#usize [x, y, z]) 0#usize = ok x := rfl

private theorem triple_second {T : Type} (x y z : T) :
    Array.index_usize (Array.make 3#usize [x, y, z]) 1#usize = ok y := rfl

private theorem triple_third {T : Type} (x y z : T) :
    Array.index_usize (Array.make 3#usize [x, y, z]) 2#usize = ok z := rfl

private theorem zero_pair :
    RepresentsPair (Array.repeat 2#usize Enclosure.ZERO) 0 0 := by
  have norm : NormalizedWord Dyadic.ZERO.mantissa Dyadic.ZERO.exponent := by
    simp [Dyadic.ZERO, NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic.ZERO,
      NormalizedWord]
  have zero : value Dyadic.ZERO = 0 := by
    simp [Dyadic.ZERO, NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic.ZERO,
      value]
  have repr : Represents Enclosure.ZERO 0 := by
    unfold Enclosure.ZERO
    exact ⟨⟨norm, norm⟩, zero.le, zero.ge⟩
  exact ⟨Enclosure.ZERO, Enclosure.ZERO, rfl, repr, repr⟩

/-- One positive Laplacian contribution, using the actual backward and forward
source neighbors on the selected periodic axis. -/
def contribution (grid : Grid3) (admitted : AdmittedIntegerLayout grid.layout)
    (field : Cells grid.layout → ℚ) (cell : Cells grid.layout)
    (axis : Axis3) (coefficient : ℚ) : ℚ :=
  coefficient * ((field cell - field (neighbor grid.layout admitted axis false cell)) +
    (field cell - field (neighbor grid.layout admitted axis true cell)))

private theorem add_axis_outward {grid : Grid3} {fields : Fields} (fit : FieldLengths grid fields)
    (admitted : AdmittedIntegerLayout grid.layout) (cell : Cells grid.layout) (axis : Axis3)
    {coefficient : Enclosure} {k p w : ℚ} (representCoefficient : Represents coefficient k)
    {center accum out : Array Enclosure 2#usize}
    (centerRep : RepresentsPair center (residualAt fit cell) (dualAt fit cell))
    (accumRep : RepresentsPair accum p w)
    (actual : add_laplacian_axis grid fields (wordOfFin grid.layout.cells cell) axis coefficient
      center accum = ok (.Ok out)) :
    RepresentsPair out (p + contribution grid admitted (residualAt fit) cell axis k)
      (w + contribution grid admitted (dualAt fit) cell axis k) := by
  let index := wordOfFin grid.layout.cells cell
  let back := neighbor grid.layout admitted axis false cell
  let front := neighbor grid.layout admitted axis true cell
  have backCalled : Grid3.neighbor grid index axis false =
      ok (some (wordOfFin grid.layout.cells back)) :=
    neighbor_source grid.layout admitted axis false cell
  have frontCalled : Grid3.neighbor grid index axis true =
      ok (some (wordOfFin grid.layout.cells front)) :=
    neighbor_source grid.layout admitted axis true cell
  obtain ⟨pc, wc, rfl, pcRep, wcRep⟩ := centerRep
  obtain ⟨ps, ws, rfl, psRep, wsRep⟩ := accumRep
  change add_laplacian_axis grid fields index axis coefficient _ _ = _ at actual
  unfold add_laplacian_axis at actual
  simp only [pair_first, pair_second, bind_tc_ok, backCalled, option_some, branch_ok] at actual
  obtain ⟨status, bCall, actual⟩ := bind_ok (Fields.read fields (wordOfFin grid.layout.cells back)) _ _ actual
  cases status
  case Err reason => refused_at reason in actual
  case' Ok b => simp only [bind_tc_ok, branch_ok] at actual
  obtain ⟨pb, wb, rfl, pbRep, wbRep⟩ := read_rep fit back b bCall
  simp only [pair_first, pair_second, bind_tc_ok, frontCalled, option_some, branch_ok] at actual
  obtain ⟨status, fCall, actual⟩ := bind_ok (Fields.read fields (wordOfFin grid.layout.cells front)) _ _ actual
  cases status
  case Err reason => refused_at reason in actual
  case' Ok f => simp only [bind_tc_ok, branch_ok] at actual
  obtain ⟨pf, wf, rfl, pfRep, wfRep⟩ := read_rep fit front f fCall
  simp only [pair_first, pair_second, bind_tc_ok] at actual
  obtain ⟨status, rCall, actual⟩ := bind_ok (add_laplacian_term ps coefficient pc pb pf) _ _ actual
  cases status
  case Err reason => refused_at reason in actual
  case' Ok r => simp only [bind_tc_ok, branch_ok] at actual
  obtain ⟨status, dCall, actual⟩ := bind_ok (add_laplacian_term ws coefficient wc wb wf) _ _ actual
  cases status
  case Err reason => refused_at reason in actual
  case' Ok d => simp only [bind_tc_ok, branch_ok] at actual
  exact ⟨r, d, (core.result.Result.Ok.inj (Result.ok.inj actual)).symm,
    add_term_outward psRep representCoefficient pcRep pbRep pfRep rCall,
    add_term_outward wsRep representCoefficient wcRep wbRep wfRep dCall⟩

def stencil (grid : Grid3) (admitted : AdmittedIntegerLayout grid.layout)
    (coefficient : Axis3 → ℚ) (field : Cells grid.layout → ℚ) (cell : Cells grid.layout) : ℚ :=
  contribution grid admitted field cell .X (coefficient .X) +
    contribution grid admitted field cell .Y (coefficient .Y) +
    contribution grid admitted field cell .Z (coefficient .Z)

/-- The emitted scan performs one center read, followed by the two signed
periodic field updates on X, Y, and Z in that order. -/
theorem laplacians_outward {grid : Grid3} {fields : Fields} (fit : FieldLengths grid fields)
    (admitted : AdmittedIntegerLayout grid.layout) (cell : Cells grid.layout)
    (coefficient : Axis3 → ℚ) {x y z : Enclosure}
    (xRep : Represents x (coefficient .X)) (yRep : Represents y (coefficient .Y))
    (zRep : Represents z (coefficient .Z)) (out : Array Enclosure 2#usize)
    (actual : laplacians grid (Array.make 3#usize [x, y, z]) fields
      (wordOfFin grid.layout.cells cell) = ok (.Ok out)) :
    RepresentsPair out (stencil grid admitted coefficient (residualAt fit) cell)
      (stencil grid admitted coefficient (dualAt fit) cell) := by
  let index := wordOfFin grid.layout.cells cell
  change laplacians grid _ fields index = _ at actual
  unfold laplacians at actual
  simp only [triple_first, triple_second, triple_third, bind_tc_ok] at actual
  obtain ⟨status, centerCall, actual⟩ := bind_ok (Fields.read fields index) _ _ actual
  cases status
  case Err reason => refused_at reason in actual
  case' Ok center => simp only [bind_tc_ok, branch_ok] at actual
  have centerRep := read_rep fit cell center centerCall
  obtain ⟨status, xCall, actual⟩ := bind_ok (add_laplacian_axis grid fields index .X x center (Array.repeat 2#usize Enclosure.ZERO)) _ _ actual
  cases status
  case Err reason => refused_at reason in actual
  case' Ok a => simp only [bind_tc_ok, branch_ok] at actual
  have aRep := add_axis_outward fit admitted cell .X xRep centerRep zero_pair xCall
  obtain ⟨status, yCall, actual⟩ := bind_ok (add_laplacian_axis grid fields index .Y y center a) _ _ actual
  cases status
  case Err reason => refused_at reason in actual
  case' Ok b => simp only [bind_tc_ok, branch_ok] at actual
  have bRep := add_axis_outward fit admitted cell .Y yRep centerRep aRep yCall
  have cRep := add_axis_outward fit admitted cell .Z zRep centerRep bRep actual
  simpa only [stencil, zero_add] using cRep

/-- Both returned enclosures use the grid and original coefficient words of
one prepared candidate. The accompanying field coverage and successful calls
are explicit premises. -/
theorem prepared_laplacians_outward (prepared : PreparedRadauTransport3) (fields : Fields)
    (fit : FieldLengths prepared.candidate.velocity.operator.grid fields)
    (admitted : AdmittedIntegerLayout prepared.candidate.velocity.operator.grid.layout)
    (cell : Cells prepared.candidate.velocity.operator.grid.layout)
    (coefficients : Array Enclosure 3#usize) (out : Array Enclosure 2#usize)
    (coefficientsCalled : laplacian_coefficients prepared = ok (.Ok coefficients))
    (stencilCalled : laplacians prepared.candidate.velocity.operator.grid coefficients fields
      (wordOfFin prepared.candidate.velocity.operator.grid.layout.cells cell) = ok (.Ok out)) :
    let op := prepared.candidate.velocity.operator
    let c := fun axis => rationalWord (inverseWord op axis) ^ 2
    RepresentsPair out (stencil op.grid admitted c (residualAt fit) cell)
      (stencil op.grid admitted c (dualAt fit) cell) := by
  obtain ⟨x, y, z, rfl, xRep, yRep, zRep⟩ :=
    laplacian_coefficients_outward prepared coefficients coefficientsCalled
  exact laplacians_outward fit admitted cell _ xRep.2 yRep.2 zRep.2 out stencilCalled
end

end Navier.XPatchPressureLaplacianCapture

/-- info: 'Navier.XPatchPressureLaplacianCapture.add_term_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureLaplacianCapture.add_term_outward

/-- info: 'Navier.XPatchPressureLaplacianCapture.laplacian_coefficients_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureLaplacianCapture.laplacian_coefficients_outward

/-- info: 'Navier.XPatchPressureLaplacianCapture.prepared_laplacians_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureLaplacianCapture.prepared_laplacians_outward
