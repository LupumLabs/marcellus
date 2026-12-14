import Navier.JunctionContinuation.Contact
import Navier.JunctionContinuation.NamedTrace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Cast.Order

/-! Exact junction on the 4 × 2 × 2 mask with both end planes open.

The rational face rule is the mathematical interpretation of the native finite-volume
rows at unit speed and spacing. The witness checks this graph directly. Connecting
arbitrary production words and enclosures to it requires the existing field bridge. -/

namespace Navier.JunctionContinuation.OpenOutlet

open Set
open Navier.FirstGateTransferSource (AffineFlow)
open Navier.FirstGateTransferSource.AffineFlow (directed)

abbrev Cell := ℤ × ℤ × ℤ

inductive Axis where
  | x | y | z

def Axis.coord (axis : Axis) (i : Cell) : ℤ :=
  match axis with
  | .x => i.1
  | .y => i.2.1
  | .z => i.2.2

def Axis.shift (axis : Axis) (i : Cell) (step : ℤ) : Cell :=
  match axis with
  | .x => (i.1 + step, i.2)
  | .y => (i.1, i.2.1 + step, i.2.2)
  | .z => (i.1, i.2.1, i.2.2 + step)

def fluid (i : Cell) : Bool :=
  decide (0 ≤ i.1 ∧ i.1 < 4 ∧ 0 ≤ i.2.1 ∧ i.2.1 < 2 ∧
    0 ≤ i.2.2 ∧ i.2.2 < 2 ∧ (i.1 ≠ 2 ∨ i.2.1 ≠ i.2.2))

def correction (i : Cell) : ℚ :=
  match i.1 with
  | 0 => if i.2.1 = i.2.2 then -29 / 12 else -7 / 3
  | 1 => if i.2.1 = i.2.2 then -31 / 12 else -13 / 6
  | 2 => -7 / 6
  | 3 => if i.2.1 = i.2.2 then 1 / 6 else -1 / 6
  | _ => 0

def outward (i : Cell) (axis : Axis) (step : ℤ) : ℚ :=
  let j := axis.shift i step
  if fluid j then (j.1 - i.1 : ℤ) + correction j - correction i
  else if j.1 = -1 then -1
  else if j.1 = 4 then 1 - 2 * correction i
  else 0

def balance (i : Cell) : ℚ :=
  outward i .x (-1) + outward i .x 1 + outward i .y (-1) +
    outward i .y 1 + outward i .z (-1) + outward i .z 1

def cell (x : Fin 4) (y z : Fin 2) : Cell :=
  (x.val, y.val, z.val)

theorem both_openings_fluid :
    ∀ y z : Fin 2, fluid (cell 0 y z) = true ∧ fluid (cell 3 y z) = true := by
  decide

theorem exact_zero_residual :
    ∀ (x : Fin 4) (y z : Fin 2), fluid (cell x y z) = true → balance (cell x y z) = 0 := by
  decide +kernel

private def adjacent (i j : Cell) : Bool :=
  (i.1 - j.1).natAbs + (i.2.1 - j.2.1).natAbs + (i.2.2 - j.2.2).natAbs == 1

private def outletRoute (i : Cell) : List Cell :=
  let (x, y, z) := i
  if x = 3 then [i]
  else if x = 2 then [i, (3, y, z)]
  else
    let across := if y = z then 1 - z else z
    let downstream := [(1, y, across), (2, y, across), (3, y, across)]
    let fromMiddle := if z = across then downstream else (1, y, z) :: downstream
    if x = 0 then i :: fromMiddle else fromMiddle

private def reachesOutlet (route : List Cell) : Bool :=
  match route.getLast? with
  | none => false
  | some outlet => decide (outlet.1 = 3) && route.all fluid &&
      (route.zip route.tail).all (fun (i, j) => adjacent i j)

theorem every_fluid_cell_reaches_outlet :
    ∀ (x : Fin 4) (y z : Fin 2), fluid (cell x y z) = true →
      (outletRoute (cell x y z)).head? = some (cell x y z) ∧
        reachesOutlet (outletRoute (cell x y z)) = true := by
  decide

theorem correction_symmetric_yz :
    ∀ (x : Fin 4) (y z : Fin 2), correction (cell x y z) = correction (cell x z y) := by
  decide +kernel

noncomputable section

def mode (i : Cell) (axis : Axis) : AffineFlow :=
  let lower : ℝ := axis.coord i
  AffineFlow.ofEndpoints lower (lower + 1) (-(outward i axis (-1) : ℝ)) (outward i axis 1 : ℝ)

def sw : Cell := (1, 0, 0)
def se : Cell := (1, 1, 0)
def nw : Cell := (1, 0, 1)
def ne : Cell := (1, 1, 1)

private def diagonalX : AffineFlow := ⟨5 / 3, -5 / 6⟩
private def offDiagonalX : AffineFlow := ⟨1 / 3, 5 / 6⟩
private def approachT : AffineFlow := ⟨0, 5 / 12⟩
private def departingHigh : AffineFlow := ⟨5 / 6, -5 / 12⟩
private def departingLow : AffineFlow := ⟨0, -5 / 12⟩
private def oppositeT : AffineFlow := ⟨-5 / 6, 5 / 12⟩

private theorem sw_x : mode sw .x = diagonalX := by
  norm_num [mode, sw, diagonalX, Axis.coord, Axis.shift, AffineFlow.ofEndpoints,
      outward, fluid, correction]

private theorem ne_x : mode ne .x = diagonalX := by
  norm_num [mode, ne, diagonalX, Axis.coord, Axis.shift, AffineFlow.ofEndpoints,
      outward, fluid, correction]

private theorem se_x : mode se .x = offDiagonalX := by
  norm_num [mode, se, offDiagonalX, Axis.coord, Axis.shift, AffineFlow.ofEndpoints,
      outward, fluid, correction]

private theorem nw_x : mode nw .x = offDiagonalX := by
  norm_num [mode, nw, offDiagonalX, Axis.coord, Axis.shift, AffineFlow.ofEndpoints,
      outward, fluid, correction]

private theorem sw_y : mode sw .y = approachT := by
  norm_num [mode, sw, approachT, Axis.coord, Axis.shift, AffineFlow.ofEndpoints,
      outward, fluid, correction]

private theorem sw_z : mode sw .z = approachT := by
  norm_num [mode, sw, approachT, Axis.coord, Axis.shift, AffineFlow.ofEndpoints,
      outward, fluid, correction]

private theorem se_y : mode se .y = departingHigh := by
  norm_num [mode, se, departingHigh, Axis.coord, Axis.shift, AffineFlow.ofEndpoints,
      outward, fluid, correction]

private theorem se_z : mode se .z = departingLow := by
  norm_num [mode, se, departingLow, Axis.coord, Axis.shift, AffineFlow.ofEndpoints,
      outward, fluid, correction]

private theorem nw_y : mode nw .y = departingLow := by
  norm_num [mode, nw, departingLow, Axis.coord, Axis.shift, AffineFlow.ofEndpoints,
      outward, fluid, correction]

private theorem nw_z : mode nw .z = departingHigh := by
  norm_num [mode, nw, departingHigh, Axis.coord, Axis.shift, AffineFlow.ofEndpoints,
      outward, fluid, correction]

private theorem ne_y : mode ne .y = oppositeT := by
  norm_num [mode, ne, oppositeT, Axis.coord, Axis.shift, AffineFlow.ofEndpoints,
      outward, fluid, correction]

private theorem ne_z : mode ne .z = oppositeT := by
  norm_num [mode, ne, oppositeT, Axis.coord, Axis.shift, AffineFlow.ofEndpoints,
      outward, fluid, correction]

theorem axial_floor_on_all_four_sectors {x : ℝ} (strip : x ∈ Icc (9 / 8) (7 / 4)) :
    5 / 24 ≤ (mode sw .x).rate x ∧ 5 / 24 ≤ (mode se .x).rate x ∧
    5 / 24 ≤ (mode nw .x).rate x ∧ 5 / 24 ≤ (mode ne .x).rate x := by
  rw [sw_x, se_x, nw_x, ne_x]
  unfold diagonalX offDiagonalX AffineFlow.rate
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [strip.1, strip.2]

def sectorCell : Sector → Cell
  | (false, false) => sw
  | (true, false) => se
  | (false, true) => nw
  | (true, true) => ne

/-- The actual slab traces translated to the common contact at y=z=1. -/
def square : Square where
  yNormal z := (mode (sectorCell (false, z)) .y).rate 1
  zNormal y := (mode (sectorCell (y, false)) .z).rate 1
  ySlope s := (mode (sectorCell s) .y).slope
  zSlope s := (mode (sectorCell s) .z).slope

@[simp] theorem y_normal (side : Bool) :
    square.yNormal side = if side then -5 / 12 else 5 / 12 := by
  cases side <;>
    norm_num [square, sectorCell, sw_y, nw_y, approachT, departingLow, AffineFlow.rate]

@[simp] theorem z_normal (side : Bool) :
    square.zNormal side = if side then -5 / 12 else 5 / 12 := by
  cases side <;>
    norm_num [square, sectorCell, sw_z, se_z, approachT, departingLow, AffineFlow.rate]

/-- Both views of each shared normal match, so the translated model uses the graph lanes. -/
theorem translated_modes (s : Sector) :
    square.flowY s = ⟨(mode (sectorCell s) .y).rate 1, (mode (sectorCell s) .y).slope⟩ ∧
    square.flowZ s = ⟨(mode (sectorCell s) .z).rate 1, (mode (sectorCell s) .z).slope⟩ := by
  rcases s with ⟨y, z⟩
  cases y <;> cases z <;>
    norm_num [Square.flowY, Square.flowZ, square, sectorCell,
      sw_y, sw_z, se_y, se_z, nw_y, nw_z, ne_y, ne_z,
      AffineFlow.rate, approachT, departingHigh, departingLow, oppositeT]

theorem nonzero_normals : square.Nonzero := by
  constructor <;> intro side <;> cases side <;> norm_num

theorem held_potential_compatible : square.PotentialCompatible := by
  apply Square.potentialCompatible_of_potential square (fun s => (correction (sectorCell s) : ℝ) + 1)
  · intro side
    cases side <;> norm_num [sectorCell, correction, sw, se, nw, ne]
  · intro side
    cases side <;> norm_num [sectorCell, correction, sw, se, nw, ne]

theorem strict_successors (s : Sector) :
    square.StrictInward s ↔ s = (true, false) ∨ s = (false, true) := by
  rcases s with ⟨y, z⟩
  cases y <;> cases z <;> norm_num [Square.StrictInward, directed]

def junctionTime : ℝ := (12 / 5) * Real.log (4 / 3)
def finishDelay : ℝ := (6 / 5) * Real.log (1376 / 1221)

def start : Axis → ℝ
  | .x => 9 / 8
  | .y | .z => 3 / 4

def junction : Axis → ℝ
  | .x => 193 / 128
  | .y | .z => 1

def approach (axis : Axis) (time : ℝ) : ℝ := (mode sw axis).evolve (start axis) time

def departure (i : Cell) (axis : Axis) (time : ℝ) : ℝ :=
  (mode i axis).evolve (junction axis) time

theorem junction_time_bounded : junctionTime ∈ Ioo (1 / 2) (7 / 8) := by
  have lower := Real.one_sub_inv_le_log_of_pos (x := (4 / 3 : ℝ)) (by norm_num)
  have upper := Real.log_le_sub_one_of_pos (x := (4 / 3 : ℝ)) (by norm_num)
  norm_num at lower upper
  unfold junctionTime
  exact ⟨by linarith, by linarith⟩

theorem finish_by_horizon : 0 < finishDelay ∧ junctionTime + finishDelay < 1 := by
  have positive := Real.log_pos (x := (1376 / 1221 : ℝ)) (by norm_num)
  have incoming := Real.log_le_sub_one_of_pos (x := (4 / 3 : ℝ)) (by norm_num)
  have delay := Real.log_le_sub_one_of_pos (x := (1376 / 1221 : ℝ)) (by norm_num)
  unfold junctionTime finishDelay
  exact ⟨by linarith, by linarith⟩

private theorem junction_transverse_exponential :
    Real.exp ((5 / 12) * junctionTime) = 4 / 3 := by
  rw [show (5 / 12 : ℝ) * junctionTime = Real.log (4 / 3) by unfold junctionTime; ring]
  exact Real.exp_log (by norm_num)

private theorem junction_axial_exponential :
    Real.exp (-(5 / 6) * junctionTime) = 9 / 16 := by
  rw [show -(5 / 6 : ℝ) * junctionTime =
    -((5 / 12) * junctionTime + (5 / 12) * junctionTime) by ring,
    Real.exp_neg, Real.exp_add, junction_transverse_exponential]
  norm_num

private theorem approach_axial (t : ℝ) :
    approach .x t = 2 - (7 / 8) * Real.exp (-(5 / 6) * t) := by
  simp [approach, sw_x, start, diagonalX, AffineFlow.evolve, AffineFlow.rate]
  ring_nf

private theorem approach_y (t : ℝ) :
    approach .y t = (3 / 4) * Real.exp ((5 / 12) * t) := by
  simp [approach, sw_y, start, approachT, AffineFlow.evolve, AffineFlow.rate]
  ring_nf

private theorem approach_z (t : ℝ) : approach .z t = approach .y t := by
  simp [approach, sw_z, sw_y, start]

theorem reaches_junction : ∀ axis, approach axis junctionTime = junction axis := by
  intro axis
  cases axis
  · rw [approach_axial, junction_axial_exponential]
    norm_num [junction]
  · rw [approach_y, junction_transverse_exponential]
    norm_num [junction]
  · exact (approach_z junctionTime).trans (by
      rw [approach_y, junction_transverse_exponential]
      norm_num [junction])

theorem y_first_contact : (mode sw .y).FirstContact (3 / 4) 1 true junctionTime := by
  apply first_contact_of_positive_rate
  · exact (by norm_num : (0 : ℝ) < 1 / 2).trans junction_time_bounded.1
  · norm_num [directed, sw_y, approachT, AffineFlow.rate]
  · exact reaches_junction .y

theorem z_first_contact : (mode sw .z).FirstContact (3 / 4) 1 true junctionTime := by
  simpa only [sw_z, sw_y] using y_first_contact

/-- Positive-width brackets supply enclosures. Equal affine motion supplies the junction. -/
theorem common_first_contact_in_positive_width_brackets {ty tz : ℝ}
    (hy : (mode sw .y).FirstContact (3 / 4) 1 true ty)
    (hz : (mode sw .z).FirstContact (3 / 4) 1 true tz) :
    ty = tz ∧ ty = junctionTime ∧ ty ∈ Ioo (1 / 2) (7 / 8) ∧
      tz ∈ Ioo (1 / 2) (7 / 8) := by
  have equal : ty = tz := same_first_contact_of_same_motion
    (by rw [sw_y, sw_z]) (by rw [sw_y, sw_z]) rfl hy hz
  have time := AffineFlow.firstContact_unique hy y_first_contact
  exact ⟨equal, time, time.symm ▸ junction_time_bounded,
    (equal.symm.trans time).symm ▸ junction_time_bounded⟩


private theorem evolve_increasing {flow : AffineFlow} {initial : ℝ}
    (initialRate : 0 < flow.rate initial) : StrictMono (flow.evolve initial) := by
  have increasing := AffineFlow.strictMono_error_of_rate_pos (start := initial) (target := 0)
    (positive := true) (by simpa [directed] using initialRate)
  intro s t before
  simpa [AffineFlow.error, directed] using increasing before

/-- The first contact is genuinely on the interior edge in the fluid middle layer. -/
theorem approach_before_junction {t : ℝ} (before : t ∈ Ico 0 junctionTime) :
    approach .x t ∈ Ico (9 / 8) (193 / 128) ∧
    approach .y t ∈ Ioo 0 1 ∧ approach .z t ∈ Ioo 0 1 := by
  have increasing : StrictMono (approach .x) := by
    apply evolve_increasing
    norm_num [sw_x, start, diagonalX, AffineFlow.rate]
  have xZero : approach .x 0 = 9 / 8 := by simp [approach, start]
  have xJunction : approach .x junctionTime = 193 / 128 := reaches_junction .x
  have yPositive : 0 < approach .y t := by
    rw [approach_y]
    exact mul_pos (by norm_num) (Real.exp_pos _)
  have yBefore : approach .y t < 1 := by
    have h := y_first_contact.before_target t before
    simpa [approach, start, AffineFlow.error, directed, sub_neg] using h
  rw [approach_z]
  exact ⟨⟨xZero ▸ increasing.monotone before.1, xJunction ▸ increasing before.2⟩,
    ⟨yPositive, yBefore⟩, ⟨yPositive, yBefore⟩⟩

private theorem finish_exponential :
    Real.exp ((5 / 6) * finishDelay) = 1376 / 1221 := by
  rw [show (5 / 6 : ℝ) * finishDelay = Real.log (1376 / 1221) by unfold finishDelay; ring]
  exact Real.exp_log (by norm_num)

private theorem se_axial (t : ℝ) :
    departure se .x t = -(2 / 5) + (1221 / 640) * Real.exp ((5 / 6) * t) := by
  simp [departure, se_x, junction, offDiagonalX, AffineFlow.evolve, AffineFlow.rate]
  ring_nf

private theorem se_high (t : ℝ) : departure se .y t = 2 - Real.exp (-(5 / 12 : ℝ) * t) := by
  simp [departure, se_y, junction, departingHigh, AffineFlow.evolve, AffineFlow.rate]
  ring_nf

private theorem se_low (t : ℝ) : departure se .z t = Real.exp (-(5 / 12 : ℝ) * t) := by
  simp [departure, se_z, junction, departingLow, AffineFlow.evolve, AffineFlow.rate]
  ring_nf

theorem departure_exchange (t : ℝ) :
    departure nw .x t = departure se .x t ∧ departure nw .y t = departure se .z t ∧
      departure nw .z t = departure se .y t := by
  simp [departure, junction, nw_x, se_x, nw_y, nw_z, se_y, se_z]

theorem se_first_finish :
    (mode se .x).FirstContact (junction .x) (7 / 4) true finishDelay := by
  apply first_contact_of_positive_rate finish_by_horizon.1
  · norm_num [se_x, junction, offDiagonalX, AffineFlow.rate, directed]
  · change departure se .x finishDelay = 7 / 4
    rw [se_axial, finish_exponential]
    norm_num

theorem nw_first_finish :
    (mode nw .x).FirstContact (junction .x) (7 / 4) true finishDelay := by
  simpa only [nw_x, se_x] using se_first_finish

/-- Both branches stay in their actual cells for every positive time through finish. -/
theorem se_through_finish {t : ℝ} (through : t ∈ Ioc 0 finishDelay) :
    departure se .x t ∈ Ioc (193 / 128) (7 / 4) ∧
    departure se .y t ∈ Ioo 1 2 ∧ departure se .z t ∈ Ioo 0 1 := by
  have increasing : StrictMono (departure se .x) := by
    apply evolve_increasing
    norm_num [se_x, junction, offDiagonalX, AffineFlow.rate]
  have xZero : departure se .x 0 = 193 / 128 := by simp [departure, junction]
  have xFinish : departure se .x finishDelay = 7 / 4 :=
    ((mode se .x).error_eq_zero_iff _ _ _ _).1 se_first_finish.at_target
  have lo := Real.exp_pos (-(5 / 12 : ℝ) * t)
  have hi : Real.exp (-(5 / 12 : ℝ) * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith [through.1])
  rw [se_high, se_low]
  exact ⟨⟨xZero ▸ increasing through.1, xFinish ▸ increasing.monotone through.2⟩,
    ⟨by linarith, by linarith⟩, ⟨lo, hi⟩⟩

theorem nw_through_finish {t : ℝ} (through : t ∈ Ioc 0 finishDelay) :
    departure nw .x t ∈ Ioc (193 / 128) (7 / 4) ∧
    departure nw .y t ∈ Ioo 0 1 ∧ departure nw .z t ∈ Ioo 1 2 := by
  obtain ⟨axial, lower, upper⟩ := departure_exchange t
  obtain ⟨hx, hy, hz⟩ := se_through_finish through
  rw [axial, lower, upper]
  exact ⟨hx, hz, hy⟩

theorem outgoing_germs_distinct {t : ℝ} (through : t ∈ Ioc 0 finishDelay) :
    departure nw .y t < departure se .y t :=
  (nw_through_finish through).2.1.2.trans (se_through_finish through).2.1.1

theorem approach_derivative (axis : Axis) (t : ℝ) :
    HasDerivAt (approach axis) ((mode sw axis).rate (approach axis t)) t :=
  (mode sw axis).hasDerivAt_evolve_rate (start axis) t

theorem departure_derivative (i : Cell) (axis : Axis) (t : ℝ) :
    HasDerivAt (departure i axis) ((mode i axis).rate (departure i axis t)) t :=
  (mode i axis).hasDerivAt_evolve_rate (junction axis) t

@[simp] theorem departure_entrance (i : Cell) (axis : Axis) :
    departure i axis 0 = junction axis := by
  simp [departure]

theorem outgoing_axial_margin {t : ℝ} (through : t ∈ Ioc 0 finishDelay) :
    5 / 24 ≤ (mode se .x).rate (departure se .x t) ∧
      5 / 24 ≤ (mode nw .x).rate (departure nw .x t) := by
  have swath : departure se .x t ∈ Icc (9 / 8) (7 / 4) := by
    have inside := (se_through_finish through).1
    exact ⟨by linarith [inside.1], inside.2⟩
  have floors := axial_floor_on_all_four_sectors swath
  rw [(departure_exchange t).1]
  exact ⟨floors.2.1, floors.2.2.1⟩

theorem translated_evolutions (s : Sector) (t : ℝ) :
    (square.flowY s).evolve 0 t = departure (sectorCell s) .y t - 1 ∧
    (square.flowZ s).evolve 0 t = departure (sectorCell s) .z t - 1 := by
  have shift (flow : AffineFlow) :
      (AffineFlow.mk (flow.rate 1) flow.slope).evolve 0 t = flow.evolve 1 t - 1 := by
    rw [AffineFlow.evolve_eq_phi, AffineFlow.evolve_eq_phi]
    simp [AffineFlow.rate]
  rw [(translated_modes s).1, (translated_modes s).2]
  exact ⟨shift _, shift _⟩

/-- The graph's two strict successors both give admitted named traces. -/
theorem named_trace_for_successor {s : Sector} (passing : square.StrictInward s) :
    NamedTrace square (fun t => departure (sectorCell s) .y t - 1)
      (fun t => departure (sectorCell s) .z t - 1) finishDelay := by
  have y := funext (fun t => (translated_evolutions s t).1)
  have z := funext (fun t => (translated_evolutions s t).2)
  rw [← y, ← z]
  exact Square.namedTrace_of_strictInward passing finish_by_horizon.1

/-- Every named trace through the contact agrees initially with one of the actual graph arcs. -/
theorem named_trace_has_graph_germ {y z : ℝ → ℝ} {duration : ℝ}
    (path : NamedTrace square y z duration) :
    ∃ s : Sector, (s = (true, false) ∨ s = (false, true)) ∧
      ∃ stop ∈ Ioc 0 duration,
        ∀ t ∈ Icc 0 stop, y t + 1 = departure (sectorCell s) .y t ∧
          z t + 1 = departure (sectorCell s) .z t := by
  obtain ⟨s, ⟨passing, germ⟩, _⟩ := path.germ nonzero_normals held_potential_compatible
  obtain ⟨stop, inTime, _, agreement⟩ := germ
  refine ⟨s, (strict_successors s).mp passing, stop, inTime, ?_⟩
  intro t ht
  obtain ⟨hy, hz⟩ := agreement t ht
  obtain ⟨ey, ez⟩ := translated_evolutions s t
  exact ⟨by linarith, by linarith⟩

def lateralNW : ℝ := Real.exp (-(5 / 12 : ℝ) * finishDelay)

theorem finish_lateral_coordinates :
    departure nw .y finishDelay = lateralNW ∧ departure se .y finishDelay = 2 - lateralNW := by
  rw [(departure_exchange finishDelay).2.1, se_low, se_high, lateralNW]
  exact ⟨rfl, rfl⟩

theorem lateralNW_square : lateralNW ^ 2 = 1221 / 1376 := by
  rw [lateralNW, pow_two, ← Real.exp_add,
    show -(5 / 12 : ℝ) * finishDelay + -(5 / 12 : ℝ) * finishDelay =
      -((5 / 6) * finishDelay) by ring,
    Real.exp_neg, finish_exponential]
  norm_num

theorem lateralNW_gate_bounds : 3 / 4 < lateralNW ∧ lateralNW < 1 := by
  have positive : 0 < lateralNW := Real.exp_pos _
  have upper : lateralNW < 1 := by
    apply Real.exp_lt_one_iff.mpr
    linarith [finish_by_horizon.1]
  refine ⟨?_, upper⟩
  by_contra! lower
  have squared := mul_le_mul lower lower positive.le (by norm_num : (0 : ℝ) ≤ 3 / 4)
  nlinarith [lateralNW_square]

theorem broad_gate_hits_both :
    departure se .y finishDelay ∈ Icc (3 / 4) (5 / 4) ∧
      departure nw .y finishDelay ∈ Icc (3 / 4) (5 / 4) := by
  rw [finish_lateral_coordinates.1, finish_lateral_coordinates.2]
  obtain ⟨lower, upper⟩ := lateralNW_gate_bounds
  exact ⟨⟨by linarith, by linarith⟩, ⟨lower.le, by linarith⟩⟩

theorem narrow_gate_hit_and_low_miss :
    departure se .y finishDelay ∈ Icc 1 (3 / 2) ∧ departure nw .y finishDelay < 1 := by
  rw [finish_lateral_coordinates.1, finish_lateral_coordinates.2]
  obtain ⟨lower, upper⟩ := lateralNW_gate_bounds
  exact ⟨⟨by linarith, by linarith⟩, upper⟩

end

end Navier.JunctionContinuation.OpenOutlet
