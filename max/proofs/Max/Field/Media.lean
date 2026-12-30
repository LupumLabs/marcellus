import Max.Generated.FieldMediaSource
import Max.Field.Flux
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! The constitutive coefficients of an ordered stencil in exact arithmetic. -/

namespace Max.Field.Media

open Aeneas Aeneas.Std Result
open MaxFieldMediaSource.field

set_option autoImplicit false
noncomputable section

private def copyReal : core.marker.Copy ℝ := ⟨{ clone := ok }⟩
private def fromByte : core.convert.From ℝ U8 := ⟨fun n => ok n.val⟩
private def plus : MaxFieldMediaSource.core.ops.arith.Add ℝ ℝ ℝ := ⟨fun a b => ok (a + b)⟩
private def times : MaxFieldMediaSource.core.ops.arith.Mul ℝ ℝ ℝ := ⟨fun a b => ok (a * b)⟩
private def ratio : MaxFieldMediaSource.core.ops.arith.Div ℝ ℝ ℝ := ⟨fun a b => ok (a / b)⟩
private def applyReal : core.ops.function.FnOnce (ℝ → ℝ) ℝ ℝ := ⟨fun f x => ok (f x)⟩

structure Material where
  ε : ℝ
  μ : ℝ
  σ : ℝ
  dielectric : 0 < ε
  magnetic : 0 < μ
  passive : 0 ≤ σ

/-- Each missing opposite cell gives a sheet with this normal spacing.
Repeated incidences of the same periodic cell are counted separately. -/
structure Incident extends Material where
  widths : List { h : ℝ // 0 < h }

def sheet (m : Material) (s : ℝ) (h : { h : ℝ // 0 < h }) : Result ℝ := do
  let y ← domain.admittance fromByte ratio times applyReal m.ε m.μ Real.sqrt
  media.edge_sheet fromByte plus times ratio s y h.val

def addCell (v : ℝ × ℝ × ℝ) (c : Incident) : Result (ℝ × ℝ × ℝ) := do
  let (ε, σ) ← media.edge_cell copyReal fromByte plus times ratio (v.1, v.2.1) c.ε c.σ
  let s ← c.widths.foldlM (sheet c.toMaterial) v.2.2
  ok (ε, σ, s)

def prepare (xs : List Incident) (dt old curl current : ℝ) : Result (Energy.Edge × ℝ) := do
  let (ε, σ, s) ← xs.foldlM addCell (0, 0, 0)
  let (store, load) ← media.edge_weights copyReal fromByte plus times ratio ε σ s dt
  ok (⟨store, σ, s, old, curl, current⟩, load)

def face (xs : List Material) (r : ℝ) : Result ℝ :=
  xs.foldlM (fun acc c => media.face_cell fromByte plus ratio acc c.μ) r

def conductance (m : Material) (h : { h : ℝ // 0 < h }) : ℝ :=
  Real.sqrt (m.ε / m.μ) / (2 * h.val)

def sheets (c : Incident) : ℝ := (c.widths.map (conductance c.toMaterial)).sum

private theorem sheets_exact (m : Material) (ws : List { h : ℝ // 0 < h }) (s : ℝ) :
    ws.foldlM (sheet m) s = ok (s + (ws.map (conductance m)).sum) := by
  induction ws generalizing s with
  | nil =>
    simp
    rfl
  | cons w ws ih =>
    simp [sheet, domain.admittance, media.edge_sheet, fromByte, ratio, plus, times,
      applyReal, conductance, ih, div_eq_mul_inv]
    ring

theorem cells_exact (xs : List Incident) (e l s : ℝ) :
    xs.foldlM addCell (e, l, s) =
      ok (e + (xs.map (·.ε / 4)).sum, l + (xs.map (·.σ / 4)).sum, s + (xs.map sheets).sum) := by
  induction xs generalizing e l s with
  | nil =>
    simp
    rfl
  | cons c xs ih =>
    simp [addCell, media.edge_cell, fromByte, ratio, plus, times, sheets_exact, ih, sheets]
    constructor
    · ring
    constructor <;> ring

theorem face_exact (xs : List Material) (r : ℝ) :
    face xs r = ok (r + (xs.map (fun m => 1 / (2 * m.μ))).sum) := by
  unfold face
  induction xs generalizing r with
  | nil =>
    simp
    rfl
  | cons c xs ih =>
    simp [media.face_cell, fromByte, ratio, plus] at ih ⊢
    rw [ih]
    congr 1
    ring

theorem face_pos (xs : List Material) (active : xs ≠ []) :
    ∃ r, face xs 0 = ok r ∧ 0 < r := by
  rw [face_exact, zero_add]
  refine ⟨_, rfl, List.sum_pos _ ?_ (mt List.map_eq_nil_iff.mp active)⟩
  intro y hy
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hy
  exact one_div_pos.mpr (mul_pos (by norm_num) m.magnetic)

def edge (xs : List Incident) (dt old curl current : ℝ) : Energy.Edge where
  store := 2 * ((xs.map (·.ε / 4)).sum / dt)
  loss := (xs.map (·.σ / 4)).sum
  sheet := (xs.map sheets).sum
  old := old
  curl := curl
  current := current

theorem prepare_exact (xs : List Incident) (dt old curl current : ℝ) :
    let x := edge xs dt old curl current
    prepare xs dt old curl current = ok (x, x.load) := by
  simp [prepare, cells_exact, media.edge_weights, fromByte, ratio, plus, times,
    edge, Energy.Edge.load]
  ring

theorem admissible (xs : List Incident) (active : xs ≠ [])
    (dt old curl current : ℝ) (step : 0 < dt) :
    (edge xs dt old curl current).Admissible := by
  refine ⟨mul_pos (by norm_num) (div_pos ?_ step), List.sum_nonneg ?_, List.sum_nonneg ?_⟩
  · refine List.sum_pos _ ?_ (mt List.map_eq_nil_iff.mp active)
    intro y hy
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hy
    exact div_pos c.dielectric (by norm_num)
  · intro y hy
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hy
    exact div_nonneg c.passive (by norm_num)
  · intro y hy
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hy
    apply List.sum_nonneg
    intro v hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    exact div_nonneg (Real.sqrt_nonneg _) (mul_pos (by norm_num) w.property).le

/-- Storage and the full load returned by the captured preparation drive
the captured update, including both sheets at an open corner. -/
theorem update (xs : List Incident) (active : xs ≠ [])
    (dt old curl current : ℝ) (step : 0 < dt) :
    ∃ x : Energy.Edge, prepare xs dt old curl current = ok (x, x.load) ∧
      x.Admissible ∧ 0 < x.load ∧ ∃ new twice,
      Energy.advance x.store x.load old (curl - current) = ok (new, twice) ∧
      twice = old + new ∧
      x.store * (new - old) + (x.loss + x.sheet) * twice = 2 * (curl - current) := by
  have h := admissible xs active dt old curl current step
  exact ⟨_, prepare_exact xs dt old curl current, h, Energy.Edge.load_pos h, Energy.Edge.update _ h⟩

open MaxFieldBoundarySource.field.grid.boundary

structure Plane where
  axis : Flux.Axis
  index : Usize
  active : axis.Stored index.val
  spacing : { h : ℝ // 0 < h }

abbrev Side := Usize × List { h : ℝ // 0 < h }

/-- In the order of `Cells::prepare`, record the spacing only when the
cell opposite this one is absent. -/
def sides (p : Plane) : Option Usize → Option Usize → List Side
  | some i, some j => [(i, []), (j, [])]
  | some i, none | none, some i => [(i, [p.spacing])]
  | none, none => []

def Neighbours (p : Plane) (xs : List Side) : Prop :=
  ∃ lo hi, beside p.axis.ends p.axis.cells p.index = ok (Array.make 2#usize [lo, hi]) ∧
    sides p lo hi = xs

private theorem present (p : Plane) : ∃ xs, Neighbours p xs ∧ xs ≠ [] := by
  obtain ⟨l, r, run, hl, hr⟩ :=
    Boundary.beside_exact p.axis.ends p.axis.cells p.index p.axis.positive
  refine ⟨_, ⟨l, r, run, rfl⟩, ?_⟩
  cases l <;> cases r <;> simp [sides]
  have pos := p.axis.positive
  cases hi : p.index.val <;> simp [Boundary.below, Boundary.above, hi, pos] at hl hr

theorem active_face (p : Plane) (atCell : Usize → Material) :
    ∃ xs r, Neighbours p xs ∧ face (xs.map fun a => atCell a.1) 0 = ok r ∧ 0 < r := by
  obtain ⟨xs, run, active⟩ := present p
  obtain ⟨r, eq, pos⟩ := face_pos (xs.map fun a => atCell a.1) (mt List.map_eq_nil_iff.mp active)
  exact ⟨xs, r, run, eq, pos⟩

def stencil (xs ys : List Side) (atCell : Usize → Usize → Material) : List Incident :=
  xs.flatMap fun x => ys.map fun y => ⟨atCell x.1 y.1, x.2 ++ y.2⟩

/-- The two captured neighbour queries supply a nonempty stencil even at a
corner. Its exact update realizes the electric step used in Poynting balance. -/
theorem active_edge (p q : Plane) (atCell : Usize → Usize → Material)
    (dt old curl current : ℝ) (step : 0 < dt) :
    ∃ xs ys, ∃ u : Energy.Step, Neighbours p xs ∧ Neighbours q ys ∧
      prepare (stencil xs ys atCell) dt old curl current = ok (u.toEdge, u.load) ∧
      u.Realized := by
  obtain ⟨xs, xp, hx⟩ := present p
  obtain ⟨ys, yq, hy⟩ := present q
  have active : stencil xs ys atCell ≠ [] := by
    cases xs <;> cases ys <;> simp_all [stencil]
  obtain ⟨x, run, h, _, new, twice, advance, _⟩ :=
    update _ active dt old curl current step
  have eq := (Result.ok.inj (run.symm.trans (prepare_exact _ _ _ _ _)))
  have he := (Prod.mk.inj eq).1
  subst x
  exact ⟨xs, ys, ⟨_, new, twice⟩, xp, yq, run, h, advance⟩

end
end Max.Field.Media

/-- info: 'Max.Field.Media.active_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Media.active_face

/-- info: 'Max.Field.Media.active_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Media.active_edge

/-- info: 'Max.Field.Media.update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Media.update
