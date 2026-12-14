import Mhd.Hall.HallAdjoint
import Mhd.Replay.HallReplayArithmetic
import Mhd.Replay.HallReplayLayout

/-! Decoding of the rows computed by the extracted periodic Hall stencil. -/

namespace Mhd.HallReplayRows

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.Hall.hall_replay
open Mhd.Generated.Hall.hall_replay.kernel
open Mhd.HallAdjoint
open Mhd.HallAdjoint.Periodic
open Mhd.HallReplayArithmetic

set_option autoImplicit false

abbrev Row (α : Type) := Aeneas.Std.Array α 3#usize

def component {α : Type} (row : Row α) (j : Fin 3) : α :=
  row.val[j.val]'(by rw [Aeneas.Std.Array.length_eq]; exact j.isLt)

noncomputable def decodeRow (unit : ℝ) (row : Row I64) : Triple :=
  (((component row 0).val : ℝ) * unit, ((component row 1).val : ℝ) * unit,
   ((component row 2).val : ℝ) * unit)

noncomputable def decodeInput (row : Row I16) : Triple :=
  ((component row 0).val, (component row 1).val, (component row 2).val)

def RowBound (bound : ℤ) (row : Row I64) : Prop :=
  ∀ j, |(component row j).val| ≤ bound

/-- The slice contains one admissible row at each flattened site. -/
structure FieldRows {Site : Type} {n : ℕ} {α : Type}
    (index : Site ≃ Fin n) (rows : Slice (Row α)) (decode : Row α → Triple)
    (admissible : Row α → Prop) (u : Periodic.Field Site) : Prop where
  length : rows.length = n
  pointwise : ∀ q, ∃ row, rows.val[(index q).val]? = some row ∧ decode row = u q ∧ admissible row

theorem FieldRows.read {Site : Type} {n : ℕ} {α : Type}
    {index : Site ≃ Fin n} {rows : Slice (Row α)} {decode : Row α → Triple}
    {admissible : Row α → Prop} {u : Periodic.Field Site} (h : FieldRows index rows decode admissible u)
    {q : Site} {i : Usize} (hi : i.val = (index q).val) :
    ∃ row, rows.index_usize i = ok row ∧ decode row = u q ∧ admissible row := by
  obtain ⟨row, atSite, value, bound⟩ := h.pointwise q
  exact ⟨row, by simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hi, atSite], value, bound⟩

abbrev GridSite (layout : Layout) := HallReplayLayout.Site layout.nx.val layout.ny.val layout.nz.val

abbrev gridIndex (layout : Layout) :=
  HallReplayLayout.flatten layout.nx.val layout.ny.val layout.nz.val

abbrev gridWraps (layout : Layout) := cartesian layout.nx.val layout.ny.val layout.nz.val

structure LayoutProducts (layout : Layout) : Prop where
  plane : layout.plane.val = layout.nx.val * layout.ny.val
  sites : layout.sites.val = layout.nx.val * layout.ny.val * layout.nz.val

private theorem LayoutProducts.fits {layout : Layout} (h : LayoutProducts layout) :
    layout.nx.val * layout.ny.val * layout.nz.val ≤ Usize.max := by
  rw [← h.sites]
  scalar_tac

private def row3 {α : Type} (x y z : α) : Row α :=
  Aeneas.Std.Array.make 3#usize [x, y, z] (by rfl)

@[simp] private theorem row3_x {α : Type} (x y z : α) : component (row3 x y z) 0 = x := rfl
@[simp] private theorem row3_y {α : Type} (x y z : α) : component (row3 x y z) 1 = y := rfl
@[simp] private theorem row3_z {α : Type} (x y z : α) : component (row3 x y z) 2 = z := rfl

theorem read_component {α : Type} (r : Row α) (i : Usize) (j : Fin 3) (hi : i.val = j.val) :
    Aeneas.Std.Array.index_usize r i = ok (component r j) := by
  have fits : j.val < r.val.length := by rw [Aeneas.Std.Array.length_eq]; exact j.isLt
  simp only [Aeneas.Std.Array.index_usize, Aeneas.Std.Array.getElem?_Usize_eq,
    hi, List.getElem?_eq_getElem fits, component]

private theorem read_x {α : Type} (r : Row α) :
    Aeneas.Std.Array.index_usize r 0#usize = ok (component r 0) := read_component r _ _ rfl

private theorem read_y {α : Type} (r : Row α) :
    Aeneas.Std.Array.index_usize r 1#usize = ok (component r 1) := read_component r _ _ rfl

private theorem read_z {α : Type} (r : Row α) :
    Aeneas.Std.Array.index_usize r 2#usize = ok (component r 2) := read_component r _ _ rfl

private theorem row3_bound {bound : ℤ} {x y z : I64} (hx : |x.val| ≤ bound)
    (hy : |y.val| ≤ bound) (hz : |z.val| ≤ bound) : RowBound bound (row3 x y z) := by
  intro j
  fin_cases j
  · exact hx
  · exact hy
  · exact hz

def widenWords (row : Row I16) : Row I64 :=
  row3 (IScalar.cast .I64 (component row 0)) (IScalar.cast .I64 (component row 1))
    (IScalar.cast .I64 (component row 2))

theorem widen_spec (row : Row I16) : widen row = ok (widenWords row) := by
  simp only [widen, read_x, read_y, read_z, bind_tc_ok, lift, widenWords, row3]

theorem component_widen (row : Row I16) (j : Fin 3) :
    (component (widenWords row) j).val = (component row j).val := by
  fin_cases j <;> exact widen_input _

private theorem decode_widen (row : Row I16) : decodeRow 1 (widenWords row) = decodeInput row := by
  simp only [decodeRow, component_widen, mul_one, decodeInput]

private theorem curl_word (unit : ℝ) {bound : ℤ} (h : bound ≤ 2 ^ 60) {a b c d : I64}
    (ha : |a.val| ≤ bound) (hb : |b.val| ≤ bound) (hc : |c.val| ≤ bound) (hd : |d.val| ≤ bound) :
    ∃ out : I64, curl_component a b c d = ok out ∧
      (out.val : ℝ) * (unit / 2) =
        ((a.val : ℝ) * unit - (b.val : ℝ) * unit) / 2 -
        ((c.val : ℝ) * unit - (d.val : ℝ) * unit) / 2 ∧ |out.val| ≤ 4 * bound := by
  obtain ⟨out, run, _, outBound⟩ := curl_component_spec a b c d h ha hb hc hd
  obtain ⟨other, otherRun, value⟩ := curl_component_units unit a b c d h ha hb hc hd
  exact ⟨out, run, Result.ok.inj (otherRun.symm.trans run) ▸ value, outBound⟩

private theorem gather_word (unit : ℝ) {bound : ℤ} (h : bound ≤ 2 ^ 60) {a b c : I64}
    (ha : |a.val| ≤ bound) (hb : |b.val| ≤ bound) (hc : |c.val| ≤ bound) :
    ∃ out : I64, gather_component a b c = ok out ∧
      (out.val : ℝ) * (unit / 4) =
        ((a.val : ℝ) * unit + 2 * ((b.val : ℝ) * unit) + (c.val : ℝ) * unit) / 4 ∧
      |out.val| ≤ 4 * bound := by
  obtain ⟨out, run, _, outBound⟩ := gather_component_spec a b c h ha hb hc
  obtain ⟨other, otherRun, value⟩ := gather_component_units unit a b c h ha hb hc
  exact ⟨out, run, Result.ok.inj (otherRun.symm.trans run) ▸ value, outBound⟩

private theorem cross_word (k : I16) {jl jr bl br : I64}
    (hjl : |jl.val| ≤ 2 ^ 22) (hjr : |jr.val| ≤ 2 ^ 22)
    (hbl : |bl.val| ≤ 2 ^ 20) (hbr : |br.val| ≤ 2 ^ 20) :
    ∃ out : I64, cross_component k jl jr bl br = ok out ∧
      (out.val : ℝ) * (1 / 128) = (k.val : ℝ) *
        (((jl.val : ℝ) * (1 / 16)) * ((br.val : ℝ) * (1 / 8)) -
         ((jr.val : ℝ) * (1 / 16)) * ((bl.val : ℝ) * (1 / 8))) ∧ |out.val| ≤ 2 ^ 58 := by
  obtain ⟨out, run, _, outBound⟩ := cross_component_spec k jl jr bl br hjl hjr hbl hbr
  obtain ⟨other, otherRun, value⟩ := cross_component_units (1 / 16) (1 / 8) k jl jr bl br
    hjl hjr hbl hbr
  have unit : (1 / 16 : ℝ) * (1 / 8) = 1 / 128 := by ring
  rw [unit] at value
  exact ⟨out, run, Result.ok.inj (otherRun.symm.trans run) ▸ value, outBound⟩

private theorem guide_word (b : I64) (g : I16) (hb : |b.val| ≤ 4 * 2 ^ 15) :
    ∃ twice out : I64, (2#i64 : I64) * IScalar.cast .I64 g = ok twice ∧ b + twice = ok out ∧
      (out.val : ℝ) * (1 / 2) = (b.val : ℝ) * (1 / 2) + (g.val : ℝ) ∧
      |out.val| ≤ 2 ^ 18 := by
  have hg := abs_le.mp (input_bound g)
  have two : (2#i64 : I64).val = 2 := rfl
  obtain ⟨twice, mulRun, mulVal⟩ := spec_imp_exists
    (I64.mul_spec (x := 2#i64) (y := IScalar.cast .I64 g)
      (by rw [two, widen_input, I64.min_eq]; omega) (by rw [two, widen_input, I64.max_eq]; omega))
  rw [two, widen_input] at mulVal
  have h := magnetic_component_bound b.val g hb
  have bounds := abs_le.mp h
  obtain ⟨out, addRun, addVal⟩ := spec_imp_exists
    (I64.add_spec (x := b) (y := twice)
      (by rw [mulVal, I64.min_eq]; omega) (by rw [mulVal, I64.max_eq]; omega))
  rw [mulVal] at addVal
  refine ⟨twice, out, mulRun, addRun, ?_, addVal ▸ h⟩
  simp only [addVal, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring

private theorem neg_word (x : I64) (h : |x.val| ≤ 2 ^ 62) :
    ∃ out : I64, (-. x) = ok out ∧ out.val = -x.val ∧ |out.val| ≤ 2 ^ 62 := by
  have neq : x.val ≠ IScalar.min .I64 := by
    have low := (abs_le.mp h).1
    rw [IScalar.min_IScalarTy_I64_eq, I64.min_eq]
    omega
  obtain ⟨out, run, value⟩ := spec_imp_exists (HNeg.hNeg.step x neq)
  exact ⟨out, run, value, by rwa [value, abs_neg]⟩

private theorem curl_spec {layout : Layout} (layoutOk : LayoutProducts layout)
    (unit : ℝ) {bound : ℤ} (hbound : bound ≤ 2 ^ 60) (fromPotential : Bool)
    (potential : Slice (Row I16)) (field : Slice (Row I64)) (u : Periodic.Field (GridSite layout))
    (reader : ∀ (q : GridSite layout) (i : Usize), i.val = (gridIndex layout q).val →
      ∃ row, read_row fromPotential potential field i = ok row ∧ decodeRow unit row = u q ∧
        RowBound bound row)
    (q : GridSite layout) (site : Usize) (hi : site.val = (gridIndex layout q).val) :
    ∃ row, kernel.curl layout fromPotential potential field site = ok row ∧
      decodeRow (unit / 2) row = Periodic.curl (gridWraps layout) u q ∧ RowBound (4 * bound) row := by
  have shifted := HallReplayLayout.neighbors_cartesian layout.nx.val layout.ny.val layout.nz.val
    layoutOk.fits
  obtain ⟨xminus, xplus, runX, indexXm, indexXp⟩ := shifted 0 q site layout.nx 1#usize hi rfl rfl
  obtain ⟨yminus, yplus, runY, indexYm, indexYp⟩ := shifted 1 q site layout.ny layout.nx hi rfl rfl
  obtain ⟨zminus, zplus, runZ, indexZm, indexZp⟩ := shifted 2 q site layout.nz layout.plane hi
    rfl layoutOk.plane
  obtain ⟨xm, readXm, valXm, boundXm⟩ := reader ((gridWraps layout).x.symm q) xminus indexXm
  obtain ⟨xp, readXp, valXp, boundXp⟩ := reader ((gridWraps layout).x q) xplus indexXp
  obtain ⟨ym, readYm, valYm, boundYm⟩ := reader ((gridWraps layout).y.symm q) yminus indexYm
  obtain ⟨yp, readYp, valYp, boundYp⟩ := reader ((gridWraps layout).y q) yplus indexYp
  obtain ⟨zm, readZm, valZm, boundZm⟩ := reader ((gridWraps layout).z.symm q) zminus indexZm
  obtain ⟨zp, readZp, valZp, boundZp⟩ := reader ((gridWraps layout).z q) zplus indexZp
  obtain ⟨x, xRun, xVal, xBound⟩ := curl_word unit hbound (boundYp 2) (boundYm 2)
    (boundZp 1) (boundZm 1)
  obtain ⟨y, yRun, yVal, yBound⟩ := curl_word unit hbound (boundZp 0) (boundZm 0)
    (boundXp 2) (boundXm 2)
  obtain ⟨z, zRun, zVal, zBound⟩ := curl_word unit hbound (boundXp 1) (boundXm 1)
    (boundYp 0) (boundYm 0)
  refine ⟨row3 x y z, ?_, ?_, row3_bound xBound yBound zBound⟩
  · simp only [kernel.curl, runX, runY, runZ, bind_tc_ok, uncurry_apply_pair, readXm, readXp, readYm,
      readYp, readZm, readZp, read_x, read_y, read_z, xRun, yRun, zRun, row3]
  · simp only [Periodic.curl, Periodic.Field.ofComponents, Pi.sub_apply, difference, Periodic.Field.x,
      Periodic.Field.y, Periodic.Field.z]
    rw [← valXm, ← valXp, ← valYm, ← valYp, ← valZm, ← valZp]
    exact Prod.ext xVal (Prod.ext yVal zVal)

private theorem potential_reader {layout : Layout} {potential : Slice (Row I16)}
    (unused : Slice (Row I64)) {u : Periodic.Field (GridSite layout)}
    (h : FieldRows (gridIndex layout) potential decodeInput (fun _ => True) u)
    (q : GridSite layout) (i : Usize) (hi : i.val = (gridIndex layout q).val) :
    ∃ row, read_row true potential unused i = ok row ∧ decodeRow 1 row = u q ∧
      RowBound (2 ^ 15) row := by
  obtain ⟨row, run, value, _⟩ := h.read hi
  refine ⟨widenWords row, ?_, (decode_widen row).trans value, ?_⟩
  · simp only [read_row, if_true, run, bind_tc_ok, widen_spec]
  · intro j
    rw [component_widen]
    exact input_bound _

private theorem numerator_reader {layout : Layout} {field : Slice (Row I64)}
    (unused : Slice (Row I16)) {unit : ℝ} {bound : ℤ} {u : Periodic.Field (GridSite layout)}
    (h : FieldRows (gridIndex layout) field (decodeRow unit) (RowBound bound) u)
    (q : GridSite layout) (i : Usize) (hi : i.val = (gridIndex layout q).val) :
    ∃ row, read_row false unused field i = ok row ∧ decodeRow unit row = u q ∧ RowBound bound row := by
  obtain ⟨row, run, value, bounded⟩ := h.read hi
  exact ⟨row, by simpa [read_row] using run, value, bounded⟩

private theorem gather_spec {layout : Layout} (layoutOk : LayoutProducts layout)
    {unit : ℝ} {bound : ℤ} (hbound : bound ≤ 2 ^ 60) {field : Slice (Row I64)}
    {u : Periodic.Field (GridSite layout)}
    (samples : FieldRows (gridIndex layout) field (decodeRow unit) (RowBound bound) u)
    (q : GridSite layout) (site : Usize) (hi : site.val = (gridIndex layout q).val) :
    ∃ row, kernel.gather layout field site = ok row ∧
      decodeRow (unit / 4) row = Periodic.gather (gridWraps layout) u q ∧
      RowBound (4 * bound) row := by
  obtain ⟨minus, plus, shiftRun, indexMinus, indexPlus⟩ := HallReplayLayout.neighbors_cartesian
    layout.nx.val layout.ny.val layout.nz.val layoutOk.fits 0 q site layout.nx 1#usize hi rfl rfl
  obtain ⟨m, readMinus, valMinus, boundMinus⟩ := samples.read (q := (gridWraps layout).x.symm q)
    indexMinus
  obtain ⟨c, readCenter, valCenter, boundCenter⟩ := samples.read hi
  obtain ⟨p, readPlus, valPlus, boundPlus⟩ := samples.read (q := (gridWraps layout).x q) indexPlus
  obtain ⟨x, xRun, xVal, xBound⟩ := gather_word unit hbound (boundMinus 0) (boundCenter 0) (boundPlus 0)
  obtain ⟨y, yRun, yVal, yBound⟩ := gather_word unit hbound (boundMinus 1) (boundCenter 1) (boundPlus 1)
  obtain ⟨z, zRun, zVal, zBound⟩ := gather_word unit hbound (boundMinus 2) (boundCenter 2) (boundPlus 2)
  refine ⟨row3 x y z, ?_, ?_, row3_bound xBound yBound zBound⟩
  · simp only [kernel.gather, shiftRun, bind_tc_ok, uncurry_apply_pair, readMinus, readCenter, readPlus,
      read_x, read_y, read_z, xRun, yRun, zRun, row3]
  · simp only [Periodic.gather, Periodic.Field.ofComponents, average, Periodic.Field.x,
      Periodic.Field.y, Periodic.Field.z]
    rw [← valMinus, ← valCenter, ← valPlus]
    exact Prod.ext xVal (Prod.ext yVal zVal)

theorem compute_magnetic_spec {layout : Layout} (layoutOk : LayoutProducts layout)
    (potential : Slice (Row I16)) (first second : Slice (Row I64)) (guide : Row I16) (k : I16)
    {u : Periodic.Field (GridSite layout)}
    (samples : FieldRows (gridIndex layout) potential decodeInput (fun _ => True) u)
    (q : GridSite layout) (site : Usize) (hi : site.val = (gridIndex layout q).val) :
    ∃ row, compute_row layout .Magnetic potential first second guide k site = ok row ∧
      decodeRow (1 / 2) row = magneticField (gridWraps layout) u (decodeInput guide) q ∧
      RowBound (2 ^ 18) row := by
  obtain ⟨raw, curlRun, curlValue, curlBound⟩ := curl_spec layoutOk 1 (bound := 2 ^ 15)
    (by decide) true potential first u (potential_reader first samples) q site hi
  obtain ⟨_, x, xMul, xAdd, xVal, xBound⟩ :=
    guide_word (component raw 0) (component guide 0) (curlBound 0)
  obtain ⟨_, y, yMul, yAdd, yVal, yBound⟩ :=
    guide_word (component raw 1) (component guide 1) (curlBound 1)
  obtain ⟨_, z, zMul, zAdd, zVal, zBound⟩ :=
    guide_word (component raw 2) (component guide 2) (curlBound 2)
  refine ⟨row3 x y z, ?_, ?_, row3_bound xBound yBound zBound⟩
  · simp only [compute_row, curlRun, bind_tc_ok, read_x, read_y, read_z, widen_spec, widenWords,
      row3_x, row3_y, row3_z, xMul, yMul, zMul, xAdd, yAdd, zAdd]
    rfl
  · rw [magneticField, Pi.add_apply, ← curlValue]
    exact Prod.ext xVal (Prod.ext yVal zVal)

theorem compute_current_spec {layout : Layout} (layoutOk : LayoutProducts layout)
    (potential : Slice (Row I16)) (first second : Slice (Row I64)) (guide : Row I16) (k : I16)
    {u : Periodic.Field (GridSite layout)}
    (samples : FieldRows (gridIndex layout) first (decodeRow (1 / 2)) (RowBound (2 ^ 18)) u)
    (q : GridSite layout) (site : Usize) (hi : site.val = (gridIndex layout q).val) :
    ∃ row, compute_row layout .Current potential first second guide k site = ok row ∧
      decodeRow (1 / 4) row = Periodic.curl (gridWraps layout) u q ∧ RowBound (2 ^ 20) row := by
  have scale : (1 / 2 : ℝ) / 2 = 1 / 4 := by ring
  have amplify : (4 : ℤ) * 2 ^ 18 = 2 ^ 20 := by decide
  simpa only [compute_row, scale, amplify] using curl_spec layoutOk (1 / 2) (bound := 2 ^ 18)
    (by decide) false potential first u (numerator_reader potential samples) q site hi

theorem compute_quadrature_spec {layout : Layout} (layoutOk : LayoutProducts layout)
    (potential : Slice (Row I16)) (first second : Slice (Row I64)) (guide : Row I16) (k : I16)
    {u j : Periodic.Field (GridSite layout)}
    (flux : FieldRows (gridIndex layout) first (decodeRow (1 / 2)) (RowBound (2 ^ 18)) u)
    (current : FieldRows (gridIndex layout) second (decodeRow (1 / 4)) (RowBound (2 ^ 20)) j)
    (q : GridSite layout) (site : Usize) (hi : site.val = (gridIndex layout q).val) :
    ∃ row, compute_row layout .Quadrature potential first second guide k site = ok row ∧
      decodeRow (1 / 128) row = hallCross (k.val : ℝ)
        (Periodic.gather (gridWraps layout) j q) (Periodic.gather (gridWraps layout) u q) ∧
      RowBound (2 ^ 58) row := by
  obtain ⟨b, gatherB, valB, boundB⟩ := gather_spec layoutOk (by decide) flux q site hi
  obtain ⟨c, gatherJ, valJ, boundJ⟩ := gather_spec layoutOk (by decide) current q site hi
  rw [show (1 / 2 : ℝ) / 4 = 1 / 8 by ring] at valB
  rw [show (1 / 4 : ℝ) / 4 = 1 / 16 by ring] at valJ
  rw [show (4 : ℤ) * 2 ^ 18 = 2 ^ 20 by decide] at boundB
  rw [show (4 : ℤ) * 2 ^ 20 = 2 ^ 22 by decide] at boundJ
  obtain ⟨x, xRun, xVal, xBound⟩ := cross_word k (boundJ 1) (boundJ 2) (boundB 1) (boundB 2)
  obtain ⟨y, yRun, yVal, yBound⟩ := cross_word k (boundJ 2) (boundJ 0) (boundB 2) (boundB 0)
  obtain ⟨z, zRun, zVal, zBound⟩ := cross_word k (boundJ 0) (boundJ 1) (boundB 0) (boundB 1)
  refine ⟨row3 x y z, ?_, ?_, row3_bound xBound yBound zBound⟩
  · simp only [compute_row, gatherJ, gatherB, bind_tc_ok, read_x, read_y, read_z, xRun, yRun, zRun, row3]
  · rw [← valJ, ← valB]
    exact Prod.ext xVal (Prod.ext yVal zVal)

theorem compute_electric_spec {layout : Layout} (layoutOk : LayoutProducts layout)
    (potential : Slice (Row I16)) (first second : Slice (Row I64)) (guide : Row I16) (k : I16)
    {u : Periodic.Field (GridSite layout)}
    (samples : FieldRows (gridIndex layout) first (decodeRow (1 / 128)) (RowBound (2 ^ 58)) u)
    (q : GridSite layout) (site : Usize) (hi : site.val = (gridIndex layout q).val) :
    ∃ row, compute_row layout .Electric potential first second guide k site = ok row ∧
      decodeRow (1 / 512) row = Periodic.gather (gridWraps layout) u q ∧ RowBound (2 ^ 60) row := by
  have scale : (1 / 128 : ℝ) / 4 = 1 / 512 := by ring
  have amplify : (4 : ℤ) * 2 ^ 58 = 2 ^ 60 := by decide
  simpa only [compute_row, scale, amplify] using gather_spec layoutOk (by decide) samples q site hi

theorem compute_rate_spec {layout : Layout} (layoutOk : LayoutProducts layout)
    (potential : Slice (Row I16)) (first second : Slice (Row I64)) (guide : Row I16) (k : I16)
    {u : Periodic.Field (GridSite layout)}
    (samples : FieldRows (gridIndex layout) first (decodeRow (1 / 512)) (RowBound (2 ^ 60)) u)
    (q : GridSite layout) (site : Usize) (hi : site.val = (gridIndex layout q).val) :
    ∃ row, compute_row layout .Rate potential first second guide k site = ok row ∧
      decodeRow (1 / 1024) row = (-Periodic.curl (gridWraps layout) u) q ∧ RowBound (2 ^ 62) row := by
  obtain ⟨raw, curlRun, curlValue, curlBound⟩ := curl_spec layoutOk (1 / 512) (bound := 2 ^ 60)
    (by decide) false potential first u (numerator_reader potential samples) q site hi
  rw [show (1 / 512 : ℝ) / 2 = 1 / 1024 by ring] at curlValue
  rw [show (4 : ℤ) * 2 ^ 60 = 2 ^ 62 by decide] at curlBound
  obtain ⟨x, xRun, xVal, xBound⟩ := neg_word (component raw 0) (curlBound 0)
  obtain ⟨y, yRun, yVal, yBound⟩ := neg_word (component raw 1) (curlBound 1)
  obtain ⟨z, zRun, zVal, zBound⟩ := neg_word (component raw 2) (curlBound 2)
  refine ⟨row3 x y z, ?_, ?_, row3_bound xBound yBound zBound⟩
  · simp only [compute_row, curlRun, bind_tc_ok, read_x, read_y, read_z, xRun, yRun, zRun, row3]
  · rw [Pi.neg_apply, ← curlValue]
    simp only [decodeRow, row3_x, row3_y, row3_z, xVal, yVal, zVal, Int.cast_neg, neg_mul]
    rfl

/-- info: 'Mhd.HallReplayRows.compute_magnetic_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compute_magnetic_spec

/-- info: 'Mhd.HallReplayRows.compute_current_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compute_current_spec

/-- info: 'Mhd.HallReplayRows.compute_quadrature_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compute_quadrature_spec

/-- info: 'Mhd.HallReplayRows.compute_electric_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compute_electric_spec

/-- info: 'Mhd.HallReplayRows.compute_rate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compute_rate_spec

end Mhd.HallReplayRows
