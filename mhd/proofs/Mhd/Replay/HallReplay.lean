import Mhd.Replay.HallReplayRows
import Mhd.Replay.HallReplayScan

/-! Correspondence for the extracted periodic Hall replay and its signed diagnostics. -/

namespace Mhd.HallReplay

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.Hall.hall_replay.kernel (Layout Stage compute_row diagnostics fill replay)
open Mhd.HallAdjoint
open Mhd.HallAdjoint.Periodic
open Mhd.HallReplayRows
open Mhd.HallReplayScan (RowsAt nums16 nums64 dotInt energyPair helicityPair)

noncomputable section

/-- Decode the submitted x-fastest potential slice on the periodic Cartesian grid. -/
def inputField (layout : Layout) (shape : LayoutProducts layout) (potential : Slice (Row I16))
    (size : potential.length = layout.sites.val) : Periodic.Field (GridSite layout) :=
  fun q ↦ decodeInput (potential.val[(gridIndex layout q).val]'(by
    change (gridIndex layout q).val < potential.length
    rw [size, shape.sites]
    exact (gridIndex layout q).isLt))

private theorem input_rows (layout : Layout) (shape : LayoutProducts layout)
    (potential : Slice (Row I16)) (size : potential.length = layout.sites.val) :
    FieldRows (gridIndex layout) potential decodeInput (fun _ ↦ True)
      (inputField layout shape potential size) := by
  refine ⟨size.trans shape.sites, fun q ↦ ?_⟩
  have inside : (gridIndex layout q).val < potential.length := by
    rw [size, shape.sites]
    exact (gridIndex layout q).isLt
  exact ⟨_, List.getElem?_eq_getElem inside, rfl, trivial⟩

private theorem fill_rows (layout : Layout) (shape : LayoutProducts layout) (stage : Stage)
    (potential : Slice (Row I16)) (first second : Slice (Row I64)) (guide : Row I16)
    (k : I16) (scratch : Slice (Row I64)) (size : scratch.length = layout.sites.val)
    {unit : ℝ} {bound : ℤ} {u : Periodic.Field (GridSite layout)}
    (compute : ∀ (q : GridSite layout) (site : Usize), site.val = (gridIndex layout q).val →
      ∃ r, compute_row layout stage potential first second guide k site = ok r ∧
        decodeRow unit r = u q ∧ RowBound bound r) :
    ∃ out, fill layout stage potential first second guide k scratch = ok out ∧
      FieldRows (gridIndex layout) out (decodeRow unit) (RowBound bound) u := by
  let valid (i : ℕ) (r : Row I64) := ∃ q : GridSite layout,
    (gridIndex layout q).val = i ∧ decodeRow unit r = u q ∧ RowBound bound r
  have each (site : Usize) (inside : site.val < layout.sites.val) :
      ∃ r, compute_row layout stage potential first second guide k site = ok r ∧ valid site.val r := by
    let i := (⟨site.val, shape.sites ▸ inside⟩ : Fin (layout.nx.val * layout.ny.val * layout.nz.val))
    let q := (gridIndex layout).symm i
    have index : (gridIndex layout q).val = site.val := congrArg Fin.val ((gridIndex layout).apply_symm_apply i)
    obtain ⟨r, run, value, boundAt⟩ := compute q site index.symm
    exact ⟨r, run, q, index, value, boundAt⟩
  obtain ⟨out, run, written, rows⟩ := spec_imp_exists
    (HallReplayScan.fill_spec layout stage potential first second guide k scratch valid size each)
  refine ⟨out, run, written.trans shape.sites, fun q ↦ ?_⟩
  obtain ⟨r, found, p, index, value, boundAt⟩ :=
    rows (gridIndex layout q).val (shape.sites.symm ▸ (gridIndex layout q).isLt)
  have same : p = q := (gridIndex layout).injective (Fin.ext index)
  exact ⟨r, found, same ▸ value, boundAt⟩

private abbrev denseIndex (layout : Layout) (shape : LayoutProducts layout) :
    GridSite layout ≃ Fin layout.sites.val := (gridIndex layout).trans (finCongr shape.sites.symm)

private theorem dense_rows {layout : Layout} (shape : LayoutProducts layout) {α : Type}
    {s : Slice (Row α)} {decode : Row α → Triple} {accept : Row α → Prop}
    {u : Periodic.Field (GridSite layout)} (h : FieldRows (gridIndex layout) s decode accept u) :
    ∃ words : Fin layout.sites.val → Row α, RowsAt s words ∧
      (∀ q, decode (words (denseIndex layout shape q)) = u q) ∧ ∀ i, accept (words i) := by
  let idx := denseIndex layout shape
  have atIndex (i : Fin layout.sites.val) : ∃ r, s.val[i.val]? = some r ∧
      decode r = u (idx.symm i) ∧ accept r := by
    obtain ⟨r, got, val, okAt⟩ := h.pointwise (idx.symm i)
    have found : (gridIndex layout (idx.symm i)).val = i.val := congrArg Fin.val (idx.apply_symm_apply i)
    exact ⟨r, found ▸ got, val, okAt⟩
  choose words reads vals bounds using atIndex
  exact ⟨words, reads, fun q ↦ (vals (idx q)).trans (congrArg u (idx.symm_apply_apply q)), bounds⟩

private def scaled (x : Fin 3 → ℤ) (unit : ℝ) : Triple :=
  ((x 0 : ℝ) * unit, (x 1 : ℝ) * unit, (x 2 : ℝ) * unit)

private theorem dot_scaled (x y : Fin 3 → ℤ) (s t : ℝ) :
    HallAdjoint.dot (scaled x s) (scaled y t) = (dotInt x y : ℝ) * (s * t) := by
  simp only [HallAdjoint.dot, scaled, dotInt, Fin.sum_univ_three, Int.cast_add, Int.cast_mul]
  ring

private theorem pair_scaled {Q : Type} [Fintype Q] {n : ℕ} (idx : Q ≃ Fin n)
    (x y : Fin n → Fin 3 → ℤ) (s t : ℝ) {u v : Periodic.Field Q}
    (hx : ∀ q, scaled (x (idx q)) s = u q) (hy : ∀ q, scaled (y (idx q)) t = v q) :
    pair u v = ((∑ i, dotInt (x i) (y i) : ℤ) : ℝ) * (s * t) := by
  calc
    _ = ∑ q, (dotInt (x (idx q)) (y (idx q)) : ℝ) * (s * t) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [← hx q, ← hy q, dot_scaled]
    _ = ∑ i, (dotInt (x i) (y i) : ℝ) * (s * t) :=
      Equiv.sum_comp idx (fun i ↦ (dotInt (x i) (y i) : ℝ) * (s * t))
    _ = _ := by rw [← Finset.sum_mul, Int.cast_sum]

private theorem potential_pair {Q : Type} [Fintype Q] (w : Wraps Q) (k : Q → ℝ)
    (b : Periodic.Field Q) :
    pair (potentialRate w k b) b = -pair b (electricField w k b) := by
  unfold pair
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro q _
  simp only [potentialRate, Pi.neg_apply, HallAdjoint.dot, Prod.fst_neg, Prod.snd_neg]
  ring

private theorem guide_zero (guide : Row I16) (h : ∀ j, nums16 guide j = 0) : decodeInput guide = 0 := by
  have h0 : (component guide 0).val = 0 := h 0
  have h1 : (component guide 1).val = 0 := h 1
  have h2 : (component guide 2).val = 0 := h 2
  simp [decodeInput, h0, h1, h2]

private theorem signed_sums {layout : Layout} (shape : LayoutProducts layout)
    (guide : Row I16) (coefficient : I16) (a : Periodic.Field (GridSite layout))
    (aw : Fin layout.sites.val → Row I16) (bw ew rw' : Fin layout.sites.val → Row I64)
    (ha : ∀ q, decodeInput (aw (denseIndex layout shape q)) = a q)
    (hb : ∀ q, decodeRow (1/2) (bw (denseIndex layout shape q)) =
      magneticField (gridWraps layout) a (decodeInput guide) q)
    (he : ∀ q, decodeRow (1/512) (ew (denseIndex layout shape q)) =
      electricField (gridWraps layout) (fun _ ↦ coefficient.val)
        (magneticField (gridWraps layout) a (decodeInput guide)) q)
    (hr : ∀ q, decodeRow (1/1024) (rw' (denseIndex layout shape q)) =
      magneticRate (gridWraps layout) (fun _ ↦ coefficient.val)
        (magneticField (gridWraps layout) a (decodeInput guide)) q) :
    (∑ i, energyPair bw rw' i) = 0 ∧
      ((∀ j, nums16 guide j = 0) → (∑ i, helicityPair aw bw ew rw' i) = 0) := by
  let idx := denseIndex layout shape
  let w := gridWraps layout
  let k := fun _ : GridSite layout ↦ (coefficient.val : ℝ)
  let b := magneticField w a (decodeInput guide)
  let aNums i := nums16 (aw i)
  let bNums i := nums64 (bw i)
  let eNums i := nums64 (ew i)
  let rNums i := nums64 (rw' i)
  have ascale (q) : scaled (aNums (idx q)) 1 = a q := by
    simpa [scaled, aNums, idx, decodeInput, nums16, HallReplayScan.column, component] using ha q
  have bscale (q) : scaled (bNums (idx q)) (1/2) = b q := hb q
  have escale (q) : scaled (eNums (idx q)) (1/512) = electricField w k b q := he q
  have rscale (q) : scaled (rNums (idx q)) (1/1024) = magneticRate w k b q := hr q
  have energy := pair_scaled idx bNums rNums _ _ bscale rscale
  rw [energy_rate] at energy
  have rawE : (∑ i, dotInt (bNums i) (rNums i) : ℤ) = 0 := by
    exact_mod_cast (mul_eq_zero.mp energy.symm).resolve_right (by norm_num)
  refine ⟨rawE, fun zero ↦ ?_⟩
  have flux : b = curl w a := by
    change curl w a + (fun _ ↦ decodeInput guide) = curl w a
    rw [guide_zero guide zero]
    exact add_zero _
  have h := helicity_rate w k a
  change pair (potentialRate w k (curl w a)) (curl w a) + pair a (magneticRate w k (curl w a)) = 0 at h
  rw [← flux, potential_pair, pair_scaled idx bNums eNums _ _ bscale escale,
    pair_scaled idx aNums rNums _ _ ascale rscale] at h
  have rawH : ((∑ i, dotInt (aNums i) (rNums i) : ℤ) : ℝ) -
      ((∑ i, dotInt (bNums i) (eNums i) : ℤ) : ℝ) = 0 := by linarith only [h]
  unfold helicityPair
  rw [Finset.sum_sub_distrib]
  exact_mod_cast rawH

/-- The Rust diagnostic returns ordinary periodic helicity only for a zero guide. -/
def reportedHelicity (guide : Row I16) : Option I128 :=
  if ∀ j, nums16 guide j = 0 then some 0#i128 else none

private theorem diagnostics_zero {layout : Layout} (shape : LayoutProducts layout)
    (count : layout.sites.val < 2 ^ 32) (potential : Slice (Row I16))
    (magnetic electric rate : Slice (Row I64)) (guide : Row I16) (coefficient : I16)
    (a : Periodic.Field (GridSite layout))
    (input : FieldRows (gridIndex layout) potential decodeInput (fun _ ↦ True) a)
    (magneticRows : FieldRows (gridIndex layout) magnetic (decodeRow (1/2)) (RowBound (2^18))
      (magneticField (gridWraps layout) a (decodeInput guide)))
    (electricRows : FieldRows (gridIndex layout) electric (decodeRow (1/512)) (RowBound (2^60))
      (electricField (gridWraps layout) (fun _ ↦ coefficient.val)
        (magneticField (gridWraps layout) a (decodeInput guide))))
    (rateRows : FieldRows (gridIndex layout) rate (decodeRow (1/1024)) (RowBound (2^62))
      (magneticRate (gridWraps layout) (fun _ ↦ coefficient.val)
        (magneticField (gridWraps layout) a (decodeInput guide)))) :
    diagnostics layout potential guide magnetic electric rate = ok (0#i128, reportedHelicity guide) := by
  obtain ⟨aw, ar, ad, _⟩ := dense_rows shape input
  obtain ⟨bw, br, bd, bb⟩ := dense_rows shape magneticRows
  obtain ⟨ew, er, ed, eb⟩ := dense_rows shape electricRows
  obtain ⟨rw', rr, rd, rb⟩ := dense_rows shape rateRows
  obtain ⟨⟨energy, helicity⟩, run, energyValue, helicityValue⟩ := spec_imp_exists
    (HallReplayScan.diagnostics_spec layout potential magnetic electric rate guide aw bw ew rw'
      ar br er rr count bb eb rb)
  obtain ⟨energyZero, helicityZero⟩ := signed_sums shape guide coefficient a aw bw ew rw' ad bd ed rd
  have correctEnergy : energy = 0#i128 := IScalar.eq_of_val_eq (energyValue.trans energyZero)
  have correctHelicity : helicity = reportedHelicity guide := by
    change helicity.map (fun w ↦ w.val) = _ at helicityValue
    by_cases zero : ∀ j, nums16 guide j = 0
    · rw [if_pos zero, helicityZero zero] at helicityValue
      rw [reportedHelicity, if_pos zero]
      cases helicity with
      | none => contradiction
      | some w => exact congrArg some (IScalar.eq_of_val_eq (Option.some.inj helicityValue))
    · rw [if_neg zero] at helicityValue
      rw [reportedHelicity, if_neg zero]
      cases helicity with
      | none => rfl
      | some w => contradiction
  rw [run, correctEnergy, correctHelicity]

/-- Each returned slice decodes to its indicated field and has the checked numerator bound. -/
structure OutputFields (layout : Layout) (coefficient : I16) (b : Periodic.Field (GridSite layout))
    (magnetic current electric rate : Slice (Row I64)) : Prop where
  magneticRows : FieldRows (gridIndex layout) magnetic (decodeRow (1/2)) (RowBound (2^18)) b
  currentRows : FieldRows (gridIndex layout) current (decodeRow (1/4)) (RowBound (2^20))
    (curl (gridWraps layout) b)
  electricRows : FieldRows (gridIndex layout) electric (decodeRow (1/512)) (RowBound (2^60))
    (electricField (gridWraps layout) (fun _ ↦ coefficient.val) b)
  rateRows : FieldRows (gridIndex layout) rate (decodeRow (1/1024)) (RowBound (2^62))
    (magneticRate (gridWraps layout) (fun _ ↦ coefficient.val) b)

/-- The extracted replay succeeds on bounded layouts and arbitrary initial scratch contents.
Its four output slices realize the periodic Hall tangent, and the returned words give the
energy and applicable helicity cancellations. -/
theorem replay_spec (layout : Layout) (shape : LayoutProducts layout)
    (count : layout.sites.val < 2 ^ 32) (potential : Slice (Row I16)) (guide : Row I16)
    (coefficient : I16) (magnetic current electric rate : Slice (Row I64))
    (inputSize : potential.length = layout.sites.val) (magneticSize : magnetic.length = layout.sites.val)
    (currentSize : current.length = layout.sites.val) (electricSize : electric.length = layout.sites.val)
    (rateSize : rate.length = layout.sites.val) :
    let a := inputField layout shape potential inputSize
    let b := magneticField (gridWraps layout) a (decodeInput guide)
    ∃ magneticOut currentOut electricOut rateOut,
      replay layout potential guide coefficient magnetic current electric rate =
        ok ((0#i128, reportedHelicity guide), magneticOut, currentOut, electricOut, rateOut) ∧
      OutputFields layout coefficient b magneticOut currentOut electricOut rateOut := by
  intro a b
  have input := input_rows layout shape potential inputSize
  obtain ⟨magneticOut, runB, rowsB⟩ := fill_rows layout shape .Magnetic potential current electric
    guide coefficient magnetic magneticSize
    (compute_magnetic_spec shape potential current electric guide coefficient input)
  obtain ⟨currentOut, runJ, rowsJ⟩ := fill_rows layout shape .Current potential magneticOut electric
    guide coefficient current currentSize
    (compute_current_spec shape potential magneticOut electric guide coefficient rowsB)
  obtain ⟨quadrature, runQ, rowsQ⟩ := fill_rows layout shape .Quadrature potential magneticOut currentOut
    guide coefficient rate rateSize
    (compute_quadrature_spec shape potential magneticOut currentOut guide coefficient rowsB rowsJ)
  obtain ⟨electricOut, runE, rowsE⟩ := fill_rows layout shape .Electric potential quadrature currentOut
    guide coefficient electric electricSize
    (compute_electric_spec shape potential quadrature currentOut guide coefficient rowsQ)
  obtain ⟨rateOut, runR, rowsR⟩ := fill_rows layout shape .Rate potential electricOut currentOut
    guide coefficient quadrature (rowsQ.length.trans shape.sites.symm)
    (compute_rate_spec shape potential electricOut currentOut guide coefficient rowsE)
  have reports := diagnostics_zero shape count potential magneticOut electricOut rateOut guide
    coefficient a input rowsB rowsE rowsR
  refine ⟨magneticOut, currentOut, electricOut, rateOut, ?_, ⟨rowsB, rowsJ, rowsE, rowsR⟩⟩
  simp only [replay, runB, runJ, runQ, runE, runR, reports, bind_tc_ok]

/-- info: 'Mhd.HallReplay.replay_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms replay_spec

end

end Mhd.HallReplay
