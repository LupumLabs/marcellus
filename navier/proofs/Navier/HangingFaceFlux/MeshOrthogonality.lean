import Mathlib.Data.Fin.SuccPredOrder
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Order.SuccPred.IntervalSucc
import Navier.HangingFaceFlux.Volume

/-! Classical midpoint witnesses on a tensor partition of a rectangle. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped BigOperators Function

namespace Navier.HangingFaceFlux

noncomputable section

/-- A strictly ordered tensor partition, with a positive number of cells on each axis. -/
structure RectGrid (nx ny : ℕ) where
  x : Fin (nx + 2) → ℝ
  y : Fin (ny + 2) → ℝ
  x_strict : StrictMono x
  y_strict : StrictMono y

namespace RectGrid

abbrev Cell (nx ny : ℕ) := Fin (nx + 1) × Fin (ny + 1)

variable {nx ny : ℕ} (grid : RectGrid nx ny)

def xLower (i : Fin (nx + 1)) : ℝ := grid.x i.castSucc

def xUpper (i : Fin (nx + 1)) : ℝ := grid.x i.succ

def yLower (j : Fin (ny + 1)) : ℝ := grid.y j.castSucc

def yUpper (j : Fin (ny + 1)) : ℝ := grid.y j.succ

theorem xLower_lt_xUpper (i : Fin (nx + 1)) : grid.xLower i < grid.xUpper i :=
  grid.x_strict Fin.castSucc_lt_succ

theorem yLower_lt_yUpper (j : Fin (ny + 1)) : grid.yLower j < grid.yUpper j :=
  grid.y_strict Fin.castSucc_lt_succ

def domain : Set ℂ :=
  Ioo (grid.x 0) (grid.x (Fin.last (nx + 1))) ×ℂ
    Ioo (grid.y 0) (grid.y (Fin.last (ny + 1)))

def closedDomain : Set ℂ :=
  Icc (grid.x 0) (grid.x (Fin.last (nx + 1))) ×ℂ
    Icc (grid.y 0) (grid.y (Fin.last (ny + 1)))

private def halfOpenDomain : Set ℂ :=
  Ioc (grid.x 0) (grid.x (Fin.last (nx + 1))) ×ℂ
    Ioc (grid.y 0) (grid.y (Fin.last (ny + 1)))

/-- Half-open integration cells assign each point to at most one cell. -/
def cell (c : Cell nx ny) : Set ℂ :=
  Ioc (grid.xLower c.1) (grid.xUpper c.1) ×ℂ Ioc (grid.yLower c.2) (grid.yUpper c.2)

def closedCell (c : Cell nx ny) : Set ℂ :=
  Icc (grid.xLower c.1) (grid.xUpper c.1) ×ℂ Icc (grid.yLower c.2) (grid.yUpper c.2)

def openCell (c : Cell nx ny) : Set ℂ :=
  Ioo (grid.xLower c.1) (grid.xUpper c.1) ×ℂ Ioo (grid.yLower c.2) (grid.yUpper c.2)

theorem domain_subset_closedDomain : grid.domain ⊆ grid.closedDomain :=
  fun _ hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩

theorem closedCell_subset_closedDomain (c : Cell nx ny) :
    grid.closedCell c ⊆ grid.closedDomain := by
  intro z hz
  exact ⟨Icc_subset_Icc (grid.x_strict.monotone (Fin.zero_le _))
      (grid.x_strict.monotone (Fin.le_last _)) hz.1,
    Icc_subset_Icc (grid.y_strict.monotone (Fin.zero_le _))
      (grid.y_strict.monotone (Fin.le_last _)) hz.2⟩

theorem openCell_subset_domain (c : Cell nx ny) : grid.openCell c ⊆ grid.domain := by
  intro z hz
  exact ⟨Ioo_subset_Ioo (grid.x_strict.monotone (Fin.zero_le _))
      (grid.x_strict.monotone (Fin.le_last _)) hz.1,
    Ioo_subset_Ioo (grid.y_strict.monotone (Fin.zero_le _))
      (grid.y_strict.monotone (Fin.le_last _)) hz.2⟩

private theorem cell_subset_closedCell (c : Cell nx ny) : grid.cell c ⊆ grid.closedCell c :=
  fun _ hz => ⟨Ioc_subset_Icc_self hz.1, Ioc_subset_Icc_self hz.2⟩

private theorem measurableSet_reProdIm {s t : Set ℝ} (hs : MeasurableSet s)
    (ht : MeasurableSet t) : MeasurableSet (s ×ℂ t) :=
  (hs.prod ht).preimage Complex.measurableEquivRealProd.measurable

theorem measurableSet_domain : MeasurableSet grid.domain :=
  measurableSet_reProdIm measurableSet_Ioo measurableSet_Ioo

private theorem measurableSet_cell (c : Cell nx ny) : MeasurableSet (grid.cell c) :=
  measurableSet_reProdIm measurableSet_Ioc measurableSet_Ioc

private theorem measurableSet_openCell (c : Cell nx ny) : MeasurableSet (grid.openCell c) :=
  measurableSet_reProdIm measurableSet_Ioo measurableSet_Ioo

private theorem isCompact_closedDomain : IsCompact grid.closedDomain :=
  isCompact_Icc.reProdIm isCompact_Icc

private theorem isCompact_closedCell (c : Cell nx ny) : IsCompact (grid.closedCell c) :=
  isCompact_Icc.reProdIm isCompact_Icc

/-- Almost-everywhere equality on each axis gives equality of the planar sets. -/
theorem reProdIm_ae_eq {s s' t t' : Set ℝ}
    (hs : s =ᵐ[volume] s') (ht : t =ᵐ[volume] t') : (s ×ℂ t) =ᵐ[volume] (s' ×ℂ t') :=
  Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae_eq_comp
    (Measure.set_prod_ae_eq hs ht)

private theorem domain_ae_eq_halfOpenDomain : grid.domain =ᵐ[volume] grid.halfOpenDomain :=
  reProdIm_ae_eq Ioo_ae_eq_Ioc Ioo_ae_eq_Ioc

private theorem cell_ae_eq_openCell (c : Cell nx ny) : grid.cell c =ᵐ[volume] grid.openCell c :=
  reProdIm_ae_eq Ioo_ae_eq_Ioc.symm Ioo_ae_eq_Ioc.symm

private theorem cell_ae_eq_closedCell (c : Cell nx ny) :
    grid.cell c =ᵐ[volume] grid.closedCell c :=
  reProdIm_ae_eq Ioc_ae_eq_Icc Ioc_ae_eq_Icc

private theorem iUnion_adjacent_Ioc {n : ℕ} {points : Fin (n + 1) → ℝ} (hm : Monotone points) :
    (⋃ i : Fin n, Ioc (points i.castSucc) (points i.succ)) =
      Ioc (points 0) (points (Fin.last n)) := by
  rw [← hm.biUnion_Ico_Ioc_map_succ 0 (Fin.last n)]
  ext x
  simp only [mem_iUnion, mem_Ico, Fin.zero_le, true_and]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.castSucc, i.castSucc_lt_last, by simpa using hi⟩
  · rintro ⟨i, hi, hx⟩
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi.ne
    exact ⟨j, by simpa using hx⟩

private theorem iUnion_cell : (⋃ c, grid.cell c) = grid.halfOpenDomain := by
  have hx : (⋃ i, Ioc (grid.xLower i) (grid.xUpper i)) =
      Ioc (grid.x 0) (grid.x (Fin.last (nx + 1))) :=
    iUnion_adjacent_Ioc grid.x_strict.monotone
  have hy : (⋃ j, Ioc (grid.yLower j) (grid.yUpper j)) =
      Ioc (grid.y 0) (grid.y (Fin.last (ny + 1))) :=
    iUnion_adjacent_Ioc grid.y_strict.monotone
  rw [halfOpenDomain, ← hx, ← hy]
  ext z
  simp only [mem_iUnion, Complex.mem_reProdIm]
  constructor
  · rintro ⟨c, hx, hy⟩
    exact ⟨⟨c.1, hx⟩, ⟨c.2, hy⟩⟩
  · rintro ⟨⟨i, hx⟩, ⟨j, hy⟩⟩
    exact ⟨(i, j), hx, hy⟩

/-- The half-open cells of a tensor grid are pairwise disjoint. -/
theorem disjoint_cells : Pairwise (Disjoint on grid.cell) := by
  intro c d hd
  refine Set.disjoint_left.2 fun z hc hz => ?_
  by_cases he : c.1 = d.1
  · have hne : c.2 ≠ d.2 := fun h => hd (Prod.ext he h)
    have hj : Disjoint (Ioc (grid.yLower c.2) (grid.yUpper c.2))
        (Ioc (grid.yLower d.2) (grid.yUpper d.2)) := by
      simpa [yLower, yUpper] using
        grid.y_strict.monotone.pairwise_disjoint_on_Ioc_succ
          (show c.2.castSucc ≠ d.2.castSucc from fun h => hne (Fin.castSucc_inj.mp h))
    exact Set.disjoint_left.1 hj hc.2 hz.2
  · have hi : Disjoint (Ioc (grid.xLower c.1) (grid.xUpper c.1))
        (Ioc (grid.xLower d.1) (grid.xUpper d.1)) := by
      simpa [xLower, xUpper] using
        grid.x_strict.monotone.pairwise_disjoint_on_Ioc_succ
          (show c.1.castSucc ≠ d.1.castSucc from fun h => he (Fin.castSucc_inj.mp h))
    exact Set.disjoint_left.1 hi hc.1 hz.1

/-- Assemble cell fields using the disjoint integration cells. -/
def assemble {E : Type*} [AddCommMonoid E] (f : Cell nx ny → ℂ → E) (z : ℂ) : E :=
  ∑ c, (grid.cell c).indicator (f c) z

/-- On a half-open cell the assembled field is its assigned cell field. -/
theorem assemble_apply_of_mem {E : Type*} [AddCommMonoid E] (f : Cell nx ny → ℂ → E)
    {z : ℂ} {c : Cell nx ny} (hc : z ∈ grid.cell c) : grid.assemble f z = f c z := by
  classical
  unfold assemble
  rw [Finset.sum_eq_single c]
  · exact indicator_of_mem hc _
  · intro d _ hd
    exact indicator_of_notMem
      (fun hz => Set.disjoint_left.1 (grid.disjoint_cells hd) hz hc) _
  · simp

/-- Every point of the physical rectangle belongs to a half-open integration cell. -/
theorem exists_mem_cell {z : ℂ} (hz : z ∈ grid.domain) : ∃ c, z ∈ grid.cell c := by
  apply mem_iUnion.mp
  rw [grid.iUnion_cell]
  exact ⟨Ioo_subset_Ioc_self hz.1, Ioo_subset_Ioc_self hz.2⟩

theorem assemble_const_ae {E : Type*} [AddCommMonoid E] (f : ℂ → E) :
    grid.assemble (fun _ => f) =ᵐ[volume.restrict grid.domain] f := by
  filter_upwards [ae_restrict_mem (μ := volume) grid.measurableSet_domain] with z hz
  obtain ⟨c, hc⟩ := grid.exists_mem_cell hz
  exact grid.assemble_apply_of_mem (fun _ => f) hc

/-- The half-open cells tile the half-open physical rectangle. -/
theorem iUnion_cell_eq :
    (⋃ c, grid.cell c) =
      Ioc (grid.x 0) (grid.x (Fin.last (nx + 1))) ×ℂ
        Ioc (grid.y 0) (grid.y (Fin.last (ny + 1))) :=
  grid.iUnion_cell

/-- Transport a planar rectangle integral to the real product coordinates. -/
theorem integral_reProdIm_eq_prod (s t : Set ℝ) (f : ℂ → ℝ) :
    (∫ z in s ×ℂ t, f z) = ∫ xy in s ×ˢ t, f ⟨xy.1, xy.2⟩ := by
  exact Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun xy : ℝ × ℝ => f ⟨xy.1, xy.2⟩) (s ×ˢ t)

/-- Integrate a continuous field over the physical rectangle, with the horizontal integral first. -/
theorem integral_domain_eq_iterated {f : ℂ → ℝ} (hf : ContinuousOn f grid.closedDomain) :
    (∫ z in grid.domain, f z) =
      ∫ y in grid.y 0..grid.y (Fin.last (ny + 1)),
        ∫ x in grid.x 0..grid.x (Fin.last (nx + 1)), f ⟨x, y⟩ := by
  have hx : grid.x 0 ≤ grid.x (Fin.last (nx + 1)) := grid.x_strict.monotone (Fin.zero_le _)
  have hy : grid.y 0 ≤ grid.y (Fin.last (ny + 1)) := grid.y_strict.monotone (Fin.zero_le _)
  let g : ℝ × ℝ → ℝ := fun xy => f ⟨xy.1, xy.2⟩
  have hc : ContinuousOn g (Icc (grid.x 0) (grid.x (Fin.last (nx + 1))) ×ˢ
      Icc (grid.y 0) (grid.y (Fin.last (ny + 1)))) :=
    hf.comp Complex.equivRealProdCLM.symm.continuous.continuousOn (fun _ hz => hz)
  rw [setIntegral_congr_set grid.domain_ae_eq_halfOpenDomain, halfOpenDomain,
    integral_reProdIm_eq_prod, intervalIntegral.integral_of_le hy]
  simp_rw [intervalIntegral.integral_of_le hx]
  change (∫ xy in _ ×ˢ _, g xy ∂(volume.prod volume)) = _
  rw [← Measure.prod_restrict]
  exact integral_prod_symm g (by
    rw [Measure.prod_restrict]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))

private theorem integral_on_cells {f : ℂ → ℝ} {piece : Cell nx ny → ℂ → ℝ}
    (hf : ∀ c, ContinuousOn (piece c) (grid.closedCell c))
    (hp : ∀ c, EqOn f (piece c) (grid.cell c)) :
    (∫ z in grid.domain, f z) = ∑ c, ∫ z in grid.cell c, piece c z := by
  rw [setIntegral_congr_set grid.domain_ae_eq_halfOpenDomain, ← grid.iUnion_cell]
  calc
    _ = ∑ c, ∫ z in grid.cell c, f z := integral_iUnion_fintype grid.measurableSet_cell
      grid.disjoint_cells fun c => (integrableOn_congr_fun (hp c) (grid.measurableSet_cell c)).2
        (((hf c).integrableOn_compact (grid.isCompact_closedCell c)).mono_set
          (grid.cell_subset_closedCell c))
    _ = _ := Finset.sum_congr rfl fun c _ => setIntegral_congr_fun (grid.measurableSet_cell c) (hp c)

private theorem memLp_assemble (f : Cell nx ny → ℂ → ℂ)
    (hf : ∀ c, ContinuousOn (f c) (grid.closedCell c)) :
    MemLp (grid.assemble f) 2 (volume.restrict grid.domain) := by
  apply MemLp.restrict
  unfold assemble
  refine memLp_finsetSum Finset.univ fun c _ => (memLp_indicator_iff_restrict
    (grid.measurableSet_cell c)).2 ?_
  have mem : MemLp (f c) 2 (volume.restrict (grid.closedCell c)) :=
    (memLp_two_iff_integrable_sq_norm
      ((hf c).aestronglyMeasurable (grid.isCompact_closedCell c).measurableSet)).2
        (((hf c).norm.pow 2).integrableOn_compact (grid.isCompact_closedCell c))
  exact mem.mono_measure (Measure.restrict_mono_set _ (grid.cell_subset_closedCell c))

end RectGrid

/-- Classical planar divergence in the same complex coordinates as the physical flux. -/
def planarDivergence (flux : ℂ → ℂ) (z : ℂ) : ℝ :=
  (fderiv ℝ flux z 1).re + (fderiv ℝ flux z Complex.I).im

/-- A cellwise reconstruction for prescribed source and Dirichlet data. -/
structure RectReconstruction {nx ny : ℕ} (grid : RectGrid nx ny) (load boundary : ℂ → ℝ) where
  potential : RectGrid.Cell nx ny → ℂ → ℝ
  flux : RectGrid.Cell nx ny → ℂ → ℂ
  cell_smooth : ∀ c, ∃ U, IsOpen U ∧ grid.closedCell c ⊆ U ∧
    ContDiffOn ℝ 1 (potential c) U ∧ ContDiffOn ℝ 1 (flux c) U
  outer_trace : ∀ c z, z ∈ grid.closedCell c → z ∉ grid.domain → potential c z = boundary z
  vertical_trace : ∀ (i : Fin nx) (j : Fin (ny + 1)) y, y ∈ Icc (grid.yLower j) (grid.yUpper j) →
    let z : ℂ := ⟨grid.xUpper i.castSucc, y⟩
    potential (i.castSucc, j) z = potential (i.succ, j) z ∧
      (flux (i.castSucc, j) z).re = (flux (i.succ, j) z).re
  horizontal_trace : ∀ (i : Fin (nx + 1)) (j : Fin ny) x, x ∈ Icc (grid.xLower i) (grid.xUpper i) →
    let z : ℂ := ⟨x, grid.yUpper j.castSucc⟩
    potential (i, j.castSucc) z = potential (i, j.succ) z ∧
      (flux (i, j.castSucc) z).im = (flux (i, j.succ) z).im
  cell_divergence : ∀ c, EqOn (planarDivergence (flux c)) load (grid.openCell c)

/-- A classical solution carrying the same exterior trace and source. -/
structure RectExactPressure {nx ny : ℕ} (grid : RectGrid nx ny) (κ : ℝ)
    (load boundary p : ℂ → ℝ) : Prop where
  smooth : ∃ U, IsOpen U ∧ grid.closedDomain ⊆ U ∧ ContDiffOn ℝ 2 p U
  outer_trace : EqOn p boundary (grid.closedDomain \ grid.domain)
  divergence : EqOn (planarDivergence (physicalFlux κ p)) load grid.domain


namespace RectExactPressure

variable {nx ny : ℕ} {grid : RectGrid nx ny} {κ : ℝ} {load boundary p : ℂ → ℝ}

theorem exactFluxMem (solution : RectExactPressure grid κ load boundary p) :
    MemLp (physicalFlux κ p) 2 (volume.restrict grid.domain) := by
  obtain ⟨U, hU, hclosed, smooth⟩ := solution.smooth
  have continuous : ContinuousOn (physicalFlux κ p) grid.closedDomain :=
    (continuousOn_physicalFlux hU (smooth.of_le (by norm_num))).mono hclosed
  have mem : MemLp (physicalFlux κ p) 2 (volume.restrict grid.closedDomain) :=
    (memLp_two_iff_integrable_sq_norm
      (continuous.aestronglyMeasurable grid.isCompact_closedDomain.measurableSet)).2
        ((continuous.norm.pow 2).integrableOn_compact grid.isCompact_closedDomain)
  exact mem.mono_measure (Measure.restrict_mono_set _ grid.domain_subset_closedDomain)

end RectExactPressure

namespace RectReconstruction

variable {nx ny : ℕ} {grid : RectGrid nx ny} {load boundary : ℂ → ℝ}
variable (reconstruction : RectReconstruction grid load boundary)

private theorem continuousOn_constitutiveFlux (κ : ℝ) (c : RectGrid.Cell nx ny) :
    ContinuousOn (physicalFlux κ (reconstruction.potential c)) (grid.closedCell c) := by
  obtain ⟨U, hU, hclosed, smooth, _⟩ := reconstruction.cell_smooth c
  exact (continuousOn_physicalFlux hU smooth).mono hclosed

private theorem continuousOn_equilibratedFlux (c : RectGrid.Cell nx ny) :
    ContinuousOn (reconstruction.flux c) (grid.closedCell c) := by
  obtain ⟨U, _, hclosed, _, smooth⟩ := reconstruction.cell_smooth c
  exact smooth.continuousOn.mono hclosed

/-- The constitutive flux of the potential on each separate cell. -/
def conformingLp (κ : ℝ) : Lp ℂ 2 (volume.restrict grid.domain) :=
  (grid.memLp_assemble _ (reconstruction.continuousOn_constitutiveFlux κ)).toLp _

/-- The equilibrated flux assembled on the same physical rectangle. -/
def equilibratedLp : Lp ℂ 2 (volume.restrict grid.domain) :=
  (grid.memLp_assemble _ reconstruction.continuousOn_equilibratedFlux).toLp _

theorem conformingLp_ae (κ : ℝ) :
    (reconstruction.conformingLp κ : ℂ → ℂ) =ᵐ[volume.restrict grid.domain]
      grid.assemble (fun c => physicalFlux κ (reconstruction.potential c)) :=
  MemLp.coeFn_toLp _

theorem equilibratedLp_ae :
    (reconstruction.equilibratedLp : ℂ → ℂ) =ᵐ[volume.restrict grid.domain]
      grid.assemble reconstruction.flux :=
  MemLp.coeFn_toLp _

theorem mismatch_norm_sq_eq_integral (κ : ℝ) :
    ‖reconstruction.equilibratedLp - reconstruction.conformingLp κ‖ ^ 2 =
      ∫ z in grid.domain, ‖grid.assemble reconstruction.flux z -
        grid.assemble (fun c => physicalFlux κ (reconstruction.potential c)) z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub reconstruction.equilibratedLp (reconstruction.conformingLp κ),
    reconstruction.conformingLp_ae κ, reconstruction.equilibratedLp_ae] with z hs hc he
  rw [hs, Pi.sub_apply, he, hc, real_inner_self_eq_norm_sq]

/-- The squared constitutive mismatch is the sum of the cellwise squared residuals. -/
theorem mismatch_norm_sq (κ : ℝ) :
    ‖reconstruction.equilibratedLp - reconstruction.conformingLp κ‖ ^ 2 =
      ∑ c, ∫ z in grid.cell c, ‖reconstruction.flux c z -
        physicalFlux κ (reconstruction.potential c) z‖ ^ 2 := by
  rw [reconstruction.mismatch_norm_sq_eq_integral κ]
  apply grid.integral_on_cells
  · intro c
    exact ((reconstruction.continuousOn_equilibratedFlux c).sub
      (reconstruction.continuousOn_constitutiveFlux κ c)).norm.pow 2
  · intro c z hz
    dsimp
    rw [grid.assemble_apply_of_mem _ hz, grid.assemble_apply_of_mem _ hz]

end RectReconstruction


private theorem contDiffOn_physicalFlux {κ : ℝ} {p : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (smooth : ContDiffOn ℝ 2 p U) : ContDiffOn ℝ 1 (physicalFlux κ p) U := by
  have hd : ContDiffOn ℝ 1 (fderiv ℝ p) U := smooth.fderiv_of_isOpen hU (by norm_num)
  change ContDiffOn ℝ 1 (Complex.equivRealProdCLM.symm ∘
    fun z => (horizontalFlux κ p z, -κ * fderiv ℝ p z Complex.I)) U
  unfold horizontalFlux
  fun_prop

private theorem continuousOn_planarDivergence {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (smooth : ContDiffOn ℝ 1 F U) : ContinuousOn (planarDivergence F) U := by
  have hd := smooth.continuousOn_fderiv_of_isOpen hU le_rfl
  unfold planarDivergence
  fun_prop

/-- Integrate planar divergence over a rectangle using outward face signs. -/
theorem integral_planarDivergence_box {F : ℂ → ℂ} {U : Set ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hU : IsOpen U)
    (hbox : Icc a b ×ℂ Icc c d ⊆ U) (smooth : ContDiffOn ℝ 1 F U) :
    (∫ z in Icc a b ×ℂ Icc c d, planarDivergence F z) =
      ((∫ y in c..d, (F ⟨b, y⟩).re) - ∫ y in c..d, (F ⟨a, y⟩).re) +
      ((∫ x in a..b, (F ⟨x, d⟩).im) - ∫ x in a..b, (F ⟨x, c⟩).im) := by
  let e := Complex.equivRealProdCLM.symm
  let f : ℝ × ℝ → ℝ := fun xy => (F (e xy)).re
  let g : ℝ × ℝ → ℝ := fun xy => (F (e xy)).im
  let D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℂ) :=
    fun xy => (fderiv ℝ F (e xy)).comp e.toContinuousLinearMap
  let df : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun xy => Complex.reCLM.comp (D xy)
  let dg : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun xy => Complex.imCLM.comp (D xy)
  have hmap : MapsTo e (Icc (a, c) (b, d)) U := by
    rw [Icc_prod_eq]
    exact fun _ hxy => hbox hxy
  have hcont : ContinuousOn (F ∘ e) (Icc (a, c) (b, d)) :=
    smooth.continuousOn.comp e.continuous.continuousOn hmap
  have hdiff (xy : ℝ × ℝ) (hxy : xy ∈ Ioo a b ×ˢ Ioo c d) :
      HasFDerivAt (F ∘ e) (D xy) xy := by
    have hmem : e xy ∈ U := hbox ⟨Ioo_subset_Icc_self hxy.1, Ioo_subset_Icc_self hxy.2⟩
    exact ((smooth.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hmem)).hasFDerivAt.comp xy e.toContinuousLinearMap.hasFDerivAt
  have trace (xy : ℝ × ℝ) : df xy (1, 0) + dg xy (0, 1) = planarDivergence F (e xy) := rfl
  have hInt : IntegrableOn (fun xy => df xy (1, 0) + dg xy (0, 1)) (Icc (a, c) (b, d)) := by
    simp_rw [trace]
    exact (((continuousOn_planarDivergence hU smooth).comp e.continuous.continuousOn
      hmap).integrableOn_compact isCompact_Icc)
  have thm := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g df dg (a, c) (b, d)
    ⟨hab, hcd⟩ (Complex.continuous_re.comp_continuousOn hcont)
    (Complex.continuous_im.comp_continuousOn hcont)
    (fun xy hxy => Complex.reCLM.hasFDerivAt.comp xy (hdiff xy hxy))
    (fun xy hxy => Complex.imCLM.hasFDerivAt.comp xy (hdiff xy hxy)) hInt
  rw [RectGrid.integral_reProdIm_eq_prod, Icc_prod_Icc]
  have eqCoord (xy : ℝ × ℝ) : e xy = (⟨xy.1, xy.2⟩ : ℂ) := rfl
  simp only [trace, f, g, eqCoord] at thm
  linarith only [thm]

private theorem planarDivergence_errorProduct {κ : ℝ} {p v : ℂ → ℝ} {t : ℂ → ℂ} {z : ℂ}
    (hp : DifferentiableAt ℝ p z) (hv : DifferentiableAt ℝ v z)
    (hj : DifferentiableAt ℝ (physicalFlux κ p) z) (ht : DifferentiableAt ℝ t z)
    (hd : planarDivergence (physicalFlux κ p) z = planarDivergence t z) :
    planarDivergence (fun y => (-κ * (p y - v y)) • (physicalFlux κ p y - t y)) z =
      ⟪physicalFlux κ p z - physicalFlux κ v z, physicalFlux κ p z - t z⟫_ℝ := by
  have hscale : DifferentiableAt ℝ (fun y => -κ * (p y - v y)) z :=
    (hp.sub hv).const_mul (-κ)
  have hflux : DifferentiableAt ℝ (fun y => physicalFlux κ p y - t y) z := hj.sub ht
  have hpotential : DifferentiableAt ℝ (fun y => p y - v y) z := hp.sub hv
  have scalarDeriv : fderiv ℝ (fun y => -κ * (p y - v y)) z =
      (-κ) • (fderiv ℝ p z - fderiv ℝ v z) := by
    rw [fderiv_const_mul hpotential, fderiv_fun_sub hp hv]
  calc
    _ = ⟪physicalFlux κ p z - physicalFlux κ v z, physicalFlux κ p z - t z⟫_ℝ +
        (-κ * (p z - v z)) *
          (planarDivergence (physicalFlux κ p) z - planarDivergence t z) := by
      simp only [planarDivergence, fderiv_fun_smul hscale hflux,
        scalarDeriv, fderiv_fun_sub hj ht, add_apply, sub_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, Complex.add_re, Complex.add_im,
        Complex.smul_re, Complex.smul_im, Complex.sub_re, Complex.sub_im, smul_eq_mul,
        Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      simp only [physicalFlux, horizontalFlux]
      ring
    _ = _ := by rw [hd, sub_self, mul_zero, add_zero]

namespace RectReconstruction

variable {nx ny : ℕ} {grid : RectGrid nx ny} {load boundary p : ℂ → ℝ} {κ : ℝ}
variable (reconstruction : RectReconstruction grid load boundary)

/-- The divergence identity compares the errors through a product with the pressure error. -/
private def errorProduct (κ : ℝ) (p : ℂ → ℝ) (c : RectGrid.Cell nx ny) (z : ℂ) : ℂ :=
  (-κ * (p z - reconstruction.potential c z)) •
    (physicalFlux κ p z - reconstruction.flux c z)

/-- The vertical edge error pairing oriented along positive x. -/
def verticalEdge (κ : ℝ) (p : ℂ → ℝ) (c : RectGrid.Cell nx ny) (x : ℝ) : ℝ :=
  ∫ y in grid.yLower c.2..grid.yUpper c.2, (reconstruction.errorProduct κ p c ⟨x, y⟩).re

theorem verticalEdge_eq_integral (κ : ℝ) (p : ℂ → ℝ) (c : RectGrid.Cell nx ny) (x : ℝ) :
    reconstruction.verticalEdge κ p c x =
      ∫ y in grid.yLower c.2..grid.yUpper c.2,
        (-κ * (p ⟨x, y⟩ - reconstruction.potential c ⟨x, y⟩)) *
          ((physicalFlux κ p ⟨x, y⟩).re - (reconstruction.flux c ⟨x, y⟩).re) := by
  simp only [verticalEdge, errorProduct, Complex.smul_re, Complex.sub_re, smul_eq_mul]

private def horizontalEdge (κ : ℝ) (p : ℂ → ℝ) (c : RectGrid.Cell nx ny) (y : ℝ) : ℝ :=
  ∫ x in grid.xLower c.1..grid.xUpper c.1, (reconstruction.errorProduct κ p c ⟨x, y⟩).im

private theorem integral_cell_inner_eq_edges (solution : RectExactPressure grid κ load boundary p)
    (c : RectGrid.Cell nx ny) :
    (∫ z in grid.cell c,
      ⟪physicalFlux κ p z - physicalFlux κ (reconstruction.potential c) z,
        physicalFlux κ p z - reconstruction.flux c z⟫_ℝ) =
      (reconstruction.verticalEdge κ p c (grid.xUpper c.1) -
        reconstruction.verticalEdge κ p c (grid.xLower c.1)) +
      (reconstruction.horizontalEdge κ p c (grid.yUpper c.2) -
        reconstruction.horizontalEdge κ p c (grid.yLower c.2)) := by
  obtain ⟨U, hU, hpbox, hp⟩ := solution.smooth
  obtain ⟨V, hV, hcbox, hv, ht⟩ := reconstruction.cell_smooth c
  let F := reconstruction.errorProduct κ p c
  have hbox : grid.closedCell c ⊆ U ∩ V :=
    fun _ hz => ⟨hpbox (grid.closedCell_subset_closedDomain c hz), hcbox hz⟩
  have hp' : ContDiffOn ℝ 1 p U := hp.of_le (by norm_num)
  have hj := contDiffOn_physicalFlux (κ := κ) hU hp
  have hF : ContDiffOn ℝ 1 F (U ∩ V) := by
    have hp₁ := hp'.mono (inter_subset_left : U ∩ V ⊆ U)
    have hv₁ := hv.mono (inter_subset_right : U ∩ V ⊆ V)
    have hj₁ := hj.mono (inter_subset_left : U ∩ V ⊆ U)
    have ht₁ := ht.mono (inter_subset_right : U ∩ V ⊆ V)
    unfold F errorProduct
    fun_prop
  calc
    _ = ∫ z in grid.openCell c,
        ⟪physicalFlux κ p z - physicalFlux κ (reconstruction.potential c) z,
          physicalFlux κ p z - reconstruction.flux c z⟫_ℝ :=
      setIntegral_congr_set (grid.cell_ae_eq_openCell c)
    _ = ∫ z in grid.openCell c, planarDivergence F z := by
      apply setIntegral_congr_fun (grid.measurableSet_openCell c)
      intro z hz
      have hmem : z ∈ U ∩ V := hbox ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
      exact (planarDivergence_errorProduct
        (hp'.differentiableOn one_ne_zero |>.differentiableAt (hU.mem_nhds hmem.1))
        (hv.differentiableOn one_ne_zero |>.differentiableAt (hV.mem_nhds hmem.2))
        (hj.differentiableOn one_ne_zero |>.differentiableAt (hU.mem_nhds hmem.1))
        (ht.differentiableOn one_ne_zero |>.differentiableAt (hV.mem_nhds hmem.2))
        ((solution.divergence (grid.openCell_subset_domain c hz)).trans
          (reconstruction.cell_divergence c hz).symm)).symm
    _ = ∫ z in grid.closedCell c, planarDivergence F z :=
      setIntegral_congr_set ((grid.cell_ae_eq_openCell c).symm.trans (grid.cell_ae_eq_closedCell c))
    _ = _ := integral_planarDivergence_box (grid.xLower_lt_xUpper c.1).le
      (grid.yLower_lt_yUpper c.2).le (hU.inter hV) hbox hF


private theorem errorProduct_zero_of_exterior (solution : RectExactPressure grid κ load boundary p)
    {c : RectGrid.Cell nx ny} {z : ℂ} (hz : z ∈ grid.closedCell c) (outside : z ∉ grid.domain) :
    reconstruction.errorProduct κ p c z = 0 := by
  rw [errorProduct, reconstruction.outer_trace c z hz outside,
    solution.outer_trace ⟨grid.closedCell_subset_closedDomain c hz, outside⟩,
    sub_self, mul_zero, zero_smul]

private theorem verticalEdge_zero_of_exterior (solution : RectExactPressure grid κ load boundary p)
    (c : RectGrid.Cell nx ny) {x : ℝ} (hx : x ∈ Icc (grid.xLower c.1) (grid.xUpper c.1))
    (outside : x ∉ Ioo (grid.x 0) (grid.x (Fin.last (nx + 1)))) :
    reconstruction.verticalEdge κ p c x = 0 := by
  calc
    _ = ∫ _ in grid.yLower c.2..grid.yUpper c.2, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (grid.yLower_lt_yUpper c.2).le]
      intro y hy
      change (reconstruction.errorProduct κ p c ⟨x, y⟩).re = 0
      rw [reconstruction.errorProduct_zero_of_exterior solution (c := c) (z := ⟨x, y⟩)
        ⟨hx, hy⟩ (fun hz => outside hz.1), Complex.zero_re]
    _ = 0 := intervalIntegral.integral_zero

private theorem horizontalEdge_zero_of_exterior
    (solution : RectExactPressure grid κ load boundary p) (c : RectGrid.Cell nx ny) {y : ℝ}
    (hy : y ∈ Icc (grid.yLower c.2) (grid.yUpper c.2))
    (outside : y ∉ Ioo (grid.y 0) (grid.y (Fin.last (ny + 1)))) :
    reconstruction.horizontalEdge κ p c y = 0 := by
  calc
    _ = ∫ _ in grid.xLower c.1..grid.xUpper c.1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (grid.xLower_lt_xUpper c.1).le]
      intro x hx
      change (reconstruction.errorProduct κ p c ⟨x, y⟩).im = 0
      rw [reconstruction.errorProduct_zero_of_exterior solution (c := c) (z := ⟨x, y⟩)
        ⟨hx, hy⟩ (fun hz => outside hz.2), Complex.zero_im]
    _ = 0 := intervalIntegral.integral_zero

private theorem verticalEdge_match (κ : ℝ) (p : ℂ → ℝ) (i : Fin nx) (j : Fin (ny + 1)) :
    reconstruction.verticalEdge κ p (i.castSucc, j) (grid.xUpper i.castSucc) =
      reconstruction.verticalEdge κ p (i.succ, j) (grid.xLower i.succ) := by
  have shared : grid.xLower i.succ = grid.xUpper i.castSucc := congrArg grid.x (Fin.ext rfl)
  rw [shared]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (grid.yLower_lt_yUpper j).le]
  intro y hy
  obtain ⟨potentialMatch, fluxMatch⟩ := reconstruction.vertical_trace i j y hy
  simp only [errorProduct, Complex.smul_re, Complex.sub_re, potentialMatch, fluxMatch]

private theorem horizontalEdge_match (κ : ℝ) (p : ℂ → ℝ) (i : Fin (nx + 1)) (j : Fin ny) :
    reconstruction.horizontalEdge κ p (i, j.castSucc) (grid.yUpper j.castSucc) =
      reconstruction.horizontalEdge κ p (i, j.succ) (grid.yLower j.succ) := by
  have shared : grid.yLower j.succ = grid.yUpper j.castSucc := congrArg grid.y (Fin.ext rfl)
  rw [shared]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (grid.xLower_lt_xUpper i).le]
  intro x hx
  obtain ⟨potentialMatch, fluxMatch⟩ := reconstruction.horizontal_trace i j x hx
  simp only [errorProduct, Complex.smul_im, Complex.sub_im, potentialMatch, fluxMatch]

private theorem sum_neighbouring_edges {n : ℕ} (lower upper : Fin (n + 1) → ℝ)
    (hl : lower 0 = 0) (hu : upper (Fin.last n) = 0)
    (shared : ∀ i : Fin n, upper i.castSucc = lower i.succ) :
    (∑ i, (upper i - lower i)) = 0 := by
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc upper, Fin.sum_univ_succ lower, hl, hu]
  simp [shared]

private theorem sum_verticalEdges_eq_zero (solution : RectExactPressure grid κ load boundary p) :
    (∑ c, (reconstruction.verticalEdge κ p c (grid.xUpper c.1) -
      reconstruction.verticalEdge κ p c (grid.xLower c.1))) = 0 := by
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_eq_zero
  intro j _
  apply sum_neighbouring_edges
  · apply reconstruction.verticalEdge_zero_of_exterior solution (0, j)
      ⟨le_rfl, (grid.xLower_lt_xUpper 0).le⟩
    simp [RectGrid.xLower]
  · apply reconstruction.verticalEdge_zero_of_exterior solution (Fin.last nx, j)
      ⟨(grid.xLower_lt_xUpper (Fin.last nx)).le, le_rfl⟩
    simp [RectGrid.xUpper]
  · exact fun i => reconstruction.verticalEdge_match κ p i j

private theorem sum_horizontalEdges_eq_zero (solution : RectExactPressure grid κ load boundary p) :
    (∑ c, (reconstruction.horizontalEdge κ p c (grid.yUpper c.2) -
      reconstruction.horizontalEdge κ p c (grid.yLower c.2))) = 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  apply sum_neighbouring_edges
  · apply reconstruction.horizontalEdge_zero_of_exterior solution (i, 0)
      ⟨le_rfl, (grid.yLower_lt_yUpper 0).le⟩
    simp [RectGrid.yLower]
  · apply reconstruction.horizontalEdge_zero_of_exterior solution (i, Fin.last ny)
      ⟨(grid.yLower_lt_yUpper (Fin.last ny)).le, le_rfl⟩
    simp [RectGrid.yUpper]
  · exact fun j => reconstruction.horizontalEdge_match κ p i j

/-- The classical mesh witnesses imply the real L² orthogonality needed by the midpoint bound. -/
theorem orthogonal (solution : RectExactPressure grid κ load boundary p) :
    ⟪solution.exactFluxMem.toLp _ - reconstruction.conformingLp κ,
      solution.exactFluxMem.toLp _ - reconstruction.equilibratedLp⟫_ℝ = 0 := by
  let exactFlux := physicalFlux κ p
  let constitutive := fun c => physicalFlux κ (reconstruction.potential c)
  let cellPairing := fun c z =>
    ⟪exactFlux z - constitutive c z, exactFlux z - reconstruction.flux c z⟫_ℝ
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ z in grid.domain,
        ⟪exactFlux z - grid.assemble constitutive z,
          exactFlux z - grid.assemble reconstruction.flux z⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (solution.exactFluxMem.toLp _) (reconstruction.conformingLp κ),
        Lp.coeFn_sub (solution.exactFluxMem.toLp _) reconstruction.equilibratedLp,
        solution.exactFluxMem.coeFn_toLp, reconstruction.conformingLp_ae κ,
        reconstruction.equilibratedLp_ae] with z hsubC hsubE hExact hC hE
      rw [hsubC, hsubE, Pi.sub_apply, Pi.sub_apply, hExact, hC, hE]
    _ = ∑ c, ∫ z in grid.cell c, cellPairing c z := by
      apply grid.integral_on_cells
      · intro c
        obtain ⟨U, hU, within, hp⟩ := solution.smooth
        have hj : ContinuousOn exactFlux (grid.closedCell c) :=
          (continuousOn_physicalFlux hU (hp.of_le (by norm_num))).mono
            ((grid.closedCell_subset_closedDomain c).trans within)
        exact (hj.sub (reconstruction.continuousOn_constitutiveFlux κ c)).inner
          (hj.sub (reconstruction.continuousOn_equilibratedFlux c))
      · intro c z hz
        dsimp only [cellPairing]
        rw [grid.assemble_apply_of_mem _ hz, grid.assemble_apply_of_mem _ hz]
    _ = ∑ c, ((reconstruction.verticalEdge κ p c (grid.xUpper c.1) -
        reconstruction.verticalEdge κ p c (grid.xLower c.1)) +
        (reconstruction.horizontalEdge κ p c (grid.yUpper c.2) -
        reconstruction.horizontalEdge κ p c (grid.yLower c.2))) :=
      Finset.sum_congr rfl fun c _ => reconstruction.integral_cell_inner_eq_edges solution c
    _ = 0 := by
      rw [Finset.sum_add_distrib, reconstruction.sum_verticalEdges_eq_zero solution,
        reconstruction.sum_horizontalEdges_eq_zero solution, add_zero]

end RectReconstruction

end

end Navier.HangingFaceFlux
