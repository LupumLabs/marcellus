import Navier.HangingFaceFlux.FrozenTrace.Geometry

/-! Cellwise classical divergence and integration by parts on the hanging mesh. -/

open MeasureTheory Set
open scoped BigOperators

namespace Navier.HangingFaceFlux.FrozenTrace

noncomputable section

namespace Square

theorem compact_closed (s : Square) : IsCompact s.closed :=
  isCompact_Icc.reProdIm isCompact_Icc

theorem cell_subset_closed (s : Square) : s.cell ⊆ s.closed :=
  fun _ hz => ⟨Ioc_subset_Icc_self hz.1, Ioc_subset_Icc_self hz.2⟩

theorem interior_subset_closed (s : Square) : s.interior ⊆ s.closed :=
  fun _ hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩

theorem cell_ae_closed (s : Square) : s.cell =ᵐ[volume] s.closed :=
  RectGrid.reProdIm_ae_eq Ioc_ae_eq_Icc Ioc_ae_eq_Icc

theorem cell_ae_interior (s : Square) : s.cell =ᵐ[volume] s.interior :=
  RectGrid.reProdIm_ae_eq Ioo_ae_eq_Ioc.symm Ioo_ae_eq_Ioc.symm

theorem measurable_interior (s : Square) : MeasurableSet s.interior :=
  (measurableSet_Ioo.prod measurableSet_Ioo).preimage Complex.measurableEquivRealProd.measurable

theorem integrable_cell {s : Square} {f : ℂ → ℝ} (hf : ContinuousOn f s.closed) :
    IntegrableOn f s.cell :=
  (hf.integrableOn_compact s.compact_closed).mono_set s.cell_subset_closed

/-- Separate variables in a rectangular integral in complex coordinates. -/
theorem integral_separated (s : Square) (g h : ℝ → ℝ) :
    (∫ z in s.cell, g z.re * h z.im) =
      (∫ x in s.left..s.right, g x) * ∫ y in s.bottom..s.top, h y := by
  have hx : s.left ≤ s.right := by unfold right; linarith [s.side_pos]
  have hy : s.bottom ≤ s.top := by unfold top; linarith [s.side_pos]
  rw [cell, RectGrid.integral_reProdIm_eq_prod, intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_of_le hy]
  exact setIntegral_prod_mul g h _ _

theorem integral_one (s : Square) : (∫ _ : ℂ in s.cell, (1 : ℝ)) = s.side ^ 2 := by
  simpa [Square.right, Square.top, pow_two] using
    s.integral_separated (fun _ => 1) (fun _ => 1)

end Square

/-- Classical fields representing zero load. Common-normal equalities use the fixed
positive coordinate directions and cover every point of each shared segment. -/
structure Admitted {ι : Type*} (layout : ι → Square) (t : ι → ℂ → ℂ) : Prop where
  smooth : ∀ c, ∃ U, IsOpen U ∧ (layout c).closed ⊆ U ∧ ContDiffOn ℝ 1 (t c) U
  div_zero : ∀ c, EqOn (planarDivergence (t c)) (fun _ => 0) (layout c).interior
  vertical : ∀ a b, (layout a).verticalFace (layout b) →
    ∀ y ∈ Icc (max (layout a).bottom (layout b).bottom) (min (layout a).top (layout b).top),
    (t a ⟨(layout a).right, y⟩).re = (t b ⟨(layout b).left, y⟩).re
  horizontal : ∀ a b, (layout a).horizontalFace (layout b) →
    ∀ x ∈ Icc (max (layout a).left (layout b).left) (min (layout a).right (layout b).right),
    (t a ⟨x, (layout a).top⟩).im = (t b ⟨x, (layout b).bottom⟩).im

def constantFlux {ι : Type*} (value : ℂ) : ι → ℂ → ℂ := fun _ _ => value

theorem constantFlux_admitted {ι : Type*} (layout : ι → Square) (value : ℂ) :
    Admitted layout (constantFlux value) where
  smooth _ := ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  div_zero c z _ := by
    change planarDivergence (fun _ => value) z = 0
    simp [planarDivergence]
  vertical _ _ _ _ _ := rfl
  horizontal _ _ _ _ _ := rfl

theorem old_prolongation : Admitted oldSquare (constantFlux 1) ∧
    (∀ c z, constantFlux (ι := OldLeaf) 1 (oldOwner c) z = constantFlux (ι := Leaf) 1 c z) ∧
    Admitted square (constantFlux 1) :=
  ⟨constantFlux_admitted _ _, fun _ _ => rfl, constantFlux_admitted _ _⟩

def gradient (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  ⟨fderiv ℝ u z 1, fderiv ℝ u z Complex.I⟩

theorem gradient_eq_neg_physicalFlux (u : ℂ → ℝ) (z : ℂ) :
    gradient u z = -physicalFlux 1 u z := by
  apply Complex.ext <;> simp [gradient, physicalFlux, horizontalFlux]

def dot (v w : ℂ) : ℝ := v.re * w.re + v.im * w.im

def verticalIntegral (u : ℂ → ℝ) (t : ℂ → ℂ) (x lo hi : ℝ) : ℝ :=
  ∫ y in lo..hi, u ⟨x, y⟩ * (t ⟨x, y⟩).re

def horizontalIntegral (u : ℂ → ℝ) (t : ℂ → ℂ) (y lo hi : ℝ) : ℝ :=
  ∫ x in lo..hi, u ⟨x, y⟩ * (t ⟨x, y⟩).im

namespace Admitted

variable {ι : Type*} {layout : ι → Square} {t : ι → ℂ → ℂ}

theorem continuousOn (h : Admitted layout t) (c : ι) : ContinuousOn (t c) (layout c).closed := by
  obtain ⟨_, _, hcl, hs⟩ := h.smooth c
  exact hs.continuousOn.mono hcl

/-- Planar integration by parts with no boundary smoothness demanded across leaves. -/
theorem test_cell (h : Admitted layout t) (c : ι) {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) :
    let s := layout c
    (∫ z in s.cell, dot (gradient u z) (t c z)) =
      (verticalIntegral u (t c) s.right s.bottom s.top -
       verticalIntegral u (t c) s.left s.bottom s.top) +
      (horizontalIntegral u (t c) s.top s.left s.right -
       horizontalIntegral u (t c) s.bottom s.left s.right) := by
  dsimp only
  obtain ⟨U, hU, hcl, hs⟩ := h.smooth c
  let s := layout c
  let F := fun z => u z • t c z
  have heq : EqOn (fun z => dot (gradient u z) (t c z)) (planarDivergence F) s.interior := by
    intro z hz
    have ht := (hs.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hcl (s.interior_subset_closed hz)))
    have hd := h.div_zero c hz
    change (fderiv ℝ (t c) z 1).re + (fderiv ℝ (t c) z Complex.I).im = 0 at hd
    simp only [F, planarDivergence, fderiv_fun_smul (hu.differentiable one_ne_zero z) ht,
      dot, gradient, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    linear_combination -(u z) * hd
  have hx : s.left ≤ s.right := by unfold Square.right; linarith [s.side_pos]
  have hy : s.bottom ≤ s.top := by unfold Square.top; linarith [s.side_pos]
  calc
    _ = ∫ z in s.interior, dot (gradient u z) (t c z) :=
      setIntegral_congr_set s.cell_ae_interior
    _ = ∫ z in s.interior, planarDivergence F z := setIntegral_congr_fun s.measurable_interior heq
    _ = ∫ z in s.closed, planarDivergence F z :=
      setIntegral_congr_set (s.cell_ae_interior.symm.trans s.cell_ae_closed)
    _ = _ := by
      have hsF : ContDiffOn ℝ 1 F U := hu.contDiffOn.smul hs
      simpa only [s, Square.closed, F, verticalIntegral, horizontalIntegral, Complex.smul_re, Complex.smul_im,
        smul_eq_mul] using integral_planarDivergence_box hx hy hU hcl hsF

end Admitted

end

end Navier.HangingFaceFlux.FrozenTrace
