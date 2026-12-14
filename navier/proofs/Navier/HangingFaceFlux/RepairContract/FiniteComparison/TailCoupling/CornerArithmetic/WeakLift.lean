import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.CornerArithmetic.Energy

/-! The rotated piecewise affine nodal field on the extended rectangular grid pairs to zero
with the closed space of compactly supported smooth gradients in the upper half-plane.
Green's formula on each triangle leaves edge terms. The shared nodal differences cancel
on the diagonal and all interior grid edges. -/

open Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.CornerArithmetic.WeakLift

abbrev Plane := ℝ × ℝ
def dx (φ : Plane → ℝ) (z : Plane) : ℝ := fderiv ℝ φ z (1, 0)
def dy (φ : Plane → ℝ) (z : Plane) : ℝ := fderiv ℝ φ z (0, 1)

theorem continuous_dx {φ : Plane → ℝ} (h : ContDiff ℝ 1 φ) : Continuous (dx φ) := by
  unfold dx
  have := h.continuous_fderiv (by norm_num)
  fun_prop

theorem continuous_dy {φ : Plane → ℝ} (h : ContDiff ℝ 1 φ) : Continuous (dy φ) := by
  unfold dy
  have := h.continuous_fderiv (by norm_num)
  fun_prop

theorem deriv_x {φ : Plane → ℝ} (h : ContDiff ℝ 1 φ) (x y : ℝ) :
    HasDerivAt (fun t => φ (t, y)) (dx φ (x, y)) x := by
  exact ((h.differentiable one_ne_zero (x, y)).hasFDerivAt).comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

theorem deriv_y {φ : Plane → ℝ} (h : ContDiff ℝ 1 φ) (x y : ℝ) :
    HasDerivAt (fun t => φ (x, t)) (dy φ (x, y)) y := by
  exact ((h.differentiable one_ne_zero (x, y)).hasFDerivAt).comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

theorem slice_y {T : Set Plane} (hm : MeasurableSet T) {φ : Plane → ℝ}
    (hf : ContDiff ℝ 1 φ) (hi : IntegrableOn (dy φ) T)
    (l r : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hsec : ∀ x, Prod.mk x ⁻¹' T = if x ∈ Icc a b then Icc (l x) (r x) else ∅)
    (hlr : ∀ x ∈ Icc a b, l x ≤ r x) :
    (∫ z in T, dy φ z) = ∫ x in a..b, φ (x, r x) - φ (x, l x) := by
  rw [← integral_indicator hm]
  change (∫ z, T.indicator (dy φ) z ∂volume.prod volume) = _
  rw [integral_prod _ ((integrable_indicator_iff hm).mpr hi)]
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  have he : (fun y => T.indicator (dy φ) (x, y)) =
      (Prod.mk x ⁻¹' T).indicator (fun y => dy φ (x, y)) := rfl
  rw [he, hsec]
  by_cases hx : x ∈ Icc a b
  · simp only [if_pos hx, indicator_of_mem hx, integral_indicator measurableSet_Icc]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hlr x hx)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => deriv_y hf x y)
      (((continuous_dy hf).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  · simp [hx]

theorem slice_x {T : Set Plane} (hm : MeasurableSet T) {φ : Plane → ℝ}
    (hf : ContDiff ℝ 1 φ) (hi : IntegrableOn (dx φ) T)
    (l r : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hsec : ∀ y, (fun x => (x, y)) ⁻¹' T = if y ∈ Icc a b then Icc (l y) (r y) else ∅)
    (hlr : ∀ y ∈ Icc a b, l y ≤ r y) :
    (∫ z in T, dx φ z) = ∫ y in a..b, φ (r y, y) - φ (l y, y) := by
  rw [← integral_indicator hm]
  change (∫ z, T.indicator (dx φ) z ∂volume.prod volume) = _
  rw [integral_prod_symm _ ((integrable_indicator_iff hm).mpr hi)]
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with y
  have he : (fun x => T.indicator (dx φ) (x, y)) =
      ((fun x => (x, y)) ⁻¹' T).indicator (fun x => dx φ (x, y)) := rfl
  rw [he, hsec]
  by_cases hy : y ∈ Icc a b
  · simp only [if_pos hy, indicator_of_mem hy, integral_indicator measurableSet_Icc]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hlr y hy)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv_x hf x y)
      (((continuous_dx hf).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  · simp [hy]

structure Rect where
  a : ℝ
  b : ℝ
  w : ℝ
  h : ℝ
  hw : 0 < w
  hh : 0 < h

namespace Rect

variable (R : Rect)

def X (r : ℝ) := R.a + R.w * r
def Y (r : ℝ) := R.b + R.h * r
def ix (x : ℝ) := (x - R.a) / R.w
def iy (y : ℝ) := (y - R.b) / R.h

@[simp] theorem ix_X (r : ℝ) : R.ix (R.X r) = r := by
  unfold ix X; field_simp [R.hw.ne']; ring

@[simp] theorem iy_Y (r : ℝ) : R.iy (R.Y r) = r := by
  unfold iy Y; field_simp [R.hh.ne']; ring

theorem iy_le {y r : ℝ} : R.iy y ≤ r ↔ y ≤ R.Y r := by
  unfold iy Y; rw [div_le_iff₀ R.hh, mul_comm r R.h]; constructor <;> intro h <;> linarith

theorem le_iy {y r : ℝ} : r ≤ R.iy y ↔ R.Y r ≤ y := by
  unfold iy Y; rw [le_div_iff₀ R.hh, mul_comm r R.h]; constructor <;> intro h <;> linarith

theorem ix_le {x r : ℝ} : R.ix x ≤ r ↔ x ≤ R.X r := by
  unfold ix X; rw [div_le_iff₀ R.hw, mul_comm r R.w]; constructor <;> intro h <;> linarith

theorem le_ix {x r : ℝ} : r ≤ R.ix x ↔ R.X r ≤ x := by
  unfold ix X; rw [le_div_iff₀ R.hw, mul_comm r R.w]; constructor <;> intro h <;> linarith

abbrev xr : Set ℝ := Icc (R.X 0) (R.X 1)
abbrev yr : Set ℝ := Icc (R.Y 0) (R.Y 1)

theorem xord : R.X 0 ≤ R.X 1 := by simp [X, R.hw.le]
theorem yord : R.Y 0 ≤ R.Y 1 := by simp [Y, R.hh.le]

theorem Yix_mem {x} (hx : x ∈ R.xr) : R.Y (R.ix x) ∈ R.yr := by
  have h0 := (R.le_ix).2 hx.1
  have h1 := (R.ix_le).2 hx.2
  exact ⟨add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h0 R.hh.le),
    add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h1 R.hh.le)⟩

theorem Xiy_mem {y} (hy : y ∈ R.yr) : R.X (R.iy y) ∈ R.xr := by
  have h0 := (R.le_iy).2 hy.1
  have h1 := (R.iy_le).2 hy.2
  exact ⟨add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h0 R.hw.le),
    add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h1 R.hw.le)⟩

def tri (t : Triangle) : Set Plane :=
  (R.xr ×ˢ R.yr) ∩ {z | match t with
    | .lower => R.iy z.2 ≤ R.ix z.1
    | .upper => R.ix z.1 ≤ R.iy z.2}

theorem measurable_tri (t : Triangle) : MeasurableSet (R.tri t) := by
  apply ((measurableSet_Icc).prod measurableSet_Icc).inter
  cases t <;> apply measurableSet_le <;> simp only [ix, iy] <;> fun_prop

theorem integrable_tri (t : Triangle) {f : Plane → ℝ} (hf : Continuous f) :
    IntegrableOn f (R.tri t) :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    inter_subset_left

def ymin (t : Triangle) (x : ℝ) := match t with
  | .lower => R.Y 0 | .upper => R.Y (R.ix x)
def ymax (t : Triangle) (x : ℝ) := match t with
  | .lower => R.Y (R.ix x) | .upper => R.Y 1
def xmin (t : Triangle) (y : ℝ) := match t with
  | .lower => R.X (R.iy y) | .upper => R.X 0
def xmax (t : Triangle) (y : ℝ) := match t with
  | .lower => R.X 1 | .upper => R.X (R.iy y)

theorem yfiber (t : Triangle) (x : ℝ) : Prod.mk x ⁻¹' R.tri t =
    if x ∈ R.xr then Icc (R.ymin t x) (R.ymax t x) else ∅ := by
  ext y
  by_cases hx : x ∈ R.xr
  · rw [if_pos hx]
    have hb := R.Yix_mem hx
    cases t
    · change ((x ∈ R.xr ∧ y ∈ R.yr) ∧ R.iy y ≤ R.ix x) ↔ _
      rw [R.iy_le]
      exact ⟨fun h => ⟨h.1.2.1, h.2⟩, fun h => ⟨⟨hx, h.1, h.2.trans hb.2⟩, h.2⟩⟩
    · change ((x ∈ R.xr ∧ y ∈ R.yr) ∧ R.ix x ≤ R.iy y) ↔ _
      rw [R.le_iy]
      exact ⟨fun h => ⟨h.2, h.1.2.2⟩, fun h => ⟨⟨hx, hb.1.trans h.1, h.2⟩, h.1⟩⟩
  · rw [if_neg hx]
    exact ⟨fun h => (hx h.1.1).elim, False.elim⟩

theorem xfiber (t : Triangle) (y : ℝ) : (fun x => (x, y)) ⁻¹' R.tri t =
    if y ∈ R.yr then Icc (R.xmin t y) (R.xmax t y) else ∅ := by
  ext x
  by_cases hy : y ∈ R.yr
  · rw [if_pos hy]
    have hb := R.Xiy_mem hy
    cases t
    · change ((x ∈ R.xr ∧ y ∈ R.yr) ∧ R.iy y ≤ R.ix x) ↔ _
      rw [R.le_ix]
      exact ⟨fun h => ⟨h.2, h.1.1.2⟩, fun h => ⟨⟨⟨hb.1.trans h.1, h.2⟩, hy⟩, h.1⟩⟩
    · change ((x ∈ R.xr ∧ y ∈ R.yr) ∧ R.ix x ≤ R.iy y) ↔ _
      rw [R.ix_le]
      exact ⟨fun h => ⟨h.1.1.1, h.2⟩, fun h => ⟨⟨⟨h.1, h.2.trans hb.2⟩, hy⟩, h.2⟩⟩
  · rw [if_neg hy]
    exact ⟨fun h => (hy h.1.2).elim, False.elim⟩

theorem integral_dy (t : Triangle) {φ : Plane → ℝ} (hf : ContDiff ℝ 1 φ) :
    (∫ z in R.tri t, dy φ z) =
      ∫ x in R.X 0..R.X 1, φ (x, R.ymax t x) - φ (x, R.ymin t x) := by
  apply slice_y (R.measurable_tri t) hf (R.integrable_tri t (continuous_dy hf))
    _ _ R.xord (R.yfiber t)
  intro x hx
  cases t
  · exact (R.Yix_mem hx).1
  · exact (R.Yix_mem hx).2

theorem integral_dx (t : Triangle) {φ : Plane → ℝ} (hf : ContDiff ℝ 1 φ) :
    (∫ z in R.tri t, dx φ z) =
      ∫ y in R.Y 0..R.Y 1, φ (R.xmax t y, y) - φ (R.xmin t y, y) := by
  apply slice_x (R.measurable_tri t) hf (R.integrable_tri t (continuous_dx hf))
    _ _ R.yord (R.xfiber t)
  intro y hy
  cases t
  · exact (R.Xiy_mem hy).2
  · exact (R.Xiy_mem hy).1

theorem subst_X (f : ℝ → ℝ) :
    (∫ x in R.X 0..R.X 1, f x) = R.w * ∫ r in 0..1, f (R.X r) :=
  (intervalIntegral.smul_integral_comp_add_mul f R.w R.a).symm

theorem subst_Y (f : ℝ → ℝ) :
    (∫ y in R.Y 0..R.Y 1, f y) = R.h * ∫ r in 0..1, f (R.Y r) :=
  (intervalIntegral.smul_integral_comp_add_mul f R.h R.b).symm

def edge (φ : Plane → ℝ) (x y : ℝ → ℝ) : ℝ := ∫ r in 0..1, φ (x r, y r)

def bottom (φ : Plane → ℝ) := edge φ R.X (fun _ => R.Y 0)
def top (φ : Plane → ℝ) := edge φ R.X (fun _ => R.Y 1)
def left (φ : Plane → ℝ) := edge φ (fun _ => R.X 0) R.Y
def right (φ : Plane → ℝ) := edge φ (fun _ => R.X 1) R.Y
def diag (φ : Plane → ℝ) := edge φ R.X R.Y

theorem integral_dx_edges (t : Triangle) {φ : Plane → ℝ} (hf : ContDiff ℝ 1 φ) :
    (∫ z in R.tri t, dx φ z) = R.h * (match t with
      | .lower => R.right φ - R.diag φ | .upper => R.diag φ - R.left φ) := by
  rw [R.integral_dx t hf, R.subst_Y]
  have hx : Continuous R.X := by unfold X; fun_prop
  have hy : Continuous R.Y := by unfold Y; fun_prop
  have hφ := hf.continuous
  cases t <;> simp only [xmin, xmax, iy_Y, right, left, diag, edge] <;>
    rw [intervalIntegral.integral_sub] <;> first | rfl | apply Continuous.intervalIntegrable; fun_prop

theorem integral_dy_edges (t : Triangle) {φ : Plane → ℝ} (hf : ContDiff ℝ 1 φ) :
    (∫ z in R.tri t, dy φ z) = R.w * (match t with
      | .lower => R.diag φ - R.bottom φ | .upper => R.top φ - R.diag φ) := by
  rw [R.integral_dy t hf, R.subst_X]
  have hx : Continuous R.X := by unfold X; fun_prop
  have hy : Continuous R.Y := by unfold Y; fun_prop
  have hφ := hf.continuous
  cases t <;> simp only [ymin, ymax, ix_X, top, bottom, diag, edge] <;>
    rw [intervalIntegral.integral_sub] <;> first | rfl | apply Continuous.intervalIntegrable; fun_prop

/-- The planar Lebesgue integral of the rotated constant gradient against a test gradient. -/
def pairing (t : Triangle) (gx gy : ℝ) (φ : Plane → ℝ) :=
  ∫ z in R.tri t, gy * dx φ z - gx * dy φ z

theorem triangle_green (t : Triangle) (gx gy : ℝ) {φ : Plane → ℝ} (hf : ContDiff ℝ 1 φ) :
    R.pairing t gx gy φ = match t with
      | .lower => (gx * R.w) * R.bottom φ + (gy * R.h) * R.right φ - (gx * R.w + gy * R.h) * R.diag φ
      | .upper => (gx * R.w + gy * R.h) * R.diag φ - (gx * R.w) * R.top φ - (gy * R.h) * R.left φ := by
  rw [pairing, integral_sub ((R.integrable_tri _ (continuous_dx hf)).const_mul _)
      ((R.integrable_tri _ (continuous_dy hf)).const_mul _),
      integral_const_mul, integral_const_mul, R.integral_dx_edges t hf, R.integral_dy_edges t hf]
  cases t <;> ring

def nodalPair (t : Triangle) (u : CellNodes ℝ) (φ : Plane → ℝ) :=
  R.pairing t ((t.differences u).1 / R.w) ((t.differences u).2 / R.h) φ

theorem rectangle_green (u : CellNodes ℝ) {φ : Plane → ℝ} (hf : ContDiff ℝ 1 φ) :
    R.nodalPair .lower u φ + R.nodalPair .upper u φ =
      (u.lowerRight - u.lowerLeft) * R.bottom φ + (u.upperRight - u.lowerRight) * R.right φ -
      (u.upperRight - u.upperLeft) * R.top φ - (u.upperLeft - u.lowerLeft) * R.left φ := by
  simp only [nodalPair, R.triangle_green _ _ _ hf, Triangle.differences,
    div_mul_cancel₀ _ R.hw.ne', div_mul_cancel₀ _ R.hh.ne']
  ring

end Rect

theorem telescope {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  rw [Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_succ f, Fin.sum_univ_castSucc f]

theorem sum_cell_boundary {nx ny : ℕ}
    (V : Fin (nx + 1) → Fin ny → ℝ) (H : Fin nx → Fin (ny + 1) → ℝ) :
    (∑ i : Fin nx, ∑ j : Fin ny, ((V i.succ j - V i.castSucc j) - (H i j.succ - H i j.castSucc))) =
      (∑ j, (V (Fin.last nx) j - V 0 j)) - ∑ i, (H i (Fin.last ny) - H i 0) := by
  calc
    _ = (∑ i : Fin nx, ∑ j : Fin ny, (V i.succ j - V i.castSucc j)) -
          ∑ i : Fin nx, ∑ j : Fin ny, (H i j.succ - H i j.castSucc) := by
            simp only [← Finset.sum_sub_distrib]
    _ = _ := by
      congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => telescope (fun i => V i j)
      · exact Finset.sum_congr rfl fun i _ => telescope (H i)

namespace Mesh

variable {nx ny : ℕ}

def axis {n : ℕ} (v : Fin (n + 1) → ℚ) (i : Fin n) (r : ℝ) :=
  (v i.castSucc : ℝ) + ((v i.succ : ℝ) - (v i.castSucc : ℝ)) * r

def cell (g : Grid nx ny) (i : Fin nx) (j : Fin ny) : Rect :=
  ⟨g.x i.castSucc, g.y j.castSucc, (g.x i.succ : ℝ) - (g.x i.castSucc : ℝ),
    (g.y j.succ : ℝ) - (g.y j.castSucc : ℝ),
    by exact_mod_cast sub_pos.mpr (g.x_strict (Fin.castSucc_lt_succ (i := i))),
    by exact_mod_cast sub_pos.mpr (g.y_strict (Fin.castSucc_lt_succ (i := j)))⟩

def vert (g : Grid nx ny) (u : Grid.NodalValues ℝ nx ny) (φ : Plane → ℝ)
    (i : Fin (nx + 1)) (j : Fin ny) : ℝ :=
  (u i j.succ - u i j.castSucc) * Rect.edge φ (fun _ => g.x i) (axis g.y j)

def horiz (g : Grid nx ny) (u : Grid.NodalValues ℝ nx ny) (φ : Plane → ℝ)
    (i : Fin nx) (j : Fin (ny + 1)) : ℝ :=
  (u i.succ j - u i.castSucc j) * Rect.edge φ (axis g.x i) (fun _ => g.y j)

def localPair (g : Grid nx ny) (u : Grid.NodalValues ℝ nx ny) (φ : Plane → ℝ)
    (i : Fin nx) (j : Fin ny) : ℝ :=
  (cell g i j).nodalPair .lower (Grid.cellNodes u (i, j)) φ +
    (cell g i j).nodalPair .upper (Grid.cellNodes u (i, j)) φ

theorem localPair_edges (g : Grid nx ny) (u : Grid.NodalValues ℝ nx ny) {φ : Plane → ℝ}
    (hf : ContDiff ℝ 1 φ) (i : Fin nx) (j : Fin ny) :
    localPair g u φ i j =
      (vert g u φ i.succ j - vert g u φ i.castSucc j) -
      (horiz g u φ i j.succ - horiz g u φ i j.castSucc) := by
  rw [localPair, Rect.rectangle_green _ _ hf]
  simp only [Grid.cellNodes, Rect.bottom, Rect.top, Rect.left, Rect.right, horiz, vert,
    show (cell g i j).X = axis g.x i from rfl, show (cell g i j).Y = axis g.y j from rfl]
  simp [axis]
  ring

/-- Nodal traces vanish on the enclosing left, right and top faces. -/
def ThreeSidesZero (u : Grid.NodalValues ℝ nx ny) : Prop :=
  (∀ j, u 0 j = 0) ∧ (∀ j, u (Fin.last nx) j = 0) ∧ (∀ i, u i (Fin.last ny) = 0)

/-- Only the outer vertical sides and the top constrain the nodal values. The scalar test
vanishes on the bottom line, where the stream may take arbitrary values. -/
theorem sum_pairing_zero (g : Grid nx ny) (y0 : g.y 0 = 0) (u : Grid.NodalValues ℝ nx ny)
    (hu : ThreeSidesZero u) {φ : Plane → ℝ} (hf : ContDiff ℝ 1 φ) (hb : ∀ x, φ (x, 0) = 0) :
    (∑ i, ∑ j, localPair g u φ i j) = 0 := by
  simp_rw [localPair_edges g u hf]
  rw [sum_cell_boundary]
  simp [vert, horiz, hu.1, hu.2.1, hu.2.2, y0, Rect.edge, hb]

end Mesh

open scoped InnerProductSpace ENNReal

def halfPlane : Set Plane := {z | 0 < z.2}
/-- Planar volume restricted to the open half-plane. -/
abbrev μH : Measure Plane := volume.restrict halfPlane
abbrev FluxSpace := Lp ℂ 2 μH

theorem measurable_halfPlane : MeasurableSet halfPlane :=
  measurableSet_lt measurable_const measurable_snd

def gradC (φ : Plane → ℝ) (z : Plane) : ℂ := ⟨dx φ z, dy φ z⟩

theorem grad_memLp {φ : Plane → ℝ} (hf : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    MemLp (gradC φ) 2 μH := by
  have hgrad : Continuous (gradC φ) := by
    exact Complex.equivRealProdCLM.symm.continuous.comp ((continuous_dx hf).prodMk (continuous_dy hf))
  have hcompact : HasCompactSupport (gradC φ) :=
    (hc.fderiv ℝ).comp_left (g := fun L : Plane →L[ℝ] ℝ => (⟨L (1, 0), L (0, 1)⟩ : ℂ)) (by rfl)
  exact hgrad.memLp_of_hasCompactSupport hcompact

/-- Gradients of smooth compactly supported functions in the open half-plane. -/
def TestGradients : Set FluxSpace := {v | ∃ φ : Plane → ℝ,
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ halfPlane ∧ v =ᵐ[μH] gradC φ}

/-- The closed real subspace generated by compactly supported test gradients. -/
def testGradientSpace : Submodule ℝ FluxSpace := (Submodule.span ℝ TestGradients).topologicalClosure

theorem gradient_mem_testGradients {φ : Plane → ℝ} (hf : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ halfPlane) :
    (grad_memLp (hf.of_le (by norm_num)) hc).toLp (gradC φ) ∈ TestGradients :=
  ⟨φ, hf, hc, hs, MemLp.coeFn_toLp _⟩

theorem restrict_to_half {T : Set Plane} (hm : MeasurableSet T) (f : Plane → ℝ)
    (hs : ∀ z ∉ halfPlane, f z = 0) :
    (∫ z in T, f z ∂μH) = ∫ z in T, f z := by
  rw [Measure.restrict_restrict hm, ← integral_indicator (hm.inter measurable_halfPlane),
    ← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards with z
  by_cases ht : z ∈ T <;> by_cases hp : z ∈ halfPlane <;> simp [ht, hp, hs]

namespace Rect

def rotValue (R : Rect) (t : Triangle) (u : CellNodes ℝ) : ℂ :=
  ⟨(t.differences u).2 / R.h, -((t.differences u).1 / R.w)⟩

theorem finite_tri (R : Rect) (t : Triangle) : μH (R.tri t) ≠ ⊤ := by
  have h1 : μH (R.tri t) ≤ volume (R.tri t) := Measure.le_iff'.mp Measure.restrict_le_self _
  have h2 : volume (R.tri t) ≤ volume (R.xr ×ˢ R.yr) := measure_mono inter_subset_left
  exact (h1.trans_lt (h2.trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top)).ne

def element (R : Rect) (t : Triangle) (u : CellNodes ℝ) : FluxSpace :=
  indicatorConstLp 2 (R.measurable_tri t) (R.finite_tri t) (R.rotValue t u)

theorem inner_element (R : Rect) (t : Triangle) (u : CellNodes ℝ) (v : FluxSpace)
    {φ : Plane → ℝ} (hs : tsupport φ ⊆ halfPlane) (hv : v =ᵐ[μH] gradC φ) :
    inner ℝ (R.element t u) v = R.nodalPair t u φ := by
  rw [element, L2.inner_indicatorConstLp_eq_setIntegral_inner]
  calc
    _ = ∫ z in R.tri t, inner ℝ (R.rotValue t u) (gradC φ z) ∂μH := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hv] with z hz
      rw [hz]
    _ = ∫ z in R.tri t, inner ℝ (R.rotValue t u) (gradC φ z) := by
      apply restrict_to_half (R.measurable_tri t)
      intro z hz
      have he := fderiv_of_notMem_tsupport (𝕜 := ℝ) (show z ∉ tsupport φ from fun h => hz (hs h))
      simp [gradC, dx, dy, he, Complex.inner, Complex.mul_re]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      simp [rotValue, gradC, Complex.inner, Complex.mul_re]
      ring
end Rect

namespace Mesh

variable {nx ny : ℕ}

/-- The half-plane L² field is the finite sum of its two rotated nodal gradients per cell,
each extended by zero away from its own triangle. -/
def field (g : Grid nx ny) (u : Grid.NodalValues ℝ nx ny) : FluxSpace :=
  ∑ i, ∑ j, ((cell g i j).element .lower (Grid.cellNodes u (i, j)) +
    (cell g i j).element .upper (Grid.cellNodes u (i, j)))

theorem inner_gradient_zero (g : Grid nx ny) (y0 : g.y 0 = 0) (u : Grid.NodalValues ℝ nx ny)
    (hu : ThreeSidesZero u) {v : FluxSpace} (hv : v ∈ TestGradients) :
    inner ℝ (field g u) v = 0 := by
  obtain ⟨φ, hf, _, hs, hrep⟩ := hv
  have hb (x : ℝ) : φ (x, 0) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl (0 : ℝ)) (hs h))
  simp only [field, sum_inner, inner_add_left, Rect.inner_element _ _ _ _ hs hrep]
  exact sum_pairing_zero g y0 u hu (hf.of_le (by norm_num)) hb

/-- The physical L² inner product vanishes on the closure of all compactly supported
smooth test gradients in the open half-plane. -/
theorem inner_gradient_closure_zero (g : Grid nx ny) (y0 : g.y 0 = 0)
    (u : Grid.NodalValues ℝ nx ny) (hu : ThreeSidesZero u) {v : FluxSpace}
    (hv : v ∈ closure TestGradients) : inner ℝ (field g u) v = 0 := by
  have hclosed : IsClosed {v : FluxSpace | inner ℝ (field g u) v = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  exact closure_minimal (fun _ h => inner_gradient_zero g y0 u hu h) hclosed hv

/-- Submodule membership for orthogonal projection of the weak lift. -/
theorem field_mem_testGradientSpace_orthogonal (g : Grid nx ny) (y0 : g.y 0 = 0)
    (u : Grid.NodalValues ℝ nx ny) (hu : ThreeSidesZero u) : field g u ∈ testGradientSpaceᗮ := by
  rw [testGradientSpace, Submodule.orthogonal_closure, Submodule.mem_orthogonal']
  have hle : Submodule.span ℝ TestGradients ≤ (innerSL ℝ (field g u)).ker :=
    Submodule.span_le.mpr fun _ hv => inner_gradient_zero g y0 u hu hv
  exact fun _ hv => hle hv

/-- The real rotated vector stored in each L² indicator is precisely the rational
coefficient-domain vector from the existing finite-element geometry, cast to ℝ. -/
theorem rational_rotates (g : Grid nx ny) (u : Grid.NodalValues ℚ nx ny)
    (i : Fin nx) (j : Fin ny) (t : Triangle) :
    let c := (i, j)
    let a := rotate (t.gradient (g.sides c) (Grid.cellNodes u c))
    (cell g i j).rotValue t (Grid.cellNodes (fun i j => (u i j : ℝ)) c) = (⟨a.1, a.2⟩ : ℂ) := by
  cases t <;> apply Complex.ext <;>
    simp [Rect.rotValue, Grid.cellNodes, Grid.sides, Triangle.differences, Triangle.gradient,
      rotate, cell]
end Mesh

namespace Controls

def bump (c : ℝ) : ContDiffBump c := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
def test (z : Plane) : ℝ := (1 / 2) * (bump 1).normed volume z.1 * bump 2 z.2

theorem test_smooth : ContDiff ℝ ∞ test :=
  (contDiff_const.mul ((bump 1).contDiff_normed.comp contDiff_fst)).mul
    ((bump 2).contDiff.comp contDiff_snd)

theorem bump_bounds {c x : ℝ} (h : bump c x ≠ 0) : c - 1 / 2 < x ∧ x < c + 1 / 2 := by
  change x ∈ Function.support (bump c) at h
  rw [(bump c).support_eq, Metric.mem_ball, Real.dist_eq] at h
  change |x - c| < 1 / 2 at h
  have := abs_lt.mp h
  constructor <;> linarith

theorem normed_bounds {x : ℝ} (h : (bump 1).normed volume x ≠ 0) : 1 / 2 < x ∧ x < 3 / 2 := by
  have hh : bump 1 x ≠ 0 := fun hx => h (by simp [ContDiffBump.normed_def, hx])
  obtain ⟨h1, h2⟩ := bump_bounds hh
  constructor <;> linarith

def testBox : Set Plane := Icc (1 / 2) (3 / 2) ×ˢ Icc (3 / 2) (5 / 2)

theorem test_support : tsupport test ⊆ testBox := by
  apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
  intro z hz
  change (1 / 2 : ℝ) * (bump 1).normed volume z.1 * bump 2 z.2 ≠ 0 at hz
  have hx := normed_bounds (right_ne_zero_of_mul (left_ne_zero_of_mul hz))
  have hy := bump_bounds (right_ne_zero_of_mul hz)
  exact ⟨⟨hx.1.le, hx.2.le⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩

theorem test_compact : HasCompactSupport test :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport _) test_support

theorem test_in_half : tsupport test ⊆ halfPlane := by
  intro z hz
  have h := (test_support hz).2.1
  change 0 < z.2
  linarith

theorem test_bottom (x : ℝ) : test (x, 0) = 0 := by
  have hb : bump 2 (0 : ℝ) = 0 := (bump 2).zero_of_le_dist (by norm_num [bump, Real.dist_eq])
  simp [test, hb]

theorem test_top (x : ℝ) : test (x, 2) = (1 / 2) * (bump 1).normed volume x := by
  have hb : bump 2 (2 : ℝ) = 1 := (bump 2).one_of_mem_closedBall
    (by simp [Metric.mem_closedBall, bump])
  simp [test, hb]

theorem top_integral : (∫ x in (0 : ℝ)..2, test (x, 2)) = 1 / 2 := by
  simp_rw [test_top, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_of_le (by norm_num)]
  have he : (∫ x in Ioc (0 : ℝ) 2, (bump 1).normed volume x) =
      ∫ x, (bump 1).normed volume x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_contra h
    have hh := normed_bounds h
    exact hx ⟨by linarith [hh.1], by linarith [hh.2]⟩
  rw [he, (bump 1).integral_normed]
  ring

def rightRect : Rect := ⟨0, 0, 2, 2, by norm_num, by norm_num⟩
def streamX : CellNodes ℝ := ⟨0, 2, 0, 2⟩

/-- The stream equals the first coordinate on the right rectangle. Extending this
rectangle's rotated field by zero creates an exposed top flux of exactly minus one half
against a smooth compactly supported test in the open half-plane. -/
theorem omitting_extension_pairs_neg_half :
    ∃ v ∈ TestGradients,
      inner ℝ (rightRect.element .lower streamX + rightRect.element .upper streamX) v = -1 / 2 := by
  let v := (grad_memLp (test_smooth.of_le (by norm_num)) test_compact).toLp (gradC test)
  have hv : v =ᵐ[μH] gradC test := MemLp.coeFn_toLp _
  refine ⟨v, gradient_mem_testGradients test_smooth test_compact test_in_half, ?_⟩
  rw [inner_add_left, Rect.inner_element _ _ _ _ test_in_half hv,
    Rect.inner_element _ _ _ _ test_in_half hv, Rect.rectangle_green _ _ (test_smooth.of_le (by norm_num))]
  have hB : rightRect.bottom test = 0 := by
    simp [Rect.bottom, Rect.edge, Rect.Y, rightRect, test_bottom]
  have hT : 2 * rightRect.top test = 1 / 2 := by
    have he := rightRect.subst_X (fun x => test (x, 2))
    have hlo : rightRect.X 0 = 0 := by norm_num [rightRect, Rect.X]
    have hhi : rightRect.X 1 = 2 := by norm_num [rightRect, Rect.X]
    rw [hlo, hhi, top_integral] at he
    simpa [Rect.top, Rect.edge, Rect.Y, rightRect] using he.symm
  simp only [streamX, sub_zero, sub_self, hB, mul_zero, zero_mul, add_zero, sub_zero]
  linarith
end Controls

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.CornerArithmetic.WeakLift
