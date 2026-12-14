import Navier.HangingFaceFlux.FrozenTrace.Flux
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! The four physical half-squares, RT₁ fields, and the weak Neumann moments. -/

open MeasureTheory Set InnerProductSpace
open scoped BigOperators

namespace Navier.HangingFaceFlux.RepairContract.TargetGap

open FrozenTrace (Square gradient dot)

noncomputable section

abbrev Child := Fin 2 × Fin 2

def lo (i : Fin 2) : ℝ := i.val / 2
def hi (i : Fin 2) : ℝ := lo i + 1/2
def box (c : Child) : Square := ⟨lo c.1, lo c.2, 1/2, by norm_num⟩

def unitSquare : Square := ⟨0, 0, 1, by norm_num⟩

private def grid : RectGrid 1 1 where
  x i := i.val / 2
  y i := i.val / 2
  x_strict _ _ h := div_lt_div_of_pos_right ((Nat.cast_lt (α := ℝ)).mpr h) (by norm_num)
  y_strict _ _ h := div_lt_div_of_pos_right ((Nat.cast_lt (α := ℝ)).mpr h) (by norm_num)

private theorem grid_cell (c : Child) : (box c).cell = grid.cell c := by
  simp [grid, box, Square.cell, Square.right, Square.top, RectGrid.cell, RectGrid.xLower,
    RectGrid.xUpper, RectGrid.yLower, RectGrid.yUpper, lo]
  ring_nf

theorem partition : (⋃ c, (box c).cell) = unitSquare.cell := by
  simp_rw [grid_cell, grid.iUnion_cell_eq]
  norm_num [grid, unitSquare, Square.cell, Square.right, Square.top]

theorem disjoint_cells {a b : Child} (h : a ≠ b) : Disjoint (box a).cell (box b).cell := by
  simpa only [grid_cell] using grid.disjoint_cells h

theorem integral_square_sum {f : ℂ → ℝ} (hf : Continuous f) :
    (∫ z in unitSquare.cell, f z) = ∑ c, ∫ z in (box c).cell, f z := by
  rw [← partition]
  refine integral_iUnion_fintype ?_ (fun _ _ h => disjoint_cells h) (fun c => (box c).integrable_cell hf.continuousOn)
  exact fun _ => (measurableSet_Ioc.prod measurableSet_Ioc).preimage Complex.measurableEquivRealProd.measurable

/-- A finite Hilbert product of physical Lebesgue L² spaces. The faces have zero area. -/
abbrev Field := PiLp 2 (fun c : Child => Lp ℂ 2 (volume.restrict (box c).cell))

private theorem mem {c : Child} {f : ℂ → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (box c).cell) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
    ((box c).integrable_cell (hf.norm.pow 2).continuousOn)

def field (f : Child → ℂ → ℂ) (hf : ∀ c, Continuous (f c)) : Field :=
  WithLp.toLp 2 (fun c => (mem (c := c) (hf c)).toLp (f c))

theorem field_ae (f : Child → ℂ → ℂ) (hf : ∀ c, Continuous (f c)) (c : Child) :
    ((field f hf c) : ℂ → ℂ) =ᵐ[volume.restrict (box c).cell] f c := (mem (c := c) (hf c)).coeFn_toLp

theorem inner_field (f g : Child → ℂ → ℂ) (hf : ∀ c, Continuous (f c))
    (hg : ∀ c, Continuous (g c)) :
    ⟪field f hf, field g hg⟫_ℝ = ∑ c, ∫ z in (box c).cell, dot (f c z) (g c z) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro c _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [field_ae f hf c, field_ae g hg c] with z hx hy
  rw [hx, hy]
  simp [dot, Complex.inner, Complex.mul_re, mul_comm]

theorem norm_field_sq (f : Child → ℂ → ℂ) (hf : ∀ c, Continuous (f c)) :
    ‖field f hf‖ ^ 2 = ∑ c, ∫ z in (box c).cell, ‖f c z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_field]
  simp only [dot, Complex.sq_norm, Complex.normSq_apply]

def gradientField (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) : Field :=
  field (fun _ => gradient u) (fun _ => by
    have h := hu.continuous_fderiv (by norm_num)
    change Continuous (fun z => Complex.equivRealProdCLM.symm (fderiv ℝ u z 1, fderiv ℝ u z Complex.I))
    fun_prop)

/-- Traces in the common positive coordinate directions. The left, bottom and top
are homogeneous and the right trace is the function `b` on both half-edges. -/
structure Frozen (t : Child → ℂ → ℂ) (b : ℝ → ℝ) : Prop where
  smooth : ∀ c, ContDiff ℝ 1 (t c)
  div_zero : ∀ c, EqOn (planarDivergence (t c)) (fun _ => 0) (box c).interior
  vertical : ∀ (j : Fin 2) (y : ℝ), y ∈ Icc (lo j) (hi j) → (t (0,j) ⟨1/2,y⟩).re = (t (1,j) ⟨1/2,y⟩).re
  horizontal : ∀ (i : Fin 2) (x : ℝ), x ∈ Icc (lo i) (hi i) → (t (i,0) ⟨x,1/2⟩).im = (t (i,1) ⟨x,1/2⟩).im
  west : ∀ (j : Fin 2) (y : ℝ), y ∈ Icc (lo j) (hi j) → (t (0,j) ⟨0,y⟩).re = 0
  east : ∀ (j : Fin 2) (y : ℝ), y ∈ Icc (lo j) (hi j) → (t (1,j) ⟨1,y⟩).re = b y
  south : ∀ (i : Fin 2) (x : ℝ), x ∈ Icc (lo i) (hi i) → (t (i,0) ⟨x,0⟩).im = 0
  north : ∀ (i : Fin 2) (x : ℝ), x ∈ Icc (lo i) (hi i) → (t (i,1) ⟨x,1⟩).im = 0

/-- Full tensor RT₁ on a child. Its components have bidegrees (2,1) and (1,2).
The horizontal variable uses the affine coordinate `r = 2(x − left)`. -/
structure RT1 where
  a : Fin 3 → ℝ × ℝ
  b : Fin 2 → ℝ × ℝ × ℝ

def RT1.eval (p : RT1) (left : ℝ) (z : ℂ) : ℂ :=
  let r := 2 * (z.re - left)
  let A := fun i => (p.a i).1 + (p.a i).2 * z.im
  let B := fun i => (p.b i).1 + (p.b i).2.1 * z.im + (p.b i).2.2 * z.im ^ 2
  ⟨A 0 + A 1 * r + A 2 * r^2, B 0 + B 1 * r⟩

def trial (p : Child → RT1) (c : Child) : ℂ → ℂ := (p c).eval (lo c.1)

theorem rtSmooth (p : RT1) (left : ℝ) : ContDiff ℝ 1 (p.eval left) := by
  unfold RT1.eval
  change ContDiff ℝ 1 (fun z => Complex.equivRealProdCLM.symm (_, _))
  apply Complex.equivRealProdCLM.symm.contDiff.comp
  have hr : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
  fun_prop

def datum (y : ℝ) : ℝ := y - 1/2

def oldFlux (z : ℂ) : ℂ := ⟨z.re * datum z.im, (z.im - z.im^2) * (2:ℝ)⁻¹⟩

/-- A tensor Q₂ stream realizing the parent field by the planar curl. -/
def oldStream (z : ℂ) : ℝ := z.re * (z.im^2 - z.im) * (2:ℝ)⁻¹

theorem oldStream_curl (z : ℂ) :
    (⟨(gradient oldStream z).im, -(gradient oldStream z).re⟩ : ℂ) = oldFlux z := by
  have dx := Complex.reCLM.hasFDerivAt (x := z)
  have dy := Complex.imCLM.hasFDerivAt (x := z)
  have d := (dx.mul ((dy.pow 2).sub dy)).mul_const (2:ℝ)⁻¹
  change HasFDerivAt oldStream _ z at d
  apply Complex.ext <;> simp [gradient, d.fderiv, add_apply, sub_apply, smul_apply, smul_eq_mul,
    oldFlux, datum] <;> ring

theorem datum_compatible : (∫ y : ℝ in 0..1, datum y) = 0 := by
  unfold datum
  rw [intervalIntegral.integral_sub (f := fun y : ℝ => y) (g := fun _ => (1/2:ℝ))
    (continuous_id.intervalIntegrable _ _) intervalIntegrable_const]
  norm_num [integral_id]

/-- The same polynomial in local coordinates for any left endpoint, including the parent. -/
def prolongation (left : ℝ) : RT1 :=
  ⟨fun i => if i = 0 then (-left / 2, left) else if i = 1 then (-1/4, 1/2) else (0, 0),
   fun i => if i = 0 then (0, 1/2, -1/2) else (0, 0, 0)⟩

theorem prolongation_eq (left : ℝ) : (prolongation left).eval left = oldFlux := by
  funext z
  apply Complex.ext <;> norm_num [prolongation, RT1.eval, oldFlux, datum, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] <;> ring

def inherited : Child → RT1 := fun c => prolongation (lo c.1)

theorem trial_inherited (c : Child) : trial inherited c = oldFlux := prolongation_eq _

theorem old_div (z : ℂ) : planarDivergence oldFlux z = 0 := by
  have dx := Complex.reCLM.hasFDerivAt (x := z)
  have dy := Complex.imCLM.hasFDerivAt (x := z)
  have d := Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
    ((dx.mul (dy.sub_const (1/2))).prodMk ((dy.sub (dy.pow 2)).mul_const (2:ℝ)⁻¹))
  change HasFDerivAt oldFlux _ z at d
  simp [planarDivergence, d.fderiv, add_apply, sub_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  ring

theorem inherited_frozen : Frozen (trial inherited) datum where
  smooth c := rtSmooth _ _
  div_zero c z _ := by rw [trial_inherited]; exact old_div z
  vertical _ _ _ := by simp [trial_inherited]
  horizontal _ _ _ := by simp [trial_inherited]
  west _ _ _ := by simp [trial_inherited, oldFlux]
  east _ _ _ := by simp [trial_inherited, oldFlux]
  south _ _ _ := by norm_num [trial_inherited, oldFlux]
  north _ _ _ := by norm_num [trial_inherited, oldFlux]

end
end Navier.HangingFaceFlux.RepairContract.TargetGap
