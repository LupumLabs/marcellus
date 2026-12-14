import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Weak.Pairing
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness.Forms
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness.Smoothing

/-! Tests built from continuous piecewise quadratic profiles lie in the closure of the weak
scalar tests. Each one-dimensional profile is smoothed at its knots, and the tensor
products of the smoothings are global C¹ scalars. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness

open FrozenTrace (Square gradient)
open Reflection (V square)
open RT0Weak (gradientField gradientField_ae weakKernel weakKernel_iff)

noncomputable section

/-! ### One-dimensional profiles -/

/-- The quadratic through `p 0, p 1, p 2` at `0, 1/2, 1`. -/
def quad (p : Fin 3 → ℝ) (s : ℝ) : ℝ := p 0 + d0 p * s + (d1 p - d0 p) / 2 * s ^ 2

theorem quad_nodes (p : Fin 3 → ℝ) : quad p 0 = p 0 ∧ quad p (1/2) = p 1 ∧ quad p 1 = p 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [quad, d0, d1] <;> ring

/-- The affine function with values `α` at `0` and `β` at `1`. -/
def lin (α β s : ℝ) : ℝ := α * (1 - s) + β * s

theorem hasDerivAt_quad (p : Fin 3 → ℝ) (s : ℝ) :
    HasDerivAt (quad p) (lin (d0 p) (d1 p) s) s := by
  have h := (((hasDerivAt_id' s).const_mul (d0 p)).const_add (p 0)).add
    ((hasDerivAt_pow 2 s).const_mul ((d1 p - d0 p) / 2))
  refine (h.congr_deriv ?_ : HasDerivAt (fun x => p 0 + d0 p * x + (d1 p - d0 p) / 2 * x ^ 2) _ s)
  norm_num [lin]
  ring

def xLo : Fin 3 → ℝ := ![0, 1, 3/2]
def xWidth : Fin 3 → ℝ := ![1, 1/2, 1/2]
def yLo : Fin 2 → ℝ := ![0, 1/2]

/-- Nodal values on column `a` of a profile with seven x-nodes. -/
def xBlock (u : Fin 7 → ℝ) (a : Fin 3) (k : Fin 3) : ℝ := u (xIdx a k)

/-- Nodal values on row `b` of a profile with five y-nodes. -/
def yBlock (w : Fin 5 → ℝ) (b : Fin 2) (l : Fin 3) : ℝ := w (yIdx b l)

def xPiece (u : Fin 7 → ℝ) (a : Fin 3) (x : ℝ) : ℝ := quad (xBlock u a) ((x - xLo a) / xWidth a)

def xPieceSlope (u : Fin 7 → ℝ) (a : Fin 3) (x : ℝ) : ℝ :=
  lin (d0 (xBlock u a)) (d1 (xBlock u a)) ((x - xLo a) / xWidth a) / xWidth a

def yPiece (w : Fin 5 → ℝ) (b : Fin 2) (y : ℝ) : ℝ := quad (yBlock w b) ((y - yLo b) / (1/2))

def yPieceSlope (w : Fin 5 → ℝ) (b : Fin 2) (y : ℝ) : ℝ :=
  lin (d0 (yBlock w b)) (d1 (yBlock w b)) ((y - yLo b) / (1/2)) / (1/2)

theorem hasDerivAt_quad_affine (lo h : ℝ) {p : Fin 3 → ℝ} (x : ℝ) :
    HasDerivAt (fun x => quad p ((x - lo) / h)) (lin (d0 p) (d1 p) ((x - lo) / h) / h) x := by
  have h1 := (hasDerivAt_quad p ((x - lo) / h)).comp x
    (((hasDerivAt_id' x).sub_const lo).div_const h)
  exact h1.congr_deriv (by ring)

theorem hasDerivAt_xPiece (u : Fin 7 → ℝ) (a : Fin 3) (x : ℝ) :
    HasDerivAt (xPiece u a) (xPieceSlope u a x) x := hasDerivAt_quad_affine _ _ x

theorem hasDerivAt_yPiece (w : Fin 5 → ℝ) (b : Fin 2) (y : ℝ) :
    HasDerivAt (yPiece w b) (yPieceSlope w b y) y := hasDerivAt_quad_affine _ _ y

theorem quad_affine_smooth (lo h : ℝ) (p : Fin 3 → ℝ) :
    ContDiff ℝ 1 (fun x => quad p ((x - lo) / h)) := by
  unfold quad
  fun_prop

/-- The continuous piecewise quadratic profile with values `u` at the seven x-nodes. -/
def xProfile (u : Fin 7 → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 1 then xPiece u 0 x else if x ≤ 3/2 then xPiece u 1 x else xPiece u 2 x

/-- Its derivative, taken from the left piece at each knot. -/
def xSlope (u : Fin 7 → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 1 then xPieceSlope u 0 x else if x ≤ 3/2 then xPieceSlope u 1 x else xPieceSlope u 2 x

/-- The continuous piecewise quadratic profile with values `w` at the five y-nodes. -/
def yProfile (w : Fin 5 → ℝ) (y : ℝ) : ℝ := if y ≤ 1/2 then yPiece w 0 y else yPiece w 1 y

def ySlope (w : Fin 5 → ℝ) (y : ℝ) : ℝ := if y ≤ 1/2 then yPieceSlope w 0 y else yPieceSlope w 1 y

theorem xProfile_approx (u : Fin 7 → ℝ) : Approx 0 2 (xProfile u) (xSlope u) := by
  have h1 := approx_twoPiece (p := xPiece u 0) (q := xPiece u 1) (κ := 1) (lo := 0) (hi := 2)
    (quad_affine_smooth _ _ _) (quad_affine_smooth _ _ _) ⟨by norm_num, by norm_num⟩
    (by simp [xPiece, quad, xLo, xWidth, xBlock, xIdx, d0, d1]; ring)
  have h2 := approx_twoPiece (p := fun _ => 0) (q := fun x => xPiece u 2 x - xPiece u 1 x)
    (κ := 3/2) (lo := 0) (hi := 2) contDiff_const
    ((quad_affine_smooth _ _ _).sub (quad_affine_smooth _ _ _))
    ⟨by norm_num, by norm_num⟩
    (by simp [xPiece, quad, xLo, xWidth, xBlock, xIdx, d0, d1]; ring)
  have hd (a : Fin 3) (x : ℝ) : deriv (xPiece u a) x = xPieceSlope u a x :=
    (hasDerivAt_xPiece u a x).deriv
  have hd21 (x : ℝ) :
      deriv (fun x => xPiece u 2 x - xPiece u 1 x) x = xPieceSlope u 2 x - xPieceSlope u 1 x :=
    ((hasDerivAt_xPiece u 2 x).sub (hasDerivAt_xPiece u 1 x)).deriv
  have e1 : xProfile u = fun x => (if x ≤ 1 then xPiece u 0 x else xPiece u 1 x) +
      (if x ≤ 3/2 then 0 else xPiece u 2 x - xPiece u 1 x) := by
    funext x
    unfold xProfile
    split_ifs <;> linarith
  have e2 : xSlope u = fun x => (if x ≤ 1 then deriv (xPiece u 0) x else deriv (xPiece u 1) x) +
      (if x ≤ 3/2 then deriv (fun _ => (0:ℝ)) x
        else deriv (fun x => xPiece u 2 x - xPiece u 1 x) x) := by
    funext x
    simp only [xSlope, hd, hd21, deriv_const]
    split_ifs <;> linarith
  rw [e1, e2]
  exact h1.add h2

theorem yProfile_approx (w : Fin 5 → ℝ) : Approx 0 1 (yProfile w) (ySlope w) := by
  have h := approx_twoPiece (p := yPiece w 0) (q := yPiece w 1) (κ := 1/2) (lo := 0) (hi := 1)
    (quad_affine_smooth _ _ _) (quad_affine_smooth _ _ _) ⟨by norm_num, by norm_num⟩
    (by simp [yPiece, quad, yLo, yBlock, yIdx, d0, d1]; ring)
  have hd (b : Fin 2) (y : ℝ) : deriv (yPiece w b) y = yPieceSlope w b y :=
    (hasDerivAt_yPiece w b y).deriv
  have e : ySlope w = fun y => if y ≤ 1/2 then deriv (yPiece w 0) y else deriv (yPiece w 1) y := by
    funext y
    simp only [ySlope, hd]
  rw [e]
  exact h

/-! ### Two-dimensional limits of global gradients -/

/-- Fields that are pointwise limits, at every point, of gradients of globally C¹ scalars,
with the gradients uniformly bounded on the closed patch `[0, 2] × [0, 1]`. -/
def GradientLimit (G : ℂ → ℂ) : Prop :=
  ∃ u : ℕ → ℂ → ℝ, ∃ _ : ∀ n, ContDiff ℝ 1 (u n),
    (∀ z, Tendsto (fun n => gradient (u n) z) atTop (𝓝 (G z))) ∧
    ∃ K, ∀ n z, z.re ∈ Icc (0:ℝ) 2 → z.im ∈ Icc (0:ℝ) 1 → ‖gradient (u n) z‖ ≤ K

theorem gradient_add {u v : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (z : ℂ) :
    gradient (fun w => u w + v w) z = gradient u z + gradient v z := by
  have h := fderiv_fun_add (hu.differentiable one_ne_zero z) (hv.differentiable one_ne_zero z)
  simp only [gradient, h]
  apply Complex.ext <;> rfl

private theorem gradientLimit_zero : GradientLimit fun _ => 0 := by
  refine ⟨fun _ _ => 0, fun _ => contDiff_const, fun z => ?_, 0, fun n z _ _ => ?_⟩ <;>
    simp [gradient] <;> exact Complex.ext rfl rfl

private theorem GradientLimit.add {G H : ℂ → ℂ} (hG : GradientLimit G) (hH : GradientLimit H) :
    GradientLimit fun z => G z + H z := by
  obtain ⟨u, hu, hul, K, hK⟩ := hG
  obtain ⟨v, hv, hvl, L, hL⟩ := hH
  refine ⟨fun n w => u n w + v n w, fun n => (hu n).add (hv n), fun z => ?_, K + L,
    fun n z hx hy => ?_⟩
  · simpa only [gradient_add (hu _) (hv _)] using (hul z).add (hvl z)
  · rw [gradient_add (hu n) (hv n)]
    exact (norm_add_le _ _).trans (add_le_add (hK n z hx hy) (hL n z hx hy))

theorem gradientLimit_sum {ι : Type*} (s : Finset ι) (T : ι → ℂ → ℂ)
    (h : ∀ j ∈ s, GradientLimit (T j)) : GradientLimit fun z => ∑ j ∈ s, T j z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gradientLimit_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem cell_measurable (i : Cell) : MeasurableSet (square i).cell :=
  (measurableSet_Ioc.prod measurableSet_Ioc).preimage Complex.measurableEquivRealProd.measurable

private theorem cell_finite (i : Cell) : IsFiniteMeasure (volume.restrict (square i).cell) :=
  isFiniteMeasure_restrict.mpr (ne_of_lt (lt_of_le_of_lt
    (measure_mono (square i).cell_subset_closed) (square i).compact_closed.measure_lt_top))

private theorem cell_mem_patch (i : Cell) {z : ℂ} (hz : z ∈ (square i).cell) :
    z.re ∈ Icc (0:ℝ) 2 ∧ z.im ∈ Icc (0:ℝ) 1 := by
  obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := hz
  fin_cases i <;> norm_num [square, Square.right, Square.top] at hx0 hx1 hy0 hy1 <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem GradientLimit.memLp {G : ℂ → ℂ} (h : GradientLimit G) (i : Cell) :
    MemLp G 2 (volume.restrict (square i).cell) := by
  obtain ⟨u, hu, hlim, K, hK⟩ := h
  have hm : Measurable G := measurable_of_tendsto_metrizable
    (fun n => (PhysicalRT0.gradient_cont (hu n)).measurable) (tendsto_pi_nhds.mpr hlim)
  haveI := cell_finite i
  refine MemLp.of_bound hm.aestronglyMeasurable K ?_
  filter_upwards [ae_restrict_mem (cell_measurable i)] with z hz
  obtain ⟨hx, hy⟩ := cell_mem_patch i hz
  exact le_of_tendsto (hlim z).norm (.of_forall fun n => hK n z hx hy)

/-- The cellwise L² class of a field on the five flux cells. -/
def brokenField (G : ℂ → ℂ) (hG : ∀ i, MemLp G 2 (volume.restrict (square i).cell)) :
    Broken V :=
  WithLp.toLp 2 fun i => (hG i).toLp G

theorem brokenField_ae (G : ℂ → ℂ) (hG : ∀ i, MemLp G 2 (volume.restrict (square i).cell))
    (i : Cell) : (brokenField G hG i : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] G :=
  (hG i).coeFn_toLp

/-- The pairing with any weak homogeneous flux passes to the pointwise limit by dominated
convergence, so a gradient limit is orthogonal to the weak kernel. -/
theorem GradientLimit.mem_orthogonal {G : ℂ → ℂ} (h : GradientLimit G)
    (hG : ∀ i, MemLp G 2 (volume.restrict (square i).cell)) :
    brokenField G hG ∈ weakKernelᗮ := by
  obtain ⟨u, hu, hlim, K, hK⟩ := h
  rw [Submodule.mem_orthogonal']
  intro w hw
  have zero (n : ℕ) : inner ℝ (gradientField (u n) (hu n)) w = 0 :=
    (weakKernel_iff w).mp hw (u n) (hu n)
  have cell (i : Cell) : Tendsto (fun n => inner ℝ (gradientField (u n) (hu n) i) (w i)) atTop
      (𝓝 (inner ℝ (brokenField G hG i) (w i))) := by
    haveI := cell_finite i
    have e1 (n : ℕ) : inner ℝ (gradientField (u n) (hu n) i) (w i) =
        ∫ z in (square i).cell, inner ℝ (gradient (u n) z) ((w i : ℂ → ℂ) z) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [gradientField_ae (u n) (hu n) i] with z hz
      rw [hz]
    have e2 : inner ℝ (brokenField G hG i) (w i) =
        ∫ z in (square i).cell, inner ℝ (G z) ((w i : ℂ → ℂ) z) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [brokenField_ae G hG i] with z hz
      rw [hz]
    simp only [e1, e2]
    refine tendsto_integral_of_dominated_convergence (fun z => K * ‖(w i : ℂ → ℂ) z‖)
      (fun n => ((PhysicalRT0.gradient_cont (hu n)).aestronglyMeasurable).inner
        (Lp.aestronglyMeasurable (w i)))
      (((Lp.memLp (w i)).integrable one_le_two).norm.const_mul K) (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem (cell_measurable i)] with z hz
      obtain ⟨hx, hy⟩ := cell_mem_patch i hz
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hK n z hx hy) (norm_nonneg _))
    · exact .of_forall fun z => (hlim z).inner tendsto_const_nhds
  have hsum : Tendsto (fun n => inner ℝ (gradientField (u n) (hu n)) w) atTop
      (𝓝 (inner ℝ (brokenField G hG) w)) := by
    simp only [PiLp.inner_apply]
    exact tendsto_finsetSum _ fun i _ => cell i
  simp only [zero] at hsum
  exact tendsto_nhds_unique hsum tendsto_const_nhds

/-- The broken gradient `(fd(x) g(y), f(x) gd(y))` of a tensor product of profiles. -/
def tensorGrad (f fd g gd : ℝ → ℝ) (z : ℂ) : ℂ := ⟨fd z.re * g z.im, f z.re * gd z.im⟩

theorem tensor_gradientLimit {f fd g gd : ℝ → ℝ} (hf : Approx 0 2 f fd) (hg : Approx 0 1 g gd) :
    GradientLimit (tensorGrad f fd g gd) := by
  obtain ⟨F, hF, hFf, hFd, A, hA⟩ := hf
  obtain ⟨Gs, hG, hGg, hGd, B, hB⟩ := hg
  have hgrad (n : ℕ) (z : ℂ) : gradient (PhysicalRT0.tensor (F n) (Gs n)) z =
      ⟨deriv (F n) z.re * Gs n z.im, F n z.re * deriv (Gs n) z.im⟩ :=
    PhysicalRT0.tensor_gradient (hF n) (hG n) z
  refine ⟨fun n => PhysicalRT0.tensor (F n) (Gs n),
    fun n => PhysicalRT0.tensor_smooth (hF n) (hG n), fun z => ?_, A * B + A * B,
    fun n z hx hy => ?_⟩
  · simp only [hgrad]
    exact (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp
      (((hFd z.re).mul (hGg z.im)).prodMk_nhds ((hFf z.re).mul (hGd z.im)))
  · rw [hgrad]
    obtain ⟨hFa, hFb⟩ := hA n z.re hx
    obtain ⟨hGa, hGb⟩ := hB n z.im hy
    have hA0 : 0 ≤ A := (abs_nonneg _).trans hFa
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [abs_mul]
    exact add_le_add (mul_le_mul hFb hGa (abs_nonneg _) hA0) (mul_le_mul hFa hGb (abs_nonneg _) hA0)

/-! ### The witness -/

/-- Column `j` of the nodal values. -/
def col (c : Fin 7 → Fin 5 → ℝ) (j : Fin 5) (i : Fin 7) : ℝ := c i j

/-- Nodal values of the `j`-th row hat. -/
def yUnit (j : Fin 5) (m : Fin 5) : ℝ := if m = j then 1 else 0

/-- `∑ⱼ (Xⱼ′(x) ψⱼ(y), Xⱼ(x) ψⱼ′(y))`, where `Xⱼ` is the x-profile of column `j` of `c`
and `ψⱼ` the y-profile with nodal values `yUnit j`. Derivatives are taken from the left
piece at the knots. -/
def witnessGrad (c : Fin 7 → Fin 5 → ℝ) (z : ℂ) : ℂ :=
  ∑ j, tensorGrad (xProfile (col c j)) (xSlope (col c j)) (yProfile (yUnit j)) (ySlope (yUnit j)) z

/-- The scalar `∑ⱼ Xⱼ(x) ψⱼ(y)` whose broken gradient is `witnessGrad c`. -/
def interpolant (c : Fin 7 → Fin 5 → ℝ) (z : ℂ) : ℝ :=
  ∑ j, xProfile (col c j) z.re * yProfile (yUnit j) z.im

private theorem twoPiece_continuous {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) {κ : ℝ}
    (h : p κ = q κ) : Continuous fun x => if x ≤ κ then p x else q x :=
  Continuous.if_le hp hq continuous_id continuous_const fun x hx => by
    rw [hx, h]

private theorem quad_affine_continuous (lo h : ℝ) (p : Fin 3 → ℝ) :
    Continuous fun x => quad p ((x - lo) / h) :=
  (quad_affine_smooth lo h p).continuous

theorem xProfile_continuous (u : Fin 7 → ℝ) : Continuous (xProfile u) := by
  have e : xProfile u = fun x => (if x ≤ 1 then xPiece u 0 x else xPiece u 1 x) +
      (if x ≤ 3/2 then 0 else xPiece u 2 x - xPiece u 1 x) := by
    funext x
    unfold xProfile
    split_ifs <;> linarith
  rw [e]
  exact (twoPiece_continuous (quad_affine_continuous _ _ _) (quad_affine_continuous _ _ _)
      (by simp [quad, xLo, xWidth, xBlock, xIdx, d0, d1]; ring)).add
    (twoPiece_continuous continuous_const
      ((quad_affine_continuous _ _ _).sub (quad_affine_continuous _ _ _))
      (by simp [quad, xLo, xWidth, xBlock, xIdx, d0, d1]; ring))

theorem yProfile_continuous (w : Fin 5 → ℝ) : Continuous (yProfile w) :=
  twoPiece_continuous (quad_affine_continuous _ _ _) (quad_affine_continuous _ _ _)
    (by simp [quad, yLo, yBlock, yIdx, d0, d1]; ring)

theorem interpolant_continuous (c : Fin 7 → Fin 5 → ℝ) : Continuous (interpolant c) :=
  continuous_finsetSum _ fun _ _ => ((xProfile_continuous _).comp Complex.continuous_re).mul
    ((yProfile_continuous _).comp Complex.continuous_im)

/-- The x-nodes `0, 1/2, 1, 5/4, 3/2, 7/4, 2`. -/
def xNode : Fin 7 → ℝ := ![0, 1/2, 1, 5/4, 3/2, 7/4, 2]

private theorem xProfile_node (u : Fin 7 → ℝ) (i : Fin 7) : xProfile u (xNode i) = u i := by
  fin_cases i <;> simp [xProfile, xPiece, xBlock, xIdx, quad, d0, d1, xLo, xWidth, xNode] <;>
    norm_num <;> ring

private theorem yProfile_node (w : Fin 5 → ℝ) (j : Fin 5) : yProfile w ((j : ℕ) / 4) = w j := by
  fin_cases j <;> simp [yProfile, yPiece, yBlock, yIdx, quad, d0, d1, yLo] <;> norm_num <;> ring

/-- The interpolant takes the value `c i j` at the node `(xNode i, j/4)`. -/
theorem interpolant_node (c : Fin 7 → Fin 5 → ℝ) (i : Fin 7) (j : Fin 5) :
    interpolant c ⟨xNode i, (j : ℕ) / 4⟩ = c i j := by
  simp [interpolant, xProfile_node, yProfile_node, col, yUnit]

theorem witness_gradientLimit (c : Fin 7 → Fin 5 → ℝ) : GradientLimit (witnessGrad c) :=
  gradientLimit_sum Finset.univ _ fun _ _ =>
    tensor_gradientLimit (xProfile_approx _) (yProfile_approx _)

/-- The cellwise L² class of `witnessGrad c`. -/
def witnessField (c : Fin 7 → Fin 5 → ℝ) : Broken V :=
  brokenField (witnessGrad c) (witness_gradientLimit c).memLp

/-- Every nodal array gives a test orthogonal to the weak kernel. -/
theorem witnessField_mem_orthogonal (c : Fin 7 → Fin 5 → ℝ) : witnessField c ∈ weakKernelᗮ :=
  (witness_gradientLimit c).mem_orthogonal _

/-- Equivalently, every nodal array gives a test in the closure of the global C¹ gradients. -/
theorem witnessField_mem_closure (c : Fin 7 → Fin 5 → ℝ) :
    witnessField c ∈ RT0Weak.gradients.topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  exact witnessField_mem_orthogonal c

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness
