import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ChordTiming
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.InteractingRoutes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Affine potential lower bounds for two simultaneous transfers

The two columns at each square hold signed coordinate-normal face densities.
A single physical rate acts on every square. The test vectors in the lower
bound are cell-specific. Potentials and their derivatives use physical time.
The quotient and reconstruction formulas are total. Positive cell masses
give their physical interpretation with spatially uniform density.
-/

open MeasureTheory Set
open Navier.HangingFaceFlux Navier.HangingFaceFlux.RepairContract
open FrozenTrace (Square)
open OldOptimum (Faces)
open RectangularSweep.RT0Representation (faceSmul)

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.PotentialLower

noncomputable section

abbrev Coord := ℝ × ℝ

def dot (x y : Coord) : ℝ := x.1 * y.1 + x.2 * y.2

/-- A square, its initial amount, and the two columns of its signed face map. -/
structure Cell where
  square : Square
  initial : ℝ
  first : Faces
  second : Faces

namespace Cell

/-- Both transfer coordinates contribute to each of the four normal traces. -/
def faces (K : Cell) (v : Coord) : Faces :=
  ⟨v.1 * K.first.west + v.2 * K.second.west, v.1 * K.first.east + v.2 * K.second.east,
   v.1 * K.first.south + v.2 * K.second.south, v.1 * K.first.north + v.2 * K.second.north⟩

/-- The amount after cumulative transfers is fixed by the four-face incidence. -/
def mass (K : Cell) (x : Coord) : ℝ := K.initial - K.square.side * (K.faces x).net

def quadratic (K : Cell) (v : Coord) : ℝ := PhaseLift.cellQuadratic K.square (K.faces v)

theorem quadratic_nonneg (K : Cell) (v : Coord) : 0 ≤ K.quadratic v := by
  rw [quadratic, PhaseLift.cellQuadratic_eq_integral]
  exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

/-- Twice the polarized square RT₀ form on face values. -/
def twiceGram (s : Square) (p q : Faces) : ℝ :=
  s.side ^ 4 / 3 *
    (2 * p.west * q.west + p.west * q.east + p.east * q.west + 2 * p.east * q.east +
     2 * p.south * q.south + p.south * q.north + p.north * q.south + 2 * p.north * q.north)

/-- The physical covector `2 M_K z` in the submitted coordinates. -/
def tangent (K : Cell) (z : Coord) : Coord :=
  (twiceGram K.square (K.faces z) K.first, twiceGram K.square (K.faces z) K.second)

theorem tangent_dot (K : Cell) (z v : Coord) :
    dot (K.tangent z) v = twiceGram K.square (K.faces z) (K.faces v) := by
  unfold tangent
  generalize K.faces z = p
  dsimp [dot, twiceGram, faces]
  ring

private theorem face_square (s : Square) (p q : Faces) {m : ℝ} (hm : 0 < m) :
    PhaseLift.cellQuadratic s p / m - twiceGram s q p + m * PhaseLift.cellQuadratic s q =
      PhaseLift.cellQuadratic s (p.difference (faceSmul m q)) / m := by
  field_simp [hm.ne']
  dsimp [PhaseLift.cellQuadratic, Faces.meanSq, twiceGram, Faces.difference, faceSmul]
  ring

/-- Completing the perspective square uses no inverse or rank assumption on the cell form. -/
theorem perspective_gap (K : Cell) (z v : Coord) {m : ℝ} (hm : 0 < m) :
    K.quadratic v / m - dot (K.tangent z) v + m * K.quadratic z =
      K.quadratic (v - m • z) / m := by
  have linear : K.faces (v - m • z) = (K.faces v).difference (faceSmul m (K.faces z)) := by
    ext <;> dsimp [faces, Faces.difference, faceSmul] <;> ring
  rw [tangent_dot, quadratic, quadratic, quadratic, linear]
  exact face_square _ _ _ hm

theorem tangent_le (K : Cell) (z v : Coord) {m : ℝ} (hm : 0 < m) :
    dot (K.tangent z) v - m * K.quadratic z ≤ K.quadratic v / m := by
  have h := (K.perspective_gap z v hm).ge.trans' (div_nonneg (K.quadratic_nonneg _) hm.le)
  linarith

end Cell

/-- The instantaneous action expression for the wet uniform reconstruction. -/
def action {ι : Type*} [Fintype ι] (cells : ι → Cell) (x v : Coord) : ℝ :=
  ∑ i, (cells i).quadratic v / (cells i).mass x

/-- Time coefficients of an affine-in-state function, in physical time units. -/
structure Potential where
  offset : ℝ → ℝ
  first : ℝ → ℝ
  second : ℝ → ℝ

namespace Potential

def slope (P : Potential) (t : ℝ) : Coord := (P.first t, P.second t)

def eval (P : Potential) (t : ℝ) (x : Coord) : ℝ := P.offset t + dot (P.slope t) x

/-- The time partial derivative at fixed state where the coefficients are differentiable. -/
def timePart (P : Potential) (t : ℝ) (x : Coord) : ℝ :=
  deriv P.offset t + dot (deriv P.first t, deriv P.second t) x

structure RegularOn (P : Potential) (a b : ℝ) : Prop where
  offset : AbsolutelyContinuousOnInterval P.offset a b
  first : AbsolutelyContinuousOnInterval P.first a b
  second : AbsolutelyContinuousOnInterval P.second a b

end Potential

/-- Rates are the actual a.e. derivatives of the cumulative transfer coordinates. -/
def rate (r : ℝ → Coord) (t : ℝ) : Coord :=
  (deriv (fun u => (r u).1) t, deriv (fun u => (r u).2) t)

structure AC (r : ℝ → Coord) (a b : ℝ) : Prop where
  first : AbsolutelyContinuousOnInterval (fun t => (r t).1) a b
  second : AbsolutelyContinuousOnInterval (fun t => (r t).2) a b

/-- Exact verification premises on the entire supplied state and rate sets.
Each cell has its own time-dependent test vector. -/
structure Verified {ι : Type*} [Fintype ι] (cells : ι → Cell) (states rates : Set Coord)
    (P : Potential) (z : ℝ → ι → Coord) (a b : ℝ) : Prop where
  regular : P.RegularOn a b
  wet : ∀ x ∈ states, ∀ i, 0 < (cells i).mass x
  rate_test : ∀ t ∈ Icc a b, ∀ v ∈ rates,
    dot (P.slope t) v ≤ ∑ i, dot ((cells i).tangent (z t i)) v
  state_test : ∀ t ∈ Icc a b, ∀ x ∈ states,
    P.timePart t x ≤ -∑ i, (cells i).mass x * (cells i).quadratic (z t i)

private theorem dot_add (p x y : Coord) : dot p (x + y) = dot p x + dot p y := by
  dsimp [dot]
  ring

private theorem dot_smul (p x : Coord) (s : ℝ) : dot p (s • x) = s * dot p x := by
  dsimp [dot]
  ring

private theorem mass_affine (K : Cell) (x y : Coord) {s u : ℝ} (h : s + u = 1) :
    K.mass (s • x + u • y) = s * K.mass x + u * K.mass y := by
  calc
    _ = (1 - (s + u)) * K.initial + (s * K.mass x + u * K.mass y) := by
      dsimp [Cell.mass, Cell.faces, Faces.net]
      ring
    _ = _ := by rw [h]; ring

private theorem timePart_affine (P : Potential) (t : ℝ) (x y : Coord) {s u : ℝ} (h : s + u = 1) :
    P.timePart t (s • x + u • y) = s * P.timePart t x + u * P.timePart t y := by
  simp only [Potential.timePart, dot_add, dot_smul]
  linear_combination -(deriv P.offset t) * h

private theorem nonneg_on_hull {vertices : Set Coord} {f : Coord → ℝ}
    (affine : ∀ x y s u, s + u = 1 → f (s • x + u • y) = s * f x + u * f y)
    (tests : ∀ x ∈ vertices, 0 ≤ f x) : ∀ x ∈ convexHull ℝ vertices, 0 ≤ f x := by
  apply convexHull_min (t := {x | 0 ≤ f x}) (fun x hx => tests x hx)
  rw [convex_iff_add_mem]
  intro x hx y hy s u hs hu h
  change 0 ≤ f (s • x + u • y)
  rw [affine x y s u h]
  exact add_nonneg (mul_nonneg hs hx) (mul_nonneg hu hy)

/-- States are the convex hull of the specified vertices. Rates are the cone of finite
nonnegative combinations of the specified generators. The time variable remains universal,
so finite input sets reduce the state, wetness and rate tests to finitely many functions. -/
theorem Verified.of_vertices_generators {ι : Type*} [Fintype ι] {cells : ι → Cell}
    (vertices generators : Set Coord) {P : Potential} {z : ℝ → ι → Coord} {a b floor : ℝ}
    (reg : P.RegularOn a b) (hfloor : 0 < floor)
    (wet : ∀ x ∈ vertices, ∀ i, floor ≤ (cells i).mass x)
    (rates : ∀ t ∈ Icc a b, ∀ v ∈ generators,
      dot (P.slope t) v ≤ ∑ i, dot ((cells i).tangent (z t i)) v)
    (states : ∀ t ∈ Icc a b, ∀ x ∈ vertices,
      P.timePart t x ≤ -∑ i, (cells i).mass x * (cells i).quadratic (z t i)) :
    Verified cells (convexHull ℝ vertices) (Submodule.span NNReal generators : Set Coord) P z a b where
  regular := reg
  wet x hx i := by
    have h := nonneg_on_hull (vertices := vertices) (f := fun y => (cells i).mass y - floor)
      (fun y w s u h => by rw [mass_affine _ _ _ h]; linear_combination floor * h)
      (fun y hy => sub_nonneg.mpr (wet y hy i)) x hx
    exact hfloor.trans_le (sub_nonneg.mp h)
  rate_test t ht v hv := by
    induction hv using Submodule.span_induction with
    | mem w hw => exact rates t ht w hw
    | zero => simp [dot]
    | add x y _ _ hx hy =>
      simp only [dot_add, Finset.sum_add_distrib]
      exact add_le_add hx hy
    | smul s x _ hx =>
      change dot _ ((s : ℝ) • x) ≤ ∑ i, dot _ ((s : ℝ) • x)
      simp only [dot_smul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hx s.property
  state_test t ht x hx := by
    let f := fun y => -(∑ i, (cells i).mass y * (cells i).quadratic (z t i)) - P.timePart t y
    apply sub_nonneg.mp (nonneg_on_hull (vertices := vertices) (f := f) ?_
      (fun y hy => sub_nonneg.mpr (states t ht y hy)) x hx)
    intro y w s u h
    dsimp only [f]
    simp only [mass_affine _ _ _ h, timePart_affine _ _ _ _ h, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

/-- The three rational polynomials are written in the slab parameter `s = (t-a)/duration`. -/
structure PolynomialPotential where
  offset : Polynomial ℚ
  first : Polynomial ℚ
  second : Polynomial ℚ

namespace PolynomialPotential

private def coefficient (p : Polynomial ℚ) (a duration t : ℝ) : ℝ :=
  ChordTiming.value p ((t - a) / duration)

def onSlab (P : PolynomialPotential) (a duration : ℝ) : Potential :=
  ⟨coefficient P.offset a duration, coefficient P.first a duration, coefficient P.second a duration⟩

def slope (P : PolynomialPotential) (s : ℝ) : Coord :=
  (ChordTiming.value P.first s, ChordTiming.value P.second s)

def timePart (P : PolynomialPotential) (s : ℝ) (x : Coord) : ℝ :=
  ChordTiming.value P.offset.derivative s +
    dot (ChordTiming.value P.first.derivative s, ChordTiming.value P.second.derivative s) x

private theorem coefficient_ac (p : Polynomial ℚ) (a duration : ℝ) :
    AbsolutelyContinuousOnInterval (coefficient p a duration) a (a + duration) := by
  have same : ChordTiming.value p = fun x : ℝ => Polynomial.aeval x p := by
    funext x
    rw [ChordTiming.value, Polynomial.eval_map, Polynomial.aeval_def]
    rfl
  have smooth : ContDiff ℝ 1 (coefficient p a duration) := by
    unfold coefficient
    rw [same]
    exact (p.contDiff_aeval 1).comp ((contDiff_id.sub contDiff_const).div_const duration)
  obtain ⟨_, hl⟩ := smooth.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_uIcc a (a + duration)) isCompact_uIcc
  exact hl.absolutelyContinuousOnInterval

private theorem coefficient_deriv (p : Polynomial ℚ) (a duration t : ℝ) :
    deriv (coefficient p a duration) t = ChordTiming.value p.derivative ((t - a) / duration) / duration := by
  have h := ((p.map (Rat.castHom ℝ)).hasDerivAt ((t - a) / duration)).comp t
    (((hasDerivAt_id t).sub_const a).div_const duration)
  change deriv (fun u => (p.map (Rat.castHom ℝ)).eval ((u - a) / duration)) t = _
  simpa only [ChordTiming.value, Polynomial.derivative_map, Function.comp_def, id_eq,
    one_div, div_eq_mul_inv, one_mul] using h.deriv

theorem physical_timePart (P : PolynomialPotential) (a duration t : ℝ) (x : Coord) :
    (P.onSlab a duration).timePart t x = P.timePart ((t - a) / duration) x / duration := by
  simp only [onSlab, Potential.timePart, coefficient_deriv, timePart, dot]
  ring

/-- Vertex and generator residuals in normalized time certify the physical-time potential.
The duration occurs once in the state test. The cell tests may vary freely with time. -/
theorem verified {ι : Type*} [Fintype ι] (cells : ι → Cell) (vertices generators : Set Coord)
    (P : PolynomialPotential) (z : ℝ → ι → Coord) (a : ℝ) {duration floor : ℝ}
    (hd : 0 < duration) (hf : 0 < floor)
    (wet : ∀ x ∈ vertices, ∀ i, floor ≤ (cells i).mass x)
    (rates : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ generators,
      dot (P.slope s) v ≤ ∑ i, dot ((cells i).tangent (z s i)) v)
    (states : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ vertices,
      P.timePart s x ≤ -duration * ∑ i, (cells i).mass x * (cells i).quadratic (z s i)) :
    Verified cells (convexHull ℝ vertices) (Submodule.span NNReal generators : Set Coord)
      (P.onSlab a duration) (fun t => z ((t - a) / duration)) a (a + duration) := by
  have unit (t : ℝ) (ht : t ∈ Icc a (a + duration)) : (t - a) / duration ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩
  refine Verified.of_vertices_generators (cells := cells) vertices generators (P := P.onSlab a duration)
    (a := a) (b := a + duration) (z := fun t => z ((t - a) / duration)) ?_ hf wet ?_ ?_
  · exact ⟨coefficient_ac P.offset a duration, coefficient_ac P.first a duration,
      coefficient_ac P.second a duration⟩
  · intro t ht
    exact rates _ (unit t ht)
  · intro t ht x hx
    rw [physical_timePart, div_le_iff₀ hd]
    simpa only [neg_mul, mul_comm duration] using states _ (unit t ht) x hx

end PolynomialPotential

theorem Verified.pointwise {ι : Type*} [Fintype ι] {cells : ι → Cell} {states rates : Set Coord}
    {P : Potential} {z : ℝ → ι → Coord} {a b t : ℝ}
    (V : Verified cells states rates P z a b) (ht : t ∈ Icc a b) {x v : Coord}
    (hx : x ∈ states) (hv : v ∈ rates) :
    P.timePart t x + dot (P.slope t) v ≤ action cells x v := by
  have byCell := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (cells i).tangent_le (z t i) v (V.wet x hx i)
  rw [Finset.sum_sub_distrib] at byCell
  change _ ≤ ∑ i, (cells i).quadratic v / (cells i).mass x
  linarith only [byCell, V.state_test t ht x hx, V.rate_test t ht v hv]

/-- The potential along an arbitrary coordinatewise absolutely continuous route is absolutely
continuous. Its a.e. derivative is the physical time partial plus the state slope on the rate. -/
theorem Potential.chain {P : Potential} {r : ℝ → Coord} {a b : ℝ}
    (hP : P.RegularOn a b) (hr : AC r a b) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun t => P.eval t (r t)) a b ∧
    ∀ᵐ t ∂volume.restrict (Ioc a b),
      deriv (fun u => P.eval u (r u)) t = P.timePart t (r t) + dot (P.slope t) (rate r t) := by
  refine ⟨hP.offset.add ((hP.first.mul hr.first).add (hP.second.mul hr.second)), ?_⟩
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hP.offset.ae_differentiableAt, hP.first.ae_differentiableAt,
    hP.second.ae_differentiableAt, hr.first.ae_differentiableAt, hr.second.ae_differentiableAt]
    with t h₀ h₁ h₂ h₃ h₄ ht
  have hi : t ∈ uIcc a b := (uIcc_of_le hab).symm ▸ Ioc_subset_Icc_self ht
  have d := ((h₀ hi).hasDerivAt.add (((h₁ hi).hasDerivAt.mul (h₃ hi).hasDerivAt).add
    ((h₂ hi).hasDerivAt.mul (h₄ hi).hasDerivAt))).deriv
  change deriv (fun u => P.offset u + (P.first u * (r u).1 + P.second u * (r u).2)) t = _ at d ⊢
  rw [d]
  dsimp [timePart, slope, dot, rate]
  ring

/-- Every finite-action AC route within the supplied domain obeys the endpoint bound.
State and rate membership are needed only almost everywhere on the slab. -/
theorem Verified.lower {ι : Type*} [Fintype ι] {cells : ι → Cell} {states rates : Set Coord}
    {P : Potential} {z : ℝ → ι → Coord} {r : ℝ → Coord} {a b : ℝ}
    (V : Verified cells states rates P z a b) (hab : a ≤ b) (hr : AC r a b)
    (admitted : ∀ᵐ t ∂volume.restrict (Ioc a b), r t ∈ states ∧ rate r t ∈ rates)
    (finite : IntegrableOn (fun t => action cells (r t) (rate r t)) (Ioc a b)) :
    P.eval b (r b) - P.eval a (r a) ≤ ∫ t in a..b, action cells (r t) (rate r t) := by
  obtain ⟨ac, chain⟩ := Potential.chain V.regular hr hab
  rw [← ac.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  apply integral_mono_ae ac.intervalIntegrable_deriv.1 finite
  filter_upwards [chain, admitted, ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
    with t hd hv ht
  rw [hd]
  exact V.pointwise (Ioc_subset_Icc_self ht) hv.1 hv.2

/-- Physical space-time measure of a square on a slab. Endpoints have zero time measure. -/
def Cell.slab (K : Cell) (a b : ℝ) :=
  (volume.restrict (Ioc a b)).prod (volume.restrict K.square.cell)

/-- The kinetic density of the reconstructed RT₀ field with spatially uniform mass density. -/
def Cell.energy (K : Cell) (r : ℝ → Coord) : ℝ × ℂ → ℝ :=
  FiniteAction.actionDensity (fun t => ChordTiming.uniformDensity K.square (K.mass (r t)))
    (fun t => ChordTiming.uniformVelocity K.square (K.faces (rate r t)) (K.mass (r t)))

theorem Cell.realizes {K : Cell} {x v : Coord} (wet : 0 < K.mass x) :
    RealizesCell K.square (K.faces v) (K.mass x) (ChordTiming.uniformDensity K.square (K.mass x))
      (ChordTiming.uniformVelocity K.square (K.faces v) (K.mass x)) :=
  ChordTiming.realizes_uniform _ _ _ wet.le (.inl wet)

theorem Cell.slice (K : Cell) (r : ℝ → Coord) (t : ℝ) :
    (∫ z in K.square.cell, K.energy r (t, z)) = K.quadratic (rate r t) / K.mass (r t) :=
  ChordTiming.uniform_spatial_action K.square (K.faces (rate r t)) (K.mass (r t))

def kineticAction {ι : Type*} [Fintype ι] (cells : ι → Cell) (r : ℝ → Coord) (a b : ℝ) :=
  ∑ i, ∫ tz, (cells i).energy r tz ∂(cells i).slab a b

/-- Fubini identifies the scalar integral with the sum of the uniform energy
integrals. Finite product energy supplies scalar integrability. -/
theorem kineticAction_eq {ι : Type*} [Fintype ι] {cells : ι → Cell} {r : ℝ → Coord} {a b : ℝ}
    (hab : a ≤ b) (finite : ∀ i, Integrable ((cells i).energy r) ((cells i).slab a b)) :
    IntegrableOn (fun t => action cells (r t) (rate r t)) (Ioc a b) ∧
      kineticAction cells r a b = ∫ t in a..b, action cells (r t) (rate r t) := by
  have spatial (i : ι) : IntegrableOn
      (fun t => (cells i).quadratic (rate r t) / (cells i).mass (r t)) (Ioc a b) := by
    simpa only [IntegrableOn, Cell.slice] using (finite i).integral_prod_left
  refine ⟨integrable_finsetSum _ (fun i _ => spatial i), ?_⟩
  simp only [intervalIntegral.integral_of_le hab, kineticAction, action]
  rw [integral_finsetSum _ (fun i _ => spatial i)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Cell.slab, integral_prod _ (finite i)]
    exact integral_congr_ae (.of_forall fun t => (cells i).slice r t)

/-- The endpoint price applies to every admitted finite-energy route in the uniform RT₀
model. The four face values and the realized kinetic energy use the same physical rate. -/
theorem Verified.kinetic_lower {ι : Type*} [Fintype ι] {cells : ι → Cell} {states rates : Set Coord}
    {P : Potential} {z : ℝ → ι → Coord} {r : ℝ → Coord} {a b : ℝ}
    (V : Verified cells states rates P z a b) (hab : a ≤ b) (hr : AC r a b)
    (admitted : ∀ᵐ t ∂volume.restrict (Ioc a b), r t ∈ states ∧ rate r t ∈ rates)
    (finite : ∀ i, Integrable ((cells i).energy r) ((cells i).slab a b)) :
    P.eval b (r b) - P.eval a (r a) ≤ kineticAction cells r a b := by
  obtain ⟨hi, h⟩ := kineticAction_eq hab finite
  rw [h]
  exact V.lower hab hr admitted hi

private theorem Cell.energy_measurable (K : Cell) {r : ℝ → Coord} {a b : ℝ}
    (hab : a ≤ b) (hr : AC r a b) : AEStronglyMeasurable (K.energy r) (K.slab a b) := by
  let μ := volume.restrict (Ioc a b)
  let ν := volume.restrict K.square.cell
  have route : AEMeasurable r μ := by
    have cont : ContinuousOn r (uIcc a b) := hr.first.continuousOn.prodMk hr.second.continuousOn
    rw [uIcc_of_le hab] at cont
    exact (cont.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
  have hm : Continuous K.mass := by
    unfold Cell.mass Cell.faces Faces.net
    fun_prop
  have density : AEMeasurable (fun t => K.mass (r t) / K.square.side ^ 2) μ :=
    (hm.measurable.comp_aemeasurable route).div_const _
  have velocityRate : Measurable (rate r) :=
    (measurable_deriv (fun t => (r t).1)).prodMk (measurable_deriv (fun t => (r t).2))
  have field : Continuous (fun uz : Coord × ℂ => (K.faces uz.1).onSquare K.square uz.2) := by
    change Continuous (fun uz : Coord × ℂ => Complex.equivRealProdCLM.symm (_, _))
    simp only [Cell.faces, Faces.parent]
    fun_prop
  have current : Measurable (fun tz : ℝ × ℂ => (K.faces (rate r tz.1)).onSquare K.square tz.2) :=
    field.measurable.comp ((velocityRate.comp measurable_fst).prodMk measurable_snd)
  change AEStronglyMeasurable (fun tz : ℝ × ℂ => (K.mass (r tz.1) / K.square.side ^ 2) *
    ‖(K.mass (r tz.1) / K.square.side ^ 2)⁻¹ • (K.faces (rate r tz.1)).onSquare K.square tz.2‖ ^ 2)
    (μ.prod ν)
  exact (density.comp_fst.mul
    ((density.inv.comp_fst.smul current.aemeasurable).norm.pow_const 2)).aestronglyMeasurable

/-- Extended physical action, including nonintegrable square energies. -/
def extendedAction {ι : Type*} [Fintype ι] (cells : ι → Cell) (r : ℝ → Coord) (a b : ℝ) :=
  ∑ i, ∫⁻ tz, ENNReal.ofReal ((cells i).energy r tz) ∂(cells i).slab a b

/-- Every lower price established for finite energy extends to the nonnegative kinetic
integral on wet AC routes. When one cell has infinite energy the sum is infinite. -/
theorem extendedAction_lower {ι : Type*} [Fintype ι] {cells : ι → Cell} {r : ℝ → Coord}
    {a b lower : ℝ} (hab : a ≤ b) (hr : AC r a b)
    (wet : ∀ i, ∀ᵐ t ∂volume.restrict (Ioc a b), 0 < (cells i).mass (r t))
    (bound : (∀ i, Integrable ((cells i).energy r) ((cells i).slab a b)) →
      lower ≤ kineticAction cells r a b) :
    ENNReal.ofReal lower ≤ extendedAction cells r a b := by
  have nonneg (i : ι) : 0 ≤ᵐ[(cells i).slab a b] (cells i).energy r := by
    have positive := (Measure.quasiMeasurePreserving_fst (ν := volume.restrict (cells i).square.cell)).ae (wet i)
    filter_upwards [positive] with tz ht
    exact mul_nonneg (div_nonneg ht.le (sq_nonneg _)) (sq_nonneg _)
  by_cases finite : ∀ i, Integrable ((cells i).energy r) ((cells i).slab a b)
  · refine (ENNReal.ofReal_le_ofReal (bound finite)).trans_eq ?_
    rw [kineticAction, ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg_of_ae (nonneg i))]
    exact Finset.sum_congr rfl fun i _ => ofReal_integral_eq_lintegral_ofReal (finite i) (nonneg i)
  · push Not at finite
    obtain ⟨i, bad⟩ := finite
    have infinite : (∫⁻ tz, ENNReal.ofReal ((cells i).energy r tz) ∂(cells i).slab a b) = ⊤ := by
      by_contra h
      exact bad ⟨(cells i).energy_measurable hab hr,
        (hasFiniteIntegral_iff_ofReal (nonneg i)).2 (lt_top_iff_ne_top.mpr h)⟩
    rw [extendedAction, ENNReal.sum_eq_top.mpr ⟨i, Finset.mem_univ i, infinite⟩]
    exact le_top

theorem Verified.extended_lower {ι : Type*} [Fintype ι] {cells : ι → Cell} {states rates : Set Coord}
    {P : Potential} {z : ℝ → ι → Coord} {r : ℝ → Coord} {a b : ℝ}
    (V : Verified cells states rates P z a b) (hab : a ≤ b) (hr : AC r a b)
    (admitted : ∀ᵐ t ∂volume.restrict (Ioc a b), r t ∈ states ∧ rate r t ∈ rates) :
    ENNReal.ofReal (P.eval b (r b) - P.eval a (r a)) ≤ extendedAction cells r a b :=
  extendedAction_lower hab hr (fun i => admitted.mono fun t ht => V.wet (r t) ht.1 i)
    (V.kinetic_lower hab hr admitted)

theorem AC.mono {r : ℝ → Coord} {a b c d : ℝ} (hr : AC r a b) (h : uIcc c d ⊆ uIcc a b) :
    AC r c d := ⟨hr.first.mono h, hr.second.mono h⟩

/-- For a contact section presented by its vertices, the tested seam price holds
on the entire section, including a segment or a singleton. -/
theorem seam_on_hull (P Q : Potential) (t jump : ℝ) (vertices : Set Coord)
    (tests : ∀ x ∈ vertices, jump ≤ P.eval t x - Q.eval t x) :
    ∀ x ∈ convexHull ℝ vertices, jump ≤ P.eval t x - Q.eval t x := by
  intro x hx
  refine sub_nonneg.mp (nonneg_on_hull (vertices := vertices)
    (f := fun y => P.eval t y - Q.eval t y - jump) ?_
    (fun y hy => sub_nonneg.mpr (tests y hy)) x hx)
  intro y w s u h
  simp only [Potential.eval, dot_add, dot_smul]
  linear_combination (Q.offset t - P.offset t + jump) * h

/-- The seam term is at most the prefix potential minus the suffix potential
at every admitted contact state. -/
theorem twoSlab_lower {ι : Type*} [Fintype ι] {cells : ι → Cell} {P Q : Potential}
    {z w : ℝ → ι → Coord} {pre post preRates postRates contact : Set Coord}
    {r : ℝ → Coord} {a τ b jump : ℝ}
    (V : Verified cells pre preRates P z a τ) (W : Verified cells post postRates Q w τ b)
    (ha : a ≤ τ) (hb : τ ≤ b) (hr : AC r a b)
    (hpre : ∀ᵐ t ∂volume.restrict (Ioc a τ), r t ∈ pre ∧ rate r t ∈ preRates)
    (hpost : ∀ᵐ t ∂volume.restrict (Ioc τ b), r t ∈ post ∧ rate r t ∈ postRates)
    (hc : r τ ∈ contact) (seam : ∀ x ∈ contact, jump ≤ P.eval τ x - Q.eval τ x)
    (finite : IntegrableOn (fun t => action cells (r t) (rate r t)) (Ioc a b)) :
    Q.eval b (r b) - P.eval a (r a) + jump ≤ ∫ t in a..b, action cells (r t) (rate r t) := by
  have leftAC : AC r a τ := hr.mono (by
    rw [uIcc_of_le ha, uIcc_of_le (ha.trans hb)]
    exact Icc_subset_Icc le_rfl hb)
  have rightAC : AC r τ b := hr.mono (by
    rw [uIcc_of_le hb, uIcc_of_le (ha.trans hb)]
    exact Icc_subset_Icc ha le_rfl)
  have l := finite.mono_set (Ioc_subset_Ioc le_rfl hb)
  have u := finite.mono_set (Ioc_subset_Ioc ha le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).2 l)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2 u)]
  linarith only [V.lower ha leftAC hpre l, W.lower hb rightAC hpost u, seam (r τ) hc]

/-- The two-slab seam price bounds the extended physical action of every admitted AC
route, with independent state and rate sets on the two sides of the contact. -/
theorem twoSlab_extended_lower {ι : Type*} [Fintype ι] {cells : ι → Cell} {P Q : Potential}
    {z w : ℝ → ι → Coord} {pre post preRates postRates contact : Set Coord}
    {r : ℝ → Coord} {a τ b jump : ℝ}
    (V : Verified cells pre preRates P z a τ) (W : Verified cells post postRates Q w τ b)
    (ha : a ≤ τ) (hb : τ ≤ b) (hr : AC r a b)
    (hpre : ∀ᵐ t ∂volume.restrict (Ioc a τ), r t ∈ pre ∧ rate r t ∈ preRates)
    (hpost : ∀ᵐ t ∂volume.restrict (Ioc τ b), r t ∈ post ∧ rate r t ∈ postRates)
    (hc : r τ ∈ contact) (seam : ∀ x ∈ contact, jump ≤ P.eval τ x - Q.eval τ x) :
    ENNReal.ofReal (Q.eval b (r b) - P.eval a (r a) + jump) ≤ extendedAction cells r a b := by
  apply extendedAction_lower (ha.trans hb) hr
  · intro i
    rw [ae_restrict_iff' measurableSet_Ioc] at hpre hpost ⊢
    filter_upwards [hpre, hpost] with t hp hq ht
    rcases le_or_gt t τ with hl | hu
    · exact V.wet _ (hp ⟨ht.1, hl⟩).1 i
    · exact W.wet _ (hq ⟨hu, ht.2⟩).1 i
  · intro finite
    obtain ⟨hi, h⟩ := kineticAction_eq (ha.trans hb) finite
    rw [h]
    exact twoSlab_lower V W ha hb hr hpre hpost hc seam hi

/-- A constant covector with a linear physical-time term. -/
def Potential.linear (p : Coord) (q : ℝ) : Potential := ⟨fun t => q * t, fun _ => p.1, fun _ => p.2⟩

theorem Potential.linear_regular (p : Coord) (q a b : ℝ) : (Potential.linear p q).RegularOn a b :=
  ⟨(LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).const_mul q,
   (LipschitzWith.const p.1).lipschitzOnWith.absolutelyContinuousOnInterval,
   (LipschitzWith.const p.2).lipschitzOnWith.absolutelyContinuousOnInterval⟩

theorem Potential.linear_timePart (p : Coord) (q t : ℝ) (x : Coord) :
    (Potential.linear p q).timePart t x = q := by
  have h := ((hasDerivAt_id t).const_mul q).deriv
  change deriv (fun u => q * u) t = q * 1 at h
  simp [Potential.linear, Potential.timePart, dot, h]

namespace Staged

private def square (left : ℝ) : Square := ⟨left, 0, 1, zero_lt_one⟩
private def east : Faces := ⟨0, 1, 0, 0⟩
private def west : Faces := ⟨1, 0, 0, 0⟩
private def zeroFaces : Faces := ⟨0, 0, 0, 0⟩

/-- The two interface transfers of the three adjacent unit squares in the staged control. -/
def cells : Fin 3 → Cell :=
  ![⟨square 0, 2, east, zeroFaces⟩, ⟨square 1, 1 / 32, west, east⟩,
    ⟨square 2, 1, zeroFaces, west⟩]

def domain : Set Coord := {x | 0 ≤ x.2 ∧ x.2 ≤ x.1 ∧ x.1 ≤ 1}

def diagonal : Set Coord := {x | x ∈ domain ∧ x.1 = x.2}

private theorem wet (x : Coord) (hx : x ∈ domain) (i : Fin 3) : 0 < (cells i).mass x := by
  obtain ⟨hy, hxy, hx⟩ := hx
  fin_cases i <;> norm_num [cells, square, east, west, zeroFaces, Cell.mass, Cell.faces, Faces.net] <;>
    linarith

/-- Tests obtained by dividing the net transfer by each cell's maximum mass. -/
def globalTest (_ : ℝ) : Fin 3 → Coord :=
  ![(1 / 2, 1 / 2), (32 / 33, 32 / 33), (1 / 2, 1 / 2)]

/-- The same physical-time affine potential on the entire triangle. -/
def globalPotential : Potential := Potential.linear (43 / 33, 43 / 33) (-43 / 33)

theorem global_verified : Verified cells domain univ globalPotential globalTest 0 1 where
  regular := Potential.linear_regular _ _ _ _
  wet := wet
  rate_test := by
    intro t ht v hv
    norm_num [Fin.sum_univ_succ, globalPotential, Potential.linear, Potential.slope, globalTest,
      cells, square, east, west, zeroFaces, Cell.tangent, Cell.twiceGram, Cell.faces, dot]
    linarith
  state_test := by
    intro t ht x hx
    obtain ⟨hy, hxy, hx⟩ := hx
    rw [globalPotential, Potential.linear_timePart]
    norm_num [Fin.sum_univ_succ, globalTest, cells, square, east, west, zeroFaces,
      Cell.mass, Faces.net, Cell.quadratic, PhaseLift.cellQuadratic, Faces.meanSq, Cell.faces]
    linarith

/-- The exact unrestricted lower receipt on the wet state triangle. Rates are arbitrary,
and contact and monotonicity may be imposed by the caller. -/
theorem global_lower {r : ℝ → Coord} (hr : AC r 0 1)
    (states : ∀ᵐ t ∂volume.restrict (Ioc 0 1), r t ∈ domain)
    (start : r 0 = (0, 0)) (finish : r 1 = (1, 1))
    (finite : ∀ i, Integrable ((cells i).energy r) ((cells i).slab 0 1)) :
    43 / 33 ≤ kineticAction cells r 0 1 := by
  have h := global_verified.kinetic_lower zero_le_one hr
    (states.mono fun _ ht => ⟨ht, Set.mem_univ _⟩) finite
  norm_num [globalPotential, Potential.linear, Potential.eval, Potential.slope, dot, start, finish] at h
  exact h

/-- Only the buffer contributes to this test at common transfer speed `k`. -/
def diagonalTest (k : ℝ) (_ : ℝ) : Fin 3 → Coord := ![(0, 0), (32 * k, 32 * k), (0, 0)]

/-- The buffer potential for a constant-speed diagonal comparison. -/
def diagonalPotential (k : ℝ) : Potential := Potential.linear (32 * k, 32 * k) (-32 * k ^ 2)

theorem diagonal_verified (k a b : ℝ) :
    Verified cells diagonal univ (diagonalPotential k) (diagonalTest k) a b where
  regular := Potential.linear_regular _ _ _ _
  wet x hx := wet x hx.1
  rate_test := by
    intro t ht v hv
    norm_num [Fin.sum_univ_succ, diagonalPotential, Potential.linear, Potential.slope, diagonalTest,
      cells, square, east, west, zeroFaces, Cell.tangent, Cell.twiceGram, Cell.faces, dot]
    linarith
  state_test := by
    intro t ht x hx
    have eq := hx.2
    rw [diagonalPotential, Potential.linear_timePart]
    norm_num [Fin.sum_univ_succ, diagonalTest, cells, square, east, west, zeroFaces,
      Cell.mass, Faces.net, Cell.quadratic, PhaseLift.cellQuadratic, Faces.meanSq, Cell.faces, eq]
    linarith

/-- On the diagonal, contact of the second transfer at one half forces both coordinates.
The two physical-time squares use speeds `2/3` and `2`. -/
theorem timed_diagonal_lower {r : ℝ → Coord} (hr : AC r 0 1)
    (states : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ diagonal)
    (start : r 0 = (0, 0)) (contact : (r (3 / 4)).2 = 1 / 2) (finish : r 1 = (1, 1))
    (finite : ∀ i, Integrable ((cells i).energy r) ((cells i).slab 0 1)) :
    128 / 3 ≤ kineticAction cells r 0 1 := by
  obtain ⟨integrable, price⟩ := kineticAction_eq zero_le_one finite
  rw [price]
  let contactSet : Set Coord := {x | x.1 = x.2 ∧ x.2 = 1 / 2}
  have hc : r (3 / 4) ∈ contactSet := ⟨(states _ (by constructor <;> norm_num)).2, contact⟩
  have seam : ∀ x ∈ contactSet,
      128 / 3 ≤ (diagonalPotential (2 / 3)).eval (3 / 4) x - (diagonalPotential 2).eval (3 / 4) x := by
    rintro x ⟨hxy, hy⟩
    norm_num [diagonalPotential, Potential.eval, Potential.linear, Potential.slope, dot, hxy, hy]
  have adm (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
      ∀ᵐ t ∂volume.restrict (Ioc a b), r t ∈ diagonal ∧ rate r t ∈ (univ : Set Coord) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with t ht
    exact ⟨states t ⟨ha.trans ht.1.le, ht.2.trans hb⟩, Set.mem_univ _⟩
  have h := twoSlab_lower (diagonal_verified (2 / 3) 0 (3 / 4)) (diagonal_verified 2 (3 / 4) 1)
    (by norm_num) (by norm_num) hr (adm _ _ le_rfl (by norm_num)) (adm _ _ (by norm_num) le_rfl)
    hc seam integrable
  norm_num [diagonalPotential, Potential.eval, Potential.linear, Potential.slope, dot, start, finish] at h
  exact h

/-- The lower price covers AC traversals in the wet triangle from (0,0) at
time zero to (1,1) at time one, including infinite action. -/
theorem global_extended_lower {r : ℝ → Coord} (hr : AC r 0 1)
    (states : ∀ᵐ t ∂volume.restrict (Ioc 0 1), r t ∈ domain)
    (start : r 0 = (0, 0)) (finish : r 1 = (1, 1)) :
    ENNReal.ofReal (43 / 33) ≤ extendedAction cells r 0 1 :=
  extendedAction_lower zero_le_one hr (fun i => states.mono fun t h => wet (r t) h i)
    (global_lower hr states start finish)

/-- The diagonal price additionally requires the half-transfer contact at time
3/4 on the same unit-time (0,0) to (1,1) traversal. -/
theorem timed_diagonal_extended_lower {r : ℝ → Coord} (hr : AC r 0 1)
    (states : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ diagonal)
    (start : r 0 = (0, 0)) (contact : (r (3 / 4)).2 = 1 / 2) (finish : r 1 = (1, 1)) :
    ENNReal.ofReal (128 / 3) ≤ extendedAction cells r 0 1 :=
  extendedAction_lower zero_le_one hr (fun i => (ae_restrict_iff' measurableSet_Ioc).2
    (.of_forall fun t ht => wet (r t) (states t (Ioc_subset_Icc_self ht)).1 i))
    (timed_diagonal_lower hr states start contact finish)

open FiniteAction (clock speed clock_derivative clock_endpoints clock_increasing)

/-- The staged traversal of the two interface transfers in `cells`. The first cubic
finishes at the midpoint, when the second cubic starts. -/
def stagedRoute (t : ℝ) : Coord :=
  (clock (2 * min (1 / 2) t), clock (2 * (max (1 / 2) t - 1 / 2)))

private def stagedVelocity (t : ℝ) : Coord :=
  (2 * speed (2 * min (1 / 2) t), 2 * speed (2 * (max (1 / 2) t - 1 / 2)))

private theorem staged_left {t : ℝ} (h : t ≤ 1 / 2) :
    stagedRoute t = (clock (2 * t), 0) := by
  simp only [stagedRoute, min_eq_right h, max_eq_left h, sub_self, mul_zero, clock_endpoints.1]

private theorem staged_right {t : ℝ} (h : 1 / 2 ≤ t) :
    stagedRoute t = (1, clock (2 * (t - 1 / 2))) := by
  norm_num [stagedRoute, min_eq_left h, max_eq_right h, clock_endpoints.2]

theorem staged_ac : AC stagedRoute 0 1 := by
  have cubic {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1) :
      AbsolutelyContinuousOnInterval (fun t => clock (f t)) 0 1 := by
    simpa only [clock, pow_succ, pow_zero, one_mul] using
      ((hf.fun_mul hf).const_mul 3).fun_sub (((hf.fun_mul hf).fun_mul hf).const_mul 2)
  refine ⟨cubic ?_, cubic ?_⟩
  · exact (LipschitzWith.id.const_min (1 / 2 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval.const_mul 2
  · exact ((LipschitzWith.id.const_max (1 / 2 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval.sub
      (LipschitzWith.const (1 / 2 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval).const_mul 2

private theorem clock_mem {s : ℝ} (hs : s ∈ Icc 0 1) : clock s ∈ Icc 0 1 := by
  constructor
  · rw [← clock_endpoints.1]
    exact clock_increasing.monotoneOn (left_mem_Icc.mpr zero_le_one) hs hs.1
  · rw [← clock_endpoints.2]
    exact clock_increasing.monotoneOn hs (right_mem_Icc.mpr zero_le_one) hs.2

theorem staged_domain {t : ℝ} (ht : t ∈ Icc 0 1) : stagedRoute t ∈ domain := by
  rcases le_total t (1 / 2) with h | h
  · rw [staged_left h]
    have hs := clock_mem (s := 2 * t) ⟨by linarith [ht.1], by linarith⟩
    exact ⟨le_rfl, hs.1, hs.2⟩
  · rw [staged_right h]
    have hs := clock_mem (s := 2 * (t - 1 / 2)) ⟨by linarith, by linarith [ht.2]⟩
    exact ⟨hs.1, hs.2, le_rfl⟩

theorem staged_endpoints :
    stagedRoute 0 = (0, 0) ∧ stagedRoute (1 / 2) = (1, 0) ∧ stagedRoute 1 = (1, 1) := by
  norm_num [stagedRoute, clock]

theorem staged_contact :
    (stagedRoute (3 / 4)).2 = 1 / 2 ∧ ∀ t ∈ Ico (0 : ℝ) (3 / 4), (stagedRoute t).2 < 1 / 2 := by
  constructor
  · norm_num [stagedRoute, clock]
  · intro t ht
    rcases le_total t (1 / 2) with h | h
    · rw [staged_left h]
      norm_num
    · rw [staged_right h]
      have hs := clock_increasing (a := 2 * (t - 1 / 2)) (b := 1 / 2)
        ⟨by linarith, by linarith [ht.2]⟩ (by constructor <;> norm_num) (by linarith [ht.2])
      simpa only [show clock (1 / 2) = 1 / 2 by norm_num [clock]] using hs

private theorem staged_rate_left {t : ℝ} (ht : t < 1 / 2) :
    rate stagedRoute t = (2 * speed (2 * t), 0) := by
  have close := (gt_mem_nhds ht).mono fun u hu => staged_left hu.le
  have h₁ : (fun u => (stagedRoute u).1) =ᶠ[nhds t] (fun u => clock (2 * u)) :=
    close.mono fun _ h => congrArg Prod.fst h
  have h₂ : (fun u => (stagedRoute u).2) =ᶠ[nhds t] (fun _ => 0) :=
    close.mono fun _ h => congrArg Prod.snd h
  have d := (clock_derivative (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
  have d_deriv := d.deriv
  change deriv (fun u => clock (2 * u)) t = _ at d_deriv
  change (deriv (fun u => (stagedRoute u).1) t, deriv (fun u => (stagedRoute u).2) t) = _
  rw [h₁.deriv_eq, h₂.deriv_eq]
  simp only [deriv_const, d_deriv]
  congr 1
  ring

private theorem staged_rate_right {t : ℝ} (ht : 1 / 2 < t) :
    rate stagedRoute t = (0, 2 * speed (2 * (t - 1 / 2))) := by
  have close := (lt_mem_nhds ht).mono fun u hu => staged_right hu.le
  have h₁ : (fun u => (stagedRoute u).1) =ᶠ[nhds t] (fun _ => 1) :=
    close.mono fun _ h => congrArg Prod.fst h
  have h₂ : (fun u => (stagedRoute u).2) =ᶠ[nhds t] (fun u => clock (2 * (u - 1 / 2))) :=
    close.mono fun _ h => congrArg Prod.snd h
  have d := (clock_derivative (2 * (t - 1 / 2))).comp t (((hasDerivAt_id t).sub_const (1 / 2)).const_mul 2)
  have hd := d.deriv
  change deriv (fun u => clock (2 * (u - 1 / 2))) t = _ at hd
  change (deriv (fun u => (stagedRoute u).1) t, deriv (fun u => (stagedRoute u).2) t) = _
  rw [h₁.deriv_eq, h₂.deriv_eq]
  simp only [deriv_const, hd]
  congr 1
  ring

private theorem staged_rate_ae : rate stagedRoute =ᵐ[volume] stagedVelocity := by
  filter_upwards [(volume : Measure ℝ).ae_ne (1 / 2)] with t ht
  rcases lt_or_gt_of_ne ht with h | h
  · rw [staged_rate_left h]
    rw [stagedVelocity, min_eq_right h.le, max_eq_left h.le]
    norm_num [speed]
  · rw [staged_rate_right h]
    rw [stagedVelocity, min_eq_left h.le, max_eq_right h.le]
    norm_num [speed]

/-- Finite kinetic energy for each reconstructed square of the staged traversal. -/
theorem staged_finite (i : Fin 3) : Integrable ((cells i).energy stagedRoute) ((cells i).slab 0 1) := by
  let K := cells i
  have hmass : Continuous (fun t => K.mass (stagedRoute t)) := by
    unfold Cell.mass Cell.faces Faces.net stagedRoute clock
    fun_prop
  have hq : Continuous (fun t => K.quadratic (stagedVelocity t)) := by
    unfold Cell.quadratic PhaseLift.cellQuadratic Faces.meanSq Cell.faces stagedVelocity speed
    fun_prop
  have hwet (t : ℝ) (ht : t ∈ Icc 0 1) : 0 < K.mass (stagedRoute t) := wet _ (staged_domain ht) i
  have scalar : IntegrableOn (fun t => K.quadratic (stagedVelocity t) / K.mass (stagedRoute t))
      (Icc (0 : ℝ) 1) volume :=
    (hq.continuousOn.div hmass.continuousOn (fun t ht => (hwet t ht).ne')).integrableOn_Icc
  apply (integrable_prod_iff (K.energy_measurable zero_le_one staged_ac)).2
  constructor
  · refine .of_forall fun t => K.square.integrable_cell ?_
    let ρ := K.mass (stagedRoute t) / K.square.side ^ 2
    let f := K.faces (rate stagedRoute t)
    have field : Continuous (f.onSquare K.square) := by
      change Continuous (fun z => Complex.equivRealProdCLM.symm (_, _))
      simp only [Faces.parent]
      fun_prop
    change ContinuousOn (fun z => ρ * ‖ρ⁻¹ • f.onSquare K.square z‖ ^ 2) _
    exact (continuous_const.mul ((continuous_const.smul field).norm.pow 2)).continuousOn
  · apply (scalar.mono_set Ioc_subset_Icc_self).congr
    filter_upwards [ae_restrict_of_ae (μ := volume) staged_rate_ae,
      ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with t hr ht
    have nn (z : ℂ) : 0 ≤ K.energy stagedRoute (t, z) :=
      mul_nonneg (div_nonneg (hwet t (Ioc_subset_Icc_self ht)).le (sq_nonneg _)) (sq_nonneg _)
    simp only [Real.norm_of_nonneg (nn _), Cell.slice, hr]

private def prefixDensity (t : ℝ) :=
  timedPhaseActionDensity 2 1 (1 / 2) t / 3 + timedPhaseActionDensity (1 / 32) (1 / 32 + 1) (1 / 2) t / 3

private def suffixDensity (t : ℝ) :=
  timedPhaseActionDensity (1 / 32 + 1) (1 / 32) (1 / 2) t / 3 + timedPhaseActionDensity 1 2 (1 / 2) t / 3

private theorem staged_action_left {t : ℝ} (h : t < 1 / 2) :
    action cells (stagedRoute t) (rate stagedRoute t) = prefixDensity t := by
  rw [staged_left h.le, staged_rate_left h]
  simp only [prefixDensity, timedPhaseActionDensity, phaseMass, show t / (1 / 2) = 2 * t by ring]
  generalize clock (2 * t) = u
  generalize speed (2 * t) = v
  norm_num [action, Fin.sum_univ_succ, cells, Cell.mass, Cell.quadratic, Cell.faces, square, east, west,
    zeroFaces, Faces.net, PhaseLift.cellQuadratic, Faces.meanSq]
  ring_nf

private theorem staged_action_right {t : ℝ} (h : 1 / 2 < t) :
    action cells (stagedRoute t) (rate stagedRoute t) = suffixDensity (t - 1 / 2) := by
  rw [staged_right h.le, staged_rate_right h]
  simp only [suffixDensity, timedPhaseActionDensity, phaseMass,
    show (t - 1 / 2) / (1 / 2) = 2 * (t - 1 / 2) by ring]
  generalize clock (2 * (t - 1 / 2)) = u
  generalize speed (2 * (t - 1 / 2)) = v
  norm_num [action, Fin.sum_univ_succ, cells, Cell.mass, Cell.quadratic, Cell.faces, square, east, west,
    zeroFaces, Faces.net, PhaseLift.cellQuadratic, Faces.meanSq]
  ring_nf

/-- The phase receipts sum to the reconstructed action of this route in these three cells.
The second phase is translated on the physical clock by exactly half a unit. -/
theorem staged_kinetic_eq :
    kineticAction cells stagedRoute 0 1 = InteractingRoutes.stagedAction 1 (1 / 32) := by
  obtain ⟨hi, price⟩ := kineticAction_eq zero_le_one staged_finite
  let f := fun t => action cells (stagedRoute t) (rate stagedRoute t)
  have half := show (0 : ℝ) ≤ 1 / 2 by norm_num
  have endHalf := show (1 / 2 : ℝ) ≤ 1 by norm_num
  have l : IntervalIntegrable f volume 0 (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le half).2 (hi.mono_set (Ioc_subset_Ioc le_rfl endHalf))
  have u : IntervalIntegrable f volume (1 / 2) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le endHalf).2 (hi.mono_set (Ioc_subset_Ioc half le_rfl))
  have pl : (∫ t in (0 : ℝ)..1 / 2, f t) = ∫ t in (0 : ℝ)..1 / 2, prefixDensity t :=
    intervalIntegral.integral_congr_Ioo_of_le half fun _ ht => staged_action_left ht.2
  have pu : (∫ t in (1 / 2 : ℝ)..1, f t) = ∫ t in (1 / 2 : ℝ)..1, suffixDensity (t - 1 / 2) :=
    intervalIntegral.integral_congr_Ioo_of_le endHalf fun _ ht => staged_action_right ht.1
  rw [price, ← intervalIntegral.integral_add_adjacent_intervals l u, pl, pu,
    intervalIntegral.integral_comp_sub_right, sub_self, show 1 - 1 / 2 = (1 / 2 : ℝ) by norm_num]
  simpa only [prefixDensity, suffixDensity, one_add_one_eq_two] using
    (InteractingRoutes.stagedAction_eq_half_integrals 1 (1 / 32) zero_le_one (by norm_num)).symm

theorem staged_forward :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate stagedRoute t).1 ∧ 0 ≤ (rate stagedRoute t).2 := by
  have pos {s : ℝ} (hs : s ∈ Icc 0 1) : 0 ≤ 2 * speed s :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hs.1) (sub_nonneg.mpr hs.2))
  filter_upwards [ae_restrict_of_ae (μ := volume) ((volume : Measure ℝ).ae_ne (1 / 2)),
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with t hn ht
  rcases lt_or_gt_of_ne hn with h | h
  · rw [staged_rate_left h]
    exact ⟨pos ⟨by linarith [ht.1], by linarith⟩, le_rfl⟩
  · rw [staged_rate_right h]
    exact ⟨le_rfl, pos ⟨by linarith, by linarith [ht.2]⟩⟩

/-- Shared admission for the unit-time three-square comparison. Both transfer rates
are forward. Contact tests the second cumulative transfer on the entire strict prefix. -/
structure TimedTraversal (r : ℝ → Coord) : Prop where
  ac : AC r 0 1
  start : r 0 = (0, 0)
  finish : r 1 = (1, 1)
  states : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ domain
  forward : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2
  hit : (r (3 / 4)).2 = 1 / 2
  before : ∀ t ∈ Ico (0 : ℝ) (3 / 4), (r t).2 < 1 / 2
  finite : ∀ i, Integrable ((cells i).energy r) ((cells i).slab 0 1)

theorem TimedTraversal.mass_pos {r : ℝ → Coord} (route : TimedTraversal r) {t : ℝ} (ht : t ∈ Icc 0 1)
    (i : Fin 3) : 0 < (cells i).mass (r t) := wet _ (route.states t ht) i

theorem TimedTraversal.realizes {r : ℝ → Coord} (route : TimedTraversal r) {t : ℝ} (ht : t ∈ Icc 0 1)
    (i : Fin 3) :
    let K := cells i
    RealizesCell K.square (K.faces (rate r t)) (K.mass (r t))
      (ChordTiming.uniformDensity K.square (K.mass (r t)))
      (ChordTiming.uniformVelocity K.square (K.faces (rate r t)) (K.mass (r t))) :=
  Cell.realizes (route.mass_pos ht i)

theorem staged_admitted : TimedTraversal stagedRoute :=
  ⟨staged_ac, staged_endpoints.1, staged_endpoints.2.2, fun _ ht => staged_domain ht,
    staged_forward, staged_contact.1, staged_contact.2, staged_finite⟩

/-- The amount in the observed right square is one plus the second transfer. -/
theorem receiver_mass (x : Coord) : (cells 2).mass x = 1 + x.2 := by
  change (⟨square 2, 1, zeroFaces, west⟩ : Cell).mass x = _
  simp [Cell.mass, Cell.faces, Faces.net, square, west, zeroFaces]

theorem staged_receiver_contact :
    (cells 2).mass (stagedRoute (3 / 4)) = 3 / 2 ∧
      ∀ t ∈ Ico (0 : ℝ) (3 / 4), (cells 2).mass (stagedRoute t) < 3 / 2 := by
  simp only [receiver_mass]
  constructor
  · rw [staged_contact.1]
    norm_num
  · intro t ht
    linarith only [staged_contact.2 t ht]

/-- The diagonal suffix tangent fails at the admitted off-diagonal midpoint. The
staged traversal satisfies the same timed admission as the diagonal competitors and
costs at most 15 in the same three reconstructed cells. Every admitted diagonal
traversal costs at least 128/3. -/
theorem diagonal_scope :
    ¬ Verified cells domain univ (diagonalPotential 2) (diagonalTest 2) (3 / 4) 1 ∧
      TimedTraversal stagedRoute ∧ kineticAction cells stagedRoute 0 1 ≤ 16 - 1 ∧
      ∀ r, TimedTraversal r → (∀ t ∈ Icc (0 : ℝ) 1, (r t).1 = (r t).2) →
        128 / 3 ≤ kineticAction cells r 0 1 := by
  refine ⟨fun h => ?_, staged_admitted, staged_kinetic_eq.trans_le InteractingRoutes.all_wet_counterexample.1,
    fun r hr line => timed_diagonal_lower hr.ac (fun t ht => ⟨hr.states t ht, line t ht⟩)
      hr.start hr.hit hr.finish hr.finite⟩
  have fail := h.state_test 1 (by constructor <;> norm_num) (1, 0) (by norm_num [domain])
  rw [diagonalPotential, Potential.linear_timePart] at fail
  norm_num [Fin.sum_univ_succ, diagonalTest, cells, square, east, west, zeroFaces,
    Cell.mass, Faces.net, Cell.quadratic, PhaseLift.cellQuadratic, Faces.meanSq, Cell.faces] at fail

end Staged

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.PotentialLower
