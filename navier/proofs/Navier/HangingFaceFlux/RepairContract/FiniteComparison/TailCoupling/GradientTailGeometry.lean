import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair.Metric
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalParity

/-! The hanging-interface pairing in the physical growing-height Legendre convention. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.GradientTailGeometry

noncomputable section
open Polynomial MeasureTheory RectangularSweep
open RectangularSweep.Reflection (square)
open DegreeEdgeTraceRepair (coarsePair)

/-- The polynomial whose evaluation is the registered mode `Pₙ(2t-1)`. -/
def leg (n : ℕ) : ℝ[X] := ((-1 : ℝ)^n) • DegreeEdgeTraceRepair.mode n

theorem leg_eval (n : ℕ) (t : ℝ) : (leg n).eval t = RangeCertificate.mode n t := by
  have h := DirectionalParity.mode_mirror n (1-t)
  simpa [leg, RangeCertificate.mode, DegreeEdgeTraceRepair.mode] using h.symm

/-- Top coefficient relative to the registered (growing-height) polynomial. -/
def top (p : ℕ) (f : ℝ[X]) : ℝ := ((-1 : ℝ)^p) * DegreeEdgeTraceRepair.topCoefficient p f

/-- The two real polynomial restrictions of the very same intact coarse trace. -/
theorem both_half_top (p : ℕ) {w : ℝ[X]} (hw : w ∈ degreeLE ℝ p) :
    top p (DegreeEdgeTraceRepair.restrict w).1 = (1/2 : ℝ)^p * top p w ∧
    top p (DegreeEdgeTraceRepair.restrict w).2 = (1/2 : ℝ)^p * top p w := by
  obtain ⟨hl,hu⟩ := DegreeEdgeTraceRepair.restrict_top p hw
  simp only [top, hl, hu, DegreeEdgeTraceRepair.scale]
  constructor <;> ring

private theorem sign_sq (n : ℕ) : ((-1 : ℝ)^n)^2 = 1 := by
  rw [pow_right_comm]
  norm_num

private theorem leg_degree (i : ℕ) : (leg i).natDegree = i := by
  simp [leg, natDegree_smul, DegreeEdgeTraceRepair.mode_natDegree]

private theorem leg_orthogonal (i : ℕ) {q : ℝ[X]} (hq : q ∈ degreeLT ℝ i) :
    coarsePair (leg i) q = 0 := by
  simp [leg, DegreeEdgeTraceRepair.mode_orthogonal i hq]

private theorem leg_mass (i : ℕ) : coarsePair (leg i) (leg i) = 1/(2*(i:ℝ)+1) := by
  simp only [leg, map_smul, LinearMap.smul_apply, smul_eq_mul, DegreeEdgeTraceRepair.mode_mass]
  rw [← mul_assoc, ← sq, sign_sq, one_mul]

private theorem leg_top_gram (p : ℕ) (j : Fin (p+1)) : coarsePair (leg p) (leg j) =
    if j = Fin.last p then 1/(2*(p:ℝ)+1) else 0 := by
  split_ifs with h
  · subst j
    exact leg_mass p
  · apply leg_orthogonal
    apply mem_degreeLT.mpr
    by_cases hz : leg (j:ℕ) = 0
    · simp [hz]
    apply (natDegree_lt_iff_degree_lt hz).mp
    rw [leg_degree]
    have hn : j.val ≠ p := fun hh => h (Fin.ext hh)
    omega

/-- Axial polynomials indexed by the tangential Legendre modes of one scalar cell. -/
abbrev Modes (p : ℕ) := Fin (p+1) → ℝ[X]

/-- Scalar trace at a fixed axial reference coordinate. -/
def tracePoly {p : ℕ} (a : Modes p) (s : ℝ) : ℝ[X] := ∑ j, (a j).eval s • leg j

private theorem trace_degree {p : ℕ} (a : Modes p) (s : ℝ) : tracePoly a s ∈ degreeLE ℝ p := by
  apply (degreeLE ℝ p).sum_mem
  intro j _
  apply (degreeLE ℝ p).smul_mem
  exact mem_degreeLE.mpr (degree_le_of_natDegree_le ((leg_degree j).le.trans (by omega)))

theorem top_trace {p : ℕ} (a : Modes p) (s : ℝ) : top p (tracePoly a s) = (a (Fin.last p)).eval s := by
  classical
  unfold top tracePoly DegreeEdgeTraceRepair.topCoefficient
  rw [finsetSum_coeff, Finset.sum_eq_single (Fin.last p)]
  · simp only [coeff_smul, smul_eq_mul, Fin.val_last, leg, DegreeEdgeTraceRepair.mode_coeff_self]
    field_simp [DegreeEdgeTraceRepair.mode_lc_ne p]
    linear_combination (a (Fin.last p)).eval s * (sign_sq p)
  · intro j _ hj
    rw [coeff_smul, coeff_eq_zero_of_natDegree_lt]
    · simp
    · rw [leg_degree]
      have hn : j.val ≠ p := fun hh => hj (Fin.ext hh)
      omega
  · simp

/-- Only vertical scalar traces enter this pairing. Sweep cells 1,2 lie below cells 4,3. -/
structure VerticalGluing {p : ℕ} (a : Cell → Modes p) : Prop where
  west : tracePoly (a 0) 0 = 0
  eastLower : tracePoly (a 2) 1 = 0
  eastUpper : tracePoly (a 3) 1 = 0
  ordinaryLower : tracePoly (a 1) 1 = tracePoly (a 2) 0
  ordinaryUpper : tracePoly (a 4) 1 = tracePoly (a 3) 0
  hangingLower : tracePoly (a 1) 0 = (DegreeEdgeTraceRepair.restrict (tracePoly (a 0) 1)).1
  hangingUpper : tracePoly (a 4) 0 = (DegreeEdgeTraceRepair.restrict (tracePoly (a 0) 1)).2

private theorem endpoint_sum {p : ℕ} (a : Cell → Modes p) (glue : VerticalGluing a) (t : ℝ) :
    (∑ c, (if c=0 then 1 else t) * (((a c (Fin.last p)).eval 1)^2 - ((a c (Fin.last p)).eval 0)^2)) =
      (1 - 2*t*(1/4 : ℝ)^p) * ((a 0 (Fin.last p)).eval 1)^2 := by
  let f (c : Cell) (s : ℝ) := (a c (Fin.last p)).eval s
  have hz : top p 0 = 0 := by simp [top, DegreeEdgeTraceRepair.topCoefficient]
  have west : f 0 0 = 0 := (top_trace (a 0) 0).symm.trans ((congrArg (top p) glue.west).trans hz)
  have eastL : f 2 1 = 0 := (top_trace (a 2) 1).symm.trans ((congrArg (top p) glue.eastLower).trans hz)
  have eastU : f 3 1 = 0 := (top_trace (a 3) 1).symm.trans ((congrArg (top p) glue.eastUpper).trans hz)
  have midL : f 1 1 = f 2 0 := by simpa only [f, top_trace] using congrArg (top p) glue.ordinaryLower
  have midU : f 4 1 = f 3 0 := by simpa only [f, top_trace] using congrArg (top p) glue.ordinaryUpper
  have halves := both_half_top p (trace_degree (a 0) 1)
  have inL : f 1 0 = (1/2 : ℝ)^p * f 0 1 := by
    simpa only [f, top_trace] using (congrArg (top p) glue.hangingLower).trans halves.1
  have inU : f 4 0 = (1/2 : ℝ)^p * f 0 1 := by
    simpa only [f, top_trace] using (congrArg (top p) glue.hangingUpper).trans halves.2
  change (∑ c : Fin 5, (if c=0 then 1 else t) * ((f c 1)^2-(f c 0)^2)) = _
  rw [Fin.sum_univ_five]
  change 1*((f 0 1)^2-(f 0 0)^2) + t*((f 1 1)^2-(f 1 0)^2) +
      t*((f 2 1)^2-(f 2 0)^2) + t*((f 3 1)^2-(f 3 0)^2) +
      t*((f 4 1)^2-(f 4 0)^2) = (1-2*t*(1/4:ℝ)^p)*(f 0 1)^2
  rw [west, eastL, eastU, midL, midU, inL, inU, mul_pow,
    show ((1/2:ℝ)^p)^2 = (1/4:ℝ)^p from (DegreeEdgeTraceRepair.scale_powers p).1]
  ring

/-- Signed endpoint sum in the physical normal metric of the original squares. -/
theorem normal_endpoint_sum {p : ℕ} (a : Cell → Modes p) (glue : VerticalGluing a) :
    (∑ c, (square c).side * (((a c (Fin.last p)).eval 1)^2 - ((a c (Fin.last p)).eval 0)^2)) =
      (1 - (1/4 : ℝ)^p) * ((a 0 (Fin.last p)).eval 1)^2 := by
  have h c : (square c).side = if c=0 then (1:ℝ) else 1/2 := by fin_cases c <;> norm_num [square]
  simp_rw [h]
  simpa using endpoint_sum a glue (1/2)

/-- Product of reference polynomials evaluated on this particular physical square. -/
def cellProduct (c : Cell) (f g : ℝ[X]) (z : ℂ) : ℝ :=
  f.eval ((z.re-(square c).left)/(square c).side) *
    g.eval ((z.im-(square c).bottom)/(square c).side)

private theorem continuous_cellProduct (c : Cell) (f g : ℝ[X]) : Continuous (cellProduct c f g) :=
  (f.continuous.comp ((Complex.continuous_re.sub continuous_const).div_const _)).mul
    (g.continuous.comp ((Complex.continuous_im.sub continuous_const).div_const _))

private theorem local_integral (f : ℝ → ℝ) (a h : ℝ) (hh : h ≠ 0) :
    (∫ x in a..a+h, f ((x-a)/h)) = h * ∫ x in (0:ℝ)..1, f x := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => f (x/h)) a,
    sub_self, add_sub_cancel_left, intervalIntegral.integral_comp_div f hh,
    zero_div, div_self hh, smul_eq_mul]

private theorem product_pair (c : Cell) (f g u v : ℝ[X]) :
    (∫ z in (square c).cell, cellProduct c f g z * cellProduct c u v z) =
      (square c).side^2 * coarsePair f u * coarsePair g v := by
  let X := fun x : ℝ => f.eval x * u.eval x
  let Y := fun y : ℝ => g.eval y * v.eval y
  have h (z : ℂ) : cellProduct c f g z * cellProduct c u v z =
      X ((z.re-(square c).left)/(square c).side) * Y ((z.im-(square c).bottom)/(square c).side) := by
    unfold cellProduct X Y
    ring
  simp_rw [h]
  rw [(square c).integral_separated (fun x => X ((x-(square c).left)/(square c).side))
    (fun y => Y ((y-(square c).bottom)/(square c).side))]
  unfold FrozenTrace.Square.right FrozenTrace.Square.top
  rw [local_integral _ _ _ (square c).side_pos.ne', local_integral _ _ _ (square c).side_pos.ne']
  change ((square c).side*coarsePair f u)*((square c).side*coarsePair g v) = _
  ring

private theorem product_sum_pair {ι : Type*} [Fintype ι] (c : Cell)
    (f g : ℝ[X]) (u v : ι → ℝ[X]) :
    (∫ z in (square c).cell, cellProduct c f g z * ∑ j, cellProduct c (u j) (v j) z) =
      ∑ j, (square c).side^2 * coarsePair f (u j) * coarsePair g (v j) := by
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ => product_pair c f g (u j) (v j)
  · exact fun j _ => (square c).integrable_cell
      (((continuous_cellProduct c f g).mul (continuous_cellProduct c (u j) (v j))).continuousOn)

private theorem paired_derivative (f : ℝ[X]) :
    coarsePair f f.derivative = ((f.eval 1)^2 - (f.eval 0)^2)/2 := by
  have hd (x : ℝ) : HasDerivAt (fun t => (1/2 : ℝ)*(f.eval t)^2)
      (f.eval x * f.derivative.eval x) x := by
    have h := ((f.hasDerivAt x).mul (f.hasDerivAt x)).const_mul (1/2 : ℝ)
    rw [show f.eval x*f.derivative.eval x = (1/2:ℝ) *
        (f.derivative.eval x * f.eval x + f.eval x * f.derivative.eval x) by ring]
    simpa only [pow_two, Pi.mul_apply] using h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((f.continuous.mul f.derivative.continuous).intervalIntegrable (μ := volume) (0:ℝ) 1)
  change (∫ t in (0:ℝ)..1, f.eval t*f.derivative.eval t) = _
  rw [h]
  ring

private theorem higher_derivative_orthogonal (p : ℕ) (j : Fin (p+1)) :
    coarsePair (leg (p+1)) (leg j).derivative = 0 := by
  apply leg_orthogonal
  apply mem_degreeLT.mpr
  by_cases hz : (leg j).derivative = 0
  · simp [hz]
  apply (natDegree_lt_iff_degree_lt hz).mp
  have h := natDegree_derivative_le (leg j)
  rw [leg_degree] at h
  omega

/-- Physical gradient of the scalar tensor expansion: the factor `1/h` belongs in both components. -/
def gradientValue {p : ℕ} (c : Cell) (a : Modes p) (z : ℂ) : ℂ :=
  ⟨(∑ j, cellProduct c (a j).derivative (leg j) z)/(square c).side,
   (∑ j, cellProduct c (a j) (leg j).derivative z)/(square c).side⟩

/-- The two exterior tangential modes created by the centered coordinate multiplier. -/
def leakageValue {p : ℕ} (c : Cell) (a : Modes p) (z : ℂ) : ℂ :=
  let f := a (Fin.last p)
  ⟨(p:ℝ)/2 * cellProduct c f (leg p) z,
    -((p:ℝ)+1)/(4*(2*(p:ℝ)+1)) * cellProduct c f.derivative (leg (p+1)) z⟩

/-- Actual integral on the original square. Tangential orthogonality removes the entire
second component. Integration of the axial derivative leaves one physical side factor. -/
theorem cell_pair {p : ℕ} (c : Cell) (a : Modes p) :
    (∫ z in (square c).cell, inner ℝ (leakageValue c a z) (gradientValue c a z)) =
      (square c).side * (p:ℝ)/(4*(2*(p:ℝ)+1)) *
        (((a (Fin.last p)).eval 1)^2-((a (Fin.last p)).eval 0)^2) := by
  classical
  let f := a (Fin.last p)
  let x := fun z => cellProduct c f (leg p) z *
    ∑ j, cellProduct c (a j).derivative (leg j) z
  let y := fun z => cellProduct c f.derivative (leg (p+1)) z *
    ∑ j, cellProduct c (a j) (leg j).derivative z
  let h := (square c).side
  have hy : (∫ z in (square c).cell, y z) = 0 := by
    change (∫ z in (square c).cell, cellProduct _ _ _ z * _) = _
    rw [product_sum_pair c f.derivative (leg (p+1)) a (fun j => (leg j).derivative)]
    simp [higher_derivative_orthogonal]
  have hx : (∫ z in (square c).cell, x z) =
      h^2 * coarsePair f f.derivative * (1/(2*(p:ℝ)+1)) := by
    change (∫ z in (square c).cell, cellProduct _ _ _ z * _) = _
    rw [product_sum_pair c f (leg p) (fun j => (a j).derivative) (fun j => leg j)]
    simp only [leg_top_gram, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  have hinner (z : ℂ) : inner ℝ (leakageValue c a z) (gradientValue c a z) =
      ((p:ℝ)/(2*h)) * x z - (((p:ℝ)+1)/(4*(2*(p:ℝ)+1)*h)) * y z := by
    simp [leakageValue, gradientValue, Complex.inner, Complex.mul_re, x, y, h, f]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have cx : Continuous x := (continuous_cellProduct ..).mul
    (continuous_finsetSum _ fun j _ => continuous_cellProduct ..)
  have cy : Continuous y := (continuous_cellProduct ..).mul
    (continuous_finsetSum _ fun j _ => continuous_cellProduct ..)
  simp_rw [hinner]
  rw [integral_sub ((square c).integrable_cell (cx.const_mul _).continuousOn)
      ((square c).integrable_cell (cy.const_mul _).continuousOn),
    integral_const_mul, integral_const_mul, hx, hy, mul_zero, sub_zero, paired_derivative]
  have hpos : h ≠ 0 := (square c).side_pos.ne'
  dsimp only [f,h] at *
  field_simp
  ring

/-- A physical pairing theorem with only a.e. field representatives and the vertical trace
equalities as inputs. The five individual signed pairings are proved by integration. -/
theorem physical_pair {p : ℕ} (a : Cell → Modes p) (glue : VerticalGluing a)
    (e g : RangeCertificate.PatchField)
    (he : ∀ c, ⇑(e c) =ᵐ[volume.restrict (square c).cell] leakageValue c (a c))
    (hg : ∀ c, ⇑(g c) =ᵐ[volume.restrict (square c).cell] gradientValue c (a c)) :
    inner ℝ e g = (p:ℝ)/(4*(2*(p:ℝ)+1)) * (1-(1/4:ℝ)^p) *
      ((a 0 (Fin.last p)).eval 1)^2 := by
  rw [PiLp.inner_apply]
  have hc c : inner ℝ (e c) (g c) = (square c).side * (p:ℝ)/(4*(2*(p:ℝ)+1)) *
      (((a c (Fin.last p)).eval 1)^2-((a c (Fin.last p)).eval 0)^2) := by
    rw [L2.inner_def, ← cell_pair c (a c)]
    apply integral_congr_ae
    filter_upwards [he c,hg c] with z h1 h2
    rw [h1,h2]
  simp_rw [hc]
  have hs := normal_endpoint_sum a glue
  calc
    _ = ((p:ℝ)/(4*(2*(p:ℝ)+1))) * ∑ c, (square c).side *
        (((a c (Fin.last p)).eval 1)^2-((a c (Fin.last p)).eval 0)^2) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [hs]; ring

open RangeCertificate
open SelectedBand.FiveCell (trial cutoff)
open SelectedBand.WeightedPatch (bump coeff)
open DirectionalSpectralMass (centeredCutoff coarseTopRiesz coarseTopSlot)

local instance (k : ℕ) : FiniteDimensional ℝ (trial k) := LinearMap.finiteDimensional_range _

/-- Linearity lifts the exact exterior column theorem to every real physical trial field.
Subtracting the centering constant contributes no exterior component. -/
theorem exterior_evaluate (k : ℕ) (x : Slot k → ℝ) :
    (trial k)ᗮ.starProjection (centeredCutoff (evaluate k x)) =
      ∑ s, (x s * (coeff s : ℝ)) • basisField (bump s) := by
  have hn : evaluate k x ∈ trial k := ⟨x, rfl⟩
  change (trial k)ᗮ.starProjection (cutoff (evaluate k x) - (3/4:ℝ) • evaluate k x) = _
  rw [map_sub, map_smul, (trial k).starProjection_orthogonal_apply_eq_zero hn, smul_zero, sub_zero]
  simp only [evaluate, Fintype.linearCombination_apply, map_sum, map_smul,
    SelectedBand.WeightedPatch.column_projection, smul_smul]

/-- Exterior Legendre edge multiplier in physical coordinates on the original square. -/
def edgeStep (c : Cell) (n : ℕ) : ℝ :=
  (square c).side * ((n:ℝ)+1)/(4*(2*(n:ℝ)+1))

private theorem step_x {k : ℕ} (c : Cell) (i : Fin (k+2)) (j : Fin (k+1)) :
    (coeff (c,(Sum.inl (i,j) : Component k)) : ℝ) =
      if j = Fin.last k then edgeStep c k else 0 := by
  have hw : (↑(if c=0 then (1:ℚ) else 1/2) : ℝ) = (square c).side := by
    fin_cases c <;> norm_num [square]
  change (↑(if j.val = k then SelectedBand.CoordinateEdge.edge
      (-(if c=0 then (1:ℚ) else 1/2)) j.val else 0) : ℝ) = _
  by_cases h : j.val = k
  · have hj : j = Fin.last k := Fin.ext h
    rw [if_pos h, if_pos hj, h, SelectedBand.CoordinateEdge.edge, edgeStep]
    push_cast
    rw [hw]
    ring
  · have hj : j ≠ Fin.last k := fun he => h (congrArg Fin.val he)
    simp [h,hj]

private theorem step_y {k : ℕ} (c : Cell) (i : Fin (k+1)) (j : Fin (k+2)) :
    (coeff (c,(Sum.inr (i,j) : Component k)) : ℝ) =
      if j = Fin.last (k+1) then edgeStep c (k+1) else 0 := by
  have hw : (↑(if c=0 then (1:ℚ) else 1/2) : ℝ) = (square c).side := by
    fin_cases c <;> norm_num [square]
  change (↑(if j.val = k+1 then SelectedBand.CoordinateEdge.edge
      (-(if c=0 then (1:ℚ) else 1/2)) j.val else 0) : ℝ) = _
  by_cases h : j.val = k+1
  · have hj : j = Fin.last (k+1) := Fin.ext h
    rw [if_pos h, if_pos hj, h, SelectedBand.CoordinateEdge.edge, edgeStep]
    push_cast
    rw [hw]
    ring
  · have hj : j ≠ Fin.last (k+1) := fun he => h (congrArg Fin.val he)
    simp [h,hj]

/-- Axial traces of the top tangential row of each registered vector component. -/
def topX {k : ℕ} (x : Slot k → ℝ) (c : Cell) (s : ℝ) : ℝ :=
  ∑ i : Fin (k+2), x (c,.inl (i,Fin.last k)) * (leg i).eval s

def topY {k : ℕ} (x : Slot k → ℝ) (c : Cell) (s : ℝ) : ℝ :=
  ∑ i : Fin (k+1), x (c,.inr (i,Fin.last (k+1))) * (leg i).eval s

private theorem terminal_sum {k : ℕ} (x : Slot k → ℝ) (c : Cell) (z : ℂ) :
    let s := (z.re-(square c).left)/(square c).side
    let t := (z.im-(square c).bottom)/(square c).side
    (∑ d : Component k, (x (c,d)*(coeff (c,d) : ℝ)) • cellMode c (bump (c,d)).2 z) =
      (⟨edgeStep c k * topX x c s * (leg (k+1)).eval t,
        edgeStep c (k+1) * topY x c s * (leg (k+2)).eval t⟩ : ℂ) := by
  dsimp only
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, step_x, step_y, mul_ite, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  dsimp only [bump,cellMode,componentAxis,degrees,Fin.val_succ,Fin.val_castSucc,Fin.val_last]
  simp only [smul_smul, ← Finset.sum_smul, topX, topY, leg_eval]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  all_goals
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem modal_field_cell {k r : ℕ} (x : Slot k → ℝ) (m : Component k → Component r)
    (c : Cell) :
    ⇑((∑ s : Slot k, x s • basisField (s.1,m s.2)) c)
        =ᵐ[volume.restrict (square c).cell] fun z => ∑ d, x (c,d) • cellMode c (m d) z := by
  classical
  have hc : (∑ s : Slot k, x s • basisField (s.1,m s.2)) c =
      ∑ d : Component k, x (c,d) • basisField (c,m d) c := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single c]
    · intro c' _ hh
      apply Finset.sum_eq_zero
      intro d _
      rw [basisField_off_cell _ (show c ≠ (c',m d).1 from Ne.symm hh), smul_zero]
    · simp
  rw [hc]
  have hm : ∀ᵐ z ∂volume.restrict (square c).cell, ∀ d : Component k,
      ((x (c,d) • basisField (c,m d) c : Reflection.V c) : ℂ → ℂ) z =
        x (c,d) • cellMode c (m d) z := by
    rw [Filter.eventually_all]
    intro d
    have hb := basisField_on_cell (c,m d)
    change ⇑(basisField (c,m d) c) =ᵐ[_] cellMode c (m d) at hb
    filter_upwards [Lp.coeFn_smul (x (c,d)) (basisField (c,m d) c),hb] with z h₁ h₂
    simpa only [Pi.smul_apply, h₂] using h₁
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun d => x (c,d) • basisField (c,m d) c),hm] with z hsum hz
  rw [hsum]
  exact Finset.sum_congr rfl (fun d _ => hz d)

/-- The actual cutoff projection on every cell is determined by only its two terminal
native rows. The formula uses each original physical side and its two different caps. -/
theorem exterior_cell {k : ℕ} (x : Slot k → ℝ) (c : Cell) :
    ⇑(((trial k)ᗮ.starProjection (centeredCutoff (evaluate k x))) c)
      =ᵐ[volume.restrict (square c).cell] fun z =>
        let s := (z.re-(square c).left)/(square c).side
        let t := (z.im-(square c).bottom)/(square c).side
        (⟨edgeStep c k * topX x c s * (leg (k+1)).eval t,
          edgeStep c (k+1) * topY x c s * (leg (k+2)).eval t⟩ : ℂ) := by
  rw [exterior_evaluate]
  have h := modal_field_cell (fun s : Slot k => x s * (coeff s : ℝ))
    (fun d => (bump (c,d)).2) c
  filter_upwards [h] with z hz
  exact hz.trans (terminal_sum x c z)

/-- Terminal coefficients of a rotated scalar stream, expressed in modal rather than
projected-field coordinates. The first coefficient comes from vertical differentiation and
the second is the negative physical axial derivative. -/
structure TopRows {k : ℕ} (x : Slot k → ℝ) (a : Cell → Modes (k+1)) : Prop where
  first : ∀ c s, topX x c s = 2*(2*(k:ℝ)+1)/(square c).side * (a c (Fin.last (k+1))).eval s
  second : ∀ c s, topY x c s = -(a c (Fin.last (k+1))).derivative.eval s/(square c).side

theorem leakage_of_topRows {k : ℕ} {x : Slot k → ℝ} {a : Cell → Modes (k+1)} (rows : TopRows x a) (c : Cell) :
    ⇑(((trial k)ᗮ.starProjection (centeredCutoff (evaluate k x))) c)
      =ᵐ[volume.restrict (square c).cell] leakageValue c (a c) := by
  filter_upwards [exterior_cell x c] with z hz
  rw [hz]
  dsimp only
  rw [rows.first,rows.second]
  apply Complex.ext <;>
    simp only [leakageValue,cellProduct,edgeStep,Nat.cast_add,Nat.cast_one] <;>
    field_simp [(square c).side_pos.ne']
  all_goals ring

/-- All local leakage coefficients are supplied by the physical projection theorem.
Only the terminal stream-row identities and the scalar gradient representative enter. -/
theorem projected_pair {k : ℕ} (x : Slot k → ℝ) (a : Cell → Modes (k+1))
    (glue : VerticalGluing a) (rows : TopRows x a) (g : PatchField)
    (hg : ∀ c, ⇑(g c) =ᵐ[volume.restrict (square c).cell] gradientValue c (a c)) :
    inner ℝ ((trial k)ᗮ.starProjection (centeredCutoff (evaluate k x))) g =
      ((k+1:ℕ):ℝ)/(4*(2*((k+1:ℕ):ℝ)+1)) * (1-(1/4:ℝ)^(k+1)) *
        ((a 0 (Fin.last (k+1))).eval 1)^2 :=
  physical_pair a glue _ g (leakage_of_topRows rows) hg

/-- In growing-height orientation the leading monomial coefficient of `Lₙ` is the
positive central binomial coefficient. -/
private theorem top_eq_coeff (n : ℕ) (q : ℝ[X]) : top n q = q.coeff n / n.centralBinom := by
  have hc : (DegreeEdgeTraceRepair.mode n).leadingCoeff = (-1:ℝ)^n * (n.centralBinom:ℝ) := by
    rw [← DegreeEdgeTraceRepair.mode_coeff_self, DegreeEdgeTraceRepair.mode, coeff_map,
      PhysicalRTk.coeff_legendre_self]
    simp [Nat.centralBinom,two_mul]
  rw [top, DegreeEdgeTraceRepair.topCoefficient, hc]
  have hn : (n.centralBinom:ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero n
  field_simp [hn]

/-- Top coefficient of the physical tangential derivative, including its sign. -/
theorem top_derivative (k : ℕ) (q : ℝ[X]) :
    top k q.derivative = 2*(2*(k:ℝ)+1)*top (k+1) q := by
  rw [top_eq_coeff,top_eq_coeff,coeff_derivative]
  have hr : ((k:ℝ)+1) * ((k+1).centralBinom:ℝ) = 2*(2*(k:ℝ)+1)*(k.centralBinom:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have h₀ : (k.centralBinom:ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero k
  have h₁ : ((k+1).centralBinom:ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero (k+1)
  field_simp [h₀,h₁]
  linear_combination (q.coeff (k+1)) * hr

private theorem top_smul (n : ℕ) (r : ℝ) (q : ℝ[X]) : top n (r • q) = r * top n q := by
  simp [top_eq_coeff, mul_div_assoc]

/-- Full vector coefficient rows, evaluated as polynomials in the axial coordinate. -/
def axialX {k : ℕ} (x : Slot k → ℝ) (c : Cell) (j : Fin (k+1)) : ℝ[X] :=
  ∑ i : Fin (k+2), x (c,.inl (i,j)) • leg i

def axialY {k : ℕ} (x : Slot k → ℝ) (c : Cell) (j : Fin (k+2)) : ℝ[X] :=
  ∑ i : Fin (k+1), x (c,.inr (i,j)) • leg i

/-- Exact local polynomial meaning of being the rotated gradient of the represented
scalar. No coefficient of the probe or its leakage is prescribed separately. -/
structure RotatedStream {k : ℕ} (x : Slot k → ℝ) (a : Cell → Modes (k+1)) : Prop where
  vertical : ∀ c s, (square c).side • tracePoly (axialX x c) s = (tracePoly (a c) s).derivative
  horizontal : ∀ c s, (square c).side • tracePoly (axialY x c) s =
    -tracePoly (fun j => (a c j).derivative) s

theorem RotatedStream.topRows {k : ℕ} {x : Slot k → ℝ} {a : Cell → Modes (k+1)}
    (hs : RotatedStream x a) : TopRows x a := by
  constructor
  · intro c s
    have h := congrArg (top k) (hs.vertical c s)
    rw [top_smul, top_trace, top_derivative, top_trace] at h
    have hx : (axialX x c (Fin.last k)).eval s = topX x c s := by
      simp [axialX,topX,eval_finsetSum]
    rw [hx] at h
    field_simp [(square c).side_pos.ne']
    linear_combination h
  · intro c s
    have h := congrArg (top (k+1)) (hs.horizontal c s)
    rw [top_smul, top_trace, show ∀ q : ℝ[X], top (k+1) (-q) = -top (k+1) q from
      fun q => by simp [top_eq_coeff, neg_div],top_trace] at h
    have hy : (axialY x c (Fin.last (k+1))).eval s = topY x c s := by
      simp [axialY,topY,eval_finsetSum]
    rw [hy] at h
    field_simp [(square c).side_pos.ne']
    linear_combination h

private theorem slot_sum {k : ℕ} (x : Slot k → ℝ) (c : Cell) (z : ℂ) :
    let s := (z.re-(square c).left)/(square c).side
    let t := (z.im-(square c).bottom)/(square c).side
    (∑ d : Component k, x (c,d) • cellMode c d z) =
      (⟨(tracePoly (axialX x c) s).eval t, (tracePoly (axialY x c) s).eval t⟩ : ℂ) := by
  dsimp only
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  apply Complex.ext <;>
    simp only [cellMode,componentAxis,degrees,Complex.add_re,Complex.add_im,Complex.re_sum,
      Complex.im_sum,Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.one_re,Complex.one_im,
      Complex.I_re,Complex.I_im,mul_one,mul_zero,Finset.sum_const_zero,add_zero,zero_add,
      tracePoly,axialX,axialY,eval_finsetSum,eval_smul,leg_eval,Finset.sum_mul]
  all_goals
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

private theorem evaluate_cell {k : ℕ} (x : Slot k → ℝ) (c : Cell) :
    ⇑(evaluate k x c) =ᵐ[volume.restrict (square c).cell] fun z =>
      let s := (z.re-(square c).left)/(square c).side
      let t := (z.im-(square c).bottom)/(square c).side
      (⟨(tracePoly (axialX x c) s).eval t, (tracePoly (axialY x c) s).eval t⟩ : ℂ) := by
  rw [evaluate, Fintype.linearCombination_apply]
  filter_upwards [modal_field_cell x id c] with z hz
  exact hz.trans (slot_sum x c z)

theorem RotatedStream.gradient {k : ℕ} {x : Slot k → ℝ} {a : Cell → Modes (k+1)}
    (hs : RotatedStream x a) (c : Cell) :
    ⇑((Complex.I • evaluate k x) c) =ᵐ[volume.restrict (square c).cell] gradientValue c (a c) := by
  rw [PiLp.smul_apply]
  filter_upwards [Lp.coeFn_smul Complex.I (evaluate k x c),evaluate_cell x c] with z hm hz
  rw [hm, Pi.smul_apply, hz]
  let s := (z.re-(square c).left)/(square c).side
  let t := (z.im-(square c).bottom)/(square c).side
  have hy := congrArg (fun q : ℝ[X] => q.eval t) (hs.horizontal c s)
  have hx := congrArg (fun q : ℝ[X] => q.eval t) (hs.vertical c s)
  simp only [eval_smul, smul_eq_mul, eval_neg, tracePoly, eval_finsetSum,
    derivative_sum, derivative_smul] at hx hy
  apply Complex.ext <;> simp only [gradientValue, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
  · change -(tracePoly (axialY x c) s).eval t =
      (∑ j, (a c j).derivative.eval s * (leg j).eval t)/(square c).side
    rw [eq_div_iff (square c).side_pos.ne']
    simp only [tracePoly,eval_finsetSum,eval_smul,smul_eq_mul]
    linarith only [hy]
  · change (tracePoly (axialX x c) s).eval t =
      (∑ j, (a c j).eval s * (leg j).derivative.eval t)/(square c).side
    rw [eq_div_iff (square c).side_pos.ne']
    simp only [tracePoly,eval_finsetSum,eval_smul,smul_eq_mul]
    linarith only [hx]

/-- The same scalar stream supplies the actual projected leakage and its testing gradient. -/
theorem stream_pair {k : ℕ} (x : Slot k → ℝ) (a : Cell → Modes (k+1))
    (glue : VerticalGluing a) (hs : RotatedStream x a) :
    inner ℝ ((trial k)ᗮ.starProjection (centeredCutoff (evaluate k x))) (Complex.I • evaluate k x) =
      ((k+1:ℕ):ℝ)/(4*(2*((k+1:ℕ):ℝ)+1)) * (1-(1/4:ℝ)^(k+1)) *
        ((a 0 (Fin.last (k+1))).eval 1)^2 :=
  projected_pair x a glue hs.topRows _ hs.gradient

private theorem leg_one (j : ℕ) : (leg j).eval 1 = 1 := by
  rw [leg_eval, RangeCertificate.mode, sub_self, ← coeff_zero_eq_eval_zero, coeff_map,
    coeff_zero_eq_eval_zero, EndpointRecovery.legendre_at_zero, map_one]

/-- Exact source normalization for the orthogonal projection of the registered Riesz vector. -/
theorem native_energy_topX {k : ℕ} (x : Slot k → ℝ)
    (rep : evaluate k x = (nativeSpace k).starProjection (coarseTopRiesz k)) :
    ‖evaluate k x‖^2 = topX x 0 1 / Real.sqrt (2*(k:ℝ)+1) := by
  have hn : evaluate k x ∈ nativeSpace k := rep ▸ (nativeSpace k).starProjection_apply_mem _
  calc
    _ = inner ℝ (evaluate k x) (evaluate k x) := (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ (coarseTopRiesz k) (evaluate k x) := by
      nth_rw 1 [rep]
      rw [(nativeSpace k).inner_starProjection_left_eq_right,
        (nativeSpace k).starProjection_eq_self_iff.mpr hn]
    _ = _ := by
      rw [DirectionalSpectralMass.coarseTopRiesz_pair, ← Finset.sum_div]
      simp [topX, leg_one, coarseTopSlot]

theorem native_stream_energy {k : ℕ} (x : Slot k → ℝ) (a : Cell → Modes (k+1))
    (rep : evaluate k x = (nativeSpace k).starProjection (coarseTopRiesz k))
    (hs : RotatedStream x a) :
    ‖evaluate k x‖^2 = 2 * Real.sqrt (2*(k:ℝ)+1) * (a 0 (Fin.last (k+1))).eval 1 := by
  rw [native_energy_topX x rep, hs.topRows.first 0 1]
  have h : 0 < 2*(k:ℝ)+1 := by positivity
  have hh : (square 0).side = (1:ℝ) := rfl
  rw [hh,div_one,div_eq_iff (Real.sqrt_pos.mpr h).ne']
  linear_combination -2*((a 0 (Fin.last (k+1))).eval 1) * Real.sq_sqrt h.le

/-- The signed source-bound energy form. The only representation evidence is
an actual native coefficient array and a vertically glued polynomial stream rotating to it. -/
theorem native_pair_energy {k : ℕ} (x : Slot k → ℝ) (a : Cell → Modes (k+1))
    (rep : evaluate k x = (nativeSpace k).starProjection (coarseTopRiesz k))
    (glue : VerticalGluing a) (hs : RotatedStream x a) :
    let n := (nativeSpace k).starProjection (coarseTopRiesz k)
    inner ℝ ((trial k)ᗮ.starProjection (centeredCutoff n)) (Complex.I • n) =
      ((k:ℝ)+1)*(1-(1/4:ℝ)^(k+1))/(16*(4*((k:ℝ)+1)^2-1))*‖n‖^4 := by
  dsimp only
  rw [← rep, stream_pair x a glue hs, show ‖evaluate k x‖^4 = (‖evaluate k x‖^2)^2 by ring,
    native_stream_energy x a rep hs, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  push_cast
  rw [show 4*((k:ℝ)+1)^2-1 = (2*(k:ℝ)+1)*(2*((k:ℝ)+1)+1) by ring]
  field_simp [show 2*(k:ℝ)+1 ≠ 0 by positivity, show 2*((k:ℝ)+1)+1 ≠ 0 by positivity]
  ring

private theorem topX_eval {k : ℕ} (x : Slot k → ℝ) (c : Cell) (s : ℝ) :
    (axialX x c (Fin.last k)).eval s = topX x c s := by simp [axialX, topX,eval_finsetSum]

private theorem topY_eval {k : ℕ} (x : Slot k → ℝ) (c : Cell) (s : ℝ) :
    (axialY x c (Fin.last (k+1))).eval s = topY x c s := by simp [axialY, topY,eval_finsetSum]

private theorem axis_gram_zero {n m : ℕ} (h : m < n) : coarsePair (leg n) (leg m) = 0 := by
  apply leg_orthogonal
  apply mem_degreeLT.mpr
  by_cases hz : leg m = 0
  · simp [hz]
  exact (natDegree_lt_iff_degree_lt hz).mp ((leg_degree m).trans_lt h)

/-- For an arbitrary real trial array only its two top tangential rows survive pairing
the exterior part of its cutoff with its own quarter turn. -/
theorem rotated_cell_pair {k : ℕ} (x : Slot k → ℝ) (c : Cell) :
    inner ℝ (((trial k)ᗮ.starProjection (centeredCutoff (evaluate k x))) c) ((Complex.I • evaluate k x) c) =
      -(square c).side^2 * edgeStep c k * coarsePair (axialX x c (Fin.last k))
        (axialY x c (Fin.last (k+1))) / (2*((k+1:ℕ):ℝ)+1) := by
  let X := axialX x c
  let Y := axialY x c
  let f := X (Fin.last k)
  let g := Y (Fin.last (k+1))
  let a := fun z => cellProduct c f (leg (k+1)) z * ∑ j, cellProduct c (Y j) (leg j) z
  let b := fun z => cellProduct c g (leg (k+2)) z * ∑ j, cellProduct c (X j) (leg j) z
  have ha : (∫ z in (square c).cell, a z) =
      (square c).side^2 * coarsePair f g * (1/(2*((k+1:ℕ):ℝ)+1)) := by
    change (∫ z in (square c).cell, cellProduct _ _ _ z * _) = _
    rw [product_sum_pair c f (leg (k+1)) Y (fun j => leg j)]
    simp [leg_top_gram,g]
  have hb : (∫ z in (square c).cell, b z) = 0 := by
    change (∫ z in (square c).cell, cellProduct _ _ _ z * _) = _
    rw [product_sum_pair c g (leg (k+2)) X (fun j => leg j)]
    apply Finset.sum_eq_zero
    intro j _
    rw [axis_gram_zero (show j.val < k+2 by omega),mul_zero]
  have ca : Continuous a := (continuous_cellProduct ..).mul
    (continuous_finsetSum _ fun j _ => continuous_cellProduct ..)
  have cb : Continuous b := (continuous_cellProduct ..).mul
    (continuous_finsetSum _ fun j _ => continuous_cellProduct ..)
  rw [L2.inner_def, PiLp.smul_apply]
  calc
    _ = ∫ z in (square c).cell, -edgeStep c k * a z + edgeStep c (k+1) * b z := by
      apply integral_congr_ae
      filter_upwards [exterior_cell x c,evaluate_cell x c,Lp.coeFn_smul Complex.I (evaluate k x c)]
        with z he hn hJ
      rw [he,hJ,Pi.smul_apply,hn]
      simp only [smul_eq_mul,Complex.inner,Complex.mul_re,Complex.mul_im,Complex.conj_re,
        Complex.conj_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,zero_add,
        a,b,f,g,X,Y,cellProduct,topX_eval,topY_eval,tracePoly,eval_finsetSum,eval_smul]
      ring
    _ = _ := by
      rw [integral_add ((square c).integrable_cell (ca.const_mul _).continuousOn)
        ((square c).integrable_cell (cb.const_mul _).continuousOn),
        integral_const_mul,integral_const_mul,ha,hb]
      dsimp only [f,g,X,Y]
      ring

/-- Reference-coordinate divergence is zero in each original square. The two physical
derivatives have the same `1/h`, so it cancels from the zero equation. -/
def DivergenceFree {k : ℕ} (x : Slot k → ℝ) : Prop :=
  ∀ c s, tracePoly (fun j => (axialX x c j).derivative) s +
    (tracePoly (axialY x c) s).derivative = 0

private theorem divergence_top {k : ℕ} {x : Slot k → ℝ} (hd : DivergenceFree x) (c : Cell) :
    axialY x c (Fin.last (k+1)) =
      (-(1:ℝ)/(2*(2*(k:ℝ)+1))) • (axialX x c (Fin.last k)).derivative := by
  apply Polynomial.funext
  intro s
  have h := congrArg (top k) (hd c s)
  have hadd q r : top k (q+r) = top k q + top k r := by simp [top_eq_coeff,add_div]
  rw [hadd,top_trace,top_derivative,top_trace,top_eq_coeff,coeff_zero,zero_div] at h
  rw [eval_smul,smul_eq_mul]
  field_simp [show 2*(k:ℝ)+1 ≠ 0 by positivity]
  linarith only [h]

/-- A global scalar reconstruction is unnecessary for this pairing. Cell divergence and
the matched vertical normal polynomials alone determine the complete signed result. -/
theorem normal_pair {k : ℕ} (x : Slot k → ℝ) (hd : DivergenceFree x)
    (normal : VerticalGluing (axialX x)) :
    inner ℝ ((trial k)ᗮ.starProjection (centeredCutoff (evaluate k x))) (Complex.I • evaluate k x) =
      ((k:ℝ)+1)*(1-(1/4:ℝ)^(k+1)) /
        (16*(2*(k:ℝ)+1)^2*(2*((k:ℝ)+1)+1)) * (topX x 0 1)^2 := by
  let f := fun c => axialX x c (Fin.last k)
  let A := ((k:ℝ)+1)/(16*(2*(k:ℝ)+1)^2*(2*((k:ℝ)+1)+1))
  have h c : inner ℝ (((trial k)ᗮ.starProjection (centeredCutoff (evaluate k x))) c)
      ((Complex.I • evaluate k x) c) =
        A*((square c).side^3*((f c).eval 1^2-(f c).eval 0^2)) := by
    rw [rotated_cell_pair,divergence_top hd c, map_smul, smul_eq_mul, paired_derivative]
    dsimp [edgeStep,A,f]
    push_cast
    field_simp [show 2*(k:ℝ)+1 ≠ 0 by positivity, show 2*((k:ℝ)+1)+1 ≠ 0 by positivity]
    ring
  have weights c : (square c).side^3 = if c=0 then (1:ℝ) else 1/8 := by
    fin_cases c <;> norm_num [square]
  rw [PiLp.inner_apply]
  simp_rw [h,weights]
  rw [← Finset.mul_sum]
  change A * (∑ c, (if c=0 then 1 else (1/8:ℝ)) *
      (((axialX x c (Fin.last k)).eval 1)^2-((axialX x c (Fin.last k)).eval 0)^2)) = _
  rw [endpoint_sum (axialX x) normal (1/8), topX_eval]
  dsimp only [A]
  rw [pow_succ]
  ring

/-- Direct form for the registered Riesz representer using the native divergence and
normal identities. It requires no scalar test-space surjectivity theorem. -/
theorem native_normal_pair_energy {k : ℕ} (x : Slot k → ℝ)
    (rep : evaluate k x = (nativeSpace k).starProjection (coarseTopRiesz k))
    (hd : DivergenceFree x) (normal : VerticalGluing (axialX x)) :
    let n := (nativeSpace k).starProjection (coarseTopRiesz k)
    inner ℝ ((trial k)ᗮ.starProjection (centeredCutoff n)) (Complex.I • n) =
      ((k:ℝ)+1)*(1-(1/4:ℝ)^(k+1))/(16*(4*((k:ℝ)+1)^2-1))*‖n‖^4 := by
  dsimp only
  rw [← rep,normal_pair x hd normal,show ‖evaluate k x‖^4 = (‖evaluate k x‖^2)^2 by ring,
    native_energy_topX x rep,div_pow (topX x 0 1) (Real.sqrt (2*(k:ℝ)+1)) 2,Real.sq_sqrt (by positivity),
    show 4*((k:ℝ)+1)^2-1 = (2*(k:ℝ)+1)*(2*((k:ℝ)+1)+1) by ring]
  field_simp [show 2*(k:ℝ)+1 ≠ 0 by positivity, show 2*((k:ℝ)+1)+1 ≠ 0 by positivity]

/-- Endpoint matching alone permits the wrong top coefficients. Both independent linear
fits share the exact inherited midpoint value and both exterior endpoint values. -/
theorem independent_linear_fits :
    let w : ℝ[X] := C 6 * X^2 - C 6 * X
    let l : ℝ[X] := C (-3/2) * X
    let u : ℝ[X] := C (-3/2) * (1-X)
    w.eval 0 = 0 ∧ w.eval 1 = 0 ∧ l.eval 0 = w.eval 0 ∧ l.eval 1 = w.eval (1/2) ∧
      u.eval 0 = w.eval (1/2) ∧ u.eval 1 = w.eval 1 ∧ top 2 w = 1 ∧ top 2 l = 0 ∧ top 2 u = 0 := by
  norm_num [top_eq_coeff,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one,Nat.centralBinom,Nat.choose]

/-- At scalar degree two and unit coarse coefficient, losing the half-side weight
changes the endpoint deficit from `15/16` to `7/8`. -/
theorem wrong_face_weight :
    1 - (1/2:ℝ)*((1/2:ℝ)^2)^2 - (1/2:ℝ)*((1/2:ℝ)^2)^2 = 15/16 ∧
    1 - ((1/2:ℝ)^2)^2 - ((1/2:ℝ)^2)^2 = 7/8 := by norm_num

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.GradientTailGeometry
