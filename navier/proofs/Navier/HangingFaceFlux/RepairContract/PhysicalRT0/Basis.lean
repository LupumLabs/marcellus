import Navier.HangingFaceFlux.RepairContract.TargetGap.Fields
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.SplitRT0

/-! Broken RT₀ fields and the continuous tensor Q₂ nodal tests on the physical split square. -/

open MeasureTheory
open scoped BigOperators

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRT0

open TargetGap (Child Field field lo hi)
open FrozenTrace (gradient)
open FiniteComparison (synthesis)
open FiniteComparison.SplitRT0 (coefficientIndex horizontalComponent verticalComponent polynomialValue)

noncomputable section

/-- Map a physical half-interval to the reference interval `[0,1]`. -/
def referenceCoordinate (c : Fin 2) (x : ℝ) : ℝ := 2 * (x - lo c)

/-- The affine RT₀ slope coordinate on a half-interval. -/
def centeredCoordinate (c : Fin 2) (x : ℝ) : ℝ := 2 * referenceCoordinate c x - 1

@[simp] theorem referenceCoordinate_lo (c : Fin 2) : referenceCoordinate c (lo c) = 0 := by
  simp [referenceCoordinate]

@[simp] theorem referenceCoordinate_hi (c : Fin 2) : referenceCoordinate c (hi c) = 1 := by
  unfold referenceCoordinate hi
  ring

@[simp] theorem centeredCoordinate_lo (c : Fin 2) : centeredCoordinate c (lo c) = -1 := by
  simp [centeredCoordinate]

@[simp] theorem centeredCoordinate_hi (c : Fin 2) : centeredCoordinate c (hi c) = 1 := by
  norm_num [centeredCoordinate]

/-- The four coefficients of one child multiply `(1, ξ, 1, η)` in coordinate order. -/
def fluxPiece (u : Fin 16 → ℝ) (c : Child) (z : ℂ) : ℂ :=
  ⟨horizontalComponent u c.1 c.2 (centeredCoordinate c.1 z.re),
    verticalComponent u c.1 c.2 (centeredCoordinate c.2 z.im)⟩

theorem fluxPiece_smooth (u : Fin 16 → ℝ) (c : Child) : ContDiff ℝ 1 (fluxPiece u c) := by
  change ContDiff ℝ 1 (fun z => Complex.equivRealProdCLM.symm (_, _))
  apply Complex.equivRealProdCLM.symm.contDiff.comp
  have hx : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
  have hy : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
  unfold centeredCoordinate referenceCoordinate
  fun_prop

def fluxField (u : Fin 16 → ℝ) : Field :=
  field (fluxPiece u) (fun c => (fluxPiece_smooth u c).continuous)

/-- The actual broken basis in the physical Hilbert product. -/
def fluxBasis (j : Fin 16) : Field := fluxField (Pi.single j 1)

private def fluxEvaluation (c : Child) (z : ℂ) : (Fin 16 → ℝ) →ₗ[ℝ] ℂ where
  toFun u := fluxPiece u c z
  map_add' u v := by
    apply Complex.ext <;> simp [fluxPiece, horizontalComponent, verticalComponent] <;> ring
  map_smul' t u := by
    apply Complex.ext <;>
      simp [fluxPiece, horizontalComponent, verticalComponent, Complex.real_smul, smul_eq_mul] <;>
      ring

private theorem sum_fluxPiece (u : Fin 16 → ℝ) (c : Child) (z : ℂ) :
    (∑ j, u j • fluxPiece (Pi.single j 1) c z) = fluxPiece u c z := by
  change (∑ j, u j • fluxEvaluation c z (Pi.single j 1)) = fluxEvaluation c z u
  calc
    _ = ∑ j, fluxEvaluation c z (Pi.single j (u j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← map_smul]
      congr 1
      ext k
      by_cases h : k = j <;> simp [h]
    _ = _ := by rw [← map_sum, Finset.univ_sum_single]

/-- Coefficient synthesis in the Hilbert product agrees with the cell polynomial. -/
theorem synthesis_fluxBasis (u : Fin 16 → ℝ) :
    synthesis fluxBasis u = fluxField u := by
  refine PiLp.ext fun c => ?_
  have hproj : (synthesis fluxBasis u) c = ∑ j, u j • fluxBasis j c := by
    change (PiLp.projₗ 2 (fun d : Child => Lp ℂ 2 (volume.restrict (TargetGap.box d).cell)) c :
      Field →ₗ[ℝ] _) (∑ j, u j • fluxBasis j) = _
    rw [map_sum]
    simp only [map_smul]
    rfl
  rw [hproj]
  refine Lp.ext ((Lp.coeFn_finsetSum Finset.univ _).trans ?_)
  have hm (j : Fin 16) :
      ⇑(u j • fluxBasis j c) =ᵐ[volume.restrict (TargetGap.box c).cell]
        u j • fluxPiece (Pi.single j 1) c :=
    (Lp.coeFn_smul _ _).trans ((TargetGap.field_ae (fluxPiece (Pi.single j 1))
      (fun d => (fluxPiece_smooth (Pi.single j 1) d).continuous) c).mono
      (fun _ h => congrArg (u j • ·) h))
  have hu : (fluxField u c : ℂ → ℂ) =ᵐ[volume.restrict (TargetGap.box c).cell] fluxPiece u c :=
    TargetGap.field_ae (fluxPiece u) (fun d => (fluxPiece_smooth u d).continuous) c
  filter_upwards [ae_all_iff.2 hm, hu] with z hz hu
  simp only [Finset.sum_apply, hz, Pi.smul_apply, hu, sum_fluxPiece]

/-- Select a local quadratic node when a global node belongs to this child. -/
def onCell {A : Type*} [Zero A] (c : Fin 2) (i : Fin 5) (f : Fin 3 → A) : A :=
  if h : 2 * c.val ≤ i.val ∧ i.val < 2 * c.val + 3 then
    f ⟨i.val - 2 * c.val, by omega⟩
  else 0

/-- Coefficients of the quadratic Lagrange polynomials at `0, 1/2, 1` in the reference coordinate. -/
def referenceNodalCoefficients : Fin 3 → Fin 3 → ℚ :=
  ![![1, -3, 2], ![0, 4, -4], ![0, -1, 2]]

def derivativeCoefficients (p : Fin 3 → ℚ) (i : Fin 2) : ℚ :=
  (i.val + 1 : ℚ) * p i.succ

/-- The polynomial of a global one-dimensional node on the supplied physical child. -/
def nodalPiece (i : Fin 5) (c : Fin 2) (x : ℝ) : ℝ :=
  onCell c i (fun a => polynomialValue (referenceNodalCoefficients a) (referenceCoordinate c x))

/-- Physical derivative of the local nodal polynomial. -/
def nodalSlope (i : Fin 5) (c : Fin 2) (x : ℝ) : ℝ :=
  onCell c i (fun a =>
    2 * polynomialValue (derivativeCoefficients (referenceNodalCoefficients a))
      (referenceCoordinate c x))

theorem nodalPiece_smooth (i : Fin 5) (c : Fin 2) : ContDiff ℝ 1 (nodalPiece i c) := by
  unfold nodalPiece onCell referenceCoordinate polynomialValue
  split <;> fun_prop

theorem nodalSlope_smooth (i : Fin 5) (c : Fin 2) : ContDiff ℝ 1 (nodalSlope i c) := by
  unfold nodalSlope onCell referenceCoordinate polynomialValue
  split <;> fun_prop

/-- The left and right polynomials have the same trace at the joining point. -/
theorem nodalPiece_middle (i : Fin 5) : nodalPiece i 0 (1/2) = nodalPiece i 1 (1/2) := by
  fin_cases i <;>
    norm_num [nodalPiece, onCell, referenceCoordinate, lo, referenceNodalCoefficients,
      polynomialValue, Fin.sum_univ_succ]

private theorem quadratic_hasDerivAt (p : Fin 3 → ℚ) (r : ℝ) :
    HasDerivAt (polynomialValue p) (polynomialValue (derivativeCoefficients p) r) r := by
  have he (x : ℝ) : polynomialValue p x = (p 0 : ℝ) + (p 1 : ℝ) * x + (p 2 : ℝ) * x ^ 2 := by
    norm_num [polynomialValue, Fin.sum_univ_succ]
    ring
  have hd : polynomialValue (derivativeCoefficients p) r = (p 1 : ℝ) + (p 2 : ℝ) * (2 * r) := by
    norm_num [polynomialValue, derivativeCoefficients, Fin.sum_univ_succ]
    ring
  rw [funext he, hd]
  have h₁ := hasDerivAt_const r (p 0 : ℝ)
  have h₂ := hasDerivAt_const_mul (x := r) (p 1 : ℝ)
  have h₃ := (hasDerivAt_pow 2 r).const_mul (p 2 : ℝ)
  simpa [Pi.add_def] using! (h₁.add h₂).add h₃

theorem nodalPiece_hasDerivAt (i : Fin 5) (c : Fin 2) (x : ℝ) :
    HasDerivAt (nodalPiece i c) (nodalSlope i c x) x := by
  unfold nodalPiece nodalSlope onCell
  split_ifs
  · have h : HasDerivAt (referenceCoordinate c) 2 x := by
      have he : referenceCoordinate c = fun y => 2 * y - 2 * lo c := by
        funext y
        unfold referenceCoordinate
        ring
      rw [he]
      exact (hasDerivAt_const_mul (x := x) 2).sub_const _
    simpa [Function.comp_def, mul_comm] using (quadratic_hasDerivAt _ _).comp x h
  · exact hasDerivAt_const x 0

/-- The report drops node `(0,0)` and orders the remaining tensor nodes by `5 * ix + iy`. -/
def testX (i : Fin 24) : Fin 5 := ⟨(i.val + 1) / 5, by omega⟩
def testY (i : Fin 24) : Fin 5 := ⟨(i.val + 1) % 5, by omega⟩

def testPotential (i : Fin 24) (c : Child) (z : ℂ) : ℝ :=
  nodalPiece (testX i) c.1 z.re * nodalPiece (testY i) c.2 z.im

theorem testPotential_smooth (i : Fin 24) (c : Child) : ContDiff ℝ 1 (testPotential i c) :=
  ((nodalPiece_smooth _ _).comp Complex.reCLM.contDiff).mul
    ((nodalPiece_smooth _ _).comp Complex.imCLM.contDiff)

theorem test_gradient_components (i : Fin 24) (c : Child) (z : ℂ) :
    gradient (testPotential i c) z =
      ⟨nodalSlope (testX i) c.1 z.re * nodalPiece (testY i) c.2 z.im,
        nodalPiece (testX i) c.1 z.re * nodalSlope (testY i) c.2 z.im⟩ := by
  have hx := (nodalPiece_hasDerivAt (testX i) c.1 z.re).comp_hasFDerivAt z
    Complex.reCLM.hasFDerivAt
  have hy := (nodalPiece_hasDerivAt (testY i) c.2 z.im).comp_hasFDerivAt z
    Complex.imCLM.hasFDerivAt
  have hd := hx.mul hy
  change HasFDerivAt (testPotential i c) _ z at hd
  apply Complex.ext <;>
    simp [gradient, hd.fderiv, add_apply, smul_apply, smul_eq_mul, mul_comm]

theorem test_gradient_continuous (i : Fin 24) (c : Child) :
    Continuous (gradient (testPotential i c)) := by
  have h := (testPotential_smooth i c).continuous_fderiv (by norm_num)
  change Continuous (fun z => Complex.equivRealProdCLM.symm
    (fderiv ℝ (testPotential i c) z 1, fderiv ℝ (testPotential i c) z Complex.I))
  fun_prop

/-- The actual cellwise gradient of a continuous tensor nodal test. -/
def testGrad (i : Fin 24) : Field :=
  field (fun c => gradient (testPotential i c)) (test_gradient_continuous i)

end

end Navier.HangingFaceFlux.RepairContract.PhysicalRT0
