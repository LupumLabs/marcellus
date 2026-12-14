import Navier.HangingFaceFlux.Volume

/-! Exact assembly and truncated equilibration for the Dirichlet trace of `x³ - 3xy²`. -/

namespace Navier.HangingFaceFluxSource.CubicReconstruction

open InnerProductSpace MeasureTheory Navier.HangingFaceFlux Set

/-- The right side is quadratic, the left its negative, and the two horizontal
sides carry the same odd cubic. -/
structure TraceData where
  sideConstant : ℚ
  sideQuadratic : ℚ
  capLinear : ℚ
  capCubic : ℚ

def data : TraceData := ⟨27, -9, -12, 1⟩

def coordinateMoment (lo hi : ℚ) (n : ℕ) : ℚ :=
  (hi ^ (n + 1) - lo ^ (n + 1)) / (n + 1 : ℕ)

private def xMoment := coordinateMoment (-3) 3
private def yMoment := coordinateMoment (-2) 2

/-- The Gram matrix of the flux basis `(x², -2xy)`, `(y², 0)`. -/
structure Gram where
  firstSquare : ℚ
  cross : ℚ
  secondSquare : ℚ

def gram : Gram where
  firstSquare := xMoment 4 * yMoment 0 + 4 * xMoment 2 * yMoment 2
  cross := xMoment 2 * yMoment 2
  secondSquare := xMoment 0 * yMoment 4

/-- For zero load, the forcing for flux equilibration is the negative boundary
pairing of the prescribed trace with each outward basis normal. -/
def boundaryRhs (g : TraceData) : ℚ × ℚ :=
  (-(18 * (g.sideConstant * yMoment 0 + g.sideQuadratic * yMoment 2) -
      8 * (g.capLinear * xMoment 2 + g.capCubic * xMoment 4)),
    -(2 * (g.sideConstant * yMoment 2 + g.sideQuadratic * yMoment 4)))

def jacobiStep (c : ℚ × ℚ) : ℚ × ℚ :=
  let b := boundaryRhs data
  ((b.1 - gram.cross * c.2) / gram.firstSquare,
    (b.2 - gram.cross * c.1) / gram.secondSquare)

def jacobi (n : ℕ) : ℚ × ℚ := Nat.rec (0, 0) (fun _ c => jacobiStep c) n

def coefficients : ℚ × ℚ := jacobi 8

theorem gram_values :
    gram.firstSquare = 3864 / 5 ∧ gram.cross = 96 ∧ gram.secondSquare = 384 / 5 := by
  norm_num [gram, xMoment, yMoment, coordinateMoment]

theorem boundaryRhs_values : boundaryRhs data = (-10152 / 5, -288 / 5) := by
  apply Prod.ext <;> norm_num [boundaryRhs, data, xMoment, yMoment, coordinateMoment]

theorem coefficients_eq :
    coefficients = (-2014522848 / 671898241, 2014522848 / 671898241) := by
  decide +kernel

noncomputable section

def TraceData.right (g : TraceData) (y : ℝ) : ℝ :=
  (g.sideConstant : ℝ) + (g.sideQuadratic : ℝ) * y ^ 2

def TraceData.left (g : TraceData) (y : ℝ) : ℝ := -g.right y

def TraceData.cap (g : TraceData) (x : ℝ) : ℝ :=
  (g.capLinear : ℝ) * x + (g.capCubic : ℝ) * x ^ 3

/-- Only the values on the four exterior faces enter the Dirichlet problem. -/
def boundary (z : ℂ) : ℝ :=
  if z.re = -3 then data.left z.im
  else if z.re = 3 then data.right z.im
  else if z.im = -2 ∨ z.im = 2 then data.cap z.re
  else 0

private def crossLift (x y : ℝ) : ℝ :=
  (3 - x) / 6 * data.left y + (x + 3) / 6 * data.right y

/-- Interpolate the two vertical sides, then interpolate the remaining trace
defects on the lower and upper sides. -/
def potential (z : ℂ) : ℝ :=
  crossLift z.re z.im +
    (2 - z.im) / 4 * (data.cap z.re - crossLift z.re (-2)) +
    (z.im + 2) / 4 * (data.cap z.re - crossLift z.re 2)

theorem potential_eq (z : ℂ) : potential z = z.re ^ 3 - 3 * z.re * z.im ^ 2 := by
  norm_num [potential, crossLift, TraceData.right, TraceData.left, TraceData.cap, data]
  ring

theorem potential_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n potential := by
  rw [show potential = (fun z => z.re ^ 3 - 3 * z.re * z.im ^ 2) from funext potential_eq]
  have hre : ContDiff ℝ n Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ n Complex.im := Complex.imCLM.contDiff
  exact (hre.pow 3).sub ((contDiff_const.mul hre).mul (him.pow 2))

theorem potential_boundary {z : ℂ}
    (vertical : z.re = -3 ∨ z.re = 3 ∨ z.im = -2 ∨ z.im = 2) :
    potential z = boundary z := by
  rw [potential_eq]
  by_cases left : z.re = -3
  · norm_num [boundary, left, TraceData.left, TraceData.right, data]
    ring
  by_cases right : z.re = 3
  · norm_num [boundary, left, right, TraceData.right, data]
    ring
  have cap : z.im = -2 ∨ z.im = 2 := vertical.resolve_left left |>.resolve_left right
  rcases cap with h | h
  all_goals
    norm_num [boundary, left, right, h, TraceData.cap, data]
    ring

def trialFlux (a b : ℝ) (z : ℂ) : ℂ :=
  ⟨a * z.re ^ 2 + b * z.im ^ 2, -2 * a * z.re * z.im⟩

theorem trialFlux_contDiff (a b : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (trialFlux a b) := by
  change ContDiff ℝ n (Complex.equivRealProdCLM.symm ∘
    fun z : ℂ => (a * z.re ^ 2 + b * z.im ^ 2, -2 * a * z.re * z.im))
  have hre : ContDiff ℝ n Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ n Complex.im := Complex.imCLM.contDiff
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    (((contDiff_const.mul (hre.pow 2)).add (contDiff_const.mul (him.pow 2))).prodMk
      ((contDiff_const.mul hre).mul him))

def equilibrated : ℂ → ℂ := trialFlux (coefficients.1 : ℝ) (coefficients.2 : ℝ)

def epsilon : ℝ := 390625 / 671898241

theorem epsilon_pos : 0 < epsilon := by norm_num [epsilon]

theorem equilibrated_eq :
    equilibrated = trialFlux (-3 * (1 - epsilon)) (3 * (1 - epsilon)) := by
  unfold equilibrated
  rw [coefficients_eq]
  congr 1 <;> norm_num [epsilon]

private theorem integral_even (a b c lo hi : ℝ) :
    (∫ x in lo..hi, a * x ^ 4 + b * x ^ 2 + c) =
      a * ((hi ^ 5 - lo ^ 5) / 5) + b * ((hi ^ 3 - lo ^ 3) / 3) + c * (hi - lo) := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
  all_goals try exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, intervalIntegral.integral_const]
  norm_num [smul_eq_mul]
  ring

/-- Sum the four oriented exterior trace pairings. -/
def boundaryPairing (τ : ℂ → ℂ) : ℝ :=
  (∫ y in (-2 : ℝ)..2, data.right y * (τ ⟨3, y⟩).re - data.left y * (τ ⟨-3, y⟩).re) +
  (∫ x in (-3 : ℝ)..3, data.cap x * ((τ ⟨x, 2⟩).im - (τ ⟨x, -2⟩).im))

private theorem boundaryPairing_trialFlux (a b : ℝ) :
    boundaryPairing (trialFlux a b) = (10152 / 5) * a + (288 / 5) * b := by
  have side (y : ℝ) : data.right y * (trialFlux a b ⟨3, y⟩).re -
      data.left y * (trialFlux a b ⟨-3, y⟩).re =
      (-18 * b) * y ^ 4 + (54 * b - 162 * a) * y ^ 2 + 486 * a := by
    norm_num [TraceData.right, TraceData.left, data, trialFlux]
    ring
  have cap (x : ℝ) : data.cap x * ((trialFlux a b ⟨x, 2⟩).im -
      (trialFlux a b ⟨x, -2⟩).im) =
      (-8 * a) * x ^ 4 + (96 * a) * x ^ 2 + 0 := by
    norm_num [TraceData.cap, data, trialFlux]
    ring
  simp_rw [boundaryPairing, side, cap, integral_even]
  norm_num
  ring

theorem boundaryRhs_eq_pairings :
    ((boundaryRhs data).1 : ℝ) = -boundaryPairing (trialFlux 1 0) ∧
    ((boundaryRhs data).2 : ℝ) = -boundaryPairing (trialFlux 0 1) := by
  rw [boundaryRhs_values, boundaryPairing_trialFlux, boundaryPairing_trialFlux]
  norm_num

theorem gram_quadratic (a b : ℝ) :
    (∫ y in (-2 : ℝ)..2, ∫ x in (-3 : ℝ)..3, ‖trialFlux a b ⟨x, y⟩‖ ^ 2) =
      (gram.firstSquare : ℝ) * a ^ 2 + 2 * (gram.cross : ℝ) * a * b +
        (gram.secondSquare : ℝ) * b ^ 2 := by
  have square (x y : ℝ) : ‖trialFlux a b ⟨x, y⟩‖ ^ 2 =
      a ^ 2 * x ^ 4 + ((2 * a * b + 4 * a ^ 2) * y ^ 2) * x ^ 2 + b ^ 2 * y ^ 4 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [trialFlux, Complex.normSq_apply]
    ring
  have inner (y : ℝ) : (∫ x in (-3 : ℝ)..3, ‖trialFlux a b ⟨x, y⟩‖ ^ 2) =
      (6 * b ^ 2) * y ^ 4 + (18 * (2 * a * b + 4 * a ^ 2)) * y ^ 2 +
        (486 / 5) * a ^ 2 := by
    simp_rw [square, integral_even]
    norm_num
    ring
  obtain ⟨h₁, h₂, h₃⟩ := gram_values
  simp_rw [inner, integral_even, h₁, h₂, h₃]
  norm_num
  ring

private theorem hasDerivAt_vertical {f : ℂ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ f ⟨x, y⟩) :
    HasDerivAt (fun t => f ⟨x, t⟩) (fderiv ℝ f ⟨x, y⟩ Complex.I) y := by
  have base : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have eqLine : (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) = (fun t => ⟨x, t⟩) := by
    funext t
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have along : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
    simpa only [one_mul] using (base.mul_const Complex.I).const_add (x : ℂ)
  rw [eqLine] at along
  exact hf.hasFDerivAt.comp_hasDerivAt y along

theorem trialFlux_divergence (a b : ℝ) (z : ℂ) :
    (fderiv ℝ (trialFlux a b) z 1).re + (fderiv ℝ (trialFlux a b) z Complex.I).im = 0 := by
  have hd : DifferentiableAt ℝ (trialFlux a b) z :=
    (trialFlux_contDiff a b (n := 1)).differentiable one_ne_zero z
  have hre := Complex.reCLM.hasFDerivAt.comp z hd.hasFDerivAt
  have him := Complex.imCLM.hasFDerivAt.comp z hd.hasFDerivAt
  have dx := hasDerivAt_horizontal hre.differentiableAt
  have dy := hasDerivAt_vertical him.differentiableAt
  rw [hre.fderiv] at dx
  rw [him.fderiv] at dy
  have hx : HasDerivAt (fun t => (trialFlux a b ⟨t, z.im⟩).re) (2 * a * z.re) z.re := by
    have pow2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * z.re) z.re := by
      simpa using hasDerivAt_pow 2 z.re
    have derivative := (pow2.const_mul a).add_const (b * z.im ^ 2)
    rw [show a * (2 * z.re) = 2 * a * z.re by ring] at derivative
    exact derivative
  have hy : HasDerivAt (fun t => (trialFlux a b ⟨z.re, t⟩).im) (-2 * a * z.re) z.im := by
    simpa only [trialFlux, id_eq, mul_one] using
      (hasDerivAt_id z.im).const_mul (-2 * a * z.re)
  have heqx : (fderiv ℝ (trialFlux a b) z 1).re = 2 * a * z.re := dx.unique hx
  have heqy : (fderiv ℝ (trialFlux a b) z Complex.I).im = -2 * a * z.re := dy.unique hy
  rw [heqx, heqy]
  ring

theorem potential_flux : physicalFlux 1 potential = trialFlux (-3) 3 := by
  funext z
  have hd : DifferentiableAt ℝ potential z :=
    (potential_contDiff (n := 1)).differentiable one_ne_zero z
  have hx : HasDerivAt (fun t => potential ⟨t, z.im⟩)
      (3 * z.re ^ 2 - 3 * z.im ^ 2) z.re := by
    have pow3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * z.re ^ 2) z.re := by
      simpa using hasDerivAt_pow 3 z.re
    have linear : HasDerivAt (fun x : ℝ => x * (3 * z.im ^ 2)) (3 * z.im ^ 2) z.re := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id z.re).mul_const (3 * z.im ^ 2)
    have line : (fun x => potential ⟨x, z.im⟩) =
        (fun x : ℝ => x ^ 3) - (fun x => x * (3 * z.im ^ 2)) := by
      funext x
      rw [potential_eq]
      change x ^ 3 - 3 * x * z.im ^ 2 = x ^ 3 - x * (3 * z.im ^ 2)
      ring
    rw [line]
    exact pow3.sub linear
  have hy : HasDerivAt (fun t => potential ⟨z.re, t⟩) (-6 * z.re * z.im) z.im := by
    rw [show (fun y => potential ⟨z.re, y⟩) = (fun _ : ℝ => z.re ^ 3) -
      (fun y => (3 * z.re) * y ^ 2) from funext (fun y => potential_eq ⟨z.re, y⟩)]
    have pow2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * z.im) z.im := by
      simpa using hasDerivAt_pow 2 z.im
    have derivative := (hasDerivAt_const z.im (z.re ^ 3)).sub (pow2.const_mul (3 * z.re))
    rwa [show (0 : ℝ) - (3 * z.re) * (2 * z.im) = -6 * z.re * z.im by ring] at derivative
  have heqx := (hasDerivAt_horizontal hd).unique hx
  have heqy := (hasDerivAt_vertical hd).unique hy
  apply Complex.ext
  · change -(1 : ℝ) * fderiv ℝ potential ⟨z.re, z.im⟩ 1 =
      -3 * z.re ^ 2 + 3 * z.im ^ 2
    rw [heqx]
    ring
  · change -(1 : ℝ) * fderiv ℝ potential ⟨z.re, z.im⟩ Complex.I =
      -2 * (-3) * z.re * z.im
    rw [heqy]
    ring

theorem mismatch_eq (z : ℂ) :
    equilibrated z - physicalFlux 1 potential z = trialFlux (3 * epsilon) (-3 * epsilon) z := by
  rw [equilibrated_eq, potential_flux]
  apply Complex.ext <;> simp [trialFlux, Complex.sub_re, Complex.sub_im] <;> ring

/-- The common horizontal polynomial obtained from the represented midpoint. -/
def quadratic (z : ℂ) : ℝ := z.im ^ 2 - z.re ^ 2

theorem midpoint_horizontal (z : ℂ) :
    ((1 / 2 : ℝ) • (physicalFlux 1 potential z + equilibrated z)).re =
      (3 - 3 * epsilon / 2) * quadratic z := by
  rw [equilibrated_eq, potential_flux, Complex.smul_re, Complex.add_re]
  simp only [trialFlux, quadratic, smul_eq_mul]
  ring

private theorem quadratic_harmonic {s : Set ℂ} : HarmonicOnNhd quadratic s := by
  have idAt (z : ℂ) : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
  have poly : HarmonicOnNhd (fun z : ℂ => (z ^ 2).re) s :=
    fun z _ => ((idAt z).pow 2).harmonicAt_re
  have negative : quadratic = -(fun z : ℂ => (z ^ 2).re) := by
    funext z
    simp only [quadratic, Pi.neg_apply, pow_two, Complex.mul_re]
    ring
  rw [negative]
  exact poly.neg

private def basisPotential : Pressure where
  xxx := 1 / 3
  xyy := -1

private theorem basisPotential_contDiff :
    ContDiff ℝ 1 (fun z : ℂ => basisPotential.value z.re z.im) := by
  have same : (fun z : ℂ => basisPotential.value z.re z.im) = (1 / 3 : ℝ) • potential := by
    funext z
    norm_num [basisPotential, Pressure.value, potential_eq, smul_eq_mul]
    ring
  rw [same]
  exact (potential_contDiff (n := 1)).const_smul (1 / 3 : ℝ)

private theorem horizontal_basisPotential :
    horizontalFlux 1 (fun z : ℂ => basisPotential.value z.re z.im) = quadratic := by
  funext z
  have hd := basisPotential_contDiff.differentiable one_ne_zero z
  have dx := (hasDerivAt_horizontal hd).unique (basisPotential.hasDerivAt_x z.re z.im)
  change -(1 : ℝ) * fderiv ℝ (fun z : ℂ => basisPotential.value z.re z.im)
    ⟨z.re, z.im⟩ 1 = quadratic z
  rw [dx]
  norm_num [basisPotential, quadratic]
  ring

private theorem basis_row_numerator :
    upperNumerator (pressureMeans (fun z : ℂ => basisPotential.value z.re z.im) 1) = -8 / 3 := by
  rw [pressureMeans_polynomial, trueSquareMeans_eq _ one_pos]
  norm_num [upperNumerator, squareMeansAt, onFiveSquares, Pressure.boxMoment, basisPotential,
    momentOne, momentTwo, momentThree]

/-- Integrate the reconstructed horizontal polynomial against the defect
weight. Only its own harmonic disk average and row-primitive moment enter. -/
theorem defectWeight_quadratic_integral :
    (∫ z, upperDefectWeight 1 (1 / 2) z * quadratic z) = 2 / 3 := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have radial :
      (∫ z, upperDiskWeight 1 (1 / 2) z * quadratic z) = 1 / 3 := by
    rw [integral_upperDiskWeight_mul_eq_upperSharpMean one_pos hr
      (fun _ _ => quadratic_harmonic)]
    norm_num [upperSharpMean, quadratic, integral_pow]
  have pairing := integral_upperDefectWeight_mul_horizontalFlux (κ := 1)
    one_pos hr isOpen_univ (subset_univ _) basisPotential_contDiff.contDiffOn
    (horizontal_basisPotential ▸ continuousOn_upperDiskCollar_of_harmonic
      (fun _ _ => quadratic_harmonic))
  rw [horizontal_basisPotential, basis_row_numerator,
    ← integral_upperDiskWeight_mul_eq_upperRadialMean one_pos hr
      (continuousOn_upperDiskCollar_of_harmonic (fun _ _ => quadratic_harmonic)),
    radial] at pairing
  norm_num at pairing ⊢
  exact pairing


end

end Navier.HangingFaceFluxSource.CubicReconstruction
