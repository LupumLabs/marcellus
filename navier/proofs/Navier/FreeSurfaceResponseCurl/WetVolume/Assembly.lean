import Navier.FreeSurfaceResponseCurl.WetVolume.Moments

/-! The native moment table contracts opposite signed waves and adds one
entry per pair of nonzero polynomial coefficients. -/

namespace Navier.FreeSurfaceResponseCurl.WetVolume

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open GraphKinetic (DepthSpectrum depthValue columnSpectrum constantCoefficient)
open GraphFlux (ExactSpectrum GaussianRadical Radical)
open GraphFlux.ExactSpectrum (rational value realRadical)
open Transport (SlabScalar)
open Aeneas.Std (U32)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private def realCoefficient : ExactSpectrum →+ Radical where
  toFun := constantCoefficient
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Two opposite signed waves contribute to the zero mode, including the
constant wave when convolution has generated it. -/
def oppositeModes (a b : ExactSpectrum) : Radical :=
  ∑ k ∈ a.support, (a k * b (-k)).re

theorem oppositeModes_eq (a b : ExactSpectrum) : oppositeModes a b = constantCoefficient (a * b) := by
  unfold oppositeModes constantCoefficient
  rw [AddMonoidAlgebra.mul_apply_left]
  let real : GaussianRadical →+ Radical :=
    { toFun := QuadraticAlgebra.re, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change (∑ k ∈ a.support, real (a k * b (-k))) = real (∑ k ∈ a.support, a k * b (-k + 0))
  simp only [map_sum, add_zero]

/-- These are the exact rational/square-root-two entries shared across
velocity and strain products. The physical depth is applied once per row. -/
def phaseMoment (a b r : ExactSpectrum) (primitive : ℕ) : Radical :=
  algebraMap ℚ Radical (1 / (primitive : ℚ)) * oppositeModes (a * b) (r ^ primitive)

/-- One Cartesian scalar profile from a real normalized phase and a rational
depth polynomial. Native Cartesian fields sum both phases where present. -/
def phaseProfile (a : ExactSpectrum) (f : Polynomial ℚ) : DepthSpectrum :=
  f.map rational * Polynomial.C a

/-- The depth polynomial and normalized horizontal phase are evaluated in
the same Cartesian chart as the ambient velocity. -/
theorem phaseProfile_value (p : Parameters) (a : ExactSpectrum) (f : Polynomial ℚ)
    (z : ℝ) (x : Horizontal) :
    depthValue p z x (phaseProfile a f) =
      Complex.ofReal (Projection.evalQ (depthCoordinate p z) f) * value (p.fundamental • x) a := by
  have scalarMap : (value (p.fundamental • x)).comp rational =
      Complex.ofRealHom.comp (algebraMap ℚ ℝ) :=
    RingHom.ext (GraphFlux.ExactSpectrum.value_rational _)
  have polynomial : depthValue p z x (f.map rational) =
      Complex.ofReal (Projection.evalQ (depthCoordinate p z) f) := by
    change (f.map rational).eval₂ (value (p.fundamental • x)) _ = _
    rw [Polynomial.eval₂_map, scalarMap]
    exact (Polynomial.hom_eval₂ f (algebraMap ℚ ℝ) Complex.ofRealHom _).symm
  rw [phaseProfile, map_mul, polynomial]
  simp [depthValue]

private theorem phaseProfile_sum (a : ExactSpectrum) (f : Polynomial ℚ) :
    phaseProfile a f = ∑ i ∈ f.support, Polynomial.monomial i (rational (f.coeff i) * a) := by
  conv_lhs => rw [phaseProfile, ← Polynomial.sum_monomial_eq f, Polynomial.sum]
  simp only [Polynomial.map_sum, Polynomial.map_monomial, Finset.sum_mul, Polynomial.monomial_mul_C]

private def primitiveMap (h : ℚ) (r : ExactSpectrum) : DepthSpectrum →+ ExactSpectrum where
  toFun := columnSpectrum h r
  map_zero' := by simp [columnSpectrum]
  map_add' f g :=
    Polynomial.sum_add_index f g (fun i a => rational (h / (i + 1 : ℚ)) * a * r ^ (i + 1))
      (fun _ => by simp) (fun _ _ _ => by rw [mul_add, add_mul])

private theorem primitiveMap_monomial (h : ℚ) (r c : ExactSpectrum) (n : ℕ) :
    primitiveMap h r (Polynomial.monomial n c) = rational (h / (n + 1 : ℚ)) * c * r ^ (n + 1) :=
  Polynomial.sum_monomial_index c (fun i a => rational (h / (i + 1 : ℚ)) * a * r ^ (i + 1)) (by simp)

private theorem realCoefficient_scale (c : ℚ) (a : ExactSpectrum) :
    realCoefficient (rational c * a) = algebraMap ℚ Radical c * realCoefficient a := by
  change (((AddMonoidAlgebra.single 0 ⟨⟨c, 0⟩, 0⟩ : ExactSpectrum) * a) 0).re = _
  rw [AddMonoidAlgebra.single_zero_mul_apply]
  change (⟨⟨c, 0⟩, 0⟩ * a 0 : GaussianRadical).re = _
  simp only [QuadraticAlgebra.re_mul, mul_zero, zero_mul, add_zero]
  rfl

private theorem phaseProduct_eq (h : ℚ) (r a b : ExactSpectrum) (f g : Polynomial ℚ) :
    constantCoefficient (columnSpectrum h r (phaseProfile a f * phaseProfile b g)) =
      ∑ i ∈ f.support, ∑ j ∈ g.support,
        algebraMap ℚ Radical (h * f.coeff i * g.coeff j) * phaseMoment a b r (i + j + 1) := by
  change realCoefficient (primitiveMap h r (phaseProfile a f * phaseProfile b g)) = _
  simp only [phaseProfile_sum, Finset.sum_mul, Finset.mul_sum, Polynomial.monomial_mul_monomial, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [primitiveMap_monomial]
  have factor : rational (h / ((i + j : ℕ) + 1 : ℚ)) *
      (rational (f.coeff i) * a * (rational (g.coeff j) * b)) * r ^ (i + j + 1) =
        rational ((h * f.coeff i * g.coeff j) * (1 / ((i + j : ℕ) + 1 : ℚ))) *
          (a * b * r ^ (i + j + 1)) := by
    simp only [div_eq_mul_inv, one_mul, map_mul]
    ring
  rw [factor, realCoefficient_scale, phaseMoment, oppositeModes_eq, ← mul_assoc, ← map_mul]
  simp only [Nat.cast_add, Nat.cast_one]
  rfl

/-- The actual executable moment table uses the extracted successor at the
sum of the two input depth indices. The retained rational limbs sum to the
same exact zero Fourier coefficient as integrating the product polynomial. -/
theorem phaseProduct_words (h : ℚ) (r a b : ExactSpectrum) (f g : Polynomial ℚ)
    (degree primitive : ℕ → U32)
    (input : ∀ i ∈ f.support, ∀ j ∈ g.support, (degree (i + j)).val = i + j)
    (called : ∀ i ∈ f.support, ∀ j ∈ g.support,
      NavierWetVolumeSource.column_primitive (degree (i + j)) = .ok (some (primitive (i + j)))) :
    constantCoefficient (columnSpectrum h r (phaseProfile a f * phaseProfile b g)) =
      ∑ i ∈ f.support, ∑ j ∈ g.support,
        algebraMap ℚ Radical (h * f.coeff i * g.coeff j) * phaseMoment a b r (primitive (i + j)).val := by
  rw [phaseProduct_eq]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [NavierWetVolumeSource.column_primitive_words (called i hi j hj), input i hi j hj]

/-- The table and the polynomial product loops compute an actual physical
column mean when the input phase profiles synthesize the two fields. -/
theorem phaseProduct_columnMean (p : Parameters) (h : ℚ) (hh : (h : ℝ) = p.physical.1.depth)
    (r a b : ExactSpectrum) (f g : Polynomial ℚ) (eta : Horizontal → ℝ)
    (chart_value : ∀ x, value (p.fundamental • x) r = (depthCoordinate p (eta x) : ℂ))
    (u v : SlabScalar)
    (u_value : ∀ z x, depthValue p z x (phaseProfile a f) = (u z x : ℂ))
    (v_value : ∀ z x, depthValue p z x (phaseProfile b g) = (v z x : ℂ))
    (degree primitive : ℕ → U32)
    (input : ∀ i ∈ f.support, ∀ j ∈ g.support, (degree (i + j)).val = i + j)
    (called : ∀ i ∈ f.support, ∀ j ∈ g.support,
      NavierWetVolumeSource.column_primitive (degree (i + j)) = .ok (some (primitive (i + j)))) :
    realRadical (∑ i ∈ f.support, ∑ j ∈ g.support,
      algebraMap ℚ Radical (h * f.coeff i * g.coeff j) * phaseMoment a b r (primitive (i + j)).val) =
        GraphKinetic.columnMean p eta (fun z x => u z x * v z x) := by
  rw [← phaseProduct_words h r a b f g degree primitive input called]
  exact columnMoment_eq p h hh r eta chart_value _ _ fun z x => by
    simp only [map_mul, u_value, v_value, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Substitution of the six executed strain weights preserves the exact
Cartesian integrand, including the three off-diagonal pairs. -/
theorem strainDensity_words (mu : ℚ) (g k : GradientProfiles) (axes : Fin 3 → U32)
    (axisWord : ∀ i, (axes i).val = i.val) (weights : Fin 3 → Fin 3 → U32)
    (called : ∀ i j, i ≤ j → NavierWetVolumeSource.strain_weight (axes i) (axes j) = .ok (weights i j)) :
    strainDensity mu g k = Polynomial.C (rational mu) * ∑ i, ∑ j, if i ≤ j then
      Polynomial.C (rational ((weights i j).val : ℚ)) * (strainSlot g i j * strainSlot k i j) else 0 := by
  unfold strainDensity
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases upper : i ≤ j
  · obtain ⟨w, output, h⟩ := strainWeight_words i j (axes i) (axes j) (axisWord i) (axisWord j)
    have word : w = weights i j := by simpa only [output, Aeneas.Std.Result.ok.injEq] using called i j upper
    simp only [if_pos upper, ← word, h]
  · simp only [if_neg upper]

end
end Navier.FreeSurfaceResponseCurl.WetVolume
