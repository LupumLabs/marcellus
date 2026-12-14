import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Dynamics
import Navier.FreeSurfaceResponseCurl.GraphFlux.SpectrumExact
import Navier.FreeSurfaceResponseCurl.Continuation.Quadratic

/-! Exact native mass equations and contractions in both radical conventions. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail (Sector)
open Projection
open GraphFlux (Radical)
open GraphFlux.ExactSpectrum (realRadical)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

abbrev RadicalRate := Sector → Fin 3 → Fin 2 → Fin 8 → Radical

def realRate (rate : RadicalRate) : RealRate :=
  fun s m ph i => realRadical (rate s m ph i)

def rationalRate (rate : Rate) : RadicalRate :=
  fun s m ph i => algebraMap ℚ Radical (rate s m ph i)

@[simp] theorem realRate_rationalRate (rate : Rate) :
    realRate (rationalRate rate) = fun s m ph i => (rate s m ph i : ℝ) := by
  funext s m ph i
  simp [realRate, rationalRate]

/-- Native rows solve separate rational systems for the coefficients of
`1` and `√2`. Both systems include the physical mass scale `ρh`. -/
def massLimb (ρ h k₀ : ℚ) (order : Order) (delta : Rate) (k : BasisIndex) : ℚ :=
  let (s, m, ph, i) := k
  ρ * h * matrixApply h k₀ order delta (basisSector s) m ph i

def massRow (ρ h k₀ : ℚ) (order : Order) (delta : RadicalRate) (k : BasisIndex) : Radical :=
  ⟨massLimb ρ h k₀ order (fun s m ph i => (delta s m ph i).re) k,
    massLimb ρ h k₀ order (fun s m ph i => (delta s m ph i).im) k⟩

def FitsMassRows (ρ h k₀ : ℚ) (order : Order) (delta : RadicalRate) (load : BasisIndex → Radical) : Prop :=
  ∀ k, activeIndex order k →
    massLimb ρ h k₀ order (fun s m ph i => (delta s m ph i).re) k = (load k).re ∧
    massLimb ρ h k₀ order (fun s m ph i => (delta s m ph i).im) k = (load k).im

theorem realRadical_massRow (ρ h k₀ : ℚ) (order : Order) (delta : RadicalRate) (k : BasisIndex) :
    realRadical (massRow ρ h k₀ order delta k) = rowMass ρ h k₀ order (realRate delta) k := by
  rcases k with ⟨s, m, ph, i⟩
  simp only [GraphFlux.ExactSpectrum.realRadical_apply, massRow, massLimb, rowMass, matrixApply,
    realRate, Rat.cast_mul, Rat.cast_sum, mul_assoc]
  rw [← mul_add, ← mul_add]
  refine congrArg (fun x : ℝ => (ρ : ℝ) * ((h : ℝ) * x)) ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> push_cast <;> ring

theorem FitsMassRows.fitsImpulse {ρ h k₀ : ℚ} {order : Order} {delta : RadicalRate}
    {load : BasisIndex → Radical} (fits : FitsMassRows ρ h k₀ order delta load) :
    FitsImpulse ρ h k₀ order (fun k => realRadical (load k)) (realRate delta) := by
  intro k ha
  rw [← realRadical_massRow]
  exact congrArg realRadical (QuadraticAlgebra.ext (fits k ha).1 (fits k ha).2)

def toRadicalRate (rational inverseRootTwo : Rate) : RadicalRate :=
  fun s m ph i => ⟨rational s m ph i, inverseRootTwo s m ph i / 2⟩

/-- The continuation interface represents a coefficient as `a + b/√2`.
Its second limb is twice the native Fourier radical limb. -/
theorem realRate_toRadicalRate (a b : Rate) (s : Sector) (m : Fin 3) (ph : Fin 2) (i : Fin 8) :
    realRate (toRadicalRate a b) s m ph i =
      (⟨a s m ph i, b s m ph i⟩ : Continuation.Quadratic).denote := by
  simp only [realRate, toRadicalRate, GraphFlux.ExactSpectrum.realRadical_apply,
    Continuation.Quadratic.denote_eq_add_div, Rat.cast_div, Rat.cast_ofNat]
  have hr : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have scale : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    rw [← one_div, div_eq_div_iff (by norm_num) hr, ← pow_two, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [div_eq_mul_inv (b s m ph i : ℝ) (Real.sqrt 2), ← scale]
  ring

private theorem massLimb_half (ρ h k₀ : ℚ) (order : Order) (rate : Rate) (k : BasisIndex) :
    massLimb ρ h k₀ order (fun s m ph i => rate s m ph i / 2) k =
      massLimb ρ h k₀ order rate k / 2 := by
  rcases k with ⟨s, m, ph, i⟩
  simp only [massLimb, matrixApply]
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem fitsMassRows_inverseRootTwo_iff (ρ h k₀ : ℚ) (order : Order) (a b : Rate)
    (load : BasisIndex → Radical) :
    FitsMassRows ρ h k₀ order (toRadicalRate a b) load ↔
      ∀ k, activeIndex order k → massLimb ρ h k₀ order a k = (load k).re ∧
        massLimb ρ h k₀ order b k = 2 * (load k).im := by
  simp only [FitsMassRows, toRadicalRate, massLimb_half]
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro _
  rw [div_eq_iff (by norm_num : (2 : ℚ) ≠ 0), mul_comm]

/-- The contraction visits every active row once. -/
def radicalAction (order : Order) (load : BasisIndex → Radical) (rate : RadicalRate) : Radical :=
  ∑ k : BasisIndex,
    let (s, m, ph, i) := k
    if i.val < order (basisSector s) then rate (basisSector s) m ph i * load k else 0

theorem realRadical_action (order : Order) (load : BasisIndex → Radical) (rate : RadicalRate) :
    realRadical (radicalAction order load rate) =
      impulseAction order (fun k => realRadical (load k)) (realRate rate) := by
  rw [radicalAction, map_sum, impulseAction]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with ⟨s, m, ph, i⟩
  simp only [basisWeight, realRate]
  split_ifs <;> simp only [map_mul, map_zero, zero_mul]

/-- The exact reference-slab kinetic energy computed from the original
Cartesian Gram entries and the full two-limb velocity. -/
def nativeKineticEnergy (ρ h k₀ : ℚ) (order : Order) (rate : RadicalRate) : Radical :=
  algebraMap ℚ Radical (1 / 2) * radicalAction order (massRow ρ h k₀ order rate) rate

theorem realRadical_kineticEnergy (p : Parameters) (ρ h k₀ : ℚ)
    (hρ : (ρ : ℝ) = p.physical.1.density) (hh : (h : ℝ) = p.physical.1.depth)
    (hk : (k₀ : ℝ) = p.fundamental) (order : Order) (rate : RadicalRate) :
    realRadical (nativeKineticEnergy ρ h k₀ order rate) =
      slabKineticEnergy p (activeVelocity p order (realRate rate)) := by
  simp only [nativeKineticEnergy, map_mul, AlgHom.commutes, realRadical_action, slabKineticEnergy,
    massPair_active p ρ h k₀ hρ hh hk, realRadical_massRow]
  change ((1 / 2 : ℚ) : ℝ) * _ = _ / 2
  push_cast
  ring

theorem realRate_add (u v : RadicalRate) :
    realRate (u + v) = realRate u + realRate v := by
  funext s m ph i
  exact map_add realRadical _ _

/-- The balance also holds as an exact equality of the native limbs. -/
theorem native_kinetic_change_eq_work (p : Parameters) (ρ h k₀ : ℚ)
    (hρ : (ρ : ℝ) = p.physical.1.density) (hh : (h : ℝ) = p.physical.1.depth)
    (hk : (k₀ : ℝ) = p.fundamental) (order : Order) (load : BasisIndex → Radical)
    (u delta : RadicalRate) (fits : FitsMassRows ρ h k₀ order delta load) :
    nativeKineticEnergy ρ h k₀ order (u + delta) - nativeKineticEnergy ρ h k₀ order u =
      radicalAction order load u + algebraMap ℚ Radical (1 / 2) * radicalAction order load delta := by
  apply GraphFlux.ExactSpectrum.realRadical_injective
  simp only [map_sub, realRadical_kineticEnergy p ρ h k₀ hρ hh hk, realRate_add, map_add,
    map_mul, AlgHom.commutes, realRadical_action]
  rw [finite_kinetic_change p ρ h k₀ hρ hh hk order _ _ _ fits.fitsImpulse]
  change _ + _ / 2 = _ + ((1 / 2 : ℚ) : ℝ) * _
  push_cast
  ring

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse
