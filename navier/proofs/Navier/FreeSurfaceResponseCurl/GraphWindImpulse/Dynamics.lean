import Navier.FreeSurfaceResponseCurl.Projection.WeakUniqueness
import Navier.FreeSurfaceResponseCurl.GraphKinetic.Column

/-! Weak wind-impulse dynamics and finite kinetic energy on the reference slab. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse

open Navier.FreeSurfaceResponse Navier.Semantics.FreeSurfaceHorizontalRealization
open Projection Transport
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def activeIndex (order : Order) (k : BasisIndex) : Prop :=
  k.2.2.2.val < order (basisSector k.1)

/-- Physical mass pairing per horizontal area on the original reference slab. -/
def massPair (p : Parameters) (u v : SlabVelocity) : ℝ :=
  p.physical.1.density * p.physical.1.depth * kineticPair p u v

def slabKineticEnergy (p : Parameters) (u : SlabVelocity) : ℝ := massPair p u u / 2

def impulseAction (order : Order) (impulse : BasisIndex → ℝ) (test : RealRate) : ℝ :=
  ∑ k, basisWeight order test k * impulse k

/-- A scalar mass equation before contraction against a general retained test. -/
def rowMass (ρ h k₀ : ℚ) (order : Order) (delta : RealRate) (k : BasisIndex) : ℝ :=
  let (s, m, ph, i) := k
  (ρ : ℝ) * (h : ℝ) *
    ∑ j, (if j.val < order (basisSector s) then delta (basisSector s) m ph j else 0) *
      (gramEntry h k₀ (basisSector s) m i j : ℝ)

def FitsImpulse (ρ h k₀ : ℚ) (order : Order) (impulse : BasisIndex → ℝ) (delta : RealRate) : Prop :=
  ∀ k, activeIndex order k → rowMass ρ h k₀ order delta k = impulse k

theorem massPair_indexedBasis (p : Parameters) (ρ h k₀ : ℚ)
    (hρ : (ρ : ℝ) = p.physical.1.density) (hh : (h : ℝ) = p.physical.1.depth)
    (hk : (k₀ : ℝ) = p.fundamental) (order : Order) (delta : RealRate) (k : BasisIndex) :
    massPair p (indexedBasis p k) (activeVelocity p order delta) = rowMass ρ h k₀ order delta k := by
  rcases k with ⟨s, m, ph, i⟩
  rw [massPair, indexedBasis, kineticPair_basis_active p h k₀ hh hk, ← hρ, ← hh]
  rfl

theorem massPair_active (p : Parameters) (ρ h k₀ : ℚ)
    (hρ : (ρ : ℝ) = p.physical.1.density) (hh : (h : ℝ) = p.physical.1.depth)
    (hk : (k₀ : ℝ) = p.fundamental) (order : Order) (test delta : RealRate) :
    massPair p (activeVelocity p order test) (activeVelocity p order delta) =
      impulseAction order (rowMass ρ h k₀ order delta) test := by
  rw [massPair, activeVelocity_eq_sum p order test,
    kineticPair_sum_left _ _ _ _ (indexedBasis_smooth _) (activeVelocity_smooth _ _ _),
    Finset.mul_sum, impulseAction]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← massPair_indexedBasis p ρ h k₀ hρ hh hk, massPair]
  ring

theorem weak_impulse (p : Parameters) (ρ h k₀ : ℚ)
    (hρ : (ρ : ℝ) = p.physical.1.density) (hh : (h : ℝ) = p.physical.1.depth)
    (hk : (k₀ : ℝ) = p.fundamental) (order : Order)
    (impulse : BasisIndex → ℝ) (delta : RealRate)
    (fits : FitsImpulse ρ h k₀ order impulse delta) (test : RealRate) :
    massPair p (activeVelocity p order test) (activeVelocity p order delta) =
      impulseAction order impulse test := by
  rw [massPair_active p ρ h k₀ hρ hh hk]
  unfold impulseAction
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases ha : activeIndex order k
  · rw [fits k ha]
  · rcases k with ⟨s, m, ph, i⟩
    simp only [activeIndex] at ha
    simp [basisWeight, ha]

theorem massPair_comm (p : Parameters) (u v : SlabVelocity) : massPair p u v = massPair p v u := by
  simp only [massPair, kineticPair, mul_comm (u _ _ _) (v _ _ _)]

theorem massPair_add_scaled_right (p : Parameters) (order : Order) (test u v : RealRate) (t : ℝ) :
    massPair p (activeVelocity p order test)
        (activeVelocity p order (fun s m ph i => u s m ph i + t * v s m ph i)) =
      massPair p (activeVelocity p order test) (activeVelocity p order u) +
        t * massPair p (activeVelocity p order test) (activeVelocity p order v) := by
  have addField : (activeVelocity p order (fun s m ph i => u s m ph i + t * v s m ph i)) =
      fun z x i => ∑ j : Fin 2, ![1, t] j *
        (![activeVelocity p order u, activeVelocity p order v] : Fin 2 → SlabVelocity) j z x i := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      using activeVelocity_add_scaled p order u v t
  rw [massPair, addField, kineticPair_sum_right]
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, massPair]
    ring
  · intro j
    fin_cases j <;> exact activeVelocity_smooth p order _
  · exact activeVelocity_smooth p order test

private theorem massPair_add_right (p : Parameters) (order : Order) (test u v : RealRate) :
    massPair p (activeVelocity p order test) (activeVelocity p order (u + v)) =
      massPair p (activeVelocity p order test) (activeVelocity p order u) +
        massPair p (activeVelocity p order test) (activeVelocity p order v) := by
  change massPair p _ (activeVelocity p order (fun s m ph i => u s m ph i + v s m ph i)) = _
  simpa only [one_mul] using massPair_add_scaled_right p order test u v 1

theorem slabKineticEnergy_nonneg (p : Parameters) (u : SlabVelocity) :
    0 ≤ slabKineticEnergy p u := by
  rw [slabKineticEnergy, massPair, kineticPair, columnMean_unitDepth]
  refine div_nonneg (mul_nonneg (mul_nonneg p.physical.2.density.le p.physical.2.depth.le) ?_) (by norm_num)
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro r _
  exact GraphKinetic.normalizedMean_nonneg p (fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg _)

theorem impulse_self_energy_nonneg (p : Parameters) (ρ h k₀ : ℚ)
    (hρ : (ρ : ℝ) = p.physical.1.density) (hh : (h : ℝ) = p.physical.1.depth)
    (hk : (k₀ : ℝ) = p.fundamental) (order : Order)
    (impulse : BasisIndex → ℝ) (delta : RealRate) (fits : FitsImpulse ρ h k₀ order impulse delta) :
    0 ≤ impulseAction order impulse delta / 2 := by
  rw [← weak_impulse p ρ h k₀ hρ hh hk order impulse delta fits delta]
  exact slabKineticEnergy_nonneg p _

/-- Nonzero impulse on a retained test makes the self energy strictly positive. -/
theorem impulse_self_energy_pos (p : Parameters) (ρ h k₀ : ℚ)
    (hρ : (ρ : ℝ) = p.physical.1.density) (hh : (h : ℝ) = p.physical.1.depth)
    (hk : (k₀ : ℝ) = p.fundamental) (order : Order) (impulse : BasisIndex → ℝ) (delta : RealRate)
    (fits : FitsImpulse ρ h k₀ order impulse delta)
    (nonzero : ∃ k, activeIndex order k ∧ impulse k ≠ 0) :
    0 < impulseAction order impulse delta / 2 := by
  apply lt_of_le_of_ne (impulse_self_energy_nonneg p ρ h k₀ hρ hh hk order impulse delta fits)
  intro zeroEnergy
  rw [← weak_impulse p ρ h k₀ hρ hh hk order impulse delta fits delta, eq_comm,
    div_eq_zero_iff] at zeroEnergy
  have zeroNorm : kineticPair p (activeVelocity p order delta) (activeVelocity p order delta) = 0 := by
    exact (mul_eq_zero.mp (zeroEnergy.resolve_right (by norm_num))).resolve_left
      (mul_ne_zero p.physical.2.density.ne' p.physical.2.depth.ne')
  have vanish {z : ℝ} (hz : z ∈ Set.Icc (-p.physical.1.depth) 0) (x : Horizontal) :
      activeVelocity p order delta z x = 0 :=
    kineticPair_self_zero_on_slab p _ _ zeroNorm hz x
  obtain ⟨k, ha, hJ⟩ := nonzero
  apply hJ
  rw [← fits k ha, ← massPair_indexedBasis p ρ h k₀ hρ hh hk, massPair, kineticPair, columnMean]
  have inside : (∫ z in -p.physical.1.depth..(0 : ℝ), normalizedMean p
      (fun x => ∑ i, indexedBasis p k z x i * activeVelocity p order delta z x i)) = 0 := by
    calc
      _ = ∫ _ in -p.physical.1.depth..(0 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro z hz
        have hz' : z ∈ Set.Icc (-p.physical.1.depth) 0 := by
          rw [Set.uIcc_of_le (neg_nonpos.mpr p.physical.2.depth.le)] at hz
          exact hz
        simp only [vanish hz', Pi.zero_apply, mul_zero, Finset.sum_const_zero]
        simp [normalizedMean, patchMean]
      _ = 0 := intervalIntegral.integral_zero
  simp [inside]

/-- The mass jump of the corrected endpoint equals the graph-minus-lid impulse
on each retained Cartesian test. -/
theorem weak_basis_endpoint_jump (p : Parameters) (ρ h k₀ : ℚ)
    (hρ : (ρ : ℝ) = p.physical.1.density) (hh : (h : ℝ) = p.physical.1.depth)
    (hk : (k₀ : ℝ) = p.fundamental) (order : Order)
    (impulse : BasisIndex → ℝ) (u delta : RealRate) (fits : FitsImpulse ρ h k₀ order impulse delta)
    (k : BasisIndex) (ha : activeIndex order k) :
    massPair p (indexedBasis p k) (activeVelocity p order (u + delta)) -
      massPair p (indexedBasis p k) (activeVelocity p order u) = impulse k := by
  have linear : rowMass ρ h k₀ order (u + delta) k =
      rowMass ρ h k₀ order u k + rowMass ρ h k₀ order delta k := by
    rcases k with ⟨s, m, ph, i⟩
    simp only [rowMass, Pi.add_apply]
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
    split_ifs <;> ring
  rw [massPair_indexedBasis p ρ h k₀ hρ hh hk, massPair_indexedBasis p ρ h k₀ hρ hh hk,
    linear, add_sub_cancel_left, fits k ha]

/-- Finite kinetic change of the corrected endpoint, with the cross and self
terms of the physical mass pairing taken on the full reference depth. -/
theorem finite_kinetic_change (p : Parameters) (ρ h k₀ : ℚ)
    (hρ : (ρ : ℝ) = p.physical.1.density) (hh : (h : ℝ) = p.physical.1.depth)
    (hk : (k₀ : ℝ) = p.fundamental) (order : Order)
    (impulse : BasisIndex → ℝ) (u delta : RealRate) (fits : FitsImpulse ρ h k₀ order impulse delta) :
    slabKineticEnergy p (activeVelocity p order (u + delta)) -
      slabKineticEnergy p (activeVelocity p order u) =
        impulseAction order impulse u + impulseAction order impulse delta / 2 := by
  rw [slabKineticEnergy, slabKineticEnergy,
    massPair_add_right p order (u + delta) u delta,
    massPair_comm p (activeVelocity p order (u + delta)) (activeVelocity p order u),
    massPair_comm p (activeVelocity p order (u + delta)) (activeVelocity p order delta),
    massPair_add_right p order u u delta, massPair_add_right p order delta u delta,
    massPair_comm p (activeVelocity p order delta) (activeVelocity p order u),
    weak_impulse p ρ h k₀ hρ hh hk order impulse delta fits u,
    weak_impulse p ρ h k₀ hρ hh hk order impulse delta fits delta]
  ring

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse
