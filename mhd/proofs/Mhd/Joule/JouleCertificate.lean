import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Mhd.JouleCertificate

open Matrix

/-!
The electrical coordinates may describe face currents or enriched current moments.
For graph incidence, `D` counts outflow at the tail and inflow with a minus sign at the
head, so `Dᵀ` produces the tail-to-head potential drop. The algebra below also applies
to real coordinates of Fourier amplitudes, with any complex mode represented by real
and imaginary parts in the divergence, resistance, and source maps.
-/

section Algebra

variable {cell current velocity R : Type*} [Fintype cell] [Fintype current] [CommRing R]

/-- Joule heat in the chosen current coordinates. -/
def heat (H : Matrix current current R) (j : current → R) : R :=
  j ⬝ᵥ (H *ᵥ j)

/-- The lower certificate value of a trial current `z`. -/
def lowerValue (H : Matrix current current R) (g z : current → R) : R :=
  2 * (z ⬝ᵥ g) - heat H z

/-- The same current satisfies the constitutive law and charge continuity. -/
structure IsEquilibrium (D : Matrix cell current R) (H : Matrix current current R)
    (g j : current → R) (φ : cell → R) : Prop where
  constitutive : H *ᵥ j = Dᵀ *ᵥ φ + g
  charge : D *ᵥ j = 0

private theorem transpose_pairing {rows cols : Type*} [Fintype rows] [Fintype cols]
    (A : Matrix rows cols R) (x : cols → R) (y : rows → R) :
    x ⬝ᵥ (Aᵀ *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

variable {D : Matrix cell current R} {H : Matrix current current R}
  {g j z r : current → R} {φ ψ : cell → R}

/-- A charge-free trial current does no work against a potential drop. -/
theorem potential_work_zero (charge : D *ᵥ z = 0) (ψ : cell → R) :
    z ⬝ᵥ (Dᵀ *ᵥ ψ) = 0 := by
  rw [transpose_pairing, charge, dotProduct_zero]

private theorem source_pairing (constitutive : H *ᵥ j = Dᵀ *ᵥ φ + g)
    (charge : D *ᵥ z = 0) : z ⬝ᵥ (H *ᵥ j) = z ⬝ᵥ g := by
  rw [constitutive, dotProduct_add, potential_work_zero charge φ, zero_add]

/-- The equilibrium current converts its full motional work to Joule heat. -/
theorem heat_eq_source_work (equilibrium : IsEquilibrium D H g j φ) :
    heat H j = j ⬝ᵥ g :=
  source_pairing equilibrium.constitutive equilibrium.charge

/-- A force from the negative transpose of the same motional map does work equal to negative heat. -/
theorem same_current_work [Fintype velocity] (G : Matrix current velocity R) (u : velocity → R)
    (equilibrium : IsEquilibrium D H (G *ᵥ u) j φ) :
    u ⬝ᵥ (-(Gᵀ *ᵥ j)) = -heat H j := by
  rw [dotProduct_neg, transpose_pairing, heat_eq_source_work equilibrium]

private theorem heat_sub (symmetric : H.IsSymm) (x y : current → R) :
    heat H (x - y) = heat H x + heat H y - 2 * (y ⬝ᵥ (H *ᵥ x)) := by
  have cross : x ⬝ᵥ (H *ᵥ y) = y ⬝ᵥ (H *ᵥ x) := by
    simpa only [symmetric.eq] using transpose_pairing H x y
  simp only [heat, mulVec_sub, sub_dotProduct, dotProduct_sub, cross]
  ring

/-- The lower gap is exactly the heat of the error in a charge-free trial current. -/
theorem lower_gap (equilibrium : IsEquilibrium D H g j φ) (symmetric : H.IsSymm)
    (trialCharge : D *ᵥ z = 0) : heat H j - lowerValue H g z = heat H (j - z) := by
  rw [heat_sub symmetric, source_pairing equilibrium.constitutive trialCharge]
  unfold lowerValue
  ring

/-- The upper gap is exactly the heat of the error in the current representing a trial potential. -/
theorem upper_gap (equilibrium : IsEquilibrium D H g j φ) (symmetric : H.IsSymm)
    (represents : H *ᵥ r = Dᵀ *ᵥ ψ + g) : heat H r - heat H j = heat H (r - j) := by
  rw [heat_sub symmetric, source_pairing represents equilibrium.charge,
    ← heat_eq_source_work equilibrium]
  ring

end Algebra

section Ordered

variable {cell current R : Type*} [Fintype cell] [Fintype current]
  [CommRing R] [LinearOrder R]
  {D : Matrix cell current R} {H : Matrix current current R}
  {g j z r : current → R} {φ ψ : cell → R}

theorem heat_nonneg (positive : ∀ ⦃x⦄, x ≠ 0 → 0 < heat H x) (x : current → R) :
    0 ≤ heat H x := by
  by_cases hx : x = 0
  · simp [hx, heat]
  · exact (positive hx).le

theorem heat_eq_zero_iff (positive : ∀ ⦃x⦄, x ≠ 0 → 0 < heat H x) (x : current → R) :
    heat H x = 0 ↔ x = 0 := by
  constructor
  · intro zeroHeat
    by_contra nonzero
    exact (positive nonzero).ne' zeroHeat
  · rintro rfl
    simp [heat]

/-- The current is unique for fixed resistance, divergence, and motional source. -/
theorem current_unique {j' : current → R}
    (equilibrium : IsEquilibrium D H g j φ) (other : IsEquilibrium D H g j' ψ)
    (positive : ∀ ⦃x⦄, x ≠ 0 → 0 < heat H x) : j = j' := by
  have errorCharge : D *ᵥ (j - j') = 0 := by
    rw [mulVec_sub, equilibrium.charge, other.charge, sub_self]
  have errorHeat : heat H (j - j') = 0 := by
    rw [heat, mulVec_sub, dotProduct_sub, source_pairing equilibrium.constitutive errorCharge,
      source_pairing other.constitutive errorCharge, sub_self]
  exact sub_eq_zero.mp ((heat_eq_zero_iff positive _).mp errorHeat)

/-- Zero heat is characterized by cancellation of the source by a potential drop.
The condition uses only the divergence and the source, so it is independent of the resistance. -/
theorem heat_eq_zero_iff_source_cancellable (equilibrium : IsEquilibrium D H g j φ)
    (positive : ∀ ⦃x⦄, x ≠ 0 → 0 < heat H x) :
    heat H j = 0 ↔ ∃ ψ : cell → R, Dᵀ *ᵥ ψ + g = 0 := by
  constructor
  · intro zeroHeat
    refine ⟨φ, ?_⟩
    rw [← equilibrium.constitutive, (heat_eq_zero_iff positive _).mp zeroHeat, mulVec_zero]
  · rintro ⟨ψ, cancels⟩
    have work : j ⬝ᵥ (Dᵀ *ᵥ ψ + g) = heat H j := by
      rw [dotProduct_add, potential_work_zero equilibrium.charge ψ, zero_add,
        heat_eq_source_work equilibrium]
    rw [cancels, dotProduct_zero] at work
    exact work.symm

/-- Zero heat is equivalent to zero motional work on every charge-free current. -/
theorem heat_eq_zero_iff_annihilates_charge_free (equilibrium : IsEquilibrium D H g j φ)
    (positive : ∀ ⦃x⦄, x ≠ 0 → 0 < heat H x) :
    heat H j = 0 ↔ ∀ z : current → R, D *ᵥ z = 0 → z ⬝ᵥ g = 0 := by
  constructor
  · intro zeroHeat z charge
    rw [← source_pairing equilibrium.constitutive charge,
      (heat_eq_zero_iff positive _).mp zeroHeat, mulVec_zero, dotProduct_zero]
  · intro annihilates
    rw [heat_eq_source_work equilibrium]
    exact annihilates j equilibrium.charge

/-- The lower value attains the equilibrium heat exactly at the equilibrium current. -/
theorem lower_exact_iff (equilibrium : IsEquilibrium D H g j φ) (symmetric : H.IsSymm)
    (positive : ∀ ⦃x⦄, x ≠ 0 → 0 < heat H x) (trialCharge : D *ᵥ z = 0) :
    heat H j = lowerValue H g z ↔ j = z := by
  rw [← sub_eq_zero, lower_gap equilibrium symmetric trialCharge,
    heat_eq_zero_iff positive _, sub_eq_zero]

/-- The upper value attains the equilibrium heat exactly when its representing current agrees. -/
theorem upper_exact_iff (equilibrium : IsEquilibrium D H g j φ) (symmetric : H.IsSymm)
    (positive : ∀ ⦃x⦄, x ≠ 0 → 0 < heat H x) (represents : H *ᵥ r = Dᵀ *ᵥ ψ + g) :
    heat H r = heat H j ↔ r = j := by
  rw [← sub_eq_zero, upper_gap equilibrium symmetric represents,
    heat_eq_zero_iff positive _, sub_eq_zero]

variable [IsStrictOrderedRing R]

/-- Every charge-free trial current certifies a lower bound on the equilibrium heat. -/
theorem lower_le_heat (equilibrium : IsEquilibrium D H g j φ) (symmetric : H.IsSymm)
    (positive : ∀ ⦃x⦄, x ≠ 0 → 0 < heat H x) (trialCharge : D *ᵥ z = 0) :
    lowerValue H g z ≤ heat H j := by
  apply sub_nonneg.mp
  rw [lower_gap equilibrium symmetric trialCharge]
  exact heat_nonneg positive _

/-- A current representing a trial potential certifies an upper bound on equilibrium heat. -/
theorem heat_le_upper (equilibrium : IsEquilibrium D H g j φ) (symmetric : H.IsSymm)
    (positive : ∀ ⦃x⦄, x ≠ 0 → 0 < heat H x)
    (represents : H *ᵥ r = Dᵀ *ᵥ ψ + g) : heat H j ≤ heat H r := by
  apply sub_nonneg.mp
  rw [upper_gap equilibrium symmetric represents]
  exact heat_nonneg positive _

/-- A matrix of charge-free trial currents gives a lower quadratic form on all amplitudes.
For a spectral mode, `G` includes the choice of velocity basis. -/
theorem witness_form_le_heat {amplitude : Type*} [Fintype amplitude]
    (G W : Matrix current amplitude R) (a : amplitude → R)
    (equilibrium : IsEquilibrium D H (G *ᵥ a) j φ) (symmetric : H.IsSymm)
    (positive : ∀ ⦃x⦄, x ≠ 0 → 0 < heat H x) (witnessCharge : D * W = 0) :
    a ⬝ᵥ ((Gᵀ * W + Wᵀ * G - Wᵀ * H * W) *ᵥ a) ≤ heat H j := by
  have trialCharge : D *ᵥ (W *ᵥ a) = 0 := by
    rw [mulVec_mulVec, witnessCharge, zero_mulVec]
  calc
    _ = lowerValue H (G *ᵥ a) (W *ᵥ a) := by
      simp only [sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, ← mulVec_mulVec,
        transpose_pairing, lowerValue, heat]
      rw [dotProduct_comm (G *ᵥ a) (W *ᵥ a),
        dotProduct_comm (H *ᵥ (W *ᵥ a)) (W *ᵥ a)]
      ring
    _ ≤ heat H j := lower_le_heat equilibrium symmetric positive trialCharge

end Ordered

section Field

variable {cell current R : Type*} [Fintype cell] [Fintype current]
  [Field R] [LinearOrder R]

/-- Over an ordered field, each trial potential has a representing current. -/
theorem exists_representing_current (D : Matrix cell current R) (H : Matrix current current R)
    (g : current → R) (ψ : cell → R) (positive : ∀ ⦃x⦄, x ≠ 0 → 0 < heat H x) :
    ∃ r : current → R, H *ᵥ r = Dᵀ *ᵥ ψ + g := by
  have injective : Function.Injective H.mulVecLin := by
    intro x y equal
    change H *ᵥ x = H *ᵥ y at equal
    apply sub_eq_zero.mp
    apply (heat_eq_zero_iff positive _).mp
    rw [heat, mulVec_sub, equal, sub_self, dotProduct_zero]
  exact (LinearMap.injective_iff_surjective.mp injective) (Dᵀ *ᵥ ψ + g)

end Field

/-- A one-edge circuit has zero equilibrium heat, yet its infeasible trial reports a positive loss. -/
theorem infeasible_trial_can_exceed_heat :
    let D : Matrix (Fin 2) (Fin 1) ℚ := !![1; -1]
    let H : Matrix (Fin 1) (Fin 1) ℚ := 1
    let g : Fin 1 → ℚ := ![1]
    H.IsSymm ∧ (∀ ⦃x⦄, x ≠ 0 → 0 < heat H x) ∧ IsEquilibrium D H g 0 ![-1, 0] ∧
      D *ᵥ g ≠ 0 ∧ heat H 0 < lowerValue H g g := by
  dsimp only
  refine ⟨isSymm_one, ?_, ⟨?_, mulVec_zero _⟩, ?_, ?_⟩
  · intro x nonzero
    have headNonzero : x 0 ≠ 0 := by
      intro headZero
      apply nonzero
      funext i
      simpa only [Fin.eq_zero i, Pi.zero_apply] using headZero
    simpa only [heat, one_mulVec, dotProduct, Fin.sum_univ_one, pow_two] using
      sq_pos_of_ne_zero headNonzero
  · funext i
    rw [Fin.eq_zero i]
    norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  · intro charge
    have atTail := congrFun charge (0 : Fin 2)
    norm_num [mulVec, dotProduct, Fin.sum_univ_one] at atTail
  · norm_num [lowerValue, heat, dotProduct, Fin.sum_univ_one]

/-- info: 'Mhd.JouleCertificate.lower_le_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lower_le_heat

/-- info: 'Mhd.JouleCertificate.heat_le_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms heat_le_upper

/-- info: 'Mhd.JouleCertificate.witness_form_le_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms witness_form_le_heat

end Mhd.JouleCertificate
