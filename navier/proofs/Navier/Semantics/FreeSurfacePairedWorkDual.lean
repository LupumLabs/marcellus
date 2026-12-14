import Navier.Semantics.FreeSurfacePairedWork

/-! The squared dissipation-dual target is the supremum of the actual work
quotients over the existing independently defined compatible weak fields.
An admitted stress proves boundedness; no strain-Hilbert completeness, Riesz
minimizer, finite saturation, or density theorem is used. -/
namespace Navier.Semantics.FreeSurfacePairedWorkDual
open Set FreeSurfaceTriadAlgebra FreeSurfaceTriadTestClosure
open FreeSurfaceWeakPeriodic FreeSurfaceWeakIntrinsicTrace FreeSurfacePairedWork
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def quotientValues (a b : Coeff) : Set ℝ :=
  {x | x=0 ∨ ∃ w : WeakField, w∈CompatibleWeakFields ∧ 0<dissipation w ∧
    x=(action a b w)^2/dissipation w}

def dualSquared (a b : Coeff) : ℝ := sSup (quotientValues a b)

theorem quotientValues_nonempty (a b : Coeff) : (quotientValues a b).Nonempty :=
  ⟨0,Or.inl rfl⟩

theorem quotient_le_upper (a b : Coeff) (q : SlabL2) {x : ℝ}
    (member : x∈quotientValues a b) : x≤tensorSquared (pressureTensor a b q) := by
  rcases member with zero | ⟨w,compatible,positive,same⟩
  · rw [zero]
    exact tensorSquared_nonneg _
  · rw [same]
    exact (div_le_iff₀ positive).mpr (pressure_work_bound a b q w compatible)

theorem quotientValues_bddAbove (a b : Coeff) : BddAbove (quotientValues a b) :=
  ⟨tensorSquared (pressureTensor a b 0),fun _ member => quotient_le_upper a b 0 member⟩

theorem dualSquared_nonneg (a b : Coeff) : 0≤dualSquared a b :=
  le_csSup (quotientValues_bddAbove a b) (Or.inl rfl)

theorem dualSquared_le_upper (a b : Coeff) (q : SlabL2) :
    dualSquared a b≤tensorSquared (pressureTensor a b q) :=
  csSup_le (quotientValues_nonempty a b) (fun _ member => quotient_le_upper a b q member)

theorem admitted_quotient_lower (a b : Coeff) (w : WeakField)
    (compatible : w∈CompatibleWeakFields) (positive : 0<dissipation w) :
    (action a b w)^2/dissipation w≤dualSquared a b :=
  le_csSup (quotientValues_bddAbove a b) (Or.inr ⟨w,compatible,positive,rfl⟩)

/-- Zero dissipation is handled without a quotient or division by zero. -/
theorem quadratic_minorant_lower (a b : Coeff) (w : WeakField)
    (compatible : w∈CompatibleWeakFields) :
    max 0 (2*action a b w-dissipation w)≤dualSquared a b := by
  apply max_le (dualSquared_nonneg a b)
  by_cases positive : 0<dissipation w
  · apply le_trans _ (admitted_quotient_lower a b w compatible positive)
    apply (le_div_iff₀ positive).mpr
    nlinarith [sq_nonneg (action a b w-dissipation w)]
  · have zeroEnergy : dissipation w=0 :=
      le_antisymm (le_of_not_gt positive) (dissipation_nonneg w)
    have bound := pressure_work_bound a b 0 w compatible
    rw [zeroEnergy,mul_zero] at bound
    have zeroAction : action a b w=0 := by nlinarith [sq_nonneg (action a b w)]
    simpa only [zeroAction,zeroEnergy,mul_zero,sub_self] using dualSquared_nonneg a b

theorem paired_bounds (a b : Coeff) (q : SlabL2) (w : WeakField)
    (compatible : w∈CompatibleWeakFields) :
    max 0 (2*action a b w-dissipation w)≤dualSquared a b ∧
      dualSquared a b≤tensorSquared (pressureTensor a b q) :=
  ⟨quadratic_minorant_lower a b w compatible,dualSquared_le_upper a b q⟩

end
end Navier.Semantics.FreeSurfacePairedWorkDual
