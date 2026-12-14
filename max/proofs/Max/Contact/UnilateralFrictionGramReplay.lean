import Max.Contact.UnilateralFrictionGram
import Max.Contact.UnilateralFrictionSynthesis

/-! Exact replay of reconstructed rational Gram scatters. -/

namespace Max.UnilateralFrictionGramReplay

open Matrix TransferRigidMotion UnilateralFrictionScatter UnilateralFrictionSynthesis
  UnilateralFrictionCertificate UnilateralFrictionGram UnilateralWrenchEnergy

set_option autoImplicit false

variable {I : Type*}

/-- A proposed Gram matrix and its rational diagonal factorization. -/
structure RationalGram where
  gram : Gram ℚ
  rows : Gram ℚ
  pivots : Fin 4 → ℚ

/-- Decode the same blocks for force and moment replay. -/
def checkGramScatter [Fintype I] (μ : ℚ) (ν : I → ℚ) (p : I → Vec3 ℚ) (q : Vec3 ℚ)
    (w : I → RationalGram) : Bool :=
  let A (i : I) := reconstruct μ (ν i) (w i).gram
  @decide (0 < μ ∧ (∀ i, 0 < ν i) ∧ ConservesResultant A ∧ BalancesMoment p q A ∧
    ∀ i, NonnegativeDiagonalFactor (w i).gram (w i).rows (w i).pivots) (by
      unfold ConservesResultant BalancesMoment NonnegativeDiagonalFactor
      infer_instance)

/-- The reconstructed rational blocks preserve the full wrench and every real
load in the target cone. -/
theorem checkGramScatter_sound [Fintype I] {μ : ℚ} {ν : I → ℚ} {p : I → Vec3 ℚ} {q : Vec3 ℚ}
    {w : I → RationalGram} (pass : checkGramScatter μ ν p q w = true) :
    Feasible (μ : ℝ) (fun i => (ν i : ℝ)) (fun i => realPoint (p i)) (realPoint q)
      (fun i => realMatrix (reconstruct μ (ν i) (w i).gram)) := by
  simp only [checkGramScatter, decide_eq_true_eq] at pass
  obtain ⟨hμ, hν, force, moment, factors⟩ := pass
  refine ⟨?_, moment.real, fun i => ?_⟩
  · let cast : Block ℚ →+* Block ℝ := (Rat.castHom ℝ).mapMatrix
    have mapped := congrArg cast force
    rw [map_sum, map_one] at mapped
    exact mapped
  · change MapsCone (μ : ℝ) (ν i) (realMatrix (reconstruct μ (ν i) (w i).gram))
    rw [reconstruct_real]
    apply (mapsCone_iff_gram _ _ (by exact_mod_cast hμ) (by exact_mod_cast hν i) _).mpr
    exact ⟨realMatrix (w i).gram, (factors i).real.posSemidef, rfl⟩

end Max.UnilateralFrictionGramReplay

/-- info: 'Max.UnilateralFrictionGramReplay.checkGramScatter_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionGramReplay.checkGramScatter_sound
