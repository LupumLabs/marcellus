import Max.Contact.UnilateralFrictionCertificate

/-! Force and moment registration for unequal circular friction scatters. -/

namespace Max.UnilateralFrictionSynthesis

open Matrix TransferRigidMotion UnilateralFrictionScatter
open UnilateralFrictionCertificate UnilateralWrenchEnergy

set_option autoImplicit false

variable {K I : Type*}

/-- The matrix for the point force moment `p × f`. -/
def momentMatrix [Ring K] (p : Vec3 K) : Block K :=
  !![0, -p 2, p 1; p 2, 0, -p 0; -p 1, p 0, 0]

theorem momentMatrix_mulVec [CommRing K] (p f : Vec3 K) :
    momentMatrix p *ᵥ f = cross p f := by
  funext j
  fin_cases j <;> simp [momentMatrix, cross, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem momentMatrix_sub [Ring K] (p o : Vec3 K) :
    momentMatrix (p - o) = momentMatrix p - momentMatrix o := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [momentMatrix] <;> abel

/-- The source blocks reproduce the target moment about the origin. -/
def BalancesMoment [Ring K] [Fintype I] (p : I → Vec3 K) (q : Vec3 K)
    (A : I → Block K) : Prop :=
  ∑ i, momentMatrix (p i) * A i = momentMatrix q

/-- All-load cone preservation and both wrench identities for the same blocks. -/
def Feasible [Ring K] [LE K] [Fintype I] (μ : K) (ν : I → K)
    (p : I → Vec3 K) (q : Vec3 K) (A : I → Block K) : Prop :=
  ConservesResultant A ∧ BalancesMoment p q A ∧ ∀ i, MapsCone μ (ν i) (A i)

theorem balancesMoment_at_iff [Ring K] [Fintype I] (p : I → Vec3 K) (q o : Vec3 K)
    (A : I → Block K) (force : ConservesResultant A) :
    BalancesMoment (fun i => p i - o) (q - o) A ↔ BalancesMoment p q A := by
  change ∑ i, A i = 1 at force
  simp only [BalancesMoment, momentMatrix_sub, Matrix.sub_mul, Finset.sum_sub_distrib,
    ← Matrix.mul_sum, force, mul_one, sub_left_inj]

private theorem eq_of_cone_actions [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (μ : K) (hμ : 0 < μ) (M N : Block K)
    (agrees : ∀ f, InCone μ f → M *ᵥ f = N *ᵥ f) : M = N := by
  have axis : InCone μ ![1, 0, 0] := by
    change (0 : K) ≤ 1 ∧ 0 ^ 2 + 0 ^ 2 ≤ (μ * 1) ^ 2
    simpa using sq_nonneg μ
  have first : InCone μ ![1, μ, 0] := by
    change (0 : K) ≤ 1 ∧ μ ^ 2 + 0 ^ 2 ≤ (μ * 1) ^ 2
    simp
  have second : InCone μ ![1, 0, μ] := by
    change (0 : K) ≤ 1 ∧ 0 ^ 2 + μ ^ 2 ≤ (μ * 1) ^ 2
    simp
  ext i j
  have normal := congrFun (agrees _ axis) i
  have tangent₁ := congrFun (agrees _ first) i
  have tangent₂ := congrFun (agrees _ second) i
  simp [mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two] at normal tangent₁ tangent₂
  have col₁ : M i 1 = N i 1 := sub_eq_zero.mp <|
    (mul_eq_zero.mp (show (M i 1 - N i 1) * μ = 0 by
      linear_combination tangent₁ - normal)).resolve_right hμ.ne'
  have col₂ : M i 2 = N i 2 := sub_eq_zero.mp <|
    (mul_eq_zero.mp (show (M i 2 - N i 2) * μ = 0 by
      linear_combination tangent₂ - normal)).resolve_right hμ.ne'
  fin_cases j
  · exact normal
  · exact col₁
  · exact col₂

private theorem moment_action [CommRing K] [Fintype I] (p : I → Vec3 K)
    (A : I → Block K) (f : Vec3 K) :
    (∑ i, momentMatrix (p i) * A i) *ᵥ f = ∑ i, cross (p i) (A i *ᵥ f) := by
  rw [sum_mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mulVec_mulVec, momentMatrix_mulVec]

/-- For a positive target coefficient, physical torque preservation is one
matrix equality. Force balance allows any common origin. -/
theorem preservesTorque_iff [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype I]
    (μ : K) (hμ : 0 < μ) (p : I → Vec3 K) (q o : Vec3 K)
    (A : I → Block K) (force : ConservesResultant A) :
    PreservesTorque μ p q o A ↔ BalancesMoment p q A := by
  rw [← balancesMoment_at_iff p q o A force]
  change (∀ f, InCone μ f → ∑ i, cross (p i - o) (A i *ᵥ f) = cross (q - o) f) ↔ _
  simp only [← moment_action (fun i => p i - o), ← momentMatrix_mulVec (q - o)]
  exact ⟨eq_of_cone_actions μ hμ _ _, fun h f _ => by unfold BalancesMoment at h; rw [h]⟩

noncomputable def realPoint (p : Vec3 ℚ) : Vec3 ℝ := fun j => (p j : ℝ)

theorem real_momentMatrix (p : Vec3 ℚ) :
    realMatrix (momentMatrix p) = momentMatrix (realPoint p) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [realMatrix, momentMatrix, realPoint]

theorem BalancesMoment.real [Fintype I] {p : I → Vec3 ℚ} {q : Vec3 ℚ}
    {A : I → Block ℚ} (moment : BalancesMoment p q A) :
    BalancesMoment (fun i => realPoint (p i)) (realPoint q) (fun i => realMatrix (A i)) := by
  let cast : Block ℚ →+* Block ℝ := (Rat.castHom ℝ).mapMatrix
  have mapped := congrArg cast moment
  rw [map_sum] at mapped
  simp only [map_mul] at mapped
  change ∑ i, realMatrix (momentMatrix (p i)) * realMatrix (A i) =
    realMatrix (momentMatrix q) at mapped
  simpa only [BalancesMoment, real_momentMatrix] using mapped

/-- Replay the short rational multiplier witnesses against the declared
positions as well as the coefficients and force balance. -/
def checkWrenchScatter [Fintype I] (μ : ℚ) (ν : I → ℚ) (p : I → Vec3 ℚ) (q : Vec3 ℚ)
    (A : I → Block ℚ) (w : I → RationalWitness) : Bool :=
  checkScatter μ ν A w && @decide (BalancesMoment p q A) (by unfold BalancesMoment; infer_instance)

theorem checkWrenchScatter_sound [Fintype I] {μ : ℚ} {ν : I → ℚ} {p : I → Vec3 ℚ}
    {q : Vec3 ℚ} {A : I → Block ℚ} {w : I → RationalWitness}
    (pass : checkWrenchScatter μ ν p q A w = true) :
    Feasible (μ : ℝ) (fun i => (ν i : ℝ)) (fun i => realPoint (p i)) (realPoint q)
      (fun i => realMatrix (A i)) := by
  simp only [checkWrenchScatter, Bool.and_eq_true, decide_eq_true_eq] at pass
  obtain ⟨force, cones⟩ := checkScatter_sound pass.1
  exact ⟨force, pass.2.real, cones⟩

end Max.UnilateralFrictionSynthesis

/-- info: 'Max.UnilateralFrictionSynthesis.preservesTorque_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.UnilateralFrictionSynthesis.preservesTorque_iff

/-- info: 'Max.UnilateralFrictionSynthesis.checkWrenchScatter_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.UnilateralFrictionSynthesis.checkWrenchScatter_sound
