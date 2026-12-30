import Max.Hypotheses.PolyMax.Projective.Orientation

/-! # Real slots in the ambient complex chart -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {n b : ℕ} {d c w : Fin n → ℝ} {r : Fin b → ℝ}
  {y : Fin b → ℂ} {s : Finset (Fin b)}

def realPart := Complex.ofRealCLM.comp Complex.reCLM

theorem realPart_apply (z : ℂ) : realPart z = (z.re : ℂ) := rfl

theorem realPart_eq (z : ℂ) : realPart z = z ↔ conj z = z :=
  Complex.conj_eq_iff_re.symm

def project (s : Finset (Fin b)) : (Fin b → ℂ) →L[ℝ] (Fin b → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    if i ∈ s then realPart.comp (ContinuousLinearMap.proj i) else ContinuousLinearMap.proj i

theorem project_apply (s : Finset (Fin b)) (v : Fin b → ℂ) (i : Fin b) :
    project s v i = if i ∈ s then realPart (v i) else v i := by
  unfold project
  by_cases h : i ∈ s <;> simp [h]

theorem project_eq : project s y = y ↔ ∀ i ∈ s, conj (y i) = y i := by
  simp [funext_iff,project_apply,realPart_eq]

theorem projected (s : Finset (Fin b)) (y : Fin b → ℂ) : project s (project s y) = project s y := by
  refine project_eq.mpr fun i hi => ?_
  simp [project_apply,hi,realPart_apply]

theorem project_row (d w : Fin n → ℝ) (hy : project s y = y) :
    project s (fun i => row d w (y i)) = fun i => row d w (y i) :=
  project_eq.mpr fun i hi => by rw [conj_row,project_eq.mp hy i hi]

/-- The discarded imaginary directions are restored as the identity.
This realizes every choice of real slots in the same ambient space. -/
def mixed (d c : Fin n → ℝ) (r : Fin b → ℝ) (s : Finset (Fin b)) (y : Fin b → ℂ) :=
  system d c r (project s y) + (y - project s y)

theorem mixed_zero : mixed d c r s y = 0 ↔ project s y = y ∧ system d c r y = 0 := by
  constructor
  · intro zero
    have sym : project s (system d c r (project s y)) = system d c r (project s y) :=
      project_row d _ (projected s y)
    have eq := congrArg (project s) zero
    rw [mixed,map_add,map_sub,sym,projected,sub_self,add_zero,map_zero] at eq
    rw [mixed,eq,zero_add,sub_eq_zero] at zero
    exact ⟨zero.symm,by rwa [← zero] at eq⟩
  rintro ⟨hy,zero⟩
  rw [mixed,hy,zero,sub_self,add_zero]

theorem project_interaction (r : Fin b → ℝ) (v : Fin b → ℂ) (hy : project s y = y) :
    interaction r y (project s v) = interaction r y v := by
  funext i
  unfold interaction
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ s
  · rw [project_apply,if_pos hj,project_eq.mp hy j hj,realPart_apply]
    by_cases eq : y i = y j
    · simp [eq,Complex.add_conj,two_mul]
    simp [eq]
  rw [project_apply,if_neg hj]

theorem project_block (r : Fin b → ℝ) (v : Fin b → ℂ) (hy : project s y = y) :
    project s (interaction r y v) = interaction r y v :=
  project_eq.mpr fun i hi => (interaction_conj r v (project_eq.mp hy i hi).symm).symm

end
end Max.Hypotheses.PolyMax.Projective
