import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWitness

/-! # The simultaneous criterion for subexponential growth

For fixed universal constants, each original early mode eventually
requires the same extra ray observations on its own maximizing field.
Conversely, the enriched obstruction still contains the original one.
There is no claim that any of the three obstructions has been excluded.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRate

open SignSpread SignSpread.DeleteWitness Filter JointWitness

set_option autoImplicit false
noncomputable section

variable {n d b : ℕ} {C D : ℝ} {k : Fin 3}

def Witness (n d b : ℕ) (D : ℝ) (k : Fin 3) : Prop :=
  ∃ hn : 0 < n, letI : NeZero n := ⟨hn.ne'⟩
    ∃ A : Table n, Hard A d ∧ DeleteThree.Uniform A d k ∧ Replay A d b D

theorem forget (h : Witness n d b D k) : DeleteThree.Witness n d k := by
  obtain ⟨hn,A,hard,same,_⟩ := h
  exact ⟨hn,A,hard,same⟩

theorem enrich (hc : RayFoldPhysical.Constants C b) (hD : RayClusterModel.Constants D)
    (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ k, DeleteThree.Witness n d k → Witness n d b D k := by
  filter_upwards [replay hc hD hd] with n play k old
  obtain ⟨hn,A,h,same⟩ := old
  letI : NeZero n := ⟨hn.ne'⟩
  exact ⟨hn,A,h,same,play A h⟩

theorem necessary (hc : RayFoldPhysical.Constants C b) (hD : RayClusterModel.Constants D)
    (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, DeleteRate.Jump n d → ∃ k, Witness n d b D k := by
  filter_upwards [DeleteThree.necessary hd,enrich hc hD hd] with n select add jump
  obtain ⟨k,h⟩ := select jump
  exact ⟨k,add k h⟩

/-- Open at each of the angle, derivative and cubic modes. -/
def Exclude (b : ℕ) (D : ℝ) (k : Fin 3) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, ¬ Witness n d b D k

theorem criterion (hc : RayFoldPhysical.Constants C b) (hD : RayClusterModel.Constants D) :
    (∀ k, Exclude b D k) ↔ Rate.Subexp := by
  rw [← DeleteThree.criterion]
  constructor
  · intro no k d hd
    filter_upwards [no k d hd,enrich hc hD hd] with n bad play old
    exact bad (play k old)
  intro no k d hd
  filter_upwards [no k d hd] with n bad h
  exact bad (forget h)

theorem universal : ∃ b D, (∀ k, Exclude b D k) ↔ Rate.Subexp := by
  obtain ⟨_,b,hc⟩ := RayFoldPhysical.universal
  obtain ⟨D,hD⟩ := RayClusterModel.constants
  exact ⟨b,D,criterion hc hD⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRate
