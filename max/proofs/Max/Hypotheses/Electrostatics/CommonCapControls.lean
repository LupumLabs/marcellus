import Max.Hypotheses.Electrostatics.CommonCapNoise

/-! # Stress tests for two-radius completion -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.CommonCap

set_option autoImplicit false

/-- A singular block is feasible. Pooling the directions loses cancellation.
The very same cutoff excludes every one-shell rule and every cubic rule
at the stated radius. -/
theorem singular_contact :
    let l : List (Atom Rat) := [⟨1/12, 1, -1⟩, ⟨11/12, 5/11, 1/5⟩]
    Rule (5/11) (1/5) l ∧ moment (fun _ x => x) l ≠ 0 ∧
    (¬ ∃ k, Rule (1 : Rat) (1/5) k) ∧
    (¬ ∃ k, Rule (5/11 : Rat) (1/5) k ∧ moment third k = 0) := by
  dsimp only
  refine ⟨⟨⟨?_, ?_, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, ?_, ?_⟩
  · simp <;> decide +kernel
  · simp <;> decide +kernel
  · rw [feasible_iff (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rintro ⟨k, h, hz⟩
    have lt := h.strict (by decide +kernel) (by decide +kernel) (by decide +kernel) hz
    exact (by decide +kernel : ¬ gap (5/11 : Rat) (1/5) < 0) lt

/-- Substituting the squared radius changes the answer. -/
theorem radius_substitution :
    (¬ ∃ l, Rule (1/2 : Rat) (1/5) l) ∧ (∃ l, Rule (1/4 : Rat) (1/5) l) := by
  rw [feasible_iff (by decide +kernel) (by decide +kernel) (by decide +kernel),
    feasible_iff (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate outer half-mass on the closed interval at cutoff 1/3. -/
def Outer (l : List (Atom Rat)) : Prop :=
  (∀ a ∈ l, 0 ≤ a.weight) ∧
  (∀ a ∈ l, 0 < a.weight → a.radius = 1 ∧ -1 ≤ a.height ∧ a.height ≤ 1/3) ∧
  moment (fun _ _ => 1) l = 1/2

/-- Fix half the mass at the inner equator at half radius.
Each complementary row has an exact supported witness of the right mass.
No single outer distribution supplies both, even though the free-split
problem is feasible at the same radius and cutoff. -/
theorem incompatible_rows :
    let inner : List (Atom Rat) := [⟨1/2, 1/2, 0⟩]
    (∃ l, Rule (1/2 : Rat) (1/3) l) ∧
    (∃ l, Outer l ∧ moment first l + moment first inner = 0) ∧
    (∃ l, Outer l ∧ moment second l + moment second inner = 0) ∧
    ¬ ∃ l, Outer l ∧ moment first l + moment first inner = 0 ∧
      moment second l + moment second inner = 0 := by
  dsimp only
  refine ⟨?_,
    ⟨[⟨1/2, 1, 0⟩], ?_, by decide +kernel⟩,
    ⟨[⟨5/24, 1, -1⟩, ⟨7/24, 1, 0⟩], ?_, by decide +kernel⟩, ?_⟩
  · rw [feasible_iff (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · simp [Outer] <;> decide +kernel
  · simp [Outer] <;> decide +kernel
  · rintro ⟨l, ⟨hw, hs, hm⟩, h₁, h₂⟩
    have h := outer_localizer (1/3) hw hs
    rw [hm] at h
    simp only [moment, first, second] at h₁ h₂
    grind

/-- The two-row noise floor is attained. Reducing the tolerance loses feasibility. -/
theorem tolerance_contact :
    (∃ l, Approximate (1/2 : Rat) (1/5) (1/221) l) ∧
    ¬ ∃ l, Approximate (1/2 : Rat) (1/5) (1/222) l := by
  have h (ε : Rat) := tolerance_iff (r := (1/2 : Rat)) (b := 1/5) (ε := ε)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [h, h]
  decide +kernel

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.CommonCap
