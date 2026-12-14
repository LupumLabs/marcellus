import Max.Hypotheses.Electrostatics.CoulombMatched

/-! # Many nondegenerate equilibria by changing one strength -/

namespace Max.Hypotheses.Electrostatics.Symmetry.Shells.Layout

open Set AxialRegular

set_option autoImplicit false
noncomputable section

variable (L : Layout)

/-- All equilibria in the open axial gap have invertible spatial derivative. -/
def RegularGap (u : ℝ) : Prop :=
  ∀ z ∈ Ioo L.a 1, L.equilibriumAt u z →
    Nondegenerate (L.cloud.sites L.height) (L.cloud.charges L.mass (L.weakened u))
      (z • L.cloud.e)

theorem finite_exceptional : {u | ¬ L.RegularGap u}.Finite := by
  refine (finite_bad L.a_pos L.a_lt (r := L.radii) (fun i => L.r_pos i)
    (L.d * L.a ^ 2) L.strengths).subset ?_
  exact fun _ bad regular => bad fun _ hz he => L.nondegenerate_of_regular regular hz he

theorem finite_gap (u : ℝ) : {z ∈ Ioo L.a 1 | L.equilibriumAt u z}.Finite := by
  refine (finite_roots L.a_pos L.a_lt (r := L.radii) (fun i => L.r_pos i)
    (L.d * L.a ^ 2) L.strengths u).subset ?_
  rintro z ⟨hz, _, he⟩
  rw [L.field_profileAt u hz, L.profileAt_eq_F u hz, smul_eq_zero] at he
  exact ⟨hz, he.resolve_right (norm_pos_iff.mp (by rw [L.cloud.unit]; norm_num))⟩

/-- The baseline has exactly one gap equilibrium, and it is regular. -/
theorem baseline :
    (∃! z, z ∈ Ioo L.a 1 ∧ L.equilibriumAt 0 z) ∧ L.RegularGap 0 := by
  constructor
  · simpa only [equilibriumAt, L.weakened_zero] using L.matched
  intro z hz he
  rw [equilibriumAt, L.weakened_zero] at he
  rw [L.weakened_zero]
  exact L.nondegenerate_matched hz he

/-- The geometry, background and tolerance stay fixed throughout selection.
Even an arbitrarily small open subinterval suffices. -/
theorem select {l h : ℝ} (lo : L.d / 2 ≤ l) (lt : l < h) (hi : h ≤ L.d) :
    ∃ u : ℚ, (u : ℝ) ∈ Ioo l h ∧ L.RegularGap u ∧
      (∀ i, 0 < L.cloud.charges L.mass (L.weakened u) i ∧
        L.cloud.charges L.mass L.mass i - L.cloud.charges L.mass (L.weakened u) i =
          if i = Sum.inr (Sum.inr false) then (u : ℝ) else 0) ∧
      ∃ f : Fin (2 * L.n + 3) → ℝ, Function.Injective (fun i => f i • L.cloud.e) ∧
        ∀ i, f i ∈ Ioo L.a 1 ∧
          Nondegenerate (L.cloud.sites L.height) (L.cloud.charges L.mass (L.weakened u))
            (f i • L.cloud.e) := by
  obtain ⟨u, hu, reg⟩ := exists_regular_rat L.a_pos L.a_lt (r := L.radii) (fun i => L.r_pos i)
    (L.d * L.a ^ 2) L.strengths lt
  have fit : (u : ℝ) ∈ Icc (L.d / 2) L.d := ⟨lo.trans hu.1.le, hu.2.le.trans hi⟩
  have good : L.RegularGap u := fun _ hz he => L.nondegenerate_of_regular reg hz he
  obtain ⟨_, f, inj, roots⟩ := L.combinedAt fit
  exact ⟨u, hu, good,
    fun i => ⟨L.positiveAt (by linarith [fit.2, L.small]) i, L.differenceAt _ i⟩, f, inj,
    fun i => ⟨(roots i).1, good _ (roots i).1 (roots i).2⟩⟩

end
end Max.Hypotheses.Electrostatics.Symmetry.Shells.Layout
