import Max.Hypotheses.PolyMax.Splitting.Planar.Stencil.Faces

/-! # Translates for a finite family of planar germs

One set of real weights and one correction magnitude enforce at
least as many strict rectangles as there are initial points.
-/

namespace Max.Hypotheses.PolyMax.Stencil

set_option autoImplicit false
noncomputable section

variable {K : ℕ}

open Germ Filter Set
open scoped Classical

/-- The interval width depends only on the order. The outer and inner
limits on the second pair of faces may have different scales. -/
theorem select {ι : Type*} [Fintype ι] {k : ι → ℕ} (P : ∀ i, Profile (k i) K)
    (hk : ∀ i, 0 < k i) {D : ι → ℝ} (hd : ∀ i, D i ≠ 0) :
    ∃ (w : Fin (K+1) → ℝ) (m : ℝ) (wins : ι → Bool → Bool → Prop),
      (∑ j, w j) = 1 ∧ Fintype.card ι ≤
        Fintype.card {x : ι × Bool × Bool // wins x.1 x.2.1 x.2.2} ∧
      ∀ i ε η, wins i ε η →
        (P i).a * moment w (k i) (side ε * radius K (k i-1)) *
          ((P i).a * moment w (k i) (side ε * radius K (k i))) < 0 ∧
        ∀ X ∈ Icc (radius K (k i-1)) (radius K (k i)),
          ((P i).c * moment w (P i).L (side ε * X) +
            if (P i).L = K+1 then m * D i else 0) *
            ((P i).b * moment w (P i).r (side ε * X) * side η ^ (P i).s) < 0 := by
  let T (i : ι) := test (P i) (hk i) (hd i)
  obtain ⟨σ,card⟩ := Test.select T
  suffices h : ∀ᶠ M : ℝ in atTop, ∀ i ε η, (T i).wins σ ε η →
      ∀ X ∈ Icc (radius K (k i-1)) (radius K (k i)),
        ((P i).c * moment (weight σ) (P i).L (side ε * X) +
          if (P i).L = K+1 then sign σ (K+1) * M * D i else 0) *
          ((P i).b * moment (weight σ) (P i).r (side ε * X) * side η ^ (P i).s) < 0 by
    obtain ⟨M,faces⟩ := h.exists
    exact ⟨weight σ,sign σ (K+1) * M,fun i => (T i).wins σ,total σ,card,
      fun i ε η success => ⟨horizontal (P i) (hk i) (hd i) success,faces i ε η success⟩⟩
  refine eventually_all.mpr fun i => eventually_all.mpr fun ε =>
    eventually_all.mpr fun η => ?_
  by_cases success : (T i).wins σ ε η
  · exact (vertical (P i) (hk i) (hd i) success).mono fun _ ok _ => ok
  exact Eventually.of_forall fun _ h => (success h).elim

end
end Max.Hypotheses.PolyMax.Stencil
