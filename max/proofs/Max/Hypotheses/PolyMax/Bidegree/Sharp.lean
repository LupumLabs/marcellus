import Max.Hypotheses.PolyMax.Bidegree.Sharp.Walsh

/-! # Sharpness of the half-degree orientation criterion

For m independent quadratics with roots one and two, select the points
of positive Jacobian determinant. This family has positive coordinates,
simple roots and determinant exactly one. Interpolation is possible
precisely from second degree ⌊m/2⌋ onward.

The equations here test the general bidegree argument. They do not impose
the reciprocal distances of a physical Coulomb field.
-/

namespace Max.Hypotheses.PolyMax.Bidegree.Sharp

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {d : Degree}

/-- The test values themselves can be taken to be signs. -/
theorem obstruction (small : d.2 < m/2) :
    ∃ c : Selected m → ℝ, (∀ t, c t ^ 2 = 1) ∧
      ∀ f ∈ level Empty (Fin m) d, ∑ t, c t * f (point t) = 0 := by
  obtain ⟨s,_,size⟩ := Finset.exists_subset_card_eq
    (show m / 2 ≤ (Finset.univ : Finset (Fin m)).card by simp; omega)
  exact ⟨fun t => character s t.val,fun t => character_sq s t.val,
    fun _ hf => walsh hf s (by omega) (by omega)⟩

theorem interpolates_iff : Interpolates (@point m) d ↔ m/2 ≤ d.2 := by
  refine ⟨fun onto => ?_,upper⟩
  by_contra! lt
  obtain ⟨c,sq,zero⟩ := obstruction (d := d) lt
  obtain ⟨f,h⟩ := onto c
  have val (t) : f.val (point t) = c t := congrFun h t
  have sum := zero f.val f.property
  simp_rw [val,← pow_two,sq] at sum
  simp at sum

/-- A single family realizes the threshold simultaneously for all
requested bidegrees, including those with arbitrary first degree. -/
theorem sharp (m : ℕ) (hm : 0 < m) :
    2 * Fintype.card (Selected m) = 2^m ∧
    Function.Injective (@point m) ∧
    (∀ j, (fun z => system m z j) ∈ level Empty (Fin m) (0,2)) ∧
    (∀ t : Selected m, (∀ j, 0 < coord j (point t)) ∧ system m (point t) = 0 ∧
      Function.Bijective (fderiv ℝ (system m) (point t)) ∧
      (jacobian (system m) (point t)).det = 1) ∧
    ∀ d : Degree, Interpolates (@point m) d ↔ m/2 ≤ d.2 :=
  ⟨card_selected hm,injective,degree,fun t => ⟨positive t,root t,simple t,determinant t⟩,
    fun _ => interpolates_iff⟩

end
end Max.Hypotheses.PolyMax.Bidegree.Sharp
