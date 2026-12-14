import Max.BackwardEuler.NeutralQuadraticEnvelope
import Mathlib.Topology.Baire.Lemmas

/-! # Essential pieces of a finite quadratic maximum

A quadratic piece that strictly wins anywhere also wins on an open set.
If another finite family gives the same maximum, one of its pieces must
agree with the winner on an open set, which forces equality of the forms.
-/

namespace Max.NeutralQuadraticEnvelope

set_option autoImplicit false

open Set

private theorem form_eq_of_eqOn_open {q p : QuadraticForm ℝ State} {s : Set State}
    (open_set : IsOpen s) (nonempty : s.Nonempty) (agree : Set.EqOn q p s) : q = p := by
  obtain ⟨center, hc⟩ := nonempty
  obtain ⟨r, hr, ball_subset⟩ := Metric.isOpen_iff.1 open_set center hc
  ext z
  let a : ℝ := r / (‖z‖ + 1)
  have hden : 0 < ‖z‖ + 1 := by positivity
  have ha : 0 < a := div_pos hr hden
  have displacement : ‖a • z‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    change r / (‖z‖ + 1) * ‖z‖ < r
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    linarith
  have plus : q (center + a • z) = p (center + a • z) := by
    apply agree (ball_subset _)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact displacement
  have minus : q (center + -(a • z)) = p (center + -(a • z)) := by
    apply agree (ball_subset _)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_neg]
    exact displacement
  simp only [QuadraticMap.map_add, QuadraticMap.map_neg, QuadraticMap.polar_neg_right] at plus minus
  have scaled : q (a • z) = p (a • z) := by linarith only [plus, minus, agree hc]
  rw [q.map_smul, p.map_smul, smul_eq_mul, smul_eq_mul] at scaled
  exact mul_left_cancel₀ (mul_ne_zero ha.ne' ha.ne') scaled

/-- Each strict winner must occur in every finite quadratic representation of the same maximum. -/
theorem exact_quadratic_maximum_card_le {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (Q : I → QuadraticForm ℝ State) (P : J → QuadraticForm ℝ State)
    (strictWinner : ∀ i, ∃ x : State, ∀ j, j ≠ i → Q j x < Q i x)
    (equalMax : ∀ x : State, quadraticMaximum Q x = quadraticMaximum P x) :
    Fintype.card I ≤ Fintype.card J := by
  classical
  have matching (i : I) : ∃ j, Q i = P j := by
    let U : Set State := ⋂ k : {k : I // k ≠ i}, {x | Q k.1 x < Q i x}
    have open_win : IsOpen U := isOpen_iInter_of_finite fun k =>
      isOpen_lt (form_continuous (Q k.1)) (form_continuous (Q i))
    obtain ⟨x, hx⟩ := strictWinner i
    have win_nonempty : U.Nonempty := ⟨x, Set.mem_iInter.2 (fun k => hx k.1 k.2)⟩
    by_contra! different
    let E (j : J) : Set State := {x | Q i x = P j x}
    have dense_avoid (j : J) : Dense (E j)ᶜ := by
      rw [← interior_eq_empty_iff_dense_compl]
      by_contra h
      have nonempty := Set.nonempty_iff_ne_empty.2 h
      exact different j (form_eq_of_eqOn_open isOpen_interior nonempty
        (fun _ hy => (interior_subset hy : _ ∈ E j)))
    have open_avoid (j : J) : IsOpen (E j)ᶜ :=
      (isClosed_eq (form_continuous (Q i)) (form_continuous (P j))).isOpen_compl
    have avoid : Dense (⋂ j, (E j)ᶜ) := by
      rw [← Set.sInter_range]
      exact (Set.finite_range _).dense_sInter (by rintro _ ⟨j, rfl⟩; exact open_avoid j)
        (by rintro _ ⟨j, rfl⟩; exact dense_avoid j)
    obtain ⟨y, hy_avoid, hy_win⟩ := avoid.exists_mem_open open_win win_nonempty
    have winner : quadraticMaximum Q y = Q i y := by
      refine le_antisymm (Finset.sup'_le _ _ ?_) (Finset.le_sup' (fun k => Q k y) (Finset.mem_univ i))
      intro k _
      by_cases eq : k = i
      · rw [eq]
      · exact le_of_lt (Set.mem_iInter.1 hy_win ⟨k, eq⟩)
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => P j y)
    exact (Set.mem_iInter.1 hy_avoid j) (winner.symm.trans ((equalMax y).trans hj))
  choose index same using matching
  apply Fintype.card_le_of_injective index
  intro i k indices
  by_contra different
  obtain ⟨x, hx⟩ := strictWinner i
  have h : Q i = Q k := by rw [same i, same k, indices]
  exact (ne_of_lt (hx k (Ne.symm different))) (congrArg (fun q : QuadraticForm ℝ State => q x) h.symm)

end Max.NeutralQuadraticEnvelope

/-- info: 'Max.NeutralQuadraticEnvelope.exact_quadratic_maximum_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.exact_quadratic_maximum_card_le
