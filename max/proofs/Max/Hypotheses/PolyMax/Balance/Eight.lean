import Max.Hypotheses.PolyMax.Balance.Eight.Verification
import Max.Hypotheses.PolyMax.Balance.Five
import Max.Hypotheses.PolyMax.Witness.Sound

/-! # Sharpness of the five-site bound

The signed planar array has exactly eight equilibria off the coordinate
plane. All eight are regular. They exhaust both the off-span locus and
the exceptional locus. The contraction test supplies eight roots and
the rank-two theorem excludes any further exceptional points.
-/

namespace Max.Hypotheses.PolyMax.Balance.Eight

open Electrostatics Lift Witness Metric

set_option autoImplicit false
noncomputable section

def positions (i : Fin 5) : Space := WithLp.toLp 2 fun j => (sites i j : ℝ)

def strengths (i : Fin 5) : ℝ := charges i

theorem injective : Function.Injective positions := by
  intro i j e
  apply distinct
  funext k
  have eq : (sites i k : ℝ) = (sites j k : ℝ) := congrArg (fun x : Space => x k) e
  exact_mod_cast eq

theorem charged (i : Fin 5) : strengths i ≠ 0 := by
  unfold strengths
  exact_mod_cast nonzero i

theorem planar (i : Fin 5) : positions i 2 = 0 := by
  change (sites i 2 : ℝ) = 0
  rw [height, Rat.cast_zero]

theorem off_span {x : Space} (h : x 2 ≠ 0) : x ∉ affineSpan ℝ (Set.range positions) := by
  let L : Space →ₗ[ℝ] ℝ := (EuclideanSpace.proj 2).toLinearMap
  have sub : affineSpan ℝ (Set.range positions) ≤ (LinearMap.ker L).toAffineSubspace := by
    apply affineSpan_le.mpr
    rintro _ ⟨i, rfl⟩
    exact planar i
  exact fun hx => h (sub hx)

/-- The checked roots lie in disjoint boxes, each clear of the plane. -/
theorem roots :
    ∃ x : Fin 8 → Space, Function.Injective x ∧
      ∀ k, Nondegenerate positions strengths (x k) ∧ x k 2 ≠ 0 ∧
        encode positions (x k) ∈ ball (boxes k).real.center (boxes k).real.radius := by
  have pass (k : Fin 8) : Passes (fun i j => positions i j) strengths (boxes k).real :=
    (passes_real sites charges (boxes k)).mpr (checked.1 k)
  choose x reg mem _ using fun k => (pass k).root (p := positions)
  refine ⟨x, ?_, fun k => ⟨reg k, ?_, mem k⟩⟩
  · intro i j eq
    by_contra ne
    have sep := (apart_real _ _).mpr (checked.2 ne)
    exact Set.disjoint_left.mp sep.disjoint (ball_subset_closedBall (mem i))
      (ball_subset_closedBall (eq.symm ▸ mem j))
  intro h
  have small : ‖encode positions (x k) - (boxes k).real.center‖ < (boxes k).real.radius := by
    rw [← dist_eq_norm, ← mem_ball]
    exact mem k
  have ht := (norm_le_pi_norm _ (.inl 2)).trans_lt small
  rw [Real.norm_eq_abs, Pi.sub_apply, show encode positions (x k) (.inl 2) = 0 from h,
    zero_sub, abs_neg] at ht
  have large : (boxes k).real.radius < |(boxes k).real.center (.inl 2)| := by
    simp only [Box.real]
    exact_mod_cast clear k
  exact large.not_ge ht.le

/-- All exceptional points are precisely the eight certified roots. -/
theorem exhaustive :
    ∃ x : Fin 8 → Space, Function.Injective x ∧
      (∀ k, Nondegenerate positions strengths (x k) ∧ x k 2 ≠ 0) ∧
      Set.range x = {y | Exceptional positions strengths y} := by
  obtain ⟨x, inj, hx⟩ := roots
  refine ⟨x, inj, fun k => ⟨(hx k).1, (hx k).2.1⟩, ?_⟩
  refine (Set.finite_range x).eq_of_subset_of_encard_le ?_ ?_
  · rintro _ ⟨i, rfl⟩
    exact exceptional_of_off_span (hx i).1.1 (off_span (hx i).2.1)
  have bound := exceptional_five charged (by simp) (hx 0).1.1 (off_span (hx 0).2.1)
    ((hx 0).1.isolated.mono fun _ h hy _ => h hy.2)
  exact bound.trans (by simpa using inj.encard_range)

/-- Any equilibrium off the plane is regular, including all three
physical coordinates in the derivative test. -/
theorem off_plane_regular {x : Space} (hx : Equilibrium positions strengths x) (h : x 2 ≠ 0) :
    Nondegenerate positions strengths x := by
  obtain ⟨_, _, roots, range⟩ := exhaustive
  obtain ⟨k, rfl⟩ := range.symm.subset (show x ∈ {y | Exceptional positions strengths y}
    from exceptional_of_off_span hx (off_span h))
  exact (roots k).1

theorem off_plane_eq :
    {x | Equilibrium positions strengths x ∧ x 2 ≠ 0} =
      {x | Exceptional positions strengths x} := by
  obtain ⟨_, _, roots, range⟩ := exhaustive
  refine Set.Subset.antisymm (fun _ h => exceptional_of_off_span h.1 (off_span h.2)) ?_
  rw [← range]
  rintro _ ⟨k, rfl⟩
  exact ⟨(roots k).1.1, (roots k).2⟩

theorem eight : {x | Equilibrium positions strengths x ∧ x 2 ≠ 0}.encard = 8 := by
  obtain ⟨_, inj, _, range⟩ := exhaustive
  rw [off_plane_eq, ← range]
  rw [← Set.image_univ, inj.encard_image, Set.encard_univ]
  simp

theorem sharp :
    {x | Equilibrium positions strengths x ∧
      x ∉ affineSpan ℝ (Set.range positions)}.encard = 8 := by
  apply le_antisymm
  · rw [← eight, off_plane_eq]
    exact Set.encard_mono fun _ h => exceptional_of_off_span h.1 h.2
  rw [← eight]
  exact Set.encard_mono fun _ h => ⟨h.1, off_span h.2⟩

end
end Max.Hypotheses.PolyMax.Balance.Eight
