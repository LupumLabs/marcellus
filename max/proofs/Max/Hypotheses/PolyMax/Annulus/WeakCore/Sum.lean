import Max.Hypotheses.PolyMax.Annulus.WeakCore.Gap

/-! # One nearby array for every core sign choice -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakCore

open Filter Topology ComplexRoots

set_option autoImplicit false
noncomputable section

open Electrostatics Sheet OneSite
open scoped Classical

variable {n : ℕ} {p : Fin n → Space} {o : Fin n} {M : ℝ} {T : Finset (Fin n)}
  {q : Fin n → ℝ} {J : Type} [Fintype J] {s : J → Signs n}

theorem Scale.injective (scale : Scale p o M) : Function.Injective p := by
  intro i j eq
  by_contra ne
  have h := Survival.pair_separation scale.pos.le scale.mark ne
  norm_num [eq] at h

theorem Scale.near (scale : Scale p o M) : ∀ᶠ r in 𝓝 p, Scale r o (2*M) := by
  have big : M < 2*M := by linarith [scale.large]
  have bounded : ∀ᶠ r in 𝓝 p, ∀ i, ‖r i‖ ≤ 2*M := by
    refine eventually_all.mpr fun i => ?_
    have cont : Continuous (fun r : Fin n → Space => ‖r i‖) := by fun_prop
    exact (cont.continuousAt.eventually (gt_mem_nhds ((scale.sites i).trans_lt big))).mono
      fun _ h => le_of_lt h
  filter_upwards [bounded,scale.mark.eventually (by linarith [scale.large])] with r hr hm
  exact ⟨scale.large.trans big.le,scale.size.trans big.le,hr,hm⟩

private theorem regular_sum (scale : Scale p o M) (gap : Gap q o T M)
    (inj : Function.Injective s) (aligned : ∀ j, Aligned T o (s j))
    (reg : ∀ j x, Equilibrium p (charges q (s j)) x → Nondegenerate p (charges q (s j)) x) :
    (∑ j, (isolatedLocus p (charges q (s j))).ncard) ≤ budget n T.card := by
  let E (j) := isolatedLocus p (charges q (s j))
  letI (j : J) : Fintype (E j) := (isolated_equilibria_finite _ _).1.fintype
  let signs (y : Σ j, E j) := s y.1
  let place (y : Σ j, E j) := y.2.val
  have distinct (y z : Σ j, E j) (same : signs y = signs z) (loc : place y = place z) :
      y = z := by
    obtain ⟨i,x⟩ := y
    obtain ⟨j,w⟩ := z
    have eq : i = j := inj same
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext loc : x = w)
  have bound := gap.regular scale (s := signs) (x := place) (fun y => aligned y.1)
    distinct (fun y => reg y.1 _ y.2.property.1)
  rw [Fintype.card_sigma] at bound
  simpa only [Set.fintypeCard_eq_ncard,E] using bound

/-- A common displacement makes all sheets regular without decreasing their
total count. Zero strengths outside the anchor are permitted. -/
theorem sum_bound (scale : Scale p o M) (gap : Gap q o T (2*M))
    (inj : Function.Injective s) (aligned : ∀ j, Aligned T o (s j)) :
    (∑ j, (isolatedLocus p (charges q (s j))).ncard) ≤ budget n T.card := by
  have cont : Continuous (move p o) := continuous_pi fun i => continuous_move p o i
  have tend : Tendsto (move p o) (𝓝 0) (𝓝 p) := by
    simpa only [move_zero] using (cont.continuousAt (x := 0)).tendsto
  obtain ⟨δ,hd,ok⟩ := Metric.eventually_nhds_iff.mp (tend.eventually scale.near)
  obtain ⟨v,_,small,_,_,reg,le⟩ := regularize_weighted
    (q := fun j => charges q (s j)) scale.injective o
    (fun j => mul_ne_zero (polarity_ne _) gap.active) hd
    (D := fun _ => Set.univ) (fun _ _ _ => univ_mem)
    (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
    (fun _ => 1) (fun _ => zero_le_one)
  have bound := regular_sum (ok (y := v) (by simpa only [dist_zero_right] using small))
    gap inj aligned reg
  refine le_trans ?_ bound
  simp only [one_mul,Set.inter_univ] at le
  exact_mod_cast le

end
end Max.Hypotheses.PolyMax.Annulus.WeakCore
