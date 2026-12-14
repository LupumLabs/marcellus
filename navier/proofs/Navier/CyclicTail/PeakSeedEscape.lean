import Navier.CyclicTail.PeakSeedLeak
import Navier.CyclicTail.PeakSeedMoments
import Navier.CyclicTail.PeakRigidity
import Mathlib.Topology.Compactness.Lindelof

/-!
# Generic loss of finite support

A nonzero outer ray gives a nonzero derivative outside each fixed
cube, possibly at high order. Analyticity makes exact returns to
that cube isolated. This does not exclude an individual return time.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed

open ContinuousLinearMap Octant

set_option autoImplicit false
noncomputable section

local notation "Op" => Lattice →L[ℝ] Lattice

def returns (T : ℝ → Op) (x : Lattice) : Set ℝ :=
  {t | ∃ N, exterior N (T t x) = 0}

private theorem escape (T : ℝ → Op) (A : Op) (start : T 0 = 1)
    (analytic : ∀ t, AnalyticAt ℝ T t)
    (diff : ∀ t, HasDerivAt T (T t * -A) t)
    (step : ∀ {r : ℕ} {y : Lattice}, 2 < r → exterior r y = 0 → y (ray r) 0 ≠ 0 →
      exterior (r + 1) (A y) = 0 ∧ A y (ray (r + 1)) 0 ≠ 0)
    {R : ℕ} {x : Lattice} (h : 2 < R) (hx : exterior R x = 0) (nz : x (ray R) 0 ≠ 0) :
    (returns T x).Countable := by
  let Z (N : ℕ) := {t | exterior N (T t x) = 0}
  have sparse (N : ℕ) : (Z N).Countable := by
    have an : AnalyticOnNhd ℝ (fun t => exterior N (T t x)) Set.univ := fun t _ =>
      ((exterior N).analyticAt _).comp
        (((ContinuousLinearMap.apply ℝ Lattice x).analyticAt _).comp (analytic t))
    rcases an.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with all | rare
    · have go (k : ℕ) : ∃ y : Lattice, exterior (R + k) y = 0 ∧ y (ray (R + k)) 0 ≠ 0 ∧
          ∀ t, exterior N (T t y) = 0 := by
        induction k with
        | zero => exact ⟨x, hx, nz, fun t => all (Set.mem_univ t)⟩
        | succ k ih =>
          obtain ⟨y, supp, ne, zero⟩ := ih
          obtain ⟨supp', ne'⟩ := step (by omega) supp ne
          refine ⟨A y, supp', ne', fun t => ?_⟩
          have d := (exterior N).hasFDerivAt.comp_hasDerivAt t
            ((diff t).clm_apply (hasDerivAt_const (𝕜 := ℝ) t y))
          have dc : HasDerivAt (fun s => exterior N (T s y)) 0 t := by
            simp_rw [zero]
            exact hasDerivAt_const t _
          simpa only [map_zero, add_zero, zero_add, mul_apply_eq_comp, neg_apply, map_neg,
            neg_eq_zero] using d.unique dc
      obtain ⟨y, _, ne, zero⟩ := go (N + 1)
      have hy := zero 0
      rw [start, one_apply_eq_self] at hy
      have he := congrArg (fun v : Lattice => v (ray (R + (N + 1)))) hy
      dsimp only at he
      rw [exterior_apply, if_pos (show ∃ i, N < (ray (R + (N + 1)) i).natAbs from
        ⟨1, by simp [ray]; omega⟩)] at he
      exact (ne (by rw [he]; rfl)).elim
    · apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      have hc : (Z N)ᶜ ∈ Filter.codiscreteWithin (Set.univ : Set ℝ) := rare
      simpa using isDiscrete_of_codiscreteWithin hc
  exact (Set.countable_iUnion sparse).mono fun _ ht => Set.mem_iUnion.mpr ht

theorem countable_returns {R : ℕ} {x : Lattice} (h : 2 < R)
    (hx : exterior R x = 0) (nz : x (ray R) 0 ≠ 0) :
    (returns weightedFlow x ∪ returns (fun t => adjoint (weightedFlow t)) x).Countable := by
  have start : weightedFlow 0 = 1 := by simp [weightedFlow]
  apply Set.Countable.union
  · refine escape weightedFlow (-weightedGenerator) start weightedFlow_analytic
      (fun t => by rw [neg_neg]; exact weightedFlow_deriv_right t) ?_ h hx nz
    intro r y hr hy hn
    refine ⟨(generator_support hy).1, ?_⟩
    rw [(ray_action hr hy).1]
    exact mul_ne_zero (by positivity) hn
  · let starMap : Op →L[ℝ] Op := (starL' ℝ).toContinuousLinearMap
    refine escape (fun t => adjoint (weightedFlow t)) (adjoint (-weightedGenerator))
      (by simp [start]) (fun t => (starMap.analyticAt _).comp (weightedFlow_analytic t))
      (fun t => ?_) ?_ h hx nz
    · simpa only [star_mul, star_eq_adjoint, map_neg, neg_neg] using (weightedFlow_deriv t).star
    intro r y hr hy hn
    refine ⟨(generator_support hy).2, ?_⟩
    rw [(ray_action hr hy).2]
    exact mul_ne_zero (div_ne_zero (by norm_num) (by positivity)) hn

namespace Seed

/-- Outside one countable set of times, both propagated inputs have
infinite support in both directions. -/
theorem escape_times :
    let T := fun t => adjoint (weightedFlow t)
    let a := (frame 15).synth u
    let b := (frame 15).synth z
    ((returns weightedFlow a ∪ returns T a) ∪ (returns weightedFlow b ∪ returns T b)).Countable := by
  let i : Index 15 := ⟨(0, 11, 1), by decide⟩
  have both : trial i.val ≠ 0 ∧ correction i.val ≠ 0 := by unfold i; decide +kernel
  have rep (v : Index 15 → ℝ) : (frame 15).synth v (ray 11) 0 = v i := by
    have keyEq : (frame 15).rep i = (ray 11, 0) := by unfold i; decide
    simpa only [keyEq] using (frame 15).synth_rep v i
  apply Set.Countable.union
  · apply countable_returns (by decide : 2 < 11) lattice.2.2.2.1
    rw [rep, u, Pi.smul_apply, smul_eq_mul]
    have pos := ((frame 15).mass_pos_iff raw).mpr raw_ne
    exact mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr pos).ne')
      (div_ne_zero (Int.cast_ne_zero.mpr both.1) (by norm_num))
  · apply countable_returns (by decide : 2 < 11) lattice.2.2.2.2
    rw [rep]
    exact div_ne_zero (Int.cast_ne_zero.mpr both.2) (by norm_num)

end Seed
end
end Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.countable_returns' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.countable_returns

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.escape_times' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.escape_times
