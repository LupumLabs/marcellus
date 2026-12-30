import Max.Hypotheses.PolyMax.Energy.RootTest.Dimension
import Max.Hypotheses.PolyMax.Energy.RootTest.Small

/-! # Exact distributional Laplacian of the square root of the field magnitude

The compact equilibrium set on a test support has Hausdorff dimension
at most one. Cover it by a nonnegative test β with arbitrarily small
Laplacian integral. Cutting the original test away from the zeros costs
at most a constant multiple of that integral, by positivity. This gives
the reverse inequality to Fatou's lemma for arbitrary signed strengths.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics Filter Topology MeasureTheory Laplacian RootTest
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {φ : Space → ℝ}

namespace RootTest

private theorem approx_test (f : Test p φ) (pos : ∀ x, 0 ≤ φ x)
    (dim : dimH {x | Equilibrium p q x} ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ, Test p ψ ∧ (∀ x, 0 ≤ ψ x) ∧ ψ ≤ φ ∧ (∀ x ∈ tsupport ψ, field p q x ≠ 0) ∧
      action p q φ - ε ≤ action p q ψ := by
  let s := tsupport φ ∩ field p q ⁻¹' {0}
  have zero (x) (hx : x ∈ s) : Equilibrium p q x := ⟨f.off x hx.1, hx.2⟩
  by_cases ne : s.Nonempty
  · have cont : ContinuousOn (field p q) (tsupport φ) :=
      fun x hx => (analyticAt_field (f.off x hx) q).continuousAt.continuousWithinAt
    have comp : IsCompact s := IsCompact.of_isClosed_subset f.compact
      (cont.preimage_isClosed_of_isClosed (isClosed_tsupport _) isClosed_singleton)
      Set.inter_subset_left
    obtain ⟨C, hC⟩ := f.compact.exists_bound_of_continuousOn f.smooth.continuous.continuousOn
    let M := |C| + 1
    have hm : 0 < 2 * M := by unfold M; positivity
    obtain ⟨β, b, bn, big, cost⟩ := small_test comp ne zero
      ((dimH_mono (show s ⊆ {x | Equilibrium p q x} from fun _ hx => zero _ hx)).trans dim)
      (div_pos hε hm)
    let cutoff := fun x => 1 - Real.smoothTransition (2 * β x - 1)
    let ψ := φ * cutoff
    have sm : ContDiff ℝ 2 cutoff := contDiff_const.sub
      ((Real.smoothTransition.contDiff (n := 2)).comp
        ((contDiff_const.mul b.smooth).sub contDiff_const))
    have test : Test p ψ := f.mul sm
    have ps (x) : 0 ≤ ψ x :=
      mul_nonneg (pos x) (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    have below : ψ ≤ φ := fun x =>
      mul_le_of_le_one_right (pos x) (sub_le_self _ (Real.smoothTransition.nonneg _))
    refine ⟨ψ, test, ps, below, ?_, ?_⟩
    · intro x hx eq
      have xs : x ∈ s := ⟨tsupport_mul_subset_left hx, eq⟩
      apply notMem_tsupport_iff_eventuallyEq.mpr _ hx
      filter_upwards [big x xs] with y hy
      simp [ψ, cutoff, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * β y - 1 by linarith)]
    have dom : φ ≤ ψ + (2*M) • β := by
      intro x
      change φ x ≤ ψ x + 2*M * β x
      by_cases h : 2 * β x - 1 ≤ 0
      · have e : ψ x = φ x := by simp [ψ, cutoff, Real.smoothTransition.zero_of_nonpos h]
        rw [e]
        exact le_add_of_nonneg_right (mul_nonneg hm.le (bn x))
      have u : φ x ≤ M := by
        by_cases hx : x ∈ tsupport φ
        · have le := hC x hx
          rw [Real.norm_eq_abs] at le
          unfold M
          linarith [le_abs_self (φ x), le_abs_self C]
        rw [image_eq_zero_of_notMem_tsupport hx]
        unfold M
        positivity
      exact le_trans u (le_add_of_nonneg_of_le (ps x) (by nlinarith))
    have bound := action_mono f (test.add (b.smul (2*M))) q dom
    rw [action_add test (b.smul (2*M)), action_smul b] at bound
    linarith [(lt_div_iff₀ hm).mp cost]
  exact ⟨φ, f, pos, le_rfl, fun x hx e => (ne ⟨x,hx,e⟩).elim, sub_le_self _ hε.le⟩

theorem exact_test (f : Test p φ) (pos : ∀ x, 0 ≤ φ x)
    (dim : dimH {x | Equilibrium p q x} ≤ 1) :
    (∫⁻ x, ENNReal.ofReal (φ x * density p q x)) = ENNReal.ofReal (action p q φ) := by
  refine le_antisymm (lower q f.smooth f.compact pos f.off) ?_
  have t : Tendsto (fun ε : ℝ => action p q φ - ε) (𝓝[>] 0) (𝓝 (action p q φ)) := by
    have t : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [sub_zero] using (tendsto_const_nhds (x := action p q φ)).sub t
  apply le_of_tendsto (ENNReal.tendsto_ofReal t)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨ψ, test, nonneg, le, away, bound⟩ := approx_test f pos dim hε
  refine (ENNReal.ofReal_le_ofReal bound).trans ?_
  rw [regular_action test nonneg away]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le x) (density_nonneg p q x))

end RootTest

/-- There is no singular mass at the equilibria of a signed array. -/
theorem root_test_eq [NeZero n] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (smooth : ContDiff ℝ 2 φ) (compact : HasCompactSupport φ) (pos : ∀ x, 0 ≤ φ x)
    (off : ∀ x ∈ tsupport φ, ∀ i, x ≠ p i) :
    (∫⁻ x, ENNReal.ofReal (if domain p q x then φ x *
      (Real.sqrt ‖field p q x‖ * defect p q x / 4) else 0)) =
      ENNReal.ofReal (∫ x, Real.sqrt ‖field p q x‖ * (Δ φ) x) := by
  refine Eq.trans ?_ (exact_test ⟨smooth, compact, off⟩ pos (dimH_equilibria hp ⟨0, hq 0⟩))
  apply lintegral_congr
  intro x
  by_cases h : domain p q x
  · rw [if_pos h, density, if_pos h, laplacian_root h]
    rfl
  simp [density, h]

end
end Max.Hypotheses.PolyMax.Energy
