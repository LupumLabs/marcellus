import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The finite positive cone alternative

In finite dimensions, either a nonzero linear test is nonnegative on every
generator, or every vector is an exact finite positive combination of generators.
We use a supporting hyperplane at zero. The positive cone need not be closed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ConverseCone

open Module Finset Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (g : ι → E) {z : E}

/-- A finite conic combination. Allow zero weights here. -/
def hull : Set E :=
  {z | ∃ (s : Finset ι) (w : ι → ℝ), (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i • g i = z}

theorem zero_mem : (0 : E) ∈ hull g := ⟨∅, 0, by simp⟩

theorem generator_mem (i : ι) : g i ∈ hull g := by
  exact ⟨{i}, fun _ => 1, by simp⟩

theorem scale {t : ℝ} (ht : 0 ≤ t) (hz : z ∈ hull g) : t • z ∈ hull g := by
  obtain ⟨s, w, hw, rfl⟩ := hz
  refine ⟨s, fun i => t * w i, fun i hi => mul_nonneg ht (hw i hi), ?_⟩
  simp only [smul_sum, mul_smul]

theorem add {x y : E} (hx : x ∈ hull g) (hy : y ∈ hull g) : x + y ∈ hull g := by
  classical
  obtain ⟨s, w, hw, rfl⟩ := hx
  obtain ⟨t, r, hr, rfl⟩ := hy
  refine ⟨s ∪ t, fun i => (if i ∈ s then w i else 0) + if i ∈ t then r i else 0, ?_, ?_⟩
  · intro i _
    exact add_nonneg (by split <;> [exact hw i ‹_›; exact le_rfl])
      (by split <;> [exact hr i ‹_›; exact le_rfl])
  · simp only [add_smul, sum_add_distrib, ite_smul, zero_smul, sum_ite_mem]
    rw [inter_eq_right.mpr subset_union_left, inter_eq_right.mpr subset_union_right]

theorem convex : Convex ℝ (hull g) :=
  fun _ hx _ hy _ _ ha hb _ => add g (scale g ha hx) (scale g hb hy)

variable [FiniteDimensional ℝ E]

/-- If there is no separating direction, the finite cone contains a neighbourhood
of zero. Full dimension follows first, by applying the hypothesis to the annihilator. -/
theorem interior_zero
    (h : ∀ L : Dual ℝ E, (∀ i, 0 ≤ L (g i)) → L = 0) : (0 : E) ∈ interior (hull g) := by
  have full : vectorSpan ℝ (hull g) = ⊤ := by
    rw [← Submodule.dualAnnihilator_eq_bot_iff, eq_bot_iff]
    intro L hL
    change L = 0
    apply h
    intro i
    have hi : g i ∈ vectorSpan ℝ (hull g) := by
      simpa using vsub_mem_vectorSpan ℝ (generator_mem g i) (zero_mem g)
    exact ((Submodule.mem_dualAnnihilator L).mp hL _ hi).ge
  have dim : (interior (hull g)).Nonempty := by
    rw [(convex g).interior_nonempty_iff_affineSpan_eq_top,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E ⟨0, zero_mem g⟩]
    exact full
  by_contra bad
  obtain ⟨F, nz, bound⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex g) bad dim
  have eq : -F.toLinearMap = 0 := by
    refine h _ fun i => ?_
    change 0 ≤ -F (g i)
    simpa using bound _ (generator_mem g i)
  exact nz (by ext x; exact LinearMap.congr_fun (neg_eq_zero.mp eq) x)

/-- Exact realization, without any passage to limits of source measures. -/
theorem universal
    (h : ∀ L : Dual ℝ E, (∀ i, 0 ≤ L (g i)) → L = 0) (z : E) : z ∈ hull g := by
  have c : Tendsto (fun t : ℝ => t • z) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => t • z) by fun_prop).tendsto 0
  have near : ∀ᶠ t in 𝓝[>] (0 : ℝ), t • z ∈ hull g :=
    (c.mono_left nhdsWithin_le_nhds).eventually
      (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp (interior_zero g h)))
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hz⟩ := (pos.and near).exists
  have hp : 0 < t := ht
  simpa only [inv_smul_smul₀ hp.ne'] using scale g (inv_pos.mpr hp).le hz

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ConverseCone
