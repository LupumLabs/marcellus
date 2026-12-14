import Max.Hypotheses.Electrostatics.SevenPhysical

/-! # Directed separation by affine spans at a complex boundary point

On cospherical sites the gradient test applies to every affine relation.
Assume the coefficient at the chosen site is nonzero.
Normalize it by the square of a disappearing root. The resulting values vanish
in the limit at sites with relatively larger roots and hence on their affine
span, while the value at the chosen site stays nonzero.
-/

namespace Max.Hypotheses.Electrostatics.SevenSystem

open Filter Topology

set_option autoImplicit false

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {a s : ι → ℂ} {t : ℕ → ι → ℂ} {i j : ι} {c : V}

private theorem weights_of_span {J : Set ι} {x : V}
    (hx : x ∈ affineSpan ℝ (p '' J)) :
    ∃ w : ι → ℝ, moments p w = (1, x) ∧ ∀ k, k ∉ J → w k = 0 := by
  classical
  refine affineSpan_induction (p := fun y =>
    ∃ w : ι → ℝ, moments p w = (1, y) ∧ ∀ k, k ∉ J → w k = 0) hx ?_ ?_
  · intro x h
    obtain ⟨k, hk, rfl⟩ := h
    refine ⟨Pi.single k 1, by simp [moments, Pi.single_apply], ?_⟩
    intro l hl
    have hlk : l ≠ k := by rintro rfl; exact hl hk
    simp [hlk]
  · intro r x y z hx hy hz
    obtain ⟨u, hu, su⟩ := hx
    obtain ⟨v, hv, sv⟩ := hy
    obtain ⟨w, hw, sw⟩ := hz
    refine ⟨r • (u - v) + w, ?_, ?_⟩
    · simp [hu, hv, hw, vadd_eq_add, vsub_eq_sub]
    · intro k hk
      simp [su k hk, sv k hk, sw k hk]

private theorem gradient_average {x : ι → ℂ} (hc : Center p c)
    (sol : Solution (relations p) a x) {w : ι → ℝ} (hw : moments p w = (1, p i)) :
    ∑ k, a k * (w k : ℂ) / x k ^ 2 = a i / x i ^ 2 := by
  classical
  let d : ι → ℝ := w - Pi.single i 1
  have hd : d ∈ zeroRelations p := by
    rw [sphere_relations hc, LinearMap.mem_ker]
    have he : moments p (Pi.single i 1) = (1, p i) := by simp [moments, Pi.single_apply]
    rw [show d = w - Pi.single i 1 from rfl, map_sub, hw, he, sub_self]
  have hm : (fun k => (d k : ℂ)) ∈ relations p := by
    change (fun k => (d k : ℂ).re) ∈ zeroRelations p ∧
      (fun k => (d k : ℂ).im) ∈ zeroRelations p
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hd, (zeroRelations p).zero_mem⟩
  have h := sol.grad _ hm
  simpa [d, Pi.single_apply, mul_sub, sub_div, Finset.sum_sub_distrib, sub_eq_zero,
    apply_ite Complex.ofReal, mul_ite, ite_div] using h

/-- Any set of root coordinates that dominate the i-th coordinate
asymptotically has affine span missing the corresponding site. -/
theorem gradient_separation_of_ratios (hc : Center p c) (hai : a i ≠ 0)
    (sol : ∀ n, Solution (relations p) a (t n)) {J : Set ι}
    (ratio : ∀ k ∈ J, Tendsto (fun n => t n i / t n k) atTop (𝓝 0)) :
    p i ∉ affineSpan ℝ (p '' J) := by
  intro hin
  obtain ⟨w, hw, support⟩ := weights_of_span hin
  have term (k : ι) : Tendsto (fun n => t n i ^ 2 * (a k * (w k : ℂ) / t n k ^ 2))
      atTop (𝓝 0) := by
    by_cases hk : k ∈ J
    · have h := ((ratio k hk).pow 2).const_mul (a k * (w k : ℂ))
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at h
      apply h.congr'
      exact Eventually.of_forall fun n => by simp only [div_pow]; ring
    simp [support k hk]
  have h := tendsto_finsetSum Finset.univ fun k _ => term k
  simp only [← Finset.mul_sum, gradient_average hc (sol _) hw,
    mul_div_cancel₀ _ (pow_ne_zero 2 ((sol _).ne i)), Finset.sum_const_zero] at h
  exact hai (tendsto_nhds_unique tendsto_const_nhds h)

/-- A boundary where tᵢ/tⱼ tends to zero separates pᵢ from pⱼ and the
whole nonzero support of the limiting vector, even if tⱼ also tends to zero. -/
theorem gradient_separation (hc : Center p c) (ha : ∀ k, a k ≠ 0)
    (sol : ∀ n, Solution (relations p) a (t n)) (lim : Tendsto t atTop (𝓝 s))
    (hi : s i = 0) (ratio : Tendsto (fun n => t n i / t n j) atTop (𝓝 0)) :
    p i ∉ affineSpan ℝ (insert (p j) (p '' {k | s k ≠ 0})) := by
  rw [← Set.image_insert_eq]
  apply gradient_separation_of_ratios hc (ha i) sol
  rintro k (rfl | hk)
  · exact ratio
  have hl := tendsto_pi_nhds.mp lim
  have h := (hl i).div (hl k) hk
  rw [hi, zero_div] at h
  exact h

end Max.Hypotheses.Electrostatics.SevenSystem
