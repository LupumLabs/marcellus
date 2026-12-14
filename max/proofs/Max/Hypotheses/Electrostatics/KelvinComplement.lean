import Max.Hypotheses.Electrostatics.SevenPlane
import Max.Hypotheses.Electrostatics.SevenPhysical

/-! # Disjoint supports at an unpaired coordinate

On the support of a test vector, a disjoint nonzero relation removes
one dimension. Two independent coordinates determine all the rest.
A vanishing ratio can then isolate one term of the gradient equation.
-/

namespace Max.Hypotheses.Electrostatics.SevenSystem

open Filter Module Topology

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {W : Submodule ℂ (ι → ℂ)} {a : ι → ℂ}
  {u v : ι → ℂ} {i j k : ι}

private theorem pair_chart (dim : finrank ℂ W = 3) (hu : u ∈ W) (nu : u ≠ 0)
    (ui : u i = 0) (uj : u j = 0) (uk : u k = 0) (hv : v ∈ W) (vj : v j ≠ 0)
    (free : ∃ w ∈ W, w j = 0 ∧ w i ≠ 0) :
    ∃ α β : ℂ, ∀ w ∈ W, w k = α * w i + β * w j := by
  obtain ⟨w, hw, wj, wi⟩ := free
  let x := (w i)⁻¹ • w
  let y := (v j)⁻¹ • (v - v i • x)
  have hx : x ∈ W := W.smul_mem _ hw
  have hy : y ∈ W := W.smul_mem _ (W.sub_mem hv (W.smul_mem _ hx))
  have xi : x i = 1 := by simp [x, wi]
  have xj : x j = 0 := by simp [x, wj]
  have yi : y i = 0 := by simp [y, xi]
  have yj : y j = 1 := by simp [y, xj, vj]
  let L := W ⊓ LinearMap.ker (LinearMap.proj j : (ι → ℂ) →ₗ[ℂ] ℂ)
  let K := L ⊓ LinearMap.ker (LinearMap.proj i : (ι → ℂ) →ₗ[ℂ] ℂ)
  have l : L < W := lt_of_le_not_ge inf_le_left (fun h => vj (h hv).2)
  have d : K < L := by
    refine lt_of_le_not_ge inf_le_left fun h => ?_
    exact one_ne_zero (xi.symm.trans (h (show x ∈ L from ⟨hx, xj⟩)).2)
  have line : ℂ ∙ u = K := by
    have mem : u ∈ K := ⟨⟨hu, uj⟩, ui⟩
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr mem)
    rw [finrank_span_singleton nu]
    have r := Submodule.finrank_lt_finrank_of_lt l
    have s := Submodule.finrank_lt_finrank_of_lt d
    omega
  refine ⟨x k, y k, fun z hz => ?_⟩
  have mem : z - (z i • x + z j • y) ∈ K := by
    refine ⟨⟨W.sub_mem hz (W.add_mem (W.smul_mem _ hx) (W.smul_mem _ hy)), ?_⟩, ?_⟩
    · simp [LinearMap.mem_ker, xj, yj]
    simp [LinearMap.mem_ker, xi, yi]
  rw [← line, Submodule.mem_span_singleton] at mem
  obtain ⟨r, eq⟩ := mem
  have e := congrFun eq k
  simp only [Pi.smul_apply, smul_eq_mul, uk, mul_zero, Pi.sub_apply, Pi.add_apply] at e
  linear_combination -e

omit [Fintype ι] in
private theorem transfer_ratio {t : ℕ → ι → ℂ}
    (nz : ∀ n j, t n j ≠ 0) {α β : ℂ}
    (chart : ∀ n, cube (t n) k = α * cube (t n) i + β * cube (t n) j)
    (lim : Tendsto (fun n => t n i / t n k) atTop (𝓝 0)) :
    Tendsto (fun n => t n i / t n j) atTop (𝓝 0) := by
  let r (n) := (t n i / t n k) ^ 3
  have hr : Tendsto r atTop (𝓝 0) := by simpa [r] using lim.pow 3
  have den : Tendsto (fun n => 1 - α * r n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (hr.const_mul α)
  have cube_lim : Tendsto (fun n => (t n i / t n j) ^ 3) atTop (𝓝 0) := by
    have h := (hr.const_mul β).div den one_ne_zero
    rw [mul_zero, zero_div] at h
    apply h.congr'
    filter_upwards [den.eventually_ne one_ne_zero] with n hn
    apply (div_eq_iff hn).mpr
    unfold r
    rw [div_pow, div_pow]
    field_simp [nz]
    have e := chart n
    unfold cube at e
    linear_combination -e
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp cube_lim (ε ^ 3) (pow_pos hε _)] with n hn
  apply lt_of_pow_lt_pow_left₀ 3 hε.le
  rwa [dist_zero_right, ← norm_pow, ← dist_zero_right]

/-- Varying a ratio within one of two disjoint supports cannot isolate
an unpaired numerator. No bound on the number of coordinates is needed. -/
theorem no_complement (dim : finrank ℂ W = 3) (ha : ∀ i, a i ≠ 0)
    {i : ι} (free : ∀ j, j ≠ i → ∃ w ∈ W, w j = 0 ∧ w i ≠ 0)
    {u v : ι → ℂ} (hu : u ∈ W) (hv : v ∈ W) (nu : u ≠ 0) (vi : v i ≠ 0)
    (disj : ∀ j, v j ≠ 0 → u j = 0)
    (vary : ∃ k, v k ≠ 0 ∧ (ratios W W a i k).Infinite) : False := by
  classical
  obtain ⟨k, vk, inf⟩ := vary
  obtain ⟨t, _, sol, mem, _, _, _, _, lim⟩ := ratio_boundary inf
  have term (j) : Tendsto (fun n => t n i ^ 2 * (a j * v j / t n j ^ 2))
      atTop (𝓝 (if j = i then a i * v i else 0)) := by
    by_cases ji : j = i
    · subst j
      simp only [if_true, mul_div_cancel₀ _ (pow_ne_zero 2 ((sol _).ne i))]
      exact tendsto_const_nhds
    rw [if_neg ji]
    by_cases vj : v j = 0
    · simp [vj]
    obtain ⟨α, β, eq⟩ := pair_chart dim hu nu (disj i vi) (disj j vj)
      (disj k vk) hv vj (free j ji)
    have h := transfer_ratio (fun n => (sol n).ne) (fun n => eq _ (mem n)) lim
    have g := (h.pow 2).const_mul (a j * v j)
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at g
    apply g.congr'
    exact Eventually.of_forall fun n => by simp only [div_pow]; ring
  have h := tendsto_finsetSum Finset.univ (fun j _ => term j)
  simp only [← Finset.mul_sum, (sol _).grad v hv, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  exact mul_ne_zero (ha i) vi (tendsto_nhds_unique h tendsto_const_nhds)

end Max.Hypotheses.Electrostatics.SevenSystem
