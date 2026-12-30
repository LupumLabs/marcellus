import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Dipole

/-! # Uniform fields arise from actual sources at infinity

A positive source at d/t with strength 1/t² converges in the paired jet space to
a constant gradient at the two observations. Both directions d and -d can be used.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Far

open Jet Cone Limits Dipole Module Filter Topology
set_option autoImplicit false
noncomputable section

variable {d x y : V} {L : Dual ℝ Two}

/-- A linear potential with gradient d at both points. -/
def uniform (d : V) : Two := ((d, 0), (d, 0))

/-- The rescaled jet of a single far source, extended to t = 0. -/
def remote (d x : V) (t : ℝ) : One :=
  ((atom (d - t • x)).1, t • (atom (d - t • x)).2)

private theorem invert_scale {t : ℝ} (ht : 0 < t) (z : V) :
    t ^ 2 • ((atom (t • z)).1, t • (atom (t • z)).2) = atom z := by
  have h := scale ht z
  apply Prod.ext
  · rw [Prod.smul_fst]
    apply smul_right_injective _ ht.ne'
    change t • t ^ 2 • (atom (t • z)).1 = t • (atom z).1
    rw [smul_smul, show t * t ^ 2 = t ^ 3 by ring]
    exact congrArg Prod.fst h
  rw [Prod.smul_snd, smul_smul, show t ^ 2 * t = t ^ 3 by ring]
  exact congrArg Prod.snd h

/-- Away from t = 0 this is the actual source at d/t. -/
theorem remote_eq {t : ℝ} (ht : 0 < t) (d x : V) :
    t ^ 2 • remote d x t = atom (t⁻¹ • d - x) := by
  have he := invert_scale ht (t⁻¹ • d - x)
  rwa [smul_sub, smul_inv_smul₀ ht.ne'] at he

theorem remote_continuous (hd : d ≠ 0) (x : V) : ContinuousAt (remote d x) 0 := by
  have h : ContinuousAt (fun t : ℝ => atom (d - t • x)) 0 :=
    (continuous_atom (by simpa using hd : d - (0 : ℝ) • x ≠ 0)).comp
      (f := fun t : ℝ => d - t • x) (by fun_prop)
  exact h.fst.prodMk (continuousAt_id.smul h.snd)

private theorem avoids (hd : d ≠ 0) (x : V) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • d ≠ x := by
  have lim : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 (0 : V)) := by
    simpa using ((show Continuous (fun t : ℝ => t • x) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  filter_upwards [lim.eventually_ne hd.symm, self_mem_nhdsWithin] with t ht hp
  exact fun eq => ht ((inv_smul_eq_iff₀ (ne_of_gt (show 0 < t from hp))).mp eq).symm

/-- Near t = 0 on its right side, the paired remote value is nonnegative. -/
theorem remote_nonneg (h : Nonnegative x y L) (hd : d ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ L (remote d x t, remote d y t) := by
  filter_upwards [avoids hd x, avoids hd y, self_mem_nhdsWithin] with t hx hy ht
  have tp : 0 < t := ht
  apply nonneg_of_mul_nonneg_right _ (pow_pos tp 2)
  rw [← smul_eq_mul, ← map_smul, Prod.smul_def, remote_eq tp, remote_eq tp]
  exact h _ hx hy

private theorem uniform_nonneg (h : Nonnegative x y L) (d : V) : 0 ≤ L (uniform d) := by
  by_cases hd : d = 0
  · subst d
    exact (map_zero L).symm.le
  have hc := (remote_continuous hd x).prodMk (remote_continuous hd y)
  have lim := (L.continuous_of_finiteDimensional.tendsto _).comp
    (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
  have hs := ge_of_tendsto lim (remote_nonneg h hd)
  simp only [remote, zero_smul, sub_zero] at hs
  apply nonneg_of_mul_nonneg_right _ (one_div_pos.mpr (pow_pos (radius_pos hd) 3))
  rw [← smul_eq_mul, ← map_smul, uniform, Prod.smul_def, Prod.smul_def, smul_zero]
  exact hs

/-- Uniform fields of both signs lie in the annihilator of a valid source test. -/
theorem uniform_zero (h : Nonnegative x y L) (d : V) : L (uniform d) = 0 := by
  have nh := uniform_nonneg h (-d)
  rw [show uniform (-d) = -uniform d by simp [uniform], map_neg] at nh
  exact le_antisymm (neg_nonneg.mp nh) (uniform_nonneg h d)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Far
