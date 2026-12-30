import Max.Hypotheses.PolyMax.Splitting.Coulomb
import Max.Hypotheses.PolyMax.Splitting.SingularAxis
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Analytic.Uniqueness

/-! # A principal harmonic gradient cannot vanish on a plane

If the whole testing plane consisted of zeros, take a new principal part
at the first coordinate vector. It is constant along that axis and still
vanishes at the third coordinate vector. Repeating there kills a second
axis. A symmetric trace-free derivative killing both axes must vanish.
-/

namespace Max.Hypotheses.PolyMax.Circles

open Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {f H : Space → Space} {x v : Space} {k : ℕ}

private abbrev basis := EuclideanSpace.basisFun (Fin 3) ℝ

private theorem kills_plane {T : Space →L[ℝ] Space}
    (symm : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫)
    (trace : LinearMap.trace ℝ Space T.toLinearMap = 0)
    (h₀ : T (basis 0) = 0) (h₂ : T (basis 2) = 0) (y : Space) : T y = 0 := by
  have coord (i : Fin 3) (w : Space) (hi : T (basis i) = 0) : (T w) i = 0 := by
    rw [← EuclideanSpace.basisFun_inner, ← symm, hi, inner_zero_left]
  have h₁ : T (basis 1) = 0 := by
    rw [LinearMap.trace_eq_sum_inner _ basis, Fin.sum_univ_three] at trace
    simp only [ContinuousLinearMap.coe_coe, h₀, h₂, inner_zero_right, add_zero, zero_add] at trace
    rw [EuclideanSpace.basisFun_inner] at trace
    ext i
    fin_cases i
    · exact coord 0 _ h₀
    · exact trace
    · exact coord 2 _ h₂
  ext i
  fin_cases i
  · exact coord 0 _ h₀
  · exact coord 1 _ h₁
  · exact coord 2 _ h₂

private theorem next_principal (h : Principal f x H k) (hv : H v = 0) :
    ∃ K l, Principal H v K l := by
  have nonzero : ∃ᶠ y in 𝓝 v, H y ≠ 0 := by
    by_contra! hz
    have ha : AnalyticOnNhd ℝ H Set.univ := fun y _ => h.analytic y
    obtain ⟨y,hy⟩ := h.nontrivial
    exact hy (ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (Set.mem_univ v) hz (Set.mem_univ y))
  exact exists_principal (h.analytic v) hv nonzero
    (Eventually.of_forall h.symm) (Eventually.of_forall h.trace)

/-- An analytic harmonic gradient reaches its principal degree along some
direction in the testing plane. -/
theorem principal_on_plane (h : Principal f x H k) : ∃ w : Space, w 1 = 0 ∧ H w ≠ 0 := by
  by_contra! zero
  have h₀ : basis 0 1 = 0 := by simp [basis]
  have h₂ : basis 2 1 = 0 := by simp [basis]
  obtain ⟨K, l, a⟩ := next_principal h (zero _ h₀)
  have z : K (basis 2) = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq (a.rescale _) tendsto_const_nhds ?_
    filter_upwards with t
    rw [zero _ (by simp), smul_zero]
  obtain ⟨L, m, d⟩ := next_principal a z
  obtain ⟨y, hy⟩ := d.nontrivial
  have axis : fderiv ℝ L y (basis 0) = 0 := by
    have lim := ((ContinuousLinearMap.apply ℝ Space (basis 0)).continuous.tendsto _).comp (d.deriv y)
    refine tendsto_nhds_unique_of_eventuallyEq lim tendsto_const_nhds ?_
    filter_upwards with t
    change (t ^ (m-1))⁻¹ • fderiv ℝ K (basis 2 + t • y) (basis 0) = 0
    rw [h.axis a, smul_zero]
  have eq := kills_plane (d.symm y) (d.trace y) axis (a.axis d y) y
  rw [d.euler, smul_eq_zero] at eq
  exact hy (eq.resolve_left (by exact_mod_cast d.pos.ne'))

/-- A radial limit of degree k at the point x in direction v. -/
def RayLimit (f : Space → Space) (x : Space) (k : ℕ) (v w : Space) : Prop :=
  Tendsto (fun t : ℝ => (t ^ k)⁻¹ • f (x + t • v)) (𝓝[>] 0) (𝓝 w)

private theorem limit_lower {j : ℕ} {w : Space} (lim : RayLimit f x k v w) (lt : j < k) :
    RayLimit f x j v 0 := by
  have hz : Tendsto (fun t : ℝ => t ^ (k - j)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (Nat.sub_ne_zero_of_lt lt)] using
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).pow (k-j)
  have hs := hz.smul lim
  rw [zero_smul] at hs
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [smul_smul, pow_sub₀ _ ht.ne' lt.le]
  field_simp

private theorem jet_ne_zero (an : AnalyticAt ℝ f x) {w : Space}
    (hw : w ≠ 0) (lim : RayLimit f x k v w)
    (lower : ∀ j < k, iteratedFDeriv ℝ j f x = 0) : iteratedFDeriv ℝ k f x ≠ 0 := by
  rintro zero
  obtain ⟨p, r, hp⟩ := an
  have diag (j) (hj : j ≤ k) : Leading.term p j = 0 := by
    have eq : iteratedFDeriv ℝ j f x = 0 := hj.eq_or_lt.elim (fun e => e.symm ▸ zero) (lower j)
    funext y
    have h := hp.factorial_smul y j
    rw [eq, ContinuousMultilinearMap.zero_apply, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero] at h
    exact h.resolve_left (by exact_mod_cast j.factorial_ne_zero)
  have h := Leading.radial hp.hasFPowerSeriesAt (fun j hj => diag j hj.le) v (k := k)
  rw [diag k le_rfl, Pi.zero_apply] at h
  exact hw (tendsto_nhds_unique lim h)

/-- Finite limits along the testing plane with one nonzero limit identify the
full spatial order. The degree may be zero. -/
theorem spatial_order (an : AnalyticAt ℝ f x)
    (symm : ∀ᶠ y in 𝓝 x, ∀ u v, ⟪fderiv ℝ f y u, v⟫ = ⟪u, fderiv ℝ f y v⟫)
    (trace : ∀ᶠ y in 𝓝 x, LinearMap.trace ℝ Space (fderiv ℝ f y).toLinearMap = 0)
    (lim : ∀ v : Space, v 1 = 0 → ∃ w, RayLimit f x k v w)
    (nz : ∃ v w : Space, w ≠ 0 ∧ RayLimit f x k v w) :
    (∀ j < k, iteratedFDeriv ℝ j f x = 0) ∧ iteratedFDeriv ℝ k f x ≠ 0 := by
  obtain ⟨v, w, hw, limit⟩ := nz
  have lower (j) (hj : j < k) : iteratedFDeriv ℝ j f x = 0 := by
    have zero : f x = 0 := by
      obtain ⟨a, ha⟩ := lim 0 rfl
      have hz := limit_lower ha (Nat.zero_lt_of_lt hj)
      simp only [RayLimit, smul_zero, add_zero, pow_zero, inv_one, one_smul] at hz
      exact tendsto_nhds_unique tendsto_const_nhds hz
    have freq : ∃ᶠ y in 𝓝 x, f y ≠ 0 := by
      by_contra! hz
      have ray : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
        simpa using (tendsto_const_nhds (x := x)).add
          ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).smul
            (tendsto_const_nhds (x := v)))
      refine hw (tendsto_nhds_unique_of_eventuallyEq limit tendsto_const_nhds ?_)
      filter_upwards [ray.eventually hz] with t ht
      rw [ht, smul_zero]
    obtain ⟨H, l, h⟩ := exists_principal an zero freq symm trace
    obtain ⟨y, hy, hne⟩ := principal_on_plane h
    obtain ⟨a, ha⟩ := lim y hy
    by_contra ne
    have lt := (h.order_le_of_jet an zero ne).trans_lt hj
    exact hne (tendsto_nhds_unique (h.rescale y) (limit_lower ha lt))
  exact ⟨lower, jet_ne_zero an hw limit lower⟩

end
end Max.Hypotheses.PolyMax.Circles
