import Max.Hypotheses.PolyMax.Meridian.Layers.Bounds
import Max.Hypotheses.PolyMax.Splitting.Coulomb
import Max.Hypotheses.PolyMax.Splitting.Angular
import Max.Hypotheses.PolyMax.Axial.Jets
import Mathlib.LinearAlgebra.Vandermonde

/-! # Projective orders and meridional winding

The index at a finite axial zero is minus its spatial order. At infinity
the complex field winds one plus the first nonzero moment. Here we give
the slit-plane local factorizations and identify exactly these orders.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Layers

open Electrostatics Finset Filter Topology
open scoped ENat

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a q : Fin n → ℝ} {k : ℕ} {x : ℝ}

theorem exists_moment (ha : Function.Injective a) (act : ∃ i, q i ≠ 0) :
    ∃ k < n, (∀ j < k, moment a q j = 0) ∧ moment a q k ≠ 0 := by
  classical
  have ex : ∃ k < n, moment a q k ≠ 0 := by
    by_contra! h
    obtain ⟨i,hi⟩ := act
    have z : q = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ha (fun j => h j j.isLt)
    exact hi (congrFun z i)
  obtain ⟨lt,nz⟩ := Nat.find_spec ex
  exact ⟨Nat.find ex,lt,fun j hj => by_contra fun hn =>
    Nat.find_min ex hj ⟨hj.trans lt, hn⟩,nz⟩

private theorem axis_point (x : ℝ) : axis x = Axial.point 0 (axis 1) x := by
  ext i
  fin_cases i <;> simp [axis, Axial.point]

theorem axialMoment_eq_zero_iff (away : ∀ i, x ≠ a i) (q : Fin n → ℝ) (k : ℕ) :
    axialMoment a q x k = 0 ↔ iteratedFDeriv ℝ k (field (axis ∘ a) q) (axis x) = 0 := by
  have hu : axis 1 ≠ 0 := fun h => one_ne_zero (congrArg (fun y : Space => y 0) h)
  have h := Axial.jet_eq_zero_iff (p := axis ∘ a) (fun i => axis_point (a i)) hu away q k
  rw [axis_point x, h, Axial.iterated_sum_eq_zero_iff (by decide) (fun i _ => away i)]
  have e : axialMoment a q x k = (-1)^k * Axial.reciprocalSum univ a q (2+k) x := by
    rw [axialMoment, Axial.reciprocalSum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Axial.kernel_of_even (m := 2) (by decide), Axial.kernel, Axial.kernel, pow_add,
      neg_eq_neg_one_mul ((x - a i)⁻¹), mul_pow, inv_pow, div_mul_eq_div_div]
    ring
  rw [e, mul_eq_zero, or_iff_right (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0))]

/-- For an analytic field, the radial principal degree is exactly the
first nonzero full jet. This applies to arbitrary spatial directions. -/
theorem first_jet {f H : Space → Space} {o : Space} (h : Principal f o H k)
    (hf : AnalyticAt ℝ f o) :
    (∀ j < k, iteratedFDeriv ℝ j f o = 0) ∧ iteratedFDeriv ℝ k f o ≠ 0 := by
  have z : H 0 = 0 := by simpa [zero_pow h.pos.ne'] using h.hom 0 0
  have zf : f o = 0 := by
    have e := (h.error.bound zero_lt_one).self_of_nhds
    simpa [z,zero_pow h.pos.ne'] using e
  have lower (j : ℕ) (hj : j < k) : iteratedFDeriv ℝ j f o = 0 := by
    by_contra ne
    exact hj.not_ge (h.order_le_of_jet hf zf ne)
  refine ⟨lower,fun hz => ?_⟩
  obtain ⟨p,r,hp⟩ := hf
  have vanish (j : ℕ) (hj : j ≤ k) : Leading.term p j = 0 := by
    have h0 : iteratedFDeriv ℝ j f o = 0 :=
      hj.eq_or_lt.elim (fun e => e.symm ▸ hz) (lower j)
    funext y
    have eq := hp.factorial_smul y j
    rw [h0, ContinuousMultilinearMap.zero_apply, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_eq_zero] at eq
    exact eq.resolve_left (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
  obtain ⟨v,hv⟩ := h.nontrivial
  have lim := Leading.radial hp.hasFPowerSeriesAt (k := k) (fun j hj => vanish j hj.le) v
  have second := h.rescaled (A := ContinuousLinearEquiv.refl ℝ Space) (g := f)
    (by simp) (t := id) (l := 𝓝[>] (0 : ℝ))
    (tendsto_id.mono_right (nhdsGT_le_nhdsNE _)) (tendsto_const_nhds (x := v))
  rw [vanish k le_rfl] at lim
  exact hv (tendsto_nhds_unique second lim)

theorem axialMoment_first {H : Space → Space}
    (h : Principal (field (axis ∘ a) q) (axis x) H k) (away : ∀ i, x ≠ a i) :
    (∀ j < k, axialMoment a q x j = 0) ∧ axialMoment a q x k ≠ 0 := by
  have off (i) : axis x ≠ (axis ∘ a) i := fun e => away i (congrArg (fun y : Space => y 0) e)
  simpa only [ne_eq, axialMoment_eq_zero_iff away] using first_jet h (analyticAt_field off q)

private theorem deriv_infinity {m : ℕ} (hm : 0 < m) (a q : Fin n → ℝ) :
    deriv (Axial.atInfinity univ a q m) =ᶠ[𝓝 0]
      Axial.atInfinity univ a (fun i => m * q i * a i) (m+1) := by
  have good : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 1 - t * a i ≠ 0 :=
    eventually_all.mpr fun i => (continuous_const.sub
      (continuous_id.mul continuous_const)).continuousAt.eventually_ne (by simp)
  filter_upwards [good] with t ht
  apply HasDerivAt.deriv
  refine HasDerivAt.fun_sum (u := univ)
    (A := fun i s => q i * Axial.kernel m (1 - s * a i))
    (A' := fun i => m * q i * a i * Axial.kernel (m+1) (1 - t * a i)) fun i _ => ?_
  have d := (Axial.deriv_kernel hm (ht i)).comp t
    (((hasDerivAt_id' t).mul_const (a i)).const_sub 1)
  convert! d.const_mul (q i) using 1
  ring

private theorem deriv_zero_iff {m : ℕ} (hm : 0 < m) (a q : Fin n → ℝ) (k : ℕ) :
    iteratedDeriv k (Axial.atInfinity univ a q m) 0 = 0 ↔ moment a q k = 0 := by
  induction k generalizing m q with
  | zero => simp [Axial.atInfinity,Axial.kernel,moment]
  | succ k ih =>
    rw [iteratedDeriv_succ', (deriv_infinity hm a q).iteratedDeriv_eq k,
      ih (Nat.succ_pos m)]
    have h : moment a (fun i => m * q i * a i) k = m * moment a q (k+1) := by
      rw [moment,moment,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [h,mul_eq_zero,or_iff_right (Nat.cast_ne_zero.mpr hm.ne')]

/-- The first nonzero exterior coefficient is the order of the
projective axial field in the chart used by the Cauchy bound. -/
theorem order_infinity_iff (a q : Fin n → ℝ) (k : ℕ) :
    analyticOrderAt (Axial.atInfinity univ a q 2) 0 = (k : ℕ∞) ↔
      (∀ j < k, moment a q j = 0) ∧ moment a q k ≠ 0 := by
  rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (Axial.analytic_infinity _ _ _ _)]
  simp only [ne_eq, deriv_zero_iff (by decide : 0 < 2)]

end
end Max.Hypotheses.PolyMax.Meridian.Layers
