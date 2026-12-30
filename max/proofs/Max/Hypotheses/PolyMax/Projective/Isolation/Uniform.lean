import Max.Hypotheses.PolyMax.Projective.Isolation.Jet
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! # A uniform nonvanishing test along rays

Use Rolle's theorem after one fixed real projection of the leading jet.
The projection can be chosen locally as the parameters vary.
-/

namespace Max.Hypotheses.PolyMax.Projective.Isolation

open Filter Set Topology
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ → ℂ} {a : E}

private lemma smooth_derived
    (hf : ContDiffAt ℝ ∞ (fun z : ℝ × E => f z.2 z.1) (0,a)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E => deriv (f z.2) z.1) (0,a) := by
  have h : ContDiffAt ℝ ∞ (Function.uncurry (fun z : ℝ × E => f z.2)) ((0,a),0) :=
    hf.comp ((0,a),0) (f := fun z : (ℝ × E) × ℝ => (z.2,z.1.2))
      (show ContDiffAt ℝ ∞ (fun z : (ℝ × E) × ℝ => (z.2,z.1.2)) ((0,a),0) by fun_prop)
  have hd : ContDiffAt ℝ ∞ (fun z : ℝ × E => fderiv ℝ (f z.2) z.1) (0,a) :=
    h.fderiv (g := Prod.fst) (by fun_prop) (by simp)
  exact hd.clm_apply (g := fun _ => (1:ℝ)) contDiffAt_const

private theorem projected (L : ℂ →L[ℝ] ℝ) (k : ℕ)
    (hf : ContDiffAt ℝ ∞ (fun z : ℝ × E => f z.2 z.1) (0,a))
    (low : ∀ u j, j < k → jet (f u) j = 0)
    (top : L (jet (f a) k) ≠ 0) :
    ∀ᶠ z : ℝ × E in 𝓝 (0,a), 0 < z.1 → L (f z.2 z.1) ≠ 0 := by
  induction k generalizing f with
  | zero =>
    rw [jet_zero] at top
    have cont : ContinuousAt (fun z : ℝ × E => L (f z.2 z.1)) (0,a) :=
      L.continuous.continuousAt.comp hf.continuousAt
    exact (cont.eventually_ne top).mono fun _ h _ => h
  | succ k ih =>
    have step : ∀ᶠ z : ℝ × E in 𝓝 (0,a), 0 < z.1 → L (deriv (f z.2) z.1) ≠ 0 := by
      refine ih (f := fun u => deriv (f u)) (smooth_derived hf) (fun u j hj => ?_) ?_
      · simpa only [jet,iteratedDeriv_succ'] using low u (j+1) (Nat.succ_lt_succ hj)
      simpa only [jet,iteratedDeriv_succ'] using top
    have dif : ∀ᶠ z : ℝ × E in 𝓝 (0,a), DifferentiableAt ℝ (f z.2) z.1 := by
      filter_upwards [(hf.of_le (finite_order 1)).eventually (by simp)] with z h
      exact (h.differentiableAt one_ne_zero).comp z.1 (f := fun t => (t,z.2)) (by fun_prop)
    obtain ⟨δ,hδ,good⟩ := Metric.eventually_nhds_iff.mp (dif.and step)
    refine Metric.eventually_nhds_iff.mpr ⟨δ,hδ,?_⟩
    rintro ⟨t,u⟩ ht pos eq
    have near (s : ℝ) (hs : s ∈ Icc 0 t) : dist (s,u) ((0:ℝ),a) < δ := by
      apply lt_of_le_of_lt _ ht
      simp only [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hs.1,abs_of_nonneg pos.le]
      exact max_le_max hs.2 le_rfl
    have der (s) (hs : s ∈ Icc 0 t) :
        HasDerivAt (fun x => L (f u x)) (L (deriv (f u) s)) s :=
      L.hasFDerivAt.comp_hasDerivAt s (good (near s hs)).1.hasDerivAt
    have zero : f u 0 = 0 := by simpa using low u 0 (Nat.succ_pos k)
    obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_zero (f := fun x => L (f u x))
      (f' := fun x => L (deriv (f u) x)) (show 0 < t from pos)
      (fun x hx => (der x hx).continuousAt.continuousWithinAt)
      (by rw [zero,map_zero]; exact eq.symm) (fun x hx => der x (Ioo_subset_Icc_self hx))
    exact (good (near s (Ioo_subset_Icc_self hs))).2 hs.1 he

theorem nonvanishing (k : ℕ)
    (hf : ContDiffAt ℝ ∞ (fun z : ℝ × E => f z.2 z.1) (0,a))
    (low : ∀ u j, j < k → jet (f u) j = 0) (top : jet (f a) k ≠ 0) :
    ∀ᶠ z : ℝ × E in 𝓝 (0,a), 0 < z.1 → f z.2 z.1 ≠ 0 := by
  have choice : ∃ L : ℂ →L[ℝ] ℝ, L (jet (f a) k) ≠ 0 := by
    by_contra! bad
    exact top (Complex.ext (bad Complex.reCLM) (bad Complex.imCLM))
  obtain ⟨L,hL⟩ := choice
  filter_upwards [projected L k hf low hL] with z hz ht eq
  exact hz ht (by rw [eq,map_zero])

end
end Max.Hypotheses.PolyMax.Projective.Isolation
