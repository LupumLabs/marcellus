import Max.Hypotheses.PolyMax.Splitting.Planar.Shear.Family

/-! # Geometry and total strengths of the translated array -/

namespace Max.Hypotheses.PolyMax.Shear

open Electrostatics AffineSubspace Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n K : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v : Space}

theorem site_limit (p : Fin n → Space) (K : ℕ) (v : Space) (r : Fin (n*(K+1))) :
    Tendsto (fun t => sites p K t v r) (𝓝[>] 0) (𝓝 (p (finProdFinEquiv.symm r).1)) := by
  have cont : Continuous (fun t => sites p K t v r) := by unfold sites; fun_prop
  simpa [sites] using cont.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto

theorem sites_injective (hp : Function.Injective p) (K : ℕ) (nv : v ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (sites p K t v) := by
  suffices h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ r s,
      sites p K t v r = sites p K t v s → r = s from
    h.mono fun _ good _ _ eq => good _ _ eq
  refine eventually_all.mpr fun r => eventually_all.mpr fun s => ?_
  have hr := site_limit p K v r
  have hs := site_limit p K v s
  by_cases h : (finProdFinEquiv.symm r).1 = (finProdFinEquiv.symm s).1
  · filter_upwards [self_mem_nhdsWithin] with t ht eq
    have pos : 0 < t := ht
    apply finProdFinEquiv.symm.injective
    refine Prod.ext h (Fin.ext (Nat.cast_injective (R := ℝ) ?_))
    simp only [sites,h,sub_right_inj] at eq
    exact mul_left_cancel₀ pos.ne' (smul_left_injective ℝ nv eq)
  have ne := (hr.sub hs).eventually_ne (sub_ne_zero.mpr (hp.ne h))
  exact ne.mono fun _ hn eq => (hn (sub_eq_zero.mpr eq)).elim

theorem site_mem (hv : v ∈ vectorSpan ℝ (range p)) (K : ℕ) (t : ℝ) (r) :
    sites p K t v r ∈ affineSpan ℝ (range p) := by
  have m := mem_affineSpan ℝ (mem_range_self (finProdFinEquiv.symm r).1 (f := p))
  have h : v ∈ (affineSpan ℝ (range p)).direction := by rw [direction_affineSpan]; exact hv
  rw [sites,sub_eq_add_neg,add_comm]
  exact vadd_mem_of_mem_direction ((affineSpan ℝ (range p)).direction.neg_mem
    ((affineSpan ℝ (range p)).direction.smul_mem _ h)) m

theorem span_sites (hv : v ∈ vectorSpan ℝ (range p)) (K : ℕ) (t : ℝ) :
    affineSpan ℝ (range (sites p K t v)) = affineSpan ℝ (range p) := by
  apply le_antisymm
  · refine affineSpan_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact site_mem hv K t i
  refine affineSpan_mono ℝ ?_
  rintro x ⟨i,rfl⟩
  exact ⟨finProdFinEquiv (i,0),by simp⟩

def cluster (r : Fin (n*(K+1)) → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin (K+1), r (finProdFinEquiv (i,j))

theorem cluster_continuous : Continuous (cluster (n := n) (K := K)) := by
  unfold cluster
  fun_prop

theorem cluster_limit {w : Fin (K+1) → ℝ} (total : ∑ j, w j = 1)
    (q e : Fin n → ℝ) (m : ℝ) :
    Tendsto (fun t => cluster (strengths q e w m t)) (𝓝[>] 0) (𝓝 q) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have lim : Tendsto (fun t : ℝ => q i + m * t^(K+1) * e i) (𝓝[>] 0) (𝓝 (q i)) := by
    have cont : Continuous (fun t : ℝ => q i + m * t^(K+1) * e i) := by fun_prop
    simpa using cont.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  simpa [cluster,Finset.sum_add_distrib,← Finset.mul_sum,total] using lim

end
end Max.Hypotheses.PolyMax.Shear
