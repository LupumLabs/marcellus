import Max.Hypotheses.PolyMax.Projective.Perturb.Words
import Max.Hypotheses.PolyMax.Projective.Distinct

/-! # Weighted count of upper solutions for arbitrary nonzero data -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset Metric
open scoped Classical

variable {n b : ℕ} {d c : Fin (n+1) → ℝ} {r : Fin b → ℝ}

theorem frequently_regular (hd : Function.Injective d) (first : d 0 = 0)
    (nz : ∀ j, c j ≠ 0) (hr : ∀ i, 0 ≤ r i) :
    ∃ᶠ c' in 𝓝 c, RegularMerges d c' r ∧ (∀ j, c' j ≠ 0) ∧ budget c' = budget c := by
  have near : ∀ᶠ c' in 𝓝 c, ∀ j, c' j ≠ 0 :=
    eventually_all.mpr fun j => (continuous_apply j).continuousAt.eventually_ne (nz j)
  have signs : ∀ᶠ c' in 𝓝 c, ∀ i : Fin n,
      c' i.castSucc * c' i.succ < 0 ↔ c i.castSucc * c i.succ < 0 := by
    refine eventually_all.mpr fun i => ?_
    have h := ((continuous_apply i.castSucc).mul (continuous_apply i.succ)).continuousAt
      (x := c)
    rcases (mul_ne_zero (nz i.castSucc) (nz i.succ)).lt_or_gt with neg | pos
    · filter_upwards [h.eventually (gt_mem_nhds neg)] with c' lt
      exact iff_of_true lt neg
    · filter_upwards [h.eventually (lt_mem_nhds pos)] with c' lt
      exact iff_of_false (not_lt.mpr (le_of_lt lt)) (not_lt.mpr pos.le)
  intro miss
  have pos := Measure.measure_pos_of_mem_nhds (μ := volume) ((near.and signs).and miss)
  obtain ⟨c',⟨⟨hc,hs⟩,bad⟩,reg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos.ne'
    (ae_restrict_of_ae (ae_regularMerges hd first hr))
  exact bad ⟨reg,hc,by unfold budget; simp only [hs]⟩

def weightCount (d c : Fin (n+1) → ℝ) (r : Fin b → ℝ) (z : Fin b → ℂ) : ℕ :=
  ((words z (rowOrder d (weights d c r z))).filter Function.Injective).card

/-- Every repeated cluster uses distinct letters from its own row. -/
theorem weighted_upper (hd : StrictMono d) (first : d 0 = 0)
    (nz : ∀ j, c j ≠ 0) (hr : ∀ i, 0 ≤ r i)
    (A : Finset (Fin b → ℂ)) (ok : ∀ z ∈ A, Upper z ∧ system d c r z = 0) :
    ∑ z ∈ A, weightCount d c r z ≤ (budget c).descFactorial b := by
  obtain ⟨V,hv,dis⟩ := A.finite_toSet.t2_separation
  have op : IsOpen {y : Fin b → ℂ | Upper y} := by
    simp only [Upper,setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
  have small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ A, ball z δ ⊆ V z ∩ {y | Upper y} := by
    refine (eventually_all_finset A).mpr fun z hz => ?_
    obtain ⟨R,hR,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem ((hv z).2.mem_nhds (hv z).1)
      (op.mem_nhds (ok z hz).1))
    filter_upwards [Ioo_mem_nhdsGT hR] with δ hδ
    exact (ball_subset_ball hδ.2.le).trans sub
  obtain ⟨δ,sub,near⟩ := (small.and ((eventually_all_finset A).mpr fun z hz =>
    Perturb.injective_window hd.injective ⟨0,nz 0⟩ hr ((ok z hz).1.noPole d)
      (ok z hz).2)).exists
  obtain ⟨c',⟨good,nz',same⟩,loc⟩ := ((frequently_regular hd.injective first nz hr).and_eventually
    ((eventually_all_finset A).mpr near)).exists
  obtain ⟨S,h⟩ := good.fiber
  let f := fun z => (window S z δ).filter Function.Injective
  have mem (z y) (hy : y ∈ f z) : y ∈ S ∧ y ∈ ball z δ ∧ Function.Injective y := by
    simpa only [f,window,mem_filter,and_assoc] using hy
  have sep : (↑A : Set (Fin b → ℂ)).PairwiseDisjoint f := by
    intro z hz w hw ne
    exact Finset.disjoint_left.mpr fun {y} hy hy' => Set.disjoint_left.mp (dis hz hw ne)
      (sub z hz (mem z y hy).2.1).1 (sub w hw (mem w y hy').2.1).1
  rw [← same,show ∑ z ∈ A, weightCount d c r z = (A.biUnion f).card by
    rw [card_biUnion sep]; exact sum_congr rfl fun z hz => (loc z hz good S h).symm]
  apply upper_count hd first nz' hr good
  intro y hy
  obtain ⟨z,hz,hy'⟩ := mem_biUnion.mp hy
  obtain ⟨hit,close,inj⟩ := mem z y hy'
  exact ⟨(sub z hz close).2,inj,((h.mem y).mp hit).2⟩

end
end Max.Hypotheses.PolyMax.Projective
