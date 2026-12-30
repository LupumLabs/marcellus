import Max.Hypotheses.PolyMax.Projective.Perturb

/-! # Exact ordered counts with arbitrary collisions and real roots -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Metric
open scoped Classical

variable {n b : ℕ} {d c : Fin (n+1) → ℝ} {r : Fin b → ℝ}
  {z : Fin b → ℂ}

/-- Every zero of a nearby coefficient vector lies near some original zero. -/
theorem stable_cover (hd : Function.Injective d) (first : d 0 = 0)
    (nz : ∀ j, c j ≠ 0) (hr : ∀ i, 0 ≤ r i)
    {U : Set (Fin b → ℂ)} (op : IsOpen U)
    (all : ∀ z, NoPole d z → system d c r z = 0 → z ∈ U) :
    ∀ᶠ c' in 𝓝 c, ∀ y, NoPole d y → system d c' r y = 0 → y ∈ U := by
  have openC : IsOpen {v : Fin (n+1) → ℝ | ∀ j, v j ≠ 0} := by
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_ne_fun (continuous_apply j) continuous_const
  obtain ⟨C,hC,hc,sub⟩ := exists_compact_subset openC (show c ∈ _ from nz)
  obtain ⟨N,hN⟩ := exists_nat_gt ‖r‖
  obtain ⟨K,hK,safe,trap⟩ := Compact.trapped hd first hC (fun _ h => sub h) b N
  have ub (i : Fin b) : r i ∈ Icc (0 : ℝ) N :=
    ⟨hr i,(le_abs_self _).trans ((norm_le_pi_norm r i).trans hN.le)⟩
  have avoid : ∀ᶠ c' in 𝓝 c, ∀ y ∈ K \ U, system d c' r y ≠ 0 := by
    apply (hK.diff op).eventually_forall_of_forall_eventually
    intro y hy
    have cont := (smooth_family (k := 1) (x := (c,y)) (D := fun _ => d)
      (C := Prod.fst) (R := fun _ => r) (Y := Prod.snd) contDiffAt_const
      (by fun_prop) contDiffAt_const (by fun_prop) (safe y hy.1)).continuousAt
    exact cont.eventually_ne (fun eq => hy.2 (all y (safe y hy.1) eq))
  filter_upwards [avoid,mem_interior_iff_mem_nhds.mp hc] with c' ha h y hn eq
  exact by_contra fun miss => ha y ⟨trap _ h r ub y hn eq,miss⟩ eq

def orderProduct (d c : Fin (n+1) → ℝ) (r : Fin b → ℝ) (z : Fin b → ℂ) :=
  ∏ i, rowOrder d (weights d c r z) (z i)

theorem orderProduct_pos (hd : Function.Injective d) (nc : ∃ j, c j ≠ 0)
    (pole : NoPole d z) (eq : system d c r z = 0) :
    0 < orderProduct d c r z :=
  Finset.prod_pos fun i _ =>
    (order_spec hd (weights_nonzero nc r pole) (pole i) (congrFun eq i)).1

/-- A repeated coordinate is counted once per slot with its full row order.
No injectivity, nonreal or genericity condition on the solution is used. -/
theorem total (hd : StrictMono d) (first : d 0 = 0)
    (nz : ∀ j, c j ≠ 0) (hr : ∀ i, 0 ≤ r i) (A : Finset (Fin b → ℂ))
    (all : ∀ z, z ∈ A ↔ NoPole d z ∧ system d c r z = 0) :
    ∑ z ∈ A, orderProduct d c r z = n^b := by
  obtain ⟨V,hv,dis⟩ := A.finite_toSet.t2_separation
  have small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ A, ball z δ ⊆ V z := by
    refine (eventually_all_finset A).mpr fun z hz => ?_
    obtain ⟨R,hR,sub⟩ := Metric.mem_nhds_iff.mp ((hv z).2.mem_nhds (hv z).1)
    filter_upwards [Ioo_mem_nhdsGT hR] with δ hδ
    exact (ball_subset_ball hδ.2.le).trans sub
  obtain ⟨δ,⟨sub,hd₀⟩,near⟩ := ((small.and self_mem_nhdsWithin).and
    ((eventually_all_finset A).mpr fun z hz =>
      local_card hd.injective ⟨0,nz 0⟩ hr ((all z).mp hz).1 ((all z).mp hz).2)).exists
  let U := ⋃ z ∈ A, ball z δ
  have op : IsOpen U := isOpen_iUnion fun z => isOpen_iUnion fun _ => isOpen_ball
  have cover := stable_cover hd.injective first nz hr op fun z hn eq =>
    Set.mem_iUnion₂.mpr ⟨z,(all z).mpr ⟨hn,eq⟩,mem_ball_self hd₀⟩
  obtain ⟨c',⟨reg,nz',_⟩,take,loc⟩ := ((frequently_regular hd.injective first nz hr).and_eventually
    (cover.and ((eventually_all_finset A).mpr near))).exists
  obtain ⟨S,fib⟩ := reg.fiber
  let f := fun z => window S z δ
  have sep : (↑A : Set (Fin b → ℂ)).PairwiseDisjoint f := by
    intro z hz w hw ne
    exact Finset.disjoint_left.mpr fun {y} hy hy' => Set.disjoint_left.mp (dis hz hw ne)
      (sub z hz (mem_filter.mp hy).2) (sub w hw (mem_filter.mp hy').2)
  have full : A.biUnion f = S := by
    ext y
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨_,_,h⟩
      exact (mem_filter.mp h).1
    intro hy
    obtain ⟨hn,eq⟩ := (fib.mem y).mp hy
    obtain ⟨z,hz,hit⟩ := Set.mem_iUnion₂.mp (take y hn eq)
    exact ⟨z,hz,mem_filter.mpr ⟨hy,hit⟩⟩
  rw [← fib.card hd first nz' hr,← full,card_biUnion sep]
  exact sum_congr rfl fun z hz => (loc z hz _ fib).symm

theorem ordered_bound (hd : StrictMono d) (first : d 0 = 0)
    (nz : ∀ j, c j ≠ 0) (hr : ∀ i, 0 ≤ r i) :
    {z | NoPole d z ∧ system d c r z = 0}.encard ≤ (n^b : ℕ) := by
  have finite := finite_solutions hd.injective first nz hr
  have all := fun z => finite.mem_toFinset (a := z)
  rw [finite.encard_eq_coe_toFinset_card,ENat.coe_le_coe,← total hd first nz hr _ all]
  rw [← show ∑ _z ∈ finite.toFinset, (1 : ℕ) = finite.toFinset.card by simp]
  exact sum_le_sum fun z hz => orderProduct_pos hd.injective ⟨0,nz 0⟩
    ((all z).mp hz).1 ((all z).mp hz).2

end
end Max.Hypotheses.PolyMax.Projective
