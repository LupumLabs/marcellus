import Max.Hypotheses.PolyMax.Peaks
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Isolating regions for a nonnegative polynomial

A compact region can contain a whole family of zeros. Only the
boundary must avoid zero, allowing projection arguments with fibers
of arbitrary dimension.
-/

namespace Max.Hypotheses.PolyMax

open MvPolynomial Set Filter Topology Metric

set_option autoImplicit false
noncomputable section

variable {σ ι : Type*} [Fintype σ] [Fintype ι] {D : ℕ} {p : MvPolynomial σ ℝ}

omit [Fintype σ] in
private theorem boundary_margin (nonneg : ∀ y, 0 ≤ eval y p)
    {K : Set (σ → ℝ)} (hk : IsCompact K) (away : ∀ y ∈ K, eval y p = 0 → K ∈ 𝓝 y) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ y ∈ K, eval y p < ε → K ∈ 𝓝 y := by
  rcases (K \ interior K).eq_empty_or_nonempty with empty | ne
  · exact Eventually.of_forall fun _ y hy _ => mem_interior_iff_mem_nhds.mp
      (sdiff_eq_empty.mp empty hy)
  obtain ⟨z, hz, low⟩ := (hk.diff isOpen_interior).exists_isMinOn ne p.continuous_eval.continuousOn
  have pos : 0 < eval z p := (nonneg z).lt_of_ne fun eq =>
    hz.2 (mem_interior_iff_mem_nhds.mpr (away z hz.1 eq.symm))
  filter_upwards [eventually_lt_nhds pos |>.filter_mono nhdsWithin_le_nhds] with ε he y hy lt
  by_contra hn
  exact (lt.trans he).not_ge (low (show y ∈ K \ interior K from
    ⟨hy, mt mem_interior_iff_mem_nhds.mp hn⟩))

theorem zero_region_bound (hd : 0 < D) (deg : p.totalDegree ≤ D)
    (nonneg : ∀ y, 0 ≤ eval y p) {K : ι → Set (σ → ℝ)}
    (compact : ∀ i, IsCompact (K i))
    (away : ∀ i y, y ∈ K i → eval y p = 0 → K i ∈ 𝓝 y)
    (root : ∀ i, ∃ y ∈ K i, eval y p = 0)
    (disjoint : ∀ i j y, y ∈ K i → y ∈ K j → i = j) :
    Fintype.card ι ≤ D ^ Fintype.card σ := by
  have small : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i y, y ∈ K i → eval y p < ε → K i ∈ 𝓝 y :=
    eventually_all.mpr fun i => boundary_margin nonneg (compact i) (away i)
  obtain ⟨ε, he, good⟩ := (eventually_mem_nhdsWithin.and small).exists
  refine peak_bound (p := C ε - p) hd
    ((totalDegree_sub ..).trans (max_le (by simp) deg)) compact ?_ ?_
    (fun i j y hi hj _ => disjoint i j y hi hj)
  · intro i y hy lt
    exact good i y hy (by simpa only [map_sub, eval_C, sub_pos] using lt)
  · intro i
    obtain ⟨y, hy, eq⟩ := root i
    exact ⟨y, hy, by simpa [eq] using (show 0 < ε from he)⟩

/-- Count any finite family of isolated zeros, even in the presence
of other, nonisolated zeros. -/
theorem isolated_zero_bound {x : ι → σ → ℝ} (hd : 0 < D) (deg : p.totalDegree ≤ D)
    (nonneg : ∀ y, 0 ≤ eval y p) (inj : Function.Injective x) (root : ∀ i, eval (x i) p = 0)
    (iso : ∀ i, ∀ᶠ y in 𝓝 (x i), eval y p = 0 → y = x i) :
    Fintype.card ι ≤ D ^ Fintype.card σ := by
  have near (i : ι) : ∀ᶠ y in 𝓝 (x i), ∀ j, i ≠ j → dist y (x i) < dist y (x j) := by
    apply eventually_all.mpr
    intro j
    by_cases eq : i = j
    · exact Eventually.of_forall fun _ h => (h eq).elim
    have lt : dist (x i) (x i) < dist (x i) (x j) := by
      simpa using dist_pos.mpr (inj.ne eq)
    exact ((continuous_id.dist continuous_const).continuousAt.eventually_lt
      (continuous_id.dist continuous_const).continuousAt lt).mono fun _ h _ => h
  choose r pos good using fun i => nhds_basis_closedBall.eventually_iff.mp ((iso i).and (near i))
  refine zero_region_bound hd deg nonneg (K := fun i => closedBall (x i) (r i))
    (fun i => isCompact_closedBall ..) ?_ ?_ ?_
  · intro i y hy eq
    rw [(good i hy).1 eq]
    exact closedBall_mem_nhds _ (pos i)
  · exact fun i => ⟨x i, mem_closedBall_self (pos i).le, root i⟩
  · intro i j y hi hj
    by_contra ne
    exact ((good i hi).2 j ne).not_ge ((good j hj).2 i (Ne.symm ne)).le

end
end Max.Hypotheses.PolyMax
