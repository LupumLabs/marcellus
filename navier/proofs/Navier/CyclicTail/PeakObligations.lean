import Navier.CyclicTail.PeakCompactness
import Navier.CyclicTail.PeakDefect

/-!
# Which observations are needed for the transient peak?

The refined grid subsumes some of the original node obligations. Independently,
one strict terminal contraction gives compactness and uniform stability of the
set of maximizers in the strong lattice topology. Adding the coarse grid and
forward witness localizes even approximate maximizers in the open time window.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open Filter Topology
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

/-- Split the initial interval in half. The single rational exponential
majorant on the whole interval would exceed the signed cap. -/
theorem first_signed_node : ‖weightedFlow (35 / 200)‖ ≤ 10157 / 10000 := by
  have half : ‖weightedFlow (7 / 80)‖ ≤ 1 / (1 - 8849 / 100000 * (7 / 80)) := by
    rw [weightedFlow, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, exposureFlow_const]
    refine (mul_le_mul_of_nonneg_left (exposure_floor _ _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 80 * 20)]
    refine (Real.exp_le_exp.mpr (show _ ≤ 8849 / 100000 * (7 / 80) by norm_num)).trans ?_
    exact Real.exp_bound_div_one_sub_of_interval
      (x := 8849 / 100000 * (7 / 80)) (by norm_num) (by norm_num)
  rw [show (35 / 200 : ℝ) = 7 / 80 + 7 / 80 by norm_num]
  exact (weightedFlow_submul _ _).trans
    ((mul_le_mul half half (norm_nonneg _) (by norm_num)).trans (by norm_num))

/-- For the refined enclosure only 57 outer signed observations remain.
Index 35 is analytic, indices 48 through 64 are on the finer grid and
index 110 is late index 22 with a stronger cap. -/
theorem PeakNodes.of_refined_grid
    (outer : ∀ i : ℕ, 36 ≤ i → i ≤ 109 → (i ≤ 47 ∨ 65 ≤ i) →
      ‖weightedFlow (i / (200 : ℝ))‖ ≤ 10157 / 10000)
    (late : ∀ i : ℕ, 22 ≤ i → i ≤ 27 → ‖weightedFlow (i / (40 : ℝ))‖ ≤ 2027 / 2000)
    (terminal : ‖weightedFlow (7 / 10)‖ ≤ 993 / 1000)
    (fine : ∀ i : ℕ, 188 < i → i < 260 → ‖weightedFlow (i / (800 : ℝ))‖ ≤ 101606 / 100000) :
    PeakNodes := by
  refine ⟨?_, late, terminal⟩
  intro i lo hi
  split
  next side =>
    rcases lo.eq_or_lt with rfl | lo
    · exact_mod_cast first_signed_node
    rcases hi.eq_or_lt with rfl | hi
    · have h := late 22 (by decide) (by decide)
      norm_num at h ⊢
      linarith only [h]
    exact outer i lo (by omega) side
  next side =>
    have h := fine (4 * i) (by omega) (by omega)
    rw [show (↑(4 * i) : ℝ) / 800 = i / 200 by push_cast; ring] at h
    exact h.trans (by norm_num)

/-- Admissible triples attaining the gain. No simplicity of the top singular
value or uniqueness of the maximizing time is built into this set. -/
def peakOptimizers : Set (ℝ × ℝ × Lattice) :=
  {p | 0 ≤ p.1 ∧ |p.2.1| ≤ 20 ∧ ‖p.2.2‖ = 1 ∧ ‖gainMap p.1 p.2.1 p.2.2‖ = peak}

theorem peak_optimizers_compact (terminal : ‖weightedFlow (7 / 10)‖ < 1) :
    peakOptimizers.Nonempty ∧ IsCompact peakOptimizers := by
  constructor
  · obtain ⟨t, ht, _, _, x, hx, _, _, win, _⟩ := peak_extremizer terminal
    exact ⟨(t, 20, x), ht.1.le, by norm_num, hx, win⟩
  refine isCompact_iff_isSeqCompact.mpr ?_
  intro p hp
  obtain ⟨s, b, y, φ, mono, ht, ha, hx, hs, hb, hy, _, _, win⟩ :=
    peak_subseq terminal (fun n => (p n).1) (fun n => (p n).2.1) (fun n => (p n).2.2)
      (fun n => (hp n).1) (fun n => (hp n).2.1) (fun n => (hp n).2.2.1)
      (tendsto_const_nhds.congr fun n => (hp n).2.2.2.symm)
  exact ⟨(s, b, y), ⟨hs.1.le, hb.le, hy, win⟩, φ, mono, ht.prodMk_nhds (ha.prodMk_nhds hx)⟩

private theorem optimizer_norm (terminal : ‖weightedFlow (7 / 10)‖ < 1)
    {t a : ℝ} {x : Lattice} (h : (t, a, x) ∈ peakOptimizers) : ‖gainMap t a‖ = peak := by
  obtain ⟨_, _, _, bound⟩ := peak_of_terminal terminal
  refine le_antisymm (family_bound bound h.1 h.2.1) ?_
  have lower := (gainMap t a).le_opNorm x
  rwa [h.2.2.2, h.2.2.1, mul_one] at lower

/-- Both signs of the amplitude and every maximizing direction satisfy
the two endpoint Rayleigh identities. -/
theorem peak_optimizer_stationary (terminal : ‖weightedFlow (7 / 10)‖ < 1)
    {t a : ℝ} {x : Lattice} (h : (t, a, x) ∈ peakOptimizers) :
    t ∈ Set.Ioo (0 : ℝ) (7 / 10) ∧ |a| = 20 ∧ exterior 2 x = x ∧
      (∀ k, transverse k (x k)) ∧ FiniteDimensional ℝ (topInputs (gainMap t a)) ∧
      ⟪x, atAmplitude a x⟫_ℝ = 1 / 20 ∧
      ⟪gainMap t a x, atAmplitude a (gainMap t a x)⟫_ℝ = 1 / 20 * peak ^ 2 := by
  obtain ⟨_, _, _, bound⟩ := peak_of_terminal terminal
  have eq := optimizer_norm terminal h
  obtain ⟨s, b, y, φ, _, ht, ha, hx, hs, hb, _, ext, trans, _⟩ :=
    peak_subseq terminal (fun _ => t) (fun _ => a) (fun _ => x)
      (fun _ => h.1) (fun _ => h.2.1) (fun _ => h.2.2.1)
      (tendsto_const_nhds.congr fun _ => h.2.2.2.symm)
  have := tendsto_nhds_unique ht (tendsto_const_nhds (x := t))
  subst s
  have := tendsto_nhds_unique ha (tendsto_const_nhds (x := a))
  subst b
  have := tendsto_nhds_unique hx (tendsto_const_nhds (x := x))
  subst y
  have big := large_peak bound
  have high : Real.exp (-(19 / 20) * t) < ‖gainMap t a‖ :=
    (Real.exp_lt_one_iff.mpr (by linarith only [hs.1])).trans (big.trans_eq eq.symm)
  have win (u : ℝ) (hu : 0 ≤ u) : ‖gainMap u a‖ ≤ ‖gainMap t a‖ :=
    (family_bound bound hu h.2.1).trans_eq eq.symm
  have mem : x ∈ topInputs (gainMap t a) :=
    (mem_topInputs _ _).mpr (by rw [h.2.2.2, h.2.2.1, mul_one, eq])
  obtain ⟨left, right⟩ := gainMap_stationary hs.1 ((Real.exp_pos _).trans high) win mem
  rw [h.2.2.1, one_pow, mul_one] at left
  rw [h.2.2.2] at right
  exact ⟨hs, hb, ext, trans, (gainMap_finite t a high).2, left, right⟩

/-- Every open neighborhood of the entire optimizer set traps all
sufficiently good triples, uniformly in time, amplitude and input. -/
theorem peak_stability (terminal : ‖weightedFlow (7 / 10)‖ < 1)
    {U : Set (ℝ × ℝ × Lattice)} (ho : IsOpen U) (cover : peakOptimizers ⊆ U) :
    ∃ δ > 0, ∀ (t a : ℝ) (x : Lattice), 0 ≤ t → |a| ≤ 20 → ‖x‖ = 1 →
      peak - δ < ‖gainMap t a x‖ → (t, a, x) ∈ U := by
  by_contra! bad
  choose t a x time amp unit lo out using fun n : ℕ => bad (1 / (n + 1 : ℝ)) (by positivity)
  obtain ⟨_, _, _, bound⟩ := peak_of_terminal terminal
  have near : Tendsto (fun n => ‖gainMap (t n) (a n) (x n)‖) atTop (𝓝 peak) := by
    have lower := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub peak
    rw [sub_zero] at lower
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds
      (fun n => (lo n).le) ?_
    intro n
    have upper := (gainMap (t n) (a n)).le_opNorm (x n)
    rw [unit, mul_one] at upper
    exact upper.trans (family_bound bound (time n) (amp n))
  obtain ⟨s, b, y, φ, _, ht, ha, hx, hs, hb, hy, _, _, win⟩ :=
    peak_subseq terminal t a x time amp unit near
  have hit := (ht.prodMk_nhds (ha.prodMk_nhds hx)).eventually
    (ho.mem_nhds (cover (show (s, b, y) ∈ peakOptimizers from ⟨hs.1.le, hb.le, hy, win⟩)))
  obtain ⟨n, hn⟩ := hit.exists
  exact out (φ n) hn

/-- This is an open time window for the approximate triples themselves,
in addition to proximity to an exact maximizer in the product metric.
No refined observations are used. -/
theorem PeakNodes.stability_window (nodes : PeakNodes) {d : ForwardData} (w : ForwardWitness d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (t a : ℝ) (x : Lattice), 0 ≤ t → |a| ≤ 20 → ‖x‖ = 1 →
      peak - δ < ‖gainMap t a x‖ →
      t ∈ Set.Ioo (47 / 200) (13 / 40) ∧ ∃ p ∈ peakOptimizers, dist (t, a, x) p < ε := by
  have terminal := nodes.terminal.trans_lt (by norm_num : (993 / 1000 : ℝ) < 1)
  let U := Prod.fst ⁻¹' Set.Ioo (47 / 200 : ℝ) (13 / 40) ∩ Metric.thickening ε peakOptimizers
  have ho : IsOpen U := (isOpen_Ioo.preimage continuous_fst).inter Metric.isOpen_thickening
  have cover : peakOptimizers ⊆ U := by
    rintro ⟨t, a, x⟩ h
    exact ⟨((nodes.enclosure w.lower).2.2.2 t a h.1 h.2.1 (optimizer_norm terminal h)).2,
      Metric.self_subset_thickening hε peakOptimizers h⟩
  obtain ⟨δ, pos, good⟩ := peak_stability terminal ho cover
  refine ⟨δ, pos, fun t a x ht ha hx near => ?_⟩
  have mem := good t a x ht ha hx near
  exact ⟨mem.1, Metric.mem_thickening_iff.mp mem.2⟩

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.first_signed_node' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.first_signed_node

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.of_refined_grid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.of_refined_grid

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.peak_optimizers_compact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.peak_optimizers_compact

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.peak_optimizer_stationary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.peak_optimizer_stationary

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.peak_stability' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.peak_stability

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.stability_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.stability_window
