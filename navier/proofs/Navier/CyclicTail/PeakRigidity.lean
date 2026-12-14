import Navier.CyclicTail.PeakCompactness
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Real.Cardinality

/-!
# Rigidity at the sharp transient prefactor

An extremizing orbit forces a plateau for every nonincreasing functional with
the optimal two-sided bounds. Each analytic lower piece meets this plateau only
finitely often. A countable supremum can therefore be sharp only if it fails
to be attained somewhere.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open Filter
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

/-- No regularity, homogeneity or triangle inequality is assumed. -/
structure SharpGauge (p : Lattice → ℝ) : Prop where
  lower : ∀ x, ‖x‖ ≤ p x
  upper : ∀ x, p x ≤ peak * ‖x‖
  noninc : ∀ t : ℝ, 0 ≤ t → ∀ x, p (weightedFlow t x) ≤ p x

private theorem flow_add (s t : ℝ) : weightedFlow (s + t) = weightedFlow s * weightedFlow t := by
  simp only [weightedFlow, exposureFlow_const, smul_mul_assoc, mul_smul_comm, smul_smul,
    exposureFlow_add, add_div, add_mul, Real.exp_add]
  rw [mul_comm (Real.exp (s / 20))]

/-- The exponential formula is analytic in operator norm. -/
theorem weightedFlow_analytic (t : ℝ) : AnalyticAt ℝ weightedFlow t := by
  have lin : AnalyticAt ℝ (fun s : ℝ => s • (-atAmplitude 20)) t :=
    analyticAt_id.fun_smul analyticAt_const
  have scalar : AnalyticAt ℝ (fun s : ℝ => Real.exp (s / 20)) t :=
    (analyticAt_id.div_const (c := (20 : ℝ))).rexp
  exact scalar.fun_smul ((NormedSpace.exp_analytic (𝕂 := ℝ) _).comp lin)

theorem weightedFlow_apply_analytic (x : Lattice) (t : ℝ) :
    AnalyticAt ℝ (fun s => weightedFlow s x) t :=
  ((ContinuousLinearMap.apply ℝ Lattice x).analyticAt _).comp (weightedFlow_analytic t)

variable {p : Lattice → ℝ}

/-- Along a unit extremizer the gauge stays at the peak up to the winning
time, then is strictly smaller by the terminal time. -/
theorem SharpGauge.plateau (hp : SharpGauge p) (terminal : ‖weightedFlow (7 / 10)‖ < 1) :
    ∃ (x : Lattice) (t : ℝ), ‖x‖ = 1 ∧ t ∈ Set.Ioo (0 : ℝ) (7 / 10) ∧
      ‖weightedFlow t x‖ = peak ∧ (∀ s ∈ Set.Icc (0 : ℝ) t, p (weightedFlow s x) = peak) ∧
      p (weightedFlow (7 / 10) x) < peak := by
  obtain ⟨t, ht, op, _, x, hx, _, _, win, _⟩ := peak_extremizer terminal
  refine ⟨x, t, hx, ht, win, ?_, ?_⟩
  · intro s hs
    have eq : weightedFlow (t - s) (weightedFlow s x) = weightedFlow t x := by
      have add := flow_add (t - s) s
      rw [sub_add_cancel] at add
      rw [add]
      rfl
    have lo := hp.noninc _ (sub_nonneg.mpr hs.2) (weightedFlow s x)
    rw [eq] at lo
    exact le_antisymm ((hp.noninc s hs.1 x).trans (by simpa [hx] using hp.upper x))
      (win.symm.trans_le ((hp.lower _).trans lo))
  · have pos : 0 < peak := (weightedFlow_pos t).trans_eq op
    exact (hp.upper _).trans_lt (mul_lt_of_lt_one_right pos
      ((weightedFlow _).le_opNorm x |>.trans_lt (by simpa [hx] using terminal)))

variable {ι : Type*} [countable : Countable ι]

/-- A strictly increasing rescaling allows the same test for the gauge
and its square. At some nonzero point every piece falls strictly short. -/
theorem SharpGauge.analytic_gap (hp : SharpGauge p) (terminal : ‖weightedFlow (7 / 10)‖ < 1)
    {φ : ℝ → ℝ} (mono : StrictMonoOn φ (Set.Ici 0)) (f : ι → Lattice → ℝ)
    (analytic : ∀ i x, AnalyticOnNhd ℝ (fun s => f i (weightedFlow s x)) (Set.Icc 0 (7 / 10)))
    (below : ∀ i x, f i x ≤ φ (p x)) :
    ∃ y : Lattice, y ≠ 0 ∧ ∀ i, f i y < φ (p y) := by
  obtain ⟨x, t, _, ht, _, flat, drop⟩ := hp.plateau terminal
  have hn : 0 ≤ p (weightedFlow (7 / 10) x) := (norm_nonneg _).trans (hp.lower _)
  let hit (i : ι) := {s ∈ Set.Icc (0 : ℝ) (7 / 10) | f i (weightedFlow s x) = φ peak}
  have finite (i : ι) : (hit i).Finite := by
    have lt := (below i _).trans_lt (mono hn (hn.trans drop.le) drop)
    rcases (analytic i x).eqOn_or_eventually_ne_of_preconnected
      (analyticOnNhd_const (v := φ peak)) isPreconnected_Icc with same | rare
    · exact (lt.ne (same (Set.right_mem_Icc.mpr (by norm_num)))).elim
    exact (isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin rare).subset
      fun _ hs => ⟨hs.1, fun ne => ne hs.2⟩
  have misses : ¬ Set.Ioo 0 t ⊆ ⋃ i, hit i := by
    intro cover
    exact ht.1.not_ge (Cardinal.Real.Ioo_countable_iff.mp
      ((Set.countable_iUnion fun i => (finite i).countable).mono cover))
  obtain ⟨s, hs, miss⟩ := Set.not_subset.mp misses
  have eq := flat s ⟨hs.1.le, hs.2.le⟩
  refine ⟨weightedFlow s x, ?_, fun i => (below i _).lt_of_ne ?_⟩
  · intro zero
    have pos := hn.trans_lt drop
    rw [zero] at eq
    exact pos.not_ge (eq.symm.trans_le (by simpa using hp.upper 0))
  · rw [eq]
    exact fun he => miss (Set.mem_iUnion.mpr ⟨i, ⟨hs.1.le, (hs.2.trans ht.2).le⟩, he⟩)

/-- In particular, no finite or countable family of continuous quadratic
forms can realize the square by a pointwise maximum. -/
theorem SharpGauge.quadratic_gap (hp : SharpGauge p) (terminal : ‖weightedFlow (7 / 10)‖ < 1)
    (M : ι → Lattice →L[ℝ] Lattice) (below : ∀ i x, ⟪x, M i x⟫_ℝ ≤ p x ^ 2) :
    ∃ y : Lattice, y ≠ 0 ∧ ∀ i, ⟪y, M i y⟫_ℝ < p y ^ 2 := by
  refine hp.analytic_gap terminal (φ := fun a => a ^ 2)
    (fun _ ha _ _ h => pow_lt_pow_left₀ h ha (by decide)) (fun i x => ⟪x, M i x⟫_ℝ) ?_ below
  intro i x s _
  have h := weightedFlow_apply_analytic x s
  let pairing : Lattice →L[ℝ] Lattice →L[ℝ] ℝ := innerSL ℝ
  exact (pairing.analyticAt_bilinear _).comp (h.prod (((M i).analyticAt _).comp h))

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_analytic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_analytic

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_apply_analytic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_apply_analytic

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.plateau' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.plateau

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.analytic_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.analytic_gap

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.quadratic_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.quadratic_gap
