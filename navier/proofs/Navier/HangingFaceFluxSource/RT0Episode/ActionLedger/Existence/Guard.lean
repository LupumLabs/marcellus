import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.Closed
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # A strict guard loses the minimizer

Reverse time on `[0, h]` and reflect states through `x ↦ c - x`: rates are reversed and
reflected twice, so they keep their sign, and the action of the reflected metric is unchanged.
Applied to the bottom-edge problem of `closed_needed` with `c = (1, 1)` and `h = 1/2`, the metric
becomes `I/64 + w wᵀ/(64 (10 - 9 x₁))`, `w = (1, 3)`. The guard is `x₂ = 1`, met at `τ = 1/2`
by every path ending at `(1, 1)`; asked strictly before `τ` it reads `x₂ < 1` on `[0, 1/2)`. A
path from `(0, 0)` to `(1, 1)` with the strict guard reverses into a path in `edgeSet`, so it costs
more than the closed minimum. The converse fails: the reflected state set
`{x | (1, 1) - x ∈ edgeSet}` contains `(1, 1)`, so a path in it may reach `(1, 1)` before `τ`.
Only the near-minimizers of `closed_needed`, which have `x₂ > 0` on `(0, 1/2]`, are reversed the
other way, and they satisfy the strict guard. So the strict guard leaves the infimum
unattained.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence

open PotentialLower (Coord rate AC)
open SlabRegularity
open Navier.Semantics.MeanOscillation (sqNorm)

noncomputable section

/-- Time reversal on `[0, h]` composed with the point reflection `x ↦ c - x`. -/
def reverse (c : Coord) (h : ℝ) (r : ℝ → Coord) : ℝ → Coord := fun t => c - r (h - t)

theorem reverse_reverse (c : Coord) (h : ℝ) (r : ℝ → Coord) : reverse c h (reverse c h r) = r := by
  funext t
  simp [reverse]

theorem rate_reverse (c : Coord) (h : ℝ) (r : ℝ → Coord) (t : ℝ) :
    rate (reverse c h r) t = rate r (h - t) := by
  have e₁ : (fun u => (reverse c h r u).1) = fun u => c.1 - (fun s => (r s).1) (h - u) := rfl
  have e₂ : (fun u => (reverse c h r u).2) = fun u => c.2 - (fun s => (r s).2) (h - u) := rfl
  have d₁ : deriv (fun u => (fun s => (r s).1) (h - u)) t = -deriv (fun s => (r s).1) (h - t) :=
    deriv_comp_const_sub (fun s => (r s).1) h t
  have d₂ : deriv (fun u => (fun s => (r s).2) (h - u)) t = -deriv (fun s => (r s).2) (h - t) :=
    deriv_comp_const_sub (fun s => (r s).2) h t
  simp only [rate]
  rw [e₁, e₂, deriv_const_sub, deriv_const_sub, d₁, d₂, neg_neg, neg_neg]

theorem acOn_reverse {f : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h) (hf : AbsolutelyContinuousOnInterval f 0 h)
    (c : ℝ) : AbsolutelyContinuousOnInterval (fun t => c - f (h - t)) 0 h := by
  have d' : IntervalIntegrable (fun u => deriv f (h - u)) volume 0 h := by
    have := hf.intervalIntegrable_deriv.comp_sub_left h
    simp only [sub_zero, sub_self] at this
    exact this.symm
  have acI := d'.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have acK :=
    ((LipschitzWith.const (c - f h)).lipschitzOnWith (s := uIcc 0 h)).absolutelyContinuousOnInterval
  refine acOn_congr (acK.fun_add acI) fun t ht => ?_
  rw [uIcc_of_le hh] at ht
  have sub : uIcc (h - t) h ⊆ uIcc 0 h := by
    rw [uIcc_of_le (by linarith [ht.1]), uIcc_of_le hh]
    exact Icc_subset_Icc (by linarith [ht.2]) le_rfl
  show c - f h + ∫ v in (0 : ℝ)..t, deriv f (h - v) = c - f (h - t)
  rw [intervalIntegral.integral_comp_sub_left (fun s => deriv f s) h, sub_zero,
    (hf.mono sub).integral_deriv_eq_sub]
  ring

/-- Reversal transports admissibility and action to a metric with
`G'(x) = G(c - x)` and the reflected state set. -/
theorem admissible_reverse {G G' : SlabMetric} {K : Set Coord} {c : Coord} {h : ℝ}
    (hG : ∀ x v, G'.energy x v = G.energy (c - x) v) {r : ℝ → Coord}
    (hr : Admissible G K 0 h r) :
    Admissible G' {x | c - x ∈ K} 0 h (reverse c h r) ∧
      G'.action (reverse c h r) 0 h = G.action r 0 h := by
  have hh : 0 ≤ h := hr.ordered
  have ac : AC (reverse c h r) 0 h :=
    ⟨acOn_reverse hh hr.ac.first c.1, acOn_reverse hh hr.ac.second c.2⟩
  have eE : (fun t => G'.energy (reverse c h r t) (rate (reverse c h r) t)) =
      fun t => (fun s => G.energy (r s) (rate r s)) (h - t) := by
    funext t
    rw [hG, rate_reverse]
    simp [reverse]
  have mem : ∀ t ∈ Icc 0 h, reverse c h r t ∈ {x | c - x ∈ K} := by
    intro t ht
    simp only [reverse, mem_setOf_eq, sub_sub_cancel]
    exact hr.mem _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have forward : ∀ᵐ t ∂volume.restrict (Ioc 0 h),
      0 ≤ (rate (reverse c h r) t).1 ∧ 0 ≤ (rate (reverse c h r) t).2 := by
    have hf := (ae_restrict_iff' measurableSet_Ioc).1 hr.forward
    have := (Measure.measurePreserving_sub_left volume h).quasiMeasurePreserving.ae hf
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [this, (volume : Measure ℝ).ae_ne h] with t ht hne hI
    rw [rate_reverse]
    exact ht ⟨by linarith [lt_of_le_of_ne hI.2 hne], by linarith [hI.1]⟩
  have ii : IntervalIntegrable (fun t => (fun s => G.energy (r s) (rate r s)) (h - t))
      volume 0 h := by
    have := (energy_intervalIntegrable hh hr).comp_sub_left h
    simp only [sub_zero, sub_self] at this
    exact this.symm
  refine ⟨⟨ac, mem, forward, ?_, hh⟩, ?_⟩
  · rw [eE]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).1 ii
  · simp only [SlabMetric.action]
    rw [eE, intervalIntegral.integral_comp_sub_left (fun s => G.energy (r s) (rate r s)) h,
      sub_zero, sub_self]

/-- The reflected two-cell metric `I/64 + w wᵀ/(64 (10 - 9 x₁))`, `w = (1, 3)`. -/
def guardMetric : SlabMetric :=
  ⟨fun x => 1 / 64 + 1 / (64 * (10 - 9 * x.1)), fun x => 3 / (64 * (10 - 9 * x.1)),
    fun x => 1 / 64 + 9 / (64 * (10 - 9 * x.1))⟩

theorem guardMetric_energy (x v : Coord) :
    guardMetric.energy x v = edgeMetric.energy ((1, 1) - x) v := by
  have e : (10 : ℝ) - 9 * x.1 = 1 + 9 * ((1, 1) - x).1 := by
    simp only [Prod.fst_sub]
    ring
  simp only [guardMetric, edgeMetric, SlabMetric.energy, SlabMetric.form, e]

theorem edgeMetric_energy_reflect (x v : Coord) :
    edgeMetric.energy x v = guardMetric.energy ((1, 1) - x) v := by
  rw [guardMetric_energy, sub_sub_cancel]

theorem reflect_unitSquare : {x : Coord | (1, 1) - x ∈ unitSquare} = unitSquare := by
  ext x
  simp only [mem_setOf_eq, unitSquare, mem_prod, mem_Icc, Prod.fst_sub, Prod.snd_sub]
  constructor <;> rintro ⟨⟨a, b⟩, c, d⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem guard_elliptic : Elliptic guardMetric unitSquare (1 / 64) (11 / 64) := by
  have pos : ∀ x ∈ unitSquare, 0 < 64 * (10 - 9 * x.1) := fun x hx => by
    have := hx.1.2
    nlinarith
  have refl : ∀ x ∈ unitSquare, (1, 1) - x ∈ unitSquare := fun x hx => by
    rw [← reflect_unitSquare] at hx
    exact hx
  refine ⟨by norm_num, fun x hx v => ?_, fun x hx v => ?_, ?_, ?_, ?_⟩
  · rw [guardMetric_energy]
    exact edge_elliptic.lower _ (refl x hx) v
  · rw [guardMetric_energy]
    exact edge_elliptic.upper _ (refl x hx) v
  · exact continuousOn_const.add (continuousOn_const.div (by fun_prop) fun x hx => (pos x hx).ne')
  · exact continuousOn_const.div (by fun_prop) fun x hx => (pos x hx).ne'
  · exact continuousOn_const.add (continuousOn_const.div (by fun_prop) fun x hx => (pos x hx).ne')

/-- **X10, a strict guard loses the minimizer.** For the reflected two-cell metric, elliptic on
the unit square with `λ = 1/64`, `Λ = 11/64`, on `[0, 1/2]` from `(0, 0)` to `(1, 1)` in the unit
square: a slab minimizer of action `m` exists; every admissible path with `x₂ < 1` on `[0, 1/2)`
costs more than `m`; and for every `ε > 0` one such path costs less than `m + ε`. -/
theorem strict_guard_not_attained :
    Elliptic guardMetric unitSquare (1 / 64) (11 / 64) ∧
      ∃ m : ℝ, (∃ r, Minimizer guardMetric unitSquare 0 (1 / 2) r ∧ r 0 = (0, 0) ∧
          r (1 / 2) = (1, 1) ∧ guardMetric.action r 0 (1 / 2) = m) ∧
        (∀ ρ, Admissible guardMetric unitSquare 0 (1 / 2) ρ → ρ 0 = (0, 0) → ρ (1 / 2) = (1, 1) →
          (∀ t ∈ Ico (0 : ℝ) (1 / 2), (ρ t).2 < 1) → m < guardMetric.action ρ 0 (1 / 2)) ∧
        ∀ ε > 0, ∃ ρ, Admissible guardMetric unitSquare 0 (1 / 2) ρ ∧ ρ 0 = (0, 0) ∧
          ρ (1 / 2) = (1, 1) ∧ (∀ t ∈ Ico (0 : ℝ) (1 / 2), (ρ t).2 < 1) ∧
          guardMetric.action ρ 0 (1 / 2) < m + ε := by
  obtain ⟨-, -, hcl, -, -, -, -, m, ⟨r, hr, r0, rh, ract⟩, nonatt, approx⟩ := closed_needed
  rw [hcl] at hr
  have toGuard := fun {K : Set Coord} {ρ : ℝ → Coord} (h : Admissible edgeMetric K 0 (1 / 2) ρ) =>
    admissible_reverse (G := edgeMetric) (G' := guardMetric) (c := (1, 1)) guardMetric_energy h
  have toEdge := fun {K : Set Coord} {ρ : ℝ → Coord} (h : Admissible guardMetric K 0 (1 / 2) ρ) =>
    admissible_reverse (G := guardMetric) (G' := edgeMetric) (c := (1, 1))
      edgeMetric_energy_reflect h
  have at0 : ∀ ρ : ℝ → Coord, reverse (1, 1) (1 / 2) ρ 0 = (1, 1) - ρ (1 / 2) := fun ρ => by
    simp [reverse]
  have atH : ∀ ρ : ℝ → Coord, reverse (1, 1) (1 / 2) ρ (1 / 2) = (1, 1) - ρ 0 := fun ρ => by
    simp [reverse]
  have z : ((1 : ℝ), (1 : ℝ)) - (1, 1) = (0, 0) := by ext <;> simp
  have o : ((1 : ℝ), (1 : ℝ)) - (0, 0) = (1, 1) := by ext <;> simp
  refine ⟨guard_elliptic, m, ?_, ?_, ?_⟩
  · obtain ⟨adm, act⟩ := toGuard hr.admissible
    rw [reflect_unitSquare] at adm
    refine ⟨_, ⟨adm, fun ρ hρ h0 hh => ?_⟩, by rw [at0, rh, z], by rw [atH, r0, o],
      by rw [act, ract]⟩
    rw [at0, rh, z] at h0
    rw [atH, r0, o] at hh
    obtain ⟨admE, actE⟩ := toEdge hρ
    rw [reflect_unitSquare] at admE
    have := hr.minimal _ admE (by rw [at0, hh, z, r0]) (by rw [atH, h0, o, rh])
    rw [act, ← actE]
    exact this
  · intro ρ hρ h0 hh strict
    obtain ⟨admE, actE⟩ := toEdge hρ
    rw [reflect_unitSquare] at admE
    have memE : ∀ t ∈ Icc (0 : ℝ) (1 / 2), reverse (1, 1) (1 / 2) ρ t ∈ edgeSet := by
      intro t ht
      refine ⟨admE.mem t ht, fun h2 => ?_⟩
      rcases ht.1.lt_or_eq with htp | ht0
      · exfalso
        have s := strict (1 / 2 - t) ⟨by linarith [ht.2], by linarith⟩
        simp only [reverse, Prod.snd_sub] at h2
        linarith
      · rw [← ht0, at0, hh, z]
    have := nonatt _ ⟨admE.ac, memE, admE.forward, admE.finite, admE.ordered⟩
      (by rw [at0, hh, z]) (by rw [atH, h0, o])
    rwa [actE] at this
  · intro ε hε
    obtain ⟨ρ, hρ, h0, hh, pos, cost⟩ := approx ε hε
    obtain ⟨admG, actG⟩ := toGuard hρ
    have sub : {x : Coord | (1, 1) - x ∈ edgeSet} ⊆ unitSquare := by
      intro x hx
      rw [← reflect_unitSquare]
      exact edgeSet_subset hx
    refine ⟨_, admG.mono_set sub, by rw [at0, hh, z], by rw [atH, h0, o], fun t ht => ?_,
      by rw [actG]; exact cost⟩
    have := pos (1 / 2 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simp only [reverse, Prod.snd_sub]
    linarith

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence
