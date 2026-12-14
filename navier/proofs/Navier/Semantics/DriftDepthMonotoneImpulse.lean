import Navier.Semantics.DriftDepthMonotoneStages
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Identification of the smooth stage budget with the original stress impulse. -/

namespace Navier.Semantics.DriftDepthMonotone

open Set MeasureTheory

set_option autoImplicit false

namespace SmoothStage

/-- Absolute continuity identifies the integrated stage rate from its left derivative.
The value assigned to the original stress at a switch does not affect the integral. -/
theorem impulse_eq {h a b density : ℝ} {Q q stress : ℝ → ℝ}
    {W U Uy Uyy K Ky : ℝ → ℝ → ℝ}
    (stage : SmoothStage h a b Q W U q Uy Uyy K Ky)
    (ac : AbsolutelyContinuousOnInterval Q a b)
    (trace : q =ᵐ[volume.restrict (Ioc a b)] fun s => stress s / density)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Q t = Q a + ∫ s in a..t, stress s / density := by
  have ac' := ac.mono (show uIcc a t ⊆ uIcc a b by
    rw [uIcc_of_le ht.1, uIcc_of_le stage.ordered.le]
    exact Icc_subset_Icc_right ht.2)
  have rate : deriv Q =ᵐ[volume.restrict (Ioc a t)] fun s => stress s / density := by
    have differentiable := ae_mono (Measure.restrict_le_self (s := Ioc a t)) ac'.ae_differentiableAt
    have agree := trace.filter_mono (ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right ht.2)))
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := t)),
      differentiable, agree] with s hs d htrace
    have left := stage.timeQ s (Ioc_subset_Ioc_right ht.2 hs)
    have both := (d (uIcc_of_le ht.1 ▸ (show s ∈ Icc a t from ⟨hs.1.le, hs.2⟩))).hasDerivAt
    have unique : UniqueDiffWithinAt ℝ (Icc a s) s := uniqueDiffOn_Icc hs.1 s ⟨hs.1.le, le_rfl⟩
    exact (UniqueDiffWithinAt.eq_deriv (Icc a s) unique both.hasDerivWithinAt left).trans htrace
  have eq := intervalIntegral.integral_congr_ae_restrict (a := a) (b := t) (uIoc_of_le ht.1 ▸ rate)
  linarith only [ac'.integral_deriv_eq_sub, eq]

end SmoothStage

namespace SmoothStages

variable {h density : ℝ} {n : ℕ} {node : ℕ → ℝ} {Q stress : ℝ → ℝ} {W U : ℝ → ℝ → ℝ}

/-- The same slab stages carry an absolutely continuous budget and match the physical stress
almost everywhere. The stage rate uses the left trace at its right endpoint. -/
def MatchesStress (h : ℝ) (n : ℕ) (node : ℕ → ℝ) (Q : ℝ → ℝ)
    (W U : ℝ → ℝ → ℝ) (stress : ℝ → ℝ) (density : ℝ) : Prop :=
  ∀ i < n, ∃ (q : ℝ → ℝ) (Uy Uyy K Ky : ℝ → ℝ → ℝ),
    SmoothStage h (node i) (node (i + 1)) Q W U q Uy Uyy K Ky ∧
    AbsolutelyContinuousOnInterval Q (node i) (node (i + 1)) ∧
    q =ᵐ[volume.restrict (Ioc (node i) (node (i + 1)))] fun s => stress s / density

theorem MatchesStress.smoothStages (agreement : MatchesStress h n node Q W U stress density) :
    SmoothStages h n node Q W U := by
  refine ⟨fun i hi => ?_⟩
  obtain ⟨q, Uy, Uyy, K, Ky, stage, _, _⟩ := agreement i hi
  exact ⟨q, Uy, Uyy, K, Ky, stage⟩

private theorem node_le (chain : SmoothStages h n node Q W U)
    {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) : node i ≤ node j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hj := Nat.lt_of_succ_le hjn
    obtain ⟨_, _, _, _, _, stage⟩ := chain.stage j hj
    exact (ih hj.le).trans stage.ordered.le

/-- The accumulated kinematic stress equals the common stage budget at every closed time. -/
theorem MatchesStress.impulse_eq (agreement : MatchesStress h n node Q W U stress density)
    (initial : Q (node 0) = 0) (integrable : IntervalIntegrable stress volume (node 0) (node n)) :
    ∀ t ∈ Icc (node 0) (node n), Q t = ∫ s in node 0..t, stress s / density := by
  have chain := agreement.smoothStages
  have order {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) := node_le chain hij hjn
  have startEnd := order (Nat.zero_le n) le_rfl
  have restrict {a b : ℝ} (ha : node 0 ≤ a) (hab : a ≤ b) (hb : b ≤ node n) :
      IntervalIntegrable (fun s => stress s / density) volume a b :=
    (integrable.div_const density).mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le startEnd]
      exact Icc_subset_Icc ha hb)
  have byNode (j : ℕ) (hj : j ≤ n) :
      ∀ t ∈ Icc (node 0) (node j), Q t = ∫ s in node 0..t, stress s / density := by
    induction j with
    | zero =>
      intro t ht
      rw [le_antisymm ht.2 ht.1, initial, intervalIntegral.integral_same]
    | succ j ih =>
      intro t ht
      have inside := Nat.lt_of_succ_le hj
      by_cases early : t ≤ node j
      · exact ih inside.le t ⟨ht.1, early⟩
      have first := order (Nat.zero_le j) inside.le
      have last := order hj le_rfl
      obtain ⟨_, _, _, _, _, stage, ac, trace⟩ := agreement j inside
      rw [stage.impulse_eq ac trace ⟨(lt_of_not_ge early).le, ht.2⟩,
        ih inside.le (node j) ⟨first, le_rfl⟩,
        intervalIntegral.integral_add_adjacent_intervals (restrict le_rfl first (order inside.le le_rfl))
          (restrict first (lt_of_not_ge early).le (ht.2.trans last))]
  exact byNode n le_rfl

end SmoothStages

section Window

variable {start stop density : ℝ} {Q stress : ℝ → ℝ}

/-- Nonnegative kinematic stress makes the identified impulse monotone on the physical schedule. -/
theorem impulse_monotoneOn (density_pos : 0 < density)
    (integrable : IntervalIntegrable stress volume start stop)
    (nonnegative : 0 ≤ᵐ[volume.restrict (Ioc start stop)] stress)
    (impulse : ∀ t ∈ Icc start stop, Q t = ∫ s in start..t, stress s / density) :
    MonotoneOn Q (Icc start stop) := by
  intro x hx y hy hxy
  have hint := (integrable.div_const density).mono_set (c := start) (d := y) (by
    rw [uIcc_of_le hy.1, uIcc_of_le (hy.1.trans hy.2)]
    exact Icc_subset_Icc_right hy.2)
  have stress_nonneg : 0 ≤ᵐ[volume.restrict (Ioc start y)] stress :=
    ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right hy.2)) nonnegative
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc start y)] fun s => stress s / density :=
    stress_nonneg.mono fun _ hs => div_nonneg hs density_pos.le
  rw [impulse x hx, impulse y hy]
  exact intervalIntegral.integral_mono_interval le_rfl hx.1 hxy hnonneg hint

/-- An outward upper for the original impulse at a window's right endpoint bounds the
nonnegative budget everywhere in that contained window. -/
theorem impulse_le_on_window {a b Qword : ℝ} (density_pos : 0 < density)
    (integrable : IntervalIntegrable stress volume start stop)
    (nonnegative : 0 ≤ᵐ[volume.restrict (Ioc start stop)] stress)
    (impulse : ∀ t ∈ Icc start stop, Q t = ∫ s in start..t, stress s / density)
    (ordered : a ≤ b) (within : Icc a b ⊆ Icc start stop)
    (endpoint : (∫ s in start..b, stress s / density) ≤ Qword) :
    ∀ t ∈ Icc a b, 0 ≤ Q t ∧ Q t ≤ Qword := by
  intro t ht
  have start_mem := left_mem_Icc.mpr ((within ht).1.trans (within ht).2)
  have stop_mem := within (right_mem_Icc.mpr ordered)
  have mono := impulse_monotoneOn density_pos integrable nonnegative impulse
  have zero : Q start = 0 := by rw [impulse start start_mem, intervalIntegral.integral_same]
  rw [← zero]
  exact ⟨mono start_mem (within ht) (within ht).1, (mono (within ht) stop_mem ht.2).trans
    ((impulse b stop_mem).trans_le endpoint)⟩

end Window

end Navier.Semantics.DriftDepthMonotone

/-- info: 'Navier.Semantics.DriftDepthMonotone.SmoothStage.impulse_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.SmoothStage.impulse_eq

/-- info: 'Navier.Semantics.DriftDepthMonotone.SmoothStages.MatchesStress.impulse_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.SmoothStages.MatchesStress.impulse_eq

/-- info: 'Navier.Semantics.DriftDepthMonotone.impulse_monotoneOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.impulse_monotoneOn

/-- info: 'Navier.Semantics.DriftDepthMonotone.impulse_le_on_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.impulse_le_on_window
