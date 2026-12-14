import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Max.Remeshing.RemeshingQuadraticEnvelopeWord

/-! # Soundness of a stopped operator graph

The exact flows act linearly and nonexpansively on a real normed space, such as
the space of operators with its energy-induced norm. The enclosure is the
closed convex hull of the live nodes and all exact words from terminal nodes.
The proof uses a common local quadratic remainder at the live nodes and exact
invariance of the terminal arms. Refining each time interval gives invariance
under every finite switching word.

A concrete replay supplies the cap and exact successor identities, binds the
exact semigroups, and proves nonexpansiveness and the uniform Taylor estimate
in the same norm. For a terminal envelope, the pulled-back cap precedes exact
suffix descent. The latter can use `maxValue_le_of_checkGeneratorRows` on each
leg once its generator data are bound.
-/

namespace Max.RemeshingStoppedGraph

set_option autoImplicit false

open Set Metric
open scoped NNReal Pointwise

variable {Mode E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Each mode acts by a nonexpansive semigroup on nonnegative time. -/
structure FlowFamily (Mode E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  step : Mode → ℝ≥0 → E →L[ℝ] E
  step_zero : ∀ l x, step l 0 x = x
  step_add : ∀ l s t x, step l (s + t) x = step l t (step l s x)
  nonexpansive : ∀ l t, LipschitzWith 1 (step l t)

/-- Apply the exact steps in chronological order. -/
def FlowFamily.word (flow : FlowFamily Mode E) (w : List (Mode × ℝ≥0)) (x : E) : E :=
  RemeshingQuadraticEnvelope.run (fun b => flow.step b.1 b.2) w x

@[simp] theorem FlowFamily.word_nil (flow : FlowFamily Mode E) (x : E) : flow.word [] x = x := rfl

@[simp] theorem FlowFamily.word_cons (flow : FlowFamily Mode E) (b : Mode × ℝ≥0)
    (w : List (Mode × ℝ≥0)) (x : E) :
    flow.word (b :: w) x = flow.word w (flow.step b.1 b.2 x) := rfl

theorem FlowFamily.word_append (flow : FlowFamily Mode E) (u v : List (Mode × ℝ≥0)) (x : E) :
    flow.word (u ++ v) x = flow.word v (flow.word u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons b u ih => simpa only [List.cons_append, word_cons] using ih (flow.step b.1 b.2 x)

/-- A uniform distance estimate on generators extends to their closed convex hull. -/
private theorem infDist_le_on_closedConvexHull (f : E →L[ℝ] E) {s : Set E} {ε : ℝ}
    (hnear : ∀ x ∈ s, ∃ y ∈ closedConvexHull ℝ s, dist (f x) y ≤ ε)
    {x : E} (hx : x ∈ closedConvexHull ℝ s) :
    infDist (f x) (closedConvexHull ℝ s) ≤ ε := by
  let K := closedConvexHull ℝ s
  let U := K + closedBall (0 : E) ε
  have hgen : s ⊆ f ⁻¹' closure U := by
    intro z hz
    obtain ⟨y, hy, hd⟩ := hnear z hz
    apply subset_closure
    refine ⟨y, hy, f z - y, by simpa [dist_eq_norm] using hd, ?_⟩
    change y + (f z - y) = f z
    rw [add_comm, sub_add_cancel]
  have hconvex : Convex ℝ (closure U) :=
    (convex_closedConvexHull.add (convex_closedBall 0 ε)).closure
  have hfx : f x ∈ closure U :=
    closedConvexHull_min hgen (hconvex.linear_preimage f.toLinearMap)
      (isClosed_closure.preimage f.continuous) hx
  have hU : U ⊆ {z | infDist z K ≤ ε} := by
    rintro _ ⟨y, hy, d, hd, rfl⟩
    exact (infDist_le_dist_of_mem hy).trans (by simpa [dist_eq_norm] using hd)
  exact closure_minimal hU (isClosed_le (continuous_infDist_pt K) continuous_const) hfx

/-- A nonexpansive step increases the distance to a set by at most its defect on the set. -/
private theorem infDist_step_le {X : Type*} [PseudoMetricSpace X] (f : X → X)
    (hf : LipschitzWith 1 f) {K : Set X} (hK : K.Nonempty) {ε : ℝ}
    (hnear : ∀ y ∈ K, infDist (f y) K ≤ ε) (x : X) :
    infDist (f x) K ≤ infDist x K + ε := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  obtain ⟨y, hy, hdist⟩ := (infDist_lt_iff hK).mp (show infDist x K < b - ε by linarith)
  calc
    infDist (f x) K ≤ infDist (f y) K + dist (f x) (f y) := infDist_le_infDist_add_dist
    _ ≤ ε + dist x y := add_le_add (hnear y hy) (by simpa using hf.dist_le_mul x y)
    _ ≤ b := by linarith

/-- A quadratic local defect vanishes under subdivision of a fixed time interval. -/
private theorem step_mem_of_quadratic_defect (flow : FlowFamily Mode E) (l : Mode)
    {K : Set E} (hK : IsClosed K) {δ : ℝ≥0} (hδ : 0 < δ) (D : ℝ)
    (hnear : ∀ h : ℝ≥0, h ≤ δ → ∀ y ∈ K, infDist (flow.step l h y) K ≤ D * (h : ℝ) ^ 2)
    (t : ℝ≥0) {x : E} (hx : x ∈ K) : flow.step l t x ∈ K := by
  apply (hK.mem_iff_infDist_zero ⟨x, hx⟩).2
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_) infDist_nonneg
  have hδreal : (0 : ℝ) < δ := hδ
  obtain ⟨n, hn⟩ := exists_nat_gt (max ((t : ℝ) / (δ : ℝ)) (D * (t : ℝ) ^ 2 / ε))
  have htime := (le_max_left _ _).trans_lt hn
  have herror := (le_max_right _ _).trans_lt hn
  have hnpos : (0 : ℝ) < n := (div_nonneg t.coe_nonneg hδreal.le).trans_lt htime
  let h : ℝ≥0 := t / n
  have hreal : (h : ℝ) = (t : ℝ) / (n : ℝ) := by simp [h]
  have hh : h ≤ δ := by
    change (h : ℝ) ≤ (δ : ℝ)
    rw [hreal, div_le_iff₀ hnpos]
    simpa [mul_comm] using ((div_lt_iff₀ hδreal).1 htime).le
  have htotal : (n : ℝ≥0) * h = t := by
    have hnne : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hnpos.ne'
    exact mul_div_cancel₀ t hnne
  have hsteps (k : ℕ) : infDist (flow.step l ((k : ℝ≥0) * h) x) K ≤
      (k : ℝ) * (D * (h : ℝ) ^ 2) := by
    induction k with
    | zero => simp [flow.step_zero, infDist_zero_of_mem hx]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, flow.step_add, Nat.cast_succ, add_mul, one_mul]
      exact (infDist_step_le (flow.step l h) (flow.nonexpansive l h) ⟨x, hx⟩ (hnear h hh) _).trans
        (add_le_add ih le_rfl)
  calc
    infDist (flow.step l t x) K ≤ (n : ℝ) * (D * (h : ℝ) ^ 2) := htotal ▸ hsteps n
    _ = D * (t : ℝ) ^ 2 / (n : ℝ) := by
      rw [hreal]
      field_simp
    _ ≤ ε := (div_le_iff₀ hnpos).2 (by simpa [mul_comm] using ((div_lt_iff₀ hε).1 herror).le)

/-- A live start stays in the cap under every finite word. The successor condition
can be supplied by finite barycentric identities in each mode. The terminal
condition is a separate all-suffix bound, for example from descent of a payoff
envelope along the exact flows. -/
theorem word_mem_cap (flow : FlowFamily Mode E) {live terminal cap : Set E} {initial : E}
    (hinit : initial ∈ live) (hclosed : IsClosed cap) (hconvex : Convex ℝ cap)
    (hlive : live ⊆ cap) (hterminal : ∀ z ∈ terminal, ∀ w, flow.word w z ∈ cap)
    (euler : Mode → E → E) {rate D : ℝ} {horizon : ℝ≥0}
    (hrate : 0 < rate) (hhorizon : 0 < horizon) (hD : 0 ≤ D)
    (hsuccessor : ∀ l z, z ∈ live → euler l z ∈ convexHull ℝ (live ∪ terminal))
    (hremainder : ∀ l z, z ∈ live → ∀ h : ℝ≥0, h ≤ horizon →
      dist (flow.step l h z) ((1 - rate * (h : ℝ)) • z + (rate * (h : ℝ)) • euler l z) ≤
        D * (h : ℝ) ^ 2)
    (w : List (Mode × ℝ≥0)) : flow.word w initial ∈ cap := by
  let arms : Set E := {y | ∃ z ∈ terminal, ∃ v, y = flow.word v z}
  let s := live ∪ arms
  let K := closedConvexHull ℝ s
  have hcap : K ⊆ cap := closedConvexHull_min (by
    rintro y (hy | ⟨z, hz, v, rfl⟩)
    · exact hlive hy
    · exact hterminal z hz v) hconvex hclosed
  have hliveK : live ⊆ K := subset_union_left.trans subset_closedConvexHull
  have hnextK : convexHull ℝ (live ∪ terminal) ⊆ K := by
    apply convexHull_min _ convex_closedConvexHull
    rintro z (hz | hz)
    · exact hliveK hz
    · exact subset_closedConvexHull (Or.inr ⟨z, hz, [], rfl⟩ : z ∈ s)
  let eulerHorizon : ℝ≥0 := ⟨rate⁻¹, inv_nonneg.mpr hrate.le⟩
  let δ := min horizon eulerHorizon
  have hδ : 0 < δ := lt_min hhorizon (show (0 : ℝ) < rate⁻¹ from inv_pos.mpr hrate)
  have hstep (l : Mode) (t : ℝ≥0) {x : E} (hx : x ∈ K) : flow.step l t x ∈ K := by
    refine step_mem_of_quadratic_defect flow l isClosed_closedConvexHull hδ D ?_ t hx
    intro h hh y hy
    refine infDist_le_on_closedConvexHull (flow.step l h) ?_ hy
    rintro z (hz | ⟨x₀, hx₀, v, rfl⟩)
    · have hweight : rate * (h : ℝ) ≤ 1 := calc
        rate * (h : ℝ) ≤ rate * rate⁻¹ :=
          mul_le_mul_of_nonneg_left (show (h : ℝ) ≤ rate⁻¹ from hh.trans (min_le_right _ _)) hrate.le
        _ = 1 := mul_inv_cancel₀ hrate.ne'
      refine ⟨_, convex_closedConvexHull (hliveK hz) (hnextK (hsuccessor l z hz))
        (sub_nonneg.mpr hweight) (mul_nonneg hrate.le h.coe_nonneg) (sub_add_cancel _ _), ?_⟩
      exact hremainder l z hz h (hh.trans (min_le_left _ _))
    · refine ⟨flow.step l h (flow.word v x₀), subset_closedConvexHull (Or.inr ?_ : _ ∈ s), ?_⟩
      · exact ⟨x₀, hx₀, v ++ [(l, h)], by simp only [flow.word_append, FlowFamily.word_cons,
          FlowFamily.word_nil]⟩
      · simpa only [dist_self] using mul_nonneg hD (sq_nonneg (h : ℝ))
  have hword (v : List (Mode × ℝ≥0)) (x : E) (hx : x ∈ K) : flow.word v x ∈ K := by
    induction v generalizing x with
    | nil => exact hx
    | cons b v ih => exact ih _ (hstep b.1 b.2 hx)
  exact hcap (hword w initial (hliveK hinit))

end Max.RemeshingStoppedGraph

/-- info: 'Max.RemeshingStoppedGraph.word_mem_cap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingStoppedGraph.word_mem_cap
