import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Fintype.Card

/-! # At most two disjoint arms in one real coordinate

A continuous scalar function with a continuous local inverse on the
observed set separates the arms at a common absolute level. A radial
cut keeps every crossing inside the chart even if an arm wanders far
from it. No isolation of other singularities is required.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.LocalArms

open Set Filter Topology Metric

set_option autoImplicit false
noncomputable section

variable {X ι : Type*} [MetricSpace X] {z : X} {S : Set X} {r δ : ℝ}

def gauge (A : X → ℝ) (z : X) (r : ℝ) (x : X) := max |A x - A z| (dist x z - r)

theorem cross {A : X → ℝ} {U : Set X} (c : Continuous A) (conn : IsPreconnected U)
    (touch : z ∈ closure U) (far : ∃ x ∈ U, 2*r < dist x z)
    (pos : 0 < δ) (lt : δ < r) : ∃ y ∈ U, gauge A z r y = δ := by
  have g : Continuous (gauge A z r) := by unfold gauge; fun_prop
  have zero : gauge A z r z = 0 := by
    simp [gauge,max_eq_left (by linarith : -r ≤ 0)]
  obtain ⟨x,hx,less⟩ := ((mem_closure_iff_frequently.mp touch).and_eventually
    (g.continuousAt.eventually (gt_mem_nhds (zero.trans_lt pos)))).exists
  obtain ⟨w,hw,more⟩ := far
  exact conn.intermediate_value hx hw g.continuousOn
    (show δ ∈ Icc (gauge A z r x) (gauge A z r w) from
      ⟨less.le,le_max_of_le_right (by linarith)⟩)

theorem two [Fintype ι] (U : ι → Set X) (sub : ∀ i, U i ⊆ S)
    (conn : ∀ i, IsPreconnected (U i)) (touch : ∀ i, z ∈ closure (U i))
    (far : ∀ i, ∃ x ∈ U i, x ≠ z) (sep : ∀ i j x, x ∈ U i → x ∈ U j → i = j)
    (A : X → ℝ) (γ : ℝ → X) (ca : Continuous A) (cg : ContinuousAt γ (A z))
    (at_z : γ (A z) = z) (chart : ∀ᶠ x in 𝓝 z, x ∈ S → γ (A x) = x) :
    Fintype.card ι ≤ 2 := by
  obtain ⟨R,hr,ok⟩ := Metric.eventually_nhds_iff.mp chart
  have outer : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i, ∃ x ∈ U i, 2*r < dist x z := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨x,hx,ne⟩ := far i
    filter_upwards [gt_mem_nhds (half_pos (dist_pos.mpr ne))] with r h
    exact ⟨x,hx,by linarith⟩
  have pick : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < R/2 ∧ ∀ i, ∃ x ∈ U i, 2*r < dist x z := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hr)),
      mem_nhdsWithin_of_mem_nhds outer] with r h1 h2 h3
    exact ⟨h1,h2,h3⟩
  obtain ⟨r,pos,small,reach⟩ := pick.exists
  obtain ⟨d,hd,close⟩ := Metric.continuousAt_iff.mp cg r pos
  rw [at_z] at close
  let δ := min r d / 2
  have dp : 0 < δ := half_pos (lt_min pos hd)
  have rd : δ < r := (half_lt_self (lt_min pos hd)).trans_le (min_le_left _ _)
  have dd : δ < d := (half_lt_self (lt_min pos hd)).trans_le (min_le_right _ _)
  choose y hy eq using fun i => cross ca (conn i) (touch i) (reach i) dp rd
  have cut (i : ι) : γ (A (y i)) = y i ∧ |A (y i) - A z| = δ := by
    have h := max_le_iff.mp (eq i).le
    have e := ok (y := y i) (by linarith [h.2]) (sub i (hy i))
    have b := close (show dist (A (y i)) (A z) < d by rw [Real.dist_eq]; exact h.1.trans_lt dd)
    rw [e] at b
    refine ⟨e,?_⟩
    exact (max_eq_left (show dist (y i) z - r ≤ |A (y i)-A z| by
      linarith [abs_nonneg (A (y i)-A z)])).symm.trans (eq i)
  let side (i : ι) := decide (0 ≤ A (y i) - A z)
  have inj : Function.Injective side := by
    intro i j same
    have e : A (y i) = A (y j) := by
      have h := (cut i).2.trans (cut j).2.symm
      have s : 0 ≤ A (y i) - A z ↔ 0 ≤ A (y j) - A z := by
        have q : side i = true ↔ side j = true := by rw [same]
        simpa only [side,decide_eq_true_iff] using q
      by_cases a : 0 ≤ A (y i) - A z
      · rw [abs_of_nonneg a,abs_of_nonneg (s.mp a)] at h
        linarith
      rw [abs_of_neg (lt_of_not_ge a),abs_of_neg (lt_of_not_ge (mt s.mpr a))] at h
      linarith
    have f := (cut i).1.symm.trans ((congrArg γ e).trans (cut j).1)
    exact sep i j _ (hy i) (f.symm ▸ hy j)
  exact (Fintype.card_le_of_injective side inj).trans (by decide)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.LocalArms
