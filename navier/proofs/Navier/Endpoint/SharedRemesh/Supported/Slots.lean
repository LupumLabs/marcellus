import Navier.Endpoint.SharedRemesh.Supported.Basic

/-! Exact transportation demands for one or two compositions at each target. -/

namespace Navier.Endpoint.SharedRemesh.Supported

open JointProbeBudget
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

/-- Equal levels represent a single slot with an unused upper slot. -/
structure Levels (m : ℕ) where
  lower : Amount m
  upper : Amount m
  ordered : ∀ i, lower i ≤ upper i

namespace Problem

variable {n m : ℕ} {P : Problem n m} {L : Levels m}

/-- Edges remaining for combined mass after zero sources and zero targets are removed. -/
def ReducedEdge (P : Problem n m) (j : Fin (n + 1)) (i : Fin (m + 1)) : Prop :=
  P.allowed j i ∧ 0 < P.sourceMass j ∧ 0 < P.targetMass i

def LevelsCover (P : Problem n m) (L : Levels m) : Prop :=
  ∀ j i, P.ReducedEdge j i →
    P.composition j = L.lower i ∨ P.composition j = L.upper i

def LocalMeans (P : Problem n m) (L : Levels m) : Prop :=
  ∀ i, L.lower i * P.targetMass i ≤ P.targetActual i ∧
    P.targetActual i ≤ L.upper i * P.targetMass i

noncomputable def lowerDemand (P : Problem n m) (L : Levels m) (i : Fin (m + 1)) : ℝ := by
  classical
  exact if L.lower i = L.upper i then P.targetMass i else
    (L.upper i * P.targetMass i - P.targetActual i) / (L.upper i - L.lower i)

noncomputable def upperDemand (P : Problem n m) (L : Levels m) (i : Fin (m + 1)) : ℝ := by
  classical
  exact if L.lower i = L.upper i then 0 else
    (P.targetActual i - L.lower i * P.targetMass i) / (L.upper i - L.lower i)

structure SlotFlow (P : Problem n m) (L : Levels m) (lo hi : Flow n m) : Prop where
  lower_nonneg : ∀ i j, 0 ≤ lo i j
  upper_nonneg : ∀ i j, 0 ≤ hi i j
  lower_support : ∀ i j, lo i j ≠ 0 → P.ReducedEdge j i ∧ P.composition j = L.lower i
  upper_support : ∀ i j, hi i j ≠ 0 →
    P.ReducedEdge j i ∧ P.composition j = L.upper i ∧ L.lower i < L.upper i
  supply : ∀ j, ∑ i, (lo i j + hi i j) = P.sourceMass j
  lower_demand : ∀ i, ∑ j, lo i j = P.lowerDemand L i
  upper_demand : ∀ i, ∑ j, hi i j = P.upperDemand L i

theorem demands_nonneg (hm : P.LocalMeans L) (i : Fin (m + 1)) :
    0 ≤ P.lowerDemand L i ∧ 0 ≤ P.upperDemand L i := by
  classical
  by_cases heq : L.lower i = L.upper i
  · simp [lowerDemand, upperDemand, heq, P.targetMass_nonneg]
  · have hdenom := sub_nonneg.mpr (L.ordered i)
    simp only [lowerDemand, upperDemand, if_neg heq]
    exact ⟨div_nonneg (sub_nonneg.mpr (hm i).2) hdenom,
      div_nonneg (sub_nonneg.mpr (hm i).1) hdenom⟩

theorem demand_balances (hm : P.LocalMeans L) (i : Fin (m + 1)) :
    P.lowerDemand L i + P.upperDemand L i = P.targetMass i ∧
      L.lower i * P.lowerDemand L i + L.upper i * P.upperDemand L i = P.targetActual i := by
  classical
  by_cases heq : L.lower i = L.upper i
  · have ha : L.lower i * P.targetMass i = P.targetActual i :=
      le_antisymm (hm i).1 (by simpa only [← heq] using (hm i).2)
    simp [lowerDemand, upperDemand, heq, ← ha]
  · have hdenom : L.upper i - L.lower i ≠ 0 := sub_ne_zero.mpr (fun h => heq h.symm)
    simp only [lowerDemand, upperDemand, if_neg heq]
    constructor <;> field_simp [hdenom] <;> ring

private theorem eq_demands_of_balances (i : Fin (m + 1)) {l h : ℝ}
    (hw : l + h = P.targetMass i) (ha : L.lower i * l + L.upper i * h = P.targetActual i)
    (hzero : L.lower i = L.upper i → h = 0) :
    l = P.lowerDemand L i ∧ h = P.upperDemand L i := by
  classical
  by_cases heq : L.lower i = L.upper i
  · simp [lowerDemand, upperDemand, heq, hzero heq] at hw ⊢
    exact hw
  · have hdenom : L.upper i - L.lower i ≠ 0 := sub_ne_zero.mpr (fun h => heq h.symm)
    simp only [lowerDemand, upperDemand, if_neg heq]
    constructor <;> apply (eq_div_iff hdenom).mpr <;> rw [← hw, ← ha] <;> ring

private theorem sum_weighted_of_level {g : Flow n m} (i : Fin (m + 1)) (z : ℝ)
    (hs : ∀ j, g i j ≠ 0 → P.composition j = z) :
    (∑ j, P.composition j * g i j) = z * ∑ j, g i j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hz : g i j = 0
  · simp [hz]
  · rw [hs j hz]

theorem CombinedFlow.reducedEdge_of_ne_zero {f : Flow n m} (h : P.CombinedFlow f)
    {i : Fin (m + 1)} {j : Fin (n + 1)} (hf : f i j ≠ 0) : P.ReducedEdge j i :=
  ⟨by_contra fun hn => hf (h.support i j hn),
    lt_of_le_of_ne (P.sourceMass_nonneg j) fun hm => hf (h.eq_zero_of_sourceMass_zero hm.symm i),
    lt_of_le_of_ne (P.targetMass_nonneg i) fun hm => hf (h.eq_zero_of_targetMass_zero hm.symm j)⟩

/-- The lower level takes every matching entry. A nonzero remaining entry
must match a distinct upper level. -/
theorem CombinedFlow.exists_slots {f : Flow n m} (h : P.CombinedFlow f)
    (covers : P.LevelsCover L) :
    P.LocalMeans L ∧ ∃ lo hi, P.SlotFlow L lo hi ∧ ∀ i j, lo i j + hi i j = f i j := by
  classical
  let lo : Flow n m := fun i j => if P.composition j = L.lower i then f i j else 0
  let hi : Flow n m := fun i j => if P.composition j = L.lower i then 0 else f i j
  have hsplit (i j) : lo i j + hi i j = f i j := by
    by_cases he : P.composition j = L.lower i <;> simp [lo, hi, he]
  have hlo (i j) : 0 ≤ lo i j := by
    dsimp [lo]
    split
    · exact h.nonneg i j
    · exact le_rfl
  have hhi (i j) : 0 ≤ hi i j := by
    dsimp [hi]
    split
    · exact le_rfl
    · exact h.nonneg i j
  have hlos (i j) (hn : lo i j ≠ 0) : P.ReducedEdge j i ∧ P.composition j = L.lower i := by
    have he : P.composition j = L.lower i := by
      by_contra hnlevel
      exact hn (if_neg hnlevel)
    have hf : f i j ≠ 0 := by simpa [lo, he] using hn
    exact ⟨h.reducedEdge_of_ne_zero hf, he⟩
  have hhis (i j) (hn : hi i j ≠ 0) :
      P.ReducedEdge j i ∧ P.composition j = L.upper i ∧ L.lower i < L.upper i := by
    have he : P.composition j ≠ L.lower i := fun hlevel => hn (if_pos hlevel)
    have hf : f i j ≠ 0 := by simpa [hi, he] using hn
    have hr := h.reducedEdge_of_ne_zero hf
    have hupper := (covers j i hr).resolve_left he
    refine ⟨hr, hupper, lt_of_le_of_ne (L.ordered i) ?_⟩
    intro heq
    exact he (hupper.trans heq.symm)
  have hW (i) : (∑ j, lo i j) + (∑ j, hi i j) = P.targetMass i := by
    simpa only [← Finset.sum_add_distrib, hsplit] using h.demand i
  have hA (i) : L.lower i * (∑ j, lo i j) + L.upper i * (∑ j, hi i j) = P.targetActual i := by
    rw [← sum_weighted_of_level i (L.lower i) (fun j hn => (hlos i j hn).2),
      ← sum_weighted_of_level i (L.upper i) (fun j hn => (hhis i j hn).2.1),
      ← Finset.sum_add_distrib]
    simpa only [← mul_add, hsplit] using h.moment i
  have hmeans : P.LocalMeans L := by
    intro i
    rw [← hW i, ← hA i, mul_add, mul_add]
    exact ⟨add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (L.ordered i) (Finset.sum_nonneg fun j _ => hhi i j)),
      add_le_add
        (mul_le_mul_of_nonneg_right (L.ordered i) (Finset.sum_nonneg fun j _ => hlo i j)) le_rfl⟩
  have hd (i) : (∑ j, lo i j) = P.lowerDemand L i ∧ (∑ j, hi i j) = P.upperDemand L i :=
    eq_demands_of_balances i (hW i) (hA i) (by
      intro heq
      apply Finset.sum_eq_zero
      intro j _
      by_contra hn
      exact (lt_irrefl _ (heq ▸ (hhis i j hn).2.2)))
  refine ⟨hmeans, lo, hi, ⟨hlo, hhi, hlos, hhis, ?_, fun i => (hd i).1, fun i => (hd i).2⟩, hsplit⟩
  intro j
  simpa only [hsplit] using h.supply j

theorem SlotFlow.combinedFlow {lo hi : Flow n m} (h : P.SlotFlow L lo hi)
    (hm : P.LocalMeans L) : P.CombinedFlow (fun i j => lo i j + hi i j) := by
  refine ⟨fun i j => add_nonneg (h.lower_nonneg i j) (h.upper_nonneg i j), ?_, h.supply, ?_, ?_⟩
  · intro i j hn
    have hl : lo i j = 0 := by
      by_contra hne
      exact hn (h.lower_support i j hne).1.1
    have hh : hi i j = 0 := by
      by_contra hne
      exact hn (h.upper_support i j hne).1.1
    simp [hl, hh]
  · intro i
    rw [Finset.sum_add_distrib, h.lower_demand, h.upper_demand]
    exact (demand_balances hm i).1
  · intro i
    simp only [mul_add, Finset.sum_add_distrib]
    rw [sum_weighted_of_level i (L.lower i) (fun j hn => (h.lower_support i j hn).2),
      sum_weighted_of_level i (L.upper i) (fun j hn => (h.upper_support i j hn).2.1),
      h.lower_demand, h.upper_demand]
    exact (demand_balances hm i).2

theorem combinedFlow_exists_iff_slots (covers : P.LevelsCover L) :
    (∃ f, P.CombinedFlow f) ↔ P.LocalMeans L ∧ ∃ lo hi, P.SlotFlow L lo hi := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨hm, lo, hi, h, _⟩ := hf.exists_slots covers
    exact ⟨hm, lo, hi, h⟩
  · rintro ⟨hm, lo, hi, h⟩
    exact ⟨_, h.combinedFlow hm⟩

theorem transfer_exists_iff_slots (covers : P.LevelsCover L) :
    (∃ T : Transfer n m, P.Transfers T) ↔
      P.ZeroSourcesHaveNeighbor ∧ P.LocalMeans L ∧ ∃ lo hi, P.SlotFlow L lo hi := by
  rw [P.transfer_exists_iff_combinedFlow, combinedFlow_exists_iff_slots covers]

end Problem

end Navier.Endpoint.SharedRemesh.Supported
