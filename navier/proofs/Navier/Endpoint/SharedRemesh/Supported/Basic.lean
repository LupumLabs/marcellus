import Navier.Endpoint.JointProbeBudget

/-! One support-constrained common map and its combined-mass representation. -/

namespace Navier.Endpoint.SharedRemesh.Supported

open JointProbeBudget Matrix
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

abbrev Flow (n m : ℕ) := Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ

/-- The four amount vectors and the eligible relation on their original cell labels. -/
structure Problem (n m : ℕ) where
  allowed : Fin (n + 1) → Fin (m + 1) → Prop
  sourceActual : Amount n
  sourceReference : Amount n
  targetActual : Amount m
  targetReference : Amount m
  sourceActual_nonneg : ∀ j, 0 ≤ sourceActual j
  sourceReference_nonneg : ∀ j, 0 ≤ sourceReference j
  targetActual_nonneg : ∀ i, 0 ≤ targetActual i
  targetReference_nonneg : ∀ i, 0 ≤ targetReference i

namespace Problem

variable {n m : ℕ} {P : Problem n m}

def sourceMass (P : Problem n m) (j : Fin (n + 1)) : ℝ :=
  P.sourceActual j + P.sourceReference j

def targetMass (P : Problem n m) (i : Fin (m + 1)) : ℝ :=
  P.targetActual i + P.targetReference i

/-- Real division gives a harmless value of zero at a source of zero mass. -/
noncomputable def composition (P : Problem n m) (j : Fin (n + 1)) : ℝ :=
  P.sourceActual j / P.sourceMass j

theorem sourceMass_nonneg (P : Problem n m) (j : Fin (n + 1)) : 0 ≤ P.sourceMass j :=
  add_nonneg (P.sourceActual_nonneg j) (P.sourceReference_nonneg j)

theorem targetMass_nonneg (P : Problem n m) (i : Fin (m + 1)) : 0 ≤ P.targetMass i :=
  add_nonneg (P.targetActual_nonneg i) (P.targetReference_nonneg i)

theorem composition_mul_sourceMass (P : Problem n m) (j : Fin (n + 1)) :
    P.composition j * P.sourceMass j = P.sourceActual j := by
  by_cases hz : P.sourceMass j = 0
  · have ha : P.sourceActual j = 0 := by
      have hr := P.sourceReference_nonneg j
      have ha := P.sourceActual_nonneg j
      unfold sourceMass at hz
      linarith
    simp [hz, ha]
  · exact div_mul_cancel₀ _ hz

/-- A zero source still needs an original eligible target for its stochastic column. -/
def ZeroSourcesHaveNeighbor (P : Problem n m) : Prop :=
  ∀ j, P.sourceMass j = 0 → ∃ i, P.allowed j i

structure Transfers (P : Problem n m) (T : Transfer n m) : Prop where
  support : ∀ i j, ¬ P.allowed j i → T.matrix i j = 0
  actual : T.matrix *ᵥ P.sourceActual = P.targetActual
  reference : T.matrix *ᵥ P.sourceReference = P.targetReference

structure CombinedFlow (P : Problem n m) (f : Flow n m) : Prop where
  nonneg : ∀ i j, 0 ≤ f i j
  support : ∀ i j, ¬ P.allowed j i → f i j = 0
  supply : ∀ j, ∑ i, f i j = P.sourceMass j
  demand : ∀ i, ∑ j, f i j = P.targetMass i
  moment : ∀ i, ∑ j, P.composition j * f i j = P.targetActual i

theorem Transfers.hasNeighbor {T : Transfer n m} (h : P.Transfers T) (j : Fin (n + 1)) :
    ∃ i, P.allowed j i := by
  by_contra hnone
  have hn (i) : ¬ P.allowed j i := fun hi => hnone ⟨i, hi⟩
  have hsum := T.columnSum j
  simp only [fun i => h.support i j (hn i), Finset.sum_const_zero] at hsum
  exact zero_ne_one hsum

theorem CombinedFlow.eq_zero_of_sourceMass_zero {f : Flow n m} (h : P.CombinedFlow f)
    {j : Fin (n + 1)} (hz : P.sourceMass j = 0) (i : Fin (m + 1)) : f i j = 0 := by
  have hs : ∑ i, f i j = 0 := (h.supply j).trans hz
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h.nonneg i j)).mp hs i
    (Finset.mem_univ i)

theorem CombinedFlow.eq_zero_of_targetMass_zero {f : Flow n m} (h : P.CombinedFlow f)
    {i : Fin (m + 1)} (hz : P.targetMass i = 0) (j : Fin (n + 1)) : f i j = 0 := by
  have hs : ∑ j, f i j = 0 := (h.demand i).trans hz
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h.nonneg i j)).mp hs j
    (Finset.mem_univ j)

theorem Transfers.combinedFlow {T : Transfer n m} (h : P.Transfers T) :
    P.CombinedFlow (fun i j => T.matrix i j * P.sourceMass j) := by
  refine ⟨fun i j => mul_nonneg (T.nonneg i j) (P.sourceMass_nonneg j), ?_, ?_, ?_, ?_⟩
  · intro i j hn
    simp [h.support i j hn]
  · intro j
    rw [← Finset.sum_mul, T.columnSum, one_mul]
  · intro i
    simpa only [sourceMass, targetMass, mul_add, Finset.sum_add_distrib, mulVec, dotProduct] using
      congrArg₂ (· + ·) (congrFun h.actual i) (congrFun h.reference i)
  · intro i
    rw [← congrFun h.actual i]
    change (∑ j, P.composition j * (T.matrix i j * P.sourceMass j)) =
      ∑ j, T.matrix i j * P.sourceActual j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, P.composition_mul_sourceMass]

/-- Positive source columns divide by their mass. Zero source columns select an
original eligible target and have zero combined entries. -/
theorem CombinedFlow.exists_transfer {f : Flow n m} (h : P.CombinedFlow f)
    (hz : P.ZeroSourcesHaveNeighbor) :
    ∃ T : Transfer n m, P.Transfers T ∧
      ∀ i j, T.matrix i j * P.sourceMass j = f i j := by
  classical
  let t : Flow n m := fun i j =>
    if hzero : P.sourceMass j = 0 then
      if i = Classical.choose (hz j hzero) then 1 else 0
    else f i j / P.sourceMass j
  have hnonneg (i j) : 0 ≤ t i j := by
    by_cases hzero : P.sourceMass j = 0
    · dsimp [t]
      rw [dif_pos hzero]
      split <;> norm_num
    · simpa only [t, dif_neg hzero] using div_nonneg (h.nonneg i j) (P.sourceMass_nonneg j)
  have hsum (j) : ∑ i, t i j = 1 := by
    by_cases hzero : P.sourceMass j = 0
    · simp [t, hzero]
    · simp only [t, dif_neg hzero, div_eq_mul_inv, ← Finset.sum_mul, h.supply]
      exact mul_inv_cancel₀ hzero
  have hscaled (i j) : t i j * P.sourceMass j = f i j := by
    by_cases hzero : P.sourceMass j = 0
    · simp [hzero, h.eq_zero_of_sourceMass_zero hzero i]
    · simpa only [t, dif_neg hzero] using div_mul_cancel₀ (f i j) hzero
  have ha : t *ᵥ P.sourceActual = P.targetActual := by
    funext i
    rw [← h.moment i]
    change (∑ j, t i j * P.sourceActual j) = ∑ j, P.composition j * f i j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hscaled, mul_left_comm, P.composition_mul_sourceMass]
  have href : t *ᵥ P.sourceReference = P.targetReference := by
    funext i
    have hw : (t *ᵥ P.sourceActual) i + (t *ᵥ P.sourceReference) i = P.targetMass i := by
      rw [← h.demand i]
      simp only [mulVec, dotProduct, ← Finset.sum_add_distrib, ← mul_add]
      exact Finset.sum_congr rfl fun j _ => hscaled i j
    rw [congrFun ha i] at hw
    unfold targetMass at hw
    exact add_left_cancel hw
  refine ⟨⟨t, hnonneg, hsum⟩, ⟨?_, ha, href⟩, hscaled⟩
  intro i j hn
  by_cases hzero : P.sourceMass j = 0
  · have hne : i ≠ Classical.choose (hz j hzero) := by
      intro he
      exact hn (he ▸ Classical.choose_spec (hz j hzero))
    simp [t, hzero, hne]
  · simp [t, hzero, h.support i j hn]

theorem transfer_exists_iff_combinedFlow (P : Problem n m) :
    (∃ T : Transfer n m, P.Transfers T) ↔
      P.ZeroSourcesHaveNeighbor ∧ ∃ f, P.CombinedFlow f := by
  constructor
  · rintro ⟨T, h⟩
    exact ⟨fun j _ => h.hasNeighbor j, _, h.combinedFlow⟩
  · rintro ⟨hz, f, hf⟩
    obtain ⟨T, hT, _⟩ := hf.exists_transfer hz
    exact ⟨T, hT⟩

/-- A source bound must cover every eligible score. It can be the exact
neighborhood maximum, including a negative maximum. -/
theorem Transfers.score_le {T : Transfer n m} (h : P.Transfers T)
    (p q : Amount m) (b : Amount n)
    (hb : ∀ i j, P.allowed j i → P.sourceActual j * p i + P.sourceReference j * q i ≤ b j) :
    (∑ i, (P.targetActual i * p i + P.targetReference i * q i)) ≤ ∑ j, b j := by
  classical
  calc
    _ = ∑ i, ∑ j, T.matrix i j *
          (P.sourceActual j * p i + P.sourceReference j * q i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← congrFun h.actual i, ← congrFun h.reference i]
      simp only [mulVec, dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j, ∑ i, T.matrix i j *
          (P.sourceActual j * p i + P.sourceReference j * q i) := Finset.sum_comm
    _ ≤ ∑ j, ∑ i, T.matrix i j * b j := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
      by_cases he : P.allowed j i
      · exact mul_le_mul_of_nonneg_left (hb i j he) (T.nonneg i j)
      · simp [h.support i j he]
    _ = ∑ j, b j := by
      simp only [← Finset.sum_mul, T.columnSum, one_mul]

theorem no_transfer_of_strict_dual (P : Problem n m) (p q : Amount m) (b : Amount n)
    (hb : ∀ i j, P.allowed j i → P.sourceActual j * p i + P.sourceReference j * q i ≤ b j)
    (hstrict : (∑ j, b j) < ∑ i, (P.targetActual i * p i + P.targetReference i * q i)) :
    ¬ ∃ T : Transfer n m, P.Transfers T := by
  rintro ⟨T, h⟩
  exact (not_le_of_gt hstrict) (h.score_le p q b hb)

end Problem

end Navier.Endpoint.SharedRemesh.Supported
