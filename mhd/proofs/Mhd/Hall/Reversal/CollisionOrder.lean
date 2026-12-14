import Mhd.Hall.Reversal.CollisionBudget
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Data.Prod.Lex
import Mathlib.Order.OrderIsoNat

/-!
# Existence of the ordered signed spectrum

Root simplicity gives local finiteness on compact intervals away from zero.
The quadratic rate lower bound then makes every bounded rate interval finite.
Ordering first by rate and then by signed eigenvalue resolves all ties.
-/

namespace Mhd.HallReversal.Collision

open Real Filter Set Topology

noncomputable section

/-- The lower endpoint one avoids the exceptional zero root. -/
theorem finite_roots (b : ℝ) :
    (Icc 1 b ∩ {y : ℝ | cos (2 * y) * cosh (2 * y) = 1}).Finite := by
  have hc : IsClosed {y : ℝ | cos (2 * y) * cosh (2 * y) = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  refine (isCompact_Icc.inter_right hc).finite (isDiscrete_iff_nhdsNE.mpr ?_)
  intro x hx
  rw [inf_principal_eq_bot]
  have hp : 0 < x := lt_of_lt_of_le zero_lt_one hx.1.1
  have he : ∀ᶠ y in 𝓝[≠] x, cos (2 * y) * cosh (2 * y) ≠ 1 := by
    by_contra! h
    exact trace_deriv_ne hp hx.2 (deriv_zero_of_frequently_const h)
  exact he.mono fun _ hy hm ↦ hy hm.2

private def labels : Set (ℝ ×ₗ ℝ) :=
  {z | ∃ x : ℝ, 0 < x ∧ cos (2 * x) * cosh (2 * x) = 1 ∧
    |(ofLex z).2| = 16 * x ^ 2 ∧ (ofLex z).1 = rate x}

private theorem labels_infinite : labels.Infinite := by
  intro h
  obtain ⟨b, hb⟩ := (h.image (fun z ↦ (ofLex z).1)).bddAbove
  obtain ⟨x, hbx, hx, ht⟩ := unbounded_roots b
  have hz : toLex (rate x, 16 * x ^ 2) ∈ labels :=
    ⟨x, by linarith, ht, abs_of_nonneg (by positivity : 0 ≤ 16 * x ^ 2), rfl⟩
  have hle : rate x ≤ b := hb ⟨_, hz, rfl⟩
  nlinarith [rate_ge_sq hx]

private theorem finite_predecessors (w : labels) : (Iic w).Finite := by
  let b := (ofLex w.val).1
  have hf := finite_roots b
  have hs := (hf.image (fun x ↦ toLex (rate x, 16 * x ^ 2))).union
    (hf.image (fun x ↦ toLex (rate x, -(16 * x ^ 2))))
  refine hs.of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn
  intro z hzw
  obtain ⟨x, hx, ht, hm, hr⟩ := z.property
  have h1 : 1 < x := by
    rcases (trace_iff hx).mp ht with h | h
    · linarith [h.lower, pi_gt_three]
    · linarith [h.lower, pi_gt_three]
  have hle : rate x ≤ b :=
    hr.symm.trans_le (Prod.Lex.le_iff'.mp (show z.val ≤ w.val from hzw)).1
  have hmem : x ∈ Icc 1 b ∩ {y : ℝ | cos (2 * y) * cosh (2 * y) = 1} :=
    ⟨⟨h1.le, by nlinarith [rate_ge_sq h1]⟩, ht⟩
  rcases le_total 0 (ofLex z.val).2 with hp | hn
  · rw [abs_of_nonneg hp] at hm
    exact Or.inl ⟨x, hmem, ofLex.injective (Prod.ext hr.symm hm.symm)⟩
  · rw [abs_of_nonpos hn] at hm
    exact Or.inr ⟨x, hmem, ofLex.injective (Prod.ext hr.symm (neg_eq_iff_eq_neg.mp hm).symm)⟩

/-- Rank embeds the infinite list into ℕ, after which we enumerate its range. -/
private def orderedLabels : ℕ ≃o labels := by
  let rank (z : labels) := (Iic z).ncard
  have hm : StrictMono rank := fun _ b h ↦
    ncard_lt_ncard (Iic_ssubset_Iic.mpr h) (finite_predecessors b)
  letI : Infinite labels := infinite_coe_iff.mpr labels_infinite
  letI : Infinite (range rank) := infinite_coe_iff.mpr (infinite_range_of_injective hm.injective)
  exact (Nat.Subtype.orderIsoOfNat _).trans (hm.orderIso rank).symm

/-- A full signed enumeration sorted by H1 rate exists without any input list
or asymptotic spacing hypothesis. -/
theorem orderedSpectrum_exists : Nonempty OrderedSpectrum := by
  let e := orderedLabels
  let μ (i : ℕ) := (ofLex (e i).val).2
  have hex : ∀ i : ℕ, ∃ x : ℝ, 0 < x ∧ cos (2 * x) * cosh (2 * x) = 1 ∧
      |μ i| = 16 * x ^ 2 ∧ (ofLex (e i).val).1 = rate x := fun i ↦ (e i).property
  choose x hx ht hm hr using hex
  refine ⟨⟨x, μ, hx, ht, hm, ?_, ?_, ?_⟩⟩
  · intro i j hij
    have h := hm i
    rw [hij, hm j] at h
    have heq := (sq_eq_sq₀ (hx i).le (hx j).le).mp (by linarith)
    apply e.injective
    apply Subtype.ext
    exact ofLex.injective (Prod.ext (by rw [hr i, hr j, heq]) hij)
  · intro y hy ht' m hmag
    have hz : toLex (rate y, m) ∈ labels := ⟨y, hy, ht', hmag, rfl⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨_, hz⟩
    exact ⟨i, congrArg (fun z : labels ↦ (ofLex z.val).2) hi⟩
  · intro i j hij
    dsimp only
    rw [← hr i, ← hr j]
    exact (Prod.Lex.le_iff'.mp (show (e i).val ≤ (e j).val from e.monotone hij)).1

/-- Concrete indexing for use in the delayed minimax theorem. -/
def sharpSpectrum : OrderedSpectrum := Classical.choice orderedSpectrum_exists

/-- The diagonal model for the constructed sharp spectrum requires exactly two
additional bounded complex-linear readings for error 0.1 when the earliest time is 0.001. -/
theorem sharp_budget_iff {T V : Type*} [NormedAddCommGroup V] (v : T → V → ℝ)
    (n : ℕ) {time : T → ℝ} {b : T} (hb : time b = 1 / 1000) (hmin : ∀ t, time b ≤ time t) :
    0.1 ∈ Delayed.budgets n (Delayed.loss v (Delayed.weights time sharpSpectrum.γ)) ↔ 2 ≤ n :=
  sharpSpectrum.budget_iff v n hb hmin

end

end Mhd.HallReversal.Collision
