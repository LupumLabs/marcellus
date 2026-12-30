import Max.Hypotheses.PolyMax.Annulus.Survival.Blocks

/-! # Stability and separation at a winning set of sign groups -/

namespace Max.Hypotheses.PolyMax.Annulus.Survival.Blocks

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Selection
open scoped Classical

variable {n m k B : ℕ} {g : Blocks n m k} {v : Fin n → ℝ} {r : Fin n → ℂ}

theorem value_nonneg (g : Blocks n m k) (B : ℕ) (v : Fin n → ℝ) (r : Fin n → ℂ) :
    0 ≤ g.value B v r :=
  (le_max_left ..).trans (envelope.base ..)

private theorem score_le (g : Blocks n m k) (v : Fin n → ℝ) (B : ℕ) (s : Finset (Fin m)) :
    g.score B v s ≤ g.peak v + B + 5 := by
  unfold score
  linarith only [gain_le g.count (fraction_pos B) (fraction_le B) (g.nonneg v) s]

theorem value_le (g : Blocks n m k) (r : Fin n → ℂ) (small : g.largest v ≤ B) :
    g.value B v r ≤ 2*(B:ℝ)+5 := by
  refine envelope.le (max_le (by positivity) ?_) (fun s _ => ?_)
  · linarith
  exact (g.score_le v B s).trans (by linarith [g.peak_le v])

theorem Valid.strict (ok : g.Valid B v r) {s : Finset (Fin m)}
    (allow : g.eligible v r s) (better : g.baseline B v < g.score B v s)
    (win : g.value B v r = g.score B v s) :
    ∀ i ∈ s, g.deficit v i < 8 ∧ Signs.Pass g.width g.index r i := by
  have close : g.largest v ≤ g.peak v + (2*B+6:ℕ) := by
    have high := (le_max_right _ _).trans_lt better
    push_cast
    linarith only [high,g.score_le v B s]
  obtain ⟨few,away⟩ := ok close
  intro i hi
  have bound := (allow i hi).1
  refine ⟨bound.lt_of_ne ?_,fun j => ((allow i hi).2 j).lt_of_ne (away i bound j).symm⟩
  intro eq
  have improves := few.drop g.count (fraction_pos B) (fun j hj => (allow j hj).1) hi eq
  have keep : g.eligible v r (s.erase i) := fun j hj => allow j (mem_of_mem_erase hj)
  have le : g.score B v (s.erase i) ≤ g.value B v r := envelope.candidate _ _ keep
  rw [win] at le
  exact improves.not_ge (le_of_add_le_add_left le)

/-- A positive value on the bounded region forces a positive fraction
of the groups to pass the strict sign test. -/
theorem Valid.many (ok : g.Valid B v r) (small : g.largest v ≤ B)
    (positive : 0 < g.value B v r) :
    fraction B * m ≤ ((univ.filter fun i => Signs.Pass g.width g.index r i).card : ℝ) := by
  have eq : g.baseline B v = 0 := max_eq_left (sub_nonpos.mpr small)
  obtain ⟨s,allow,win⟩ := envelope.winner (eq.trans_lt positive)
  have passes := ok.strict allow (eq.trans_lt (positive.trans_eq win)) win
  have sub : s ⊆ univ.filter fun i => Signs.Pass g.width g.index r i :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,(passes i hi).2⟩
  refine le_trans ?_ (Nat.cast_le.mpr (Finset.card_le_card sub))
  by_contra! lt
  have gain := Selection.few g.count (fraction_pos B) (g.nonneg v) lt.le
  rw [fraction,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.log_exp] at gain
  have high : 0 < g.score B v s := positive.trans_eq win
  unfold score fraction at high
  linarith [g.peak_le v]

/-- The region outside the controlled range is handled by the baseline. -/
theorem Valid.physical (ok : g.Valid B v r) (low : -(B:ℝ) ≤ g.peak v)
    (pass : ∀ i, Signs.Pass g.width g.index r i) :
    1 ≤ g.value B v r := by
  by_cases close : g.largest v ≤ g.peak v + (2*B+6:ℕ)
  · obtain ⟨s,hs,large⟩ := (ok close).1.large g.count (fraction_pos B) (fraction_le B)
    have allow : g.eligible v r s := fun i hi =>
      ⟨(hs i hi).trans (by norm_num),fun j => (pass i j).le⟩
    refine le_trans ?_ (envelope.candidate (g.baseline B v) (g.score B v) allow)
    unfold score
    linarith
  refine le_trans ?_ (envelope.base ..)
  refine le_trans ?_ (le_max_right ..)
  push_cast at close
  linarith

end
end Max.Hypotheses.PolyMax.Annulus.Survival.Blocks
