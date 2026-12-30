import Max.Hypotheses.PolyMax.Scratch.SignSpread.Rate

/-! # An exact obstruction on a single array of integer sites

Failure of subexponential growth forces arbitrarily large maximizing
arrays with another signing that is still exponentially populous. A
positive fraction of the unused labels each cost a positive fraction of
that population if reversed on their own. Each population is an actual
regular equilibrium count in three dimensions.

This is an equivalence. Finding an obstruction at a single small n does
not disprove a uniform subexponential bound.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Obstruction

open Electrostatics Challenge Chamber Filter Cube Loss Physical Rate

set_option autoImplicit false
noncomputable section

variable {n d k : ℕ} {a : Fin n → ℤ} {b : Fin n → Fin 3 → ℤ}

def population (a : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ) :=
  Physical.count (latticeSite ∘ b) (fun i => (a i : ℝ))

theorem upper (h : Instance a b) (s : Vertex n) : population a b s ≤ maxCount n := by
  have g := h.regular (mask s)
  have le := isolated_le_maxCount g.injective g.active
  rw [← (isolated_equilibria_finite _ _).1.cast_ncard_eq,ENat.coe_le_coe] at le
  exact le

theorem total (hn : 0 < n) (h : Instance a b) :
    ∑ s, population a b s ≤ 2^n * (2*n^3) :=
  Physical.mean h.regular.good.injective (h.regular.good.active ⟨0,hn⟩)

/-- The single-array obstruction at threshold 2^k. All cardinality losses
are relative to the same vertex s, one reversal at a time. -/
def Fragile (n k : ℕ) : Prop :=
  ∃ (a : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ), Instance a b ∧
    ∃ s, s.card < n-k ∧ 2^k < population a b s ∧ k < 2 * (costly (population a b) s k).card

theorem necessary (hn : 0 < n) (hk : 0 < k)
    (high : 2^k * (2*n^3+n*2^k) < maxCount n) : Fragile n k := by
  obtain ⟨a,b,h⟩ := record hn
  exact ⟨a,b,h,destructive (total hn h) hk (high.trans_eq h.initial.symm)⟩

theorem sufficient (h : Fragile n k) : 2^k < maxCount n := by
  obtain ⟨_,_,inst,s,_,high,_⟩ := h
  exact high.trans_le (upper inst s)

/-- The open direction is to bound the number of simultaneously costly
single flips on populous vertices of the integer representative. -/
def Exclusion : Prop :=
  ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, ¬Fragile n (allowance n d)

theorem subexp_iff : Subexp ↔ Exclusion := by
  constructor
  · intro h d hd
    filter_upwards [h (4*d) (by omega)] with n upper
    exact fun bad => upper.not_gt (sufficient bad)
  intro h d hd
  filter_upwards [h d hd,cost hd,eventually_ge_atTop 1] with n good fee hn
  exact le_of_not_gt fun high => good (necessary hn fee.1 (fee.2.trans_lt high))

/-- Transfer directly to the physical isolated locus. Singular isolated
equilibria on arbitrary signed input are included in this statement. -/
theorem global_iff : Exclusion ↔ ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop,
    ∀ (p : Fin n → Space) (q : Fin n → ℝ), Function.Injective p → (∀ i, q i ≠ 0) →
      (isolatedLocus p q).encard ≤ ((2^(n/d) : ℕ) : ℕ∞) := by
  rw [← subexp_iff]
  constructor
  · intro h d hd
    filter_upwards [h d hd] with n bound p q hp hq
    exact (isolated_le_maxCount hp hq).trans (ENat.coe_le_coe.mpr bound)
  intro h d hd
  filter_upwards [h d hd,eventually_ge_atTop 1] with n test hn
  obtain ⟨p,q,hp,hq,le⟩ := attained hn
  have bound := test p q hp hq
  rw [← (isolated_equilibria_finite p q).1.cast_ncard_eq,ENat.coe_le_coe] at bound
  exact le.trans bound

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Obstruction
