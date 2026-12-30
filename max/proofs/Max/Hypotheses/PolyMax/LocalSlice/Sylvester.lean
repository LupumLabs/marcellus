import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Low-degree normal forms for a pair of binary leading forms

Represent a binary form of degree `d` by its dehomogenization of degree at
most `d`. For two forms of degree `k` without a common projective zero, the
Sylvester map on pairs of multipliers of degree at most `i < k` is injective.
The complement has dimension `k - i - 1`, which pairs with the `i + 1`
monomials of degree `i` to give exactly `k` tests for each row.
-/

namespace Max.Hypotheses.PolyMax.LocalSlice

open Polynomial Module

set_option autoImplicit false
noncomputable section

/-- The univariate conditions exclude a common root at any finite point and
at infinity. -/
structure LeadingPair (k : ℕ) (A B : ℂ[X]) : Prop where
  pos : 0 < k
  left : A.natDegree ≤ k
  right : B.natDegree ≤ k
  full : A.natDegree = k ∨ B.natDegree = k
  coprime : IsCoprime A B

/-- Binary forms of degree `d` viewed in an affine chart. -/
abbrev Row (d : ℕ) := degreeLT ℂ (d + 1)

theorem dim_row (d : ℕ) : finrank ℂ (Row d) = d + 1 := by
  simpa [finrank_pi] using (degreeLTEquiv ℂ (d + 1)).finrank_eq

theorem mem_row {d : ℕ} {f : ℂ[X]} : f ∈ Row d ↔ f.natDegree ≤ d := by
  rw [mem_degreeLT]
  by_cases nz : f = 0
  · simp [nz]
  rw [← natDegree_lt_iff_degree_lt nz, Nat.lt_succ_iff]

namespace LeadingPair

variable {k : ℕ} {A B : ℂ[X]}

/-- The truncated Sylvester map. -/
def sylvester (h : LeadingPair k A B) (i : ℕ) :
    Row i × Row i →ₗ[ℂ] Row (k + i) where
  toFun r := ⟨A * r.1.val + B * r.2.val, mem_row.mpr <| (natDegree_add_le _ _).trans
    (max_le (natDegree_mul_le.trans (Nat.add_le_add h.left (mem_row.mp r.1.property)))
      (natDegree_mul_le.trans (Nat.add_le_add h.right (mem_row.mp r.2.property))))⟩
  map_add' := by intros; ext1; simp [mul_add]; ring
  map_smul' := by intros; ext1; simp [smul_add]

private theorem relation {i : ℕ} (hi : i < k) (hc : IsCoprime A B)
    (full : A.natDegree = k) {p q : Row i} (eq : A * p.val + B * q.val = 0) :
    p = 0 ∧ q = 0 := by
  have hq : q.val = 0 := by
    have dvd : A ∣ q.val :=
      hc.dvd_of_dvd_mul_left (show A ∣ B * q.val from ⟨-p.val, by
        rw [mul_neg, ← eq_neg_of_add_eq_zero_left (show B * q.val + A * p.val = 0 by
          rwa [add_comm])]⟩)
    by_contra nz
    exact (not_le.mpr hi) (full ▸ (natDegree_le_of_dvd dvd nz).trans (mem_row.mp q.property))
  have na : A ≠ 0 := by rintro rfl; simp at full; omega
  rw [hq, mul_zero, add_zero] at eq
  exact ⟨Subtype.ext ((mul_eq_zero.mp eq).resolve_left na), Subtype.ext hq⟩

theorem injective (h : LeadingPair k A B) {i : ℕ} (hi : i < k) :
    Function.Injective (h.sylvester i) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨p, q⟩ eq
  have he : A * p.val + B * q.val = 0 := congrArg Subtype.val eq
  rcases h.full with ha | hb
  · obtain ⟨rfl, rfl⟩ := relation hi h.coprime ha he
    rfl
  · rw [add_comm] at he
    obtain ⟨rfl, rfl⟩ := relation hi h.coprime.symm hb he
    rfl

theorem complement (h : LeadingPair k A B) (i : Fin k) :
    ∃ W : Submodule ℂ (Row (k + i.val)), i.val + 1 + finrank ℂ W = k ∧
      ∀ f : Row (k + i.val), ∃ p q : Row i.val, ∃ c : W,
        f.val = A * p.val + B * q.val + c.val.val := by
  obtain ⟨W, hw⟩ := (h.sylvester i.val).range.exists_isCompl
  refine ⟨W, ?_, fun f => ?_⟩
  · have rank := Submodule.finrank_add_eq_of_isCompl hw
    rw [LinearMap.finrank_range_of_inj (h.injective i.isLt), finrank_prod, dim_row, dim_row] at rank
    omega
  · have mem : f ∈ (h.sylvester i.val).range ⊔ W := by rw [hw.sup_eq_top]; trivial
    obtain ⟨_, ⟨⟨p, q⟩, rfl⟩, c, hc, eq⟩ := Submodule.mem_sup.mp mem
    exact ⟨p, q, ⟨c, hc⟩, congrArg Subtype.val eq.symm⟩

end LeadingPair
end
end Max.Hypotheses.PolyMax.LocalSlice
