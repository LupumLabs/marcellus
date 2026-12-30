import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Fractional exact cover or an integer obstruction

Separate the constant vector from the convex hull of the incidence
vectors normalized to constant mass. Rounding *up* keeps every local
inequality valid while losing less than one unit per vertex globally.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Finset Set
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Every index is covered with total weight exactly one. -/
def FractionalCover (P : Finset ι → Prop) : Prop :=
  ∃ (s : Finset {A // P A}) (w : {A // P A} → ℝ), (∀ A ∈ s, 0 ≤ w A) ∧
    ∀ i : ι, ∑ A ∈ s, (if i ∈ A.val then w A else 0) = 1

variable {P : Finset ι → Prop}

private theorem round_up {c : ι → ℝ} (localSum : ∀ A, P A → 0 ≤ ∑ i ∈ A, c i)
    (total : ∑ i, c i < 0) :
    ∃ α β : ι → ℕ, (∀ A, P A → ∑ i ∈ A, β i ≤ ∑ i ∈ A, α i) ∧
      ∑ i, α i < ∑ i, β i := by
  let t := ((Fintype.card ι : ℝ) + 1) / (-(∑ i, c i))
  have pos : 0 < t := div_pos (by positivity) (neg_pos.mpr total)
  let z (i) : ℤ := ⌈t * c i⌉
  have small (A) (hA : P A) : 0 ≤ ∑ i ∈ A, z i := by
    have le : 0 ≤ ∑ i ∈ A, (z i : ℝ) := by
      apply (mul_nonneg pos.le (localSum A hA)).trans
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Int.le_ceil _
    exact_mod_cast le
  have big : ∑ i, z i < 0 := by
    have le : ∑ i, (z i : ℝ) ≤ ∑ i, (t * c i + 1) :=
      Finset.sum_le_sum fun i _ => (Int.ceil_lt_add_one _).le
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_one] at le
    have eq : t * -(∑ i, c i) = (Fintype.card ι : ℝ) + 1 :=
      div_mul_cancel₀ _ (neg_ne_zero.mpr total.ne)
    have lt : ∑ i, (z i : ℝ) < 0 := by linarith
    exact_mod_cast lt
  let α (i) := (z i).toNat
  let β (i) := (-z i).toNat
  have sum (A : Finset ι) :
      (∑ i ∈ A, z i) = (∑ i ∈ A, α i : ℕ) - ((∑ i ∈ A, β i : ℕ) : ℤ) := by
    rw [Nat.cast_sum,Nat.cast_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold α β; omega
  refine ⟨α,β,fun A hA => ?_,?_⟩
  · have h := small A hA
    rw [sum] at h
    omega
  rw [sum] at big
  omega

private def incidence (A : Finset ι) : ι → ℝ :=
  ((Fintype.card ι : ℝ) / A.card) • ∑ i ∈ A, Pi.single i (1 : ℝ)

private theorem from_hull (mem : (1 : ι → ℝ) ∈
    convexHull ℝ (Set.range fun A : {A // P A} => incidence A.val)) :
    FractionalCover P := by
  rw [convexHull_range_eq_exists_affineCombination] at mem
  obtain ⟨s,w,hw,total,eq⟩ := mem
  rw [Finset.affineCombination_eq_linear_combination _ _ _ total] at eq
  refine ⟨s,fun A => w A * ((Fintype.card ι : ℝ) / A.val.card),
    fun A hA => mul_nonneg (hw A hA) (by positivity),fun i => ?_⟩
  simpa [incidence,Finset.sum_apply,Pi.single_apply,← Finset.sum_filter] using congrFun eq i

/-- Purely finite incidence alternative, with no geometric assumptions. -/
theorem FractionalCover.of_no_deficit [Nonempty ι]
    (ne : ∀ A, P A → A.Nonempty)
    (no : ∀ α β : ι → ℕ, (∀ A, P A → ∑ i ∈ A, β i ≤ ∑ i ∈ A, α i) →
      ∑ i, α i < ∑ i, β i → False) : FractionalCover P := by
  apply from_hull
  by_contra out
  obtain ⟨f,b,low,high⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) ((Set.finite_range _).isCompact_convexHull ℝ).isClosed out
  let n : ℝ := Fintype.card ι
  let c (i : ι) := b - n * f (Pi.single i (1 : ℝ))
  have small (A) (hA : P A) : 0 ≤ ∑ i ∈ A, c i := by
    have pos : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (ne A hA)
    have h := low _ (subset_convexHull ℝ _ (Set.mem_range_self (⟨A,hA⟩ : {A // P A})))
    change f (incidence A) < b at h
    rw [incidence,map_smul,map_sum,smul_eq_mul,div_mul_eq_mul_div,
      div_lt_iff₀ pos] at h
    unfold c n
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_comm _ b]
    exact sub_nonneg.mpr h.le
  have big : ∑ i, c i < 0 := by
    have one : ∑ i : ι, Pi.single i (1 : ℝ) = (1 : ι → ℝ) := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply]
    unfold c n
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
      Finset.card_univ,← map_sum,one,sub_neg]
    exact mul_lt_mul_of_pos_left high (by exact_mod_cast Fintype.card_pos)
  obtain ⟨α,β,dom,lt⟩ := round_up small big
  exact no α β dom lt

end
end Max.Hypotheses.PolyMax.MarkedSite
