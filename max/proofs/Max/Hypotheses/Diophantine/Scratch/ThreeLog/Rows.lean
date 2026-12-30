import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Dense
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Full row rank of the rational interpolation table

Rows are the monomials X₁ⁱ X₂ʲ Yˡ with i+j < K and l < L. A column family need
only cover the three-set product, and may have additional or repeated columns.
The number of rows agrees with the library's structured jet count.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Rows

open MvPolynomial Module Filtration Triangle Interpolate PositiveGroup Dense
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

/-- Total additive degree and first additive exponent. -/
abbrev Power (K : ℕ) := Σ i : Fin K, Fin (i.val + 1)

/-- Multiplicative exponent followed by the two additive indices. -/
abbrev Row (K L : ℕ) := Fin L × Power K

variable {K L : ℕ} {s t u : Finset Site} {J : Type*} {w : J → Site}

def first (i : Power K) : ℕ := i.2

def second (i : Power K) : ℕ := i.1.val - i.2.val

def exponent (i : Power K) : Fin 2 →₀ ℕ := pair (first i) (second i)

theorem degree (i : Power K) : first i + second i = i.1.val :=
  Nat.add_sub_of_le (Nat.le_of_lt_succ i.2.isLt)

theorem exponent_inj : Function.Injective (exponent (K := K)) := by
  intro i j e
  have h₁ : first i = first j := by
    simpa only [exponent, pair_fst] using congrArg (fun m : Fin 2 →₀ ℕ => m 0) e
  have h₂ : second i = second j := by
    simpa only [exponent, pair_snd] using congrArg (fun m : Fin 2 →₀ ℕ => m 1) e
  have h : i.1 = j.1 := Fin.ext (by rw [← degree i, ← degree j, h₁, h₂])
  exact Sigma.ext h ((Fin.heq_ext_iff (by rw [h])).mpr h₁)

theorem power_count (K : ℕ) : 2 * Fintype.card (Power K) = K * (K + 1) := by
  cases K with
  | zero => simp [Power]
  | succ n =>
    have e := dimension n
    have h : finrank ℚ (Low n) = Nat.card (indices n) :=
      finrank_eq_nat_card_basis (basisRestrictSupport ℚ (indices n))
    rw [h, Nat.card_congr (enumerate n), Nat.card_eq_fintype_card] at e
    exact e

theorem count (K L : ℕ) : Fintype.card (Row K L) = jetRowCount K L := by
  rw [Fintype.card_prod, Fintype.card_fin]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [(jet_degree_spectrum_closed_forms K L).1, ← power_count]
  ring

/-- Plane coefficient polynomial at a fixed multiplicative exponent. -/
def polynomial (c : Row K L → ℚ) (l : Fin L) : Plane :=
  ∑ i : Power K, monomial (exponent i) (c (l, i))

theorem small (hK : 0 < K) (c : Row K L → ℚ) (l : Fin L) :
    (polynomial c l).totalDegree < K := by
  refine Nat.lt_of_le_of_lt ((totalDegree_finsetSum _ _).trans
    (Finset.sup_le (a := K - 1) fun i _ => ?_)) (by omega)
  refine (totalDegree_monomial_le _ _).trans ?_
  change ((exponent i).sum fun _ m => m) ≤ K - 1
  rw [degree_pair, exponent, pair_fst, pair_snd, degree]
  exact Nat.le_pred_of_lt i.1.isLt

theorem recover (c : Row K L → ℚ) (l : Fin L) (i : Power K) :
    coeff (exponent i) (polynomial c l) = c (l, i) := by
  simp [polynomial, coeff_sum, coeff_monomial, exponent_inj.eq_iff]

def entry (r : Row K L) (x : Site) : ℚ :=
  x.1.1 ^ first r.2 * x.1.2 ^ second r.2 * x.2 ^ r.1.val

def table (K L : ℕ) (w : J → Site) : Matrix (Row K L) J ℚ :=
  Matrix.of fun r j => entry r (w j)

theorem expand (c : Row K L → ℚ) (x : Site) :
    value (polynomial c) Fin.val x = ∑ r, c r * entry r x := by
  rw [value, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [polynomial, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [atPoint, eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [exponent, pair_fst, pair_snd, entry, mul_assoc]

/-- The column family contains the required product, in any order. -/
def Covers (w : J → Site) (s t u : Finset Site) : Prop :=
  ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ u, ∃ j, w j = combine a (combine b c)

theorem independent (h : Samples K L s t u) (hw : Covers w s t u) :
    LinearIndependent ℚ (table K L w).row := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc i
  have hz : polynomial c = 0 := by
    refine vector_zero h (small (Nat.zero_lt_of_lt i.2.1.isLt) c) ?_
    intro a ha b hb x hx
    obtain ⟨j, e⟩ := hw a ha b hb x hx
    rw [← e, expand]
    have g := congrFun hc j
    rw [Finset.sum_apply] at g
    exact g
  rw [← recover c i.1 i.2, hz, Pi.zero_apply, coeff_zero]

theorem rank [Fintype J] (h : Samples K L s t u) (hw : Covers w s t u) :
    (table K L w).rank = jetRowCount K L :=
  (independent h hw).rank_matrix.trans (count K L)

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Rows
