import Navier.FreeSurfaceResponseCurl.Stretching.CellPolynomial
import Navier.Semantics.BernsteinSubdivision

/-! Exact Bernstein controls and sign classification for the degree-six
stretching time polynomial. Strict signs apply on the open interval,
including when the polynomial vanishes at an endpoint. -/

namespace Navier.FreeSurfaceResponseCurl.Stretching.CellSigns

open Navier.Semantics
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

def controls (a : Fin 7 → ℚ) (k : Fin 7) : ℚ :=
  ∑ i : Fin 7, a i * (k.val.choose i.val : ℚ) / (6 : ℕ).choose i.val

noncomputable def powerValue (a : Fin 7 → ℚ) (theta : ℝ) : ℝ :=
  ∑ i : Fin 7, (a i : ℝ) * theta ^ i.val

noncomputable def bernsteinValue (b : Fin 7 → ℚ) (theta : ℝ) : ℝ :=
  ∑ k : Fin 7, (b k : ℝ) * BernsteinEnclosure.weight 6 k.val theta

theorem timeValue_eq_powerValue (p : Polynomial ℚ) (hp : p.natDegree ≤ 6) (theta : ℝ) :
    CellPolynomial.timeValue p theta = powerValue (fun k => p.coeff k.val) theta := by
  have degree : (p.map (algebraMap ℚ ℝ)).natDegree < 7 :=
    Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_of_le hp)
  change p.eval₂ (algebraMap ℚ ℝ) theta = _
  rw [Polynomial.eval₂_eq_eval_map, Polynomial.eval_eq_sum_range' degree, ← Fin.sum_univ_eq_sum_range]
  simp [powerValue, Polynomial.coeff_map]

theorem controls_value (a : Fin 7 → ℚ) (theta : ℝ) :
    bernsteinValue (controls a) theta = powerValue a theta := by
  have cast (k : Fin 7) : (controls a k : ℝ) =
      BernsteinEnclosure.controls (fun i : Fin 7 => (a i : ℝ)) k := by
    simp only [controls, BernsteinEnclosure.controls, Rat.cast_sum, Rat.cast_div, Rat.cast_mul,
      Rat.cast_natCast, mul_div_assoc]
  simpa only [bernsteinValue, powerValue, cast] using
    (BernsteinEnclosure.controls_value (fun i : Fin 7 => (a i : ℝ)) theta)

theorem bernsteinValue_continuous (b : Fin 7 → ℚ) : Continuous (bernsteinValue b) :=
  continuous_finsetSum _ fun i _ =>
    (Polynomial.continuous (bernsteinPolynomial ℝ 6 i.val)).const_mul _

private def padded (b : Fin 7 → ℚ) (k : ℕ) : ℚ :=
  if h : k < 7 then b ⟨k, h⟩ else 0

private def midpointRows : ℕ → (ℕ → ℚ) → ℕ → ℚ
  | 0, a => a
  | count + 1, a => midpointRows count (fun i => (a i + a (i + 1)) / 2)

/-- Controls for the lower half of the current interval. -/
def first (b : Fin 7 → ℚ) (k : Fin 7) : ℚ :=
  midpointRows k.val (padded b) 0

/-- Controls for the upper half of the current interval. -/
def second (b : Fin 7 → ℚ) (k : Fin 7) : ℚ :=
  midpointRows (6 - k.val) (padded b) k.val

private theorem padded_cast (b : Fin 7 → ℚ) (i : ℕ) :
    (padded b i : ℝ) = PascalConversion.padded (fun k : Fin 7 => (b k : ℝ)) i := by
  by_cases h : i < 7 <;> simp [padded, PascalConversion.padded, h]

private theorem midpointRows_cast (count : ℕ) (a : ℕ → ℚ) (i : ℕ) :
    (midpointRows count a i : ℝ) =
      CasteljauSubdivision.rows (1 / 2) count (fun k => (a k : ℝ)) i := by
  induction count generalizing a with
  | zero => rfl
  | succ count ih =>
    rw [midpointRows, ih, CasteljauSubdivision.rows]
    congr 1
    funext k
    simp [CasteljauSubdivision.blend]
    ring

private theorem first_cast (b : Fin 7 → ℚ) (k : Fin 7) :
    (first b k : ℝ) = BernsteinSubdivision.first (fun i : Fin 7 => (b i : ℝ)) k := by
  rw [first, midpointRows_cast, BernsteinSubdivision.first, CasteljauSubdivision.triangle_value]
  · simp only [padded_cast]
  · simpa using Nat.le_of_lt_succ k.isLt

private theorem second_cast (b : Fin 7 → ℚ) (k : Fin 7) :
    (second b k : ℝ) = BernsteinSubdivision.second (fun i : Fin 7 => (b i : ℝ)) k := by
  rw [second, midpointRows_cast, BernsteinSubdivision.second, CasteljauSubdivision.triangle_value]
  · simp only [padded_cast]
  · have := k.isLt
    omega

theorem first_value (b : Fin 7 → ℚ) (theta : ℝ) :
    bernsteinValue (first b) theta = bernsteinValue b (theta / 2) := by
  simpa only [bernsteinValue, first_cast] using
    (BernsteinSubdivision.first_value (fun k : Fin 7 => (b k : ℝ)) theta)

theorem second_value (b : Fin 7 → ℚ) (theta : ℝ) :
    bernsteinValue (second b) theta = bernsteinValue b ((1 + theta) / 2) := by
  simpa only [bernsteinValue, second_cast] using
    (BernsteinSubdivision.second_value (fun k : Fin 7 => (b k : ℝ)) theta)

inductive Sign
  | zero
  | positive
  | negative
  deriving DecidableEq

/-- A certified sign applies throughout the open interval. -/
def interiorSign (b : Fin 7 → ℚ) : Option Sign :=
  if ∀ k, b k = 0 then some .zero
  else if (∀ k, 0 ≤ b k) ∧ (∃ k, 0 < b k) then some .positive
  else if (∀ k, b k ≤ 0) ∧ (∃ k, b k < 0) then some .negative
  else none

private def compareSigns : Option Sign → Option Sign → Option Bool
  | some .zero, _ | _, some .zero => some false
  | some .positive, some .positive | some .negative, some .negative => some false
  | some .positive, some .negative | some .negative, some .positive => some true
  | _, _ => none

/-- A true classification certifies opposite strict signs and a false
classification excludes them. An empty classification is inconclusive. -/
def classify (a b : Fin 7 → ℚ) : Option Bool :=
  compareSigns (interiorSign a) (interiorSign b)

private theorem weight_pos (k : Fin 7) {theta : ℝ} (h : theta ∈ Set.Ioo (0 : ℝ) 1) :
    0 < BernsteinEnclosure.weight 6 k.val theta := by
  have binomial : (0 : ℝ) < ((6 : ℕ).choose k.val : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
  have left : 0 < theta := h.1
  have right : 0 < 1 - theta := sub_pos.mpr h.2
  rw [BernsteinEnclosure.weight_formula]
  positivity

private def signAgrees : Option Sign → ℝ → Prop
  | some .zero, x => x = 0
  | some .positive, x => 0 < x
  | some .negative, x => x < 0
  | none, _ => True

private theorem interiorSign_sound (b : Fin 7 → ℚ) {theta : ℝ} (h : theta ∈ Set.Ioo (0 : ℝ) 1) :
    signAgrees (interiorSign b) (bernsteinValue b theta) := by
  unfold interiorSign
  split
  · rename_i zero
    simp [signAgrees, bernsteinValue, zero]
  · split
    · rename_i positive
      rcases positive with ⟨nonneg, k, positive⟩
      apply Finset.sum_pos' (fun j _ =>
        mul_nonneg (by exact_mod_cast nonneg j) (weight_pos j h).le)
      exact ⟨k, Finset.mem_univ k, mul_pos (by exact_mod_cast positive) (weight_pos k h)⟩
    · split
      · rename_i negative
        rcases negative with ⟨nonpos, k, negative⟩
        apply Finset.sum_neg' (fun j _ =>
          mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast nonpos j) (weight_pos j h).le)
        exact ⟨k, Finset.mem_univ k, mul_neg_of_neg_of_pos (by exact_mod_cast negative) (weight_pos k h)⟩
      · trivial

theorem classify_sound (a b : Fin 7 → ℚ) {result : Bool} {theta : ℝ}
    (h : theta ∈ Set.Ioo (0 : ℝ) 1) (classified : classify a b = some result) :
    (bernsteinValue a theta * bernsteinValue b theta < 0) ↔ result = true := by
  have left := interiorSign_sound a h
  have right := interiorSign_sound b h
  unfold classify at classified
  generalize interiorSign a = sa at left classified
  generalize interiorSign b = sb at right classified
  rcases sa with _ | (_ | _ | _) <;> rcases sb with _ | (_ | _ | _) <;> cases result <;>
    simp [compareSigns, signAgrees] at classified left right ⊢
  all_goals first
    | exact mul_nonneg left.le right.le
    | exact mul_nonneg_of_nonpos_of_nonpos left.le right.le
    | exact mul_neg_of_pos_of_neg left right
    | exact mul_neg_of_neg_of_pos left right
    | simp [left, right]

end Navier.FreeSurfaceResponseCurl.Stretching.CellSigns
