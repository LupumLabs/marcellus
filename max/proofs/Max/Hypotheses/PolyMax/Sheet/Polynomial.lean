import Max.Hypotheses.PolyMax.Sheet.Weight
import Max.Hypotheses.PolyMax.Basic

/-! # One polynomial system for every assignment of signs

The high-power coordinates are the squared norm and the last two
spatial coordinates. The remaining spatial coordinate and the signed
distances satisfy monic quadratics. In the squared norm coordinate
every squared distance is affine. Assign these variables weights near
2, 2 and 1 respectively, breaking ties in the two quadratic reductions.
-/

namespace Max.Hypotheses.PolyMax.Sheet

open Electrostatics Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

open MvPolynomial

abbrev Coord (n : ℕ) := Fin 3 ⊕ Option (Fin n)
abbrev Poly (n : ℕ) := MvPolynomial (Coord n) ℝ

/-- The least integer strictly above (3n−1)/2. -/
def degree (n : ℕ) := (3*n + 1)/2

/-- Cost per sign assignment after summing over the sheets. -/
def budget (n : ℕ) := 2 * degree n ^ 3

private def cost (n : ℕ) : Coord n → ℕ :=
  Sum.elim (fun _ => 6*n) (Option.elim · (6*n+1) (fun _ => 3*n+1))

private def cap (n : ℕ) : Coord n → ℕ :=
  Sum.elim (fun _ => degree n) (fun _ => 2)

def loc (j : Fin 3) : Coord n := if j = 0 then .inr none else .inl j

def offset (p : Fin n → Space) (i : Fin n) (j : Fin 3) : Poly n :=
  X (loc j) + C (-(p i j))

def radial (p : Fin n → Space) (i : Fin n) : Poly n :=
  X (.inl 0) + ∑ j, (C (p i j ^ 2) + C (-2 * p i j) * X (loc j))

def first (n : ℕ) : Poly n :=
  X (.inl 0) + C (-1) * (X (.inl 1)^2 + X (.inl 2)^2)

def force (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin 3) : Poly n :=
  ∑ i, C (q i) * offset p i j * ∏ k ∈ univ.erase i, X (.inr (some k))^3

private def rhs (p : Fin n → Space) (q : Fin n → ℝ) (r : ℝ) : Coord n → Poly n :=
  Sum.elim (fun j => C (r⁻¹) * force p q j) (Option.elim · (first n) (radial p))

private theorem loc_le (n : ℕ) (j : Fin 3) :
    WeightLE (cost n) (X (loc j) : Poly n) (6*n+1) := by
  apply (WeightLE.variable_le _ _).mono
  unfold loc
  split
  · exact le_rfl
  exact Nat.le_succ _

private theorem affine_le (i : Fin n) :
    WeightLE (cost n) (radial p i) (6*n+1) := by
  refine ((WeightLE.variable_le (cost n) (.inl 0)).mono (show 6*n ≤ 6*n+1 by omega)).add ?_
  apply WeightLE.sum
  intro j _
  refine ((WeightLE.const _ _).mono (Nat.zero_le _)).add ?_
  simpa only [zero_add] using (WeightLE.const _ (-2 * p i j)).mul (loc_le n j)

private theorem first_le (n : ℕ) :
    WeightLE (cost n) (first n) (6*n*2) := by
  have sq (j : Fin 3) : WeightLE (cost n) ((X (.inl j) : Poly n)^2) (6*n*2) :=
    (WeightLE.variable_le _ _).pow _
  refine ((WeightLE.variable_le (cost n) (.inl 0)).mono
    (show 6*n ≤ 6*n*2 by omega)).add ?_
  simpa only [zero_add] using (WeightLE.const _ (-1:ℝ)).mul ((sq 1).add (sq 2))

private theorem force_le (j : Fin 3) :
    WeightLE (cost n) (force p q j) (6*n+1 + (3*n+1)*3*(n-1)) := by
  apply WeightLE.sum
  intro i _
  have off : WeightLE (cost n) (offset p i j) (6*n+1) :=
    (loc_le n j).add ((WeightLE.const _ _).mono (Nat.zero_le _))
  have pow : WeightLE (cost n) (∏ k ∈ univ.erase i, (X (.inr (some k)) : Poly n)^3)
      ((3*n+1)*3 * (univ.erase i).card) :=
    WeightLE.prod fun k _ => (WeightLE.variable_le (cost n) (.inr (some k))).pow 3
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at pow
  simpa only [zero_add] using ((WeightLE.const _ (q i)).mul off).mul pow

private theorem clearance (hn : 0 < n) :
    6*n+1 + (3*n+1)*3*(n-1) < degree n * (6*n) := by
  have h : 3*n ≤ 2*degree n := by unfold degree; omega
  obtain _|n := n
  · omega
  rw [Nat.succ_sub_one]
  nlinarith [Nat.mul_le_mul_left (3*(n+1)) h]

private theorem small (hn : 0 < n) (r : ℝ) (i : Coord n) :
    ∀ v ∈ (rhs p q r i).support, Finsupp.weight (cost n) v < cap n i * cost n i := by
  rcases i with j|(_|i)
  · have le := (WeightLE.const (cost n) r⁻¹).mul (force_le (p := p) (q := q) j)
    intro v hv
    have h := le v hv
    rw [zero_add] at h
    exact h.trans_lt (clearance hn)
  · intro v hv
    exact (first_le n v hv).trans_lt (show 6*n*2 < 2*(6*n+1) by omega)
  intro v hv
  exact (affine_le (p := p) i v hv).trans_lt (show 6*n+1 < 2*(3*n+1) by omega)

/-- This simultaneous bound needs no regularity of the perturbed roots. -/
theorem count {ι : Type*} [Fintype ι] (hn : 0 < n) {r : ℝ} (hr : r ≠ 0)
    {z : ι → Coord n → ℝ} (inj : Function.Injective z)
    (spatial : ∀ k j, eval (z k) (force p q j) = r * z k (.inl j) ^ degree n)
    (square : ∀ k, z k (.inr none)^2 = eval (z k) (first n))
    (distances : ∀ k i, z k (.inr (some i))^2 = eval (z k) (radial p i)) :
    Fintype.card ι ≤ 2^n * budget n := by
  have bound : ∏ i, cap n i = 2^n * budget n := by
    rw [Fintype.prod_sum_type]
    simp [cap,budget,pow_succ]
    ring
  rw [← bound]
  refine weighted_power_system_bound inj (small (p := p) (q := q) hn r) ?_
  rintro k (j|(_|i))
  · change z k (.inl j)^degree n = eval (z k) (C r⁻¹ * force p q j)
    rw [map_mul,eval_C,spatial,inv_mul_cancel_left₀ hr]
  · exact square k
  exact distances k i

end
end Max.Hypotheses.PolyMax.Sheet
