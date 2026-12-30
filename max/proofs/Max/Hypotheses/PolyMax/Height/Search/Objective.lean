import Max.Hypotheses.PolyMax.Height.Term.Bound
import Max.Hypotheses.PolyMax.Height.Radius

/-! # A compact sum of squares

Rescale a bounded zero to half the unit cube. One slack coordinate
per variable puts each pair on a circle of radius one half. The
objective is at least one on the boundary of the full cube.
-/

namespace Max.Hypotheses.PolyMax.Height.Search

open MvPolynomial

set_option autoImplicit false

variable {σ : Type} [Fintype σ] {R : Type} [CommRing R]

def scale (p : Term σ) : ℕ :=
  2 * zeroRadius (Fintype.card σ) p.degree (Nat.clog 2 (p.bound 1))

def penalty (x : σ ⊕ σ → R) (i : σ) : R :=
  (4 * (x (.inl i) ^ 2 + x (.inr i) ^ 2) - 1) ^ 2

def objective (p : Term σ) (x : σ ⊕ σ → R) : R :=
  (p.eval (fun i => (scale p : R) * x (.inl i))) ^ 2 + ∑ i, penalty x i

def degree (p : Term σ) : ℕ := max (2 * p.degree) 4

def bits (p : Term σ) : ℕ :=
  Nat.clog 2 (p.bound (scale p) ^ 2 + Fintype.card σ * 81)

noncomputable def form (p : Term σ) : Poly (σ ⊕ σ) := objective p X

omit [Fintype σ] in
private theorem penalty_degree (i : σ) :
    (penalty (X : σ ⊕ σ → Poly (σ ⊕ σ)) i).totalDegree ≤ 4 := by
  refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (show _ ≤ 2 from ?_))
  refine (totalDegree_sub ..).trans (max_le ?_ (by simp))
  refine (totalDegree_mul ..).trans ?_
  rw [show (4 : Poly (σ ⊕ σ)) = C (4 : ℤ) by simp,totalDegree_C,zero_add]
  exact (totalDegree_add ..).trans (max_le ((totalDegree_pow ..).trans (by simp))
    ((totalDegree_pow ..).trans (by simp)))

omit [Fintype σ] in
private theorem penalty_weight (i : σ) :
    weight (penalty (X : σ ⊕ σ → Poly (σ ⊕ σ)) i) ≤ 81 := by
  refine (weight_pow_le ..).trans (Nat.pow_le_pow_left (m := 9) ?_ _)
  refine (weight_sub_le ..).trans ?_
  rw [weight_one,show (4 : Poly (σ ⊕ σ)) = C (4 : ℤ) by simp]
  refine Nat.add_le_add ((weight_mul_le ..).trans ?_) le_rfl
  rw [weight_C]
  have small (j : σ ⊕ σ) : weight ((X j : Poly _) ^ 2) ≤ 1 :=
    (weight_pow_le ..).trans (by simp)
  exact Nat.mul_le_mul_left 4 ((weight_add_le ..).trans (Nat.add_le_add (small _) (small _)))

theorem form_degree (p : Term σ) : (form p).totalDegree ≤ degree p := by
  refine (totalDegree_add ..).trans (max_le_max ?_ (totalDegree_finsetSum_le
    fun i _ => penalty_degree i))
  refine (totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 (p.degree_eval fun i => ?_))
  rw [← map_natCast (C : ℤ →+* Poly (σ ⊕ σ))]
  exact (totalDegree_mul ..).trans (by rw [totalDegree_C,totalDegree_X])

theorem form_size (p : Term σ) : weight (form p) ≤ 2 ^ bits p := by
  refine le_trans ?_ (Nat.le_pow_clog (b := 2) (by decide) _)
  refine (weight_add_le ..).trans (Nat.add_le_add ?_ ?_)
  · refine (weight_pow_le ..).trans (Nat.pow_le_pow_left (p.weight_eval fun i => ?_) _)
    rw [← map_natCast (C : ℤ →+* Poly (σ ⊕ σ))]
    exact (weight_mul_le ..).trans (by rw [weight_C,weight_X,mul_one,Int.natAbs_natCast])
  refine (weight_sum_le ..).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => penalty_weight i)

theorem value_form (p : Term σ) (x : σ ⊕ σ → ℝ) : value (form p) x = objective p x := by
  simp [form,objective,penalty,Term.value_eval,value_eq_aeval (σ := σ ⊕ σ) (4 : Poly _),
    value_eq_aeval (σ := σ ⊕ σ) (scale p : Poly _)]

theorem cast_objective (p : Term σ) (x : σ ⊕ σ → ℚ) :
    ((objective p x : ℚ) : ℝ) = objective p (fun i => (x i : ℝ)) := by
  simp [objective,penalty,Term.cast_eval]

end Max.Hypotheses.PolyMax.Height.Search
