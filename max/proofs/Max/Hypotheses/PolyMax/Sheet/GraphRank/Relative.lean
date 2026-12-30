import Max.Hypotheses.PolyMax.Sheet.GraphRank.Rank
import Max.Hypotheses.PolyMax.Sheet.Relative.Basic

/-! # Evaluation rank on the signed distance cover

No field equations are used. A common denominator is the product of
the non-anchor squared distances. Different sample points may even
use different signings. The statement includes the unsoftened graph
away from the poles.
-/

namespace Max.Hypotheses.PolyMax.Sheet.GraphRank

open Bidegree

set_option autoImplicit false
noncomputable section

variable {J ι : Type} {n d : ℕ} {u : ι → J → ℝ} {x : J → Space}
    {p : Fin n → Space} {j : Fin n} {t : ℝ}

private theorem distance (coord : ∀ i, (fun k => x k i) ∈ (linear u)^d)
    (y : Space) (t : ℝ) :
    (fun k => dist (x k) y ^ 2 + t ^ 2) ∈ (linear u)^(2*d) := by
  let f (i : Fin 3) : J → ℝ := fun k => x k i - y i
  have mem (i) : f i ∈ (linear u)^d :=
    Submodule.sub_mem _ (coord i) (constant_mem (linear_one _) _ _)
  have sq (i) : f i ^ 2 ∈ (linear u)^(2*d) := by
    rw [pow_two,two_mul]
    exact times (mem i) (mem i)
  have eq : (fun k => dist (x k) y ^ 2 + t ^ 2) =
      (∑ i, f i ^ 2) + fun _ => t^2 := by
    funext k
    simp [EuclideanSpace.dist_sq_eq,Real.dist_eq,Finset.sum_apply,f]
  rw [eq]
  exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => sq i)
    (constant_mem (linear_one _) _ _)

/-- The signed ratio equation at any pole-free lift, including t = 0. -/
theorem ratio (p : Fin n → Space) (j : Fin n) (t : ℝ)
    (s : Signs n) (x : Space) (pos : ∀ i, 0 < Soft.square p t x i)
    (i : Relative.Ratio j) :
    Soft.square p t x i.val * (Relative.lift p j t s x).2 i ^ 2 = Soft.square p t x j := by
  have one : polarity (s i.val) ^ 2 = 1 := by cases e : s i.val <;> simp [polarity]
  change _ * (polarity (s i.val) * Real.sqrt (Soft.square p t x j) /
    Real.sqrt (Soft.square p t x i.val)) ^ 2 = _
  rw [div_pow,mul_pow,one,one_mul,Real.sq_sqrt (pos _).le,Real.sq_sqrt (pos _).le,
    mul_div_cancel₀ _ (pos _).ne']

private theorem card (j : Fin n) : Fintype.card (Relative.Ratio j) = n-1 := by
  rw [Fintype.card_subtype_compl (fun i => i = j),Fintype.card_subtype_eq,Fintype.card_fin]

variable [Fintype ι] [Fintype J]

/-- A rank bound on arbitrary polynomially parametrized samples. -/
theorem lifted (j : Fin n) (s : J → Signs n)
    (safe : ∀ k i, 0 < Soft.square p t (x k) i)
    (coord : ∀ i, (fun k => x k i) ∈ (linear u)^d) (a h : ℕ) :
    rank (fun k => Relative.lift p j t (s k) (x k)) a h ≤
      (2*d*a + 2*d*(n-1)*(h/2) + 1)^Fintype.card ι * Truncated.partialSum (n-1) h := by
  let D (i : Fin n) (k : J) := Soft.square p t (x k) i
  let R (i : Relative.Ratio j) := D i.val
  let Q := ∏ i, R i
  let z (k : J) := Relative.lift p j t (s k) (x k)
  have mem (i) : D i ∈ (linear u)^(2*d) := distance coord _ _
  have all (i) : R i ∈ (linear u)^(2*d) := mem _
  have live (k : J) : Q k ≠ 0 := by
    dsimp only [Q]
    rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (safe k i.val).ne'
  have first (i : Relative.Spatial) : eval z (left i) ∈ (linear u)^(2*d) := by
    cases i with
    | none =>
      change (fun k => ‖x k‖ ^ 2) ∈ _
      simpa using distance coord 0 0
    | some i =>
      exact grow (linear_one _) (show d ≤ 2*d by omega) (coord i)
  have second (i : Relative.Ratio j) : Q * eval z (right i)^2 ∈
      (linear u)^(2*d*Finset.univ.card (α := Relative.Ratio j)) := by
    have eq : R i * eval z (right i)^2 = D j :=
      funext fun k => ratio p j t (s k) (x k) (safe k) i
    have hi := Finset.mem_univ i
    dsimp only [Q]
    rw [← Finset.prod_erase_mul _ R hi,mul_assoc _ (R i),eq,
      ← Finset.card_erase_add_one hi,Nat.mul_succ]
    exact times (prod_mem _ all) (mem _)
  have le := rank_bound (prod_mem Finset.univ all) live first second a h
  rw [Finset.card_univ,card] at le
  exact le

omit [Fintype ι] in
/-- Rank on the whole graph over three-dimensional space, including
hybrid samples from more than one sign sheet. -/
theorem spatial (j : Fin n) (s : J → Signs n)
    (safe : ∀ k i, 0 < Soft.square p t (x k) i) (a h : ℕ) :
    rank (fun k => Relative.lift p j t (s k) (x k)) a h ≤
      (2*a + 2*(n-1)*(h/2) + 1)^3 * Truncated.partialSum (n-1) h := by
  let v (i : Fin 3) (k : J) := x k i
  have mem (i) : (fun k => x k i) ∈ (linear v)^1 := by
    rw [pow_one]
    exact linear_base v i
  simpa using lifted j s safe mem a h

omit [Fintype ι] in
/-- On a line the polynomial prefactor is linear in the cleared degree. -/
theorem line (j : Fin n) (s : J → Signs n) (o v : Space) (r : J → ℝ)
    (safe : ∀ k i, 0 < Soft.square p t (o + r k • v) i) (a h : ℕ) :
    rank (fun k => Relative.lift p j t (s k) (o + r k • v)) a h ≤
      (2*a + 2*(n-1)*(h/2) + 1) * Truncated.partialSum (n-1) h := by
  let y (k : J) := o + r k • v
  let u (_ : Unit) := r
  have mem (i : Fin 3) : (fun k => y k i) ∈ (linear u)^1 := by
    have c := constant_mem (linear_one u) (o i) 1
    rw [pow_one] at c ⊢
    have eq : (fun k => y k i) = (fun _ : J => o i) + v i • r := by
      funext k
      simp [y,mul_comm]
    rw [eq]
    exact (linear u).add_mem c ((linear u).smul_mem _ (linear_base u ()))
  simpa using lifted (x := y) j s safe mem a h

end
end Max.Hypotheses.PolyMax.Sheet.GraphRank
