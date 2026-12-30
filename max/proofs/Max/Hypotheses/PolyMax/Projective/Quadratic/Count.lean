import Max.Hypotheses.PolyMax.Projective.Quadratic.Slots

/-! # Counting quadratics from the two possible orders of their factors -/

namespace Max.Hypotheses.PolyMax.Projective.Quadratic

open Finset Set
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {t c : Fin (n+1) → ℝ} {r : ℝ}

private theorem diagonal {q : ℝ × ℝ} {z : ℂ}
    (rep : Represents (t 0) q z z) (pos : ∀ j, 0 < value q (t j))
    (zero : ∑ j, c j / value q (t j)^(1+r) = 0)
    (one : ∑ j, t j * (c j / value q (t j)^(1+r)) = 0) :
    NoPole (fun j => t j - t 0) ![z] ∧
    system (fun j => t j - t 0) c (fun _ : Fin 1 => r+r) ![z] = 0 := by
  refine ⟨fun i j => ?_,?_⟩
  · fin_cases i
    exact rep.left (pos j)
  · have eq := congrFun (rows rep pos zero one).2 0
    have wt : weights (fun j => t j - t 0) c (fun _ : Fin 1 => r+r) ![z] =
        weights (fun j => t j - t 0) c (fun _ : Fin 2 => r) ![z,z] := by
      funext j
      simp [weights,Fin.prod_univ_two,factor_eq,
        Real.rpow_add (norm_pos_iff.mpr (rep.left (pos j)))]
    funext i
    fin_cases i
    unfold system
    rw [wt]
    exact eq

/-- The diagonal uses one slot at twice the exponent. -/
theorem paired_bound (ht : StrictMono t) (nz : ∀ i, c i ≠ 0) (hr : 0 ≤ r)
    (S : Set (ℝ × ℝ))
    (pos : ∀ q ∈ S, ∀ j, 0 < value q (t j))
    (zero : ∀ q ∈ S, ∑ j, c j / value q (t j)^(1+r) = 0)
    (one : ∀ q ∈ S, ∑ j, t j * (c j / value q (t j)^(1+r)) = 0) :
    2 * S.encard ≤ ((n+1)*n : ℕ) := by
  let d := fun i => t i - t 0
  have hd : StrictMono d := fun _ _ lt => sub_lt_sub_right (ht lt) _
  have first : d 0 = 0 := sub_self _
  choose! z v rep using fun q hq => represents (pos q hq 0)
  let A := {x : Bool × (ℝ × ℝ) | x.2 ∈ S ∧ (x.1 = true ∨ z x.2 ≠ v x.2)}
  let B := {x : Bool × (ℝ × ℝ) | x.2 ∈ S ∧ x.1 = false ∧ z x.2 = v x.2}
  let put := fun x : Bool × (ℝ × ℝ) =>
    if x.1 then ![z x.2,v x.2] else ![v x.2,z x.2]
  have factors (x : Bool × (ℝ × ℝ)) (hx : x.2 ∈ S) :
      Represents (t 0) x.2 (put x 0) (put x 1) := by
    rcases x with ⟨_|_,q⟩
    · exact (rep q hx).swap
    · exact rep q hx
  have main : A.encard ≤ (n^2 : ℕ) := by
    refine le_trans ?_ (ordered_bound hd first nz (fun _ : Fin 2 => hr))
    refine Set.encard_le_encard_of_injOn (f := put) ?_ ?_
    · rintro ⟨_|_,q⟩ ⟨hq,-⟩
      · exact rows (rep q hq).swap (pos q hq) (zero q hq) (one q hq)
      · exact rows (rep q hq) (pos q hq) (zero q hq) (one q hq)
    · intro x hx y hy eq
      have left := factors x hx.1
      rw [eq] at left
      have same := left.unique (factors y hy.1) (pos _ hx.1 0)
      rcases x with ⟨b,q⟩
      rcases y with ⟨a,p⟩
      change q = p at same
      subst p
      cases b <;> cases a
      · rfl
      · exact False.elim ((hx.2.resolve_left (by simp)) (congrFun eq 1))
      · exact False.elim ((hy.2.resolve_left (by simp)) (congrFun eq 0))
      · rfl
  have extra : B.encard ≤ (n^1 : ℕ) := by
    refine le_trans ?_ (ordered_bound hd first nz (fun _ : Fin 1 => add_nonneg hr hr))
    refine Set.encard_le_encard_of_injOn (f := fun x => ![z x.2]) ?_ ?_
    · intro x hx
      have pair := rep x.2 hx.1
      rw [← hx.2.2] at pair
      exact diagonal pair (pos _ hx.1) (zero _ hx.1) (one _ hx.1)
    · intro x hx y hy eq
      have f := rep x.2 hx.1
      have g := rep y.2 hy.1
      have e : z x.2 = z y.2 := congrFun eq 0
      rw [← hx.2.2,e] at f
      rw [← hy.2.2] at g
      exact Prod.ext (hx.2.1.trans hy.2.1.symm) (f.unique g (pos _ hx.1 0))
  have sub : (Set.univ : Set Bool) ×ˢ S ⊆ A ∪ B := by
    rintro ⟨_|_,q⟩ ⟨-,hq⟩
    · by_cases eq : z q = v q
      · exact Or.inr ⟨hq,rfl,eq⟩
      · exact Or.inl ⟨hq,Or.inr eq⟩
    · exact Or.inl ⟨hq,Or.inl rfl⟩
  have le := (Set.encard_le_encard sub).trans
    ((Set.encard_union_le _ _).trans (add_le_add main extra))
  rw [Set.encard_prod,Set.encard_univ,← Nat.cast_add] at le
  rw [show (n+1)*n=n^2+n^1 by ring]
  simpa using le

end
end Max.Hypotheses.PolyMax.Projective.Quadratic
