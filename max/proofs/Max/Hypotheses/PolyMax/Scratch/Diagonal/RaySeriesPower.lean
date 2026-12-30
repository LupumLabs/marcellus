import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalJet

/-! # Signed moments with repeated bases

Removing a single base by a first-order recurrence needs no division
by pairwise differences. If the bases are nonzero, their first n
positive moments determine even the constant moment. Positions, signs
and multiplicities are arbitrary.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesPower

open Finset
set_option autoImplicit false
noncomputable section

variable {ι : Type} [DecidableEq ι] {s : Finset ι} {i : ι}
  {u c : ι → Space → ℝ} {x : Space}

def term (s : Finset ι) (u c : ι → Space → ℝ) (k : ℕ) (x : Space) :=
  ∑ i ∈ s, c i x * u i x ^ k

def drop (i : ι) (u c : ι → Space → ℝ) (j : ι) (x : Space) :=
  c j x * (u j x - u i x)

theorem lower (hi : i ∉ s) (u c : ι → Space → ℝ) (k : ℕ) :
    term s u (drop i u c) k = fun y =>
      term (insert i s) u c (k+1) y - u i y * term (insert i s) u c k y := by
  funext y
  unfold term
  rw [sum_insert hi,sum_insert hi,mul_add,add_sub_add_comm,
    show c i y * u i y^(k+1) - u i y * (c i y * u i y^k) = 0 by ring,
    zero_add,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [drop]; ring

theorem higher (hi : i ∉ s) (u c : ι → Space → ℝ) (k : ℕ) :
    term (insert i s) u c (k+1) = fun y =>
      term s u (drop i u c) k y + u i y * term (insert i s) u c k y := by
  rw [lower hi]
  simp

theorem vanish (nz : ∀ i ∈ s, u i x ≠ 0)
    (zero : ∀ k < s.card, term s u c (k+1) x = 0) (k : ℕ) : term s u c k x = 0 := by
  induction s using Finset.induction_on generalizing c k with
  | empty => simp [term]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at zero
    have small (j : ℕ) : term s u (drop i u c) j x = 0 := by
      apply ih (fun a ha => nz a (mem_insert_of_mem ha))
      intro l hl
      rw [lower hi]
      simp only [zero (l+1) (by omega),zero l (by omega),mul_zero,sub_zero]
    induction k with
    | zero =>
      have eq := zero 0 (by omega)
      rw [higher hi] at eq
      simp only [small,zero_add] at eq
      exact (mul_eq_zero.mp eq).resolve_left (nz i (mem_insert_self ..))
    | succ k hk => rw [higher hi]; simp only [small,hk,mul_zero,add_zero]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesPower
