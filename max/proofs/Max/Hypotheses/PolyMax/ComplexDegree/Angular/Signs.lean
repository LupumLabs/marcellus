import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Kernel

/-! # Counting the signs selected by an angular path -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Lift Sheet Moments
open Max.Hypotheses.PolyMax.ComplexDegree.Moments.PathTest

variable {n D : ℕ} {p : Fin n → Space} {a : Fin n → ℂ}
  {h : Bounded (system p) D} {s : Finset (Fin n)}

/-- Averaging the edge weights at a fixed position costs one bit per edge.
Here the sign choices are formal, with no equilibrium condition. -/
theorem sign_mass (e : Equiv.Perm (Fin n)) (cut : s ≠ univ) (v : Fin n → ℝ) :
    (∑ u : Signs n, ∏ i ∈ s, (1 + parity e u i * v i) / 2) = 2^(n-s.card) := by
  have card : s.card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  simp only [prod_div_distrib,prod_const,← sum_div,prod_one_add]
  rw [sum_comm,sum_eq_single ∅]
  · rw [div_eq_iff (by positivity),← pow_add,Nat.sub_add_cancel card]
    simp [Signs]
  · intro t ht ne
    have eq := orthogonal e cut (mem_powerset.mp ht) (empty_subset s)
    simp only [ne,if_false,character,prod_empty,mul_one] at eq
    simp_rw [prod_mul_distrib]
    rw [← sum_mul,eq,zero_mul]
  · simp

theorem signed_sum (p : Fin n → Space) (e : Equiv.Perm (Fin n)) (cut : s ≠ univ)
    (x y : Space) :
    (∑ u, kernel p e s y (signed p u x)) = 2^(n-s.card) := by
  simp only [signed_value,← Complex.ofReal_sum,weight]
  rw [sign_mass e cut (angle p e x y)]
  push_cast
  rfl

/-- A spanning path has a cubic total. The center realizes unit mass. -/
theorem path_total (gp : General p) (four : 4 ≤ n) (ha : a ∈ locus h)
    (e : Equiv.Perm (Fin n)) (i : Fin n) (y : Space) :
    4 * Moments.trace h (kernel p e (univ.erase i) y) a =
      ((n-1 : ℕ) : ℂ) * (9 * (n-1 : ℕ) * (n-2 : ℕ) + 16) := by
  have eq : 8 * (degree n : ℂ) =
      2^n * ((n-1 : ℕ) : ℂ) * (9 * (n-1 : ℕ) * (n-2 : ℕ) + 16) := by
    exact_mod_cast degree_eq n
  have cut : univ.erase i ≠ univ := erase_ne_self.mpr (mem_univ i)
  rw [total gp four ha e cut,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
    ← mul_div_assoc,div_eq_iff (pow_ne_zero _ two_ne_zero)]
  have shift : (2:ℂ)^n = 2^(n-1) * 2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [shift] at eq
  linear_combination eq / 2

/-- At most two choices remain per connected component, including isolated sites. -/
def signings (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (b : Fin n → Bool) :
    Finset (Signs n) :=
  univ.filter fun u => ∀ i ∈ s, parity e u i = polarity (b i)

theorem card_signings (e : Equiv.Perm (Fin n)) (cut : s ≠ univ) (b : Fin n → Bool) :
    (signings e s b).card = 2^(n-s.card) := by
  have each (u : Signs n) (i) : (1 + parity e u i * polarity (b i))/2 =
      if parity e u i = polarity (b i) then (1 : ℝ) else 0 := by
    unfold parity
    cases u (e i) <;> cases u (e (finRotate n i)) <;> cases b i <;> norm_num [polarity]
  have sums := sign_mass e cut (fun i => polarity (b i))
  have weight (u : Signs n) :
      (∏ i ∈ s, (1 + parity e u i * polarity (b i))/2) =
        if u ∈ signings e s b then (1 : ℝ) else 0 := by
    split
    · rename_i yes
      exact prod_eq_one fun i hi => (each u i).trans (if_pos ((mem_filter.mp yes).2 i hi))
    · rename_i no
      simp only [signings,mem_filter,mem_univ,true_and,not_forall] at no
      obtain ⟨i,hi,ne⟩ := no
      exact prod_eq_zero hi ((each u i).trans (if_neg ne))
  simp_rw [weight] at sums
  rw [← sum_filter] at sums
  simp at sums
  exact_mod_cast sums

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
