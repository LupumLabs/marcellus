import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

/-! # Integer scales selecting a unique term

Choose the largest slope, breaking ties by largest vertical order.
Moving the slope slightly down then makes this term strictly dominant.
Both scales are integers so all asymptotics use ordinary powers.
-/

namespace Max.Hypotheses.PolyMax.Germ

open Finset

set_option autoImplicit false

variable {I : Finset ℕ} {s : ℕ → ℕ} {L k : ℕ}

private theorem steepest (ne : I.Nonempty) (small : ∀ i ∈ I, i < L)
    (pos : ∀ i ∈ I, 0 < s i) :
    ∃ r ∈ I, ∀ i ∈ I, i ≠ r →
      (L-i) * s r < (L-r) * s i ∨
        (L-i) * s r = (L-r) * s i ∧ s i < s r := by
  let slope (i : ℕ) := ((L-i : ℕ) : ℝ) / (s i : ℝ)
  obtain ⟨a,ha,big⟩ := I.exists_max_image slope ne
  let J := I.filter fun i => slope i = slope a
  have ja : a ∈ J := mem_filter.mpr ⟨ha,rfl⟩
  obtain ⟨r,hr,best⟩ := J.exists_max_image s ⟨a,ja⟩
  obtain ⟨hr,eq⟩ := mem_filter.mp hr
  refine ⟨r,hr,fun i hi ine => ?_⟩
  have positive (i) (hi : i ∈ I) : 0 < (s i : ℝ) := by exact_mod_cast pos i hi
  have le : slope i ≤ slope r := (big i hi).trans_eq eq.symm
  have le' : (L-i)*s r ≤ (L-r)*s i := by
    exact_mod_cast (div_le_div_iff₀ (positive i hi) (positive r hr)).mp le
  rcases le'.eq_or_lt with tie | lt
  · have equal : slope i = slope r := by
      apply (div_eq_div_iff (positive i hi).ne' (positive r hr).ne').mpr
      exact_mod_cast tie
    right
    refine ⟨tie,(best i (mem_filter.mpr ⟨hi,equal.trans eq⟩)).lt_of_ne fun he => ine ?_⟩
    rw [he] at tie
    have := Nat.eq_of_mul_eq_mul_right (pos r hr) tie
    have := small i hi
    have := small r hr
    omega
  exact Or.inl lt

structure Exponents (I : Finset ℕ) (s : ℕ → ℕ) (k L : ℕ) where
  r : ℕ
  u : ℕ
  v : ℕ
  d : ℕ
  mem : r ∈ I
  left : 0 < u
  right : 0 < v
  degree : 0 < d
  exact_degree : u*r + v*s r = d
  before : d < u*L
  gap : u*k + u < d + v
  least : ∀ i ∈ I, i ≠ r → d < u*i + v*s i

theorem exponents (ne : I.Nonempty) (small : ∀ i ∈ I, i < L)
    (pos : ∀ i ∈ I, 0 < s i) (kl : k < L) : Nonempty (Exponents I s k L) := by
  obtain ⟨r,hr,best⟩ := steepest ne small pos
  obtain ⟨j,_,bound⟩ := I.exists_max_image s ne
  let D := s j + 2
  have high (i) (hi : i ∈ I) : s i + 1 < D := by unfold D; have := bound i hi; omega
  let u := s r * D
  let v := (L-r) * D - 1
  let d := u*r + v*s r
  have sr := pos r hr
  have hu : 0 < u := Nat.mul_pos sr (by unfold D; omega)
  have sub : 1 ≤ L-r := Nat.sub_pos_of_lt (small r hr)
  have long : D ≤ (L-r)*D := Nat.le_mul_of_pos_left D sub
  have hv : s r < v := by unfold v; have := high r hr; omega
  have plus : v.succ = (L-r)*D := by unfold v; have := high r hr; omega
  have deg : 0 < d := Nat.add_pos_right _ (Nat.mul_pos (sr.trans hv) sr)
  have identity (i : ℕ) :
      u*i + v*s i + s i = D * (s r * i + (L-r)*s i) := by
    rw [add_assoc,← Nat.succ_mul,plus]
    unfold u
    ring
  have equal : d + s r = u*L := by
    unfold d
    rw [identity,mul_comm (L-r),← Nat.left_distrib,
      Nat.add_sub_of_le (small r hr).le]
    unfold u
    ring
  have le := Nat.mul_le_mul_left u kl
  rw [Nat.mul_succ] at le
  refine ⟨⟨r,u,v,d,hr,hu,sr.trans hv,deg,rfl,by omega,by omega,?_⟩⟩
  intro i hi ne
  have eq : s r*i + (L-i)*s r = s r*L := by
    rw [mul_comm (L-i),← Nat.left_distrib,Nat.add_sub_of_le (small i hi).le]
  have huL : D * (s r * L) = u*L := by unfold u; ring
  have val := identity i
  rcases best i hi ne with gt | ⟨tie,lt⟩
  · have gap : s r * L + 1 ≤ s r*i + (L-r)*s i := by omega
    have big := Nat.mul_le_mul_left D gap
    rw [Nat.mul_succ,huL] at big
    have := high i hi
    omega
  rw [← tie,eq,huL] at val
  omega

end Max.Hypotheses.PolyMax.Germ
