import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted Rolle for a real power kernel

On any common interval of positivity the functions
`(1 + a * x) ^ (-β)` for distinct slopes `a` and fixed `β > 0`
form a Chebyshev system. Multiplying by a pivot denominator before
differentiating removes the pivot and increases the exponent by one.
-/

namespace Max.Hypotheses.PolyMax.PowerKernel

open Finset

set_option autoImplicit false
noncomputable section

def value (β a x : ℝ) : ℝ := (1 + a * x) ^ (-β)

variable {ι : Type*} {β x : ℝ}

private theorem derivative {a b : ℝ} (c β : ℝ)
    (ha : 0 < 1 + a * x) (hb : 0 < 1 + b * x) :
    HasDerivAt (fun t : ℝ => (1 + b * t) ^ β * (c * value β a t))
      (β * (1 + b * x) ^ (β - 1) * (c * (b - a) * value (β + 1) a x)) x := by
  have dh (u : ℝ) : HasDerivAt (fun t : ℝ => 1 + u * t) u x := by
    simpa using (((hasDerivAt_id' x).const_mul u).const_add 1)
  have f := (dh b).rpow_const (p := β) (Or.inl hb.ne')
  have g := (dh a).rpow_const (p := -β) (Or.inl ha.ne')
  convert f.fun_mul (g.const_mul c) using 1 <;> try rfl
  unfold value
  rw [show -(β + 1) = -β - 1 by ring]
  have eq {r : ℝ} (hr : 0 < r) (u : ℝ) : r ^ u = r ^ (u - 1) * r := by
    rw [Real.rpow_sub_one hr.ne', div_mul_cancel₀ _ hr.ne']
  rw [eq ha (-β), eq hb β]
  ring

/-- Multiplying by the pivot denominator and differentiating deletes
one term and raises the common exponent by one. -/
theorem weighted_derivative {a : ι → ℝ} {I : Finset ι} {j : ι} [DecidableEq ι]
    (c : ι → ℝ) (β : ℝ) (hj : j ∉ I) (pos : ∀ i ∈ insert j I, 0 < 1 + a i * x) :
    HasDerivAt (fun t => (1 + a j * t) ^ β *
      ∑ i ∈ insert j I, c i * value β (a i) t)
      (β * (1 + a j * x) ^ (β - 1) *
        ∑ i ∈ I, c i * (a j - a i) * value (β + 1) (a i) x) x := by
  have h := HasDerivAt.fun_sum (u := insert j I)
    (A := fun i (t : ℝ) => (1 + a j * t) ^ β * (c i * value β (a i) t))
    (A' := fun i => β * (1 + a j * x) ^ (β - 1) *
      (c i * (a j - a i) * value (β + 1) (a i) x))
    (fun i hi => derivative (c i) β (pos i hi) (pos j (mem_insert_self ..)))
  simp only [← Finset.mul_sum] at h
  convert h using 1 <;> try rfl
  rw [sum_insert hj, sub_self, mul_zero, zero_mul, zero_add]

private theorem positive_between {u x y z : ℝ} (hx : 0 < 1 + u * x) (hy : 0 < 1 + u * y)
    (hz : z ∈ Set.Icc x y) : 0 < 1 + u * z := by
  rcases le_total 0 u with hu | hu
  · exact hx.trans_le (by gcongr; exact hz.1)
  exact hy.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left hz.2 hu) _)

/-- A nontrivial combination of `m` distinct profiles has fewer than
`m` distinct zeros in the common positive domain. Only positivity at
the tested zeros is needed. -/
theorem count {a c : ι → ℝ} (inj : Function.Injective a) (hb : 0 < β)
    (I : Finset ι) (s : Finset ℝ) (nz : ∃ i ∈ I, c i ≠ 0)
    (pos : ∀ x ∈ s, ∀ i ∈ I, 0 < 1 + a i * x)
    (roots : ∀ x ∈ s, ∑ i ∈ I, c i * value β (a i) x = 0) :
    s.card < I.card := by
  classical
  induction I using Finset.induction_on generalizing s c β with
  | empty => simp at nz
  | @insert j I hj ih =>
    by_cases active : ∃ i ∈ I, c i ≠ 0
    · let d (i : ι) := c i * (a j - a i)
      have nz' : ∃ i ∈ I, d i ≠ 0 := by
        obtain ⟨i, hi, ne⟩ := active
        exact ⟨i, hi, mul_ne_zero ne (sub_ne_zero.mpr (inj.ne (by rintro rfl; contradiction)))⟩
      let Q (x : ℝ) := (∀ i ∈ I, 0 < 1 + a i * x) ∧
        ∑ i ∈ I, d i * value (β + 1) (a i) x = 0
      have less (t : Finset ℝ) (ht : ∀ x ∈ t, Q x) : t.card < I.card :=
        ih (by positivity : 0 < β + 1) t nz' (fun x hx => (ht x hx).1) (fun x hx => (ht x hx).2)
      have fin : {x | Q x}.Finite := by
        by_contra inf
        obtain ⟨t, sub, size⟩ := Set.Infinite.exists_subset_card_eq inf I.card
        exact (less t fun _ hx => sub hx).ne size
      rw [card_insert_of_notMem hj]
      apply lt_of_le_of_lt (card_le_of_interleaved (t := fin.toFinset) ?_)
        (Nat.succ_lt_succ (less _ fun _ hx => fin.mem_toFinset.mp hx))
      intro x hx y hy lt _
      have hp (t : ℝ) (ht : t ∈ Set.Icc x y) (i : ι) (hi : i ∈ insert j I) :
          0 < 1 + a i * t := positive_between (pos x hx i hi) (pos y hy i hi) ht
      let f (t : ℝ) := (1 + a j * t) ^ β * ∑ i ∈ insert j I, c i * value β (a i) t
      let g (t : ℝ) := β * (1 + a j * t) ^ (β - 1) *
        ∑ i ∈ I, d i * value (β + 1) (a i) t
      have der (t : ℝ) (ht : t ∈ Set.Icc x y) : HasDerivAt f (g t) t :=
        weighted_derivative c β hj (hp t ht)
      obtain ⟨z, hz, zero⟩ := exists_hasDerivAt_eq_zero (f := f) (f' := g) lt
        (fun t ht => (der t ht).continuousAt.continuousWithinAt)
        (by simp [f, roots x hx, roots y hy])
        (fun t ht => der t (Set.Ioo_subset_Icc_self ht))
      have hpz := hp z (Set.Ioo_subset_Icc_self hz)
      have nzb := mul_pos hb (Real.rpow_pos_of_pos (hpz j (mem_insert_self ..)) (β - 1))
      exact ⟨z, fin.mem_toFinset.mpr ⟨fun i hi => hpz i (mem_insert_of_mem hi),
        (mul_eq_zero.mp zero).resolve_left nzb.ne'⟩, hz⟩
    · push Not at active
      have ne : c j ≠ 0 := by
        obtain ⟨i, hi, ne⟩ := nz
        rcases mem_insert.mp hi with rfl | hi
        · exact ne
        exact (ne (active i hi)).elim
      have empty : s = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        have h := roots x hx
        rw [sum_insert hj, sum_eq_zero (fun i hi => by rw [active i hi, zero_mul]), add_zero] at h
        exact (mul_ne_zero ne (Real.rpow_pos_of_pos (pos x hx j (mem_insert_self ..)) (-β)).ne') h
      simp [empty, hj]

end
end Max.Hypotheses.PolyMax.PowerKernel
