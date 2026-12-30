import Max.Hypotheses.PolyMax.Projective.Factors

/-! # Encoding the sign of a real factor by a single cut -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Boundary

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Polynomial
open scoped Classical

variable {n a : ℕ} {d c : Fin (n+1) → ℝ} {z : ℂ} {y : Fin (a+1) → ℂ}

/-- The chart is based at the first node. Its real factor starts at one. -/
def cut (c : Fin (n+1) → ℝ) (k j : Fin (n+1)) := if j ≤ k then c j else -c j

theorem cut_ne (nz : ∀ j, c j ≠ 0) (k j) : cut c k j ≠ 0 := by
  simp only [cut]
  split <;> simpa using nz j

private theorem last_positive (hd : StrictMono d) (first : d 0 = 0)
    (v : ℝ) :
    ∃ k, ∀ j, j ≤ k ↔ 0 < 1 + d j*v := by
  let S := univ.filter fun i => 0 < 1 + d i*v
  have nonempty : S.Nonempty := ⟨0,by simp [S,first]⟩
  let k := S.max' nonempty
  refine ⟨k,fun j => ⟨fun le => ?_,fun hj => le_max' S j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩⟩
  have hp : 0 < 1 + d k*v := (mem_filter.mp (S.max'_mem nonempty)).2
  rcases le_total v 0 with h|h
  · exact hp.trans_le (add_le_add_right (mul_le_mul_of_nonpos_right (hd.monotone le) h) _)
  have hj : 0 ≤ d j := first ▸ hd.monotone (Fin.zero_le j)
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hj h)

/-- One extra inverse power at the first slot changes the denominator
from an absolute value to the real linear factor after cutting signs. -/
def exponents (a : ℕ) (α : ℝ) (i : Fin (a+1)) :=
  if i = 0 then 2*(α-1)+1 else 2*(α-1)

theorem nonneg {α : ℝ} (ha : 1 ≤ α) (i : Fin (a+1)) :
    0 ≤ exponents a α i := by
  unfold exponents
  split <;> linarith

private theorem step (d r : ℝ) (hn : form d z ≠ 0) :
    factor d (r+1) z = factor d r z / ‖form d z‖ := by
  rw [factor_eq,factor_eq,neg_add,Real.rpow_add (norm_pos_iff.mpr hn),Real.rpow_neg_one,
    div_eq_mul_inv]

theorem signed (hd : StrictMono d) (first : d 0 = 0)
    (real : conj (y 0) = y 0) (pole : NoPole d y) (c : Fin (n+1) → ℝ) (α : ℝ) :
    ∃ k, ∀ j, (weights d (cut c k) (exponents a α) y j : ℂ) =
      (weights d c (fun _ => 2*(α-1)) y j : ℂ) / form (d j) (y 0) := by
  let v := (y 0).re
  have val (j) : form (d j) (y 0) = (↑(1 + d j*v) : ℂ) := by
    simp only [form,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul,v,
      Complex.conj_eq_iff_re.mp real]
  have ne (j) : 1 + d j*v ≠ 0 := by
    rw [← Complex.ofReal_ne_zero,← val]
    exact pole _ j
  obtain ⟨k,hk⟩ := last_positive hd first v
  refine ⟨k,fun j => ?_⟩
  have rest : (∏ i ∈ univ.erase (0 : Fin (a+1)), factor (d j) (exponents a α i) (y i)) =
      ∏ i ∈ univ.erase (0 : Fin (a+1)), factor (d j) (2*(α-1)) (y i) := by
    refine prod_congr rfl fun i hi => ?_
    rw [exponents,if_neg (mem_erase.mp hi).1]
  unfold weights
  rw [← mul_prod_erase _ _ (mem_univ (0 : Fin (a+1))),← mul_prod_erase _
    (fun i => factor (d j) (2*(α-1)) (y i)) (mem_univ (0 : Fin (a+1))),rest,
    exponents,if_pos rfl,step _ _ (pole _ _),val,Complex.norm_real,Real.norm_eq_abs,
    ← Complex.ofReal_div,cut]
  apply congrArg Complex.ofReal
  rcases (ne j).lt_or_gt with neg|pos
  · rw [if_neg (mt (hk j).mp neg.not_gt),abs_of_neg neg,div_neg]
    ring
  rw [if_pos ((hk j).mpr pos),abs_of_pos pos]
  ring

end
end Max.Hypotheses.PolyMax.Projective.Moments.Boundary
