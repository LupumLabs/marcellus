import Mhd.Kyp.Hall.Model.Cycle
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! An eight-site obstruction without averaging or a numerical dual.
Four low-frequency velocity tests force twice as much exchange in the
high-frequency pair. The other three channels cannot pay that cost. -/

namespace Mhd.HallCycle.Eight
noncomputable section
open Matrix

open Mhd.Kyp.Hall.Model

abbrev Field := Cycle.Field 4
abbrev C := Cycle.C (m := 4)
abbrev G := Cycle.G (m := 4) 0
abbrev supply := Cycle.supply (m := 4)
abbrev Affine := Cycle.Affine (m := 4) 0

private def put (k : Fin 4) (f : Field) : State 4 := fun (j,i) => if k = j then f i else 0

private def low (j : Fin 4) : Field := fun i =>
  if i.val = j.val then 1 else if i.val = j.val + 4 then -1 else 0

private def a : Field := fun i => if i.val % 4 = 0 then 1 else if i.val % 4 = 2 then -1 else 0
private def b : Field := fun i => if i.val % 4 = 1 then 1 else if i.val % 4 = 3 then -1 else 0

private theorem sum8 (f : Field) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [Fin.sum_univ_succ]
  ring

private theorem live_put {f : Field} (k : Fin 4)
    (h : f 0 + f 2 + f 4 + f 6 = 0 ∧ f 1 + f 3 + f 5 + f 7 = 0) : Live (put k f) := by
  rintro ⟨j,r⟩
  simp only [dotProduct, Fintype.sum_prod_type, put, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  change (∑ i : Fin 8, mask (m := 4) (j,r) (k,i) * f i) = 0
  rw [sum8]
  by_cases he : j = k
  · subst j
    by_cases hr : r = 0
    · norm_num [mask, block, hr, h.1]
    · by_cases ho : r = 1
      · norm_num [mask, block, ho, h.2]
      · norm_num [mask, block, Ne.symm hr, Ne.symm ho]
  · simp [mask, block, Ne.symm he]

variable {B : Storage 4}

private def exchange (B : Storage 4) (f : Field) :=
  (B *ᵥ put 1 f) ⬝ᵥ put 0 (C f)

private theorem exchange_sum (f : Field) :
    exchange B f = ∑ i : Fin 8, ∑ j : Fin 8, B (0,i) (1,j) * f j * C f i := by
  simp [exchange, dotProduct, Fintype.sum_prod_type, put, mulVec, Finset.sum_ite_irrel,
    Finset.sum_mul]

/-- On permitted entries the two outer-product sums agree up to a factor
of two. Distance three is the first offset where the identity fails. -/
private theorem high_eq_twice_low (hr : Radius 2 B) :
    exchange B a + exchange B b = 2 * ∑ j, exchange B (low j) := by
  simp only [exchange_sum, Fin.sum_univ_four, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : 2 < distance (m := 4) (0,i) (1,j)
  · simp [hr _ _ h]
  fin_cases i <;> fin_cases j <;> norm_num [distance] at h
  all_goals norm_num [C, Cycle.C, low, a, b, Fin.add_def, Fin.sub_def]
  all_goals ring

private theorem supply_put (k : Fin 4) (f : Field) :
    supply (put k f) = (if k.val < 2 then -1 else 7/5) * ∑ i, (f i)^2 := by
  unfold supply Cycle.supply
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  fin_cases k <;> norm_num [put, Fin.ext_iff]

private theorem low_bound (hp : Affine B) (j : Fin 4) : 2 ≤ 4 * exchange B (low j) := by
  have hl : Live (put 1 (low j)) := live_put _ (by fin_cases j <;> norm_num [low])
  have hs : supply (put 1 (low j)) = -2 := by
    rw [supply_put, sum8]
    fin_cases j <;> norm_num [low]
  have hg : G (put 1 (low j)) = put 0 (C (low j)) := by
    funext ⟨k,i⟩
    fin_cases k <;> simp [G, Cycle.G_zero, put, C, Cycle.C, Matrix.cons_val]
  have h := hp _ hl
  unfold supply at hs
  unfold G at hg
  rw [hs,hg] at h
  unfold exchange
  linarith only [h]

private theorem symm (hs : LiveSymm B) (x y : State 4) (hx : Live x) (hy : Live y) :
    (B *ᵥ x) ⬝ᵥ y = (B *ᵥ y) ⬝ᵥ x := (hs x y hx hy).symm.trans (dotProduct_comm _ _)

private theorem high_action (f : Field) (h : C (C f) = -f) :
    G (put 0 f) = put 1 (C f) + put 2 f ∧
    G (put 2 f) = -put 0 f + put 3 (C f) ∧
    G (put 3 f) = put 2 (C f) := by
  have hz : C (fun _ => 0) = 0 := by ext; simp [C, Cycle.C]
  refine ⟨?_,?_,?_⟩ <;> funext ⟨k,i⟩ <;> fin_cases k <;>
    norm_num [G, Cycle.G_zero, put, Fin.ext_iff, Matrix.cons_val, h, hz, show C 0 = 0 from hz]

private theorem put_neg (f : Field) (k : Fin 4) : put k (-f) = -put k f := by
  funext ⟨j,i⟩
  by_cases h : k = j <;> simp [put,h]

private theorem high_bound (hs : LiveSymm B) (hp : Affine B) :
    4 * (exchange B a + exchange B b) ≤ 72/5 := by
  have ha (k : Fin 4) : Live (put k a) := live_put _ (by norm_num [a])
  have hb (k : Fin 4) : Live (put k b) := live_put _ (by norm_num [b])
  have ca : C a = -b := by
    funext i
    fin_cases i <;> norm_num [C, Cycle.C, a, b, Fin.add_def, Fin.sub_def]
  have cb : C b = a := by
    funext i
    fin_cases i <;> norm_num [C, Cycle.C, a, b, Fin.add_def, Fin.sub_def]
  obtain ⟨ga₀,ga₂,ga₃⟩ := high_action a (by rw [ca,← cb]; ext; simp [C, Cycle.C]; ring)
  obtain ⟨gb₀,gb₂,gb₃⟩ := high_action b (by rw [cb,ca])
  have a₀ := hp _ (ha 0)
  have b₀ := hp _ (hb 0)
  have a₂ := hp _ (ha 2)
  have b₂ := hp _ (hb 2)
  have a₃ := hp _ (ha 3)
  have b₃ := hp _ (hb 3)
  simp only [ga₀,gb₀,ga₂,gb₂,ga₃,gb₃,ca,cb,put_neg,dotProduct_add,dotProduct_neg] at a₀ b₀ a₂ b₂ a₃ b₃
  have sa : ∑ i, (a i)^2 = 4 := by norm_num [sum8, a]
  have sb : ∑ i, (b i)^2 = 4 := by norm_num [sum8, b]
  norm_num [supply_put,sa,sb] at a₀ b₀ a₂ b₂ a₃ b₃
  simp only [exchange,ca,cb,put_neg,dotProduct_neg]
  linarith only [a₀,b₀,a₂,b₂,a₃,b₃,symm hs _ _ (ha 0) (hb 1),symm hs _ _ (hb 0) (ha 1),
    symm hs _ _ (ha 0) (ha 2),symm hs _ _ (hb 0) (hb 2),
    symm hs _ _ (ha 2) (hb 3),symm hs _ _ (hb 2) (ha 3)]

/-- Even allowing arbitrary kernel action and unbounded coefficients,
the affine inequality fails on the eight-site homogeneous cycle. -/
theorem radius_two_excluded (hr : Radius 2 B) (hs : LiveSymm B) : ¬ Affine B := by
  intro hp
  have h := high_eq_twice_low hr
  rw [Fin.sum_univ_four] at h
  linarith only [h, high_bound hs hp, low_bound hp 0, low_bound hp 1,
    low_bound hp 2, low_bound hp 3]

/-- Dropping the nonnegative penalty suffices. The rate multiplies
the entire skew generator, so it can be absorbed into the realization. -/
theorem finite_excluded (hr : Radius 2 B) (hs : LiveSymm B) (l : ℝ) :
    ¬ Cycle.Weak 0 l B := by
  intro hp
  apply radius_two_excluded (B := l • B)
  · intro i j hij
    simp [hr i j hij]
  · intro x y hx hy
    rw [smul_mulVec, smul_mulVec, dotProduct_smul, smul_dotProduct, hs x y hx hy]
  exact Cycle.Weak.affine hp

/-- Degree-two scalar storage has exactly flat product on the live
space. The four-component realization at the same radius still fails. -/
def scalar (f : Field) : Field :=
  fun i => 6/5*f i + 3/10*(f (i+2) + f (i-2))

theorem scalar_exact (f : Field)
    (he : f 0 + f 2 + f 4 + f 6 = 0) (ho : f 1 + f 3 + f 5 + f 7 = 0) :
    -C (C (scalar f)) = (3/5 : ℝ) • f := by
  funext i
  fin_cases i <;> norm_num [scalar, C, Cycle.C, Fin.add_def, Fin.sub_def] <;>
    linarith! only [he,ho]

end
end Mhd.HallCycle.Eight
