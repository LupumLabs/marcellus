import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionBudget

/-! # Two-sided charge for a geometric test

The lower bound forces a large projected change away from the test
surface. The upper bound charges large changes of either sign to
the prescribed demand and the total change of the opposite sign.
The receiver contributes zero on both sides.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionSpread

open Electrostatics Level JointTailCensus JointWeakFloor
open Resolution.BranchCone Resolution.BranchEigen
open RayPruneProjectionAtom RayPruneProjectionForm RayPruneProjectionBudget
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m L W : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {x e : Space} {τ : ℝ}

def spread (A : Form) (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (j : Fin n) :=
  ∑ i, |term A p q x e j i|

def reverse (A : Form) (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (j : Fin n) :=
  ∑ i, max (-term A p q x e j i) 0

omit [NeZero n] in
theorem receiver (A : Form) (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (j : Fin n) :
    term A p q x e j j = 0 := by simp [term,delta]

omit [NeZero n] in
theorem total (A : Form) (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (j : Fin n) :
    spread A p q x e j = (∑ i, term A p q x e j i) + 2 * reverse A p q x e j := by
  rw [spread,reverse,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize term A p q x e j i = t
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h,max_eq_right (neg_nonpos.mpr h)]
    ring
  rw [abs_of_nonpos h,max_eq_left (neg_nonneg.mpr h)]
  ring

theorem bounds (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (floor : Floor p q τ) (s : Sample p q 0 z) (hx : x ∈ rows s)
    (pos : 0 < JointMixedRoot.weight s τ x)
    (fine : 2*L + 4*W + 94 ≤ 2^JointPolynomialCrowd.level n)
    (ax : Axis p q x e) (tr : Transverse p q x e L) (A : Form) (j : Fin n) :
    |demand A p q x e j| ≤ spread A p q x e j + error p q x e L W A ∧
      spread A p q x e j ≤ demand A p q x e j + error p q x e L W A +
        2 * reverse A p q x e j := by
  have le := budget hn hp hq floor s hx pos fine ax tr A j
  constructor
  · let v := ∑ i, term A p q x e j i
    have tri := abs_sub v (v - demand A p q x e j)
    rw [sub_sub_cancel] at tri
    exact tri.trans (add_le_add (Finset.abs_sum_le_sum_abs ..) le)
  rw [total]
  apply add_le_add_left
  linarith only [(abs_le.mp le).2]

theorem opposite (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (floor : Floor p q τ) (s : Sample p q 0 z) (hx : x ∈ rows s)
    (pos : 0 < JointMixedRoot.weight s τ x)
    (fine : 2*L + 4*W + 94 ≤ 2^JointPolynomialCrowd.level n)
    (ax : Axis p q x e) (tr : Transverse p q x e L) (A : Form) (j : Fin n)
    (i : Fin n) (big : demand A p q x e j + error p q x e L W A < term A p q x e j i) :
    ∃ u, u ≠ j ∧ u ≠ i ∧ term A p q x e j u < 0 := by
  by_contra! no
  have le := budget hn hp hq floor s hx pos fine ax tr A j
  have low : 0 ≤ ∑ u ∈ Finset.univ.erase i, term A p q x e j u := by
    apply Finset.sum_nonneg
    intro u hu
    by_cases eq : u = j
    · rw [eq,receiver]
    exact no _ eq (Finset.mem_erase.mp hu).1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at le
  linarith only [(abs_le.mp le).2,big,low]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionSpread
