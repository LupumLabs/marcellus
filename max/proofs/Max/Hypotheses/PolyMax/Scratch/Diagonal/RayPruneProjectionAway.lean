import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionSpread

/-! # Large axial transfers away from one common surface

A row chooses one transverse eigenaxis, one spatial form and two
positive thresholds before classifying its sending labels. Every
label away from both tests costs at least the product threshold.
The upper bound uses the negative contributions from all sources.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionAway

open Electrostatics Level JointTailCensus JointWeakFloor
open Resolution.BranchCone Resolution.BranchEigen
open RayPruneProjectionAtom RayPruneProjectionForm RayPruneProjectionBudget
open RayPruneProjectionSpread

set_option autoImplicit false
noncomputable section

variable {n m k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {x : Space} {τ : ℝ} {j : Fin n} {T : Finset (Fin n)}

structure Screen (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j : Fin n) where
  e : Space
  A : Form
  L : ℕ
  W : ℕ
  fine : 2*L + 4*W + 94 ≤ 2^JointPolynomialCrowd.level n
  axis : Axis p q x e
  trans : Transverse p q x e L
  α : ℝ
  β : ℝ
  ap : 0 < α
  bp : 0 < β

def outside (F : Screen p q x j) (i : Fin n) :=
  F.α ≤ |delta p q x F.e j i| ∧ F.β ≤ |read F.A x F.e (p i)|

def cheap (F : Screen p q x j) (k : ℕ) :=
  demand F.A p q x F.e j + error p q x F.e F.L F.W F.A + 2 * reverse F.A p q x F.e j ≤
    k * (3 * F.α * F.β : ℝ)

omit [NeZero n] in
theorem cost (F : Screen p q x j) (out : ∀ i ∈ T, outside F i) :
    T.card * (3 * F.α * F.β : ℝ) ≤ spread F.A p q x F.e j := by
  have low (i) (hi : i ∈ T) : 3 * F.α * F.β ≤ |term F.A p q x F.e j i| := by
    obtain ⟨a,b⟩ := out i hi
    rw [term,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left a (by norm_num)) b F.bp.le (by positivity)
  have h := Finset.sum_le_sum low
  rw [Finset.sum_const,nsmul_eq_mul] at h
  exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun _ _ _ => abs_nonneg _)

theorem few (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (floor : Floor p q τ) (s : Sample p q 0 z) (hx : x ∈ rows s)
    (pos : 0 < JointMixedRoot.weight s τ x) (F : Screen p q x j) (fee : cheap F k)
    (out : ∀ i ∈ T, outside F i) : T.card ≤ k := by
  have total := (bounds hn hp hq floor s hx pos F.fine F.axis F.trans F.A j).2
  have small := (cost F out).trans (total.trans fee)
  have positive := mul_pos (mul_pos (by norm_num : (0:ℝ) < 3) F.ap) F.bp
  exact_mod_cast le_of_mul_le_mul_right small positive

theorem alternative (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (floor : Floor p q τ) (s : Sample p q 0 z) (hx : x ∈ rows s)
    (pos : 0 < JointMixedRoot.weight s τ x) (F : Screen p q x j) (fee : cheap F k)
    (large : k < T.card) :
    ∃ i ∈ T, |delta p q x F.e j i| < F.α ∨
      |cleared F.A x F.e (p i)| < F.β * dist x (p i)^4 := by
  by_contra! hard
  apply large.not_ge
  apply few hn hp hq floor s hx pos F fee
  intro i hi
  obtain ⟨a,b⟩ := hard i hi
  have off := (JointTailCensus.regular s x hx).1.1 i
  rw [← quartic F.A off,abs_mul,abs_of_nonneg (pow_nonneg dist_nonneg 4)] at b
  exact ⟨a,le_of_mul_le_mul_right b (pow_pos (dist_pos.mpr off) 4)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionAway
