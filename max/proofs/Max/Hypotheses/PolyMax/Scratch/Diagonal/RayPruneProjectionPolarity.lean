import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionCenter

/-! # Opposite signs on the same original row

A positive sum over the stopped senders must be compensated by
negative terms outside that set, up to the axial error. The receiver
can never be the compensating label. The entire signed sum vanishes
when the tilt is purely transverse.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionPolarity

open Electrostatics Level JointTailCensus JointWeakFloor JointMixedOwners
open Resolution.BranchCone Resolution.BranchEigen Resolution.SplitScale Conditioned
open RayPruneProjectionForm RayPruneProjectionCenter
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m L W : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {x e v : Space} {τ : ℝ}

def allowance (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (b : ℝ) (W : ℕ) :=
  |(∑ i, q i) * b| * (slope p q x / (2^W * gap p x))

def negative (A : Form) (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space)
    (j : Fin n) (T : Finset (Fin n)) :=
  ∑ i ∈ Tᶜ, max (-term A p q x e j i) 0

theorem contrast (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (floor : Floor p q τ) (s : Sample p q 0 z) (hx : x ∈ rows s)
    (pos : 0 < JointMixedRoot.weight s τ x)
    (fine : 2*L + 4*W + 94 ≤ 2^JointPolynomialCrowd.level n)
    (ax : Axis p q x e) (tr : Transverse p q x e L)
    (perp : ⟪v,e⟫ = 0) (b : ℝ) (j : Fin n) (T : Finset (Fin n)) :
    let A := center p q x e v b
    ∑ i ∈ T, term A p q x e j i ≤ allowance p q x b W + negative A p q x e j T := by
  let A := center p q x e v b
  have le : ∑ i, term A p q x e j i ≤ allowance p q x b W :=
    (le_abs_self _).trans (upper hn hp hq floor s hx pos fine ax tr perp b j)
  have part : -(∑ i ∈ Tᶜ, term A p q x e j i) ≤ negative A p q x e j T := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun _ _ => le_max_left ..
  rw [← Finset.sum_add_sum_compl T] at le
  exact (sub_le_iff_le_add'.mp (by
    rw [sub_eq_add_neg,neg_neg]
    exact le : (∑ i ∈ T, term A p q x e j i) - -(∑ i ∈ Tᶜ, term A p q x e j i) ≤
      allowance p q x b W)).trans (by rw [add_comm]; exact add_le_add le_rfl part)

theorem opposite (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (floor : Floor p q τ) (s : Sample p q 0 z) (hx : x ∈ rows s)
    (pos : 0 < JointMixedRoot.weight s τ x)
    (fine : 2*L + 4*W + 94 ≤ 2^JointPolynomialCrowd.level n)
    (ax : Axis p q x e) (tr : Transverse p q x e L)
    (perp : ⟪v,e⟫ = 0) (b : ℝ) (j : Fin n) (T : Finset (Fin n))
    (big : allowance p q x b W < ∑ i ∈ T, term (center p q x e v b) p q x e j i) :
    ∃ i ∉ T, i ≠ j ∧ term (center p q x e v b) p q x e j i < 0 := by
  by_contra! no
  have h : negative (center p q x e v b) p q x e j T = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    by_cases eq : i = j
    · simp [eq,RayPruneProjectionSpread.receiver]
    exact max_eq_right (neg_nonpos.mpr (no i (Finset.mem_compl.mp hi) eq))
  have le := contrast hn hp hq floor s hx pos fine ax tr perp b j T
  dsimp only at le
  rw [h,add_zero] at le
  exact big.not_ge le

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionPolarity
