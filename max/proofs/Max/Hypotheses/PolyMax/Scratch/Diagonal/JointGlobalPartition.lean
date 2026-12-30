import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalBalance

/-! # Testing any two classes of full roots separated by a low-field cut

The cut may be chosen after all the roots and their signs. Bound the
signed imbalance on the bounded side using the global approximation.
The charge index accounts for the other side.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalPartition

open Electrostatics JointGlobalTail JointGlobalOutside JointGlobalRegions JointGlobalBalance
  JointWallDegree Finset Set
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {S T : Finset Space} {w : Space → Prop}

structure Inventory (p : Fin n → Space) (q : Fin n → ℝ) (S : Finset Space) : Prop where
  inj : Function.Injective p
  active : ∀ i, q i ≠ 0
  far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0
  zeros : ∀ x, x ∈ S ↔ Equilibrium p q x
  regular : ∀ x ∈ S, Nondegenerate p q x

def score (p : Fin n → Space) (q : Fin n → ℝ) (w : Space → Prop) (x : Space) :=
  let v := Index.orientation (fderiv ℝ (field p q) x).det
  if w x then v else -v

def cost (n L : ℕ) := (n-1) + 2 * JointGlobalCount.budget n (steps L)

def Constant {α : Type*} (p : Fin n → Space) (q : Fin n → ℝ)
    (S : Finset Space) (L : ℕ) (f : Space → α) :=
  ∀ x ∈ S, ∀ y ∈ S, y ∈ connectedComponentIn (smallField p q ((2:ℝ)^L)⁻¹) x → f x = f y

theorem Inventory.live (h : Inventory p q S) : ∃ i, q i ≠ 0 :=
  ⟨Classical.arbitrary _,h.active _⟩

theorem Inventory.total (h : Inventory p q S) :
    |balance (field p q) S| ≤ ((n-1 : ℕ) : ℝ) := by
  rw [balance,eq_sub_of_add_eq (Index.signed_balance_on h.inj h.active h.far S h.zeros h.regular)]
  exact Index.charge_imbalance (NeZero.pos n) h.active

theorem signed (h : Inventory p q S) (sat : Constant p q S L w) :
    ∑ x ∈ S, score p q w x ≤ (cost n L : ℝ) := by
  obtain ⟨τ,hi,lo,last⟩ := JointGlobalOutside.choose p h.live L
  have ts : τ < 1 := lo.trans_le (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  let X := smallField p q τ
  let A := S.filter w
  let B := S.filter fun x => ¬ w x
  have subA : A ⊆ S := filter_subset ..
  have subB : B ⊆ S := filter_subset ..
  have hold (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hit : y ∈ connectedComponentIn X x) :
      w x ↔ w y := by
    refine eq_iff_iff.mp (sat x hx y hy (connectedComponentIn_mono x ?_ hit))
    intro z hz
    exact ⟨hz.1,hz.2.trans (mul_lt_mul_of_pos_right lo
      (Resolution.Component.scale_positive h.live hz.1))⟩
  have sep : Disjoint (region X A) (region X B) := by
    refine separate fun x hx y hy hit => ?_
    exact (mem_filter.mp hy).2 ((hold x (subA hx) y (subB hy) hit).mp (mem_filter.mp hx).2)
  have add : balance (field p q) A + balance (field p q) B = balance (field p q) S :=
    sum_filter_add_sum_filter_not S w _
  have diff : ∑ x ∈ S, score p q w x = balance (field p q) A - balance (field p q) B := by
    simp only [score,sum_ite,sum_neg_distrib,sub_eq_add_neg,balance,A,B]
  rw [diff,cost,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  obtain ⟨left,right⟩ := abs_le.mp h.total
  rcases compact last sep with cp|cp
  · have le := local_count h.inj h.active hi ts h.zeros h.regular subA
      (fun x hx y hy hit => mem_filter.mpr
        ⟨hy,(hold _ (subA hx) y hy hit).mp (mem_filter.mp hx).2⟩) cp
    linarith only [add,left,(abs_le.mp le).2]
  have le := local_count h.inj h.active hi ts h.zeros h.regular subB
    (fun x hx y hy hit => mem_filter.mpr
      ⟨hy,fun yes => (mem_filter.mp hx).2 ((hold _ (subB hx) y hy hit).mpr yes)⟩) cp
  linarith only [add,right,(abs_le.mp le).1]

theorem retained (h : Inventory p q S) (sub : T ⊆ S) (sat : Constant p q S L w) :
    ∑ x ∈ T, score p q w x ≤ (cost n L : ℝ) + (S \ T).card := by
  have lo : -((S \ T).card : ℝ) ≤ ∑ x ∈ S \ T, score p q w x := by
    have per (x) (_ : x ∈ S \ T) : -1 ≤ score p q w x := by
      simp only [score,Index.orientation]
      split_ifs <;> norm_num
    simpa using sum_le_sum per
  linarith only [sum_sdiff (f := score p q w) sub,signed h sat,lo]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalPartition
