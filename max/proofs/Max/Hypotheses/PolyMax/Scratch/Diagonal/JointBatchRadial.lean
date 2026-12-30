import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchBeam
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchScale

/-! # Transverse force on a star after deleting any one donor

Project away the receiver contribution exactly. Balance controls
one omitted original force. No assumption on the total charge
or on site separation is used.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchRadial

open Electrostatics Conditioned Resolution.SplitScale SignSpread.EventModel
open JointBatchAxis JointMixedLinear JointMixedStar JointBatchMerge JointBatchScale
open JointOrderScale JointMixedRegularTest JointDosePower Finset
open JointWeakDeleteMerge (merge)
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {i j : Fin n} {k : Axis} {x e : Space} {V : Finset ↥(senders j)}

theorem ray (off : ∀ l, x ≠ p l) (j : Fin n) :
    ∃ e : Space, ‖e‖ = 1 ∧ transverse e (x-p j) = 0 := by
  let v := x-p j
  have pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (off j))
  refine ⟨‖v‖⁻¹ • v,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
  change v - ⟪‖v‖⁻¹ • v,v⟫ • ‖v‖⁻¹ • v = 0
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,smul_smul,
    show ‖v‖⁻¹ * ‖v‖^2 * ‖v‖⁻¹ = 1 by field_simp,one_smul,sub_self]

theorem direction (q : Fin n → ℝ) (a : ↥(senders j)) (zero : transverse e (x-p j) = 0) :
    transverse e (field p (delta q j a) x) = -side p q x e a.val := by
  have plus := JointMixedImpulse.affine p q (merge q a.val j-q) x 1
  rw [one_smul,add_sub_cancel,one_smul] at plus
  have v := JointWeakDeleteMerge.value p q a.val j x
  rw [plus,add_sub_cancel_left,RaySignedPair.change] at v
  rw [delta,v,map_sub,side]
  simp only [RayEuler.force,Conditioned.WeakSite.source,Electrostatics.weight,
    dist_eq_norm,map_smul,zero,smul_zero,zero_sub]

theorem total (p : Fin n → Space) (q : Fin n → ℝ) (zero : transverse e (x-p j) = 0)
    (root : field p q x = 0) :
    (∑ l : ↥(senders j), side p q x e l.val) = 0 ∧
    (∑ l : ↥(senders j), ‖side p q x e l.val‖) = ∑ l, ‖side p q x e l‖ := by
  have gone : side p q x e j = 0 := by rw [side,map_smul,zero,smul_zero]
  have all : ∑ i, side p q x e i = 0 := by
    rw [← map_zero (transverse e),← root,field,map_sum]
    rfl
  constructor
  · rw [← sum_subtype (s := senders j) (fun _ => Iff.rfl) (side p q x e)]
    have eq := add_sum_erase univ (side p q x e) (mem_univ j)
    rwa [gone,zero_add,all] at eq
  rw [← sum_subtype (s := senders j) (fun _ => Iff.rfl) (fun l => ‖side p q x e l‖)]
  have eq := add_sum_erase univ (fun l => ‖side p q x e l‖) (mem_univ j)
  rwa [gone,norm_zero,zero_add] at eq

theorem balance {α : Type*} [Fintype α] [DecidableEq α] (f : α → Space) (S : Finset α)
    (zero : ∑ i, f i = 0) (few : (Sᶜ).card ≤ 1) :
    ∑ i, ‖f i‖ ≤ 2*∑ i ∈ S, ‖f i‖ := by
  have low : ∑ i ∈ Sᶜ, ‖f i‖ ≤ ‖∑ i ∈ Sᶜ, f i‖ := by
    rcases Sᶜ.eq_empty_or_nonempty with h|ne
    · simp [h]
    obtain ⟨a,r⟩ := card_eq_one.mp (le_antisymm few (card_pos.mpr ne))
    rw [r,sum_singleton,sum_singleton]
  rw [← sum_add_sum_compl S f,add_eq_zero_iff_neg_eq] at zero
  rw [← zero,norm_neg] at low
  rw [← sum_add_sum_compl S (fun i => ‖f i‖),two_mul]
  exact add_le_add le_rfl (low.trans (norm_sum_le ..))

variable [NeZero n]

theorem lower (root : Equilibrium p q x) (sp : 0 < slope p q x)
    (quiet : |(J p q x).det| ≤ tol (3*m+40)*slope p q x^3)
    (bright : Visible p q (merge q i j) k m x) (many : n ≤ V.card+2) :
    tol (3*m+42)*(gap p x*slope p q x) < JointBatchScale.mass p q j x V := by
  obtain ⟨e,he,zero⟩ := ray root.1 j
  obtain ⟨nil,sum⟩ := total p q zero root.2
  have hi := JointBatchBeam.spread root.1 sp quiet bright he
  rw [← sum] at hi
  have small : (Vᶜ).card ≤ 1 := by
    rw [card_compl,Fintype.card_coe,JointMixedStar.count]
    omega
  have cut := hi.trans_le (balance _ V nil small)
  have le : ∑ a ∈ V, ‖side p q x e a.val‖ ≤ 2*JointBatchScale.mass p q j x V := by
    rw [JointBatchScale.mass,mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [← norm_neg,← direction q a zero]
    exact (projection he _).trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num))
  rw [JointOrderPivot.half,JointOrderPivot.half]
  linarith only [cut,le]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchRadial
