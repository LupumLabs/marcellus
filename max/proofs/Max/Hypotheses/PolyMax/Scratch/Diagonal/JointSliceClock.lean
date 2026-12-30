import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceChange
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedForm

/-! # Choose the less expensive branch of every quadratic traversal -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceClock

open Set JointMixedForm JointSliceChange
open scoped Classical
set_option autoImplicit false
noncomputable section

private def l (t : ℝ) := (1 - Real.sqrt (1-t))/2
private def r (t : ℝ) := (1 + Real.sqrt (1-t))/2

private theorem branches {t : ℝ} (ht : t ∈ OpenTime) :
    l t ∈ OpenTime ∧ r t ∈ OpenTime ∧ l t < 1/2 ∧ 1/2 < r t ∧
      foldTime (l t) = t ∧ foldTime (r t) = t := by
  have eq := Real.sq_sqrt (sub_nonneg.mpr ht.2.le)
  have pos : 0 < Real.sqrt (1-t) := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  have less : Real.sqrt (1-t) < 1 := by nlinarith [ht.1]
  simp only [l,r,OpenTime,mem_Ioo,foldTime]
  refine ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith,
    by nlinarith,by nlinarith⟩

theorem two : Traversals foldTime 2 := by
  intro B
  let L := B.filter (· < 1/2)
  let R := B.filter fun t => ¬ t < 1/2
  have card : L.card + R.card = B.card := B.card_filter_add_card_filter_not (· < 1/2)
  by_cases small : L.card ≤ R.card
  · refine ⟨l,L.image foldTime,by unfold l; fun_prop,fun _ ht => (branches ht).1,
      fun _ ht => (branches ht).2.2.2.2.1,
      (Nat.mul_le_mul_left 2 Finset.card_image_le).trans (by omega),fun t ht h => ?_⟩
    exact Finset.mem_image.mpr ⟨l t,Finset.mem_filter.mpr ⟨h,(branches ht).2.2.1⟩,
      (branches ht).2.2.2.2.1⟩
  refine ⟨r,R.image foldTime,by unfold r; fun_prop,fun _ ht => (branches ht).2.1,
    fun _ ht => (branches ht).2.2.2.2.2,
    (Nat.mul_le_mul_left 2 Finset.card_image_le).trans (by omega),fun t ht h => ?_⟩
  exact Finset.mem_image.mpr ⟨r t,Finset.mem_filter.mpr ⟨h,(branches ht).2.2.2.1.not_gt⟩,
    (branches ht).2.2.2.2.2⟩

theorem many (k : ℕ) : Traversals (clock k) (2^k) := by
  induction k with
  | zero =>
    exact fun B => ⟨id,B,continuous_id,fun _ h => h,fun _ _ => rfl,by simp,fun _ _ h => h⟩
  | succ k ih =>
    intro B
    obtain ⟨τ,E,ct,mt,it,bd,evt⟩ := two B
    obtain ⟨u,A,cu,mu,iu,ba,eva⟩ := ih E
    refine ⟨τ ∘ u,A,ct.comp cu,mt.comp mu,fun t ht => ?_,?_,
      fun _ ht h => eva _ ht (evt _ (mu ht) h)⟩
    · change clock k (foldTime (τ (u t))) = t
      rw [it _ (mu ht),iu _ ht]
    rw [pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left _ ba).trans bd

theorem continuous (k : ℕ) : Continuous (clock k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih => exact ih.comp (show Continuous foldTime by unfold foldTime; fun_prop)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceClock
