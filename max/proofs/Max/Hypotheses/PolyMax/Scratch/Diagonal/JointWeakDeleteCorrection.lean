import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteFlux

/-! # Exact signed-index correction

Along a directed transfer the receiving strength keeps its sign.
The total charge is constant. At regular interior slices the index
sum is unchanged. At the shortened endpoint it changes by exactly
the sign of the donor.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCorrection

open Electrostatics Index
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips
open JointWeakDeleteSpine JointWeakDeleteGeneric JointWeakDeleteFamily
open JointWeakDeleteIndex JointWeakDeleteRegion

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {t : unitInterval}

theorem keeps {a b : ℝ} (cost : |a| ≤ |b|) (old : b ≠ 0) (live : b+a ≠ 0) :
    orientation (b+a) = orientation b := by
  rcases old.lt_or_gt with neg|pos
  · rw [abs_of_neg neg] at cost
    have h : b+a < 0 := lt_of_le_of_ne (by linarith [le_abs_self a]) live
    simp [orientation,neg,neg.not_gt,h,h.not_gt]
  rw [abs_of_pos pos] at cost
  have h : 0 < b+a := lt_of_le_of_ne (by linarith [neg_le_abs a]) live.symm
  simp [orientation,pos,pos.not_gt,h,h.not_gt]

theorem path (r : Ready p q) (d : Directed q i j) (ht : t < 1) (k : Fin n) :
    orientation (w q (merge q i j) t k) = orientation (q k) := by
  have live := JointWeakDeleteSpine.nonzero r.prepared.active d
    (show t.val ∈ Set.Ico (0:ℝ) 1 from ⟨t.2.1,ht⟩) k
  simp only [w,load,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at live ⊢
  by_cases ki : k = i
  · subst k
    rw [zero q d.ne,zero_sub]
    refine keeps ?_ (r.prepared.active i) ?_
    · rw [abs_mul,abs_neg,abs_of_nonneg t.2.1]
      exact mul_le_of_le_one_left (abs_nonneg _) t.2.2
    rwa [zero q d.ne,zero_sub] at live
  by_cases kj : k = j
  · subst k
    rw [at_target q d.ne,add_sub_cancel_left] at live ⊢
    apply keeps _ (r.prepared.active j) live
    rw [abs_mul,abs_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) t.2.2).trans d.le
  simp [unchanged q ki kj]

theorem interior (r : Ready p q) (d : Directed q i j) (ht : t < 1)
    (reg : Regular p (w q (merge q i j) t)) :
    signed p (w q (merge q i j) t) (all p (w q (merge q i j) t)) =
      signed p q (all p q) := by
  have before := JointWeakDeletePartition.balance r.prepared.inj r.prepared.active
    r.prepared.initial r.net
  have eq : (∑ k, w q (merge q i j) t k) = ∑ k, q k := no_loss q i j t
  have active : ∀ k, w q (merge q i j) t k ≠ 0 :=
    JointWeakDeleteSpine.nonzero r.prepared.active d ⟨t.2.1,ht⟩
  have later := JointWeakDeletePartition.balance r.prepared.inj active reg (eq.trans_ne r.net)
  rw [eq,Finset.sum_congr rfl (fun k _ => path r d ht k)] at later
  exact add_right_cancel (later.trans before.symm)

variable {m : ℕ} {P : Fin (m+1) → Space} {Q : Fin (m+1) → ℝ} {a b : Fin (m+1)}

theorem charges (r : Ready P Q) (d : Directed Q a b) :
    let B := drop P (merge Q a b) a
    (∑ k, orientation (Q k)) = orientation (Q a) + ∑ k, orientation (B.2 k) := by
  dsimp only
  rw [Fin.sum_univ_succAbove _ a]
  apply congrArg (orientation (Q a) + ·)
  refine Finset.sum_congr rfl fun k _ => ?_
  change orientation (Q (a.succAbove k)) = orientation (merge Q a b (a.succAbove k))
  by_cases kb : a.succAbove k = b
  · rw [kb,at_target Q d.ne,keeps d.le (r.prepared.active b) (r.active a b)]
  rw [unchanged Q (a.succAbove_ne k) kb]

theorem endpoint (r : Ready P Q) (d : Directed Q a b) :
    let B := drop P (merge Q a b) a
    signed B.1 B.2 (all B.1 B.2) - signed P Q (all P Q) = orientation (Q a) := by
  let B := drop P (merge Q a b) a
  have good := JointWeakDeleteActual.legal r.prepared.inj r.prepared.active r.net
    d.ne (r.active a b) (r.endpoint a b)
  have before := JointWeakDeletePartition.balance r.prepared.inj r.prepared.active
    r.prepared.initial r.net
  have eq := JointWeakDeleteOrientation.mass P Q d.ne
  have aft := JointWeakDeletePartition.balance (p := B.1) (q := B.2) good.injective good.active
    good.regular (eq.trans_ne r.net)
  change signed B.1 B.2 (all B.1 B.2) - _ = _
  have delta : (∑ k, orientation (Q k)) = orientation (Q a) + ∑ k, orientation (B.2 k) :=
    charges r d
  rw [delta] at before
  rw [show (∑ k, B.2 k) = _ from eq] at aft
  linarith only [before,aft]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCorrection
