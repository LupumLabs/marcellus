import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchMerge
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchTarget

/-! # Vote once and pay the rim only on the winning array

The final matching may use just the successful starts from X.
All chamber extremes are still computed in the original T.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchChoose

open Electrostatics Challenge JointWeakDeleteGeneric JointMixedStar JointMixedNetwork
open JointBatchProbe JointBatchLimit JointBatchMerge JointBatchPay JointBatchOdds
open JointBatchSupport JointBatchThrough Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m H D A : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {T X : Finset Space} {x : Space} {B : Finset ↥(senders j)}

def Frequent (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (m H : ℕ) (x : Space) :=
  (trials ↥(senders j) n).card ≤ factor H * ((trials ↥(senders j) n).filter
    fun B => Claim p q (send q j B) j m x).card

omit [NeZero n] in
theorem nonempty (j : Fin n) (hn : 8 ≤ n) : (trials ↥(senders j) n).Nonempty := by
  have h : ((univ : Finset ↥(senders j)).powersetCard
      (JointBatchOdds.count n)).Nonempty := by
    rw [← card_pos,card_powersetCard,card_univ,Fintype.card_coe,JointMixedStar.count]
    exact Nat.choose_pos (by unfold JointBatchOdds.count; omega)
  obtain ⟨B,hb⟩ := h
  exact ⟨B,JointBatchOdds.mem.mpr (Or.inl (mem_powersetCard.mp hb).2)⟩

omit [NeZero n] in
theorem sites (hn : 8 ≤ n) (hb : B ∈ trials ↥(senders j) n) :
    4 ≤ (remain j B).card ∧ 4*(remain j B).card ≤ 3*n := by
  rw [(support 0 j B).1]
  have h := JointBatchOdds.mem.mp hb
  unfold JointBatchOdds.count at h
  omega

theorem vote (hn : 8 ≤ n) (inc : X ⊆ T)
    (ok : ∀ x ∈ X, Frequent p q j m H x) :
    ∃ B ∈ trials ↥(senders j) n, X.card ≤ factor H * (hits p q (send q j B) j m T).card :=
  JointBatchVote.select (nonempty j hn) inc
    (fun B => Claim p q (send q j B) j m) ok

theorem covers (hn : 8 ≤ n) (inc : X ⊆ T)
    (ok : ∀ x ∈ X, Frequent p q j (depth n) H x)
    (mass : T.card ≤ D*X.card + A*n^55) :
    JointBatchTarget.Covers p q j T (D*factor H) A := by
  obtain ⟨B,hb,hit⟩ := vote hn inc ok
  obtain ⟨lo,hi⟩ := sites hn hb
  refine ⟨remain j B,send q j B,lo,hi,(support q j B).2,?_⟩
  rw [mul_assoc]
  exact mass.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hit) _)

theorem protect :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
      {X T : Finset Space} {H : ℕ}, 8 ≤ n → Ready p q → Hub q j → X ⊆ T →
      (∀ x ∈ X, Frequent p q j (depth n) H x) →
      ∃ B ∈ trials ↥(senders j) n, 4 ≤ (remain j B).card ∧ 4*(remain j B).card ≤ 3*n ∧
        ∃ (e : Fin (remain j B).card ↪ Fin n) (v : Fin (remain j B).card → ℝ)
          (U : Finset Space), Set.range e = remain j B ∧
          JointWeakDeleteIndex.Regular (p ∘ e) v ∧ U ⊆ X ∧
          X.card ≤ factor H * (U.card + K*n^53) ∧
          ∃ f : U → Space, Function.Injective f ∧ (∀ x, Nondegenerate (p ∘ e) v (f x)) ∧
            ∀ x z, Reach p q (pad e v) x.val z ↔ z = f x := by
  obtain ⟨K,pay⟩ := JointBatchPay.common
  refine ⟨216*K,?_⟩
  intro n _ p q j X T H hn r big inc ok
  obtain ⟨B,hb,hits⟩ := vote hn (show X ⊆ X from fun _ hx => hx) ok
  obtain ⟨lo,hi⟩ := sites hn hb
  obtain ⟨e,v,U,eq,reg,sub,le,cert⟩ :=
    pay r big lo (by omega) (support q j B).2 (depth n) T X inc
  exact ⟨B,hb,lo,hi,e,v,U,eq,reg,sub.trans (filter_subset _ _),
    hits.trans (Nat.mul_le_mul_left _ (le.trans (Nat.add_le_add_left
      (JointBatchPay.fee K (NeZero.pos n)) _))),cert⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchChoose
