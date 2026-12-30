import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceDetection
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceClock
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceBudget
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceTrim
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTraverse

/-! # Spatial sparsity at an arbitrary physical observation time

The pricing argument applies to any pair of valid chart tests on
the repeated interval. The reference population can be any finite
collection of trajectories. Compactness and connectivity are needed
only on the subcollection actually charged.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceObserved

open Set JointMixedForm JointMixedTraverse JointMixedSandwich
  JointSlicePanel JointSliceNetwork JointSliceCharge JointSliceChange
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {S : Region Space}

theorem compact (k : ℕ) (cp : IsCompact S) (time : Within S) : IsCompact (pull k S) := by
  have ct : Continuous (fun z : Point => (clock k z.1,z.2)) :=
    ((JointSliceClock.continuous k).comp continuous_fst).prodMk continuous_snd
  refine ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (cp.image continuous_snd)).of_isClosed_subset
    (cp.isClosed.preimage ct) (fun z hz => ?_)
  exact ⟨Ioo_subset_Icc_self (within time k z hz),⟨(clock k z.1,z.2),hz,rfl⟩⟩

theorem price {α : Type*} (M : ℕ) :
    ∃ K : ℕ, ∀ {n d b v : ℕ} [NeZero n] {p : Fin n → Space} {A B : Region Space}
      {Y : ℝ → Set Space} {T : Finset α} {C : α → Region Space} {k : ℕ},
      Detects p (pull b A) (pull b B) d → Within A →
      (∀ z ∈ A, z.2 ∈ Y z.1) → (∀ z ∈ B, z.2 ∈ Y z.1) →
      2*(d+6)+2 ≤ M*v → 2^b ≤ v → v ≤ 2*2^b →
      (∀ a ∈ T, IsCompact (C a)) → (∀ a ∈ T, IsPreconnected (C a)) →
      (∀ a ∈ T, ∃ x, (0,x) ∈ C a) → (∀ a ∈ T, window (C a) OpenTime ⊆ A) →
      (∀ a ∈ T, ∃ w ∈ C a, w.1 ∈ OpenTime ∧ population T C Y w ≤ k) →
      T.card ≤ K*n^3*v^9*k := by
  obtain ⟨N,det⟩ := JointSliceDetection.family
  refine ⟨JointSliceBudget.factor N M,?_⟩
  intro n d b v _ p A B Y T C k h time inner outer deg low high cp con start all few
  rcases T.eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨J,S,w,sub,iv,sc,sa,o⟩ := JointSliceTrim.trim ne cp con start all
    (fun _ _ _ hz => inner _ hz) few
  obtain ⟨F,P,size,fit,enter,out⟩ := det h (compact b sc fun z hz => time _ (sa hz))
    (fun z hz => sa hz)
  have pay := JointSliceChange.count P (by omega) fit (JointSliceClock.many b) iv sub
    (fun z hz => enter hz) (fun z hz => outer (clock b z.1,z.2) (out hz)) o
  rw [Fintype.card_coe,Fintype.card_fin] at pay
  exact JointSliceBudget.pay (NeZero.pos n)
    (lt_of_lt_of_le (by positivity : 0 < 2^b) low) size deg low high pay

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceObserved
