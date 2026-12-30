import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedSlots
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedArea

/-! # A list of competing signed transports

Every plan may reuse labels and may contain any finite number of edges.
One plan can encode a complete disjoint matching. The list is fixed
across space. At each point the best transport, comparison scale and
anchor are chosen independently, without a measurable selection.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedList

open Electrostatics RaySignedPlan RaySignedMenu RaySignedFee RaySignedOrders RayAtlas Finset
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {ι : Type} {n l : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {B : ℝ} {i j : Fin n}

def remain (q : Fin n → ℝ) (T : Plan n l) := q - add 0 T

theorem total (q : Fin n → ℝ) (T : Plan n l) : add (remain q T) T = q := by
  funext i
  simp [add,remain]

abbrev Index (n : ℕ) (ι : Type) := Choice n ⊕ (ι × RayDipoleMenu.Slot n)

def menu (p : Fin n → Space) (q : Fin n → ℝ) (R : ι → Plan n l) (i : Fin n) :
    Index n ι → ℝ :=
  Sum.elim (joined p q i) fun a =>
    adjust (RaySignedSlots.lengths p (remain q (R a.1)) (R a.1) i a.2)

theorem positive (p : Fin n → Space) (q : Fin n → ℝ) (R : ι → Plan n l)
    (i : Fin n) (a : Index n ι) : 0 < menu p q R i a := by
  cases a
  · exact valid ..
  exact RaySignedMenu.positive _

variable [NeZero n] [Fintype ι]

theorem dominates (p : Fin n → Space) (q : Fin n → ℝ) (R : ι → Plan n l) (x : Space) :
    RaySignedFee.weight p q (joined p q) x ≤ RaySignedFee.weight p q (menu p q R) x := by
  apply sup'_le _ _ _
  exact fun a _ => slot p q (menu p q R) a.1 (.inl a.2) x

theorem paid (h : x ∈ Domain p q) (R : ι → Plan n l) (a : ι)
    (lay : RaySplit.Layout p x (p i) (RayLengths.group p i j)) (one : 1 ≤ B)
    (budget : Budget p (remain q (R a)) (R a) x (p i) (RayLengths.group p i j)
      (B * ‖field p q x‖)) :
    (ENNReal.ofReal B ^ 2)⁻¹ ≤ RaySignedFee.weight p q (menu p q R) x := by
  have h' : x ∈ Domain p (add (remain q (R a)) (R a)) := by rw [total]; exact h
  have fit := RaySignedSlots.paid (L := menu p q R) h'
    (fun _ k => ⟨.inr (a,k),rfl⟩) lay one (by rw [total]; exact budget)
  rwa [total] at fit

theorem complete (h : x ∈ Domain p q) (R : ι → Plan n l) (a : ι)
    (lay : RaySplit.Layout p x (p i) (RayLengths.group p i j))
    (budget : Budget p (remain q (R a)) (R a) x (p i) (RayLengths.group p i j)
      ‖field p q x‖) : RaySignedFee.weight p q (menu p q R) x = 1 := by
  apply le_antisymm (upper ..)
  simpa using paid h R a lay (le_refl 1) (by rwa [one_mul])

theorem smaller {m : ℕ} {z : Fin m → Space} (s : Level.Sample p q 0 z)
    (A : Atlas (RayReached.ends s)) (R : ι → Plan n l) (L b : ℕ) (D : ℝ) :
    RaySignedArea.rest s A (menu p q R) L b D ≤ RayFoldLoss.rest s A L b D := by
  apply le_trans _ (RaySignedArea.stronger s A L b D)
  exact MeasureTheory.lintegral_mono fun x => tsub_le_tsub_left (dominates p q R x) _

omit [NeZero n] in
theorem identity (n L b : ℕ) (ι : Type) [Fintype ι] :
    RaySignedArea.cost n (Fintype.card (Index n ι)) L b =
      RayFoldLoss.cost n L b + Fintype.card ι * RayDipoleMenu.price n := by
  rw [← RaySignedArea.same_price,← RayDipoleMenu.cast]
  simp only [RaySignedArea.cost,Index,Fintype.card_sum,Fintype.card_prod,RayGaugeArea.price]
  ring

theorem actual {m b : ℕ} {z : Fin m → Space} {C D : ℝ}
    (hc : RayFoldPhysical.Constants C b) (hd : RayClusterModel.Constants D) (L : ℕ)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (live : (∑ i, q i) ≠ 0)
    (s : Level.Sample p q 0 z) (A : Atlas (RayReached.ends s)) (R : ι → Plan n l) :
    let V := RaySignedArea.rest s A (menu p q R) L b D
    V ≤ m ∧ (m : ℝ≥0∞) ≤ n + 2 *
      (↑(RayFoldLoss.cost n L b + Fintype.card ι * RayDipoleMenu.price n) + V) := by
  rw [← identity]
  exact RaySignedArea.actual hc hd L hp hq live s A (positive p q R)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedList
