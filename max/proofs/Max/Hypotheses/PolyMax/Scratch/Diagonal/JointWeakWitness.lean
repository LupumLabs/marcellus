import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakBatch
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakCommon

/-! # The comparison is available on every column of a common witness

The scale and the finite rational family depend only on the field and
the requested rate. Choose these before the number of observations,
the windows, or any adaptive exclusions. Every selected assignment has
a usable terminal on every retained row. This conclusion does not
require a unique incoming start at a singular point.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakWitness

open Electrostatics RaySurface JointPicking JointColumns JointPacking JointBitBudget JointExponent
open RaySignedPlan SignSpread SignSpread.DeleteWitness SignSpread.ArcJoint SignSpread.ArcRate
open JointCompanions JointWeakUse JointWeakBatch JointWeakFloor JointPathCell
open Filter Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {κ ι : Type} {n d b l : ℕ} [NeZero n] {C D τ : ℝ} {A : Table n}
  {M : Menu n} {π : κ → ι → Plan n l} {I : Finset κ} {U : Finset Space}
  {Y : κ → Set Plane} {a : κ → Plane} {g : κ → Space → Space}

def Reached (A : Table n) (τ : ℝ) (L : ℕ) (M : Menu n) (I : Finset κ)
    (U : Finset Space) (a : κ → Plane) (g : κ → Space → Space) :=
  ∀ j ∈ I, ∀ x ∈ U, (∃ k, Checked A.p A.q τ (cut L) M k (g j x)) ∧
    ∀ z ∈ A.T, confined A L z x (a j) ∧ g j x ∈ basin A L z

theorem reached (h : Hard A d) (hl : 4 ≤ bits n d) (sub : U ⊆ A.T)
    (t : Bundle A.p A.q π (bits n d) b D (previous A) Y I U a g)
    (s : Secure A.p A.q τ (bits n d) M I U a) :
    Reached A τ (bits n d) M I U a g := by
  intro j hj x hx
  have col := t.runs j hj
  exact ⟨JointWeakWindow.terminal col.actual (fun y hy => (s j hj y hy).2.2.2) hx,
    fun _ hz => chosen h hl hz sub col hx⟩

def Replay (A : Table n) (d b : ℕ) (D : ℝ) : Prop :=
  let L := bits n d
  let e := Rates.depth n d
  4 ≤ L ∧ ∃ τ M, Floor A.p A.q τ ∧ Valid A.p A.q (cut L) M ∧
    ∀ m : ℕ, 0 < m → m ≤ 2^L → ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 2^L →
    ∀ l : ℕ, ∀ π : Fin m → ι → Plan n l, ∀ Y : Fin m → Set Plane,
      (∀ j, Large L (Y j)) → ∀ (B : Finset Space) (F : ℕ → JointSpan.Tests),
       (∀ r, FiniteDimensional ℝ (F r)) → ∃ U ⊆ A.T, ∃ a g,
        A.T.card ≤ 2^(e/4) + U.card ∧ 2^(e/2) < U.card ∧
        Bundle A.p A.q π L b D (previous A) Y Finset.univ U a g ∧
        Richer A d Finset.univ U g ∧ JointCharge.Charged A.p A.q F B Finset.univ U g ∧
        Secure A.p A.q τ L M Finset.univ U a ∧ Reached A τ L M Finset.univ U a g

theorem replay (hc : RayFoldPhysical.Constants C b) (hD : RayClusterModel.Constants D)
    (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ A : Table n, Hard A d → Replay A d b D := by
  filter_upwards [JointWeakAllowance.afford hd b,JointWeakRate.afford hd,
    eventually_small hd b,JointRoom.available hd,ArcRate.pay hd,
    eventually_ge_atTop 2,eventually_ge_atTop (4*(64*d*32))]
    with n pay personal sizes prices funds hn big
  intro inst A h
  have hl : 4 ≤ bits n d := by
    rw [show bits n d = n/(64*d*32) from Nat.div_div_eq_div_mul ..]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr big
  have reg (x) (hx : x ∈ A.T) : Nondegenerate A.p A.q x := (h.2.2.2.2.2.2.2 x hx).1
  have net := JointWitness.net hn h
  obtain ⟨τ,floor⟩ := exists_floor h.1.inj h.1.active net
  obtain ⟨M,models⟩ := menu A.p A.q (cut (bits n d))
  refine ⟨hl,τ,M,floor,models,?_⟩
  intro m pos count ι idx size l π Y good B F fd
  let I := Finset.univ (α := Fin m)
  have ct : I.card ≤ 2^(bits n d) := by simpa [I] using count
  have live : I.Nonempty := ⟨⟨0,pos⟩,Finset.mem_univ _⟩
  obtain ⟨U,sub,a,g,len,t,paid,s⟩ := batch hc hD h.1.inj h.1.active net reg π hn
    (by omega) floor models personal (pay _ size) good
    (show (previous A).Countable from countable_range _) I B fd
  have bound := (Nat.mul_le_mul_right _ ct).trans (removed sizes.1 sizes.2.1)
  have room := len.trans (Nat.add_le_add_right bound U.card)
  have dep : 0 < Rates.depth n d := by unfold bits at hl; omega
  exact ⟨U,sub,a,g,room,JointWitness.many _ _ _ dep h.2.2.2.1 room,t,
    JointCompanions.rich h (ArcRate.rich h funds) sub len t live (prices _ ct),paid,s,
    reached h hl sub t s⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakWitness
