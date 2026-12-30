import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCompanions
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointAdaptive
import Max.Hypotheses.PolyMax.Challenge.Neutral.Maximum

/-! # A simultaneous obstruction on actual maximizing arrays

The new observations cost no extra sites. Neither neutral inputs nor
copied strict records enter the selection. For every allowed list of
directions, windows and transfers, the same large collection of starts
feeds all chosen columns. A different experiment can choose different
directions, assignments and retained subsets of this one fixed array.
A fixed family of test spaces and any finite base sample are permitted.
The choice of a test, a restricted sample and the particular rows
meeting that test can come after the assignments are made.
Each column retains the full regular route bound and the signed
comparison for every cone, including after passing to companions.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWitness

open Electrostatics RaySurface JointScreen JointRows JointPicking JointColumns JointPacking
open RaySignedPlan JointExponent Set MeasureTheory SignSpread SignSpread.DeleteWitness
open SignSpread.ArcJoint SignSpread.ArcRate JointCompanions Challenge Filter

set_option autoImplicit false
noncomputable section

open scoped ENNReal Classical

variable {κ ι : Type} {n l d b : ℕ} [NeZero n] {C D : ℝ}
  {A : Table n} {π : κ → ι → Plan n l} {I : Finset κ} {U : Finset Space}
  {Y : κ → Set Plane} {a : κ → Plane} {g : κ → Space → Space}

def Replay (A : Table n) (d b : ℕ) (D : ℝ) : Prop :=
  let L := bits n d
  let e := Rates.depth n d
  0 < L ∧ ∀ m : ℕ, 0 < m → m ≤ 2^L → ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 2^L →
    ∀ l : ℕ, ∀ π : Fin m → ι → Plan n l, ∀ Y : Fin m → Set Plane,
      (∀ j, Large L (Y j)) → ∀ (B : Finset Space) (F : ℕ → JointSpan.Tests),
       (∀ r, FiniteDimensional ℝ (F r)) → ∃ U ⊆ A.T, ∃ a g,
        A.T.card ≤ 2^(e/4) + U.card ∧ 2^(e/2) < U.card ∧
        Bundle A.p A.q π L b D (previous A) Y Finset.univ U a g ∧
        Richer A d Finset.univ U g ∧ JointCharge.Charged A.p A.q F B Finset.univ U g

theorem net (hn : 2 ≤ n) (h : Hard A d) : (∑ i, A.q i) ≠ 0 := by
  intro zero
  have bound := Neutral.isolated_le_maximum h.1.inj h.1.active zero
  rw [← (isolated_equilibria_finite A.p A.q).1.cast_ncard_eq,
    show (isolatedLocus A.p A.q).ncard = maxCount n from h.2.1,ENat.coe_le_coe] at bound
  exact (Neutral.upper hn).not_ge bound

theorem many (e m r : ℕ) (pos : 0 < e) (big : 2^e < m) (loss : m ≤ 2^(e/4)+r) :
    2^(e/2) < r := by
  have a : 2^(e/4) ≤ 2^(e/2) := Nat.pow_le_pow_right (by decide) (by omega)
  have b : 2^(e/2)*2 ≤ 2^e := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem replay (hc : RayFoldPhysical.Constants C b) (hD : RayClusterModel.Constants D)
    (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ A : Table n, Hard A d → Replay A d b D := by
  filter_upwards [JointRatePlan.afford hd b,JointRoom.available hd,ArcRate.pay hd,
    eventually_ge_atTop 2] with n sizes prices funds hn
  intro inst A h
  have reg (x) (hx : x ∈ A.T) : Nondegenerate A.p A.q x := (h.2.2.2.2.2.2.2 x hx).1
  refine ⟨lt_of_lt_of_le (by decide : 0 < 2) sizes.1,?_⟩
  intro m pos count ι idx size l π Y good B F fd
  let I := Finset.univ (α := Fin m)
  have ct : I.card ≤ 2^(bits n d) := by simpa [I] using count
  have live : I.Nonempty := ⟨⟨0,pos⟩,Finset.mem_univ _⟩
  obtain ⟨U,sub,a,g,len,t,paid⟩ := JointAdaptive.batch hc hD h.1.inj h.1.active (net hn h)
    reg π (sizes.2.2 _ size) good (show (previous A).Countable from countable_range _) I B fd
  have loss := (Nat.mul_le_mul_right _ ct).trans (removed sizes.1 sizes.2.1)
  have room := len.trans (Nat.add_le_add_right loss U.card)
  have dep : 0 < Rates.depth n d := by
    have hh := sizes.1
    unfold JointExponent.bits at hh
    omega
  exact ⟨U,sub,a,g,room,many _ _ _ dep h.2.2.2.1 room,t,
    JointCompanions.rich h (ArcRate.rich h funds) sub len t live (prices _ ct),paid⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWitness
