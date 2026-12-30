import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCover
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRate

/-! # A common bias experiment surviving adaptive algebraic covers

The covers can be chosen after all positions are recorded. On each
surviving direction every selected placement of every retained start
misses the entire cover. No new start or direction is chosen in reply.
This does not preclude a different cover for each individual direction,
and does not control any positive thickness around these sets.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointEscape

open Electrostatics RaySurface JointScreen JointRows JointPicking JointColumns JointPacking
open RaySignedPlan JointExponent Set MeasureTheory SignSpread SignSpread.DeleteWitness
open SignSpread.ArcJoint SignSpread.ArcRate JointCompanions Challenge Filter
open JointCover JointWitness JointPolynomial JointCharge

set_option autoImplicit false
noncomputable section

open scoped ENNReal Classical

variable {ι : Type} {n l d b k L : ℕ} {C D : ℝ}

/-- Even some exponential costs fit. The common scale is fixed before the experiment. -/
theorem cost {r : ℕ} (hl : 24 ≤ L) (hk : k ≤ 2^(L/16)) (hr : r ≤ 2^(L/16)) :
    k * (r+3)^3 ≤ 2^(L/2) := by
  have hs : 1 ≤ 2^(L/16) := Nat.one_le_pow _ _ (by decide)
  have a : r+3 ≤ 2^(L/16+2) := by rw [pow_add]; omega
  apply (Nat.mul_le_mul hk (Nat.pow_le_pow_left a 3)).trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def Survive (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ)
    (U : Finset Space) (g : Fin (2^L) → Space → Space) : Prop :=
  ∀ k ≤ 2^(L/16), ∀ r ≤ 2^(L/16), ∀ T : Fin k → Set Space,
    (∀ i, Cheap p q r (T i)) →
    ∃ J : Finset (Fin (2^L)), 6 * 2^L ≤ 2^(L/2) + 6*J.card ∧
      ∀ j ∈ J, ∀ x ∈ U, ∀ i, g j x ∉ T i

theorem survive {p : Fin n → Space} {q : Fin n → ℝ} {B U : Finset Space}
    {g : Fin (2^L) → Space → Space} (hl : 24 ≤ L)
    (h : Charged p q tests B Finset.univ U g) : Survive p q L U g := by
  intro k hk r hr T ok
  obtain ⟨J,_,le,away⟩ := many h ok
  rw [Finset.card_univ,Fintype.card_fin,Fintype.card_fin] at le
  exact ⟨J,le.trans (Nat.add_le_add_right (cost hl hk hr) _),away⟩

variable [NeZero n] {A : Table n}

def Run (A : Table n) (d b : ℕ) (D : ℝ) : Prop :=
  let L := bits n d
  let e := Rates.depth n d
  ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 2^L → ∀ l : ℕ,
    ∀ π : Fin (2^L) → ι → Plan n l, ∀ Y : Fin (2^L) → Set Plane,
    (∀ j, Large L (Y j)) → ∀ B : Finset Space, ∃ U ⊆ A.T, ∃ a g,
      A.T.card ≤ 2^(e/4) + U.card ∧ 2^(e/2) < U.card ∧
      Bundle A.p A.q π L b D (previous A) Y Finset.univ U a g ∧
      Richer A d Finset.univ U g ∧ Charged A.p A.q tests B Finset.univ U g ∧
      Survive A.p A.q L U g

theorem run (h : Replay A d b D) (hl : 24 ≤ bits n d) : Run A d b D := by
  intro ι inst few l π Y good B
  obtain ⟨U,sub,a,g,loss,big,t,r,charged⟩ :=
    h.2 _ (by positivity) le_rfl _ few _ π Y good B tests fd
  exact ⟨U,sub,a,g,loss,big,t,r,charged,survive hl charged⟩

omit [NeZero n] in
theorem necessary (hc : RayFoldPhysical.Constants C b) (hD : RayClusterModel.Constants D)
    (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, DeleteRate.Jump n d →
      ∃ hn : 0 < n, letI : NeZero n := ⟨hn.ne'⟩
        ∃ A : Table n, ∃ k, Hard A d ∧ DeleteThree.Uniform A d k ∧ Run A d b D := by
  filter_upwards [JointRate.necessary hc hD hd,eventually_ge_atTop (24*(64*d*32))]
    with n need huge jump
  obtain ⟨k,hn,A,h,same,rep⟩ := need jump
  letI : NeZero n := ⟨hn.ne'⟩
  refine ⟨hn,A,k,h,same,run rep ?_⟩
  unfold bits Rates.depth
  rw [Nat.div_div_eq_div_mul]
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr huge

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointEscape
