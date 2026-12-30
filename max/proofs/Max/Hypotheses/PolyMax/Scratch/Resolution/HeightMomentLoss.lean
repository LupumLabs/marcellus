import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentBox
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightTail

/-! # Quadratic loss of a transverse cluster

An M-point sample of regular roots in the doubled-depth g box costs
at least g·M(M−1)/2 − (9n+43)M bits of absolute relative determinant
loss beyond the shared height overhead. This is an order-statistic
bound, with no uniform regularity assumption on unselected points.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentLoss

open Electrostatics LiftProject BranchChartPlane HeightMomentBox Finset

set_option autoImplicit false
noncomputable section

variable {n C L g : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {c e : Space} {B : Space →L[ℝ] Space} {T : Finset Space}

def loss (n C : ℕ) (r : ℝ) :=
  Nat.findGreatest (fun K => (2:ℝ)^(K+6*n+12) * r ≤ 1) C

theorem low {r : ℝ} (pos : loss n C r ≠ 0) :
    (2:ℝ)^(loss n C r+6*n+12) * r ≤ 1 :=
  Nat.findGreatest_of_ne_zero rfl pos

theorem high {r : ℝ} {k : ℕ} (cap : k ≤ C) (lt : loss n C r < k) :
    1 ≤ (2:ℝ)^(k+6*n+12) * r :=
  (lt_of_not_ge (Nat.findGreatest_is_greatest
    (P := fun K => (2:ℝ)^(K+6*n+12)*r ≤ 1) lt cap)).le

theorem size (reg : ∀ x ∈ T, Nondegenerate p q x) : T.card ≤ 2^(3*(3+n)) := by
  have c := isolated_equilibria_finite p q
  have bd := Set.encard_mono (HeightTail.subset (s := (T : Set Space)) reg)
  rw [Set.encard_coe_eq_coe_finsetCard, ← c.1.cast_ncard_eq, ENat.coe_le_coe] at bd
  rw [pow_mul, show (2:ℕ)^3 = 8 by decide]
  simpa only [Fintype.card_fin] using bd.trans c.2

variable [NeZero n]

/-- Every nonempty subsample has at least one expensive point. -/
theorem worst (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (inv : Inverse p q c e L B) (reg : ∀ x ∈ T, Nondegenerate p q x)
    (close : ∀ x ∈ T, near p c L g x) (cap : g*T.card ≤ C) (ne : T.Nonempty) :
    ∃ x ∈ T, g*(T.card-1) ≤ loss n C |relative p q x| + (9*n+43) := by
  let K := g*(T.card-1) - (9*n+43)
  have cut : K ≤ C := (Nat.sub_le _ _).trans
    ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans cap)
  by_contra! no
  obtain ⟨z,hz⟩ := ne
  have price : K+6*n+12+22+3*(3+n) ≤ g*(T.card-1) := by
    unfold K
    have := no z hz
    omega
  have good (x) (hx : x ∈ T) : 1 ≤ (2:ℝ)^(K+6*n+12) * |relative p q x| := by
    apply high cut
    unfold K
    have := no x hx
    omega
  have few := HeightMomentBox.count live root inv (fun x hx => (reg x hx).1)
    close good (size reg) price
  have := card_pos.mpr ⟨z,hz⟩
  omega

theorem square (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (inv : Inverse p q c e L B) (reg : ∀ x ∈ T, Nondegenerate p q x)
    (close : ∀ x ∈ T, near p c L g x) (cap : g*T.card ≤ C) :
    g*T.card^2 ≤ 2*(∑ x ∈ T, loss n C |relative p q x|) + (g+2*(9*n+43))*T.card := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with eq|ne
    · simp [eq]
    obtain ⟨x,hx,le⟩ := worst live root inv reg close cap ne
    have sub := erase_subset x T
    have prev := ih (T.erase x) (erase_ssubset hx) (fun y hy => reg y (sub hy))
      (fun y hy => close y (sub hy)) ((Nat.mul_le_mul_left _ (card_le_card sub)).trans cap)
    have cards : T.card = (T.erase x).card + 1 := (card_erase_add_one hx).symm
    rw [cards,Nat.add_sub_cancel] at le
    rw [← add_sum_erase _ _ hx,cards]
    nlinarith only [prev,le]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentLoss
