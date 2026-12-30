import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetCost
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicPrice

/-! # Arithmetic cost of a family of shared first-n tests

Let 2^b bound the sum of squared transverse widths over the charts.
The height cost H is n+⌈log₂ h⌉+4⌈log₂ n⌉+32. The count exponent is
max(b+⌈log₂ n⌉, ⌈(H+b−G)/2⌉)+7. The same determinant budget serves
all the charts, even if their balls overlap. At ordinary radii G = 0
the exponent is at least n/2 before all other charges. At G ≥ H the
axial term is absorbed. This last conclusion requires radii smaller
by a factor 2^(2^G−1), far beyond an ordinary geometric discount.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetPrice

open Electrostatics LiftInteger LiftProject HeightAdaptiveJetCost Finset

set_option autoImplicit false
noncomputable section

variable {n h b G : ℕ} {a : Fin n → Fin 3 → ℤ} {u : Fin n → ℤ} {S : Set Space}

def height (n h : ℕ) := n + Nat.clog 2 h + 4*Nat.clog 2 n + 32

def budget (n h b G : ℕ) :=
  max (b + Nat.clog 2 n) ((height n h + b + 1 - G)/2)

def cut (n h b G : ℕ) := budget n h b G + G - b

def price (n h b G : ℕ) := budget n h b G + 7

theorem lower (n h b : ℕ) : (n+1)/2+7 ≤ price n h b 0 := by
  unfold price budget height
  omega

theorem deep (extra : height n h ≤ G) : price n h b G = b + Nat.clog 2 n + 7 := by
  unfold price budget
  omega

theorem below (cells : b+Nat.clog 2 n+8 ≤ n) (joint : height n h+b+16 ≤ 2*n+G) :
    price n h b G < n := by
  unfold price budget
  omega

theorem balance (n h b G : ℕ) :
    2^b*lists G (cut n h b G) + h*2^HeightCube.scale n / 2^cut n h b G ≤
      2^price n h b G := by
  let e := budget n h b G + 6
  have left : 2^b*lists G (cut n h b G) ≤ 2^e := by
    rw [lists,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold e cut budget; omega)
  have right : h*2^HeightCube.scale n / 2^cut n h b G ≤ 2^e := by
    apply Nat.div_le_of_le_mul
    apply (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) h)).trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by
      unfold e cut budget HeightCube.scale height
      omega)
  refine (Nat.add_le_add left right).trans_eq ?_
  rw [← mul_two,← pow_succ]
  rfl

theorem count (data : HeightData.Data a u h) (live : ∃ i, u i ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges u) x)
    (ready : ∀ t, Nat.clog 2 n ≤ t → G ≤ t → ∀ T : Finset Space,
      (∀ x ∈ T, x ∈ S) →
      (∀ x ∈ T, 1 ≤ (2:ℝ)^precision n t * |relative (sites a) (charges u) x|) →
        T.card ≤ 2^b*lists G t) :
    S.encard ≤ 2^price n h b G := by
  classical
  rw [← Nat.cast_ofNat (n := 2),← Nat.cast_pow]
  apply HeightAnnulusReal.finite_test
  intro U sub
  let t := cut n h b G
  let good (x) := 1 ≤ (2:ℝ)^precision n t * |relative (sites a) (charges u) x|
  have base : Nat.clog 2 n ≤ t := by unfold t cut budget; omega
  have deep : G ≤ t := by unfold t cut budget; omega
  have high := ready t base deep (U.filter good)
    (fun x hx => sub x (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)
  have low := BranchHarmonicPrice.tail data live (r := t) (T := U.filter fun x => ¬good x)
    (fun x hx => reg x (sub x (mem_filter.mp hx).1))
    (fun _ hx => le_of_not_ge (mem_filter.mp hx).2)
  rw [← card_filter_add_card_filter_not (s := U) good]
  exact (Nat.add_le_add high low).trans (balance n h b G)

variable [NeZero n]

theorem family (data : HeightData.Data a u h) (live : ∃ i, u i ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges u) x)
    {ι : Type} [Fintype ι] (z : ι → Packet (sites a) (charges u))
    (hit : ∀ x ∈ S, ∃ i, (z i).covers G x) (pay : ∑ i, (z i).weight ≤ 2^b) :
    S.encard ≤ 2^price n h b G := by
  apply count data live reg
  intro t base small T sub low
  exact (cover z (fun x hx => (reg x (sub x hx)).1)
    (fun x hx => hit x (sub x hx)) low base small).trans (Nat.mul_le_mul_right _ pay)

theorem single (data : HeightData.Data a u h) (live : ∃ i, u i ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges u) x)
    (z : Packet (sites a) (charges u)) (hit : ∀ x ∈ S, z.covers G x) :
    S.encard ≤ 2^price n h (2 * (Nat.clog 2 n + 1)) G := by
  apply family data live reg (fun _ : Unit => z) (fun x hx => ⟨(),hit x hx⟩)
  simp only [Fintype.sum_unique,Nat.mul_comm 2 (Nat.clog 2 n+1),pow_mul]
  apply z.limit.trans
  rw [pow_succ 2 (Nat.clog 2 n),mul_comm 2 n]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) n)) _

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetPrice
