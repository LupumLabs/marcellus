import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusReal
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicPrice

/-! # Paying the arithmetic tail after covering the annuli

The real estimate charges no factor for the number of dyadic scales.
The joint determinant-loss estimate still pays h for a bit bound h on
the integer array. Splitting at one precision therefore gives a leading
exponent (n + ⌈log₂ h⌉ + 3L + ⌈log₂(L+1)⌉)/2, up to rounding, a constant
and 4⌈log₂ n⌉. The input may use any local derivative test for which the
same real estimate is known.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusPrice

open Electrostatics HeightAnnulusCover LiftInteger LiftProject Finset

set_option autoImplicit false
noncomputable section

variable {n L h t : ℕ} {a : Fin n → Fin 3 → ℤ} {u : Fin n → ℤ}
  {T : Finset Space} {S : Set Space}

def fee (L : ℕ) := 3*L + Nat.clog 2 (L+1)

def base (n h L : ℕ) := (n + Nat.clog 2 h + fee L + 1)/2

def cut (n h L : ℕ) := base n h L - fee L

def price (n h L : ℕ) := base n h L + 4*Nat.clog 2 n + 96

theorem cells (hn : 0 < n) (L t : ℕ) :
    cost n L (2^t+6*n+12) ≤ 2^(fee L + t + 3*Nat.clog 2 n + 95) := by
  have a : 9*n^2 ≤ 2^(4 + 2*Nat.clog 2 n) := by
    rw [pow_add,Nat.mul_comm 2,pow_mul]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  have b : 2*HeightAnnulusCases.depth L+1 ≤ 2^(7+Nat.clog 2 (L+1)) := by
    rw [pow_add]
    unfold HeightAnnulusCases.depth
    have := Nat.le_pow_clog (by decide : 1 < 2) (L+1)
    omega
  have d : HeightAnnulusBands.price (2^t+6*n+12) ≤ 2^(t+Nat.clog 2 n+9) := by
    rw [pow_add,pow_add]
    unfold HeightAnnulusBands.price
    have le := Nat.le_pow_clog (by decide : 1 < 2) n
    have hi : n ≤ 2^t*2^Nat.clog 2 n := le.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have lo : 2^t ≤ 2^t*2^Nat.clog 2 n := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  unfold cost HeightAnnulusBands.short HeightAnnulusBands.grid
  apply (Nat.mul_le_mul a (Nat.mul_le_mul b (Nat.mul_le_mul_left _ d))).trans_eq
  rw [← pow_add,← pow_add,← pow_add]
  congr 1
  unfold fee
  omega

theorem balance (hn : 0 < n) (room : fee L ≤ n + Nat.clog 2 h) :
    cost n L (2^cut n h L+6*n+12) + h*2^HeightCube.scale n / 2^cut n h L ≤
      2^price n h L := by
  let e := base n h L + 4*Nat.clog 2 n + 95
  have first : cost n L (2^cut n h L+6*n+12) ≤ 2^e :=
    (cells hn _ _).trans (Nat.pow_le_pow_right (by decide)
      (by unfold e cut base; omega))
  have second : h*2^HeightCube.scale n / 2^cut n h L ≤ 2^e := by
    apply Nat.div_le_of_le_mul
    apply (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) h)).trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold e cut base HeightCube.scale; omega)
  refine (Nat.add_le_add first second).trans_eq ?_
  rw [← mul_two,← pow_succ]
  rfl

theorem count (data : HeightData.Data a u h) (live : ∃ i, u i ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges u) x)
    (chart : ∀ K, ∀ T : Finset Space, (∀ x ∈ T, x ∈ S) →
      (∀ x ∈ T, 1 ≤ (2:ℝ)^K * |relative (sites a) (charges u) x|) → T.card ≤ cost n L K) :
    S.encard ≤ 2^price n h L := by
  classical
  by_cases room : fee L ≤ n + Nat.clog 2 h
  · have hn := Nat.zero_lt_of_lt live.choose.isLt
    rw [← Nat.cast_ofNat (n := 2),← Nat.cast_pow]
    apply HeightAnnulusReal.finite_test
    intro U sub
    let t := cut n h L
    let good (x) := 1 ≤ (2:ℝ)^(2^t+6*n+12) * |relative (sites a) (charges u) x|
    have high := chart (2^t+6*n+12) (U.filter good)
      (fun x hx => sub x (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)
    have low := BranchHarmonicPrice.tail data live (r := t) (T := U.filter fun x => ¬good x)
      (fun x hx => reg x (sub x (mem_filter.mp hx).1))
      (fun _ hx => le_of_not_ge (mem_filter.mp hx).2)
    rw [← card_filter_add_card_filter_not (s := U) good]
    exact (Nat.add_le_add high low).trans (balance hn room)
  have old := HeightQuantile.count (r := (n+Nat.clog 2 h+3)/4) data live reg (by omega)
  exact old.trans (pow_le_pow_right₀ (by norm_num) (by unfold price base; omega))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusPrice
