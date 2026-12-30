import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveKernelCover
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusPrice

/-! # A global rate with explicit radius, rank and separation costs

Choosing the splitting precision at least as large as n pays for the
additive 6n term in the determinant cutoff. This reduces the logarithmic
overhead to 3⌈log₂ n⌉. The 2ⁿ in the determinant budget remains. In
particular this gives a saving over 2ⁿ in its stated range and does
not give subexponential growth for the full population.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveKernelPrice

open Electrostatics LiftInteger LiftProject HeightAdaptiveKernelCover Finset

set_option autoImplicit false
noncomputable section

variable {n L D b h t : ℕ} {a : Fin n → Fin 3 → ℤ} {u : Fin n → ℤ} {S : Set Space}

def fee (L D b : ℕ) := 3*D + b + Nat.clog 2 (L+1)

def base (n h L D b : ℕ) := (n + Nat.clog 2 h + fee L D b + 1)/2

def cut (n h L D b : ℕ) := base n h L D b - fee L D b + Nat.clog 2 n

def price (n h L D b : ℕ) := base n h L D b + 3*Nat.clog 2 n + 96

theorem cells (size : Nat.clog 2 n ≤ t) (L D b : ℕ) :
    slots n L D b (2^t+6*n+12) ≤ 2^(fee L D b + t + 2*Nat.clog 2 n + 95) := by
  have a : 9*n^2 ≤ 2^(4 + 2*Nat.clog 2 n) := by
    rw [pow_add,Nat.mul_comm 2,pow_mul]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  have r : 2*HeightAnnulusCases.depth L+1 ≤ 2^(7+Nat.clog 2 (L+1)) := by
    rw [pow_add]
    unfold HeightAnnulusCases.depth
    have := Nat.le_pow_clog (by decide : 1 < 2) (L+1)
    omega
  have d : 4*(2^t+6*n+12+53) ≤ 2^(t+9) := by
    rw [pow_add]
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp size
    have ht := Nat.two_pow_pos t
    omega
  unfold slots
  apply (Nat.mul_le_mul a (Nat.mul_le_mul r
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ d)))).trans_eq
  rw [← pow_add,← pow_add,← pow_add,← pow_add]
  congr 1
  unfold fee
  omega

theorem balance (room : fee L D b ≤ n + Nat.clog 2 h) :
    slots n L D b (2^cut n h L D b+6*n+12) + h*2^HeightCube.scale n / 2^cut n h L D b ≤
      2^price n h L D b := by
  let e := base n h L D b + 3*Nat.clog 2 n + 95
  have first : slots n L D b (2^cut n h L D b+6*n+12) ≤ 2^e :=
    (cells (by unfold cut; omega) _ _ _).trans (Nat.pow_le_pow_right (by decide)
      (by unfold e cut base; omega))
  have second : h*2^HeightCube.scale n / 2^cut n h L D b ≤ 2^e := by
    apply Nat.div_le_of_le_mul
    apply (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) h)).trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold e cut base HeightCube.scale; omega)
  refine (Nat.add_le_add first second).trans_eq ?_
  rw [← mul_two,← pow_succ]
  rfl

theorem fallback (room : n + Nat.clog 2 h ≤ fee L D b) :
    3*((n+Nat.clog 2 h+3)/4) + 4*Nat.clog 2 n + 70 ≤ price n h L D b := by
  have log : Nat.clog 2 n ≤ n/4 + 2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have := Nat.lt_two_pow_self (n := n/4)
    omega
  unfold price base
  omega

theorem below (room : Nat.clog 2 h + fee L D b + 6*Nat.clog 2 n + 194 ≤ n) :
    price n h L D b < n := by
  unfold price base
  omega

theorem count (data : HeightData.Data a u h) (live : ∃ i, u i ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges u) x)
    (sample : ∀ J, ∀ T : Finset Space, (∀ x ∈ T, x ∈ S) →
      (∀ x ∈ T, 1 ≤ (2:ℝ)^J * |relative (sites a) (charges u) x|) →
        T.card ≤ slots n L D b J) :
    S.encard ≤ 2^price n h L D b := by
  classical
  by_cases room : fee L D b ≤ n + Nat.clog 2 h
  · rw [← Nat.cast_ofNat (n := 2),← Nat.cast_pow]
    apply HeightAnnulusReal.finite_test
    intro U sub
    let t := cut n h L D b
    let good (x) := 1 ≤ (2:ℝ)^(2^t+6*n+12) * |relative (sites a) (charges u) x|
    have high := sample (2^t+6*n+12) (U.filter good)
      (fun x hx => sub x (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)
    have low := BranchHarmonicPrice.tail data live (r := t) (T := U.filter fun x => ¬good x)
      (fun x hx => reg x (sub x (mem_filter.mp hx).1))
      (fun _ hx => le_of_not_ge (mem_filter.mp hx).2)
    rw [← card_filter_add_card_filter_not (s := U) good]
    exact (Nat.add_le_add high low).trans (balance room)
  have old := HeightQuantile.count (r := (n+Nat.clog 2 h+3)/4) data live reg (by omega)
  exact old.trans (pow_le_pow_right₀ (by norm_num) (fallback (le_of_not_ge room)))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveKernelPrice
