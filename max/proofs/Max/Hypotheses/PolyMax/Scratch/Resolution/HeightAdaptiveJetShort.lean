import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetRate
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetSignal
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveBands

/-! # One height charge for certificates with a measured scalar response

At every selected root require a verified shared chart and a first-n
scalar response above gap·slope·2^(−K) at 192r. With d=max(D−16,0)
and c=⌈log₂ n⌉ the geometric price b is 4c+3d+⌈log₂(K+1)⌉+91.
For one integer array the count exponent is

  max(b+c, ⌈(n+⌈log₂ h⌉+4c+32+b)/2⌉)+7.

The real sample bound before the height argument has no aspect-ratio
term. The response test may use a different centre scale and direction
for each row, but is measured at that row. The chart may be borrowed
from another centre. The smaller of the two eligible prices applies.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetShort

open Electrostatics SplitScale LiftProject LiftInteger HeightAdaptiveJetCost
open HeightAdaptiveJetCover HeightAdaptiveJetSignal HeightMinimum
open HeightAnnulusCover

set_option autoImplicit false
noncomputable section

variable {n h K D t : ℕ} [NeZero n] {a : Fin n → Fin 3 → ℤ} {u : Fin n → ℤ}
  {p : Fin n → Space} {q : Fin n → ℝ} {S : Set Space} {T : Finset Space}

def Measured (p : Fin n → Space) (q : Fin n → ℝ) (K D : ℕ) (x : Space) : Prop :=
  Ready p q D x ∧ ∃ r M, BranchJetExpansion.Controls p q x r M ∧ Signal p q x r K

def bitsPerCover (n K D : ℕ) :=
  4*Nat.clog 2 n + 3*depth D + Nat.clog 2 (K+1) + 91

def allowance (n t : ℕ) := (2*n)^2 * lists 0 t

theorem enough (base : Nat.clog 2 n ≤ t) : precision n t + 53 ≤ allowance n t := by
  have le := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp base
  have lo : 4 ≤ (2*n)^2 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (NeZero.one_le : 1 ≤ n)) 2
  apply le_trans _ (Nat.mul_le_mul_right _ lo)
  rw [precision,lists,Nat.sub_zero,pow_add]
  have ht := Nat.two_pow_pos t
  omega

theorem bill (base : Nat.clog 2 n ≤ t) (K D : ℕ) :
    9*n^2*HeightAdaptiveBands.charge (K+13) (depth D) (allowance n t) ≤
      2^bitsPerCover n K D * lists 0 t := by
  have a : 9*n^2 ≤ 2^(4+2*Nat.clog 2 n) := by
    rw [pow_add,Nat.mul_comm 2,pow_mul]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  have b : 2*HeightAnnulusCases.depth (K+13)+1 ≤ 2^(7+Nat.clog 2 (K+1)) := by
    rw [pow_add]
    unfold HeightAnnulusCases.depth
    have := Nat.le_pow_clog (by decide : 1 < 2) (K+1)
    omega
  have c : (2*n)^2 ≤ 2^(2+2*Nat.clog 2 n) := by
    rw [mul_pow,pow_add,Nat.mul_comm 2 (Nat.clog 2 n),pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  have e : HeightAnnulusBands.price (allowance n t) ≤
      2^(3+(2+2*Nat.clog 2 n)) * lists 0 t := by
    rw [pow_add,mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ c))
    change 4*(allowance n t+53) ≤ 2^3*allowance n t
    have := enough base
    omega
  unfold HeightAdaptiveBands.charge HeightAnnulusBands.grid
  apply (Nat.mul_le_mul a (Nat.mul_le_mul b (Nat.mul_le_mul_left _ e))).trans_eq
  rw [← mul_assoc (2^(3*(depth D+25))),← mul_assoc _ _ (lists 0 t),
    ← mul_assoc _ _ (lists 0 t),← pow_add,← pow_add,← pow_add]
  congr 2
  unfold bitsPerCover
  omega

theorem sample (base : Nat.clog 2 n ≤ t)
    (roots : ∀ x ∈ T, Equilibrium p q x) (ready : ∀ x ∈ T, Ready p q D x)
    (signals : ∀ x ∈ T, Test p q (K+13) x)
    (low : ∀ x ∈ T, 1 ≤ (2:ℝ)^precision n t * |relative p q x|) :
    T.card ≤ 2^bitsPerCover n K D * lists 0 t := by
  have localBound : HeightAnnulusBands.Boxes p (depth D) (allowance n t) T := by
    intro x hx V sub close
    refine (boxes base roots ready low x hx V sub close).trans ?_
    change allowance n t ≤ 4*(allowance n t+53)
    omega
  have weak (x) (hx : x ∈ T) : 1 ≤ (2:ℝ)^allowance n t * |relative p q x| := by
    apply (low x hx).trans
    have := enough base
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (abs_nonneg _)
  exact (HeightAdaptiveBands.count localBound roots signals weak).trans (bill base K D)

theorem real_count (base : Nat.clog 2 n ≤ t)
    (roots : ∀ x ∈ S, Equilibrium p q x)
    (measured : ∀ x ∈ S, Measured p q K D x)
    (low : ∀ x ∈ S, 1 ≤ (2:ℝ)^precision n t * |relative p q x|) :
    S.encard ≤ (2^bitsPerCover n K D * lists 0 t : ℕ) := by
  apply HeightAnnulusReal.finite_test
  intro U sub
  refine sample base (fun x hx => roots x (sub x hx)) (fun x hx => (measured x (sub x hx)).1)
    ?_ (fun x hx => low x (sub x hx))
  intro x hx
  obtain ⟨r,M,h,s⟩ := (measured x (sub x hx)).2
  exact test (HeightAnnulusReal.live (low x (sub x hx))) (roots x (sub x hx)) h s

def price (n h K D : ℕ) := HeightAdaptiveJetPrice.price n h (bitsPerCover n K D) 0

theorem count (data : HeightData.Data a u h) (live : ∃ i, u i ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges u) x)
    (measured : ∀ x ∈ S, Measured (sites a) (charges u) K D x) :
    S.encard ≤ 2^price n h K D := by
  apply HeightAdaptiveJetPrice.count data live reg
  intro t base _ T sub low
  refine sample base (fun x hx => (reg x (sub x hx)).1)
    (fun x hx => (measured x (sub x hx)).1) ?_ low
  intro x hx
  obtain ⟨r,M,h,s⟩ := (measured x (sub x hx)).2
  exact test (HeightAnnulusReal.live (low x hx)) (reg x (sub x hx)).1 h s

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetShort
