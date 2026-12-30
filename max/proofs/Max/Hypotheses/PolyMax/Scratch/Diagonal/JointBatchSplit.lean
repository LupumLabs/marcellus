import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchMidpoint

/-! # Both incidence bounds on a single maximizing witness

Keep the actual returns, the prepared family and the index
set common to the two sums. Only the coefficients and the
degrees of their polynomial costs may differ.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSplit

open Electrostatics Challenge Filter JointMixedNetwork JointBatchNet JointBatchRemainder
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n]

def diversityTotal (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (R h H : ℕ) : ℕ :=
  ∑ x ∈ kept p q j T F R h H, diversity p q j T F H (kept p q j T F R h H) x

def sharedTotal (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (R h H : ℕ) : ℕ :=
  ∑ x ∈ kept p q j T F R h H, extra p q j T F R h H (kept p q j T F R h H) x

theorem bill_eq (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (R h H : ℕ) :
    bill p q j T F R h H =
      diversityTotal p q j T F R h H + sharedTotal p q j T F R h H := by
  simp only [bill,due,diversityTotal,sharedTotal,Finset.sum_add_distrib]

def Split (M k R a J K h H A₁ B₁ d₁ A₂ B₂ d₂ : ℕ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ [NeZero m],
    JointOrderTarget.Choice m M k R a J K fun p q j T F =>
      diversityTotal p q j T F R h H ≤ A₁ * maxCount (m+1) + B₁ * (m+1)^d₁ ∧
      sharedTotal p q j T F R h H ≤ A₂ * maxCount (m+1) + B₂ * (m+1)^d₂

theorem join {M k R a J K h H A₁ B₁ d₁ A₂ B₂ d₂ : ℕ}
    (split : Split M k R a J K h H A₁ B₁ d₁ A₂ B₂ d₂) :
    JointBatchMidpoint.Population M k R a J K h H (A₁+A₂) (B₁+B₂) (max d₁ d₂) := by
  filter_upwards [split] with m ok
  intro inst
  obtain ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,h₁,h₂⟩ := ok
  refine ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,?_⟩
  change bill p q j (JointMixedKept.kept s τ 8 u) F R h H ≤
    (A₁+A₂) * maxCount (m+1) + (B₁+B₂) * (m+1)^(max d₁ d₂)
  rw [bill_eq,add_mul,add_mul]
  have l₁ := h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left B₁
    (Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_left d₁ d₂))) _)
  have l₂ := h₂.trans (Nat.add_le_add_left (Nat.mul_le_mul_left B₂
    (Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_right d₁ d₂))) _)
  exact (Nat.add_le_add l₁ l₂).trans_eq (by ac_rfl)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSplit
