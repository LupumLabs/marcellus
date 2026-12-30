import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveVisible
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveKernelPrice
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMinimum

/-! # Global cost when the visible order can grow

A derivative of the actual field up to order r pays only for a short
band near the observation. The remaining local hypothesis Local asks
for at most 4(r+1)² moment tests per precision step at radius gap/2^(D+22).
This is a separate rank problem. The arithmetic bound applies to the
union of all observations satisfying both tests, with any chosen order
at each point.

With r+1 and K bounded by n^a the exponent is at most
⌈(n + ⌈log₂ h⌉ + 3D + 3a⌈log₂ n⌉ + 5)/2⌉ + 3⌈log₂ n⌉ + 96.
No bound on D or the unresolved population is inferred here.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveExponent

open Electrostatics LiftInteger LiftProject HeightMinimum HeightAdaptiveVisible
open HeightAdaptiveKernelCover

set_option autoImplicit false
noncomputable section

variable {n r K D J h : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {a : Fin n → Fin 3 → ℤ} {u : Fin n → ℤ} {S : Set Space} {x : Space}

/-- Open local input. For every precision J at the same centre, bound
the full sample of equilibria in the chart clearing that precision.
Visibility of the rest of the sample is not required. -/
def Local (p : Fin n → Space) (q : Fin n → ℝ) (r D : ℕ) (x : Space) : Prop :=
  ∀ J : ℕ, ∀ T : Finset Space, (∀ y ∈ T, Equilibrium p q y) →
    (∀ y ∈ T, HeightMomentBox.near p x D 2 y) →
    (∀ y ∈ T, 1 ≤ (2:ℝ)^J * |relative p q y|) → T.card ≤ (r+1)^2*(4*(J+53))

def price (n h r K D : ℕ) :=
  (n + Nat.clog 2 h + (3*D + 2*Nat.clog 2 (r+1) + Nat.clog 2 (K+5*r+14)) + 1)/2 +
    3*Nat.clog 2 n + 96

omit [NeZero n] in
theorem price_eq (n h r K D : ℕ) :
    price n h r K D =
      HeightAdaptiveKernelPrice.price n h (level r K) D (2*Nat.clog 2 (r+1)) := by
  unfold price HeightAdaptiveKernelPrice.price HeightAdaptiveKernelPrice.base
    HeightAdaptiveKernelPrice.fee level
  rw [show K+(5*r+3)+10+1 = K+5*r+14 by omega]

omit [NeZero n] in
theorem growing {s : ℕ} (order : r+1 ≤ 2^s) (threshold : K ≤ 2^s) :
    price n h r K D ≤ (n + Nat.clog 2 h + 3*D + 3*s + 6)/2 + 3*Nat.clog 2 n + 96 := by
  have a := Nat.clog_le_of_le_pow order
  have b : Nat.clog 2 (K+5*r+14) ≤ s+5 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    omega
  unfold price
  omega

omit [NeZero n] in
theorem polynomial {d : ℕ} (order : r+1 ≤ n^d) (threshold : K ≤ n^d) :
    price n h r K D ≤
      (n + Nat.clog 2 h + 3*D + 3*(d*Nat.clog 2 n) + 6)/2 + 3*Nat.clog 2 n + 96 := by
  have le : n^d ≤ 2^(d*Nat.clog 2 n) := by
    rw [mul_comm d,pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
  exact growing (order.trans le) (threshold.trans le)

theorem chart (h : Local p q r D x) : Chart p q D (2*Nat.clog 2 (r+1)) x := by
  intro j T roots near low
  apply (h j T roots near low).trans
  rw [mul_comm 2 (Nat.clog ..),pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

theorem real_count (roots : ∀ x ∈ S, Equilibrium p q x)
    (seen : ∀ x ∈ S, Visible p q x r K) (charts : ∀ x ∈ S, Local p q r D x)
    (low : ∀ x ∈ S, 1 ≤ (2:ℝ)^J * |relative p q x|) :
    S.encard ≤ slots n (level r K) D (2*Nat.clog 2 (r+1)) J :=
  HeightAdaptiveKernelCover.count roots (fun y hy => chart (charts y hy))
    (fun y hy => (seen y hy).imp_right (detect (roots y hy).1)) le_rfl low

theorem count (data : HeightData.Data a u h) (live : ∃ i, u i ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges u) x)
    (seen : ∀ x ∈ S, Visible (sites a) (charges u) x r K)
    (charts : ∀ x ∈ S, Local (sites a) (charges u) r D x) :
    S.encard ≤ 2^price n h r K D := by
  rw [price_eq]
  apply HeightAdaptiveKernelPrice.count data live reg
  intro j T sub low
  exact sample (fun x hx => (reg x (sub x hx)).1) (fun x hx => chart (charts x (sub x hx)))
    (fun x hx => test (HeightAnnulusReal.live (low x hx))
      (reg x (sub x hx)).1 (seen x (sub x hx))) low

def remainder (p : Fin n → Space) (q : Fin n → ℝ) (r K D : ℕ) :=
  {x | Equilibrium p q x ∧ (¬ Visible p q x r K ∨ ¬ Local p q r D x)}

theorem split (data : Candidate u a h) (r K D : ℕ) :
    Challenge.maxCount n ≤ 2^price n h r K D +
      (remainder (sites a) (charges u) r K D).encard := by
  let p := sites a
  let q := charges u
  let U := {x | Equilibrium p q x ∧ Visible p q x r K ∧ Local p q r D x}
  have live : ∃ i, u i ≠ 0 := ⟨0,Int.cast_ne_zero.mp (data.regular.good.active 0)⟩
  have b := count (S := U) data.toData live
    (fun x hx => data.regular.good.regular x hx.1) (fun _ hx => hx.2.1) (fun _ hx => hx.2.2)
  rw [← data.initial]
  apply le_trans _ (add_le_add_left b _)
  apply le_trans _ (Set.encard_union_le U (remainder p q r K D))
  apply Set.encard_mono
  intro x hx
  by_cases seen : Visible p q x r K
  · by_cases small : Local p q r D x
    · exact .inl ⟨hx,seen,small⟩
    exact .inr ⟨hx,.inr small⟩
  exact .inr ⟨hx,.inl seen⟩

theorem maximum (n : ℕ) [NeZero n] :
    ∃ u a, Candidate (n := n) u a (bits n) ∧ ∀ r K D, Challenge.maxCount n ≤
      2^price n (bits n) r K D + (remainder (sites a) (charges u) r K D).encard := by
  obtain ⟨u,a,data⟩ := minimum n
  exact ⟨u,a,data,split data⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveExponent
