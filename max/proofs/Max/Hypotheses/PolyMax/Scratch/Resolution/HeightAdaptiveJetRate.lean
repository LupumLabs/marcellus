import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetCover
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetPrice
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMinimum

/-! # Global first-n scalar moment test at 192r

A root passes if a BranchJetFit.Witness has rη ≥ gap/2^D and is
centred within rη/48. The certificate uses the first n scalar moments
at 192r. Its slice, order, radius and conditioning may vary per root.

For n active distinct nonneutral integer sites bounded by 2^h, h ≥ n,
write c = ⌈log₂ n⌉ and d = max(D−16,0). When c+3d+48 ≤ n the count
exponent for passing regular roots is
⌈(n+7c+3d+113)/2⌉ + ⌈log₂ h⌉ + 7. Half the logarithmic height charge
comes from the aggregate determinant estimate and half from counting
radial bands. HeightAdaptiveJetPrice.family gives the finer bound for
a shared cover. No bound on roots failing all these tests is asserted.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetRate

open Electrostatics LiftInteger LiftProject SplitScale HeightMinimum
open HeightAdaptiveJetCover BranchJetFit BranchJetFrame BranchFormShear

set_option autoImplicit false
noncomputable section

variable {n h D k : ℕ} [NeZero n] {a : Fin n → Fin 3 → ℤ} {u : Fin n → ℤ}
  {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {S : Set Space}
  {r M η B : ℝ} {F : Frame} {P : Form}

theorem centre (h : Witness p q x r M η k F P B)
    (room : gap p x ≤ 2^D*(r*η)) : Ready p q D x := by
  refine ⟨⟨x,r,M,η,k,F,P,B,h⟩,?_,room⟩
  change 48 * dist x x ≤ r * η
  rw [dist_self,mul_zero]
  exact mul_nonneg h.control.pos.le h.lo.le

def bill (n h D : ℕ) := 3*Nat.clog 2 n + Nat.clog 2 h + 3*depth D + 81

def price (n h D : ℕ) := HeightAdaptiveJetPrice.price n h (bill n h D) 0

omit [NeZero n] in
theorem ordinary (room : Nat.clog 2 n + 3*depth D + 48 ≤ n) :
    price n h D = (n + 7*Nat.clog 2 n + 3*depth D + 114)/2 + Nat.clog 2 h + 7 := by
  unfold price bill HeightAdaptiveJetPrice.price HeightAdaptiveJetPrice.budget
    HeightAdaptiveJetPrice.height
  omega

omit [NeZero n] in
theorem below (margin : 7*Nat.clog 2 n + 2*Nat.clog 2 h + 3*depth D + 129 ≤ n) :
    price n h D < n := by
  rw [ordinary (by omega)]
  omega

theorem count (data : HeightData.Data a u h) (inj : Function.Injective (sites a))
    (active : ∀ i, charges u i ≠ 0) (mass : (∑ i, charges u i) ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges u) x)
    (pass : ∀ x ∈ S, Ready (sites a) (charges u) D x) :
    S.encard ≤ 2^price n h D := by
  have live : ∃ i, u i ≠ 0 := ⟨0,Int.cast_ne_zero.mp (active 0)⟩
  apply HeightAdaptiveJetPrice.count data live reg
  intro t base _ T sub low
  have spread := fun x hx => HeightMomentLattice.bands data inj active mass (reg x (sub x hx)).1
  refine (bands base (fun x hx => (reg x (sub x hx)).1) (fun x hx => pass x (sub x hx))
    low (δ := ((2:ℝ)^(h+1))⁻¹) (J := 4*h+6) (by positivity)
    (fun x hx => ⟨(spread x hx).1,(spread x hx).2.le⟩)).trans ?_
  exact Nat.mul_le_mul_right _ (HeightAdaptiveJetCover.bill n h D)

def remainder (p : Fin n → Space) (q : Fin n → ℝ) (D : ℕ) :=
  {x | Equilibrium p q x ∧ ¬ Ready p q D x}

theorem split (data : Candidate u a h) (D : ℕ) :
    Challenge.maxCount n ≤ 2^price n h D +
      (remainder (sites a) (charges u) D).encard := by
  let p := sites a
  let q := charges u
  let U := {x | Equilibrium p q x ∧ Ready p q D x}
  have g := data.regular.good
  have le := count (S := U) data.toData g.injective g.active g.mass
    (fun x hx => g.regular x hx.1) (fun _ hx => hx.2)
  rw [← data.initial]
  apply le_trans _ (add_le_add_left le _)
  apply le_trans _ (Set.encard_union_le U (remainder p q D))
  apply Set.encard_mono
  intro x hx
  exact (em (Ready p q D x)).elim (fun yes => .inl ⟨hx,yes⟩) (fun no => .inr ⟨hx,no⟩)

theorem maximum (n : ℕ) [NeZero n] :
    ∃ u a, Candidate (n := n) u a (bits n) ∧ ∀ D, Challenge.maxCount n ≤
      2^price n (bits n) D + (remainder (sites a) (charges u) D).encard := by
  obtain ⟨u,a,data⟩ := minimum n
  exact ⟨u,a,data,split data⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetRate
