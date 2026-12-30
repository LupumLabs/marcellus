import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusPrice
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentRate

/-! # Arithmetic consequence of the full annulus count

For n ≥ 1 and integer entries bounded by 2^h with h ≥ n, only half
of ⌈log₂ h⌉ now enters the leading exponent. The allowance still depends on h and the
degree term 2^n. This improves the previous chart charge when h is
large. It does not give a general subexponential bound. The same least
integer maximizer works at every derivative threshold L.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusRate

open Electrostatics Conditioned LiftInteger BranchSpectrum HeightAnnulusPrice
open HeightMinimum Set

set_option autoImplicit false
noncomputable section

variable {n L h s : ℕ} [NeZero n] {a : Fin n → Fin 3 → ℤ} {u : Fin n → ℤ}
  {S : Set Space}

theorem count (data : HeightData.Data a u h) (live : ∃ i, u i ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges u) x)
    (strong : ∀ x ∈ S, ¬Flat (sites a) (charges u) x L) :
    S.encard ≤ 2^price n h L :=
  HeightAnnulusPrice.count data live reg (fun _ _ sub low =>
    HeightAnnulusReal.sample (fun x hx => (reg x (sub x hx)).1)
      (fun x hx => strong x (sub x hx)) low)

theorem physical (data : HeightData.Data a u h) (live : ∃ i, u i ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges u) x)
    (strong : ∀ x ∈ S, 2*slope (sites a) (charges u) x <
      2^L * ‖fderiv ℝ (field (sites a) (charges u)) x‖) :
    S.encard ≤ 2^((n + Nat.clog 2 h + (3*L + Nat.clog 2 (L+1)) + 1)/2 +
      4*Nat.clog 2 n + 96) :=
  count data live reg (fun x hx => not_le.mpr (strong x hx))

omit [NeZero n] in
theorem improvement (room : Nat.clog 2 (L+1) + 2*Nat.clog 2 n + 2*s + 24 ≤ Nat.clog 2 h) :
    price n h L + s ≤ HeightMomentRate.price n h L := by
  unfold price base fee HeightMomentRate.price
  omega

omit [NeZero n] in
theorem below (room : Nat.clog 2 h + fee L + 8*Nat.clog 2 n + 194 ≤ n) :
    price n h L < n := by
  unfold price base
  omega

theorem split (data : Candidate u a h) (L : ℕ) :
    Challenge.maxCount n ≤ 2^price n h L + (HeightMomentRate.flatRoots a u L).encard := by
  let S := {x | Equilibrium (sites a) (charges u) x ∧ ¬Flat (sites a) (charges u) x L}
  have live : ∃ i, u i ≠ 0 := ⟨0,Int.cast_ne_zero.mp (data.regular.good.active 0)⟩
  have b := count (S := S) data.toData live
    (fun x hx => data.regular.good.regular x hx.1) (fun _ hx => hx.2)
  rw [← data.initial]
  apply le_trans _ (add_le_add_left b _)
  apply le_trans _ (encard_union_le S (HeightMomentRate.flatRoots a u L))
  apply encard_mono
  intro x hx
  by_cases flat : Flat (sites a) (charges u) x L
  · exact .inr ⟨hx,flat⟩
  exact .inl ⟨hx,flat⟩

theorem maximum (n : ℕ) [NeZero n] :
    ∃ u a, Candidate (n := n) u a (bits n) ∧ ∀ L, Challenge.maxCount n ≤
      2^price n (bits n) L + (HeightMomentRate.flatRoots a u L).encard := by
  obtain ⟨u,a,data⟩ := minimum n
  exact ⟨u,a,data,split data⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusRate
