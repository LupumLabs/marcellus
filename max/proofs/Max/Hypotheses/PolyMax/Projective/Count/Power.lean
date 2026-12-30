import Max.Hypotheses.PolyMax.Projective.Count.Mass
import Max.Hypotheses.PolyMax.Projective.Endpoint

/-! # The exact power count before excluding repeated slots -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Index
open scoped Classical

variable {n b : ℕ} {d c c' : Fin n → ℝ} {r r' : Fin b → ℝ}
  {S T : Finset (Fin b → ℂ)} {s : Finset (Fin b)} {y : Fin b → ℂ}

@[simp] theorem weights_zero (d c : Fin n → ℝ) (y : Fin b → ℂ) :
    weights d c 0 y = c := by
  ext j
  simp [weights,factor]

private theorem independent {U : Finset ℂ} (roots : ∀ z, z ∈ U ↔ Generic.Root d c z)
    (simple : ∀ z ∈ U, cross d c z z ≠ 0) (b : ℕ) :
    Fiber d c (0 : Fin b → ℝ) (Fintype.piFinset fun _ => U) := by
  constructor
  · intro y
    rw [Fintype.mem_piFinset,funext_iff (f := system d c 0 y) (g := 0)]
    simp only [roots,Generic.Root,NoPole,system,weights_zero,Pi.zero_apply,forall_and]
  intro y hy i
  rw [weights_zero]
  exact simple _ (Fintype.mem_piFinset.mp hy i)

private theorem power {U : Finset ℂ} (σ : Finset (Fin n) → ℝ) (b : ℕ) :
    (∑ y ∈ Fintype.piFinset (fun _ : Fin b => U), mass d c 0 σ y) =
      (∑ z ∈ U, price d c σ z)^b := by
  simp only [mass,weights_zero]
  have eq := prod_univ_sum (κ := fun _ : Fin b => ℂ) (fun _ => U) (fun _ => price d c σ)
  simpa only [prod_const,card_univ,Fintype.card_fin] using eq.symm

/-- Pairs of successive sign changes, with a single unpaired change discarded. -/
def budget (c : Fin (n+1) → ℝ) :=
  (univ.filter fun i : Fin n => c i.castSucc * c i.succ < 0).card / 2

/-- The same signs work for every list of nonnegative exponents with regular solutions. -/
structure Calibrated (d c : Fin (n+1) → ℝ) (σ : Finset (Fin (n+1)) → ℝ) : Prop where
  signs : ∀ s, σ s = 1 ∨ σ s = -1
  total : ∀ {b} {r : Fin b → ℝ} {S}, (∀ i, 0 ≤ r i) → Fiber d c r S →
    ∑ y ∈ S, mass d c r σ y = (2 * (budget c : ℝ))^b

theorem calibration {d c : Fin (n+1) → ℝ} (hd : StrictMono d) (zero : d 0 = 0)
    (nz : ∀ j, c j ≠ 0) : ∃ σ, Calibrated d c σ := by
  obtain ⟨c₀,U,σ,same,roots,simple,signs,cost,_⟩ := endpoint hd zero nz
  refine ⟨σ,signs,?_⟩
  intro b r S pos h
  rw [Fiber.mass_invariant hd.injective zero same pos (show ∀ i, 0 ≤ (0 : Fin b → ℝ) i from fun _ => le_refl _)
    h (independent roots simple b) σ, power]
  have eq : ∑ z ∈ U, price d c₀ σ z = (↑(2 * budget c) : ℝ) := cost
  rw [eq,Nat.cast_mul,Nat.cast_ofNat]

/-- Keeping every complex coordinate, including all real ones,
removes the sign correction and gives the full ordered count. -/
theorem Fiber.card {d c : Fin (n+1) → ℝ} (hd : StrictMono d) (first : d 0 = 0)
    (nz : ∀ j, c j ≠ 0) (hr : ∀ i, 0 ≤ r i) (h : Fiber d c r S) :
    S.card = n^b := by
  obtain ⟨c₀,U,σ,same,roots,simple,_,_,size,_⟩ := endpoint hd first nz
  have e := Fiber.mass_invariant hd.injective first same hr
    (show ∀ i, 0 ≤ (0 : Fin b → ℝ) i from fun _ => le_refl _)
    h (independent roots simple b) 0
  rw [power] at e
  simp [mass,price,size] at e
  exact_mod_cast e

end
end Max.Hypotheses.PolyMax.Projective
