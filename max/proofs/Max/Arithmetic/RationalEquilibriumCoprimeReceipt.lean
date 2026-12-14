import Max.Arithmetic.RationalEquilibriumPowerReplay

/-! Coprime-basis receipts for exact rational activity feasibility. -/

namespace Max.RationalEquilibrium

open scoped BigOperators

set_option autoImplicit false

variable {E S : Type*} [Fintype E] [Fintype S]

def checkCoprimeBasis {n : ℕ} (basis : CoprimeBasis (Fin n) E) (K : E → ℚ) : Bool :=
  (decide (∀ i, checkPowerPrimitive (basis.atom i) = true) &&
    decide (∀ i j, i ≠ j → Nat.Coprime (basis.atom i) (basis.atom j))) &&
    decide (∀ e, checkConstant basis.atom (fun i => basis.exponent i e) (K e) = true)

theorem checkCoprimeBasis_correct {n : ℕ} (basis : CoprimeBasis (Fin n) E) (K : E → ℚ) :
    checkCoprimeBasis basis K = true ↔ basis.ValidAtoms ∧ basis.Represents K := by
  simp only [checkCoprimeBasis, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨primitive, coprime⟩, binds⟩
    have atoms (i : Fin n) : PowerPrimitive (basis.atom i) :=
      (checkPowerPrimitive_correct _).mp (primitive i)
    have pairwise : Pairwise fun i j => Nat.Coprime (basis.atom i) (basis.atom j) :=
      fun i j h => coprime i j h
    exact ⟨⟨atoms, pairwise⟩, fun e =>
      (checkConstant_correct _ _ _ (fun i => (atoms i).1) pairwise).mp (binds e)⟩
  · rintro ⟨⟨atoms, coprime⟩, binds⟩
    exact ⟨⟨fun i => (checkPowerPrimitive_correct _).mpr (atoms i), fun _ _ h => coprime h⟩,
      fun e => (checkConstant_correct _ _ _ (fun i => (atoms i).1) coprime).mpr (binds e)⟩

/-- A basis validated against the registered constants. -/
structure VerifiedCoprimeBasis (n : ℕ) (K : E → ℚ) where
  basis : CoprimeBasis (Fin n) E
  validAtoms : basis.ValidAtoms
  represents : basis.Represents K

def validateCoprimeBasis {n : ℕ} (basis : CoprimeBasis (Fin n) E) (K : E → ℚ) :
    Option (VerifiedCoprimeBasis n K) :=
  if h : checkCoprimeBasis basis K = true then
    let verified := (checkCoprimeBasis_correct basis K).mp h
    some ⟨basis, verified.1, verified.2⟩
  else none

theorem validateCoprimeBasis_binds {n : ℕ} {basis : CoprimeBasis (Fin n) E} {K : E → ℚ}
    {registered : VerifiedCoprimeBasis n K} (h : validateCoprimeBasis basis K = some registered) :
    registered.basis = basis := by
  unfold validateCoprimeBasis at h
  split at h
  · cases h
    rfl
  · simp at h

/-- Reuse one checked decomposition for any stoichiometric system on its rows. -/
def checkCoprimeImageTable {n : ℕ} {K : E → ℚ} (registered : VerifiedCoprimeBasis n K)
    (N : E → S → ℤ) (Z : Fin n → S → ℤ) : Bool :=
  decide (∀ i e, row N (Z i) e = registered.basis.exponent i e)

theorem checkCoprimeImageTable_correct {n : ℕ} {K : E → ℚ} (registered : VerifiedCoprimeBasis n K)
    (N : E → S → ℤ) :
    (∃ Z, checkCoprimeImageTable registered N Z = true) ↔ RationalActivity N K := by
  rw [rationalActivity_iff_basis_images N K registered.basis registered.validAtoms
    registered.represents]
  constructor
  · rintro ⟨Z, certificate⟩ i
    have equations : ∀ j e, row N (Z j) e = registered.basis.exponent j e :=
      of_decide_eq_true certificate
    exact ⟨Z i, equations i⟩
  · intro certificate
    choose Z equations using certificate
    exact ⟨Z, decide_eq_true equations⟩

/-- Check a modular obstruction on a registered atom's exponent vector. -/
def checkCoprimeModularObstruction {n : ℕ} {K : E → ℚ} (registered : VerifiedCoprimeBasis n K)
    (N : E → S → ℤ) (i : Fin n) (d : ℕ) (c : E → ℤ) : Bool :=
  decide (1 < d ∧ (∀ s, (d : ℤ) ∣ ∑ e, c e * N e s) ∧
    ¬ (d : ℤ) ∣ ∑ e, c e * registered.basis.exponent i e)

theorem coprimeModularObstruction_sound {n : ℕ} {K : E → ℚ}
    (registered : VerifiedCoprimeBasis n K) (N : E → S → ℤ) (i : Fin n) (d : ℕ) (c : E → ℤ)
    (passes : checkCoprimeModularObstruction registered N i d c = true) :
    ¬ RationalActivity N K := by
  simp only [checkCoprimeModularObstruction, decide_eq_true_eq] at passes
  intro activity
  have witness := (rationalActivity_iff_basis_images N K registered.basis registered.validAtoms
    registered.represents).mp activity i
  exact modular_image_obstruction N _ c d passes.2.1 passes.2.2 witness

end Max.RationalEquilibrium
