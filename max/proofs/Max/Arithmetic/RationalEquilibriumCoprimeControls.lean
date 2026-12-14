import Max.Arithmetic.RationalEquilibriumControls
import Max.Arithmetic.RationalEquilibriumCoprimeReceipt

/-! Composite, reciprocal, and malformed coprime-basis certificates. -/

namespace Max.RationalEquilibrium.Controls

set_option autoImplicit false

private def cyclicBasis {n : ℕ} (base : Fin n → ℕ) (power : Fin n → ℤ) :
    CoprimeBasis (Fin n) (Fin 3) :=
  ⟨base, fun i => ![power i, 0, 2 * power i]⟩

private def accepts {n : ℕ} (k : ℚ) (basis : CoprimeBasis (Fin n) (Fin 3))
    (table : Fin n → Fin 3 → ℤ) : Bool :=
  match validateCoprimeBasis basis (constants k) with
  | none => false
  | some registered => checkCoprimeImageTable registered N table

private def excludes {n : ℕ} (k : ℚ) (basis : CoprimeBasis (Fin n) (Fin 3))
    (i : Fin n) : Bool :=
  match validateCoprimeBasis basis (constants k) with
  | none => false
  | some registered => checkCoprimeModularObstruction registered N i 2 ![1, 1, 0]

theorem sqrt_two_refused_without_factoring :
    excludes 2 (cyclicBasis ![2] ![1]) 0 = true := by
  decide +kernel

/-- The primitive atom 72 has prime multiplicities three and two. -/
theorem composite_atom_replay :
    accepts 5184 (cyclicBasis ![72] ![2]) (fun _ => ![1, 1, 0]) = true ∧
    excludes 72 (cyclicBasis ![72] ![1]) 0 = true ∧
    excludes 5184 (cyclicBasis ![72] ![2]) 0 = false := by
  decide +kernel

theorem denominator_replay_and_empty_basis :
    accepts (9/4) (cyclicBasis ![2, 3] ![-2, 2])
      (fun i => if i = 0 then ![-1, -1, 0] else ![1, 1, 0]) = true ∧
    accepts 1 (cyclicBasis (n := 0) (fun _ => 2) (fun _ => 0)) (fun _ _ => 0) = true := by
  decide +kernel

/-- An illegal atomization could otherwise report an odd exponent for a square. -/
theorem false_parity_basis_refused :
    excludes 4 (cyclicBasis ![4] ![1]) 0 = false ∧
    checkPowerPrimitive 6 = true ∧ checkPowerPrimitive 24 = true ∧
    excludes 144 (cyclicBasis ![6, 24] ![1, 1]) 0 = false := by
  decide +kernel

/-- Exercise the full exponent range, including a perfect power at its upper endpoint. -/
theorem large_atom_power_primitivity :
    checkPowerPrimitive (2 ^ 257 - 1) = true ∧ checkPowerPrimitive (2 ^ 257) = false := by
  decide +kernel

theorem omitted_or_nonpositive_constants_refused :
    checkCoprimeBasis (cyclicBasis ![2] ![-2]) (constants (9/4 : ℚ)) = false ∧
    checkCoprimeBasis (cyclicBasis ![2] ![1]) (constants (0 : ℚ)) = false := by
  decide +kernel

theorem oversized_exponents_refused :
    checkConstant ![2] ![(2 : ℤ)^128] (4 : ℚ) = false ∧
    checkConstant ![2] ![-((2 : ℤ)^128)] (1/4 : ℚ) = false := by
  decide +kernel

end Max.RationalEquilibrium.Controls
