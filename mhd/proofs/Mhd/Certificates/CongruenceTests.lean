import Mhd.Certificates.Congruence

/-! Kernel regressions for the weighted congruence test. -/

namespace Mhd.Certificates.Congruence.Tests

private def identity : Mat 2 := ![![1, 0], ![0, 1]]

/-- For Q = 1, ε = 2 and P = 2, subtracting ε after the basis change
would certify the negative shifted form. -/
theorem shift_before_congruence :
    let p : Mat 1 := ![![2]]
    let q : Mat 1 := ![![1]]
    let shift : Mat 1 := ![![2]]
    valid p ![1] = true ∧
    PositiveDefinite.check (transform p q - shift) = true ∧
    PositiveDefinite.check (transform p (q - shift)) = false := by
  decide +kernel

theorem singular_basis_rejected : valid ![![1, 3], ![0, 0]] ![1, 1] = false := by
  decide +kernel

theorem lower_entry_rejected : valid ![![1, 0], ![1, 1]] ![1, 1] = false := by
  decide +kernel

/-- Dropping the sign guard would accept diag(1,-1). -/
theorem negative_weight_counterexample :
    valid identity ![1, -1] = false ∧
    dominates identity ![1, -1] ![![1, 0], ![0, -1]] = true ∧
    PositiveDefinite.check ![![1, 0], ![0, -1]] = false := by
  decide +kernel

theorem zero_weight_rejected : valid identity ![1, 0] = false := by decide +kernel

/-- Strictness matters even for a matrix with positive diagonal. -/
theorem singular_form_rejected :
    dominates identity ![1, 1] ![![1, 1], ![0, 1]] = false := by decide +kernel

/-- The leading row passes, but the trailing block is indefinite. -/
theorem indefinite_tail_rejected :
    dominates ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] ![1, 1, 1]
      ![![1, 0, 0], ![0, 1, -2], ![0, 0, 1]] = false := by decide +kernel

/-- Unequal weights give both rows strictly positive slack. -/
theorem weights_matter :
    dominates identity ![1, 1] ![![1, 2], ![0, 7]] = false ∧
    dominates identity ![3, 1] ![![1, 2], ![0, 7]] = true := by decide +kernel

/-- The lower triangle of the form is ignored. -/
theorem lower_triangle_ignored :
    dominates identity ![1, 1] ![![1, 0], ![50, 1]] = true := by decide +kernel

end Mhd.Certificates.Congruence.Tests
