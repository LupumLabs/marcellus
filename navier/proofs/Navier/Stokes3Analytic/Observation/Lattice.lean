import Navier.Stokes3Analytic.Observation.Tail
import Navier.Stokes3Analytic.Lattice

/-! The static sharp traction row restricted to a lattice.

A `Λ`-supported error pairs with a row only on `Λ`: off `Λ` the coefficient vanishes. So the row
hypothesis of `bridge_row` is needed only for `l ∈ Λ`, and a box enumeration need only visit the
lattice points of the box; the tails of `Tail.lean` hold at every mode and cover the rest. For
the fixture lattice `K Z^3` of `support.rs`, `det K = 7` is prime and the adjugate row
`(-1, 5, 3)` times `-4` is `(4, 1, 2)` mod 7, so membership is the single congruence
`4 l_0 + l_1 + 2 l_2 ≡ 0 (mod 7)`, the filter of the Rust kernel. -/

namespace Navier.Stokes3Analytic.Observation

open Bilinear Pressure Trace

/-! ### The supported pairing -/

/-- Hölder through Leray on a lattice: for a `Λ`-supported solenoidal mean-zero `z`, the row
bound is needed only on `Λ`. -/
theorem norm_pairing_le_of_supported {ρ M : ℝ} {L : Lengths} {Λ : AddSubgroup Mode} {a z : Coeff}
    (finite : InX ρ L z) (solenoidal : Solenoidal L z) (mean : MeanZero z)
    (supported : Lattice.Supported Λ z)
    (projected : ∀ l ∈ Λ, ‖leray L l (a l)‖ ≤ M * weight ρ L l) :
    ‖pairing a z‖ ≤ M * normRho ρ L z := by
  rw [pairing, normRho, ← tsum_mul_left]
  refine tsum_of_norm_bounded (finite.mul_left M).hasSum fun l => ?_
  by_cases member : l ∈ Λ
  · by_cases zero : l = 0
    · subst zero
      simp [show z 0 = 0 from mean]
    rw [← contract_leray L zero (a l) (solenoidal l), ← mul_assoc]
    exact (norm_contract_le _ _).trans
      (mul_le_mul_of_nonneg_right (projected l member) (norm_nonneg _))
  · simp [supported l member]

/-- The row bound at mode `0 ∈ Λ` forces `0 <= M`. -/
theorem nonneg_of_row_le {ρ M : ℝ} {L : Lengths} {Λ : AddSubgroup Mode} {a : Coeff}
    (projected : ∀ l ∈ Λ, ‖leray L l (a l)‖ ≤ M * weight ρ L l) : 0 ≤ M := by
  have := projected 0 (zero_mem Λ)
  rw [show leray L 0 (a 0) = 0 by simp [leray], norm_zero] at this
  exact nonneg_of_mul_nonneg_left this (weight_pos ρ L 0)

/-! ### Supported bridges -/

/-- The static sharp terminal row for `Λ`-supported `u`, `v`: the row bound on `Λ` gives
`|(traction u - traction v) i| <= M A_rho(e) + area A_0(e)^2 / 2`. -/
theorem bridge_row_of_supported {nu ρ M : ℝ} {L : Lengths} {Λ : AddSubgroup Mode} (P : Patch)
    {u v : Coeff} {f : Scalar} (viscosity : 0 ≤ nu) (radius : 0 < ρ) (finite_u : InX ρ L u)
    (finite_v : InX ρ L v) (forcing : InS 0 L f) (solenoidal_u : Solenoidal L u)
    (solenoidal_v : Solenoidal L v) (mean_u : MeanZero u) (mean_v : MeanZero v)
    (supported_u : Lattice.Supported Λ u) (supported_v : Lattice.Supported Λ v) (i : Fin 3)
    (projected : ∀ l ∈ Λ, ‖leray L l (row nu L P v i l)‖ ≤ M * weight ρ L l) :
    ‖(traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)) i‖ ≤
      M * normRho ρ L (u - v) + P.area * (1 / 2 * normRho 0 L (u - v) ^ 2) := by
  have finite_e := finite_u.sub finite_v
  have solenoidal_e := solenoidal_sub solenoidal_u solenoidal_v
  have mean_e := meanZero_sub mean_u mean_v
  have diagonal := pressure_diag_le le_rfl (inX_zero radius.le finite_e) solenoidal_e mean_e
  rw [traction_sub_apply P viscosity radius finite_u finite_v forcing solenoidal_u solenoidal_v]
  refine (norm_add_le _ _).trans (add_le_add (norm_pairing_le_of_supported finite_e solenoidal_e
    mean_e (supported_u.sub supported_v) projected) ?_)
  exact ((PiLp.norm_apply_le _ i).trans (pressure_trace_le_normS P diagonal.1)).trans
    (mul_le_mul_of_nonneg_left diagonal.2 P.area_nonneg)

/-- Tangential components of supported fields, `i ≠ axis`: no quadratic term. -/
theorem bridge_row_tangent_of_supported {nu ρ M : ℝ} {L : Lengths} {Λ : AddSubgroup Mode}
    (P : Patch) {u v : Coeff} {f : Scalar} (viscosity : 0 ≤ nu) (radius : 0 < ρ)
    (finite_u : InX ρ L u) (finite_v : InX ρ L v) (forcing : InS 0 L f)
    (solenoidal_u : Solenoidal L u) (solenoidal_v : Solenoidal L v) (mean_u : MeanZero u)
    (mean_v : MeanZero v) (supported_u : Lattice.Supported Λ u)
    (supported_v : Lattice.Supported Λ v) {i : Fin 3} (tangential : i ≠ P.axis)
    (projected : ∀ l ∈ Λ, ‖leray L l (row nu L P v i l)‖ ≤ M * weight ρ L l) :
    ‖(traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)) i‖ ≤
      M * normRho ρ L (u - v) := by
  rw [traction_sub_apply P viscosity radius finite_u finite_v forcing solenoidal_u solenoidal_v,
    pressureTraction_tangent L P _ tangential, add_zero]
  exact norm_pairing_le_of_supported (finite_u.sub finite_v)
    (solenoidal_sub solenoidal_u solenoidal_v) (meanZero_sub mean_u mean_v)
    (supported_u.sub supported_v) projected

/-- The supported row bound at a certified radius `A_rho(u - v) <= r`: `M r + area r^2 / 2`. -/
theorem bridge_row_of_supported_of_checks {nu ρ M r : ℝ} {L : Lengths} {Λ : AddSubgroup Mode}
    (P : Patch) {u v : Coeff} {f : Scalar} (viscosity : 0 ≤ nu) (radius : 0 < ρ)
    (finite_u : InX ρ L u) (finite_v : InX ρ L v) (forcing : InS 0 L f)
    (solenoidal_u : Solenoidal L u) (solenoidal_v : Solenoidal L v) (mean_u : MeanZero u)
    (mean_v : MeanZero v) (supported_u : Lattice.Supported Λ u)
    (supported_v : Lattice.Supported Λ v) (i : Fin 3)
    (projected : ∀ l ∈ Λ, ‖leray L l (row nu L P v i l)‖ ≤ M * weight ρ L l)
    (hR : normRho ρ L (u - v) ≤ r) :
    ‖(traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)) i‖ ≤
      M * r + P.area * (1 / 2 * r ^ 2) := by
  have M_nonneg := nonneg_of_row_le projected
  have A0 := normRho_zero_le radius.le (finite_u.sub finite_v)
  have A0_nonneg := normRho_nonneg 0 L (u - v)
  refine (bridge_row_of_supported P viscosity radius finite_u finite_v forcing solenoidal_u
    solenoidal_v mean_u mean_v supported_u supported_v i projected).trans ?_
  have area := P.area_nonneg
  have square : normRho 0 L (u - v) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ A0_nonneg (A0.trans hR) 2
  have linear := mul_le_mul_of_nonneg_left hR M_nonneg
  have quadratic := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left square
    (by norm_num : (0 : ℝ) ≤ 1 / 2)) area
  linarith

/-! ### Box split on a lattice -/

/-- A row bound on `Λ` from a box bound on the lattice points of the box and a tail bound. -/
theorem row_le_of_box_supported {ρ Mbox Mtail : ℝ} {L : Lengths} {Λ : AddSubgroup Mode}
    {a : Coeff} (N : Fin 3 → ℕ)
    (box : ∀ l ∈ Λ, InBox N l → ‖leray L l (a l)‖ ≤ Mbox * weight ρ L l)
    (tail : ∀ l, ¬ InBox N l → ‖leray L l (a l)‖ ≤ Mtail * weight ρ L l) :
    ∀ l ∈ Λ, ‖leray L l (a l)‖ ≤ max Mbox Mtail * weight ρ L l := fun l member => by
  by_cases inside : InBox N l
  · exact (box l member inside).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (weight_pos ρ L l).le)
  · exact (tail l inside).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (weight_pos ρ L l).le)

/-- The normal row hypothesis on `Λ` from the lattice points of the box and the normal tail. -/
theorem row_le_of_box_tail_supported {nu ρ K Mv Mbox : ℝ} {L : Lengths} {Λ : AddSubgroup Mode}
    (P : Patch) {v : Coeff} (N : Fin 3 → ℕ) (viscosity : 0 ≤ nu) (radius : 0 ≤ ρ)
    (finite_v : InX 0 L v) (moment_v : InH 0 L v) (support : ∀ m, v m ≠ 0 → ‖kappa L m‖ ≤ Mv)
    (cutoff : Mv < K) (check : ∀ a, K * L.L a < 2 * (157 / 50) * ((N a : ℝ) + 1))
    (box : ∀ l ∈ Λ, InBox N l → ‖leray L l (row nu L P v P.axis l)‖ ≤ Mbox * weight ρ L l) :
    ∀ l ∈ Λ, ‖leray L l (row nu L P v P.axis l)‖ ≤
      max Mbox ((4 * nu * √(P.span 0 ^ 2 + P.span 1 ^ 2) + 2 * P.area * H 0 L v / (K - Mv)) *
        Real.exp (-(ρ * K))) * weight ρ L l :=
  row_le_of_box_supported N box fun _ outside => tail_normal P viscosity radius finite_v
    moment_v support cutoff (cutoff_lt_of_not_inBox check outside)

/-- The tangential row hypothesis on `Λ` from the lattice points of the box and the cutoff
tail, `K >= 1/rho`. -/
theorem row_le_of_box_tail_tangent_supported {nu ρ K Mbox : ℝ} {L : Lengths}
    {Λ : AddSubgroup Mode} (P : Patch) (v : Coeff) (N : Fin 3 → ℕ) (viscosity : 0 ≤ nu)
    (radius : 0 < ρ) (large : 1 / ρ ≤ K) {i : Fin 3} (tangential : i ≠ P.axis)
    (check : ∀ a, K * L.L a < 2 * (157 / 50) * ((N a : ℝ) + 1))
    (box : ∀ l ∈ Λ, InBox N l → ‖leray L l (row nu L P v i l)‖ ≤ Mbox * weight ρ L l) :
    ∀ l ∈ Λ, ‖leray L l (row nu L P v i l)‖ ≤
      max Mbox (nu * P.area * (K * Real.exp (-(ρ * K)))) * weight ρ L l :=
  row_le_of_box_supported N box fun _ outside => tail_tangent_cutoff P v viscosity radius large
    tangential (cutoff_lt_of_not_inBox check outside)

/-- The normal static sharp row for supported fields from the lattice points of a box: with
`T = (4 nu sqrt(h_b^2 + h_c^2) + 2 area H_0(v) / (K - Mv)) e^{-rho K}`,
`|(traction u - traction v) a| <= max Mbox T A_rho(e) + area A_0(e)^2 / 2`. -/
theorem bridge_row_of_box_supported {nu ρ K Mv Mbox : ℝ} {L : Lengths} {Λ : AddSubgroup Mode}
    (P : Patch) {u v : Coeff} {f : Scalar} (N : Fin 3 → ℕ) (viscosity : 0 ≤ nu)
    (radius : 0 < ρ) (finite_u : InX ρ L u) (finite_v : InX ρ L v) (forcing : InS 0 L f)
    (solenoidal_u : Solenoidal L u) (solenoidal_v : Solenoidal L v) (mean_u : MeanZero u)
    (mean_v : MeanZero v) (supported_u : Lattice.Supported Λ u)
    (supported_v : Lattice.Supported Λ v) (moment_v : InH 0 L v)
    (support : ∀ m, v m ≠ 0 → ‖kappa L m‖ ≤ Mv) (cutoff : Mv < K)
    (check : ∀ a, K * L.L a < 2 * (157 / 50) * ((N a : ℝ) + 1))
    (box : ∀ l ∈ Λ, InBox N l → ‖leray L l (row nu L P v P.axis l)‖ ≤ Mbox * weight ρ L l) :
    ‖(traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)) P.axis‖ ≤
      max Mbox ((4 * nu * √(P.span 0 ^ 2 + P.span 1 ^ 2) + 2 * P.area * H 0 L v / (K - Mv)) *
        Real.exp (-(ρ * K))) * normRho ρ L (u - v) +
        P.area * (1 / 2 * normRho 0 L (u - v) ^ 2) :=
  bridge_row_of_supported P viscosity radius finite_u finite_v forcing solenoidal_u solenoidal_v
    mean_u mean_v supported_u supported_v P.axis
    (row_le_of_box_tail_supported P N viscosity radius.le (inX_zero radius.le finite_v) moment_v
      support cutoff check box)

/-- The tangential static sharp row for supported fields from the lattice points of a box:
`|(traction u - traction v) i| <= max Mbox (nu area K e^{-rho K}) A_rho(e)` for `K >= 1/rho`. -/
theorem bridge_row_tangent_of_box_supported {nu ρ K Mbox : ℝ} {L : Lengths}
    {Λ : AddSubgroup Mode} (P : Patch) {u v : Coeff} {f : Scalar} (N : Fin 3 → ℕ)
    (viscosity : 0 ≤ nu) (radius : 0 < ρ) (finite_u : InX ρ L u) (finite_v : InX ρ L v)
    (forcing : InS 0 L f) (solenoidal_u : Solenoidal L u) (solenoidal_v : Solenoidal L v)
    (mean_u : MeanZero u) (mean_v : MeanZero v) (supported_u : Lattice.Supported Λ u)
    (supported_v : Lattice.Supported Λ v) (large : 1 / ρ ≤ K) {i : Fin 3}
    (tangential : i ≠ P.axis) (check : ∀ a, K * L.L a < 2 * (157 / 50) * ((N a : ℝ) + 1))
    (box : ∀ l ∈ Λ, InBox N l → ‖leray L l (row nu L P v i l)‖ ≤ Mbox * weight ρ L l) :
    ‖(traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)) i‖ ≤
      max Mbox (nu * P.area * (K * Real.exp (-(ρ * K)))) * normRho ρ L (u - v) :=
  bridge_row_tangent_of_supported P viscosity radius finite_u finite_v forcing solenoidal_u
    solenoidal_v mean_u mean_v supported_u supported_v tangential
    (row_le_of_box_tail_tangent_supported P v N viscosity radius large tangential check box)

/-! ### The fixture lattice -/

/-- Membership in the fixture lattice is the congruence `4 l_0 + l_1 + 2 l_2 ≡ 0 (mod 7)`:
`K m = l` gives `4 l_0 + l_1 + 2 l_2 = 7 (m_0 + m_1 + m_2)`, and conversely
`m = adj K l / 7` is integral. -/
theorem mem_fixtureLattice {l : Mode} :
    l ∈ Lattice.fixtureLattice ↔ (4 * l 0 + l 1 + 2 * l 2) % 7 = 0 := by
  rw [Lattice.fixtureLattice, Lattice.mem_latticeOf]
  constructor
  · rintro ⟨m, image⟩
    have entry : ∀ i, l i = ∑ j, Lattice.fixtureK i j * m j := fun i => by
      rw [← image]
      rfl
    have h0 : l 0 = m 0 + m 1 + 2 * m 2 := by
      rw [entry]
      simp [Lattice.fixtureK, Fin.sum_univ_three]
    have h1 : l 1 = m 0 - m 1 + m 2 := by
      rw [entry]
      simp [Lattice.fixtureK, Fin.sum_univ_three]
      ring
    have h2 : l 2 = m 0 + 2 * m 1 - m 2 := by
      rw [entry]
      simp [Lattice.fixtureK, Fin.sum_univ_three]
      ring
    omega
  · intro divisible
    refine ⟨![(-l 0 + 5 * l 1 + 3 * l 2) / 7, (2 * l 0 - 3 * l 1 + l 2) / 7,
      (3 * l 0 - l 1 - 2 * l 2) / 7], ?_⟩
    ext i
    fin_cases i <;>
      simp [Lattice.fixtureK, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> omega

end Navier.Stokes3Analytic.Observation

/-- info: 'Navier.Stokes3Analytic.Observation.norm_pairing_le_of_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.norm_pairing_le_of_supported

/-- info: 'Navier.Stokes3Analytic.Observation.nonneg_of_row_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.nonneg_of_row_le

/-- info: 'Navier.Stokes3Analytic.Observation.bridge_row_of_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.bridge_row_of_supported

/-- info: 'Navier.Stokes3Analytic.Observation.bridge_row_tangent_of_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.bridge_row_tangent_of_supported

/-- info: 'Navier.Stokes3Analytic.Observation.bridge_row_of_supported_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.bridge_row_of_supported_of_checks

/-- info: 'Navier.Stokes3Analytic.Observation.row_le_of_box_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.row_le_of_box_supported

/-- info: 'Navier.Stokes3Analytic.Observation.row_le_of_box_tail_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.row_le_of_box_tail_supported

/-- info: 'Navier.Stokes3Analytic.Observation.row_le_of_box_tail_tangent_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.row_le_of_box_tail_tangent_supported

/-- info: 'Navier.Stokes3Analytic.Observation.bridge_row_of_box_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.bridge_row_of_box_supported

/-- info: 'Navier.Stokes3Analytic.Observation.bridge_row_tangent_of_box_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.bridge_row_tangent_of_box_supported

/-- info: 'Navier.Stokes3Analytic.Observation.mem_fixtureLattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.mem_fixtureLattice
