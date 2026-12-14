import Navier.Semantics.UnitSign.RootCount.Families
import Navier.Semantics.UnitSign.RootCount.Certificate
import Navier.Semantics.UnitSign.RootCount.Floor

/-! Roots of bounded-height polynomials in the open disc `T` on `[0, 1]`.

`RootCount/Jensen`: Jensen's inequality for complex polynomials through the Mahler measure, on
discs and through a linear substitution, and its minimum-modulus reading.
`RootCount/Tangent`: discs tangent to the unit circle at `1`; the weighted count J1
(`tangent_weighted_count`) and the radial sum J5 (`charge_radial_sum`).
`RootCount/Count`: near count J2, count J3 with `|S(p)| ≤ (τ + 5) d^(2/3)`
(`charge_card_le_height`), strip count J4.
`RootCount/Families`: J7, `|S(p)|` unbounded at height one (`charge_card_unbounded`); J8,
sharpness of J1 and exponentially deep roots at bounded distance from `1`.
`RootCount/Certificate`: J6, the certificate height bound with the pair count kept
(`certificate_height_count`, `certificate_height_tangent`).
`RootCount/Floor`: J9, certificates linear in `d` above the floor `p ≥ x^d`
(`floor_root_gap`, `floor_gap_log`, `certificate_floor_linear`); the floor hypothesis is needed
for the per-root gap bound `floor_root_gap` (`floorless_root`, `floorless_not_floor`). -/

/-- info: 'Navier.Semantics.UnitSign.charge_card_le_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.charge_card_le_height
