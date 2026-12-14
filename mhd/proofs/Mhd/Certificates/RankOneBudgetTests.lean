import Mhd.Certificates.RankOneBudget
import Mathlib.Tactic.NormNum

/-! The singular and full-rank thresholds have different supporting minors. -/

namespace Mhd.Certificates.RankOneBudget.Tests

/-- On the rank-one face the determinant comparison alone accepts every budget. -/
example : let A : RankOneBudget := ⟨1,1,1,2,2⟩
    A.det = 0 ∧ A.charge = 0 ∧ A.price = 4 ∧ ¬ A.Covered 3 ∧ A.Covered 4 ∧ ¬ A.Interior 5 := by
  norm_num [price,det,charge,Covered,Interior]

/-- A charge transverse to a zero diagonal cannot be funded. -/
example (t : ℝ) : ¬ (RankOneBudget.mk 0 0 1 1 0).Covered t := by
  simp [Covered]

/-- Both diagonal tests pass at one, but the joint price is two. -/
example : let A : RankOneBudget := ⟨1,0,1,1,1⟩
    A.price = 2 ∧ ¬ A.Covered 1 ∧ A.Covered 2 ∧ ¬ A.Interior 2 ∧ A.Interior 3 := by
  norm_num [price,det,charge,Covered,Interior]

end Mhd.Certificates.RankOneBudget.Tests

/-- info: 'Mhd.Certificates.RankOneBudget.covered_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.RankOneBudget.covered_iff

/-- info: 'Mhd.Certificates.RankOneBudget.interior_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.RankOneBudget.interior_iff

/-- info: 'Mhd.Certificates.RankOneBudget.price_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.RankOneBudget.price_iff

/-- info: 'Mhd.Certificates.RankOneBudget.covered_iff_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.RankOneBudget.covered_iff_lift

/-- info: 'Mhd.Certificates.RankOneBudget.interior_iff_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.RankOneBudget.interior_iff_lift
