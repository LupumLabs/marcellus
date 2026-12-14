import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# Exact admission of a pair of winding currents

This checker uses the supplied relative coordinates and signed cut. A
successful check certifies a represented curl filling between two conserved
unit-cut currents. The result concerns the submitted pair. Identification
of every unit-cut current with the same class requires additional evidence
on the complex. Geometric registration and physical norms are model inputs.
-/

namespace Max.WindingTopology

open Matrix

set_option autoImplicit false

/-- Rational incidence and witnesses in common admitted coordinates. -/
structure PairCertificate (face potential cell : Type*) where
  curl : Matrix face potential ℚ
  divergence : Matrix cell face ℚ
  cut : face → ℚ
  thin : face → ℚ
  broad : face → ℚ
  filling : potential → ℚ

namespace PairCertificate

variable {face potential cell : Type*} [Fintype face] [Fintype potential]
  (c : PairCertificate face potential cell)

/-- The relative incidence, signed unit cuts and supplied filling equations. -/
@[mk_iff]
structure Valid : Prop where
  divCurl : c.divergence * c.curl = 0
  cutCurl : c.cut ᵥ* c.curl = 0
  divThin : c.divergence *ᵥ c.thin = 0
  divBroad : c.divergence *ᵥ c.broad = 0
  cutThin : c.cut ⬝ᵥ c.thin = 1
  cutBroad : c.cut ⬝ᵥ c.broad = 1
  fills : c.thin - c.broad = c.curl *ᵥ c.filling

theorem Valid.broad_ne_zero (valid : c.Valid) : c.broad ≠ 0 := by
  intro zero
  simpa [zero] using valid.cutBroad

/-- The signed cut detects a nonzero class for this thin current. -/
theorem Valid.thin_not_curl (valid : c.Valid) (a : potential → ℚ) :
    c.thin ≠ c.curl *ᵥ a := by
  intro eq
  simpa [eq, dotProduct_mulVec, valid.cutCurl] using valid.cutThin

variable [Fintype cell]

instance : Decidable c.Valid :=
  decidable_of_iff _ (valid_iff c).symm

/-- Decide every equation by finite exact rational arithmetic. -/
def check : Bool := decide c.Valid

theorem check_iff : c.check = true ↔ c.Valid := decide_eq_true_iff

theorem check_false_iff : c.check = false ↔ ¬ c.Valid := by
  rw [← Bool.not_eq_true, check_iff]

end PairCertificate

end Max.WindingTopology

/-- info: 'Max.WindingTopology.PairCertificate.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingTopology.PairCertificate.check_iff

/-- info: 'Max.WindingTopology.PairCertificate.Valid.broad_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingTopology.PairCertificate.Valid.broad_ne_zero

/-- info: 'Max.WindingTopology.PairCertificate.Valid.thin_not_curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingTopology.PairCertificate.Valid.thin_not_curl
