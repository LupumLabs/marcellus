import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The truncated count for a three-dimensional system

After one quadratic row in the spatial block and three rows of degrees
(1,3), there remain m binary rows of degrees (1,2). Their budget tracks
how many spatial equations are still needed and how many second-block
degrees may still be spent on skipped linear factors.
-/

namespace Max.Hypotheses.PolyMax.Bidegree.Truncated

set_option autoImplicit false

/-- Number of subsets of an r-element set with cardinality at most h. -/
def partialSum (r h : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (h+1), r.choose j

/-- Binary rows with k remaining spatial slots. The second term covers
branches which run out of second-block degree early. -/
def binaryWith (s r k h : ℕ) : ℕ :=
  r.choose k * partialSum (r-k) h + ((r+s).choose k - r.choose k) * 2^r

/-- Binary cost at the original spatial degree. -/
def binary (r k h : ℕ) := binaryWith 7 r k h

/-- The parameter s bounds the slack at a terminal spatial reduction. -/
def cutWith (s m h : ℕ) : ℕ :=
  2 * ∑ k ∈ Finset.range 4, Nat.choose 3 k * 3^k * binaryWith s m k h

/-- Two norm choices, then up to three ternary choices. -/
def cut (m h : ℕ) : ℕ :=
  2 * ∑ k ∈ Finset.range 4, Nat.choose 3 k * 3^k * binary m k h

end Max.Hypotheses.PolyMax.Bidegree.Truncated
