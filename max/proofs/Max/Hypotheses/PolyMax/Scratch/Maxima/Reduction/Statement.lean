import Max.Hypotheses.PolyMax.Offplane.Hessian
import Max.Hypotheses.PolyMax.Offplane.Twin.Form

/-! # Statements for the in-plane part of the crest bound

The plane is ⟪v,x⟫ = b. An oriented transverse vector e in that plane cuts it into the
two open sides of the line through the marked sites. Replacing e by -e exchanges the sides.
Labels count sites. Under injectivity they count positions as well.

The set `maxima` uses the library equilibrium and the Hessian on the plane. The explicit
plane condition matters. A light equilibrium off the plane can have weight sum zero.
`Local.lean` identifies this second derivative test with nondegenerate local maximality.

M, S1, S2 and T1 are propositions. Merely defining them assumes no conjecture.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Statement

open Challenge Lone
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

/-- The marked labels are distinct, both charges are negative, and all others are positive. -/
structure TwoNegative (q : Fin n → ℝ) (k l : Fin n) : Prop where
  ne : k ≠ l
  left : q k < 0
  right : q l < 0
  pos : ∀ j, j ≠ k → j ≠ l → 0 < q j

/-- The sites lie in the plane normal to v at level b. The nonzero transverse vector e
is tangent to that plane and perpendicular to the line between the two distinct sites. -/
structure Frame (p : Fin n → Space) (k l : Fin n) (v : Space) (b : ℝ) (e : Space) : Prop where
  unit : ‖v‖ = 1
  level : ∀ j, ⟪v, p j⟫ = b
  distinct : p k ≠ p l
  tangent : ⟪v, e⟫ = 0
  perp : ⟪e, p l - p k⟫ = 0
  nonzero : e ≠ 0

/-- Strictly negative planar Hessian of the ambient potential at a point. -/
def Down (p : Fin n → Space) (q : Fin n → ℝ) (v x : Space) : Prop :=
  ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0

/-- In-plane crests, counted as points, with sites excluded by the equilibrium predicate. -/
def maxima (p : Fin n → Space) (q : Fin n → ℝ) (v : Space) (b : ℝ) : Set Space :=
  {x ∈ equilibria q p | ⟪v, x⟫ = b ∧ Down p q v x}

/-- Positive sites indexed by their labels. -/
def positive (q : Fin n → ℝ) : Set (Fin n) := {j | 0 < q j}

/-- The part of S strictly on the side of e from o. -/
def above (S : Set Space) (o e : Space) : Set Space := {x ∈ S | 0 < ⟪e, x - o⟫}

/-- Positive sites strictly on the side of e from o. -/
def sources (p : Fin n → Space) (q : Fin n → ℝ) (o e : Space) : Set (Fin n) :=
  {j ∈ positive q | 0 < ⟪e, p j - o⟫}

/-- Positive sites on the axis. These are counted in m and in neither open side. -/
def axial (p : Fin n → Space) (q : Fin n → ℝ) (o e : Space) : Set (Fin n) :=
  {j ∈ positive q | ⟪e, p j - o⟫ = 0}

/-- There is no ordered pair of points of S on opposite open sides. -/
def NoOpposite (S : Set Space) (o e : Space) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, 0 < ⟪e, x - o⟫ → ⟪e, y - o⟫ < 0 → False

/-- M ≤ m for all planes containing the distinct sites of two negative charges and
arbitrarily many positive charges. No global regularity or noncollinearity is assumed. -/
def M : Prop :=
  ∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n} {v : Space} {b : ℝ},
    Function.Injective p → TwoNegative q k l → ‖v‖ = 1 → (∀ j, ⟪v, p j⟫ = b) →
      (maxima p q v b).encard ≤ (positive q).encard

/-- S1 excludes simultaneous maxima on opposite open sides, in every oriented frame. -/
def S1 : Prop :=
  ∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n} {v : Space} {b : ℝ}
    {e : Space}, Function.Injective p → TwoNegative q k l → Frame p k l v b e →
      NoOpposite (maxima p q v b) (p k) e

/-- S2 bounds the maxima on each open side by one plus the number of positive sites
on that side. Orientation is universal, so the bound applies also to -e. -/
def S2 : Prop :=
  ∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n} {v : Space} {b : ℝ}
    {e : Space}, Function.Injective p → TwoNegative q k l → Frame p k l v b e →
      (above (maxima p q v b) (p k) e).encard ≤ (sources p q (p k) e).encard + 1

/-- The `Side.crest_any` contract. Distinct marked positions have nonpositive charges.
At least one other label exists. Every other charge is positive and lies strictly on the
side of -e. Among light equilibria at most one has negative definite planar Hessian. -/
def T1 : Prop :=
  ∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v e : Space} {b : ℝ}
    {k l : Fin n}, ‖v‖ = 1 → (∀ j, ⟪v, p j⟫ = b) → p k ≠ p l →
    ⟪v, e⟫ = 0 → ⟪e, p l - p k⟫ = 0 → e ≠ 0 → q k ≤ 0 → q l ≤ 0 →
    (∀ j, j ≠ k → j ≠ l → 0 < q j) → (∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0) →
    (∃ j, j ≠ k ∧ j ≠ l) → {x ∈ light p q | Down p q v x}.Subsingleton

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Statement
