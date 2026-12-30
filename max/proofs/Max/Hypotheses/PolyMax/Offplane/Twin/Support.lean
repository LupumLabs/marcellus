import Max.Hypotheses.PolyMax.Lone.Hidden.Marked
import Max.Hypotheses.PolyMax.Lone.Positive

/-! # The potential against an equilibrium, with marked sites

Mark a set of sites and let every charge outside it be nonnegative. By
the identity `Lone.excess`, the potential at a point that is not a site
is at least its value at an equilibrium, plus the sum over the marked
sites of the charge times `Lone.gap` of the two distances to the site,
minus half the sum of the weights at the equilibrium times the squared
distance between the two points (`Twin.support`). No plane and no sign
of a marked charge is assumed. This statement and the next two are
`Hidden.support`, `Hidden.marked_min` and `Hidden.marked_eq`, which are
for sites of any real inner product space, read for sites of space.

Let the weights at the equilibrium have nonpositive sum. Among the
points that are not sites and are at its distance from every marked
site, the potential is least at the equilibrium (`Twin.marked_min`). If
the charges outside the marked set are positive, a point of that kind
with the same potential is at the distance of the equilibrium from
every site (`Twin.marked_eq`). `Twin.marked_max` is the statement for
charges outside the marked set that are nonpositive and weights of
nonnegative sum, with greatest in place of least.

An equilibrium off a plane through all sites has weights of nonpositive
sum and of nonnegative sum (`Twin.side_light`, `Twin.side_heavy`), so
these statements apply to it.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Twin

open Electrostatics Finset Challenge Lone
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x y : Space} {b : ℝ}
  {S : Finset (Fin n)}

/-- With every charge outside the marked set S nonnegative, let x be an equilibrium and y a
point that is not a site. The potential at y is at least the potential at x, plus the sum
over the marked sites of the charge times `Lone.gap` of the distances of x and of y to the
site, minus half the sum of the weights at x times the squared distance from x to y. -/
theorem support (pos : ∀ j ∉ S, 0 ≤ q j) (hx : x ∈ equilibria q p) (hy : ∀ j, y ≠ p j) :
    potential q p x + ∑ k ∈ S, q k * gap (dist x (p k)) (dist y (p k)) -
      (∑ j, weight p q x j) / 2 * dist y x ^ 2 ≤ potential q p y :=
  Hidden.support pos (mem_iff.mp hx) hy

/-- With every charge outside the marked set S nonnegative, an equilibrium whose weights have
nonpositive sum minimizes the potential among the points that are not sites and are at its
distance from every marked site. -/
theorem marked_min (pos : ∀ j ∉ S, 0 ≤ q j) (hx : x ∈ light p q) (hy : ∀ j, y ≠ p j)
    (same : ∀ k ∈ S, dist y (p k) = dist x (p k)) : potential q p x ≤ potential q p y :=
  Hidden.marked_min pos (mem_iff.mp hx.1) hx.2 hy same

/-- With every charge outside the marked set S positive, let x be an equilibrium whose
weights have nonpositive sum. A point that is not a site, at the distance of x from every
marked site and with the potential of x, is at the distance of x from every site. -/
theorem marked_eq (pos : ∀ j ∉ S, 0 < q j) (hx : x ∈ light p q) (hy : ∀ j, y ≠ p j)
    (same : ∀ k ∈ S, dist y (p k) = dist x (p k))
    (eq : potential q p y = potential q p x) (j : Fin n) : dist y (p j) = dist x (p j) :=
  Hidden.marked_eq pos (mem_iff.mp hx.1) hx.2 hy same eq j

/-- With every charge outside the marked set S nonpositive, an equilibrium whose weights have
nonnegative sum maximizes the potential among the points that are not sites and are at its
distance from every marked site. -/
theorem marked_max (neg : ∀ j ∉ S, q j ≤ 0) (hx : x ∈ heavy p q) (hy : ∀ j, y ≠ p j)
    (same : ∀ k ∈ S, dist y (p k) = dist x (p k)) : potential q p y ≤ potential q p x := by
  rw [← light_neg] at hx
  have h := marked_min (q := -q) (S := S) (fun j hj => neg_nonneg.mpr (neg j hj)) hx hy same
  rwa [potential_neg,Pi.neg_apply,Pi.neg_apply,neg_le_neg_iff] at h

/-- An equilibrium off the plane of coplanar sites has weights of nonpositive sum. -/
theorem side_light {s : ℝ} (level : ∀ j, ⟪v, p j⟫ = b) (hx : x ∈ side p q v b s) :
    x ∈ light p q :=
  ⟨hx.1,((equilibrium_iff level (side_off hx)).mp hx.1).1.le⟩

/-- An equilibrium off the plane of coplanar sites has weights of nonnegative sum. -/
theorem side_heavy {s : ℝ} (level : ∀ j, ⟪v, p j⟫ = b) (hx : x ∈ side p q v b s) :
    x ∈ heavy p q :=
  ⟨hx.1,((equilibrium_iff level (side_off hx)).mp hx.1).1.ge⟩

end
end Max.Hypotheses.PolyMax.Offplane.Twin
