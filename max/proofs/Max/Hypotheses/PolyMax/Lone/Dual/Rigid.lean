import Max.Hypotheses.PolyMax.Lone.Dual.Hessian

/-! # Rigid sites and the crests of the inverted charges

Sites in space are rigid on a subspace S when, for positive charges t
and t', an equilibrium z of t and a different equilibrium y of t', at
each of which the second derivative of its own potential is positive on
the nonzero directions of S, satisfy U_t(z) < U_t(y) (`Dual.Rigid`).
This is a hypothesis here: the library proves it for no sites.

Positive charges at rigid sites have at most one equilibrium at which
the second derivative is positive on S (`Dual.rigid_subsingleton`).

Let the sites be indexed by `Option ι`, with those of index `some`
carrying negative charges, and call a crest an equilibrium x with
positive potential, with x minus the centre in S, at which the second
derivative is negative on the nonzero directions of S. By `Dual.dual`
and `Dual.dual_negative`, the negated inverted charges at the level of a
crest are positive, the image of the crest is an equilibrium of them,
and the second derivative of their potential there is positive on S.
The inverted charges of two crests differ only at the centre, by the
difference of the levels (`Dual.level_shift`). So if the inverted sites
are rigid on S, of two crests each has the greater potential, and there
is at most one crest (`Dual.crest_subsingleton`).
-/

namespace Max.Hypotheses.PolyMax.Lone.Dual

open Electrostatics Electrostatics.Kelvin EuclideanGeometry Challenge

set_option autoImplicit false
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Sites are rigid on S when, for positive charges t and t', an equilibrium z of t and a
different equilibrium y of t', at each of which the second derivative of its own potential
is positive on the nonzero directions of S, satisfy U_t(z) < U_t(y). -/
def Rigid (s : κ → Space) (S : Submodule ℝ Space) : Prop :=
  ∀ (t t' : κ → ℝ) (z y : Space), (∀ i, 0 < t i) → (∀ i, 0 < t' i) →
    Equilibrium s t z → Equilibrium s t' y →
    (∀ a ∈ S, a ≠ 0 → 0 < iteratedFDeriv ℝ 2 (Kelvin.potential s t) z ![a, a]) →
    (∀ a ∈ S, a ≠ 0 → 0 < iteratedFDeriv ℝ 2 (Kelvin.potential s t') y ![a, a]) →
    z ≠ y → Kelvin.potential s t z < Kelvin.potential s t y

/-- Positive charges at rigid sites have at most one equilibrium at which the second
derivative of the potential is positive on the nonzero directions of S. -/
theorem rigid_subsingleton {s : κ → Space} {S : Submodule ℝ Space} (rigid : Rigid s S)
    {t : κ → ℝ} (pos : ∀ i, 0 < t i) :
    {z | Equilibrium s t z ∧
      ∀ a ∈ S, a ≠ 0 → 0 < iteratedFDeriv ℝ 2 (Kelvin.potential s t) z ![a, a]}.Subsingleton := by
  intro z hz y hy
  by_contra ne
  exact lt_asymm (rigid t t z y pos pos hz.1 hy.1 hz.2 hy.2 ne)
    (rigid t t y z pos pos hy.1 hz.1 hy.2 hz.2 (Ne.symm ne))

/-- The potential of the negated charges is the negated potential. -/
theorem potential_neg (s : κ → Space) (t : κ → ℝ) :
    Kelvin.potential s (-t) = -Kelvin.potential s t := by
  funext y
  simp [Kelvin.potential,neg_div]

/-- Negating the charges keeps the equilibria. -/
theorem equilibrium_neg {s : κ → Space} {t : κ → ℝ} {x : Space} :
    Equilibrium s (-t) x ↔ Equilibrium s t x := by
  have flip : field s (-t) x = -field s t x := by
    simp [field,weight,neg_div]
  simp [Equilibrium,flip]

/-- The inverted charges at two levels differ only at the centre, so their potentials differ
by the difference of the levels over the distance from the centre. -/
theorem level_shift (p : Option ι → Space) (q : Option ι → ℝ) (C C' : ℝ) (y : Space) :
    Kelvin.potential (correctedSites p) (correctedCharges p q C) y =
      Kelvin.potential (correctedSites p) (correctedCharges p q C') y +
        (C' - C) / dist y (p none) := by
  simp only [Kelvin.potential,Fintype.sum_option,correctedCharges,correctedSites,Option.elim,
    Function.comp_apply,inversion_self]
  ring

variable {p : Option ι → Space} {q : Option ι → ℝ} {S : Submodule ℝ Space}

/-- Of two different crests, with the inverted sites rigid on S, the first has the greater
potential. -/
private theorem order (hp : Function.Injective p) (neg : ∀ i, q (some i) < 0)
    (rigid : Rigid (correctedSites p) S) {x y : Space}
    (ex : Equilibrium p q x) (inx : x - p none ∈ S) (px : 0 < Kelvin.potential p q x)
    (hx : ∀ a ∈ S, a ≠ 0 → iteratedFDeriv ℝ 2 (Kelvin.potential p q) x ![a, a] < 0)
    (ey : Equilibrium p q y) (iny : y - p none ∈ S) (py : 0 < Kelvin.potential p q y)
    (hy : ∀ a ∈ S, a ≠ 0 → iteratedFDeriv ℝ 2 (Kelvin.potential p q) y ![a, a] < 0)
    (ne : x ≠ y) : Kelvin.potential p q y < Kelvin.potential p q x := by
  have positive {C : ℝ} (hC : 0 < C) (i : Option ι) : 0 < (-correctedCharges p q C) i := by
    cases i with
    | none => simpa [correctedCharges] using hC
    | some i =>
      have d : 0 < dist (p (some i)) (p none) := dist_pos.mpr (hp.ne (by simp))
      simpa [correctedCharges,charges] using div_neg_of_neg_of_pos (neg i) d
  have convex {z : Space} (ez : Equilibrium p q z) (inz : z - p none ∈ S)
      (hz : ∀ a ∈ S, a ≠ 0 → iteratedFDeriv ℝ 2 (Kelvin.potential p q) z ![a, a] < 0)
      (a : Space) (ha : a ∈ S) (a0 : a ≠ 0) :
      0 < iteratedFDeriv ℝ 2 (Kelvin.potential (correctedSites p)
        (-correctedCharges p q (Kelvin.potential p q z))) (inversion (p none) 1 z) ![a, a] := by
    rw [potential_neg,iteratedFDeriv_neg_apply,ContinuousMultilinearMap.neg_apply]
    exact neg_pos.mpr ((dual_negative hp ez rfl inz).mpr hz a ha a0)
  have dx := dual hp ex rfl
  have dy := dual hp ey rfl
  have lt := rigid _ _ _ _ (positive px) (positive py) (equilibrium_neg.mpr dx.1)
    (equilibrium_neg.mpr dy.1) (convex ex inx hx) (convex ey iny hy)
    ((inversion_injective (p none) one_ne_zero).ne ne)
  rw [potential_neg,Pi.neg_apply,Pi.neg_apply,neg_lt_neg_iff,dx.2.1,
    level_shift p q _ (Kelvin.potential p q y),dy.2.1] at lt
  have away : inversion (p none) 1 y ≠ p none := by
    have h := dy.1.1 none
    rwa [correctedSites,Function.comp_apply,inversion_self] at h
  have d : 0 < dist (inversion (p none) 1 y) (p none) := dist_pos.mpr away
  have low : (Kelvin.potential p q y - Kelvin.potential p q x) /
      dist (inversion (p none) 1 y) (p none) < 0 := by linarith
  by_contra h
  exact absurd low (not_lt.mpr (div_nonneg (sub_nonneg.mpr (not_lt.mp h)) d.le))

/-- With negative charges away from the centre and the inverted sites rigid on S, at most
one equilibrium x has positive potential, x minus the centre in S, and second derivative of
the potential negative on the nonzero directions of S. -/
theorem crest_subsingleton (hp : Function.Injective p) (neg : ∀ i, q (some i) < 0)
    (rigid : Rigid (correctedSites p) S) :
    {x | Equilibrium p q x ∧ x - p none ∈ S ∧ 0 < Kelvin.potential p q x ∧
      ∀ a ∈ S, a ≠ 0 →
        iteratedFDeriv ℝ 2 (Kelvin.potential p q) x ![a, a] < 0}.Subsingleton := by
  intro x hx y hy
  by_contra ne
  exact lt_asymm
    (order hp neg rigid hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 ne)
    (order hp neg rigid hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
      (Ne.symm ne))

end

end Max.Hypotheses.PolyMax.Lone.Dual
