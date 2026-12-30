import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Cone

/-! # Uniqueness on an upper section

The potential is the library's Coulomb potential in Euclidean three-space. The site plane
and two marked positions are fixed by a choice of coordinates. There is no sign condition
on the marked charges or side condition on any of the other sites. At a maximum constrained
to the open upper section, nondegeneracy means that the Hessian in regular local coordinates
has trivial kernel. The ordered-pair test is the one used by `Challenge` in the ambient space.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Section

open Chart Challenge Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n}
  {A B C : ℝ} {X Y : Space}

/-- Positions in the site plane, with the marks normalized to abscissas −1 and 1. -/
structure Marks (p : Fin n → Space) (k l : Fin n) : Prop where
  plane : ∀ i, p i 2 = 0
  left : p k = !₂[-1, 0, 0]
  right : p l = !₂[1, 0, 0]

/-- A nondegenerate maximum of V restricted to the upper section. -/
def Maximum (V : Space → ℝ) (A B C : ℝ) (X : Space) : Prop :=
  X ∈ upper A B C ∧ IsLocalMaxOn V (upper A B C) X ∧
    ∀ v ≠ 0, ∃ w, iteratedFDeriv ℝ 2 (V ∘ lift A B C) (coord X) ![v, w] ≠ 0

/-- A constrained stationary point with negative semidefinite Hessian. -/
def Stationary (V : Space → ℝ) (A B C : ℝ) (X : Space) : Prop :=
  X ∈ upper A B C ∧ Cone.Weak (V ∘ lift A B C) (coord X)

/-- Split off each marked charge to leave a nonnegative sum of atoms. -/
def weight (q : Fin n → ℝ) (k l i : Fin n) : ℝ :=
  q i - (if i = k then q k else 0) - (if i = l then q l else 0)

def ca (p : Fin n → Space) (A B : ℝ) (i : Fin n) : ℝ := Circle.lamA A B (p i 0) (p i 1)
def cb (p : Fin n → Space) (A B : ℝ) (i : Fin n) : ℝ := Circle.lamB A B (p i 0) (p i 1)
def cc (p : Fin n → Space) (A C : ℝ) (i : Fin n) : ℝ := Circle.lamC A C (p i 0) (p i 1)

/-- The section potential in the chart, defined wherever all radicands are positive. -/
def profile (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (A B C : ℝ) : Param → ℝ :=
  Cone.value (weight q k l) (ca p A B) (cb p A B) (cc p A C) (-q k) (-q l)

theorem distinct (hp : Marks p k l) : k ≠ l := by
  rintro rfl
  have h := congrArg (fun X : Space => X 0) (hp.left.symm.trans hp.right)
  change (-1 : ℝ) = 1 at h
  norm_num at h

theorem weights_nonneg (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i) :
    ∀ i, 0 ≤ weight q k l i := by
  intro i
  by_cases hk : i = k
  · subst i
    simp [weight, distinct hp]
  by_cases hl : i = l
  · subst i
    simp [weight, (distinct hp).symm]
  simpa [weight, hk, hl] using hq i hk hl

theorem planar_dist (X P : Space) (hP : P 2 = 0) :
    dist X P = Real.sqrt ((X 0 - P 0) ^ 2 + (X 1 - P 1) ^ 2 + X 2 ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_three, Real.dist_eq, sq_abs, hP]

theorem regular (p : Fin n → Space) (hX : X ∈ upper A B C) :
    Cone.Regular (ca p A B) (cb p A B) (cc p A C) (coord X) := by
  refine ⟨(coord_pos hX.1).1, (coord_pos hX.1).2, fun i => ?_⟩
  have h := hX.1
  simp only [ca, cb, cc, coord, TwoSided.L_section _ _ _ _ _ _ _ _ hX.2]
  positivity

theorem atom_eq (hp : Marks p k l) (hX : X ∈ upper A B C) (i : Fin n) :
    Wall.phi (ca p A B i) (cb p A B i) (cc p A C i) (coord X).1 (coord X).2 =
      (dist X (p i))⁻¹ := by
  rw [planar_dist X _ (hp.plane i)]
  exact TwoSided.phi_section A B C _ _ _ _ _ hX.2

theorem mark_left (hp : Marks p k l) (X : Space) : (dist X (p k))⁻¹ = (coord X).1 := by
  rw [planar_dist X _ (hp.plane k), hp.left]
  change (Real.sqrt ((X 0 - -1) ^ 2 + (X 1 - 0) ^ 2 + X 2 ^ 2))⁻¹ = _
  rw [sub_neg_eq_add, sub_zero]
  rfl

theorem mark_right (hp : Marks p k l) (X : Space) : (dist X (p l))⁻¹ = (coord X).2 := by
  rw [planar_dist X _ (hp.plane l), hp.right]
  change (Real.sqrt ((X 0 - 1) ^ 2 + (X 1 - 0) ^ 2 + X 2 ^ 2))⁻¹ = _
  rw [sub_zero]
  rfl

/-- Restricting the actual space potential to the section gives the three-atom profile. -/
theorem profile_eq (hp : Marks p k l) (q : Fin n → ℝ) (hX : X ∈ upper A B C) :
    profile p q k l A B C (coord X) = potential q p X := by
  unfold profile Cone.value potential Electrostatics.Kelvin.potential
  simp only [atom_eq hp hX, weight, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, div_eq_mul_inv,
    mark_left hp, mark_right hp]
  ring

/-- Equality on a whole open neighborhood transfers both orders of derivative. -/
theorem germ (hp : Marks p k l) (q : Fin n → ℝ) (hX : X ∈ upper A B C) :
    potential q p ∘ lift A B C =ᶠ[𝓝 (coord X)] profile p q k l A B C := by
  filter_upwards [(domain_open A B C).mem_nhds (coord_mem hX)] with z hz
  simpa only [Function.comp_apply, coord_lift hz] using (profile_eq hp q (lift_mem hz)).symm

theorem max_iff {V : Space → ℝ} (hX : X ∈ upper A B C) :
    Maximum V A B C X ↔ Local.NondegenerateLocalMax (V ∘ lift A B C) (coord X) := by
  simp only [Maximum, hX, true_and, localMax_iff hX, Local.NondegenerateLocalMax]

theorem profile_max (hp : Marks p k l) (mx : Maximum (potential q p) A B C X) :
    Local.NondegenerateLocalMax (profile p q k l A B C) (coord X) :=
  Cone.nondegenerate_congr ((max_iff mx.1).mp mx) (germ hp q mx.1)

theorem stationary_of_max (hp : Marks p k l) (hY : Y ∈ upper A B C)
    (my : IsLocalMaxOn (potential q p) (upper A B C) Y) :
    Stationary (potential q p) A B C Y := by
  have e := germ hp q hY
  have mx := ((localMax_iff hY).mp my).congr e
  exact ⟨hY, Cone.weak_congr (Cone.weak_of_localMax
    (Cone.smooth (weight q k l) (-q k) (-q l) (regular p hY)) mx) e.symm⟩

/-- In the presence of a nondegenerate section maximum no other point of the upper
section can be stationary with negative semidefinite constrained Hessian. -/
theorem unique_stationary (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (mx : Maximum (potential q p) A B C X)
    (my : Stationary (potential q p) A B C Y) : X = Y := by
  apply coord_inj mx.1 my.1
  exact Cone.unique_weak (weights_nonneg hp hq) (regular p mx.1) (regular p my.1)
    (profile_max hp mx) (Cone.weak_congr my.2 (germ hp q my.1))

/-- A nondegenerate local maximum on the upper section is the only local maximum there,
even allowing a degenerate competitor. -/
theorem unique (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (mx : Maximum (potential q p) A B C X) (hY : Y ∈ upper A B C)
    (my : IsLocalMaxOn (potential q p) (upper A B C) Y) : X = Y :=
  unique_stationary hp hq mx (stationary_of_max hp hY my)

theorem subsingleton (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (A B C : ℝ) : Set.Subsingleton {X | Maximum (potential q p) A B C X} :=
  fun _ mx _ my => unique hp hq mx my.1 my.2.1

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Section
