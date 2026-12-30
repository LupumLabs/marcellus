import Max.Hypotheses.PolyMax.Index.Reduction.Counts
import Max.Hypotheses.PolyMax.Lone.Dual.Piece
import Max.Hypotheses.PolyMax.Offplane.Determinant

/-! # Positive charges at coplanar sites: the count from the minima in the plane

Positive charges at n ≥ 1 distinct sites of the plane ⟪v, x⟫ = b, with v
a unit vector, and every equilibrium nondegenerate.

Every equilibrium is in the plane (`Offplane.like_plane`). There the sum
W of the weights is positive and the determinant of the derivative of
the field is W times the fold (`Offplane.det_field`). So the determinant
is positive exactly at the equilibria at which the second derivative of
the potential is positive on the nonzero vectors orthogonal to v
(`Offplane.like_iff`). Call these the minima in the plane. By the signed
count (`Index.signed_balance`) their number minus the number of the other
equilibria is 1 − n. Hence the equilibria are finite in number, and
their number plus 1 is n plus twice the number of minima in the plane
(`Offplane.like_card`).

At rigid sites (`Dual.Rigid`) positive charges have at most one minimum
in the plane, so they have at most n + 1 equilibria
(`Offplane.like_rigid`). The library proves rigidity for no sites.

Four coplanar sites are not rigid in general. Let the charges lie in a
set V, and let m pieces of space, each rigid for V on the vectors
orthogonal to v (`Dual.RigidOn`), hold every minimum in the plane. Then
there are at most m minima in the plane, so at most n − 1 + 2m
equilibria (`Offplane.like_pieces`). The library proves rigidity of no
piece.
-/

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Finset Challenge Lone Index
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x : Space} {b : ℝ}

/-- The sum of the weights of positive charges, at least one in number, is positive at a
point that is not a site. -/
private theorem mass_pos (hn : 0 < n) (pos : ∀ i, 0 < q i) (away : ∀ j, x ≠ p j) :
    0 < ∑ j, weight p q x j := by
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact sum_pos (fun j _ => div_pos (pos j) (pow_pos (dist_pos.mpr (away j)) 3)) univ_nonempty

/-- The fold does not change when the charges are negated. -/
private theorem fold_neg (q : Fin n → ℝ) (x : Space) : fold p (-q) x = fold p q x := by
  have e (j : Fin n) : weight p (-q) x j = -weight p q x j := by
    rw [weight,weight,Pi.neg_apply,neg_div]
  simp only [fold,e,neg_mul_neg,sum_neg_distrib,neg_sq]

/-- An equilibrium of positive charges, at least one in number, at sites of a plane is in the
plane. -/
theorem like_plane (level : ∀ j, ⟪v, p j⟫ = b) (hn : 0 < n) (pos : ∀ i, 0 < q i)
    (hx : Equilibrium p q x) : ⟪v, x⟫ = b := by
  have h := congrArg (fun y => ⟪v, y⟫) hx.2
  simp only [field,inner_sum,real_inner_smul_right,inner_sub_right,level,inner_zero_right] at h
  rw [← sum_mul] at h
  rcases mul_eq_zero.mp h with W | e
  · exact absurd W (mass_pos hn pos hx.1).ne'
  · exact sub_eq_zero.mp e

/-- At an equilibrium of positive charges, at least one in number, at sites of the plane where
the inner product with the unit vector v is b, the determinant of the derivative of the field
is positive exactly when the second derivative of the potential is positive on the nonzero
vectors orthogonal to v. -/
theorem like_iff (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (hn : 0 < n) (pos : ∀ i, 0 < q i)
    (hx : Equilibrium p q x) :
    0 < (fderiv ℝ (field p q) x).det ↔
      ∀ a ∈ (ℝ ∙ v)ᗮ, a ≠ 0 → 0 < iteratedFDeriv ℝ 2 (Kelvin.potential p q) x ![a, a] := by
  have on := like_plane level hn pos hx
  have W := mass_pos hn pos hx.1
  have e (j : Fin n) : weight p (-q) x j = -weight p q x j := by
    rw [weight,weight,Pi.neg_apply,neg_div]
  have key : (∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
      iteratedFDeriv ℝ 2 (potential (-q) p) x ![u, u] < 0) ↔ 0 < fold p q x := by
    rw [crest_iff (q := -q) hv level on hx.1,fold_neg]
    simp only [e,sum_neg_distrib]
    exact and_iff_right (by linarith)
  rw [det_field hv level on hx.1,mul_pos_iff_of_pos_left W,← key]
  refine forall_congr' fun a => ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  change (_ → _ → iteratedFDeriv ℝ 2 (Kelvin.potential p (-q)) x ![a, a] < 0) ↔ _
  rw [Dual.potential_neg,iteratedFDeriv_neg_apply,ContinuousMultilinearMap.neg_apply,neg_lt_zero]

/-- Positive charges at n ≥ 1 distinct sites of the plane where the inner product with the
unit vector v is b, with every equilibrium nondegenerate. The equilibria are finite in
number, and their number plus 1 is n plus twice the number of the equilibria at which the
second derivative of the potential is positive on the nonzero vectors orthogonal to v. -/
theorem like_card (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (hn : 0 < n)
    (inj : Function.Injective p) (pos : ∀ i, 0 < q i)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) :
    (equilibria q p).Finite ∧ (equilibria q p).ncard + 1 = n + 2 *
      {x | Equilibrium p q x ∧ ∀ a ∈ (ℝ ∙ v)ᗮ, a ≠ 0 →
        0 < iteratedFDeriv ℝ 2 (Kelvin.potential p q) x ![a, a]}.ncard := by
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have nz (i : Fin n) : q i ≠ 0 := (pos i).ne'
  have Q : 0 < ∑ i, q i := sum_pos (fun i _ => pos i) univ_nonempty
  have good (x : Space) (hx : Equilibrium p q x) : Nondegenerate p q x :=
    ⟨hx,(hessian_iff hx.1).mp (reg x (mem_iff.mpr hx))⟩
  obtain ⟨s,zeros,balance⟩ := signed_balance inj nz (Or.inl Q.ne') good
  have part := card_partition s fun x hx => good x ((zeros x).mp hx)
  have delta : (∑ x ∈ s, orientation (fderiv ℝ (field p q) x).det) =
      ((s.filter fun x => 0 < (fderiv ℝ (field p q) x).det).card : ℝ) -
        ((s.filter fun x => (fderiv ℝ (field p q) x).det < 0).card : ℝ) := by
    simp only [orientation,sum_sub_distrib,sum_boole]
  have o1 : orientation (∑ i, q i) = 1 := by simp [orientation,Q,Q.not_gt]
  have o2 : ∑ i, orientation (q i) = n := by
    have e (i : Fin n) : orientation (q i) = 1 := by simp [orientation,pos i,(pos i).not_gt]
    simp [e]
  rw [delta,o1,o2] at balance
  have all : equilibria q p = ↑s := Set.ext fun x => by rw [mem_iff,mem_coe,zeros]
  have mins : {x | Equilibrium p q x ∧ ∀ a ∈ (ℝ ∙ v)ᗮ, a ≠ 0 →
      0 < iteratedFDeriv ℝ 2 (Kelvin.potential p q) x ![a, a]} =
        ↑(s.filter fun x => 0 < (fderiv ℝ (field p q) x).det) := by
    ext x
    simp only [Set.mem_setOf_eq,coe_filter,zeros]
    exact and_congr_right fun hx => (like_iff hv level hn pos hx).symm
  rw [all,mins,Set.ncard_coe_finset,Set.ncard_coe_finset]
  refine ⟨s.finite_toSet,?_⟩
  have h : (s.card : ℝ) + 1 =
      n + 2 * ((s.filter fun x => 0 < (fderiv ℝ (field p q) x).det).card : ℝ) := by
    rw [← part]
    push_cast
    linarith
  exact_mod_cast h

/-- Positive charges at n ≥ 1 distinct sites of the plane where the inner product with the
unit vector v is b, with every equilibrium nondegenerate: if the sites are rigid on the
vectors orthogonal to v, there are at most n + 1 equilibria. -/
theorem like_rigid (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (hn : 0 < n)
    (inj : Function.Injective p) (pos : ∀ i, 0 < q i)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x)
    (rigid : Dual.Rigid p (ℝ ∙ v)ᗮ) : (equilibria q p).encard ≤ ((n + 1 : ℕ) : ℕ∞) := by
  obtain ⟨fin,card⟩ := like_card hv level hn inj pos reg
  have sub := Dual.rigid_subsingleton rigid pos
  have one := (Set.ncard_le_one sub.finite).mpr fun a ha c hc => sub ha hc
  have le : (equilibria q p).ncard ≤ n + 1 := by omega
  rw [← fin.cast_ncard_eq]
  exact_mod_cast le

/-- Positive charges of a set V at n ≥ 1 distinct sites of the plane where the inner product
with the unit vector v is b, with every equilibrium nondegenerate. Let pieces K j of space,
indexed by a finite type, each be rigid for V on the vectors orthogonal to v, and let every
equilibrium at which the second derivative of the potential is positive on the nonzero
vectors orthogonal to v lie in a piece. Then there are at most n − 1 plus twice the number
of pieces equilibria. -/
theorem like_pieces {J : Type*} [Fintype J] {V : Set (Fin n → ℝ)} {K : J → Set Space}
    (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (hn : 0 < n)
    (inj : Function.Injective p) (pos : ∀ i, 0 < q i)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x)
    (mem : q ∈ V) (rigid : ∀ j, Dual.RigidOn p (ℝ ∙ v)ᗮ V (K j))
    (cover : ∀ x, Equilibrium p q x → (∀ a ∈ (ℝ ∙ v)ᗮ, a ≠ 0 →
      0 < iteratedFDeriv ℝ 2 (Kelvin.potential p q) x ![a, a]) → ∃ j, x ∈ K j) :
    (equilibria q p).encard ≤ ((n - 1 + 2 * Fintype.card J : ℕ) : ℕ∞) := by
  obtain ⟨fin,card⟩ := like_card hv level hn inj pos reg
  have eq : {x | Equilibrium p q x ∧ ∀ a ∈ (ℝ ∙ v)ᗮ, a ≠ 0 →
      0 < iteratedFDeriv ℝ 2 (Kelvin.potential p q) x ![a, a]} =
      {z | (∃ j, z ∈ K j) ∧ Equilibrium p q z ∧ ∀ a ∈ (ℝ ∙ v)ᗮ, a ≠ 0 →
        0 < iteratedFDeriv ℝ 2 (Kelvin.potential p q) z ![a, a]} :=
    Set.ext fun x => ⟨fun h => ⟨cover x h.1 h.2,h⟩,fun h => h.2⟩
  have le := Dual.pieces rigid mem pos
  rw [← eq] at le
  have finM := Set.finite_of_encard_le_coe le
  rw [← finM.cast_ncard_eq] at le
  have le' : {x | Equilibrium p q x ∧ ∀ a ∈ (ℝ ∙ v)ᗮ, a ≠ 0 →
      0 < iteratedFDeriv ℝ 2 (Kelvin.potential p q) x ![a, a]}.ncard ≤ Fintype.card J := by
    exact_mod_cast le
  have all : (equilibria q p).ncard ≤ n - 1 + 2 * Fintype.card J := by omega
  rw [← fin.cast_ncard_eq]
  exact_mod_cast all

end

end Max.Hypotheses.PolyMax.Offplane
