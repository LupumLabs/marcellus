import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Wide

/-! # Three charges of mixed signs: the exact count of equilibria

Three charges at sites not on one line, in the plane where the inner product with the unit
vector v is b, one positive at site k and two negative, with every equilibrium nondegenerate.
Call a crest an equilibrium whose weights have nonpositive sum and at which the second
derivative of the potential is negative on the nonzero vectors orthogonal to v, and Q the sum
of the charges.

* `Offplane.three_mixed_count`: the equilibria are finite in number, and their number is twice
  the sum of the number of crests and the number of equilibria whose weights have nonnegative
  sum (`Lone.heavy`), plus the sign of Q (`Index.orientation`), plus 1.
* `Offplane.three_mixed_card`: if Q is not zero, the equilibria are finite in number, and their
  number is twice the number of crests plus 2.
* `Offplane.three_neutral_card`: if Q is zero, the equilibria are finite in number, and their
  number is twice the number of crests plus 1.
* `Offplane.three_mixed_rest`: if there is at most one crest, at most three equilibria are not
  crests.
* `Offplane.three_neutral_of`: if Q is zero and there is at most one crest, there are at most
  three equilibria.
* `Offplane.three_crest_any`: with no hypothesis of nondegeneracy, there is at most one crest.
* `Offplane.three_rest`: at most three equilibria are not crests.
* `Offplane.three_neutral`: three nonzero charges of zero sum at distinct sites of space, with
  every equilibrium nondegenerate, have at most three equilibria.

Proofs. `three_mixed_count`: the sites are distinct, and Q or the sum of the charges times the
sites is not zero (`Offplane.vanish`). So by the signed count (`Index.signed_balance`) the
equilibria are the points of a finite set, and the number of those at which the determinant of
the derivative of the field is positive minus the number of those at which it is negative is
the sign of Q minus the sum of the signs of the charges, that is, the sign of Q plus 1. Every
equilibrium is in the plane (`Offplane.three_plane`), where that determinant is the sum W of
the weights times the fold (`Offplane.det_field`), and W is not zero (`Offplane.three_mass`).
If W < 0, the determinant is negative exactly when the fold is positive, that is, at a crest
(`Offplane.crest_iff`). If W > 0, the opposite charges have the same equilibrium, with weights
of negative sum, and the second derivative of their potential there is nonnegative on a nonzero
vector orthogonal to v and to the displacement from site k (`Lone.transverse`). So by
`Offplane.crest_iff` for the opposite charges the fold, which does not change when the charges
are negated, is not positive, and the determinant, which is not zero, is negative. Hence the
equilibria of negative determinant are the crests and the equilibria with W > 0, and their
number is the number of crests plus the number of equilibria with W ≥ 0. `three_mixed_card` and
`three_neutral_card`: there is exactly one equilibrium with W ≥ 0 if Q < 0
(`Offplane.three_heavy`) and none if Q ≥ 0 (`Lone.heavy_empty`). `three_mixed_rest` and
`three_neutral_of` follow, since the crests are among the equilibria. `three_crest_any`: with σ
the transposition of k and 2, the sites p ∘ σ and the charges q ∘ σ have the potential, the
equilibria and the sums of the weights of p and q, a positive charge at site 2 and negative
charges at sites 0 and 1, so `Triangle.crest_wide` with `Triangle.wide` applies. `three_rest`
is `three_mixed_rest` with `three_crest_any`. `three_neutral`: on one line there are at most
two equilibria (`Offplane.three_collinear`); otherwise the charges, of zero sum, are one
positive and two negative or the opposite of these, which have the same equilibria, all
nondegenerate (`Offplane.reg_neg`), and `three_neutral_of` with `three_crest_any` applies.

`three_crest_any`, `three_rest` and `three_neutral` rest on `Triangle.wide`.
-/

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Electrostatics.Kelvin EuclideanGeometry Finset Challenge Lone Index
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {p : Fin 3 → Space} {q : Fin 3 → ℝ} {k : Fin 3} {v x : Space} {b : ℝ}

/-- The sites are the three points p 0, p 1 and p 2. -/
private theorem range_three : Set.range p = {p 0, p 1, p 2} := by
  ext y
  simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl) <;> exact ⟨_,rfl⟩

/-- The orientation of a positive real is 1. -/
private theorem orientation_pos {d : ℝ} (h : 0 < d) : orientation d = 1 := by
  simp [orientation,h,h.not_gt]

/-- The orientation of a negative real is -1. -/
private theorem orientation_neg {d : ℝ} (h : d < 0) : orientation d = -1 := by
  simp [orientation,h,h.not_gt]

/-- With the charge at site k positive and the other two negative, every charge is nonzero. -/
private theorem nonzero (hk : 0 < q k) (neg : ∀ j, j ≠ k → q j < 0) (j : Fin 3) : q j ≠ 0 := by
  rcases eq_or_ne j k with rfl | h
  · exact hk.ne'
  · exact (neg j h).ne

/-- The fold does not change when the charges are negated. -/
private theorem fold_flip (q : Fin 3 → ℝ) (x : Space) : fold p (-q) x = fold p q x := by
  have e (j : Fin 3) : weight p (-q) x j = -weight p q x j := by
    rw [weight,weight,Pi.neg_apply,neg_div]
  simp only [fold,e,neg_mul_neg,sum_neg_distrib,neg_sq]

/-- For a nonzero vector a orthogonal to the unit vector v, some nonzero vector is orthogonal to
v and to a. -/
private theorem normal (hv : ‖v‖ = 1) {a : Space} (ha : ⟪v, a⟫ = 0) (a0 : a ≠ 0) :
    ∃ u : Space, ⟪v, u⟫ = 0 ∧ u ≠ 0 ∧ ⟪a, u⟫ = 0 := by
  obtain ⟨e₁,e₂,n₁,n₂,orth,v₁,v₂,span⟩ := frame hv
  have s₁ : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq,n₁,one_pow]
  have s₂ : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq,n₂,one_pow]
  have o₂ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm,orth]
  refine ⟨⟪a, e₂⟫ • e₁ - ⟪a, e₁⟫ • e₂,?_,fun h => a0 ?_,?_⟩
  · rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,v₁,v₂]
    ring
  · have h₁ := congrArg (fun y => ⟪y, e₁⟫) h
    have h₂ := congrArg (fun y => ⟪y, e₂⟫) h
    simp only [inner_sub_left,real_inner_smul_left,s₁,s₂,orth,o₂,inner_zero_left] at h₁ h₂
    rw [span a ha]
    have A : ⟪a, e₁⟫ = 0 := by linarith
    have B : ⟪a, e₂⟫ = 0 := by linarith
    rw [A,B,zero_smul,zero_smul,add_zero]
  · rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
    ring

/-- With the charge at site k positive and the other two negative, at sites not on one line in
the plane where the inner product with the unit vector v is b, the fold at an equilibrium in
the plane whose weights have nonnegative sum is not positive. -/
private theorem heavy_fold (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, p i⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (hk : 0 < q k) (neg : ∀ j, j ≠ k → q j < 0)
    (hx : x ∈ heavy p q) (on : ⟪v, x⟫ = b) : fold p q x ≤ 0 := by
  have away := (mem_iff.mp hx.1).1
  have hx' : x ∈ light p (-q) := by
    rw [light_neg]
    exact hx
  have pos' (j : Fin 3) (jk : j ≠ k) : 0 < (-q) j := neg_pos.mpr (neg j jk)
  have flat : ⟪v, x - p k⟫ = 0 := by rw [inner_sub_right,on,level,sub_self]
  obtain ⟨u,hu,u0,perp⟩ := normal hv flat (sub_ne_zero.mpr (away k))
  have nonneg := transverse pos' hx' perp
  have W : ∑ j, weight p (-q) x j < 0 := lt_of_le_of_ne hx'.2
    (three_mass line (fun j => neg_ne_zero.mpr (nonzero hk neg j)) hx'.1)
  by_contra h
  have crest := (crest_iff (q := -q) hv level on away).mpr
    ⟨W,by rw [fold_flip]; exact lt_of_not_ge h⟩
  exact (crest u hu u0).not_ge nonneg

/-- At an equilibrium of three charges at sites not on one line, in the plane where the inner
product with the unit vector v is b, one positive at site k and two negative, with every
equilibrium nondegenerate, the determinant of the derivative of the field is negative exactly
when the weights have nonpositive sum and the second derivative of the potential is negative
on the nonzero vectors orthogonal to v, or the weights have nonnegative sum. -/
private theorem det_neg_iff (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, p i⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (hk : 0 < q k) (neg : ∀ j, j ≠ k → q j < 0)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x)
    (hx : x ∈ equilibria q p) :
    (fderiv ℝ (field p q) x).det < 0 ↔
      x ∈ {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
        iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0} ∨ x ∈ heavy p q := by
  have away := (mem_iff.mp hx).1
  have on := three_plane level line (nonzero hk neg) hx
  have W := three_mass line (nonzero hk neg) hx
  have ne : (fderiv ℝ (field p q) x).det ≠ 0 :=
    (det_ne_iff_bijective _).mpr ((hessian_iff away).mp (reg x hx))
  rw [det_field hv level on away] at ne ⊢
  constructor
  · intro d
    rcases lt_or_gt_of_ne W with w | w
    · have f : 0 < fold p q x := by
        by_contra h
        exact absurd (mul_nonneg_of_nonpos_of_nonpos w.le (not_lt.mp h)) (not_le.mpr d)
      exact Or.inl ⟨⟨hx,w.le⟩,(crest_iff hv level on away).mpr ⟨w,f⟩⟩
    · exact Or.inr ⟨hx,w.le⟩
  · rintro (⟨-,c⟩ | h)
    · obtain ⟨w,f⟩ := (crest_iff hv level on away).mp c
      exact mul_neg_of_neg_of_pos w f
    · have w : 0 < ∑ j, weight p q x j := lt_of_le_of_ne h.2 (Ne.symm W)
      exact lt_of_le_of_ne
        (mul_nonpos_of_nonneg_of_nonpos w.le (heavy_fold hv level line hk neg h on)) ne

/-- Three charges at sites not on one line, in the plane where the inner product with the unit
vector v is b, one positive at site k and two negative, with every equilibrium nondegenerate.
The equilibria are finite in number, and their number is twice the sum of the number of
equilibria with weights of nonpositive sum and second derivative of the potential negative on
the nonzero vectors orthogonal to v and the number of equilibria with weights of nonnegative
sum, plus the sign of the sum of the charges (`Index.orientation`), plus 1. -/
theorem three_mixed_count (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, p i⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (hk : 0 < q k) (neg : ∀ j, j ≠ k → q j < 0)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) :
    (equilibria q p).Finite ∧ ((equilibria q p).ncard : ℝ) =
      2 * (({x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
        iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0}.ncard : ℝ) + (heavy p q).ncard) +
          (orientation (∑ i, q i) + 1) := by
  classical
  have nz := nonzero hk neg
  have far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0 := by
    by_contra h
    rw [not_or,not_not,not_not] at h
    have line' : ¬Collinear ℝ {p 0, p 1, p 2} := by rwa [← range_three]
    have zero := vanish h.1 h.2 line' fun m m0 m1 m2 => by
      fin_cases m <;>
        first
        | exact absurd rfl m0
        | exact absurd rfl m1
        | exact absurd rfl m2
    exact nz 0 (congrFun zero 0)
  have good (x : Space) (hx : Equilibrium p q x) : Nondegenerate p q x :=
    ⟨hx,(hessian_iff hx.1).mp (reg x (mem_iff.mpr hx))⟩
  obtain ⟨s,zeros,balance⟩ := signed_balance (three_injective line) nz far good
  have all : equilibria q p = ↑s := Set.ext fun x => by rw [mem_iff,mem_coe,zeros]
  have part := card_partition s fun x hx => good x ((zeros x).mp hx)
  have delta : (∑ x ∈ s, orientation (fderiv ℝ (field p q) x).det) =
      ((s.filter fun x => 0 < (fderiv ℝ (field p q) x).det).card : ℝ) -
        ((s.filter fun x => (fderiv ℝ (field p q) x).det < 0).card : ℝ) := by
    simp only [orientation,sum_sub_distrib,sum_boole]
  have o2 : ∑ i, orientation (q i) = -1 := by
    rw [← add_sum_erase univ _ (mem_univ k),orientation_pos hk,
      sum_congr rfl fun j hj => orientation_neg (neg j (ne_of_mem_erase hj)),sum_const,
      card_erase_of_mem (mem_univ k)]
    simp
    norm_num
  set C := {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
    iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0} with hC
  have fin : (equilibria q p).Finite := by
    rw [all]
    exact s.finite_toSet
  have subC : C ⊆ equilibria q p := fun x hx => hx.1.1
  have subH : heavy p q ⊆ equilibria q p := fun x hx => hx.1
  have split : ((s.filter fun x => (fderiv ℝ (field p q) x).det < 0 : Finset Space) :
      Set Space) = C ∪ heavy p q := by
    ext x
    rw [mem_coe,mem_filter]
    constructor
    · rintro ⟨xs,d⟩
      have hx : x ∈ equilibria q p := by
        rw [all]
        exact xs
      exact (det_neg_iff hv level line hk neg reg hx).mp d
    · intro h
      have hx : x ∈ equilibria q p := h.elim (fun c => subC c) fun c => subH c
      refine ⟨?_,(det_neg_iff hv level line hk neg reg hx).mpr h⟩
      rw [all] at hx
      exact hx
  have dis : Disjoint C (heavy p q) := by
    rw [Set.disjoint_left]
    intro x hc hh
    exact three_mass line nz hh.1 (le_antisymm hc.1.2 hh.2)
  have count : (s.filter fun x => (fderiv ℝ (field p q) x).det < 0).card =
      C.ncard + (heavy p q).ncard := by
    rw [← Set.ncard_coe_finset,split,Set.ncard_union_eq dis (fin.subset subC) (fin.subset subH)]
  have count' : ((s.filter fun x => (fderiv ℝ (field p q) x).det < 0).card : ℝ) =
      (C.ncard : ℝ) + (heavy p q).ncard := by
    exact_mod_cast count
  have part' : ((s.filter fun x => 0 < (fderiv ℝ (field p q) x).det).card : ℝ) +
      ((s.filter fun x => (fderiv ℝ (field p q) x).det < 0).card : ℝ) = s.card := by
    exact_mod_cast part
  refine ⟨fin,?_⟩
  rw [all,Set.ncard_coe_finset]
  rw [delta,o2] at balance
  linarith

/-- Three charges at sites not on one line, in the plane where the inner product with the unit
vector v is b, one positive at site k and two negative, with every equilibrium nondegenerate
and nonzero sum of the charges. The equilibria are finite in number, and their number is twice
the number of equilibria with weights of nonpositive sum and second derivative of the potential
negative on the nonzero vectors orthogonal to v, plus 2. -/
theorem three_mixed_card (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, p i⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (hk : 0 < q k) (neg : ∀ j, j ≠ k → q j < 0)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x)
    (total : ∑ i, q i ≠ 0) :
    (equilibria q p).Finite ∧ (equilibria q p).ncard =
      2 * {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
        iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0}.ncard + 2 := by
  obtain ⟨fin,count⟩ := three_mixed_count hv level line hk neg reg
  set C := {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
    iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0} with hC
  refine ⟨fin,?_⟩
  have e : ((equilibria q p).ncard : ℝ) = 2 * (C.ncard : ℝ) + 2 := by
    rcases lt_or_gt_of_ne total with t | t
    · obtain ⟨y,hy⟩ := three_heavy line hk neg t
      rw [hy,Set.ncard_singleton,orientation_neg t] at count
      rw [count]
      push_cast
      ring
    · rw [heavy_empty line neg t.le,Set.ncard_empty,orientation_pos t] at count
      rw [count]
      push_cast
      ring
  exact_mod_cast e

/-- Three charges at sites not on one line, in the plane where the inner product with the unit
vector v is b, one positive at site k and two negative, with every equilibrium nondegenerate
and zero sum of the charges. The equilibria are finite in number, and their number is twice
the number of equilibria with weights of nonpositive sum and second derivative of the potential
negative on the nonzero vectors orthogonal to v, plus 1. -/
theorem three_neutral_card (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, p i⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (hk : 0 < q k) (neg : ∀ j, j ≠ k → q j < 0)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x)
    (total : ∑ i, q i = 0) :
    (equilibria q p).Finite ∧ (equilibria q p).ncard =
      2 * {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
        iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0}.ncard + 1 := by
  obtain ⟨fin,count⟩ := three_mixed_count hv level line hk neg reg
  set C := {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
    iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0} with hC
  refine ⟨fin,?_⟩
  have o : orientation (∑ i, q i) = 0 := by simp [orientation,total]
  rw [heavy_empty line neg total.ge,Set.ncard_empty,o] at count
  have e : ((equilibria q p).ncard : ℝ) = 2 * (C.ncard : ℝ) + 1 := by
    rw [count]
    push_cast
    ring
  exact_mod_cast e

/-- Three charges at sites not on one line, in the plane where the inner product with the unit
vector v is b, one positive at site k and two negative, with every equilibrium nondegenerate:
if at most one equilibrium has weights of nonpositive sum and second derivative of the
potential negative on the nonzero vectors orthogonal to v, then at most three equilibria are
not of this kind. -/
theorem three_mixed_rest (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, p i⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (hk : 0 < q k) (neg : ∀ j, j ≠ k → q j < 0)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x)
    (crest : {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0}.Subsingleton) :
    (equilibria q p \ {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0}).encard ≤ 3 := by
  set C := {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
    iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0} with hC
  have sub : C ⊆ equilibria q p := fun x hx => hx.1.1
  have size : ∃ m ≤ 2, (equilibria q p).Finite ∧ (equilibria q p).ncard = 2 * C.ncard + m := by
    by_cases total : ∑ i, q i = 0
    · exact ⟨1,by norm_num,three_neutral_card hv level line hk neg reg total⟩
    · exact ⟨2,le_rfl,three_mixed_card hv level line hk neg reg total⟩
  obtain ⟨m,m2,fin,card⟩ := size
  have one : C.ncard ≤ 1 := (Set.ncard_le_one_iff (fin.subset sub)).mpr fun a c => crest a c
  have rest := Set.ncard_sdiff_add_ncard_of_subset sub fin
  rw [← (fin.sdiff (t := C)).cast_ncard_eq]
  exact_mod_cast (show (equilibria q p \ C).ncard ≤ 3 by omega)

/-- Three charges of zero sum at sites not on one line, in the plane where the inner product
with the unit vector v is b, one positive at site k and two negative, with every equilibrium
nondegenerate: if at most one equilibrium has weights of nonpositive sum and second derivative
of the potential negative on the nonzero vectors orthogonal to v, there are at most three
equilibria. -/
theorem three_neutral_of (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, p i⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (hk : 0 < q k) (neg : ∀ j, j ≠ k → q j < 0)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x)
    (total : ∑ i, q i = 0)
    (crest : {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0}.Subsingleton) :
    (equilibria q p).encard ≤ 3 := by
  obtain ⟨fin,card⟩ := three_neutral_card hv level line hk neg reg total
  have sub : {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0} ⊆ equilibria q p :=
    fun x hx => hx.1.1
  have one := (Set.ncard_le_one_iff (fin.subset sub)).mpr fun a c => crest a c
  rw [← fin.cast_ncard_eq]
  exact_mod_cast (show (equilibria q p).ncard ≤ 3 by omega)

/-- Relabelling the sites and the charges keeps the equilibria. -/
private theorem equilibria_comp (e : Fin 3 ≃ Fin 3) :
    equilibria (q ∘ e) (p ∘ e) = equilibria q p :=
  Set.ext fun x => by rw [mem_iff,mem_iff,Dual.equilibrium_comp]

/-- Relabelling keeps the sites off a line. -/
private theorem line_comp (e : Fin 3 ≃ Fin 3) (line : ¬Collinear ℝ (Set.range p)) :
    ¬Collinear ℝ (Set.range (p ∘ e)) := by
  rwa [e.surjective.range_comp]

/-- Three charges at sites not on one line, in the plane where the inner product with the unit
vector v is b, one positive at site k and two negative: at most one equilibrium has weights of
nonpositive sum and second derivative of the potential negative on the nonzero vectors
orthogonal to v. -/
theorem three_crest_any (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, p i⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (hk : 0 < q k) (neg : ∀ j, j ≠ k → q j < 0) :
    {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0}.Subsingleton := by
  have pot : potential (q ∘ Equiv.swap k 2) (p ∘ Equiv.swap k 2) = potential q p :=
    Dual.potential_comp _ p q
  have hl : light (p ∘ Equiv.swap k 2) (q ∘ Equiv.swap k 2) = light p q := by
    ext x
    simp only [light,Set.mem_setOf_eq,equilibria_comp,Dual.mass_comp]
  have h2 : 0 < (q ∘ Equiv.swap k 2) 2 := by
    rwa [Function.comp_apply,Equiv.swap_apply_right]
  have hn (j : Fin 3) (hj : j ≠ 2) : (q ∘ Equiv.swap k 2) j < 0 := by
    refine neg _ ?_
    rwa [Ne,Equiv.swap_apply_eq_iff,Equiv.swap_apply_left]
  have crest := Triangle.crest_wide (p := p ∘ Equiv.swap k 2) hv (fun j => level _)
    (line_comp _ line) h2 hn (Triangle.wide (line_comp _ line))
  rwa [hl,pot] at crest

/-- Three charges at sites not on one line, in the plane where the inner product with the unit
vector v is b, one positive at site k and two negative, with every equilibrium nondegenerate:
at most three equilibria do not have both weights of nonpositive sum and second derivative of
the potential negative on the nonzero vectors orthogonal to v. -/
theorem three_rest (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, p i⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (hk : 0 < q k) (neg : ∀ j, j ≠ k → q j < 0)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) :
    (equilibria q p \ {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0}).encard ≤ 3 :=
  three_mixed_rest hv level line hk neg reg (three_crest_any hv level line hk neg)

/-- Three nonzero reals are all positive, or all negative, or one of them is positive and the
other two negative, or one is negative and the other two positive. -/
private theorem signs (nz : ∀ i, q i ≠ 0) :
    (∀ i, 0 < q i) ∨ (∀ i, q i < 0) ∨
      ∃ k, (0 < q k ∧ ∀ j, j ≠ k → q j < 0) ∨ (0 < (-q) k ∧ ∀ j, j ≠ k → (-q) j < 0) := by
  rcases lt_or_gt_of_ne (nz 0) with a | a <;> rcases lt_or_gt_of_ne (nz 1) with b | b <;>
    rcases lt_or_gt_of_ne (nz 2) with c | c
  · exact Or.inr (Or.inl (by simp [Fin.forall_fin_succ,a,b,c]))
  · exact Or.inr (Or.inr ⟨2,Or.inl (by simp [Fin.forall_fin_succ,a,b,c])⟩)
  · exact Or.inr (Or.inr ⟨1,Or.inl (by simp [Fin.forall_fin_succ,a,b,c])⟩)
  · exact Or.inr (Or.inr ⟨0,Or.inr (by simp [Fin.forall_fin_succ,a,b,c])⟩)
  · exact Or.inr (Or.inr ⟨0,Or.inl (by simp [Fin.forall_fin_succ,a,b,c])⟩)
  · exact Or.inr (Or.inr ⟨1,Or.inr (by simp [Fin.forall_fin_succ,a,b,c])⟩)
  · exact Or.inr (Or.inr ⟨2,Or.inr (by simp [Fin.forall_fin_succ,a,b,c])⟩)
  · exact Or.inl (by simp [Fin.forall_fin_succ,a,b,c])

/-- Three nonzero charges of zero sum at distinct sites of space, with every equilibrium
nondegenerate, have at most three equilibria. -/
theorem three_neutral (inj : Function.Injective p) (nz : ∀ i, q i ≠ 0)
    (total : ∑ i, q i = 0)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) :
    (equilibria q p).encard ≤ 3 := by
  by_cases line : Collinear ℝ (Set.range p)
  · exact (three_collinear inj nz reg line).trans (by norm_num)
  obtain ⟨v,hv,b,level⟩ := three_level p
  rcases signs nz with h | h | ⟨k,⟨hk,hn⟩ | ⟨hk,hn⟩⟩
  · exact absurd total (sum_pos (fun i _ => h i) univ_nonempty).ne'
  · exact absurd total (sum_neg (fun i _ => h i) univ_nonempty).ne
  · exact three_neutral_of hv level line hk hn reg total (three_crest_any hv level line hk hn)
  · rw [← equilibria_neg]
    exact three_neutral_of hv level line hk hn (reg_neg reg)
      (by simp only [Pi.neg_apply,sum_neg_distrib,total,neg_zero])
      (three_crest_any hv level line hk hn)

end

end Max.Hypotheses.PolyMax.Offplane
