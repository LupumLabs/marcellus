import Max.Hypotheses.PolyMax.Cauchy
import Max.Hypotheses.PolyMax.Index.Reduction.Counts
import Max.Hypotheses.PolyMax.Offplane.Like
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Rigid

/-! # Three charges: at most four equilibria from the inequality on the frontier

Three nonzero charges at sites not on one line, with every equilibrium
nondegenerate. The equilibria are finite in number, and by the signed
count (`Index.signed_card`) their number is twice the size of the
smaller of two classes, the determinant of the derivative of the field
being positive or negative, plus |sign Q − Σ sign qᵢ|, with Q the sum of
the charges.

Every equilibrium is in the plane of the sites, where that determinant
is the sum W of the weights times the fold (`Offplane.det_field`). So
the class of positive determinant with W > 0 is where the second
derivative of the potential is positive on the plane, and the class of
negative determinant with W < 0 is where it is negative on the plane.

For three positive charges W > 0 everywhere, the first class has at most
one point when the triangle is rigid, and the second has two points more
than the first, so there are at most four (`Offplane.three_like`, from
`Offplane.like_rigid`). For one positive and two
negative charges the class of negative determinant has at most one point
with W < 0 (`Triangle.crest`) and at most one with W > 0
(`Lone.heavy_plane`), none when Q ≥ 0 (`Lone.heavy_empty`); the count is
at most 2 · 2 + 0 when Q < 0 and at most 2 · 1 + 2 when Q ≥ 0
(`Offplane.three_mixed`). Both use the inequality on the frontier
(`Triangle.Edge`): for the triangle itself in the first case, for its
image under inversion about the site of the positive charge in the
second. `Offplane.three_mixed_of` gives at most four equilibria for one
positive and two negative charges at sites not on one line, with every
equilibrium nondegenerate, from the conclusion of `Triangle.crest` taken
as its hypothesis in place of the inequality: at most one equilibrium
with W ≤ 0 at which the second derivative of the potential is negative
on the plane.

`Offplane.three_bound` joins the cases: if the inequality on the
frontier holds for every triangle, then three nonzero charges at sites
not on one line, with every equilibrium nondegenerate, have at most
four equilibria. The opposite charges have the same equilibria, all
nondegenerate when those of the charges are (`Offplane.reg_neg`).
Three nonzero charges at distinct sites on one line have at most two
isolated equilibria (`Cauchy.collinear_isolated_encard`), and a
nondegenerate equilibrium is isolated, so with every equilibrium
nondegenerate they have at most two equilibria
(`Offplane.three_collinear`), and the bound of four holds for any three
distinct sites (`Offplane.three_maxwell`). The inequality on the
frontier is proved for no triangle. The bound of four for three nonzero
charges at distinct sites, with every equilibrium nondegenerate, is
proved without it, from injectivity beyond an edge
(`Offplane.three_nondegenerate`, in `Lobe/Wide.lean`).
-/

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Electrostatics.Kelvin EuclideanGeometry Finset Challenge Lone Index
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {p : Fin 3 → Space} {q : Fin 3 → ℝ} {k : Fin 3} {v x : Space} {b : ℝ}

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

private theorem orientation_pos {d : ℝ} (h : 0 < d) : orientation d = 1 := by
  simp [orientation,h,h.not_gt]

private theorem orientation_neg {d : ℝ} (h : d < 0) : orientation d = -1 := by
  simp [orientation,h,h.not_gt]

private theorem orientation_abs (d : ℝ) : |orientation d + 1| ≤ 2 := by
  rw [abs_le]
  unfold orientation
  constructor <;> split_ifs <;> norm_num

/-- The equilibria of three nonzero charges at sites not on one line, all nondegenerate, are
the points of a finite set whose number is twice the smaller class plus the imbalance of the
signs. -/
private theorem enumerate (line : ¬Collinear ℝ (Set.range p)) (nz : ∀ i, q i ≠ 0)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) :
    ∃ s : Finset Space, (∀ x, x ∈ s ↔ Equilibrium p q x) ∧
      (s.card : ℝ) = 2 * (minorityCount p q s : ℝ) +
        |orientation (∑ i, q i) - ∑ i, orientation (q i)| := by
  have inj := three_injective line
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
  obtain ⟨s,zeros,-⟩ := signed_balance inj nz far good
  exact ⟨s,zeros,signed_card inj nz far s zeros fun x hx => good x ((zeros x).mp hx)⟩

/-- The number of points of a finite set that lists the equilibria. -/
private theorem encard_eq {s : Finset Space} (zeros : ∀ x, x ∈ s ↔ Equilibrium p q x) :
    (equilibria q p).encard = s.card := by
  have e : equilibria q p = ↑s := Set.ext fun x => by rw [mem_iff,mem_coe,zeros]
  rw [e,Set.encard_coe_eq_coe_finsetCard]

/-- Three positive charges at sites not on one line, in the plane where the inner product
with the unit vector v is b, with every equilibrium nondegenerate: if the inequality on the
frontier holds for the sites, there are at most four equilibria. -/
theorem three_like (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, p i⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ i, 0 < q i)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x)
    (edge : Triangle.Edge p) : (equilibria q p).encard ≤ 4 :=
  (like_rigid hv level (by norm_num) (three_injective line) pos reg
    (Triangle.rigid hv level line edge)).trans (by norm_num)

/-- Three charges at sites not on one line, in the plane where the inner product with the
unit vector v is b, one positive at site k and two negative, with every equilibrium
nondegenerate: if at most one equilibrium has weights of nonpositive sum and second derivative
of the potential negative on the nonzero vectors orthogonal to v, there are at most four
equilibria. -/
theorem three_mixed_of (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, p i⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (hk : 0 < q k) (neg : ∀ j, j ≠ k → q j < 0)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x)
    (crest : {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0}.Subsingleton) :
    (equilibria q p).encard ≤ 4 := by
  have nz (j : Fin 3) : q j ≠ 0 := by
    rcases eq_or_ne j k with rfl | h
    · exact hk.ne'
    · exact (neg j h).ne
  obtain ⟨s,zeros,card⟩ := enumerate line nz reg
  have o2 : ∑ i, orientation (q i) = -1 := by
    rw [← add_sum_erase univ _ (mem_univ k),orientation_pos hk,
      sum_congr rfl fun j hj => orientation_neg (neg j (ne_of_mem_erase hj)),sum_const,
      card_erase_of_mem (mem_univ k)]
    simp
    norm_num
  obtain ⟨N,hN⟩ : ∃ N : Finset Space,
      N = s.filter fun x => (fderiv ℝ (field p q) x).det < 0 := ⟨_,rfl⟩
  have data {y : Space} (hy : y ∈ N) : y ∈ equilibria q p ∧ ⟪v, y⟫ = b ∧ (∀ j, y ≠ p j) ∧
      (∑ j, weight p q y j) * fold p q y < 0 := by
    rw [hN] at hy
    obtain ⟨ys,d⟩ := mem_filter.mp hy
    have eq := (zeros y).mp ys
    have on := three_plane level line nz (mem_iff.mpr eq)
    rw [det_field hv level on eq.1] at d
    exact ⟨mem_iff.mpr eq,on,eq.1,d⟩
  have lightPart : (N.filter fun x => ∑ j, weight p q x j < 0).card ≤ 1 := by
    have cr {y : Space} (hy : y ∈ N.filter fun x => ∑ j, weight p q x j < 0) :
        y ∈ {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
          iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0} := by
      obtain ⟨yN,W⟩ := mem_filter.mp hy
      obtain ⟨mem,on,away,d⟩ := data yN
      have f : 0 < fold p q y := by
        by_contra h
        exact absurd (mul_nonneg_of_nonpos_of_nonpos W.le (not_lt.mp h)) (not_le.mpr d)
      exact ⟨⟨mem,W.le⟩,(crest_iff hv level on away).mpr ⟨W,f⟩⟩
    exact card_le_one.mpr fun y hy z hz => crest (cr hy) (cr hz)
  have hv' {y : Space} (hy : y ∈ N.filter fun x => ¬∑ j, weight p q x j < 0) :
      y ∈ heavy p q ∧ ⟪v, y⟫ = b := by
    obtain ⟨yN,W⟩ := mem_filter.mp hy
    obtain ⟨mem,on,-,-⟩ := data yN
    exact ⟨⟨mem,not_lt.mp W⟩,on⟩
  have heavyPart : (N.filter fun x => ¬∑ j, weight p q x j < 0).card ≤ 1 :=
    card_le_one.mpr fun y hy z hz =>
      heavy_plane hv level line neg (hv' hz).1 (hv' hz).2 (hv' hy).1
  have split := card_filter_add_card_filter_not (s := N)
    (fun x => ∑ j, weight p q x j < 0)
  have m : minorityCount p q s ≤ N.card := by
    rw [hN]
    exact min_le_right _ _
  rw [o2,sub_neg_eq_add] at card
  rw [encard_eq zeros]
  rcases lt_or_ge (∑ j, q j) 0 with total | total
  · rw [orientation_neg total] at card
    have m' : ((minorityCount p q s : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast m.trans (by omega)
    have le : (s.card : ℝ) ≤ 4 := by
      rw [card,show (-1 : ℝ) + 1 = 0 by norm_num,abs_zero]
      linarith
    exact_mod_cast le
  · have none : (N.filter fun x => ¬∑ j, weight p q x j < 0).card = 0 := by
      rw [card_eq_zero,filter_eq_empty_iff]
      intro y yN W
      have mem : y ∈ heavy p q := (hv' (mem_filter.mpr ⟨yN,W⟩)).1
      rw [heavy_empty line neg total] at mem
      exact mem
    have m' : ((minorityCount p q s : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast m.trans (by omega)
    have le : (s.card : ℝ) ≤ 4 := by
      rw [card]
      linarith [orientation_abs (∑ j, q j)]
    exact_mod_cast le

/-- Three charges at sites not on one line, in the plane where the inner product with the
unit vector v is b, one positive at site k and two negative, with every equilibrium
nondegenerate: if the inequality on the frontier holds for the images of the sites under
inversion in the unit sphere about site k, there are at most four equilibria. -/
theorem three_mixed (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, p i⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (hk : 0 < q k) (neg : ∀ j, j ≠ k → q j < 0)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x)
    (edge : Triangle.Edge (inversion (p k) 1 ∘ p)) : (equilibria q p).encard ≤ 4 :=
  three_mixed_of hv level line hk neg reg (Triangle.crest hv level line hk neg edge)

/-- Three nonzero reals are all positive, or all negative, or one of them is positive and the
other two negative, or one is negative and the other two positive. -/
private theorem signs (nz : ∀ i, q i ≠ 0) :
    (∀ i, 0 < q i) ∨ (∀ i, 0 < (-q) i) ∨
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

/-- If every equilibrium of the charges q at the sites p is nondegenerate, so is every
equilibrium of the opposite charges -q at the same sites. -/
theorem reg_neg (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) :
    ∀ x ∈ equilibria (-q) p, HasNondegenerateHessianAt (potential (-q) p) x := by
  intro x hx w hw
  rw [equilibria_neg] at hx
  obtain ⟨w',h⟩ := reg x hx w hw
  refine ⟨w',?_⟩
  rw [Lone.potential_neg,iteratedFDeriv_neg_apply,ContinuousMultilinearMap.neg_apply,
    neg_ne_zero]
  exact h

/-- Three nonzero charges at distinct sites on one line, with every equilibrium nondegenerate,
have at most two equilibria. -/
theorem three_collinear (inj : Function.Injective p) (nz : ∀ i, q i ≠ 0)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x)
    (line : Collinear ℝ (Set.range p)) : (equilibria q p).encard ≤ 2 := by
  have sub : equilibria q p ⊆ isolatedLocus p q := by
    intro x hx
    have eq := mem_iff.mp hx
    have nd : Nondegenerate p q x := ⟨eq,(hessian_iff eq.1).mp (reg x hx)⟩
    refine ⟨eq,?_⟩
    filter_upwards [nd.isolated] with y hy e
    exact hy e.2
  refine (Set.encard_le_encard sub).trans
    ((Cauchy.collinear_isolated_encard (by norm_num) inj nz line).trans ?_)
  norm_num

/-- If the inequality on the frontier holds for every three sites not on one line, then
three nonzero charges at sites not on one line, with every equilibrium nondegenerate, have at
most four equilibria. -/
theorem three_bound (line : ¬Collinear ℝ (Set.range p)) (nz : ∀ i, q i ≠ 0)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x)
    (edge : ∀ s : Fin 3 → Space, ¬Collinear ℝ (Set.range s) → Triangle.Edge s) :
    (equilibria q p).encard ≤ 4 := by
  obtain ⟨v,hv,b,level⟩ := three_level p
  have reg' := reg_neg reg
  rcases signs nz with h | h | ⟨k,⟨hk,hn⟩ | ⟨hk,hn⟩⟩
  · exact three_like hv level line h reg (edge p line)
  · rw [← equilibria_neg]
    exact three_like hv level line h reg' (edge p line)
  · exact three_mixed hv level line hk hn reg (edge _ (Triangle.line_inversion line))
  · rw [← equilibria_neg]
    exact three_mixed hv level line hk hn reg' (edge _ (Triangle.line_inversion line))

/-- If the inequality on the frontier holds for every three sites not on one line, then
three nonzero charges at distinct sites, with every equilibrium nondegenerate, have at most
four equilibria. -/
theorem three_maxwell
    (edge : ∀ s : Fin 3 → Space, ¬Collinear ℝ (Set.range s) → Triangle.Edge s)
    (inj : Function.Injective p) (nz : ∀ i, q i ≠ 0)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) :
    (equilibria q p).encard ≤ 4 := by
  by_cases line : Collinear ℝ (Set.range p)
  · exact (three_collinear inj nz reg line).trans (by norm_num)
  · exact three_bound line nz reg edge

end

end Max.Hypotheses.PolyMax.Offplane
