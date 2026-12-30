import Max.Hypotheses.PolyMax.Lone.Minimum

/-! # One charge of opposite sign at arbitrary sites

Every charge is positive except possibly the one at a marked site, and
the sites are not on one line. `Lone.light` is the set of equilibria at
which the weights have nonpositive sum. It is empty unless the charge
at the marked site is negative.

By `Lone.support` such an equilibrium minimizes the potential among the
points at its distance from the marked site that are not sites
(`Lone.sphere_min`), and by `Offplane.radial` the potential drops along
the displacement from the marked site in both directions. Two such
equilibria at different distances from the marked site would bound a
closed shell about it. On each bounding sphere the potential is least
at the equilibrium there, near the other sites it is large, and inside
the shell it takes a smaller value than at both equilibria. That
contradicts the minimum principle `Lone.min_frontier`. So all these
equilibria are at one distance from the marked site
(`Lone.light_site`), and by the identity `Lone.pair` at one distance
from every site (`Lone.light_dist`).

Hence there is at most one such equilibrium if the sites are not
coplanar (`Lone.light_subsingleton`) and at most two in general
(`Lone.light_encard`). If the sites lie in a plane and one such
equilibrium is in that plane, it is the only one (`Lone.light_plane`).
Each such equilibrium is nondegenerate if its weights have negative sum
or it is not coplanar with the sites (`Lone.light_regular`). There the
Hessian is negative on the displacement from the marked site and
nonnegative on the directions orthogonal to it (`Lone.transverse`).
No plane, no regularity and no bound on the number of sites is assumed.
-/

namespace Max.Hypotheses.PolyMax.Lone

open Electrostatics Finset Challenge Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x x' y : Space} {b : ℝ} {k : Fin n}

/-- The equilibria at which the weights have nonpositive sum. -/
def light (p : Fin n → Space) (q : Fin n → ℝ) : Set Space :=
  {x ∈ equilibria q p | ∑ j, weight p q x j ≤ 0}

/-- With every charge but that of site k positive, let x be an equilibrium and y a point
that is not a site. The potential at y is at least the potential at x, plus the charge of
site k times the height of the inverse square root above its tangent line at the squared
distance from x to site k, taken at the squared distance from y to site k, minus half the
sum of the weights at x times the squared distance from x to y. -/
theorem support (pos : ∀ j, j ≠ k → 0 < q j) (hx : x ∈ equilibria q p) (hy : ∀ j, y ≠ p j) :
    potential q p x + q k * gap (dist x (p k)) (dist y (p k)) -
      (∑ j, weight p q x j) / 2 * dist y x ^ 2 ≤ potential q p y := by
  have away := (mem_iff.mp hx).1
  have rest : 0 ≤ ∑ j ∈ univ.erase k, q j * gap (dist x (p j)) (dist y (p j)) :=
    sum_nonneg fun j hj => mul_nonneg (pos j (ne_of_mem_erase hj)).le
      (gap_nonneg (dist_pos.mpr (away j)) (dist_pos.mpr (hy j)))
  have split := add_sum_erase univ (fun j => q j * gap (dist x (p j)) (dist y (p j)))
    (mem_univ k)
  have h := excess hx y
  linarith

/-- With every charge but that of site k positive, an equilibrium whose weights have
nonpositive sum minimizes the potential among the points at its distance from site k that
are not sites. -/
theorem sphere_min (pos : ∀ j, j ≠ k → 0 < q j) (hx : x ∈ light p q) (hy : ∀ j, y ≠ p j)
    (same : dist y (p k) = dist x (p k)) : potential q p x ≤ potential q p y := by
  have h := support pos hx.1 hy
  rw [same,gap_self,mul_zero,add_zero] at h
  have m : (∑ j, weight p q x j) / 2 * dist y x ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (sq_nonneg _)
  linarith

/-- With every charge but that of site k positive and that charge nonnegative, the weights
at a point that is not a site have positive sum, unless the sites are on one line. -/
theorem mass_pos (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ j, j ≠ k → 0 < q j)
    (hk : 0 ≤ q k) (hy : ∀ j, y ≠ p j) : 0 < ∑ j, weight p q y j := by
  obtain ⟨i,hi⟩ : ∃ i, i ≠ k := by
    by_contra none
    refine line ((collinear_singleton ℝ (p k)).subset ?_)
    rintro _ ⟨j,rfl⟩
    rw [of_not_not (not_exists.mp none j)]
    rfl
  have r (j : Fin n) := pow_pos (dist_pos.mpr (hy j)) 3
  refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ i,div_pos (pos i hi) (r i)⟩
  rcases eq_or_ne j k with rfl | ne
  · exact div_nonneg hk (r j).le
  · exact (div_pos (pos j ne) (r j)).le

/-- With every charge but that of site k positive and the sites not on one line, let x be
an equilibrium whose weights have nonpositive sum and ρ a nonnegative number other than the
distance from x to site k. Some point that is not a site has smaller potential than x and a
distance from site k strictly between that of x and ρ. -/
theorem nudge (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ j, j ≠ k → 0 < q j)
    (hx : x ∈ light p q) {ρ : ℝ} (hρ : 0 ≤ ρ) (ne : ρ ≠ dist x (p k)) :
    ∃ y, (∀ j, y ≠ p j) ∧ potential q p y < potential q p x ∧
      dist y (p k) ∈ Set.uIoo (dist x (p k)) ρ := by
  have away := (mem_iff.mp hx.1).1
  have dk := dist_pos.mpr (away k)
  have neg : iteratedFDeriv ℝ 2 (potential q p) x
      ![(ρ - dist x (p k)) • (x - p k), (ρ - dist x (p k)) • (x - p k)] < 0 := by
    have h := Offplane.radial line pos away hx.2 (k := k)
    rw [hessian_apply away,neg_lt_zero] at h ⊢
    rw [map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc]
    exact mul_pos (mul_self_pos.mpr (sub_ne_zero.mpr ne)) h
  obtain ⟨r,hr,h⟩ := dip hx.1 neg
  have den : 0 < 1 + r * dist x (p k) := by positivity
  obtain ⟨t,ht,small⟩ : ∃ t ∈ Set.Ioc 0 r, t * dist x (p k) < 1 :=
    ⟨r / (1 + r * dist x (p k)),⟨div_pos hr den,div_le_self hr.le (by linarith [mul_pos hr dk])⟩,
      by rw [div_mul_eq_mul_div,div_lt_one den]; exact lt_one_add _⟩
  refine ⟨_,(h t ht).1,(h t ht).2,?_⟩
  rw [← Set.Ioo_min_max,← openSegment_eq_Ioo' ne.symm]
  refine ⟨1 - t * dist x (p k),t * dist x (p k),sub_pos.mpr small,mul_pos ht.1 dk,by ring,
    Eq.symm ?_⟩
  rw [dist_eq_norm,show x + t • (ρ - dist x (p k)) • (x - p k) - p k =
    (1 + t * (ρ - dist x (p k))) • (x - p k) by module,norm_smul,
    Real.norm_of_nonneg (by linarith [mul_nonneg ht.1.le hρ]),← dist_eq_norm,smul_eq_mul,
    smul_eq_mul]
  ring

/-- With the charge of site k negative and every other charge positive, the potential at
distance at least r from site k, for positive r, is at least the term of any other site
plus the charge of site k over r. -/
theorem barrier (neg : q k < 0) (pos : ∀ j, j ≠ k → 0 < q j) {r : ℝ} (hr : 0 < r)
    (far : r ≤ dist y (p k)) {j : Fin n} (ne : j ≠ k) :
    q j / dist y (p j) + q k / r ≤ potential q p y := by
  have one := single_le_sum (f := fun i => q i / dist y (p i))
    (fun i hi => div_nonneg (pos i (ne_of_mem_erase hi)).le dist_nonneg)
    (mem_erase.mpr ⟨ne,mem_univ j⟩)
  have core : q k / r ≤ q k / dist y (p k) := by
    rw [div_le_div_iff₀ hr (hr.trans_le far)]
    exact mul_le_mul_of_nonpos_left far neg.le
  calc q j / dist y (p j) + q k / r
      ≤ ∑ i ∈ univ.erase k, q i / dist y (p i) + q k / dist y (p k) := add_le_add one core
    _ = potential q p y := sum_erase_add univ _ (mem_univ k)

/-- With the charge of site k negative and every other charge positive, take a closed shell
about site k of positive inner radius. Its points that are not sites and where the
potential is at most c lie in a compact set of points of the shell that are not sites. -/
theorem pen (neg : q k < 0) (pos : ∀ j, j ≠ k → 0 < q j) {r : ℝ} (hr : 0 < r)
    (r' c : ℝ) : ∃ K : Set Space, IsCompact K ∧
      (∀ z ∈ K, (∀ j, z ≠ p j) ∧ r ≤ dist z (p k) ∧ dist z (p k) ≤ r') ∧
      ∀ z, (∀ j, z ≠ p j) → r ≤ dist z (p k) → dist z (p k) ≤ r' → potential q p z ≤ c →
        z ∈ K := by
  let L := |c - q k / r| + 1
  have hL : 0 < L := by positivity
  refine ⟨{z | r ≤ dist z (p k) ∧ dist z (p k) ≤ r' ∧ ∀ j, q j ≤ L * dist z (p j)},?_,?_,?_⟩
  · refine (isCompact_closedBall (p k) r').of_isClosed_subset ?_ fun z hz => hz.2.1
    simp only [Set.setOf_and,Set.setOf_forall]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)))
  · refine fun z hz => ⟨fun j e => ?_,hz.1,hz.2.1⟩
    by_cases h : j = k
    · have far := hz.1
      rw [e,h,dist_self] at far
      exact far.not_gt hr
    · have near := hz.2.2 j
      rw [e,dist_self,mul_zero] at near
      exact near.not_gt (pos j h)
  · refine fun z hz lo hi le => ⟨lo,hi,fun j => ?_⟩
    by_cases h : j = k
    · rw [h]
      exact neg.le.trans (mul_nonneg hL.le dist_nonneg)
    · rw [← div_le_iff₀ (dist_pos.mpr (hz j))]
      linarith [barrier neg pos hr lo h,le_abs_self (c - q k / r)]

/-- With one negative charge and every other charge positive, at sites not on one line, no
equilibrium whose weights have nonpositive sum is nearer to the site of the negative charge
than another. -/
private theorem shell (line : ¬Collinear ℝ (Set.range p)) (neg : q k < 0)
    (pos : ∀ j, j ≠ k → 0 < q j) (hx : x ∈ light p q) (hx' : x' ∈ light p q)
    (lt : dist x (p k) < dist x' (p k)) : False := by
  obtain ⟨y,hy,low,mid⟩ := nudge line pos hx dist_nonneg lt.ne'
  obtain ⟨y',hy',low',mid'⟩ := nudge line pos hx' dist_nonneg lt.ne
  rw [Set.uIoo_of_lt lt] at mid
  rw [Set.uIoo_of_gt lt] at mid'
  obtain ⟨K,compact,inside,mem⟩ := pen neg pos (dist_pos.mpr ((mem_iff.mp hx.1).1 k))
    (dist x' (p k)) (max (potential q p x) (potential q p x'))
  obtain ⟨w,hw,lw,lw'⟩ : ∃ w ∈ K, potential q p w < potential q p x ∧
      potential q p w < potential q p x' := by
    rcases le_total (potential q p y) (potential q p y') with h | h
    · exact ⟨y,mem y hy mid.1.le mid.2.le (low.le.trans (le_max_left _ _)),low,
        h.trans_lt low'⟩
    · exact ⟨y',mem y' hy' mid'.1.le mid'.2.le (low'.le.trans (le_max_right _ _)),
        h.trans_lt low,low'⟩
  obtain ⟨z,hz,le⟩ := min_frontier compact (fun z hz => (inside z hz).1) hw
  obtain ⟨site,ge,le'⟩ := inside z (compact.isClosed.frontier_subset hz)
  have lo : dist x (p k) < dist z (p k) := lt_of_le_of_ne ge fun e =>
    (le.trans_lt lw).not_ge (sphere_min pos hx site e.symm)
  have hi : dist z (p k) < dist x' (p k) := lt_of_le_of_ne le' fun e =>
    (le.trans_lt lw').not_ge (sphere_min pos hx' site e)
  refine hz.2 (mem_interior_iff_mem_nhds.mpr ?_)
  have cont : Continuous fun u : Space => dist u (p k) := by fun_prop
  filter_upwards [eventually_all.mpr fun j => eventually_ne_nhds (site j),
    cont.continuousAt.eventually (lt_mem_nhds lo),
    cont.continuousAt.eventually (gt_mem_nhds hi),
    (smooth site).continuousAt.eventually (gt_mem_nhds (le.trans_lt lw))] with u hu ulo uhi
    below
  exact mem u hu ulo.le uhi.le (below.le.trans (le_max_left _ _))

/-- With every charge but that of site k positive, at sites not on one line, all equilibria
whose weights have nonpositive sum are at one distance from site k. -/
theorem light_site (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ j, j ≠ k → 0 < q j)
    (hx : x ∈ light p q) (hx' : x' ∈ light p q) : dist x (p k) = dist x' (p k) := by
  rcases le_or_gt 0 (q k) with hk | neg
  · exact absurd hx.2 (mass_pos line pos hk (mem_iff.mp hx.1).1).not_ge
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact shell line neg pos hx hx' lt
  · exact shell line neg pos hx' hx gt

/-- With every charge but one positive, at sites not on one line, all equilibria whose
weights have nonpositive sum are at one distance from each site. -/
theorem light_dist (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ j, j ≠ k → 0 < q j)
    (hx : x ∈ light p q) (hx' : x' ∈ light p q) (j : Fin n) :
    dist x (p j) = dist x' (p j) := by
  by_cases jk : j = k
  · rw [jk]
    exact light_site line pos hx hx'
  · refine dist_positive hx.1 hx'.1 (add_nonpos hx.2 hx'.2) (fun i hi => ?_) (pos j jk)
    by_cases ik : i = k
    · rw [ik]
      exact light_site line pos hx hx'
    · exact absurd hi (pos i ik).not_gt

/-- Every site has the same inner product with the difference of two points at equal
distances from all sites. -/
private theorem cut (h : ∀ j, dist x (p j) = dist x' (p j)) (j : Fin n) :
    ⟪x - x', p j⟫ = ⟪x - x', x + x'⟫ / 2 := by
  have e := congrArg (· ^ 2) (h j)
  simp only [Offplane.dist_sq] at e
  simp only [inner_sub_left,inner_add_right,real_inner_self_eq_norm_sq,real_inner_comm x x']
  linarith

/-- Two points at equal distances from all sites are equal, unless the sites are
coplanar. -/
theorem eq_of_dist (space : ¬Coplanar ℝ (Set.range p))
    (h : ∀ j, dist x (p j) = dist x' (p j)) : x = x' := by
  by_contra ne
  have hd : ‖x - x'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne)
  refine space (Planar.coplanar_of_level (v := ‖x - x'‖⁻¹ • (x - x'))
    (b := ‖x - x'‖⁻¹ * (⟪x - x', x + x'⟫ / 2)) ?_ ?_)
  · rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hd]
  · rintro _ ⟨j,rfl⟩
    rw [real_inner_smul_left,cut h j]

/-- For nonzero charges of any signs at sites that are not coplanar, two equilibria whose
weights have nonpositive sum and which are at equal distances from every site of negative
charge are equal. -/
theorem eq_of_negative (space : ¬Coplanar ℝ (Set.range p)) (nz : ∀ j, q j ≠ 0)
    (hx : x ∈ light p q) (hx' : x' ∈ light p q)
    (same : ∀ j, q j < 0 → dist x (p j) = dist x' (p j)) : x = x' :=
  eq_of_dist space fun j => (lt_or_gt_of_ne (nz j)).elim (same j) fun pos =>
    dist_positive hx.1 hx'.1 (add_nonpos hx.2 hx'.2) same pos

/-- A point reached from x along a unit vector, at the distance of x from a given point. -/
private theorem slide {z a : Space} {t : ℝ} (hv : ‖v‖ = 1) (hz : x - z = t • v)
    (hd : dist x a = dist z a) : t * (t - 2 * ⟪v, x - a⟫) = 0 := by
  have e := congrArg (· ^ 2) hd
  simp only [dist_eq_norm] at e
  rw [show z - a = (x - a) - t • v by rw [← hz]; abel,norm_sub_sq_real (x - a) (t • v),
    norm_smul,hv,real_inner_smul_right,Real.norm_eq_abs,mul_one,sq_abs,
    real_inner_comm v (x - a)] at e
  linear_combination -e

/-- Three points at equal distances from all sites are not distinct, unless the sites are on
one line. -/
theorem mirror (line : ¬Collinear ℝ (Set.range p)) {x'' : Space} (ne : x ≠ x')
    (h : ∀ j, dist x (p j) = dist x' (p j)) (h' : ∀ j, dist x (p j) = dist x'' (p j)) :
    x'' = x ∨ x'' = x' := by
  have hd : ‖x - x'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne)
  have hv : ‖‖x - x'‖⁻¹ • (x - x')‖ = 1 := by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hd]
  have level (j : Fin n) : ⟪‖x - x'‖⁻¹ • (x - x'), p j⟫ =
      ‖x - x'‖⁻¹ * (⟪x - x', x + x'⟫ / 2) := by rw [real_inner_smul_left,cut h j]
  have skew : x - x'' = ⟪‖x - x'‖⁻¹ • (x - x'), x - x''⟫ • ‖x - x'‖⁻¹ • (x - x') :=
    of_not_not fun skew => line (Offplane.collinear_of_level hv level skew (cut h'))
  have own : x - x' = ‖x - x'‖ • ‖x - x'‖⁻¹ • (x - x') := by
    rw [smul_smul,mul_inv_cancel₀ hd,one_smul]
  obtain ⟨_,j,-⟩ : (Set.range p).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun e => line (e ▸ collinear_empty _ _)
  have one := slide hv own (h j)
  have two := slide hv skew (h' j)
  have half := (mul_eq_zero.mp one).resolve_left hd
  rcases mul_eq_zero.mp two with z | z
  · left
    rw [z,zero_smul,sub_eq_zero] at skew
    exact skew.symm
  · right
    have e : x - x'' = x - x' := by
      rw [skew,show ⟪‖x - x'‖⁻¹ • (x - x'), x - x''⟫ = ‖x - x'‖ by linarith,← own]
    exact sub_right_injective e

/-- With every charge but one positive, at sites that are not coplanar, at most one
equilibrium has weights of nonpositive sum. -/
theorem light_subsingleton (space : ¬Coplanar ℝ (Set.range p)) (pos : ∀ j, j ≠ k → 0 < q j) :
    (light p q).Subsingleton := fun _ hx _ hx' =>
  eq_of_dist space (light_dist (fun c => space c.coplanar) pos hx hx')

/-- With every charge but one positive, at sites not on one line, at most two equilibria
have weights of nonpositive sum. -/
theorem light_encard (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ j, j ≠ k → 0 < q j) :
    (light p q).encard ≤ 2 := by
  by_cases one : (light p q).Subsingleton
  · exact (Set.encard_le_one_iff_subsingleton.mpr one).trans (by norm_num)
  obtain ⟨x,hx,x',hx',ne⟩ := Set.not_subsingleton_iff.mp one
  have sub : light p q ⊆ {x, x'} := fun z hz =>
    mirror line ne (light_dist line pos hx hx') (light_dist line pos hx hz)
  exact (Set.encard_le_encard sub).trans (Set.encard_pair ne).le

/-- With every charge but one positive, at sites of a plane that are not on one line, an
equilibrium in the plane whose weights have nonpositive sum is the only equilibrium whose
weights have nonpositive sum. -/
theorem light_plane (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ j, j ≠ k → 0 < q j) (hx : x ∈ light p q)
    (on : ⟪v, x⟫ = b) (hx' : x' ∈ light p q) : x' = x := by
  have h := light_dist line pos hx hx'
  have skew : x - x' = ⟪v, x - x'⟫ • v :=
    of_not_not fun skew => line (Offplane.collinear_of_level hv level skew (cut h))
  obtain ⟨_,j,-⟩ : (Set.range p).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun e => line (e ▸ collinear_empty _ _)
  have flat : ⟪v, x - p j⟫ = 0 := by rw [inner_sub_right,on,level,sub_self]
  have z := slide hv skew (h j)
  rw [flat,mul_zero,sub_zero,mul_self_eq_zero] at z
  rw [z,zero_smul,sub_eq_zero] at skew
  exact skew.symm

/-- With every charge but that of site k positive, at an equilibrium whose weights have
nonpositive sum the Hessian of the potential is nonnegative on the directions orthogonal to
the displacement from site k. -/
theorem transverse (pos : ∀ j, j ≠ k → 0 < q j) (hx : x ∈ light p q) {z : Space}
    (hz : ⟪x - p k, z⟫ = 0) : 0 ≤ iteratedFDeriv ℝ 2 (potential q p) x ![z, z] := by
  have away := (mem_iff.mp hx.1).1
  have term (j : Fin n) (_ : j ∈ univ) : 0 ≤ q j / dist x (p j) ^ 5 * ⟪x - p j, z⟫ ^ 2 := by
    by_cases h : j = k
    · rw [h,hz,zero_pow two_ne_zero,mul_zero]
    · exact mul_nonneg (div_pos (pos j h) (pow_pos (dist_pos.mpr (away j)) 5)).le (sq_nonneg _)
  have m := mul_nonpos_of_nonpos_of_nonneg hx.2 (sq_nonneg ‖z‖)
  rw [Offplane.hessian_self away]
  linarith [sum_nonneg term]

/-- With every charge but one positive, at sites not on one line, an equilibrium whose
weights have negative sum is nondegenerate, and so is one whose weights have zero sum and
which is not coplanar with the sites. -/
theorem light_regular (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ j, j ≠ k → 0 < q j)
    (hx : x ∈ light p q)
    (off : ∑ j, weight p q x j < 0 ∨ ¬Coplanar ℝ (insert x (Set.range p))) :
    HasNondegenerateHessianAt (potential q p) x := by
  intro a ne
  by_contra! flat
  have away := (mem_iff.mp hx.1).1
  have null : fderiv ℝ (field p q) x a = 0 := by
    have h := flat (fderiv ℝ (field p q) x a)
    rwa [hessian_apply away,neg_eq_zero,inner_self_eq_zero] at h
  have same (t : ℝ) :
      iteratedFDeriv ℝ 2 (potential q p) x ![x - p k + t • a, x - p k + t • a] =
        iteratedFDeriv ℝ 2 (potential q p) x ![x - p k, x - p k] := by
    rw [hessian_apply away,hessian_apply away,map_add,map_smul,null,smul_zero,add_zero,
      inner_add_right,real_inner_smul_right,symmetric_fderiv_field away q (x - p k) a,null,
      inner_zero_right,mul_zero,add_zero]
  have perp : ⟪x - p k, a⟫ = 0 := by
    by_contra c
    have hz : ⟪x - p k, x - p k + (-(‖x - p k‖ ^ 2 / ⟪x - p k, a⟫)) • a⟫ = 0 := by
      rw [inner_add_right,real_inner_smul_right,neg_mul,div_mul_cancel₀ _ c,
        real_inner_self_eq_norm_sq,add_neg_cancel]
    have nonneg := transverse pos hx hz
    rw [same] at nonneg
    exact (Offplane.radial line pos away hx.2).not_ge nonneg
  have term (j : Fin n) (_ : j ∈ univ) : 0 ≤ q j / dist x (p j) ^ 5 * ⟪x - p j, a⟫ ^ 2 := by
    by_cases h : j = k
    · rw [h,perp,zero_pow two_ne_zero,mul_zero]
    · exact mul_nonneg (div_pos (pos j h) (pow_pos (dist_pos.mpr (away j)) 5)).le (sq_nonneg _)
  have zero := flat a
  rw [Offplane.hessian_self away] at zero
  have size : 0 < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.mpr ne) 2
  have m := mul_nonpos_of_nonpos_of_nonneg hx.2 size.le
  have s := sum_nonneg term
  rcases off with lt | space
  · nlinarith
  have each := (sum_eq_zero_iff_of_nonneg term).mp (by linarith)
  have ortho (j : Fin n) : ⟪a, p j⟫ = ⟪a, x⟫ := by
    have h : ⟪x - p j, a⟫ = 0 := by
      by_cases e : j = k
      · rw [e,perp]
      · exact (pow_eq_zero_iff two_ne_zero).mp
          ((mul_eq_zero.mp (each j (mem_univ j))).resolve_left
            (div_pos (pos j e) (pow_pos (dist_pos.mpr (away j)) 5)).ne')
    rw [inner_sub_left,real_inner_comm a x,real_inner_comm a (p j)] at h
    linarith
  refine space (Planar.coplanar_of_level (v := ‖a‖⁻¹ • a) (b := ‖a‖⁻¹ * ⟪a, x⟫) ?_ ?_)
  · rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
  · rintro y (rfl | ⟨j,rfl⟩)
    · rw [real_inner_smul_left]
    · rw [real_inner_smul_left,ortho j]

end
end Max.Hypotheses.PolyMax.Lone
