import Max.Hypotheses.PolyMax.Challenge.Mountain.Local.Ascent
import Max.Hypotheses.PolyMax.Offplane.Lone.Form
import Max.Hypotheses.PolyMax.Offplane.Pair

/-! # At most two equilibria off the plane for one negative charge

Sites of one plane, not on one line, carry positive charges except
possibly at a marked site. The potential then has no local minimum at a
point that is not a site. At such a minimum the weights would have
nonpositive sum, and the potential would still take smaller values
along the displacement from the marked site.

Suppose the charge at the marked site is negative. Two equilibria off
the plane at different distances from the marked site would bound a
closed shell about it. In the shell the potential exceeds its values at
both equilibria near the other sites, so it attains a minimum over the
shell with neighborhoods of those sites removed. For each of the two
equilibria it takes a smaller value at some point strictly inside the
shell, and on each bounding sphere it is least at the equilibrium
there. So the minimum is attained strictly inside the shell and is a
local minimum, which does not exist. Hence all equilibria off the plane
are at one distance from the marked site, and by `Offplane.injOn_dist`
each side of the plane holds at most one.
-/

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Finset Challenge Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x x' y : Space} {b : ℝ} {k : Fin n}

private theorem smooth (hy : ∀ j, y ≠ p j) : ContDiffAt ℝ 2 (potential q p) y := by
  apply ContDiffAt.sum
  intro j _
  exact contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const (hy j))
    (dist_ne_zero.mpr (hy j))

/-- Along a short segment from an equilibrium, in a direction on which the Hessian of the
potential is negative, the potential stays below its value at the equilibrium and no point
is a site. -/
private theorem dip (hy : y ∈ equilibria q p) {a : Space}
    (neg : iteratedFDeriv ℝ 2 (potential q p) y ![a, a] < 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Set.Ioc 0 r, (∀ j, y + t • a ≠ p j) ∧
      potential q p (y + t • a) < potential q p y := by
  have away := (mem_iff.mp hy).1
  have crit : fderiv ℝ (potential q p) y = 0 := by
    rw [fderiv_kelvin_potential away,(mem_iff.mp hy).2,map_zero,neg_zero]
  have up : 0 < Mountain.Local.curvature (-(potential q p)) y a := by
    have e := iteratedFDeriv_two_apply (𝕜 := ℝ) (-(potential q p)) y ![a, a]
    rw [iteratedFDeriv_neg,Pi.neg_apply,ContinuousMultilinearMap.neg_apply] at e
    exact (neg_pos.mpr neg).trans_eq e
  obtain ⟨r,hr,h⟩ := Mountain.Local.rays (D := {z | ∀ j, z ≠ p j}) (K := {a})
    (f := -(potential q p)) (eventually_all.mpr fun j => eventually_ne_nhds (away j))
    (smooth away).neg isCompact_singleton (Or.inr fun w hw => Set.eq_of_mem_singleton hw ▸ up)
  have ray := h.self_of_nhds a rfl
  refine ⟨r,hr,fun t ht => ⟨(ray.1 t (Set.Ioc_subset_Icc_self ht)).1,?_⟩⟩
  exact neg_lt_neg_iff.mp (ray.2 (by rw [fderiv_neg,crit,neg_zero]; rfl) t ht)

/-- With every charge but one positive, at sites of a plane that are not on one line, the
potential has no local minimum at a point that is not a site. -/
theorem lone_saddle (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ j, j ≠ k → 0 < q j) (hy : ∀ j, y ≠ p j) :
    ¬IsLocalMin (potential q p) y := by
  intro least
  have eq : y ∈ equilibria q p :=
    ⟨fun ⟨j,e⟩ => hy j e.symm,by rw [gradient,least.fderiv_eq_zero,map_zero]⟩
  have nonneg (a : Space) : 0 ≤ iteratedFDeriv ℝ 2 (potential q p) y ![a, a] := by
    by_contra neg
    obtain ⟨r,hr,h⟩ := dip eq (not_le.mp neg)
    have ray : Tendsto (fun t : ℝ => y + t • a) (𝓝[>] 0) (𝓝 y) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using (show Continuous (fun t : ℝ => y + t • a) by fun_prop).tendsto 0
    obtain ⟨t,le,ht⟩ :=
      ((ray.eventually least).and (eventually_mem_set.mpr (Ioc_mem_nhdsGT hr))).exists
    exact (h t ht).2.not_ge le
  refine (radial line pos hy ?_).not_ge (nonneg _)
  by_cases off : ⟪v, y⟫ = b
  · have h := nonneg v
    have z : ∑ j, q j / dist y (p j) ^ 5 * ⟪y - p j, v⟫ ^ 2 = 0 := sum_eq_zero fun j _ => by
      rw [inner_sub_left,real_inner_comm v y,real_inner_comm v (p j),off,level,sub_self,
        zero_pow two_ne_zero,mul_zero]
    rw [hessian_self hy,z,hv] at h
    linarith
  · exact ((equilibrium_iff level off).mp eq).1.le

/-- With every charge but that of site k positive and the sites not on one line, let x be an
equilibrium off the plane of the sites and ρ a nonnegative number other than the distance
from x to site k. Some point that is not a site has smaller potential than x and a distance
from site k strictly between that of x and ρ. -/
private theorem nudge (level : ∀ j, ⟪v, p j⟫ = b) (line : ¬Collinear ℝ (Set.range p))
    (pos : ∀ j, j ≠ k → 0 < q j) (hx : x ∈ equilibria q p) (off : ⟪v, x⟫ ≠ b) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (ne : ρ ≠ dist x (p k)) :
    ∃ y, (∀ j, y ≠ p j) ∧ potential q p y < potential q p x ∧
      dist y (p k) ∈ Set.uIoo (dist x (p k)) ρ := by
  have away := (mem_iff.mp hx).1
  have dk := dist_pos.mpr (away k)
  have neg : iteratedFDeriv ℝ 2 (potential q p) x
      ![(ρ - dist x (p k)) • (x - p k), (ρ - dist x (p k)) • (x - p k)] < 0 := by
    have h := radial line pos away ((equilibrium_iff level off).mp hx).1.le (k := k)
    rw [hessian_apply away,neg_lt_zero] at h ⊢
    rw [map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc]
    exact mul_pos (mul_self_pos.mpr (sub_ne_zero.mpr ne)) h
  obtain ⟨r,hr,h⟩ := dip hx neg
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
private theorem barrier (neg : q k < 0) (pos : ∀ j, j ≠ k → 0 < q j) {r : ℝ} (hr : 0 < r)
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
private theorem pen (neg : q k < 0) (pos : ∀ j, j ≠ k → 0 < q j) {r : ℝ} (hr : 0 < r)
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

/-- With one negative charge and every other charge positive, at sites of a plane that are
not on one line, no equilibrium off the plane is nearer to the site of the negative charge
than another. -/
private theorem shell (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (neg : q k < 0) (pos : ∀ j, j ≠ k → 0 < q j)
    (hx : x ∈ equilibria q p) (off : ⟪v, x⟫ ≠ b) (hx' : x' ∈ equilibria q p)
    (off' : ⟪v, x'⟫ ≠ b) (lt : dist x (p k) < dist x' (p k)) : False := by
  obtain ⟨y,hy,low,mid⟩ := nudge level line pos hx off dist_nonneg lt.ne'
  obtain ⟨y',hy',low',mid'⟩ := nudge level line pos hx' off' dist_nonneg lt.ne
  rw [Set.uIoo_of_lt lt] at mid
  rw [Set.uIoo_of_gt lt] at mid'
  obtain ⟨K,compact,inside,mem⟩ := pen neg pos (dist_pos.mpr ((mem_iff.mp hx).1 k))
    (dist x' (p k)) (max (potential q p x) (potential q p x'))
  have start := mem y hy mid.1.le mid.2.le (low.le.trans (le_max_left _ _))
  obtain ⟨m,hm,least⟩ := compact.exists_isMinOn ⟨y,start⟩
    fun z hz => (smooth (inside z hz).1).continuousAt.continuousWithinAt
  have below := (least start).trans_lt low
  have below' :=
    (least (mem y' hy' mid'.1.le mid'.2.le (low'.le.trans (le_max_right _ _)))).trans_lt low'
  obtain ⟨site,ge,le⟩ := inside m hm
  have lo : dist x (p k) < dist m (p k) := lt_of_le_of_ne ge fun e =>
    below.not_ge (lone_min level pos hx off site e.symm)
  have hi : dist m (p k) < dist x' (p k) := lt_of_le_of_ne le fun e =>
    below'.not_ge (lone_min level pos hx' off' site e)
  refine lone_saddle hv level line pos site ?_
  have cont : Continuous fun z : Space => dist z (p k) := by fun_prop
  filter_upwards [eventually_all.mpr fun j => eventually_ne_nhds (site j),
    cont.continuousAt.eventually (lt_mem_nhds lo),
    cont.continuousAt.eventually (gt_mem_nhds hi)] with z hz zlo zhi
  by_cases top : potential q p z ≤ max (potential q p x) (potential q p x')
  · exact least (mem z hz zlo.le zhi.le top)
  · exact (below.trans_le (le_max_left _ _)).le.trans (not_le.mp top).le

/-- With one negative charge and every other charge positive, at sites of a plane that are
not on one line, all equilibria off the plane are at one distance from the site of the
negative charge. -/
theorem lone_dist (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (neg : q k < 0) (pos : ∀ j, j ≠ k → 0 < q j)
    (hx : x ∈ equilibria q p) (off : ⟪v, x⟫ ≠ b) (hx' : x' ∈ equilibria q p)
    (off' : ⟪v, x'⟫ ≠ b) : dist x (p k) = dist x' (p k) := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact shell hv level line neg pos hx off hx' off' lt
  · exact shell hv level line neg pos hx' off' hx off gt

/-- With one negative charge and every other charge positive, at sites of a plane that are
not on one line, each side of the plane holds at most one equilibrium. -/
theorem lone_side (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (neg : q k < 0) (pos : ∀ j, j ≠ k → 0 < q j)
    (s : ℝ) : (side p q v b s).Subsingleton := fun _ hx _ hx' =>
  injOn_dist hv level line neg pos s hx hx'
    (lone_dist hv level line neg pos hx.1 (side_off hx) hx'.1 (side_off hx'))

/-- One negative charge and positive charges otherwise, at coplanar sites that are not on
one line, have at most two equilibria off the plane of the sites. -/
theorem lone_outside (plane : Coplanar ℝ (Set.range p)) (line : ¬Collinear ℝ (Set.range p))
    (neg : q k < 0) (pos : ∀ j, j ≠ k → 0 < q j) : (outside p q).encard ≤ 2 := by
  obtain ⟨v,hv,b,level⟩ := Planar.normal plane
  have sites : ∀ j, ⟪v, p j⟫ = b := fun j => level _ (Set.mem_range_self j)
  have h := outside_le hv sites fun s =>
    Set.encard_le_one_iff_subsingleton.mpr (lone_side hv sites line neg pos s)
  rwa [mul_one] at h

end
end Max.Hypotheses.PolyMax.Offplane
