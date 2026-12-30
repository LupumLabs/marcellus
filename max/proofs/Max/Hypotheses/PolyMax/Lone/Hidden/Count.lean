import Max.Hypotheses.PolyMax.Lone.Hidden.Marked
import Max.Hypotheses.PolyMax.Lone.Hidden.Minimum
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # One charge of opposite sign in a larger space

Space is embedded isometrically and linearly in a finite-dimensional
real inner product space. The sites lie in space, not on one line, and
every charge but possibly one is positive. The class studied is that of
the equilibria of the embedded sites whose weights have nonpositive
sum. By `Hidden.mass_zero` it contains every equilibrium that is not in
the embedded space.

The proof of `Lone.light_dist` carries over. Along the displacement
from the marked site the potential drops on both sides of such an
equilibrium (`Hidden.step`, from `Hidden.line` and the sign of
`Hidden.radial`). Among the points that are not sites, the potential is
least at the equilibrium on the sphere through it about the marked site
(`Hidden.sphere_min`). Two such equilibria at different distances from
the marked site would contradict the minimum principle
`Hidden.min_frontier` on the closed shell between them. So all of them
are at one distance from the marked site (`Hidden.light_site`), and by
the pair identity `Hidden.pair` at one distance from each site
(`Hidden.light_dist`).

If the sites are not coplanar, any two of them are at one distance from
every point of the embedded space (`Hidden.light_eq`). So an equilibrium
of this class that lies in the embedded space is the only one
(`Hidden.light_unique`), and then every equilibrium of the embedded
sites lies in the embedded space (`Hidden.light_range`).

`Hidden.level_min`, `Hidden.dist_positive` and `Hidden.eq_of_negative`
are for charges of any signs. An equilibrium whose weights have
nonpositive sum minimizes the potential among the points that are not
sites and are at its distances from all sites of negative charge. Two
equilibria whose weights have nonpositive total sum, at equal distances
from every site of negative charge, are at equal distances from every
site of positive charge. For nonzero charges at sites of space that are
not coplanar, two equilibria of the embedded sites whose weights have
nonpositive sum and which are at equal distances from every site of
negative charge are at one distance from every point of the embedded
space.
-/

namespace Max.Hypotheses.PolyMax.Lone.Hidden

open Electrostatics Finset Challenge Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} {a : Fin n → V} {p : Fin n → Space} {q : Fin n → ℝ} {y z z' : V} {k : Fin n}

/-- A vector with equality in the Cauchy-Schwarz inequality against a nonzero vector is a
multiple of it. -/
theorem parallel {v c : V} (hc : c ≠ 0) (h : ‖v‖ ^ 2 * ‖c‖ ^ 2 - ⟪v, c⟫ ^ 2 = 0) :
    v = (⟪v, c⟫ / ‖c‖ ^ 2) • c := by
  have hn : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [← sub_eq_zero,← norm_eq_zero,← sq_eq_zero_iff,norm_sub_sq_real,norm_smul,
    real_inner_smul_right,mul_pow,Real.norm_eq_abs,sq_abs]
  field_simp
  linear_combination h

/-- With every charge but that of site k positive, let z be a point that is not a site,
whose weights have nonpositive sum, and such that the displacement from some site is not
parallel to that from site k. Three times the sum of the charges times the squared inner
products of the displacements with that from site k, over the fifth powers of the
distances, is less than the sum of the weights times the squared distance from site k. -/
theorem radial (pos : ∀ j, j ≠ k → 0 < q j) (hz : ∀ j, z ≠ a j)
    (mass : ∑ j, weight a q z j ≤ 0) {i : Fin n}
    (off : ‖z - a i‖ ^ 2 * ‖z - a k‖ ^ 2 - ⟪z - a i, z - a k⟫ ^ 2 ≠ 0) :
    3 * ∑ j, q j * ⟪z - a j, z - a k⟫ ^ 2 / dist z (a j) ^ 5 <
      (∑ j, weight a q z j) * dist z (a k) ^ 2 := by
  have r (j : Fin n) := dist_pos.mpr (hz j)
  obtain ⟨A,hA⟩ : ∃ A : Fin n → ℝ, ∀ j,
      A j = ‖z - a j‖ ^ 2 * ‖z - a k‖ ^ 2 - ⟪z - a j, z - a k⟫ ^ 2 := ⟨_,fun _ => rfl⟩
  have e : ∑ j, q j / dist z (a j) ^ 5 * A j = dist z (a k) ^ 2 * ∑ j, weight a q z j -
      ∑ j, q j * ⟪z - a j, z - a k⟫ ^ 2 / dist z (a j) ^ 5 := by
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have ne := (r j).ne'
    rw [hA,weight,← dist_eq_norm,← dist_eq_norm]
    field_simp
  have own : A k = 0 := by
    rw [hA,real_inner_self_eq_norm_sq]
    ring
  have nonneg (j : Fin n) : 0 ≤ A j := by
    have cs := real_inner_mul_inner_self_le (z - a j) (z - a k)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at cs
    rw [hA]
    linarith
  have term (j : Fin n) (_ : j ∈ univ) : 0 ≤ q j / dist z (a j) ^ 5 * A j := by
    by_cases h : j = k
    · rw [h,own,mul_zero]
    · exact mul_nonneg (div_pos (pos j h) (pow_pos (r j) 5)).le (nonneg j)
  have Ai : A i ≠ 0 := by
    rw [hA]
    exact off
  have ik : i ≠ k := fun h => Ai (h ▸ own)
  have big : 0 < ∑ j, q j / dist z (a j) ^ 5 * A j :=
    sum_pos' term ⟨i,mem_univ i,mul_pos (div_pos (pos i ik) (pow_pos (r i) 5))
      (lt_of_le_of_ne (nonneg i) Ai.symm)⟩
  have m := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (dist z (a k))) mass
  linarith

/-- At a parameter t above minus the distance from z to site k, the point reached from z
along the unit displacement from site k is at that distance plus t from site k. -/
theorem ray_dist (hk : z ≠ a k) {t : ℝ} (ht : -dist z (a k) < t) :
    dist (z + t • (dist z (a k))⁻¹ • (z - a k)) (a k) = dist z (a k) + t := by
  have rk := dist_pos.mpr hk
  have rne := rk.ne'
  have e : 1 + t * (dist z (a k))⁻¹ = (dist z (a k) + t) * (dist z (a k))⁻¹ := by
    field_simp
  rw [dist_eq_norm,show z + t • (dist z (a k))⁻¹ • (z - a k) - a k =
    (1 + t * (dist z (a k))⁻¹) • (z - a k) by module,norm_smul,← dist_eq_norm,
    Real.norm_of_nonneg (by rw [e]; exact mul_nonneg (by linarith) (inv_nonneg.mpr rk.le)),e]
  field_simp

/-- With every charge but that of site k positive, let z be an equilibrium whose weights
have nonpositive sum and such that the displacement from some site is not parallel to that
from site k. At the points near z on the line through z and site k, other than z, the
potential is smaller than at z, and they are not sites. -/
theorem step (pos : ∀ j, j ≠ k → 0 < q j) (hz : Equilibrium a q z)
    (mass : ∑ j, weight a q z j ≤ 0) {i : Fin n}
    (off : ‖z - a i‖ ^ 2 * ‖z - a k‖ ^ 2 - ⟪z - a i, z - a k⟫ ^ 2 ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, t ≠ 0 → |t| < ε →
      (∀ j, z + t • (dist z (a k))⁻¹ • (z - a k) ≠ a j) ∧
      Kelvin.potential a q (z + t • (dist z (a k))⁻¹ • (z - a k)) <
        Kelvin.potential a q z := by
  have rk := dist_pos.mpr (hz.1 k)
  have unit : ‖(dist z (a k))⁻¹ • (z - a k)‖ = 1 := by
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos rk,← dist_eq_norm,
      inv_mul_cancel₀ rk.ne']
  obtain ⟨κ,cont,val,eq⟩ := line (q := q) hz.1 unit
  have c : ∑ j, weight a q z j * ⟪z - a j, (dist z (a k))⁻¹ • (z - a k)⟫ = 0 := by
    have h := congrArg (fun v => ⟪v, (dist z (a k))⁻¹ • (z - a k)⟫) hz.2
    simpa only [field,sum_inner,real_inner_smul_left,inner_zero_left] using h
  have neg : κ 0 < 0 := by
    have h := radial pos hz.1 mass off
    have comp (j : Fin n) :
        q j * ⟪z - a j, (dist z (a k))⁻¹ • (z - a k)⟫ ^ 2 / dist z (a j) ^ 5 =
          (q j * ⟪z - a j, z - a k⟫ ^ 2 / dist z (a j) ^ 5) / dist z (a k) ^ 2 := by
      rw [real_inner_smul_right]
      ring
    have sq : 0 < dist z (a k) ^ 2 := pow_pos rk 2
    have small : (∑ j, q j * ⟪z - a j, z - a k⟫ ^ 2 / dist z (a j) ^ 5) / dist z (a k) ^ 2 <
        (∑ j, weight a q z j) / 3 := by
      rw [div_lt_iff₀ sq]
      linarith
    rw [val,sum_congr rfl fun j _ => comp j,← sum_div]
    linarith
  have low : ∀ᶠ t in 𝓝 (0 : ℝ), κ t < 0 := cont.eventually (gt_mem_nhds neg)
  have ray : Tendsto (fun t : ℝ => z + t • (dist z (a k))⁻¹ • (z - a k)) (𝓝 0) (𝓝 z) := by
    have cont : Continuous fun t : ℝ => z + t • (dist z (a k))⁻¹ • (z - a k) := by fun_prop
    simpa using cont.tendsto 0
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp
    ((eq.and low).and (ray.eventually (eventually_all.mpr fun j => eventually_ne_nhds (hz.1 j))))
  refine ⟨ε,hε,fun t t0 small => ?_⟩
  obtain ⟨⟨e,l⟩,site⟩ := h (y := t) (by rwa [Real.dist_eq,sub_zero])
  refine ⟨site,?_⟩
  rw [c,mul_zero,zero_add] at e
  have drop : t ^ 2 * κ t < 0 := mul_neg_of_pos_of_neg (by positivity) l
  linarith

/-- With every charge but that of site k positive, let z be an equilibrium whose weights
have nonpositive sum and such that the displacement from some site is not parallel to that
from site k, and let ρ be a number other than the distance from z to site k. Some point that
is not a site has smaller potential than z and a distance from site k strictly between that
of z and ρ. -/
theorem nudge (pos : ∀ j, j ≠ k → 0 < q j) (hz : Equilibrium a q z)
    (mass : ∑ j, weight a q z j ≤ 0) {i : Fin n}
    (off : ‖z - a i‖ ^ 2 * ‖z - a k‖ ^ 2 - ⟪z - a i, z - a k⟫ ^ 2 ≠ 0) {ρ : ℝ}
    (ne : ρ ≠ dist z (a k)) :
    ∃ y, (∀ j, y ≠ a j) ∧ Kelvin.potential a q y < Kelvin.potential a q z ∧
      dist y (a k) ∈ Set.uIoo (dist z (a k)) ρ := by
  have rk := dist_pos.mpr (hz.1 k)
  obtain ⟨ε,hε,h⟩ := step pos hz mass off
  have d : 0 < |ρ - dist z (a k)| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨τ,τ0,τε,τr,τρ⟩ : ∃ τ, 0 < τ ∧ τ < ε ∧ τ < dist z (a k) ∧
      τ < |ρ - dist z (a k)| :=
    ⟨min (ε / 2) (min (dist z (a k) / 2) (|ρ - dist z (a k)| / 2)),
      lt_min (half_pos hε) (lt_min (half_pos rk) (half_pos d)),
      (min_le_left _ _).trans_lt (half_lt_self hε),
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self rk),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self d)⟩
  rcases lt_or_gt_of_ne ne with lt | gt
  · obtain ⟨site,low⟩ := h (-τ) (neg_ne_zero.mpr τ0.ne') (by rwa [abs_neg,abs_of_pos τ0])
    refine ⟨_,site,low,?_⟩
    rw [ray_dist (hz.1 k) (by linarith),Set.uIoo_of_gt lt]
    rw [abs_of_neg (sub_neg.mpr lt)] at τρ
    exact ⟨by linarith,by linarith⟩
  · obtain ⟨site,low⟩ := h τ τ0.ne' (by rwa [abs_of_pos τ0])
    refine ⟨_,site,low,?_⟩
    rw [ray_dist (hz.1 k) (by linarith),Set.uIoo_of_lt gt]
    rw [abs_of_pos (sub_pos.mpr gt)] at τρ
    exact ⟨by linarith,by linarith⟩

omit [InnerProductSpace ℝ V] in
/-- With the charge of site k negative and every other charge positive, the potential at
distance at least r from site k, for positive r, is at least the term of any other site
plus the charge of site k over r. -/
theorem barrier (neg : q k < 0) (pos : ∀ j, j ≠ k → 0 < q j) {r : ℝ} (hr : 0 < r)
    (far : r ≤ dist y (a k)) {j : Fin n} (ne : j ≠ k) :
    q j / dist y (a j) + q k / r ≤ Kelvin.potential a q y := by
  have one := single_le_sum (f := fun i => q i / dist y (a i))
    (fun i hi => div_nonneg (pos i (ne_of_mem_erase hi)).le dist_nonneg)
    (mem_erase.mpr ⟨ne,mem_univ j⟩)
  have core : q k / r ≤ q k / dist y (a k) := by
    rw [div_le_div_iff₀ hr (hr.trans_le far)]
    exact mul_le_mul_of_nonpos_left far neg.le
  calc q j / dist y (a j) + q k / r
      ≤ ∑ i ∈ univ.erase k, q i / dist y (a i) + q k / dist y (a k) := add_le_add one core
    _ = Kelvin.potential a q y := sum_erase_add univ _ (mem_univ k)

/-- With the charge of site k negative and every other charge positive, take a closed shell
about site k of positive inner radius. Its points that are not sites and where the
potential is at most c lie in a compact set of points of the shell that are not sites. -/
theorem pen [FiniteDimensional ℝ V] (neg : q k < 0) (pos : ∀ j, j ≠ k → 0 < q j) {r : ℝ}
    (hr : 0 < r) (r' c : ℝ) : ∃ K : Set V, IsCompact K ∧
      (∀ z ∈ K, (∀ j, z ≠ a j) ∧ r ≤ dist z (a k) ∧ dist z (a k) ≤ r') ∧
      ∀ z, (∀ j, z ≠ a j) → r ≤ dist z (a k) → dist z (a k) ≤ r' →
        Kelvin.potential a q z ≤ c → z ∈ K := by
  obtain ⟨L,hL,big⟩ : ∃ L : ℝ, 0 < L ∧ c - q k / r < L :=
    ⟨|c - q k / r| + 1,by positivity,(le_abs_self _).trans_lt (lt_add_one _)⟩
  refine ⟨{z | r ≤ dist z (a k) ∧ dist z (a k) ≤ r' ∧ ∀ j, q j ≤ L * dist z (a j)},?_,?_,?_⟩
  · refine (isCompact_closedBall (a k) r').of_isClosed_subset ?_ fun z hz => hz.2.1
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
      linarith [barrier neg pos hr lo h (a := a)]

/-- At a point of the larger space other than site k, with the sites not on one line, the
displacement from some site is not parallel to that from site k. -/
theorem off_line (e : Space →ₗᵢ[ℝ] V) (line : ¬Collinear ℝ (Set.range p)) (hz : z ≠ e (p k)) :
    ∃ i, ‖z - e (p i)‖ ^ 2 * ‖z - e (p k)‖ ^ 2 - ⟪z - e (p i), z - e (p k)⟫ ^ 2 ≠ 0 := by
  by_contra none
  simp only [not_exists,not_not] at none
  obtain ⟨l,hl⟩ : ∃ l : Fin n → ℝ, ∀ j, z - e (p j) = l j • (z - e (p k)) :=
    ⟨_,fun j => parallel (sub_ne_zero.mpr hz) (none j)⟩
  have diff (j : Fin n) : e (p j - p k) = (1 - l j) • (z - e (p k)) := by
    rw [map_sub,sub_smul,one_smul,← hl j]
    abel
  by_cases all : ∀ j, p j = p k
  · refine line ((collinear_singleton ℝ (p k)).subset ?_)
    rintro _ ⟨j,rfl⟩
    exact all j
  · simp only [not_forall] at all
    obtain ⟨i,hi⟩ := all
    have ci : 1 - l i ≠ 0 := fun h0 => by
      have h := diff i
      rw [h0,zero_smul] at h
      exact hi (sub_eq_zero.mp (e.injective (h.trans (map_zero e).symm)))
    refine line ((collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨p k,p i - p k,?_⟩)
    rintro _ ⟨j,rfl⟩
    refine ⟨(1 - l j) / (1 - l i),e.injective ?_⟩
    rw [vadd_eq_add,map_add,map_smul,diff i,smul_smul,div_mul_cancel₀ _ ci,← diff j,map_sub]
    abel

omit [InnerProductSpace ℝ V] in
/-- With every charge but that of site k positive, that charge nonnegative and at least one
other charge, the weights at a point that is not a site have positive sum. -/
theorem weight_pos (pos : ∀ j, j ≠ k → 0 < q j) (hk : 0 ≤ q k) {i : Fin n} (ik : i ≠ k)
    (hz : ∀ j, z ≠ a j) : 0 < ∑ j, weight a q z j := by
  have r (j : Fin n) := pow_pos (dist_pos.mpr (hz j)) 3
  refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ i,div_pos (pos i ik) (r i)⟩
  rcases eq_or_ne j k with rfl | ne
  · exact div_nonneg hk (r j).le
  · exact (div_pos (pos j ne) (r j)).le

/-- With one negative charge and every other charge positive, no equilibrium of the embedded
sites whose weights have nonpositive sum is nearer to the site of the negative charge than
another, if at each of the two some displacement from a site is not parallel to that from
the site of the negative charge. -/
private theorem shell [FiniteDimensional ℝ V] (e : Space →ₗᵢ[ℝ] V) (neg : q k < 0)
    (pos : ∀ j, j ≠ k → 0 < q j) (hz : Equilibrium (e ∘ p) q z)
    (mass : ∑ j, weight (e ∘ p) q z j ≤ 0) {i : Fin n}
    (off : ‖z - (e ∘ p) i‖ ^ 2 * ‖z - (e ∘ p) k‖ ^ 2 -
      ⟪z - (e ∘ p) i, z - (e ∘ p) k⟫ ^ 2 ≠ 0)
    (hz' : Equilibrium (e ∘ p) q z') (mass' : ∑ j, weight (e ∘ p) q z' j ≤ 0) {i' : Fin n}
    (off' : ‖z' - (e ∘ p) i'‖ ^ 2 * ‖z' - (e ∘ p) k‖ ^ 2 -
      ⟪z' - (e ∘ p) i', z' - (e ∘ p) k⟫ ^ 2 ≠ 0)
    (lt : dist z ((e ∘ p) k) < dist z' ((e ∘ p) k)) : False := by
  obtain ⟨y,hy,low,mid⟩ := nudge pos hz mass off lt.ne'
  obtain ⟨y',hy',low',mid'⟩ := nudge pos hz' mass' off' lt.ne
  rw [Set.uIoo_of_lt lt] at mid
  rw [Set.uIoo_of_gt lt] at mid'
  obtain ⟨K,compact,inside,mem⟩ := pen (a := e ∘ p) neg pos (dist_pos.mpr (hz.1 k))
    (dist z' ((e ∘ p) k))
    (max (Kelvin.potential (e ∘ p) q z) (Kelvin.potential (e ∘ p) q z'))
  obtain ⟨w,hw,lw,lw'⟩ : ∃ w ∈ K, Kelvin.potential (e ∘ p) q w < Kelvin.potential (e ∘ p) q z ∧
      Kelvin.potential (e ∘ p) q w < Kelvin.potential (e ∘ p) q z' := by
    rcases le_total (Kelvin.potential (e ∘ p) q y) (Kelvin.potential (e ∘ p) q y') with h | h
    · exact ⟨y,mem y hy mid.1.le mid.2.le (low.le.trans (le_max_left _ _)),low,
        h.trans_lt low'⟩
    · exact ⟨y',mem y' hy' mid'.1.le mid'.2.le (low'.le.trans (le_max_right _ _)),
        h.trans_lt low,low'⟩
  obtain ⟨m,hm,le⟩ := min_frontier e compact (fun z hz => (inside z hz).1) hw
  obtain ⟨site,ge,le'⟩ := inside m (compact.isClosed.frontier_subset hm)
  have lo : dist z ((e ∘ p) k) < dist m ((e ∘ p) k) := lt_of_le_of_ne ge fun h =>
    (le.trans_lt lw).not_ge (sphere_min pos hz mass site h.symm)
  have hi : dist m ((e ∘ p) k) < dist z' ((e ∘ p) k) := lt_of_le_of_ne le' fun h =>
    (le.trans_lt lw').not_ge (sphere_min pos hz' mass' site h)
  refine hm.2 (mem_interior_iff_mem_nhds.mpr ?_)
  have cont : Continuous fun u : V => dist u ((e ∘ p) k) := by fun_prop
  filter_upwards [eventually_all.mpr fun j => eventually_ne_nhds (site j),
    cont.continuousAt.eventually (lt_mem_nhds lo),
    cont.continuousAt.eventually (gt_mem_nhds hi),
    (continuousAt site).eventually (gt_mem_nhds (le.trans_lt lw))] with u hu ulo uhi below
  exact mem u hu ulo.le uhi.le (below.le.trans (le_max_left _ _))

/-- With every charge but that of site k positive, at sites not on one line, all equilibria
of the embedded sites whose weights have nonpositive sum are at one distance from site k. -/
theorem light_site [FiniteDimensional ℝ V] (e : Space →ₗᵢ[ℝ] V)
    (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ j, j ≠ k → 0 < q j)
    (hz : Equilibrium (e ∘ p) q z) (mass : ∑ j, weight (e ∘ p) q z j ≤ 0)
    (hz' : Equilibrium (e ∘ p) q z') (mass' : ∑ j, weight (e ∘ p) q z' j ≤ 0) :
    dist z (e (p k)) = dist z' (e (p k)) := by
  obtain ⟨i,off⟩ := off_line e line (hz.1 k)
  obtain ⟨i',off'⟩ := off_line e line (hz'.1 k)
  rcases le_or_gt 0 (q k) with hk | neg
  · have ik : i ≠ k := fun h => off (by rw [h,real_inner_self_eq_norm_sq]; ring)
    exact absurd mass (weight_pos pos hk ik hz.1).not_ge
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact shell e neg pos hz mass off hz' mass' off' lt
  · exact shell e neg pos hz' mass' off' hz mass off gt

/-- Two equilibria: the charges, weighted by the change of the squared distance times the
change of the inverse cubed distance, sum to the sum of the weights at both points times the
squared distance between them. -/
theorem pair (hz : Equilibrium a q z) (hz' : Equilibrium a q z') :
    ∑ j, q j * (dist z' (a j) ^ 2 - dist z (a j) ^ 2) *
        (1 / dist z (a j) ^ 3 - 1 / dist z' (a j) ^ 3) =
      (∑ j, weight a q z j + ∑ j, weight a q z' j) * dist z z' ^ 2 := by
  calc _ = ∑ j, weight a q z j * (dist z' (a j) ^ 2 - dist z (a j) ^ 2) -
        ∑ j, weight a q z' j * (dist z' (a j) ^ 2 - dist z (a j) ^ 2) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by rw [weight,weight]; ring
    _ = _ := by
        simp only [mul_sub,sum_sub_distrib]
        rw [shift hz z',shift hz' z,dist_comm z' z]
        ring

/-- Two equilibria whose weights have nonpositive total sum, at equal distances from every
site of negative charge, are at equal distances from every site of positive charge. -/
theorem dist_positive (hz : Equilibrium a q z) (hz' : Equilibrium a q z')
    (mass : ∑ j, weight a q z j + ∑ j, weight a q z' j ≤ 0)
    (same : ∀ j, q j < 0 → dist z (a j) = dist z' (a j)) {j : Fin n} (hj : 0 < q j) :
    dist z (a j) = dist z' (a j) := by
  have r (i) := dist_pos.mpr (hz.1 i)
  have r' (i) := dist_pos.mpr (hz'.1 i)
  have term (i : Fin n) (_ : i ∈ univ) : 0 ≤ q i * (dist z' (a i) ^ 2 - dist z (a i) ^ 2) *
      (1 / dist z (a i) ^ 3 - 1 / dist z' (a i) ^ 3) := by
    rcases lt_or_ge (q i) 0 with neg | pos
    · rw [same i neg,sub_self,mul_zero,zero_mul]
    · rw [mul_assoc]
      exact mul_nonneg pos (term_nonneg (r i) (r' i))
  have zero : ∑ i, q i * (dist z' (a i) ^ 2 - dist z (a i) ^ 2) *
      (1 / dist z (a i) ^ 3 - 1 / dist z' (a i) ^ 3) = 0 := by
    refine le_antisymm ?_ (sum_nonneg term)
    rw [pair hz hz']
    exact mul_nonpos_of_nonpos_of_nonneg mass (sq_nonneg _)
  by_contra ne
  have h := (sum_eq_zero_iff_of_nonneg term).mp zero j (mem_univ j)
  rw [mul_assoc] at h
  exact (mul_pos hj (term_pos (r j) (r' j) ne)).ne' h

/-- With every charge but one positive, at sites not on one line, all equilibria of the
embedded sites whose weights have nonpositive sum are at one distance from each site. -/
theorem light_dist [FiniteDimensional ℝ V] (e : Space →ₗᵢ[ℝ] V)
    (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ j, j ≠ k → 0 < q j)
    (hz : Equilibrium (e ∘ p) q z) (mass : ∑ j, weight (e ∘ p) q z j ≤ 0)
    (hz' : Equilibrium (e ∘ p) q z') (mass' : ∑ j, weight (e ∘ p) q z' j ≤ 0) (j : Fin n) :
    dist z (e (p j)) = dist z' (e (p j)) := by
  by_cases jk : j = k
  · rw [jk]
    exact light_site e line pos hz mass hz' mass'
  · refine dist_positive hz hz' (add_nonpos mass mass') (fun i hi => ?_) (pos j jk)
    by_cases ik : i = k
    · rw [ik]
      exact light_site e line pos hz mass hz' mass'
    · exact absurd hi (pos i ik).not_gt

/-- For charges of any signs, an equilibrium whose weights have nonpositive sum minimizes
the potential among the points that are not sites and are at its distances from all sites
of negative charge. -/
theorem level_min (hz : Equilibrium a q z) (mass : ∑ j, weight a q z j ≤ 0)
    (hy : ∀ j, y ≠ a j) (same : ∀ j, q j < 0 → dist y (a j) = dist z (a j)) :
    Kelvin.potential a q z ≤ Kelvin.potential a q y :=
  marked_min (S := univ.filter (q · < 0)) (by simp) hz mass hy (by simpa using same)

/-- Two points of the larger space at equal distances from all sites are at one distance
from every point of the embedded space, unless the sites are coplanar. -/
theorem eq_of_dist [FiniteDimensional ℝ V] (e : Space →ₗᵢ[ℝ] V)
    (space : ¬Coplanar ℝ (Set.range p)) (same : ∀ j, dist z (e (p j)) = dist z' (e (p j)))
    (x : Space) : dist z (e x) = dist z' (e x) := by
  have cut (j : Fin n) : ⟪z - z', e (p j)⟫ = (‖z‖ ^ 2 - ‖z'‖ ^ 2) / 2 := by
    have h := congrArg (· ^ 2) (same j)
    simp only [dist_eq_norm,norm_sub_sq_real] at h
    rw [inner_sub_left]
    linarith
  obtain ⟨g,hg⟩ : ∃ g : Space, ∀ x, ⟪g, x⟫ = ⟪z - z', e x⟫ :=
    ⟨LinearMap.adjoint e.toLinearMap (z - z'),fun x =>
      LinearMap.adjoint_inner_left e.toLinearMap x (z - z')⟩
  have flat : g = 0 := by
    by_contra ne
    have hd : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr ne
    refine space (Planar.coplanar_of_level (v := ‖g‖⁻¹ • g)
      (b := ‖g‖⁻¹ * ((‖z‖ ^ 2 - ‖z'‖ ^ 2) / 2)) ?_ ?_)
    · rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hd]
    · rintro _ ⟨j,rfl⟩
      rw [real_inner_smul_left,hg,cut j]
  have cross : ⟪z, e x⟫ = ⟪z', e x⟫ := by
    have h := hg x
    rw [flat,inner_zero_left,inner_sub_left] at h
    linarith
  have size : ‖z‖ ^ 2 = ‖z'‖ ^ 2 := by
    obtain ⟨j⟩ : Nonempty (Fin n) := by
      by_contra none
      rw [not_nonempty_iff] at none
      exact space (by rw [Set.range_eq_empty p]; exact coplanar_empty ℝ Space)
    have h := cut j
    have h' := hg (p j)
    rw [flat,inner_zero_left] at h'
    linarith
  have sq : dist z (e x) ^ 2 = dist z' (e x) ^ 2 := by
    rw [dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real,cross,size]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp sq

/-- For nonzero charges of any signs at sites that are not coplanar, two equilibria of the
embedded sites whose weights have nonpositive sum and which are at equal distances from
every site of negative charge are at one distance from every point of the embedded
space. -/
theorem eq_of_negative [FiniteDimensional ℝ V] (e : Space →ₗᵢ[ℝ] V)
    (space : ¬Coplanar ℝ (Set.range p)) (nz : ∀ j, q j ≠ 0)
    (hz : Equilibrium (e ∘ p) q z) (mass : ∑ j, weight (e ∘ p) q z j ≤ 0)
    (hz' : Equilibrium (e ∘ p) q z') (mass' : ∑ j, weight (e ∘ p) q z' j ≤ 0)
    (same : ∀ j, q j < 0 → dist z (e (p j)) = dist z' (e (p j))) (x : Space) :
    dist z (e x) = dist z' (e x) :=
  eq_of_dist e space (fun j => (lt_or_gt_of_ne (nz j)).elim (same j) fun pos =>
    dist_positive hz hz' (add_nonpos mass mass') same pos) x

/-- With every charge but one positive, at sites that are not coplanar, any two equilibria
of the embedded sites whose weights have nonpositive sum are at one distance from every
point of the embedded space. -/
theorem light_eq [FiniteDimensional ℝ V] (e : Space →ₗᵢ[ℝ] V)
    (space : ¬Coplanar ℝ (Set.range p)) (pos : ∀ j, j ≠ k → 0 < q j)
    (hz : Equilibrium (e ∘ p) q z) (mass : ∑ j, weight (e ∘ p) q z j ≤ 0)
    (hz' : Equilibrium (e ∘ p) q z') (mass' : ∑ j, weight (e ∘ p) q z' j ≤ 0) (x : Space) :
    dist z (e x) = dist z' (e x) :=
  eq_of_dist e space (light_dist e (fun c => space c.coplanar) pos hz mass hz' mass') x

/-- With every charge but one positive, at sites that are not coplanar, an equilibrium of
the embedded sites that lies in the embedded space and whose weights have nonpositive sum
is the only equilibrium of the embedded sites whose weights have nonpositive sum. -/
theorem light_unique [FiniteDimensional ℝ V] (e : Space →ₗᵢ[ℝ] V)
    (space : ¬Coplanar ℝ (Set.range p)) (pos : ∀ j, j ≠ k → 0 < q j)
    (hz : Equilibrium (e ∘ p) q z) (mass : ∑ j, weight (e ∘ p) q z j ≤ 0)
    (on : z ∈ Set.range e) (hz' : Equilibrium (e ∘ p) q z')
    (mass' : ∑ j, weight (e ∘ p) q z' j ≤ 0) : z' = z := by
  obtain ⟨x,rfl⟩ := on
  have h := light_eq e space pos hz mass hz' mass' x
  rw [dist_self] at h
  exact dist_eq_zero.mp h.symm

/-- With every charge but one positive, at sites that are not coplanar, if some equilibrium
of the embedded sites lies in the embedded space and has weights of nonpositive sum, then
every equilibrium of the embedded sites lies in the embedded space. -/
theorem light_range [FiniteDimensional ℝ V] (e : Space →ₗᵢ[ℝ] V)
    (space : ¬Coplanar ℝ (Set.range p)) (pos : ∀ j, j ≠ k → 0 < q j)
    (hz : Equilibrium (e ∘ p) q z) (mass : ∑ j, weight (e ∘ p) q z j ≤ 0)
    (on : z ∈ Set.range e) (hz' : Equilibrium (e ∘ p) q z') : z' ∈ Set.range e := by
  by_contra off
  exact off (light_unique e space pos hz mass on hz' (mass_zero e hz' off).le ▸ on)

end

end Max.Hypotheses.PolyMax.Lone.Hidden
