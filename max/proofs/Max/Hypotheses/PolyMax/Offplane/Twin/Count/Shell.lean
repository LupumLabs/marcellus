import Max.Hypotheses.PolyMax.Offplane.Pair
import Max.Hypotheses.PolyMax.Offplane.Twin.Count.Scale
import Max.Hypotheses.PolyMax.Offplane.Twin.Count.Sphere

/-! # At most one equilibrium of negative potential on each side

Two sites k and l at distinct points carry negative charges and every
other charge is positive. `Count.ratio` is the distance to site k over
the distance to site l.

An equilibrium whose weights have nonpositive sum and whose potential
is not positive minimizes the potential among the points that are not
sites and have its ratio (`Count.ratio_min`). If its potential is
negative, a point of that kind with the same potential is at its
distance from every site (`Count.ratio_eq`).

Let two such equilibria of negative potential, each with weights of
negative sum or not coplanar with the sites, have different ratios.
For each of them some point that is not a site has smaller potential and
a ratio strictly between the two (`Count.ratio_nudge`). The points that
are not sites, with a ratio between two positive bounds and a potential
at most a given negative number, lie in a compact set of such points
(`Count.ratio_pen`). The minimum principle `Lone.min_frontier` then
gives a point of smaller potential with one of the two ratios, against
`Count.ratio_min`. So two such equilibria have one ratio, and by
`Count.ratio_eq` they are at one distance from each site
(`Count.low_dist`).

For sites of one plane, not on one line, each side of the plane
therefore holds at most one equilibrium of negative potential
(`Count.low_side`). At sites that are not coplanar, at most one
equilibrium has weights of nonpositive sum and negative potential
(`Count.low_space`).

Let the displacements of every site of positive charge from sites k and
l have negative inner product. Every equilibrium off the plane then has
negative potential by `Count.inside_neg`. Each side holds at most one
equilibrium (`Count.inside_side`), it is nondegenerate
(`Count.inside_regular`), and at most two equilibria are not coplanar
with the sites (`Count.inside_outside`).
-/

namespace Max.Hypotheses.PolyMax.Offplane.Twin.Count

open Electrostatics Finset Challenge Lone Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x x' y : Space} {b : ℝ}
  {k l : Fin n}

/-- The distance to site k over the distance to site l. -/
def ratio (p : Fin n → Space) (k l : Fin n) (z : Space) : ℝ := dist z (p k) / dist z (p l)

/-- The ratio is positive at a point that is not a site. -/
theorem ratio_pos (hy : ∀ j, y ≠ p j) : 0 < ratio p k l y :=
  div_pos (dist_pos.mpr (hy k)) (dist_pos.mpr (hy l))

private theorem ratio_cont (hy : ∀ j, y ≠ p j) : ContinuousAt (ratio p k l) y := by
  have h : ContinuousAt (fun z => dist z (p k) / dist z (p l)) y :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (dist_pos.mpr (hy l)).ne'
  exact h

/-- Two points with one ratio, neither of them a site, are at distances from sites k and l
that differ by one factor. -/
private theorem common (hx : ∀ j, x ≠ p j) (hy : ∀ j, y ≠ p j)
    (same : ratio p k l y = ratio p k l x) (i : Fin n) (hi : i ∈ ({k, l} : Finset (Fin n))) :
    dist y (p i) = dist y (p k) / dist x (p k) * dist x (p i) := by
  have rk := dist_pos.mpr (hx k)
  have rl := dist_pos.mpr (hx l)
  have sl := dist_pos.mpr (hy l)
  rw [ratio,ratio,div_eq_div_iff sl.ne' rl.ne'] at same
  rcases mem_insert.mp hi with e | e
  · rw [e,div_mul_cancel₀ _ rk.ne']
  · rw [mem_singleton.mp e]
    field_simp
    linarith

/-- With every charge but those of sites k and l nonnegative, let x be an equilibrium whose
weights have nonpositive sum and whose potential is not positive. Among the points that are
not sites and have the ratio of x, the potential is least at x. -/
theorem ratio_min (pos : ∀ j, j ≠ k → j ≠ l → 0 ≤ q j) (hx : x ∈ light p q)
    (low : potential q p x ≤ 0) (hy : ∀ j, y ≠ p j) (same : ratio p k l y = ratio p k l x) :
    potential q p x ≤ potential q p y := by
  have away := (mem_iff.mp hx.1).1
  refine scaled_min (S := {k, l}) (fun j hj => ?_) hx low hy
    (div_pos (dist_pos.mpr (hy k)) (dist_pos.mpr (away k))) (common away hy same)
  rw [mem_insert,mem_singleton,not_or] at hj
  exact pos j hj.1 hj.2

/-- With every charge but those of sites k and l positive, let x be an equilibrium whose
weights have nonpositive sum and whose potential is negative. A point that is not a site,
with the ratio and the potential of x, is at the distance of x from every site. -/
theorem ratio_eq (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (hx : x ∈ light p q)
    (low : potential q p x < 0) (hy : ∀ j, y ≠ p j) (same : ratio p k l y = ratio p k l x)
    (eq : potential q p y = potential q p x) (j : Fin n) : dist y (p j) = dist x (p j) := by
  have away := (mem_iff.mp hx.1).1
  have out (i : Fin n) (hi : i ∉ ({k, l} : Finset (Fin n))) : 0 < q i := by
    rw [mem_insert,mem_singleton,not_or] at hi
    exact pos i hi.1 hi.2
  have one := scaled_one (fun i hi => (out i hi).le) hx low hy
    (div_pos (dist_pos.mpr (hy k)) (dist_pos.mpr (away k))) (common away hy same) eq
  refine marked_eq out hx hy (fun i hi => ?_) eq j
  rw [common away hy same i hi,one,one_mul]

/-- With the charges of sites k and l negative, at distinct points, and every other charge
positive, take positive numbers ρ and ρ' and a negative number c. The points that are not
sites, with a ratio from ρ to ρ' and a potential at most c, lie in a compact set of points
that are not sites and have a ratio from ρ to ρ'. -/
theorem ratio_pen (kl : p k ≠ p l) (hk : q k < 0) (hl : q l < 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) {ρ ρ' c : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hc : c < 0) : ∃ K : Set Space, IsCompact K ∧
      (∀ z ∈ K, (∀ j, z ≠ p j) ∧ ρ ≤ ratio p k l z ∧ ratio p k l z ≤ ρ') ∧
      ∀ z, (∀ j, z ≠ p j) → ρ ≤ ratio p k l z → ratio p k l z ≤ ρ' → potential q p z ≤ c →
        z ∈ K := by
  have ne : k ≠ l := fun e => kl (e ▸ rfl)
  have D := dist_pos.mpr kl
  obtain ⟨dk,hdk,defk⟩ : ∃ d, 0 < d ∧ d = ρ * dist (p k) (p l) / (1 + ρ) :=
    ⟨_,by positivity,rfl⟩
  obtain ⟨dl,hdl,defl⟩ : ∃ d, 0 < d ∧ d = dist (p k) (p l) / (1 + ρ') :=
    ⟨_,by positivity,rfl⟩
  obtain ⟨L,hL,defL⟩ : ∃ L, 0 < L ∧ L = |c - q l / dl - q k / dk| + 1 :=
    ⟨_,by positivity,rfl⟩
  refine ⟨{z | ρ * dist z (p l) ≤ dist z (p k) ∧ dist z (p k) ≤ ρ' * dist z (p l) ∧
    dist z (p k) ≤ (q k + ρ' * q l) / c ∧ ∀ j, q j ≤ L * dist z (p j)},?_,?_,?_⟩
  · refine (isCompact_closedBall (p k) ((q k + ρ' * q l) / c)).of_isClosed_subset ?_
      fun z hz => hz.2.2.1
    simp only [Set.setOf_and,Set.setOf_forall]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter
        ((isClosed_le (by fun_prop) (by fun_prop)).inter
          (isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop))))
  · intro z hz
    have site (j : Fin n) : z ≠ p j := fun e => by
      by_cases jk : j = k
      · have h := hz.1
        rw [e,jk,dist_self] at h
        exact h.not_gt (mul_pos hρ D)
      by_cases jl : j = l
      · have h := hz.2.1
        rw [e,jl,dist_self,mul_zero,dist_comm] at h
        exact h.not_gt D
      · have h := hz.2.2.2 j
        rw [e,dist_self,mul_zero] at h
        exact h.not_gt (pos j jk jl)
    have rl := dist_pos.mpr (site l)
    exact ⟨site,(le_div_iff₀ rl).mpr hz.1,(div_le_iff₀ rl).mpr hz.2.1⟩
  · intro z site lo hi top
    have rk := dist_pos.mpr (site k)
    have rl := dist_pos.mpr (site l)
    have lo' : ρ * dist z (p l) ≤ dist z (p k) := (le_div_iff₀ rl).mp lo
    have hi' : dist z (p k) ≤ ρ' * dist z (p l) := (div_le_iff₀ rl).mp hi
    have tri : dist (p k) (p l) ≤ dist z (p k) + dist z (p l) := by
      have h := dist_triangle (p k) z (p l)
      rwa [dist_comm (p k) z] at h
    have fk : dk ≤ dist z (p k) := by
      rw [defk,div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left tri hρ.le]
    have fl : dl ≤ dist z (p l) := by
      rw [defl,div_le_iff₀ (by positivity)]
      nlinarith
    have split : potential q p z = ∑ j ∈ (univ.erase k).erase l, q j / dist z (p j) +
        q l / dist z (p l) + q k / dist z (p k) := by
      have e₁ : ∑ j ∈ (univ.erase k).erase l, q j / dist z (p j) + q l / dist z (p l) =
          ∑ j ∈ univ.erase k, q j / dist z (p j) :=
        sum_erase_add _ _ (mem_erase.mpr ⟨ne.symm,mem_univ l⟩)
      have e₂ : ∑ j ∈ univ.erase k, q j / dist z (p j) + q k / dist z (p k) =
          ∑ j, q j / dist z (p j) := sum_erase_add _ _ (mem_univ k)
      have pot : potential q p z = ∑ j, q j / dist z (p j) := rfl
      rw [pot]
      linarith
    have rest (j : Fin n) (hj : j ∈ (univ.erase k).erase l) : 0 ≤ q j / dist z (p j) :=
      div_nonneg (pos j (ne_of_mem_erase (mem_of_mem_erase hj)) (ne_of_mem_erase hj)).le
        dist_nonneg
    refine ⟨lo',hi',?_,fun j => ?_⟩
    · have tail : ρ' * q l / dist z (p k) ≤ q l / dist z (p l) := by
        rw [div_le_div_iff₀ rk rl]
        nlinarith [mul_le_mul_of_nonpos_left hi' hl.le]
      have under : (q k + ρ' * q l) / dist z (p k) ≤ c := by
        have s := sum_nonneg rest
        rw [add_div]
        linarith
      rw [div_le_iff₀ rk] at under
      exact (le_div_iff_of_neg hc).mpr (by linarith)
    · by_cases jk : j = k
      · rw [jk]
        exact hk.le.trans (mul_nonneg hL.le dist_nonneg)
      by_cases jl : j = l
      · rw [jl]
        exact hl.le.trans (mul_nonneg hL.le dist_nonneg)
      have one := single_le_sum (f := fun i => q i / dist z (p i)) rest
        (mem_erase.mpr ⟨jl,mem_erase.mpr ⟨jk,mem_univ j⟩⟩)
      have ck : q k / dk ≤ q k / dist z (p k) := by
        rw [div_le_div_iff₀ hdk rk]
        exact mul_le_mul_of_nonpos_left fk hk.le
      have cl : q l / dl ≤ q l / dist z (p l) := by
        rw [div_le_div_iff₀ hdl rl]
        exact mul_le_mul_of_nonpos_left fl hl.le
      rw [← div_le_iff₀ (dist_pos.mpr (site j)),defL]
      linarith [le_abs_self (c - q l / dl - q k / dk)]

/-- The squared distance to a site along a line. -/
private theorem along (j : Fin n) (t : ℝ) (a : Space) :
    dist (x + t • a) (p j) ^ 2 =
      dist x (p j) ^ 2 + 2 * t * ⟪x - p j, a⟫ + t ^ 2 * ‖a‖ ^ 2 := by
  rw [dist_eq_norm,dist_eq_norm,add_sub_right_comm,norm_add_sq_real,real_inner_smul_right,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

/-- Ratios compared through squared distances. -/
private theorem ratio_lt (hx : ∀ j, x ≠ p j) (hy : ∀ j, y ≠ p j) :
    ratio p k l x < ratio p k l y ↔
      dist y (p l) ^ 2 * dist x (p k) ^ 2 < dist y (p k) ^ 2 * dist x (p l) ^ 2 := by
  have rk := dist_pos.mpr (hx k)
  have rl := dist_pos.mpr (hx l)
  have sk := dist_pos.mpr (hy k)
  have sl := dist_pos.mpr (hy l)
  rw [ratio,ratio,div_lt_div_iff₀ rl sl]
  constructor
  · intro h
    have sq := mul_lt_mul'' h h (mul_pos rk sl).le (mul_pos rk sl).le
    nlinarith
  · intro h
    by_contra le
    have le := not_lt.mp le
    have sq := mul_le_mul le le (mul_pos sk rl).le (mul_pos rk sl).le
    nlinarith

/-- With every charge but those of sites k and l positive, let x be an equilibrium of
negative potential whose weights have negative sum, or zero sum with x not coplanar with
the sites, and ρ a number other than the ratio of x. Some point that is not a site has
smaller potential than x and a ratio strictly between that of x and ρ. -/
theorem ratio_nudge (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (hx : x ∈ light p q)
    (low : potential q p x < 0)
    (off : ∑ j, weight p q x j < 0 ∨ ¬Coplanar ℝ (insert x (Set.range p))) {ρ : ℝ}
    (ne : ρ ≠ ratio p k l x) :
    ∃ y, (∀ j, y ≠ p j) ∧ potential q p y < potential q p x ∧
      ratio p k l y ∈ Set.uIoo (ratio p k l x) ρ := by
  have away := (mem_iff.mp hx.1).1
  obtain ⟨a₀,cross,dn⟩ := low_down pos hx low off (k := k) (l := l)
  obtain ⟨σ,defσ⟩ : ∃ σ, σ = (ρ - ratio p k l x) * ⟪normal p k l x, a₀⟫ := ⟨_,rfl⟩
  have σne : σ ≠ 0 := by
    rw [defσ]
    exact mul_ne_zero (sub_ne_zero.mpr ne) cross
  have neg : iteratedFDeriv ℝ 2 (potential q p) x ![σ • a₀, σ • a₀] < 0 := by
    rw [hessian_apply away,neg_lt_zero] at dn ⊢
    rw [map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc]
    exact mul_pos (mul_self_pos.mpr σne) dn
  have crit : fderiv ℝ (potential q p) x = 0 := by
    rw [fderiv_kelvin_potential away,(mem_iff.mp hx.1).2,map_zero,neg_zero]
  have dom : {z | (∀ j, z ≠ p j) ∧ 0 < (ratio p k l z - ρ) * (ratio p k l x - ρ)} ∈ 𝓝 x := by
    have cont : ContinuousAt (fun z => (ratio p k l z - ρ) * (ratio p k l x - ρ)) x :=
      ((ratio_cont away).sub continuousAt_const).mul continuousAt_const
    filter_upwards [eventually_all.mpr fun j => eventually_ne_nhds (away j),
      cont.eventually (lt_mem_nhds (mul_self_pos.mpr (sub_ne_zero.mpr ne.symm)))] with z hz hs
    exact ⟨hz,hs⟩
  obtain ⟨r,hr,h⟩ := descent dom (smooth away) crit neg
  obtain ⟨A,defA⟩ : ∃ A, A = ⟪normal p k l x, σ • a₀⟫ := ⟨_,rfl⟩
  have Apos : 0 < (ρ - ratio p k l x) * A := by
    have e : (ρ - ratio p k l x) * A = σ ^ 2 := by
      rw [defA,real_inner_smul_right,defσ]
      ring
    rw [e]
    exact lt_of_le_of_ne (sq_nonneg σ) (pow_ne_zero 2 σne).symm
  have Ane : A ≠ 0 := fun z => by
    rw [z,mul_zero] at Apos
    exact lt_irrefl _ Apos
  obtain ⟨e,defe⟩ : ∃ e, e = ‖σ • a₀‖ ^ 2 * (dist x (p l) ^ 2 - dist x (p k) ^ 2) := ⟨_,rfl⟩
  have step : 0 < |A| / (|e| + 1) := div_pos (abs_pos.mpr Ane) (by positivity)
  obtain ⟨t,ht,small⟩ : ∃ t ∈ Set.Ioc 0 r, t * |e| < |A| := by
    refine ⟨min r (|A| / (|e| + 1)),⟨lt_min hr step,min_le_left _ _⟩,?_⟩
    have le : min r (|A| / (|e| + 1)) ≤ |A| / (|e| + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at le
    nlinarith [lt_min hr step,abs_nonneg e]
  obtain ⟨⟨site,same⟩,below⟩ := h t ht
  refine ⟨_,site,below,?_⟩
  have G : dist (x + t • σ • a₀) (p k) ^ 2 * dist x (p l) ^ 2 -
      dist (x + t • σ • a₀) (p l) ^ 2 * dist x (p k) ^ 2 = t * (2 * A + t * e) := by
    have nA : A = dist x (p l) ^ 2 * ⟪x - p k, σ • a₀⟫ -
        dist x (p k) ^ 2 * ⟪x - p l, σ • a₀⟫ := by
      rw [defA,normal,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
    rw [along,along,nA,defe]
    ring
  have te : |t * e| < |A| := by
    rw [abs_mul,abs_of_pos ht.1]
    exact small
  rcases lt_or_gt_of_ne ne with lt | gt
  · rw [Set.uIoo_of_gt lt]
    have An : A < 0 := neg_of_mul_pos_right Apos (sub_nonpos.mpr lt.le)
    have Gneg : t * (2 * A + t * e) < 0 := by
      have bound := abs_lt.mp te
      rw [abs_of_neg An] at bound
      exact mul_neg_of_pos_of_neg ht.1 (by linarith [bound.2])
    refine ⟨?_,(ratio_lt site away).mpr (by linarith)⟩
    by_contra le
    exact same.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp le))
      (sub_nonneg.mpr lt.le))
  · rw [Set.uIoo_of_lt gt]
    have Ap : 0 < A := (pos_iff_pos_of_mul_pos Apos).mp (sub_pos.mpr gt)
    have Gpos : 0 < t * (2 * A + t * e) := by
      have bound := abs_lt.mp te
      rw [abs_of_pos Ap] at bound
      exact mul_pos ht.1 (by linarith [bound.1])
    refine ⟨(ratio_lt away site).mpr (by linarith),?_⟩
    by_contra le
    exact same.not_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (not_lt.mp le))
      (sub_nonpos.mpr gt.le))

/-- With two negative charges at distinct sites k and l and every other charge positive, no
two equilibria of negative potential, each with weights of negative sum or of zero sum and
not coplanar with the sites, have different ratios. -/
private theorem ratio_shell (kl : p k ≠ p l) (hk : q k < 0) (hl : q l < 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (hx : x ∈ light p q) (hx' : x' ∈ light p q)
    (low : potential q p x < 0) (low' : potential q p x' < 0)
    (off : ∑ j, weight p q x j < 0 ∨ ¬Coplanar ℝ (insert x (Set.range p)))
    (off' : ∑ j, weight p q x' j < 0 ∨ ¬Coplanar ℝ (insert x' (Set.range p)))
    (lt : ratio p k l x < ratio p k l x') : False := by
  have away := (mem_iff.mp hx.1).1
  have away' := (mem_iff.mp hx'.1).1
  have weak (j : Fin n) (jk : j ≠ k) (jl : j ≠ l) : 0 ≤ q j := (pos j jk jl).le
  obtain ⟨y,hy,lowy,mid⟩ := ratio_nudge pos hx low off lt.ne'
  obtain ⟨y',hy',lowy',mid'⟩ := ratio_nudge pos hx' low' off' lt.ne
  rw [Set.uIoo_of_lt lt] at mid
  rw [Set.uIoo_of_gt lt] at mid'
  obtain ⟨K,compact,inside,mem⟩ := ratio_pen kl hk hl pos (ratio_pos away (k := k) (l := l))
    (ratio_pos away' (k := k) (l := l)) (max_lt low low')
  obtain ⟨w,hw,lw,lw'⟩ : ∃ w ∈ K, potential q p w < potential q p x ∧
      potential q p w < potential q p x' := by
    rcases le_total (potential q p y) (potential q p y') with h | h
    · exact ⟨y,mem y hy mid.1.le mid.2.le (lowy.le.trans (le_max_left _ _)),lowy,
        h.trans_lt lowy'⟩
    · exact ⟨y',mem y' hy' mid'.1.le mid'.2.le (lowy'.le.trans (le_max_right _ _)),
        h.trans_lt lowy,lowy'⟩
  obtain ⟨z,hz,le⟩ := min_frontier compact (fun z hz => (inside z hz).1) hw
  obtain ⟨site,ge,le'⟩ := inside z (compact.isClosed.frontier_subset hz)
  have lo : ratio p k l x < ratio p k l z := lt_of_le_of_ne ge fun e =>
    (le.trans_lt lw).not_ge (ratio_min weak hx low.le site e.symm)
  have hi : ratio p k l z < ratio p k l x' := lt_of_le_of_ne le' fun e =>
    (le.trans_lt lw').not_ge (ratio_min weak hx' low'.le site e)
  refine hz.2 (mem_interior_iff_mem_nhds.mpr ?_)
  filter_upwards [eventually_all.mpr fun j => eventually_ne_nhds (site j),
    (ratio_cont site).eventually (lt_mem_nhds lo),
    (ratio_cont site).eventually (gt_mem_nhds hi),
    (smooth site).continuousAt.eventually (gt_mem_nhds (le.trans_lt lw))] with u hu ulo uhi
    below
  exact mem u hu ulo.le uhi.le (below.le.trans (le_max_left _ _))

/-- With two negative charges at distinct sites and every other charge positive, two
equilibria of negative potential, each with weights of negative sum or of zero sum and not
coplanar with the sites, are at one distance from each site. -/
theorem low_dist (kl : p k ≠ p l) (hk : q k < 0) (hl : q l < 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (hx : x ∈ light p q) (hx' : x' ∈ light p q)
    (low : potential q p x < 0) (low' : potential q p x' < 0)
    (off : ∑ j, weight p q x j < 0 ∨ ¬Coplanar ℝ (insert x (Set.range p)))
    (off' : ∑ j, weight p q x' j < 0 ∨ ¬Coplanar ℝ (insert x' (Set.range p))) (j : Fin n) :
    dist x (p j) = dist x' (p j) := by
  have away := (mem_iff.mp hx.1).1
  have away' := (mem_iff.mp hx'.1).1
  have weak (j : Fin n) (jk : j ≠ k) (jl : j ≠ l) : 0 ≤ q j := (pos j jk jl).le
  have same : ratio p k l x' = ratio p k l x := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ratio_shell kl hk hl pos hx' hx low' low off' off lt
    · exact ratio_shell kl hk hl pos hx hx' low low' off off' gt
  have eq : potential q p x' = potential q p x :=
    le_antisymm (ratio_min weak hx' low'.le away same.symm) (ratio_min weak hx low.le away' same)
  exact (ratio_eq pos hx low away' same eq j).symm

/-- With two negative charges at distinct sites and every other charge positive, at sites
that are not coplanar, at most one equilibrium has weights of nonpositive sum and negative
potential. -/
theorem low_space (space : ¬Coplanar ℝ (Set.range p)) (kl : p k ≠ p l) (hk : q k < 0)
    (hl : q l < 0) (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) :
    {x ∈ light p q | potential q p x < 0}.Subsingleton := fun _ hx _ hx' =>
  Lone.eq_of_dist space (low_dist kl hk hl pos hx.1 hx'.1 hx.2 hx'.2
    (Or.inr fun h => space (h.subset (Set.subset_insert _ _)))
    (Or.inr fun h => space (h.subset (Set.subset_insert _ _))))

/-- With two negative charges at distinct sites and every other charge positive, at sites
of a plane that are not on one line, each side of the plane holds at most one equilibrium
of negative potential. -/
theorem low_side (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (kl : p k ≠ p l) (hk : q k < 0) (hl : q l < 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (s : ℝ) :
    {x ∈ side p q v b s | potential q p x < 0}.Subsingleton := fun _ hx _ hx' =>
  Offplane.eq_of_dist hv level line (same_side hx.1 hx'.1)
    (low_dist kl hk hl pos (side_light level hx.1) (side_light level hx'.1) hx.2 hx'.2
      (Or.inr (off_plane hv level line (side_off hx.1)))
      (Or.inr (off_plane hv level line (side_off hx'.1))))


/-- With two negative charges at distinct sites k and l and every other charge positive, let
the displacements of every other site from sites k and l have negative inner product. At
sites of a plane that are not on one line, each side of the plane then holds at most one
equilibrium. -/
theorem inside_side (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (kl : p k ≠ p l) (hk : q k < 0) (hl : q l < 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j)
    (ball : ∀ j, j ≠ k → j ≠ l → ⟪p j - p k, p j - p l⟫ < 0) (s : ℝ) :
    (side p q v b s).Subsingleton := fun _ hx _ hx' =>
  low_side hv level line kl hk hl pos s
    ⟨hx,inside_neg hk hl pos ball hx.1
      (le_antisymm (side_light level hx).2 (side_heavy level hx).2)⟩
    ⟨hx',inside_neg hk hl pos ball hx'.1
      (le_antisymm (side_light level hx').2 (side_heavy level hx').2)⟩

/-- With two negative charges at sites k and l and every other charge positive, let the
displacements of every other site from sites k and l have negative inner product. An
equilibrium off a plane through all the sites is then nondegenerate, unless the sites are
on one line. -/
theorem inside_regular (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (hk : q k < 0) (hl : q l < 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j)
    (ball : ∀ j, j ≠ k → j ≠ l → ⟪p j - p k, p j - p l⟫ < 0) {s : ℝ}
    (hx : x ∈ side p q v b s) : HasNondegenerateHessianAt (potential q p) x :=
  low_regular pos (side_light level hx)
    (inside_neg hk hl pos ball hx.1
      (le_antisymm (side_light level hx).2 (side_heavy level hx).2))
    (Or.inr (off_plane hv level line (side_off hx)))

/-- Two negative charges at distinct sites k and l and positive charges otherwise, at
coplanar sites that are not on one line, with the displacements of every other site from
sites k and l of negative inner product, have at most two equilibria that are not coplanar
with the sites. -/
theorem inside_outside (plane : Coplanar ℝ (Set.range p)) (line : ¬Collinear ℝ (Set.range p))
    (kl : p k ≠ p l) (hk : q k < 0) (hl : q l < 0) (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j)
    (ball : ∀ j, j ≠ k → j ≠ l → ⟪p j - p k, p j - p l⟫ < 0) : (outside p q).encard ≤ 2 := by
  obtain ⟨v,hv,b,level⟩ := Planar.normal plane
  have sites : ∀ j, ⟪v, p j⟫ = b := fun j => level _ (Set.mem_range_self j)
  have h := outside_le hv sites fun s =>
    Set.encard_le_one_iff_subsingleton.mpr (inside_side hv sites line kl hk hl pos ball s)
  rwa [mul_one] at h

end
end Max.Hypotheses.PolyMax.Offplane.Twin.Count
