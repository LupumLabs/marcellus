import Max.Hypotheses.PolyMax.Lone.Positive

/-! # The potential outside a sphere about the marked site

Every charge is positive except possibly the one at a marked site. Let v
be a lower bound for the potential at the points of a sphere about that
site that are not sites. At the points on or outside the sphere that are
not sites, the potential is at least the smaller of v and zero
(`Lone.outer`). The proof is the minimum principle `Lone.min_frontier` on
a large closed shell, with `Lone.core` for the outer sphere.

At an equilibrium whose weights have nonpositive sum the potential is
least on the sphere through it about the marked site (`Lone.sphere_min`)
and drops along the displacement from that site (`Lone.nudge`). With the
sites not on one line, `Lone.outer` makes the potential positive there
(`Lone.light_pos`). Lowering the charge of the marked site by c subtracts
c over the distance to that site (`Lone.potential_update`), and charges
of negative sum have negative potential at some point at any prescribed
distance or more (`Lone.far_neg`). So a positive lower bound v for the
potential at the points of a sphere of radius r about the marked site
that are not sites has v r at most the sum of the charges
(`Lone.floor_le`). Hence the potential at such an equilibrium times its
distance from the marked site is at most the sum of the charges
(`Lone.light_le`). If the charges have nonpositive sum there is no such
equilibrium (`Lone.light_empty`).

`Lone.heavy_neg`, `Lone.heavy_ge` and `Lone.heavy_empty` are the
statements for every charge but one negative and the equilibria whose
weights have nonnegative sum: the potential is negative, times the
distance it is at least the sum of the charges, and there is none if the
charges have nonnegative sum.
-/

namespace Max.Hypotheses.PolyMax.Lone

open Electrostatics Finset Challenge Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y : Space} {k : Fin n}

/-- With every charge but that of site k positive, the potential is at least the term of
site k. -/
theorem core (pos : ∀ j, j ≠ k → 0 < q j) (y : Space) :
    q k / dist y (p k) ≤ potential q p y := by
  have rest : 0 ≤ ∑ i ∈ univ.erase k, q i / dist y (p i) :=
    sum_nonneg fun i hi => div_nonneg (pos i (ne_of_mem_erase hi)).le dist_nonneg
  have split : ∑ i ∈ univ.erase k, q i / dist y (p i) + q k / dist y (p k) =
      potential q p y := sum_erase_add univ _ (mem_univ k)
  linarith

/-- Minimum principle outside a sphere. With every charge but that of site k positive, let
the potential be at least v at the points of a sphere about site k that are not sites. At
a point outside the sphere that is not a site the potential is at least the smaller of v
and zero. -/
theorem outer (pos : ∀ j, j ≠ k → 0 < q j) {r v : ℝ} (hr : 0 < r)
    (floor : ∀ z, (∀ j, z ≠ p j) → dist z (p k) = r → v ≤ potential q p z)
    (hy : ∀ j, y ≠ p j) (far : r ≤ dist y (p k)) : min v 0 ≤ potential q p y := by
  rcases le_or_gt 0 (q k) with hk | neg
  · exact (min_le_right _ _).trans ((div_nonneg hk dist_nonneg).trans (core pos y))
  by_contra low
  obtain ⟨lv,l0⟩ := lt_min_iff.mp (not_le.mp low)
  set c := potential q p y with hc
  let R := max (dist y (p k)) (q k / c) + 1
  have hR : 0 < R := by positivity
  obtain ⟨K,compact,inside,mem⟩ := pen neg pos hr R 0
  have yK : y ∈ K := mem y hy far ((le_max_left _ _).trans (lt_add_one _).le) l0.le
  obtain ⟨z,hz,le⟩ := min_frontier compact (fun z hz => (inside z hz).1) yK
  obtain ⟨site,ge,le'⟩ := inside z (compact.isClosed.frontier_subset hz)
  have lo : r < dist z (p k) := lt_of_le_of_ne ge fun e => (le.trans_lt lv).not_ge
    (floor z site e.symm)
  have hi : dist z (p k) < R := lt_of_le_of_ne le' fun e => by
    have edge := core pos z (p := p)
    rw [e] at edge
    have big : q k / c < R := (le_max_right _ _).trans_lt (lt_add_one _)
    rw [div_lt_iff_of_neg l0] at big
    have : c < q k / R := by rwa [lt_div_iff₀ hR,mul_comm]
    linarith
  refine hz.2 (mem_interior_iff_mem_nhds.mpr ?_)
  have cont : Continuous fun u : Space => dist u (p k) := by fun_prop
  filter_upwards [eventually_all.mpr fun j => eventually_ne_nhds (site j),
    cont.continuousAt.eventually (lt_mem_nhds lo),
    cont.continuousAt.eventually (gt_mem_nhds hi),
    (smooth site).continuousAt.eventually (gt_mem_nhds (le.trans_lt l0))] with u hu ulo uhi
    below
  exact mem u hu ulo.le uhi.le below.le

/-- With every charge but that of site k positive, at sites not on one line, the potential
is positive at an equilibrium whose weights have nonpositive sum. -/
theorem light_pos (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ j, j ≠ k → 0 < q j)
    (hx : x ∈ light p q) : 0 < potential q p x := by
  by_contra le
  have dk := dist_pos.mpr ((mem_iff.mp hx.1).1 k)
  obtain ⟨y,hy,low,mid⟩ := nudge line pos hx (ρ := dist x (p k) + 1) (by positivity)
    (lt_add_one _).ne'
  rw [Set.uIoo_of_lt (lt_add_one _)] at mid
  have h := outer pos dk (fun z hz e => sphere_min pos hx hz e) hy mid.1.le
  rw [min_eq_left (not_lt.mp le)] at h
  exact h.not_gt low

/-- Lowering the charge of site k by c subtracts c over the distance to site k from the
potential. -/
theorem potential_update (q : Fin n → ℝ) (p : Fin n → Space) (k : Fin n) (c : ℝ)
    (y : Space) : potential (Function.update q k (q k - c)) p y =
      potential q p y - c / dist y (p k) := by
  have old : ∑ i ∈ univ.erase k, q i / dist y (p i) + q k / dist y (p k) =
      potential q p y := sum_erase_add univ _ (mem_univ k)
  have new : ∑ i ∈ univ.erase k, Function.update q k (q k - c) i / dist y (p i) +
      Function.update q k (q k - c) k / dist y (p k) =
      potential (Function.update q k (q k - c)) p y := sum_erase_add univ _ (mem_univ k)
  have same : ∑ i ∈ univ.erase k, Function.update q k (q k - c) i / dist y (p i) =
      ∑ i ∈ univ.erase k, q i / dist y (p i) :=
    sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [same,Function.update_self,sub_div] at new
  linarith

/-- A quotient by a positive number within D of t exceeds the quotient by t by at most
the size of the numerator times D over t (t - D). -/
private theorem term {c d t D : ℝ} (w : 0 < t - D) (D0 : 0 ≤ D) (near : |d - t| ≤ D) :
    c / d ≤ c / t + |c| * D / (t * (t - D)) := by
  have lower : t - D ≤ d := by linarith [(abs_le.mp near).1]
  have d0 : 0 < d := by linarith
  have t0 : 0 < t := by linarith
  have split : c / d - c / t = c * (t - d) / (d * t) := by
    field_simp
  have bound : c * (t - d) / (d * t) ≤ |c| * D / (t * (t - D)) := by
    calc c * (t - d) / (d * t)
        ≤ |c * (t - d)| / (d * t) :=
          div_le_div_of_nonneg_right (le_abs_self _) (mul_pos d0 t0).le
      _ = |c| * |d - t| / (d * t) := by rw [abs_mul,abs_sub_comm]
      _ ≤ |c| * D / (d * t) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left near (abs_nonneg _))
            (mul_pos d0 t0).le
      _ ≤ |c| * D / (t * (t - D)) :=
          div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) D0) (mul_pos t0 w)
            (by rw [mul_comm d t]; exact mul_le_mul_of_nonneg_left lower t0.le)
  linarith

/-- Charges of negative sum have negative potential at some point that is not a site, at
any prescribed distance or more from a given point. -/
theorem far_neg (total : ∑ j, q j < 0) (a : Space) (R : ℝ) :
    ∃ y, (∀ j, y ≠ p j) ∧ R ≤ dist y a ∧ potential q p y < 0 := by
  obtain ⟨Q,hQ⟩ : ∃ Q, ∑ j, q j = Q := ⟨_,rfl⟩
  obtain ⟨S,hS⟩ : ∃ S, ∑ j, |q j| = S := ⟨_,rfl⟩
  obtain ⟨D,hD⟩ : ∃ D, ∑ j, dist (p j) a = D := ⟨_,rfl⟩
  have S0 : 0 ≤ S := hS ▸ sum_nonneg fun j _ => abs_nonneg _
  have D0 : 0 ≤ D := hD ▸ sum_nonneg fun j _ => dist_nonneg
  rw [hQ] at total
  have nQ : 0 < -Q := neg_pos.mpr total
  obtain ⟨t,tR,w,gain⟩ : ∃ t, R ≤ t ∧ 0 < t - D ∧ S * D < -Q * (t - D) := by
    have u0 : 0 ≤ S * D / -Q := div_nonneg (mul_nonneg S0 D0) nQ.le
    have e : -Q * (S * D / -Q) = S * D := by rw [← mul_div_assoc,mul_div_cancel_left₀ _ nQ.ne']
    have m : 0 ≤ -Q * max R 0 := mul_nonneg nQ.le (le_max_right R 0)
    have r : -Q * (max R 0 + D + (S * D / -Q + 1) - D) =
        -Q * max R 0 + -Q * (S * D / -Q) + -Q := by ring
    exact ⟨max R 0 + D + (S * D / -Q + 1),by linarith [le_max_left R 0],
      by linarith [le_max_right R 0],by linarith⟩
  have t0 : 0 < t := by linarith
  obtain ⟨e,he⟩ : ∃ e : Space, ‖e‖ = 1 := ⟨EuclideanSpace.single 0 1,by simp⟩
  have ya : dist (a + t • e) a = t := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_of_nonneg t0.le]
  have near (j : Fin n) : |dist (a + t • e) (p j) - t| ≤ D := by
    have h := abs_dist_sub_le (p j) a (a + t • e)
    rw [dist_comm (p j),dist_comm a,ya] at h
    exact h.trans (hD ▸ single_le_sum (f := fun i => dist (p i) a) (fun i _ => dist_nonneg)
      (mem_univ j))
  have dpos (j : Fin n) : 0 < dist (a + t • e) (p j) := by linarith [(abs_le.mp (near j)).1]
  refine ⟨a + t • e,fun j => dist_pos.mp (dpos j),tR.trans ya.ge,?_⟩
  have sum : potential q p (a + t • e) ≤ Q / t + S * D / (t * (t - D)) := by
    calc potential q p (a + t • e) = ∑ j, q j / dist (a + t • e) (p j) := rfl
      _ ≤ ∑ j, (q j / t + |q j| * D / (t * (t - D))) :=
          sum_le_sum fun j _ => term w D0 (near j)
      _ = Q / t + S * D / (t * (t - D)) := by
          rw [sum_add_distrib,← sum_div,← sum_div,← sum_mul,hQ,hS]
  have join : Q / t + S * D / (t * (t - D)) = (Q * (t - D) + S * D) / (t * (t - D)) := by
    rw [div_add_div _ _ t0.ne' (mul_pos t0 w).ne',div_eq_div_iff
      (mul_pos t0 (mul_pos t0 w)).ne' (mul_pos t0 w).ne']
    ring
  rw [join] at sum
  have num : Q * (t - D) + S * D < 0 := by linarith [neg_mul Q (t - D)]
  exact sum.trans_lt (div_neg_of_neg_of_pos num (mul_pos t0 w))

/-- With every charge but that of site k positive, let the potential be at least a positive
number v at the points of a sphere of radius r about site k that are not sites. Then v
times r is at most the sum of the charges. -/
theorem floor_le (pos : ∀ j, j ≠ k → 0 < q j) {r v : ℝ} (hr : 0 < r) (hv : 0 < v)
    (floor : ∀ z, (∀ j, z ≠ p j) → dist z (p k) = r → v ≤ potential q p z) :
    v * r ≤ ∑ j, q j := by
  by_contra gt
  rw [not_le] at gt
  obtain ⟨c,lo,hi⟩ := exists_between (max_lt gt (mul_pos hv hr))
  obtain ⟨cQ,c0⟩ := max_lt_iff.mp lo
  have pos' : ∀ j, j ≠ k → 0 < Function.update q k (q k - c) j := fun j ne => by
    rw [Function.update_of_ne ne]
    exact pos j ne
  have total : ∑ j, Function.update q k (q k - c) j < 0 := by
    have h := sum_update_of_mem (mem_univ k) q (q k - c)
    have split := sum_erase_add univ q (mem_univ k)
    rw [← sdiff_singleton_eq_erase] at split
    linarith
  obtain ⟨y,hy,far,low⟩ := far_neg (p := p) total (p k) r
  have floor' : ∀ z, (∀ j, z ≠ p j) → dist z (p k) = r →
      (v * r - c) / r ≤ potential (Function.update q k (q k - c)) p z := fun z hz e => by
    rw [potential_update,e,sub_div,mul_div_cancel_right₀ _ hr.ne']
    linarith [floor z hz e]
  have h := outer pos' hr floor' hy far
  rw [min_eq_right (div_nonneg (sub_nonneg.mpr hi.le) hr.le)] at h
  exact h.not_gt low

/-- With every charge but that of site k positive, at sites not on one line, the potential
at an equilibrium whose weights have nonpositive sum, times its distance from site k, is
at most the sum of the charges. -/
theorem light_le (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ j, j ≠ k → 0 < q j)
    (hx : x ∈ light p q) : potential q p x * dist x (p k) ≤ ∑ j, q j :=
  floor_le pos (dist_pos.mpr ((mem_iff.mp hx.1).1 k)) (light_pos line pos hx)
    fun _ hz e => sphere_min pos hx hz e

/-- With every charge but one positive and the charges of nonpositive sum, at sites not on
one line, no equilibrium has weights of nonpositive sum. -/
theorem light_empty (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ j, j ≠ k → 0 < q j)
    (total : ∑ j, q j ≤ 0) : light p q = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have dk := dist_pos.mpr ((mem_iff.mp hx.1).1 k)
  have h := (light_le line pos hx).trans total
  exact (mul_pos (light_pos line pos hx) dk).not_ge h

/-- With every charge but that of site k negative, at sites not on one line, the potential
is negative at an equilibrium whose weights have nonnegative sum. -/
theorem heavy_neg (line : ¬Collinear ℝ (Set.range p)) (neg : ∀ j, j ≠ k → q j < 0)
    (hx : x ∈ heavy p q) : potential q p x < 0 := by
  rw [← light_neg] at hx
  have h := light_pos line (q := -q) (fun j jk => neg_pos.mpr (neg j jk)) hx
  rw [potential_neg] at h
  exact neg_pos.mp h

/-- With every charge but that of site k negative, at sites not on one line, the potential
at an equilibrium whose weights have nonnegative sum, times its distance from site k, is
at least the sum of the charges. -/
theorem heavy_ge (line : ¬Collinear ℝ (Set.range p)) (neg : ∀ j, j ≠ k → q j < 0)
    (hx : x ∈ heavy p q) : ∑ j, q j ≤ potential q p x * dist x (p k) := by
  rw [← light_neg] at hx
  have h := light_le line (q := -q) (fun j jk => neg_pos.mpr (neg j jk)) hx
  rw [potential_neg,Pi.neg_apply,neg_mul] at h
  simp only [Pi.neg_apply,sum_neg_distrib] at h
  exact neg_le_neg_iff.mp h

/-- With every charge but one negative and the charges of nonnegative sum, at sites not on
one line, no equilibrium has weights of nonnegative sum. -/
theorem heavy_empty (line : ¬Collinear ℝ (Set.range p)) (neg : ∀ j, j ≠ k → q j < 0)
    (total : 0 ≤ ∑ j, q j) : heavy p q = ∅ := by
  rw [← light_neg]
  exact light_empty line (q := -q) (fun j jk => neg_pos.mpr (neg j jk))
    (by simpa using total)

end

end Max.Hypotheses.PolyMax.Lone
