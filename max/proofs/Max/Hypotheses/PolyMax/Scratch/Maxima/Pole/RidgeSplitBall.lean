import Max.Hypotheses.PolyMax.Offplane.Split.Peak

/-! # A small-disk certificate for a physical planar maximum

A centre need not be an exact equilibrium. A uniform negative curvature
margin m on a closed disk and a field norm smaller than m times its radius
give a strict nondegenerate planar maximum in the open disk. The argument
maximizes on the compact disk first, then uses the first-order condition
and a mean-value estimate along the segment to the centre.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitBall

open Electrostatics Challenge Offplane.Split Peak Filter Topology Set Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {X Y Z v : Space}
  {b r m : ℝ} {K : Set Space}

/-- A closed planar disk. -/
def disk (v : Space) (b : ℝ) (X : Space) (r : ℝ) :=
  closedBall X r ∩ {Z | ⟪v,Z⟫ = b}

theorem convex_disk (v : Space) (b : ℝ) (X : Space) (r : ℝ) :
    Convex ℝ (disk v b X r) :=
  (convex_closedBall X r).inter (convex_hyperplane (innerₗ Space v).isLinear b)

/-- A uniform negative Hessian on tangent directions controls the secant
of the Coulomb field. -/
theorem secant (cvx : Convex ℝ K) (off : ∀ Z ∈ K, ∀ i, Z ≠ p i)
    (hess : ∀ Z ∈ K, ∀ w : Space, ⟪v,w⟫ = 0 →
      iteratedFDeriv ℝ 2 (potential q p) Z ![w,w] ≤ -m * ‖w‖ ^ 2)
    (hx : X ∈ K) (hy : Y ∈ K) (tan : ⟪v,Y-X⟫ = 0) :
    m * ‖Y-X‖ ^ 2 ≤ ⟪field p q Y,Y-X⟫ - ⟪field p q X,Y-X⟫ := by
  let u := Y-X
  let line (t : ℝ) := X + t • u
  let f (t : ℝ) := ⟪field p q (line t),u⟫
  let d (t : ℝ) := ⟪fderiv ℝ (field p q) (line t) u,u⟫
  have mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : line t ∈ K :=
    cvx.add_smul_sub_mem hx hy ht
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f (d t) t := by
    have dl : HasDerivAt line u t := by
      simpa [line] using ((hasDerivAt_id' t).smul_const u).const_add X
    have hc := (analyticAt_field (off _ (mem t ht)) q).differentiableAt.hasFDerivAt
    have der := hc.comp_hasDerivAt t dl
    simpa [d,f,Function.comp_def] using
      der.inner ℝ (hasDerivAt_const (𝕜 := ℝ) t u)
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope f d zero_lt_one
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t (Ioo_subset_Icc_self ht))
  have inK := mem t (Ioo_subset_Icc_self ht)
  have le := hess _ inK u tan
  rw [hessian_apply (off _ inK),neg_mul,neg_le_neg_iff] at le
  change m * ‖u‖ ^ 2 ≤ d t at le
  rw [eq] at le
  simpa [f,line,u] using le

private theorem first (cvx : Convex ℝ K) (off : ∀ i, Y ≠ p i)
    (hy : Y ∈ K) (mx : IsMaxOn (potential q p) K Y) (hz : Z ∈ K) :
    0 ≤ ⟪field p q Y,Z-Y⟫ := by
  have loc : IsLocalMaxOn (potential q p) K Y :=
    eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ h => mx h)
  have diff := ((Lone.smooth (q := q) off).differentiableAt (by decide)).hasFDerivAt
  have le := loc.hasFDerivWithinAt_nonpos diff.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset (cvx.segment_subset hy hz))
  rw [fderiv_kelvin_potential off] at le
  exact neg_nonpos.mp le

/-- A small field and a uniform Hessian margin give an actual maximum in
the open disk, with the strict and regular conclusions of the library. -/
theorem exists_maximum (unit : ‖v‖ = 1) (level : ∀ i, ⟪v,p i⟫ = b)
    (plane : ⟪v,X⟫ = b) (hr : 0 < r) (hm : 0 < m)
    (off : ∀ Z ∈ disk v b X r, ∀ i, Z ≠ p i)
    (hess : ∀ Z ∈ disk v b X r, ∀ w : Space, ⟪v,w⟫ = 0 →
      iteratedFDeriv ℝ 2 (potential q p) Z ![w,w] ≤ -m * ‖w‖ ^ 2)
    (small : ‖field p q X‖ < m * r) :
    ∃ Y, dist Y X < r ∧ Maximum p q v b Y := by
  let K := disk v b X r
  have cvx : Convex ℝ K := convex_disk v b X r
  have compact : IsCompact K :=
    (isCompact_closedBall X r).inter_right (isClosed_eq (by fun_prop) continuous_const)
  have hx : X ∈ K := ⟨mem_closedBall_self hr.le,plane⟩
  have continuous : ContinuousOn (potential q p) K :=
    fun Z hZ => (Lone.smooth (off _ hZ)).continuousAt.continuousWithinAt
  obtain ⟨Y,hy,mx⟩ := compact.exists_isMaxOn ⟨X,hx⟩ continuous
  have py : ⟪v,Y⟫ = b := hy.2
  have test {Z : Space} (hz : Z ∈ K) := first cvx (off _ hy) hy mx hz
  have interior : dist Y X < r := by
    have le := secant cvx off hess hx hy (by rw [inner_sub_right,py,plane,sub_self])
    have atY := test hx
    rw [← neg_sub Y X,inner_neg_right] at atY
    have norm := real_inner_le_norm (field p q X) (-(Y-X))
    rw [inner_neg_right,norm_neg] at norm
    have gap : m * ‖Y-X‖ ^ 2 ≤ ‖field p q X‖ * ‖Y-X‖ := by linarith only [le,atY,norm]
    rw [dist_eq_norm]
    rcases eq_or_ne Y X with eq | ne
    · simpa [eq] using hr
    have pos := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    have ht := gap.trans_lt (mul_lt_mul_of_pos_right small pos)
    rw [sq, ← mul_assoc] at ht
    exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_right ht pos.le) hm.le
  have root : field p q Y = 0 := by
    let F := field p q Y
    have tangent : ⟪v,F⟫ = 0 := by
      simp [F,field,inner_sum,real_inner_smul_right,inner_sub_right,level,py]
    have cont : Tendsto (fun t : ℝ => Y - t • F) (𝓝 0) (𝓝 Y) := by
      simpa using (show Continuous (fun t : ℝ => Y - t • F) by fun_prop).tendsto 0
    have near := cont.eventually (isOpen_ball.mem_nhds (mem_ball.mpr interior))
    obtain ⟨t,ht,inside⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      (near.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).exists
    have point : Y - t • F ∈ K :=
      ⟨ball_subset_closedBall inside,by
        change ⟪v,Y - t • F⟫ = b
        rw [inner_sub_right,py,real_inner_smul_right,tangent,mul_zero,sub_zero]⟩
    have le := test point
    rw [sub_right_comm,sub_self,zero_sub,inner_neg_right,real_inner_smul_right] at le
    by_contra ne
    exact (neg_nonneg.mp le).not_gt
      (mul_pos ht (real_inner_self_pos.mpr ne))
  refine ⟨Y,interior,maximum unit level py (mem_iff.mpr ⟨off Y hy,root⟩) ?_⟩
  exact fun u hu ne => (hess Y hy u hu).trans_lt
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hm) (pow_pos (norm_pos_iff.mpr ne) 2))

/-- The secant inequality separates all distinct equilibria in the disk,
even before testing their maximum predicates. -/
theorem unique (hm : 0 < m)
    (off : ∀ Z ∈ disk v b X r, ∀ i, Z ≠ p i)
    (hess : ∀ Z ∈ disk v b X r, ∀ w : Space, ⟪v,w⟫ = 0 →
      iteratedFDeriv ℝ 2 (potential q p) Z ![w,w] ≤ -m * ‖w‖ ^ 2) :
    (disk v b X r ∩ equilibria q p).Subsingleton := by
  rintro A ⟨ha,eq⟩ B ⟨hb,eq'⟩
  have tan : ⟪v,B-A⟫ = 0 := by rw [inner_sub_right,ha.2,hb.2,sub_self]
  have le := secant (convex_disk _ _ _ _) off hess ha hb tan
  rw [(mem_iff.mp eq).2,(mem_iff.mp eq').2,inner_zero_left,sub_self] at le
  by_contra ne
  exact (mul_pos hm (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ne))) 2)).not_ge le

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitBall
