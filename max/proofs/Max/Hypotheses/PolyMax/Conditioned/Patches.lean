import Max.Hypotheses.PolyMax.Conditioned.Patches.Basic

/-! # A bounded number of patches for a whole radius chart

One open shell covers the gap between the nearby and distant sites.
The two transition bands can each be covered by translating and
rescaling a fixed finite net in a ball of radius two.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Packing.Charts Finset Metric

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {c : Chart Space}

private def good (p : Fin n → Space) (c : Chart Space) (u : Patch) : Prop :=
  ∀ y ∈ u.region c, Domain p c y ∧ ∀ i, dist y c.center ≤ 2 * dist y (p i)

private theorem shell_good {D : ℝ} (nonneg : 0 ≤ c.radius)
    (far : ∀ i, c.radius < dist c.center (p i) → D ≤ dist c.center (p i)) :
    good p c (.shell (2*c.radius) (D/2)) := by
  intro y hy
  obtain ⟨lo,hi⟩ : 2*c.radius < dist y c.center ∧ dist y c.center < D/2 := hy
  have pos : 0 < dist y c.center := by linarith
  have bd (i : Fin n) :
      dist y c.center ≤ c.scaleAt (p i) y ∧
      c.scaleAt (p i) y ≤ 2 * dist y (p i) ∧
      dist y (p i) ≤ 3/2 * c.scaleAt (p i) y := by
    have a := dist_triangle y c.center (p i)
    have b := dist_triangle_right y c.center (p i)
    have d := dist_triangle_left c.center (p i) y
    unfold Chart.scaleAt
    split
    · exact ⟨le_rfl, by linarith, by linarith⟩
    · rename_i not_near
      have := far i (not_le.mp not_near)
      exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨⟨pos, fun i => ?_⟩, fun i => (bd i).1.trans (bd i).2.1⟩
  obtain ⟨l,h₁,h₂⟩ := bd i
  have hs := pos.trans_le l
  exact ⟨hs,(le_div_iff₀ hs).mpr (by linarith),(div_le_iff₀ hs).mpr (by linarith)⟩

private theorem fixed_net :
    ∃ S : Finset Space, ∀ x a : Space, ∀ R : ℝ, 0 < R → dist x a ≤ 2*R →
      ∃ z ∈ S, x ∈ ball (R • z + a) (R/64) := by
  obtain ⟨N,_,finite,cover⟩ := (isCompact_closedBall (0 : Space) 2).finite_cover_balls
    (by norm_num : (0 : ℝ) < 1/64)
  refine ⟨finite.toFinset,fun x a R pos le => ?_⟩
  have mem : R⁻¹ • (x-a) ∈ closedBall (0 : Space) 2 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos),
      ← dist_eq_norm, inv_mul_eq_div]
    exact (div_le_iff₀ pos).mpr le
  obtain ⟨z,hz,small⟩ := Set.mem_iUnion₂.mp (cover mem)
  refine ⟨z,finite.mem_toFinset.mpr hz,mem_ball.mpr ?_⟩
  have h := dist_smul₀ R (R⁻¹ • (x-a)) z
  rw [smul_inv_smul₀ pos.ne', Real.norm_eq_abs, abs_of_pos pos] at h
  rw [← dist_sub_right _ _ a, add_sub_cancel_right, h]
  linarith [mul_lt_mul_of_pos_left (mem_ball.mp small) pos]

variable [DecidableEq Space]

private theorem ball_good {x z : Space} {r R : ℝ} (fit : Fits (univ.image p) c x r)
    (band : R/2 ≤ dist x c.center) (hit : x ∈ ball z (R/64)) :
    good p c (.ball z (R/64)) := by
  intro y hy
  have hx := mem_ball.mp hit
  have hy' : dist y z < R/64 := mem_ball.mp hy
  have near : dist x y ≤ r/8 := by
    linarith [dist_triangle_right x y z, fit.close, fit.positive]
  refine ⟨domain_of_fits fit near,fun i => ?_⟩
  have low := fit.minimal (p i) (mem_image_of_mem p (mem_univ i))
  linarith [fit.close,fit.positive,dist_triangle_left y c.center x,dist_triangle x y (p i)]

/-- In the absence of far sites, any upper bound on the set
of witness radii will do. -/
private theorem outer_radius (p : Fin n → Space) (c : Chart Space) (T : Set Space)
    (bounded : Bornology.IsBounded T) (all : ∀ x ∈ T, ∃ r, Fits (univ.image p) c x r) :
    ∃ D : ℝ, (∀ i, c.radius < dist c.center (p i) → D ≤ dist c.center (p i)) ∧
      ∀ x ∈ T, dist x c.center ≤ 2*D := by
  let far := univ.filter fun i => c.radius < dist c.center (p i)
  by_cases ne : far.Nonempty
  · obtain ⟨i,hi,minimal⟩ := far.exists_min_image (fun j => dist c.center (p j)) ne
    refine ⟨dist c.center (p i),fun j hj => minimal j (mem_filter.mpr ⟨mem_univ _,hj⟩),?_⟩
    intro x hx
    obtain ⟨r,fit⟩ := all x hx
    have low := fit.far (p i) (mem_image_of_mem p (mem_univ i)) (mem_filter.mp hi).2
    linarith [fit.close]
  · obtain ⟨D,sub⟩ := (isBounded_iff_subset_closedBall c.center).mp bounded
    refine ⟨D,fun i hi => ?_,fun x hx => ?_⟩
    · exact (ne ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩).elim
    · have h := mem_closedBall.mp (sub hx)
      linarith [dist_nonneg (x := x) (y := c.center)]

/-- Each radius chart has a bounded cover of any bounded witness set by
balls and one possible open shell. Throughout these patches, every
polynomial approximation is evaluated in its valid domain, and the
moving radius is at most twice the clearance. -/
theorem bounded_patches :
    ∃ M : ℕ, ∀ {n : ℕ} (p : Fin n → Space) (c : Chart Space) (T : Set Space),
      Bornology.IsBounded T → (∀ x ∈ T, ∃ r, Fits (univ.image p) c x r) →
      ∃ A : Finset Patch, A.card ≤ M ∧ (∀ x ∈ T, ∃ u ∈ A, x ∈ u.region c) ∧
        ∀ u ∈ A, ∀ y ∈ u.region c, Domain p c y ∧
          ∀ i, dist y c.center ≤ 2 * dist y (p i) := by
  classical
  obtain ⟨S,net⟩ := fixed_net
  refine ⟨S.card + S.card + 1,fun {n} p c T bounded all => ?_⟩
  obtain ⟨D,far,upper⟩ := outer_radius p c T bounded all
  let balls (R : ℝ) := S.image (fun z => Patch.ball (R • z + c.center) (R/64))
  let shell := Patch.shell (2*c.radius) (D/2)
  let U := insert shell (balls c.radius ∪ balls D)
  let A := U.filter (good p c)
  refine ⟨A,?_,?_,fun u hu => (mem_filter.mp hu).2⟩
  · exact (card_filter_le U _).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add card_image_le card_image_le)) _))
  intro x hx
  obtain ⟨r,fit⟩ := all x hx
  have pos := fit.positive
  have low := fit.minimal _ fit.center
  have band (R : ℝ) (sub : balls R ⊆ U) (lo : R/2 ≤ dist x c.center)
      (hi : dist x c.center ≤ 2*R) : ∃ u ∈ A, x ∈ u.region c := by
    obtain ⟨z,hz,hit⟩ := net x c.center R (by linarith) hi
    exact ⟨_,mem_filter.mpr ⟨sub (mem_image_of_mem _ hz),ball_good fit lo hit⟩,hit⟩
  by_cases inner : dist x c.center ≤ 2*c.radius
  · exact band c.radius (fun u hu => mem_insert_of_mem (mem_union_left _ hu))
      (by linarith [fit.upper]) inner
  by_cases outer : D/2 ≤ dist x c.center
  · exact band D (fun u hu => mem_insert_of_mem (mem_union_right _ hu)) outer (upper x hx)
  exact ⟨shell,mem_filter.mpr ⟨mem_insert_self _ _,shell_good fit.nonneg far⟩,
    lt_of_not_ge inner,lt_of_not_ge outer⟩

/-- Each radius chart has a bounded cover of any finite witness set by
balls and one possible open shell. Throughout these patches, every
polynomial approximation is evaluated in its valid domain, and the
moving radius is at most twice the clearance. -/
theorem patches :
    ∃ M : ℕ, ∀ {n : ℕ} (p : Fin n → Space) (c : Chart Space) (T : Finset Space),
      (∀ x ∈ T, ∃ r, Fits (univ.image p) c x r) →
      ∃ A : Finset Patch, A.card ≤ M ∧ (∀ x ∈ T, ∃ u ∈ A, x ∈ u.region c) ∧
        ∀ u ∈ A, ∀ y ∈ u.region c, Domain p c y ∧
          ∀ i, dist y c.center ≤ 2 * dist y (p i) := by
  obtain ⟨M,h⟩ := bounded_patches
  exact ⟨M,fun p c T all => h p c T T.finite_toSet.isBounded all⟩

end
end Max.Hypotheses.PolyMax.Conditioned
