import Max.Hypotheses.PolyMax.Conditioned.Separator

/-! # Counting separated low-field regions on one chart -/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics Set Metric Packing.Charts Topology

set_option autoImplicit false
noncomputable section


variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {τ : ℝ} {c : Chart Space}

/-- Distinct compact regions may touch where the field is large.
A witness need not be isolated or even be an exact zero. -/
theorem regions {ι : Type*} [Fintype ι] {K : ι → Set Space} (active : ∃ j, q j ≠ 0)
    (fine : ((2 : ℝ)^L)⁻¹ ≤ τ)
    (compact : ∀ i, IsCompact (K i)) (dom : ∀ i y, y ∈ K i → Domain p c y)
    (inside : ∀ i y, y ∈ K i →
      ‖field p q y‖ < τ / 2 * (dist y c.center * slope p q y) → K i ∈ 𝓝 y)
    (witness : ∀ i, ∃ y ∈ K i,
      ‖field p q y‖ ≤ τ / 16 * (dist y c.center * slope p q y))
    (separate : ∀ i j y, y ∈ K i → y ∈ K j →
      ‖field p q y‖ < τ / 2 * (dist y c.center * slope p q y) → i = j) :
    Fintype.card ι ≤ degree L ^ 3 := by
  obtain ⟨Q,deg,pass⟩ := separator c active p L fine
  have pos : 0 < degree L := by unfold degree; omega
  suffices Fintype.card ι ≤ degree L ^ Fintype.card (Fin 3) by simpa using this
  refine peak_bound pos deg (fun i => Parabolic.proper c.center (compact i)) ?_ ?_ ?_
  · intro i z hz good
    have h := inside i _ hz ((pass z (dom i _ hz)).2 good)
    exact (Parabolic.continuous c.center).continuousAt.preimage_mem_nhds h
  · intro i
    obtain ⟨y,hy,small⟩ := witness i
    obtain ⟨z,rfl⟩ := Parabolic.surjective c.center y
    exact ⟨z,hy,(pass z (dom i _ hy)).1 small⟩
  · exact fun i j z hi hj good => separate i j _ hi hj ((pass z (dom i _ hi)).2 good)

theorem radius_le {r : ℝ} (L : ℕ) (hr : 0 < r) : radius L r ≤ r/8 := by
  unfold radius
  refine div_le_div_of_nonneg_left hr.le (by norm_num) ?_
  exact le_trans (by norm_num : (8:ℝ) ≤ 2^3) (pow_le_pow_right₀ (by norm_num) (by omega))

theorem chart_count [DecidableEq Space] (active : ∃ j, q j ≠ 0) (T : Finset Space)
    (good : ∀ x ∈ T, SlopeResolved p q L x)
    (fits : ∀ x ∈ T, ∃ r, Fits (Finset.univ.image p) c x r) :
    T.card ≤ degree (2*L+16) ^ 3 := by
  choose r h using fun x : T => fits x x.property
  have pos (x) := (h x).positive
  have hit (x) : ∃ j, dist x.val (p j) = r x := by
    obtain ⟨v,hv,eq⟩ := (h x).realized
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨j,eq⟩
  have low (x : T) (j) : r x ≤ dist x.val (p j) :=
    (h x).minimal _ (Finset.mem_image_of_mem p (Finset.mem_univ j))
  have root (x : T) := good x x.property
  let K (x : T) := closedBall x.val (radius L (r x))
  have near (x) (y) (hy : y ∈ K x) : dist x.val y ≤ radius L (r x) :=
    (dist_comm _ _).le.trans (mem_closedBall.mp hy)
  have dom (x) (y) (hy : y ∈ K x) : Domain p c y :=
    domain_of_fits (h x) ((near x y hy).trans (radius_le _ (pos x)))
  rw [← Fintype.card_coe]
  refine regions (K := K) active (L := 2*L+16) le_rfl
    (fun _ => isCompact_closedBall _ _) dom ?_ ?_ ?_
  · intro x y hy small
    have hr := pos x
    have close := near x y hy
    have le : dist y c.center ≤ 2*r x := by
      linarith [dist_triangle_left y c.center x.val, (h x).close, radius_le L hr]
    have sp := slope_pos active (dom x y hy).away
    rcases close.eq_or_lt with edge | lt
    · have lower := (root x).barrier active (hit x) (low x) edge
      refine False.elim (small.not_ge (le_trans ?_ lower))
      rw [div_eq_mul_inv (r x * _)]
      linarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right le sp.le) (show 0 ≤ ((2 : ℝ)^(2*L+16))⁻¹ by positivity)]
    exact closedBall_mem_nhds_of_mem (mem_ball.mpr ((dist_comm y _).le.trans_lt lt))
  · intro x
    refine ⟨x,mem_closedBall_self (radius_pos (pos x)).le,?_⟩
    rw [(root x).root.2,norm_zero]
    have hs := slope_pos active (root x).root.1
    positivity
  · intro x z y hx hz _
    have d := dist_triangle_right x.val z.val y
    have a := near _ _ hx
    have b := near _ _ hz
    apply Subtype.ext
    rcases le_total (radius L (r x)) (radius L (r z)) with le|le
    · exact (root z).exclusion active (hit z) (low z) (by rw [dist_comm]; linarith) (root x).root.2
    · exact ((root x).exclusion active (hit x) (low x) (by linarith) (root z).root.2).symm

end
end Max.Hypotheses.PolyMax.Conditioned
