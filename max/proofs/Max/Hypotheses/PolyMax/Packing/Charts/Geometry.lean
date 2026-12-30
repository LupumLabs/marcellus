import Max.Hypotheses.PolyMax.Packing.Charts.Marks

/-! # A linear family of radius charts

A chart uses its center as an approximate nearest site. Its cutoff
freezes the group whose denominators use the moving radius. The other
denominators use fixed distances from the center. The true clearance
continues to govern the size of each observation ball.
-/

namespace Max.Hypotheses.PolyMax.Packing.Charts

open Finset

set_option autoImplicit false
noncomputable section

variable {X : Type*} [MetricSpace X] {P : Finset X} {C : Chart X} {x y p : X} {r : ℝ}

/-- Scale for site p at observation point y. -/
def Chart.scaleAt (C : Chart X) (p y : X) : ℝ :=
  if dist C.center p ≤ C.radius then dist y C.center else dist C.center p

/-- The radius r is the true distance to the nearest site. -/
structure Fits (P : Finset X) (C : Chart X) (x : X) (r : ℝ) : Prop where
  positive : 0 < r
  realized : ∃ p ∈ P, dist x p = r
  minimal : ∀ p ∈ P, r ≤ dist x p
  center : C.center ∈ P
  close : dist x C.center ≤ 4*r/3
  nonneg : 0 ≤ C.radius
  upper : C.radius ≤ 4*r/3
  far : ∀ p ∈ P, C.radius < dist C.center p → 2*r/3 ≤ dist C.center p

/-- The same charts cover all off-site points, on all scales. -/
theorem cover (P : Finset X) (ne : P.Nonempty) :
    ∃ A : Finset (Chart X), A.card ≤ P.card + 30 * (P.card - 1) ∧
      ∀ x : X, ∀ r : ℝ, 0 < r → (∃ p ∈ P, dist x p = r) →
        (∀ p ∈ P, r ≤ dist x p) → ∃ C ∈ A, Fits P C x r := by
  obtain ⟨S,hS⟩ := exists_net P
  obtain ⟨A,small,hA⟩ := cuts hS ne
  refine ⟨A,small,fun x r hr real minimal => ?_⟩
  obtain ⟨p,hp,eq⟩ := real
  obtain ⟨k,hk⟩ := exists_mem_Ico_zpow (by positivity : 0 < 2*r/3) (by norm_num : (1:ℝ) < 2)
  obtain ⟨lo,hi⟩ : scale k ≤ 2*r/3 ∧ 2*r/3 < scale (k+1) := hk
  obtain ⟨c,hc,d⟩ := hS.cover (k-2) p hp
  obtain ⟨C,hC,e,pos,up,all⟩ := hA k c hc
  have finer : 4 * scale (k-2) = scale k := by
    have e := congrArg scale (show k-2+1+1 = k by omega)
    rw [scale_succ, scale_succ] at e
    linarith
  refine ⟨C,hC,hr,⟨p,hp,eq⟩,minimal,e.symm ▸ hS.sub _ hc,?_,pos,?_,?_⟩
  · rw [e]
    linarith [dist_triangle x p c]
  · rw [scale_succ] at up
    linarith
  · rw [e]
    intro z hz lt
    exact hi.le.trans (le_of_not_gt fun less => lt.not_ge (all z hz less))

theorem Fits.bounds (h : Fits P C x r) (hy : dist x y ≤ r/8) (hp : p ∈ P) :
    0 < C.scaleAt p y ∧ 3/8 ≤ dist y p / C.scaleAt p y ∧ dist y p / C.scaleAt p y ≤ 10/3 := by
  have hr := h.positive
  have d₁ : 7*r/8 ≤ dist y C.center := by linarith [h.minimal _ h.center, dist_triangle x y C.center]
  have d₂ : dist y C.center ≤ 35*r/24 := by linarith [h.close,dist_triangle_left y C.center x]
  have d₃ : 7*r/8 ≤ dist y p := by linarith [h.minimal p hp, dist_triangle x y p]
  have d₄ := dist_triangle y C.center p
  have d₅ := dist_triangle_left C.center p y
  unfold Chart.scaleAt
  split
  · rename_i near
    have pos : 0 < dist y C.center := by linarith
    refine ⟨pos,(le_div_iff₀ pos).mpr ?_,(div_le_iff₀ pos).mpr ?_⟩
    · linarith
    · linarith [h.upper]
  · rename_i far
    have low := h.far p hp (not_le.mp far)
    have pos : 0 < dist C.center p := by linarith
    refine ⟨pos,(le_div_iff₀ pos).mpr ?_,(div_le_iff₀ pos).mpr ?_⟩ <;> linarith

theorem Fits.sq_bounds (h : Fits P C x r) (hy : dist x y ≤ r/8) (hp : p ∈ P) :
    (dist y p / C.scaleAt p y)^2 ∈ Set.Icc (1/8 : ℝ) 12 := by
  obtain ⟨_,lo,hi⟩ := h.bounds hy hp
  have pos : 0 ≤ (3/8 : ℝ) := by norm_num
  exact ⟨le_trans (by norm_num) (pow_le_pow_left₀ pos lo 2),
    le_trans (pow_le_pow_left₀ (pos.trans lo) hi 2) (by norm_num)⟩

end
end Max.Hypotheses.PolyMax.Packing.Charts
