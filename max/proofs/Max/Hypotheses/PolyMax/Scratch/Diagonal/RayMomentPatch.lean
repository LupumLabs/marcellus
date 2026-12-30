import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentCap
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeExtend

/-! # Stability of an exposed patch under many signed transfers

Choose the protected radius and a total transport allowance before the
number of new labels, their positions, the number of transfers and their
strengths. All positions including new spectators must keep the prescribed
clearance at the centre. The model is tested only at the old centre.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentPatch

open Resolution.BranchCuspImplicit RayExposeFrame RayExposeExtend RayExposeLocal
open RaySignedPlan RaySignedEmbed RayMomentCap Metric Filter Topology
set_option autoImplicit false
noncomputable section

variable {n m l : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y : Space} {M : Model}
  {P : Fin m → Space} {Q : Fin m → ℝ} {f : Fin n → Fin m} {r C : ℝ}

def Buffer (M : Model) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  4 * ‖J p q x - M.A‖ ≤ M.α * ‖M.A‖ ∧ 4 * ‖H p q x - M.K‖ ≤ M.b

theorem room (off : ∀ i, x ≠ p i) (first : J p q x = M.A) (second : H p q x = M.K) :
    ∀ᶠ a : Input n × Space in 𝓝 ((p,q),x), Buffer M a.1.1 a.1.2 a.2 := by
  have d := step (k := 2) (smooth off q)
  have e := step (k := 1) d
  have cj : ContinuousAt (fun a : Input n × Space => J a.1.1 a.1.2 a.2) ((p,q),x) :=
    d.continuousAt
  have ch : ContinuousAt (fun a : Input n × Space => H a.1.1 a.1.2 a.2) ((p,q),x) :=
    e.continuousAt
  have lo := (continuousAt_const.mul (cj.sub continuousAt_const).norm).eventually
    (gt_mem_nhds (show 4 * ‖J p q x - M.A‖ < M.α * ‖M.A‖ by
      simpa [first] using mul_pos M.aperture M.live))
  have hi := ch.eventually (ball_mem_nhds (H p q x)
    (show 0 < M.b/4 by linarith only [M.pos]))
  filter_upwards [lo,hi] with a ha hb
  have norm : ‖H a.1.1 a.1.2 a.2 - M.K‖ < M.b/4 := by
    rw [← second]
    rw [dist_eq_norm (H a.1.1 a.1.2 a.2) (H p q x)] at hb
    exact hb
  exact ⟨ha.le,by linarith only [norm]⟩

def limit (M : Model) (r C : ℝ) :=
  min (M.α * ‖M.A‖ * r^4 / 96) (M.b * r^5 / (4*C))

theorem move (h : Cap C) (ext : Extends f p q P Q) (rp : 0 < r)
    (gap : ∀ i, r ≤ dist y (P i)) (a : Plan m l)
    (small : moment P a < limit M r C) (ok : Buffer M p q y) :
    Close M P (add Q a) y := by
  have cp := zero_lt_one.trans_le h.one
  obtain ⟨first,second⟩ := RayMomentCap.cap h ext rp gap a
  obtain ⟨f₁,f₂⟩ := lt_min_iff.mp small
  have c₁ : 24 * moment P a / r^4 < M.α * ‖M.A‖ / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [f₁]
  have c₂ : C * moment P a / r^5 < M.b / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [(lt_div_iff₀ (by positivity)).mp f₂]
  constructor
  · linarith only [ok.1,first,c₁,norm_sub_le_norm_sub_add_norm_sub
      (J P (add Q a) y) (J p q y) M.A]
  linarith only [ok.2,second,c₂,norm_sub_le_norm_sub_add_norm_sub
    (H P (add Q a) y) (H p q y) M.K]

theorem stable (off : ∀ i, x ≠ p i) (first : J p q x = M.A)
    (second : H p q x = M.K) (rp : 0 < r) :
    ∃ ρ > 0, ∃ ε > 0, ∀ᶠ t : Input n in 𝓝 (p,q),
      ∀ (m l : ℕ) (P : Fin m → Space) (Q : Fin m → ℝ) (a : Plan m l)
      (f : Fin n → Fin m), Extends f t.1 t.2 P Q → (∀ i, 2*r ≤ dist x (P i)) →
        moment P a < ε → Region P (add Q a) (closedBall x ρ) M := by
  obtain ⟨C,h⟩ := RayMomentCap.uniform
  have cp := zero_lt_one.trans_le h.one
  have ap := M.aperture
  have bp := M.pos
  have live := M.live
  obtain ⟨δ,dp,ok⟩ := Metric.eventually_nhds_iff.mp (room off first second)
  refine ⟨min (δ/2) r,by positivity,limit M r C,by unfold limit; positivity,?_⟩
  filter_upwards [Metric.ball_mem_nhds (p,q) dp] with t ht
  intro m l P Q a f ext gap small
  have away (y) (hy : y ∈ closedBall x (min (δ/2) r)) (i) : r ≤ dist y (P i) := by
    have le : dist y x ≤ r := (mem_closedBall.mp hy).trans (min_le_right ..)
    linarith only [le,gap i,dist_comm y x,dist_triangle x y (P i)]
  refine ⟨convex_closedBall ..,fun y hy i => dist_pos.mp (rp.trans_le (away y hy i)),?_⟩
  intro y hy
  apply move h ext rp (away y hy) a small
  apply ok (y := (t,y))
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨ht,((mem_closedBall.mp hy).trans (min_le_left ..)).trans_lt (half_lt_self dp)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentPatch
