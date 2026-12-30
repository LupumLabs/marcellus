import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentNearby

/-! # Neighborhoods protected by the signed fold estimate

The assertion concerns critical points of the new field at distance
at least 2r from every new label. A regular point of the old map
contributes a neighborhood with no such critical points. The old
point need not lie on one of the selected bias rays.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentProtect

open Resolution.BranchCuspImplicit RayExposeExtend RaySignedPlan RaySignedEmbed
open RayMomentSignal RayMomentAxis RayMomentNearby Metric Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space} {r : ℝ}

def Protect (p : Fin n → Space) (q : Fin n → ℝ) (r : ℝ) (K : Set Space) :=
  ∃ V : Set Space, IsOpen V ∧ K ⊆ V ∧ ∃ ε > 0, ∃ L : ℕ,
    ∀ᶠ t : Input n in 𝓝 (p,q),
      ∀ (m l : ℕ) [NeZero m] (P : Fin m → Space) (Q : Fin m → ℝ) (a : Plan m l)
        (f : Fin n → Fin m), Extends f t.1 t.2 P Q → moment P a < ε →
        ∀ y ∈ V, (∀ i, 2*r ≤ dist y (P i)) → Discriminant.critical P (add Q a) y →
          ∀ k ≥ L, eligible P Q a k y

theorem ordinary (h : Ordinary p q x e) (rp : 0 < r) :
    ∃ ρ > 0, Protect p q r (ball x ρ) := by
  obtain ⟨ρ,a,ε,b,L,st⟩ := RayMomentNearby.stable h (half_pos rp)
  refine ⟨min ρ r,lt_min a rp,_,isOpen_ball,Subset.rfl,ε,b,L,?_⟩
  filter_upwards [st] with t ht
  intro m l inst P Q T f ext small y hy away crit
  obtain ⟨near,shift⟩ := lt_min_iff.mp (mem_ball.mp hy)
  have gap (i) : 2 * (r/2) ≤ dist x (P i) := by
    linarith only [shift,away i,dist_triangle y x (P i)]
  exact ht m l P Q T f ext gap small y (mem_closedBall.mpr near.le) crit

theorem regular (off : ∀ i, x ≠ p i) (live : (J p q x).det ≠ 0) (rp : 0 < r) :
    ∃ ρ > 0, Protect p q r (ball x ρ) := by
  have h : ∀ᶠ A in 𝓝 (J p q x), A.det ≠ 0 :=
    ContinuousLinearMap.continuous_det.continuousAt.eventually_ne live
  obtain ⟨δ,dp,good⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨s,sp,near⟩ := Metric.eventually_nhds_iff.mp (room off q dp)
  obtain ⟨C,hc⟩ := RayMomentCap.uniform
  have cp := zero_lt_one.trans_le hc.one
  refine ⟨s,sp,_,isOpen_ball,Subset.rfl,allowance r δ C,by unfold allowance; positivity,0,?_⟩
  filter_upwards [ball_mem_nhds (p,q) sp] with t ht
  intro m l inst P Q T f ext small y hy away crit
  have gap (i) : r ≤ dist y (P i) := by linarith only [rp,away i]
  have change := (errors hc rp ext gap T small).1
  have old := (near (y := (t,y)) (by rw [Prod.dist_eq,max_lt_iff]; exact ⟨ht,hy⟩)).1
  apply False.elim
  apply good (y := J P (add Q T) y) _ crit.2
  rw [dist_eq_norm]
  linarith only [change,old,norm_sub_le_norm_sub_add_norm_sub (J P (add Q T) y)
    (J t.1 t.2 y) (J p q x)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentProtect
