import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentRadius

/-! # Uniform transport stability on a critical neighborhood

The radius, transport allowance and detection level precede the new
number of labels and transfers. The old sites and strengths may also
move. The neighborhood is tested on the new physical critical set and
does not require persistence of a critical point at the old centre.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentNearby

open Resolution.BranchCuspImplicit RayMomentSignal RayMomentAxis RayMomentFull
open RayExposeExtend RaySignedEmbed RaySignedPlan Metric Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n m l : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {P : Fin m → Space} {Q : Fin m → ℝ} {x e y : Space} {r δ : ℝ}

def Covered [NeZero m] (P : Fin m → Space) (Q : Fin m → ℝ) (a : Plan m l)
    (L : ℕ) (K : Set Space) :=
  ∀ y ∈ K, Discriminant.critical P (add Q a) y → ∀ k ≥ L, eligible P Q a k y

theorem room (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (dp : 0 < δ) :
    ∀ᶠ a : Input n × Space in 𝓝 ((p,q),x),
      ‖J a.1.1 a.1.2 a.2 - J p q x‖ < δ/2 ∧
      ‖H a.1.1 a.1.2 a.2 - H p q x‖ < δ/2 ∧ total a.1.2 < total q + 1 := by
  have d := step (k := 2) (smooth off q)
  have cj : ContinuousAt (fun a : Input n × Space => J a.1.1 a.1.2 a.2) ((p,q),x) :=
    d.continuousAt
  have ch : ContinuousAt (fun a : Input n × Space => H a.1.1 a.1.2 a.2) ((p,q),x) :=
    (step (k := 1) d).continuousAt
  have v : Continuous (fun a : Input n × Space => total a.1.2) := by
    unfold total
    fun_prop
  filter_upwards [cj.eventually (ball_mem_nhds _ (half_pos dp)),
    ch.eventually (ball_mem_nhds (H p q x) (half_pos dp)),v.continuousAt.eventually
      (gt_mem_nhds (lt_add_one (total q)))] with a j k b
  rw [← dist_eq_norm,← dist_eq_norm (H a.1.1 a.1.2 a.2) (H p q x)]
  exact ⟨j,k,b⟩

def allowance (r δ C : ℝ) := min 1 (min (δ*r^4/48) (δ*r^5/(2*C)))

theorem errors {C : ℝ} {f : Fin n → Fin m} (h : RayMomentCap.Cap C) (rp : 0 < r)
    (ext : Extends f p q P Q) (away : ∀ i, r ≤ dist y (P i)) (a : Plan m l)
    (small : moment P a < allowance r δ C) :
    ‖J P (add Q a) y - J p q y‖ < δ/2 ∧ ‖H P (add Q a) y - H p q y‖ < δ/2 := by
  obtain ⟨first,second⟩ := RayMomentCap.cap h ext rp away a
  have cp := zero_lt_one.trans_le h.one
  obtain ⟨_,i,j⟩ := lt_min_iff.mp small |>.imp_right lt_min_iff.mp
  constructor
  · apply first.trans_lt
    rw [div_lt_iff₀ (by positivity)]
    linarith only [i]
  apply second.trans_lt
  rw [div_lt_iff₀ (by positivity)]
  linarith only [(lt_div_iff₀ (by positivity)).mp j]

theorem stable (h : Ordinary p q x e) (rp : 0 < r) :
    ∃ ρ > 0, ∃ ε > 0, ∃ L : ℕ, ∀ᶠ t : Input n in 𝓝 (p,q),
      ∀ (m l : ℕ) [NeZero m] (P : Fin m → Space) (Q : Fin m → ℝ) (a : Plan m l)
      (f : Fin n → Fin m), Extends f t.1 t.2 P Q → (∀ i, 2*r ≤ dist x (P i)) →
        moment P a < ε → Covered P Q a L (closedBall x ρ) := by
  obtain ⟨C,hc⟩ := RayMomentCap.uniform
  have cp := zero_lt_one.trans_le hc.one
  obtain ⟨δ,dp,ok⟩ := RayMomentRadius.threshold h rp ((total q+1)/r^3 + 1/r^4)
  obtain ⟨L,level⟩ := eventually_atTop.1 ok
  obtain ⟨s,sp,near⟩ := Metric.eventually_nhds_iff.mp (room h.off q dp)
  refine ⟨min (s/2) r,by positivity,allowance r δ C,by unfold allowance; positivity,L,?_⟩
  filter_upwards [ball_mem_nhds (p,q) sp] with t ht
  intro m l inst P Q a f ext gap small y hy crit k high
  have away (i) : r ≤ dist y (P i) := by
    have le : dist y x ≤ r := (mem_closedBall.mp hy).trans (min_le_right ..)
    linarith only [le,gap i,dist_comm y x,dist_triangle x y (P i)]
  have d : dist (t,y) ((p,q),x) < s := by
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨ht,((mem_closedBall.mp hy).trans (min_le_left ..)).trans_lt (half_lt_self sp)⟩
  obtain ⟨j,h₁,b⟩ := near d
  obtain ⟨u,v⟩ := errors hc rp ext away a small
  refine level k high m l P Q a y crit ?_ ?_ away ?_
  · linarith only [j,u,norm_sub_le_norm_sub_add_norm_sub (J P (add Q a) y)
      (J t.1 t.2 y) (J p q x)]
  · linarith only [h₁,v,norm_sub_le_norm_sub_add_norm_sub (H P (add Q a) y)
      (H t.1 t.2 y) (H p q x)]
  rw [retained ext]
  exact add_le_add (div_le_div_of_nonneg_right b.le (by positivity))
    (div_le_div_of_nonneg_right (lt_min_iff.mp small).1.le (by positivity))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentNearby
