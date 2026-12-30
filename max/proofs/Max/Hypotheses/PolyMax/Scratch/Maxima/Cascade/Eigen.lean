import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Frame

/-! # Aligning the insertion with the positive field eigenvalue

A fresh frame is chosen at each step. The two roots of the planar
characteristic polynomial have opposite signs. We keep the normal fixed
and rotate only inside the plane. The gap 4τ < μ also forces the
two negative field eigenvalues to be distinct.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Eigen

open Electrostatics Challenge Filter Topology Offplane Scale Limit Types Frame
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {u w v : Space} {L : Space →L[ℝ] Space} {A B D W μ τ : ℝ}

structure Aligned (L : Space →L[ℝ] Space) (W : ℝ) (u w v : Space) (μ τ : ℝ) : Prop where
  axes : Axes u w v
  pos : 0 < τ
  gap : 4 * τ < μ
  first : L u = μ • u
  second : L w = (-τ) • w
  last : L v = W • v
  sum : W = τ - μ

theorem Aligned.major (h : Aligned L W u w v μ τ) : 0 < μ := by linarith [h.pos,h.gap]

theorem Aligned.flip (h : Aligned L W u w v μ τ) : Aligned L W u w (-v) μ τ :=
  ⟨h.axes.flip,h.pos,h.gap,h.first,h.second,by simp [h.last],h.sum⟩

private theorem values (sign : A * D - B * B < 0) :
    ∃ μ τ : ℝ, 0 < τ ∧ 0 < μ ∧ A + D = μ - τ ∧ (A - μ) * (D - μ) = B * B := by
  let r := Real.sqrt ((A-D)^2 + 4*B^2)
  have nn : 0 ≤ r := Real.sqrt_nonneg _
  have rr : r^2 = (A-D)^2 + 4*B^2 := Real.sq_sqrt (by positivity)
  have big : |A+D| < r := by
    rw [← sq_lt_sq₀ (abs_nonneg _) nn,sq_abs]
    nlinarith
  obtain ⟨lo,hi⟩ := abs_lt.mp big
  refine ⟨(A+D+r)/2,(r-A-D)/2,by linarith,by linarith,by ring,?_⟩
  linear_combination rr / 4

private theorem vector (eq : (A - μ) * (D - μ) = B * B) :
    ∃ x y : ℝ, x^2 + y^2 = 1 ∧ A*x + B*y = μ*x ∧ B*x + D*y = μ*y := by
  by_cases nz : B = 0 ∧ A = μ
  · exact ⟨1,0,by norm_num,by simp [nz.2],by simp [nz.1]⟩
  let r := Real.sqrt (B^2 + (μ-A)^2)
  have pos : 0 < B^2 + (μ-A)^2 := by
    by_contra! bad
    apply nz
    constructor <;> nlinarith [sq_nonneg B,sq_nonneg (μ-A)]
  have rp : 0 < r := Real.sqrt_pos.mpr pos
  have rr : r^2 = B^2 + (μ-A)^2 := Real.sq_sqrt pos.le
  refine ⟨B/r,(μ-A)/r,?_,?_,?_⟩
  · field_simp
    linarith
  · field_simp
    ring
  · field_simp
    linear_combination -eq

theorem align (h : Axes u w v) (hu : L u = A • u + B • w)
    (hw : L w = B • u + D • w) (hv : L v = W • v)
    (tr : LinearMap.trace ℝ Space L.toLinearMap = 0) (sm : Small W L.det) :
    ∃ e f μ τ, Aligned L W e f v μ τ := by
  obtain ⟨det,trace⟩ := h.block hu hw hv
  have sign : A * D - B * B < 0 :=
    neg_of_mul_pos_left (det ▸ sm.2.1) sm.1.le
  obtain ⟨μ,τ,pl,pm,sum,eq⟩ := values sign
  obtain ⟨x,y,sq,ea,eb⟩ := vector eq
  have axes := h.rotate sq
  have first : L (x • u + y • w) = μ • (x • u + y • w) := by
    rw [map_add,map_smul,map_smul,hu,hw]
    linear_combination (norm := module) ea • u + eb • w
  have second : L ((-y) • u + x • w) = (-τ) • ((-y) • u + x • w) := by
    rw [map_add,map_smul,map_smul,hu,hw]
    have ex : -y*A + x*B = τ*y := by linear_combination eb - y*sum
    have ey : -y*B + x*D = -τ*x := by linear_combination x*sum - ea
    linear_combination (norm := module) ex • u + ey • w
  have wt : W = τ - μ := by linarith
  refine ⟨_,_,μ,τ,axes,pl,?_,first,second,hv,wt⟩
  have fac : L.det = μ * τ * (μ-τ) := by
    rw [(axes.diagonal first second hv).1,wt]
    ring
  have lt : τ < μ := by linarith [sm.1]
  apply (ratio pl lt).mp
  rwa [← wt, ← fac]

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s : Space}

theorem normal (away : ∀ i, s ≠ p i) (flat : ∀ i, ⟪v,p i⟫ = 0) (on : ⟪v,s⟫ = 0) :
    linear p q s v = mass p q s • v := by
  have perp (i : Fin n) : ⟪s - p i,v⟫ = 0 := by
    rw [real_inner_comm,inner_sub_right,on,flat,sub_zero]
  rw [linear,fderiv_field away,jacobian_apply,mass,Finset.sum_smul]
  simp [perp,weight]

/-- The test at a true saddle provides all the data needed for the next insertion. -/
theorem position (unit : ‖v‖ = 1) (flat : ∀ i, ⟪v,p i⟫ = 0) (h : Saddle p q s) :
    ∃ u w μ τ, Aligned (linear p q s) (mass p q s) u w v μ τ := by
  obtain ⟨u,w,un,wn,uw,vu,vw,span⟩ := Offplane.frame unit
  have axes : Axes u w v := ⟨un,wn,unit,uw,vu,vw⟩
  have nor := normal (q := q) h.1.1 flat (in_plane flat h.1 h.2.1)
  have sym (a b : Space) : ⟪linear p q s a,b⟫ = ⟪a,linear p q s b⟫ :=
    symmetric_fderiv_field h.1.1 q a b
  have img (a : Space) (ha : ⟪v,a⟫ = 0) : ⟪v,linear p q s a⟫ = 0 := by
    rw [← sym,nor,real_inner_smul_left,ha,mul_zero]
  have hu := span _ (img u vu)
  have hw := span _ (img w vw)
  rw [sym w u,real_inner_comm (linear p q s u) w] at hw
  exact align axes hu hw nor (trace_fderiv_field h.1.1 q) h.2

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Eigen
