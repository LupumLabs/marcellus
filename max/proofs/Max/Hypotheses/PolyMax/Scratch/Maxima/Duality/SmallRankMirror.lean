import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankMap

/-! # Classification of the exceptional force maps

An orientation-reversing map of the four unit forces must be reflection
in the vertical axis. The four sites then lie on the perpendicular bisector
of the observations. The argument includes sites on the observation line.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankMirror

open Jet SmallRankMap
set_option autoImplicit false
noncomputable section

variable {M : Mat} {z z' z'' : V} {t u : ℝ}

private theorem axial_ratio (h : Law M z t) (hc : M.c = 0) (hz : z.2 = 0) :
    t ^ 4 * M.a ^ 2 = 1 := by
  have ne := h.away
  rw [hz,zero_pow (by decide : 2 ≠ 0),add_zero] at ne
  apply mul_right_cancel₀ ne.ne'
  have eq := SmallRankMap.norm h
  rw [hz,hc] at eq
  linear_combination eq

theorem axial (h : Law M z t) (k : Law M z' u) (hc : M.c = 0)
    (hz : z.2 = 0) (hz' : z'.2 = 0) : z = z' := by
  have ht := axial_ratio h hc hz
  have hu := axial_ratio k hc hz'
  have ne : M.a ^ 2 ≠ 0 := right_ne_zero_of_mul (ht.trans_ne one_ne_zero)
  have eq := (pow_left_inj₀ h.pos.le k.pos.le (by decide : 4 ≠ 0)).mp
    (mul_right_cancel₀ ne (ht.trans hu.symm))
  subst u
  have l : (1 - t^3 * M.a) * z.1 = 1 := by
    have e := h.first
    rw [hz] at e
    linear_combination e
  have r : (1 - t^3 * M.a) * z'.1 = 1 := by
    have e := k.first
    rw [hz'] at e
    linear_combination e
  exact Prod.ext (mul_left_cancel₀ (left_ne_zero_of_mul (l.trans_ne one_ne_zero))
    (l.trans r.symm)) (hz.trans hz'.symm)

theorem scale (h : Law M z t) (hc : M.c = 0) (hz : z.2 ≠ 0) :
    t ^ 3 * M.d = 1 := by
  apply mul_right_cancel₀ hz
  have e := h.second
  rw [hc] at e
  linear_combination -e

theorem common (h : Law M z t) (k : Law M z' u) (hc : M.c = 0)
    (hz : z.2 ≠ 0) (hz' : z'.2 ≠ 0) : t = u := by
  have ht := scale h hc hz
  have hu := scale k hc hz'
  have ne : M.d ≠ 0 := right_ne_zero_of_mul (ht.trans_ne one_ne_zero)
  exact (pow_left_inj₀ h.pos.le k.pos.le (by decide : 3 ≠ 0)).mp
    (mul_right_cancel₀ ne (ht.trans hu.symm))

private theorem line (h : Law M z t) :
    (1 - t^3*M.a) * z.1 = 1 + (t^3*M.b) * z.2 := by
  linear_combination h.first

private theorem poly {l r : ℝ} (h : Law M z t) (line : l * z.1 = 1 + r * z.2) :
    (1-t^2)*(r^2+l^2)*z.2^2 + (2*r*(1-t^2-l))*z.2 + (1-t^2-2*l+l^2) = 0 := by
  linear_combination l^2 * h.dist - ((1-t^2)*(l*z.1+1+r*z.2)-2*l) * line

private theorem three {a b c x y z : ℝ}
    (hx : a*x^2 + b*x + c = 0) (hy : a*y^2 + b*y + c = 0)
    (hz : a*z^2 + b*z + c = 0) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    a = 0 := by
  have eq : a * ((x-y)*(x-z)*(y-z)) = 0 := by
    linear_combination (y-z)*hx + (z-x)*hy + (x-y)*hz
  exact (mul_eq_zero.mp eq).resolve_right
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr xy) (sub_ne_zero.mpr xz)) (sub_ne_zero.mpr yz))

private theorem ordinate (h : Law M z t) (k : Law M z' t)
    (hl : 1 - t^3*M.a ≠ 0) (ne : z ≠ z') : z.2 ≠ z'.2 := by
  intro eq
  apply ne
  refine Prod.ext (mul_left_cancel₀ hl ?_) eq
  rw [line h,line k,eq]

/-- Three distinct off-axis sites determine the reflection. -/
theorem reflection (h : Law M z t) (k : Law M z' t) (g : Law M z'' t)
    (hc : M.c = 0) (hd : det M < 0) (hz : z.2 ≠ 0)
    (n₁ : z ≠ z') (n₂ : z ≠ z'') (n₃ : z' ≠ z'') :
    M.a = -1 ∧ M.b = 0 ∧ M.d = 1 := by
  have td := scale h hc hz
  have d : 0 < M.d :=
    pos_of_mul_pos_right (td.trans_gt one_pos) (pow_nonneg h.pos.le 3)
  have a : M.a < 0 := by
    apply neg_of_mul_neg_left _ d.le
    simpa [det,hc] using hd
  have l : 0 < 1 - t^3*M.a :=
    sub_pos.mpr ((mul_neg_of_pos_of_neg (pow_pos h.pos 3) a).trans one_pos)
  have neq := ordinate h k l.ne' n₁
  have eq := three (poly h (line h)) (poly k (line k)) (poly g (line g)) neq
    (ordinate h g l.ne' n₂) (ordinate k g l.ne' n₃)
  have tz : t = 1 := by
    have r : 0 < (t^3*M.b)^2 + (1-t^3*M.a)^2 := by positivity
    have sq := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right r.ne')
    exact (sq_eq_sq₀ h.pos.le zero_le_one).mp (by simpa using sq.symm)
  subst t
  have hx : z.1 = 1/2 := by linarith only [h.dist]
  have kx : z'.1 = 1/2 := by linarith only [k.dist]
  have f := h.first
  have g := k.first
  rw [hx] at f
  rw [kx] at g
  have b : M.b = 0 := by
    apply (mul_eq_zero.mp (show M.b * (z.2-z'.2) = 0 by linarith only [f,g])).resolve_right
    exact sub_ne_zero.mpr neq
  refine ⟨?_,b,by simpa using td⟩
  rw [b] at f
  linarith

private theorem choose_three (f : Fin 4 → ℝ) (one : ∀ i j, f i = 0 → f j = 0 → i = j) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ f i ≠ 0 ∧ f j ≠ 0 ∧ f k ≠ 0 := by
  have other {i j} (h : f i = 0) (ne : i ≠ j) : f j ≠ 0 := fun z => ne (one i j h z)
  by_cases a : f 0 = 0
  · exact ⟨1,2,3,by decide,by decide,by decide,
      other a (by decide),other a (by decide),other a (by decide)⟩
  by_cases b : f 1 = 0
  · exact ⟨0,2,3,by decide,by decide,by decide,a,other b (by decide),other b (by decide)⟩
  by_cases c : f 2 = 0
  · exact ⟨0,1,3,by decide,by decide,by decide,a,b,other c (by decide)⟩
  exact ⟨0,1,2,by decide,by decide,by decide,a,b,c⟩

theorem classify {p : Fin 4 → V} {r : Fin 4 → ℝ}
    (inj : Function.Injective p) (h : ∀ i, Law M (p i) (r i)) (hd : det M < 0) :
    M.a = -1 ∧ M.b = 0 ∧ M.c = 0 ∧ M.d = 1 := by
  have hc := triangular inj h hd.ne
  obtain ⟨i,j,k,ij,ik,jk,hi,hj,hk⟩ := choose_three (fun i => (p i).2)
    (fun i j f g => inj (axial (h i) (h j) hc f g))
  have eqj := common (h i) (h j) hc hi hj
  have eqk := common (h i) (h k) hc hi hk
  obtain ⟨a,b,d⟩ := reflection (h i) (z' := p j) (z'' := p k)
    (by rw [eqj]; exact h j) (by rw [eqk]; exact h k) hc hd hi
    (inj.ne ij) (inj.ne ik) (inj.ne jk)
  exact ⟨a,b,hc,d⟩

/-- Every exceptional site lies on the perpendicular bisector of the observations. -/
theorem mirror {p : Fin 4 → V} {r : Fin 4 → ℝ}
    (inj : Function.Injective p) (h : ∀ i, Law M (p i) (r i)) (hd : det M < 0) (i : Fin 4) :
    r i = 1 ∧ (p i).1 = 1/2 := by
  obtain ⟨a,b,c,d⟩ := classify inj h hd
  have h₀ := SmallRankMap.norm (h i)
  rw [a,b,c,d] at h₀
  have ht : r i = 1 := by
    apply (pow_left_inj₀ (h i).pos.le zero_le_one (by decide : 4 ≠ 0)).mp
    apply mul_right_cancel₀ (h i).away.ne'
    simpa using h₀
  have eq := (h i).dist
  rw [ht] at eq
  exact ⟨ht,by linarith⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankMirror
