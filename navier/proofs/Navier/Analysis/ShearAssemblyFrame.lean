import Navier.Analysis.ShearAssemblyData

/-!
# Solenoidal coordinates for both real copies of the core matrix

A vertical partial mean uses both horizontal tangents. Elsewhere the
horizontal projection has positive squared length, so the solenoidal
constraint recovers the longitudinal part from the vertical component.
-/

namespace Navier.Shear.Joint.Assembly

set_option autoImplicit false
noncomputable section

private def linear (x y : Wave) (s t : ℝ) : Mode :=
  ⟨x.1*s + y.1*t, x.2.1*s + y.2.1*t, x.2.2*s + y.2.2*t⟩

def realize (x : Index → ℝ) (k : Wave) :=
  linear (frame k false) (frame k true) (x (k,false)) (x (k,true))

def coordinates (f : Wave → Mode) (i : Index) : ℝ :=
  let (a,m,_) := i.1
  let q := f i.1
  let h := a*a+m*m
  if h = 0 then (if i.2 then q.v else q.u)
  else if i.2 then q.w / h else (-m*q.u + a*q.v) / h

theorem span {k : Wave} (f : Wave → Mode) (hk : k ≠ 0) (hf : (f k).dot k = 0) :
    realize (coordinates f) k = f k := by
  obtain ⟨a,m,n⟩ := k
  unfold realize coordinates
  generalize f (a,m,n) = q at *
  obtain ⟨u,v,w⟩ := q
  simp only [Mode.dot] at hf
  by_cases h : a*a + m*m = 0
  · have ha : a = 0 := by nlinarith
    have hm : m = 0 := by nlinarith
    subst a m
    have hn : n ≠ 0 := fun e => hk (by rw [e]; rfl)
    simp [hn] at hf
    simp [frame, linear, hf]
  · have hh : (a:ℝ)*a + (m:ℝ)*m ≠ 0 := by exact_mod_cast h
    simp only [frame, h, if_false, Bool.false_eq_true, if_true, linear, Mode.mk.injEq]
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hh]
      linear_combination - (a:ℝ) * hf
    · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hh]
      linear_combination - (m:ℝ) * hf
    · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hh]
      ring

/-- Both columns have positive squared length and are tangent, including
on the vertical axis where the usual horizontal formula degenerates. -/
theorem frame_tangent (k : Wave) (r : Bool) :
    dot (frame k r) k = 0 ∧ 0 < dot (frame k r) (frame k r) := by
  obtain ⟨a,m,n⟩ := k
  by_cases h : a*a + m*m = 0
  · have ha : a = 0 := by nlinarith
    have hm : m = 0 := by nlinarith
    subst a m
    cases r <;> norm_num [frame, dot]
  have hp : 0 < a*a + m*m := lt_of_le_of_ne (by nlinarith) (Ne.symm h)
  cases r <;> simp only [frame, h, if_false, if_true, Bool.false_eq_true, dot]
  · exact ⟨by ring, by nlinarith⟩
  · exact ⟨by ring, add_pos_of_nonneg_of_pos (by nlinarith) (mul_pos hp hp)⟩

theorem orthogonal (k : Wave) : dot (frame k false) (frame k true) = 0 := by
  obtain ⟨a,m,n⟩ := k
  simp only [frame, Bool.false_eq_true, if_false, if_true]
  split <;> simp only [dot] <;> ring

private theorem linear_mass (x y : Wave) (s t : ℝ) (h : dot x y = 0) :
    (linear x y s t).mass = (dot x x : ℝ) * s * s + (dot y y : ℝ) * t * t := by
  have hc : (dot x y : ℝ) = 0 := by exact_mod_cast h
  simp only [Mode.mass, linear, dot] at hc ⊢
  push_cast at hc ⊢
  linear_combination 2*s*t * hc

theorem realize_mass (x : Index → ℝ) (k : Wave) :
    (realize x k).mass = ∑ r : Bool, (dot (frame k r) (frame k r) : ℝ) * x (k,r) * x (k,r) := by
  rw [realize, linear_mass _ _ _ _ (orthogonal k), Fintype.sum_bool, add_comm]

private theorem linear_dot (x y : Wave) (s t : ℝ) (d : Wave) :
    (linear x y s t).dot d = (dot d x : ℝ)*s + (dot d y : ℝ)*t := by
  unfold linear dot Mode.dot
  push_cast
  ring

/-- One positive shift, summed over both tangents. The integer division
comes before multiplication and is exact by the evenness hypothesis. -/
theorem realize_block (D : Data) (d k l : Wave) (x : Index → ℝ) (he : 2 ∣ coeff D d) :
    2 * (∑ r : Bool, ∑ s : Bool, (block D d (frame k r) (frame l s) : ℝ) * x (k,r) * x (l,s)) =
    (coeff D d : ℝ) * ((realize x k).dot d * (realize x l).dot (direction d) +
      (realize x l).dot d * (realize x k).dot (direction d)) := by
  have even : (coeff D d : ℝ) = 2 * ((coeff D d / 2 : ℤ) : ℝ) := by
    exact_mod_cast (Int.mul_ediv_cancel' he).symm
  simp only [Fintype.sum_bool, block, Int.cast_mul, Int.cast_add, realize, linear_dot, even]
  ring

end
end Navier.Shear.Joint.Assembly

/-- info: 'Navier.Shear.Joint.Assembly.span' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Joint.Assembly.span

/-- info: 'Navier.Shear.Joint.Assembly.frame_tangent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Joint.Assembly.frame_tangent

/-- info: 'Navier.Shear.Joint.Assembly.realize_block' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Joint.Assembly.realize_block
