import Navier.Analysis.ShearAssemblyData

/-!
# Real form of the four signed shifts

Remove i^m from the physical coefficient. For steps with transverse
increment one, the receiving mode absorbs the derivative's factor i.
For the vertical shear it is the imaginary Fourier coefficient that
cancels i. No reality symmetry is required of the trial field.
-/

namespace Navier.Shear.Joint.Assembly

set_option autoImplicit false
noncomputable section

def Scalar (D : Data) : Prop :=
  ∀ d ∈ shifts, 2 ∣ coeff D d ∧ 0 ≤ charge D d ∧
    dot d d * dot (direction d) (direction d) * coeff D d ^ 2 ≤ (2 * charge D d)^2

def field (D : Data) := adjoint (D.c / (scale:ℝ)) (D.b / (scale:ℝ)) (D.z / (scale:ℝ))
def price (D : Data) := D.w / (scale:ℝ)
def fee (D : Data) (d : Wave) := charge D d / (scale:ℝ)

theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

private def scaled (d : Wave) (t : ℝ) : Mode := ⟨t*d.1,t*d.2.1,t*d.2.2⟩

private def polarized (d : Wave) (t : ℝ) : Coeff :=
  if d.2.1 = 0 then (⟨0,0,0⟩, scaled (direction d) (-t))
  else (scaled (direction d) t, ⟨0,0,0⟩)

private theorem combined (D : Data) (d : Wave) (hd : d ∈ shifts) :
    combine (field D d) (shear d) (2 * price D) =
      polarized d (2 * coeff D d / (scale:ℝ)) := by
  simp only [shifts, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl <;>
    norm_num [combine, difference, field, adjoint, price, shear, polarized, scaled, direction, coeff]
      <;> ring_nf
  simp

private theorem scaled_dot (d k : Wave) (t : ℝ) :
    (scaled d t).dot k = t * dot d k := by
  unfold scaled Mode.dot dot
  push_cast
  ring

private theorem scaled_mass (d : Wave) (t : ℝ) :
    (scaled d t).mass = t^2 * dot d d := by
  unfold scaled Mode.mass dot
  push_cast
  ring

private theorem weight_dot (k : Wave) : weight k = (dot k k : ℝ) := by
  unfold weight dot
  push_cast
  ring

theorem charges (D : Data) (h : Scalar D) (d : Wave) (hd : d ∈ shifts) :
    0 ≤ fee D d ∧ Polarized d (combine (field D d) (shear d) (2 * price D)) (fee D d) := by
  obtain ⟨_, hn, hc⟩ := h d hd
  have ortho : dot (direction d) d = 0 := by
    simp only [shifts, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide
  have cap : weight d * ((2 * coeff D d / (scale:ℝ)) ^ 2 * dot (direction d) (direction d)) ≤
      (4 * fee D d)^2 := by
    have bound : (dot d d : ℝ) * dot (direction d) (direction d) * (coeff D d : ℝ)^2 ≤
        (2 * (charge D d : ℝ))^2 := by exact_mod_cast hc
    rw [weight_dot, fee]
    have hs := scale_pos
    field_simp
    linarith only [bound]
  refine ⟨div_nonneg (by exact_mod_cast hn) scale_pos.le, ?_⟩
  rw [combined D d hd, polarized]
  split
  · right
    simp only [scaled_dot, ortho, Int.cast_zero, mul_zero, scaled_mass, neg_sq]
    exact ⟨trivial,trivial,cap⟩
  · left
    simp only [scaled_dot, ortho, Int.cast_zero, mul_zero, scaled_mass]
    exact ⟨trivial,trivial,cap⟩

private def flip (q : Mode) : Mode := ⟨-q.u,-q.v,-q.w⟩

private def component (m : ℤ) (x : Coeff) : Mode :=
  if m % 4 = 0 then x.1 else if m % 4 = 1 then x.2
  else if m % 4 = 2 then flip x.1 else flip x.2

/-- The two copies use offsets zero (real) and one (imaginary). -/
def copy (s : ℤ) (f : Wave → Coeff) (k : Wave) := component (k.2.1+s) (f k)

private theorem flip_dot (x : Mode) (d : Wave) : (flip x).dot d = -x.dot d := by
  unfold flip Mode.dot
  ring

theorem copy_dot (s : ℤ) (f : Wave → Coeff) (k : Wave) (h : Admissible k (f k)) :
    (copy s f k).dot k = 0 := by
  unfold copy component
  split_ifs <;> simp [flip_dot, h.1, h.2.1]

private theorem residues (m : ℤ) :
    (m % 4 = 0 ∧ (m+1) % 4 = 1) ∨ (m % 4 = 1 ∧ (m+1) % 4 = 2) ∨
    (m % 4 = 2 ∧ (m+1) % 4 = 3) ∨ (m % 4 = 3 ∧ (m+1) % 4 = 0) := by omega

theorem copy_mass (f : Wave → Coeff) (k : Wave) :
    (copy 0 f k).mass + (copy 1 f k).mass = mass (f k) := by
  rcases residues k.2.1 with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;>
    norm_num [copy, component, a, b, mass, flip, Mode.mass] <;> ring

def numerator (d : Wave) (x y : Mode) :=
  x.dot d * y.dot (direction d) + y.dot d * x.dot (direction d)

private theorem neg_left (d : Wave) (x y : Mode) :
    numerator d (flip x) y = -numerator d x y := by
  simp only [numerator, flip_dot]
  ring

private theorem neg_right (d : Wave) (x y : Mode) :
    numerator d x (flip y) = -numerator d x y := by
  simp only [numerator, flip_dot]
  ring

private theorem component_two (m : ℤ) (x : Coeff) :
    component (m+1+1) x = flip (component m x) := by
  have h : (m+1+1)%4 = (m%4 + 2)%4 := by omega
  rcases residues m with ⟨a,_⟩ | ⟨a,_⟩ | ⟨a,_⟩ | ⟨a,_⟩ <;>
    norm_num [component, h, a, flip]

private theorem unrotate (d : Wave) (hd : d ∈ shifts) (x y : Coeff) (m : ℤ) :
    numerator d (component m x) (component (m+d.2.1) y) +
      numerator d (component (m+1) x) (component (m+d.2.1+1) y) =
    if d.2.1 = 0 then numerator d x.1 y.1 + numerator d x.2 y.2
    else numerator d x.1 y.2 - numerator d x.2 y.1 := by
  have h : d.2.1 = 0 ∨ d.2.1 = 1 := by
    simp only [shifts, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide
  rcases h with e | e
  · rw [e, add_zero, if_pos rfl]
    rcases residues m with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;>
      norm_num [component, a, b, neg_left, neg_right] <;> ring
  · rw [e, component_two, if_neg (one_ne_zero)]
    rcases residues m with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;>
      norm_num [component, a, b, neg_left, neg_right] <;> ring

private theorem scaled_sym (d : Wave) (t : ℝ) (x y : Mode) :
    sym d (scaled (direction d) t) x y = t * numerator d x y / 2 := by
  have hp (q : Mode) : Hill.pair (scaled (direction d) t) q = t * q.dot (direction d) := by
    unfold Hill.pair scaled Mode.dot
    ring
  rw [sym, hp, hp, numerator]
  ring

private theorem phase_edge (d : Wave) (t : ℝ) (x y : Coeff) :
    edge d (polarized d t) x y = t / 2 *
      (if d.2.1 = 0 then numerator d x.1 y.1 + numerator d x.2 y.2
        else numerator d x.1 y.2 - numerator d x.2 y.1) := by
  have hz (u v : Mode) : sym d ⟨0,0,0⟩ u v = 0 := by simp [sym, Hill.pair]
  unfold edge polarized
  split <;> simp only [scaled_sym, hz] <;> ring

theorem gauge (D : Data) (f : Wave → Coeff) (k d : Wave) (hd : d ∈ shifts) :
    (scale:ℝ) * joint (field D) shear (price D) d (f k) (f (k+d)) =
      (coeff D d : ℝ) * (numerator d (copy 0 f k) (copy 0 f (k+d)) +
        numerator d (copy 1 f k) (copy 1 f (k+d))) := by
  rw [joint_eq, combined D d hd, phase_edge, ← unrotate d hd _ _ k.2.1]
  simp only [copy, Prod.snd_add, Prod.fst_add, add_zero]
  have hs := scale_pos
  field_simp

end
end Navier.Shear.Joint.Assembly

/-- info: 'Navier.Shear.Joint.Assembly.gauge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Joint.Assembly.gauge

/-- info: 'Navier.Shear.Joint.Assembly.charges' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Joint.Assembly.charges
