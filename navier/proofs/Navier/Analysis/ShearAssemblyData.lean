import Navier.Analysis.ShearJointFourier

/-!
# Integer data of the signed Fourier test

The two tangents at a nonzero wave are ordered by false then true.
The quadratic form uses both triangles, so a positive shift contributes
half its signed numerator to each triangle. The complete mean stays
inside the box for crossing tests but has no matrix coordinates.
-/

namespace Navier.Shear.Joint.Assembly

set_option autoImplicit false

def scale : ℤ := 100000000000

/-- All five fields are in ticks. The slope is the backward derivative
after deducting the two scalar allowances. -/
structure Data where
  w : ℤ
  slope : ℤ
  c : ℤ
  b : ℤ
  z : ℤ

def shifts : Finset Wave := {(0,0,1), (0,1,1), (0,1,0), (0,1,2)}

def sectors : Finset ℤ := {-2,-1,0,1,2}

def transverse : Finset (ℤ × ℤ) := {-3,-2,-1,0,1,2,3} ×ˢ {-3,-2,-1,0,1,2,3}

def core : Finset Wave := sectors ×ˢ transverse

def waves (a : ℤ) : Finset Wave := ({a} ×ˢ transverse).erase 0

abbrev Index := Wave × Bool

def indices (a : ℤ) : Finset Index := waves a ×ˢ Finset.univ

def dot (x y : Wave) : ℤ := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2

def frame (k : Wave) (r : Bool) : Wave :=
  let (a,m,n) := k
  let h := a*a+m*m
  if h = 0 then (if r then (0,1,0) else (1,0,0))
  else if r then (-a*n,-m*n,h) else (-m,a,0)

def direction (d : Wave) : Wave :=
  if d = (0,1,0) then (0,0,1)
  else if d = (0,1,2) then (0,-2,1) else (1,0,0)

def coeff (D : Data) (d : Wave) : ℤ :=
  if d = (0,0,1) then -12 * D.w
  else if d = (0,1,1) then D.c
  else if d = (0,1,0) then D.b else D.z

def charge (D : Data) (d : Wave) : ℤ :=
  if d = (0,0,1) then 6 * D.w
  else if d = (0,1,1) then D.c * 708 / 1000
  else if d = (0,1,0) then -D.b / 2 else -5 * D.z / 2

def crossing (D : Data) (k d : Wave) : ℤ :=
  (if k+d ∈ core then 0 else charge D d) + (if k-d ∈ core then 0 else charge D d)

def diagonal (D : Data) (k : Wave) : ℤ :=
  D.slope + 2 * D.w * dot k k - ∑ d ∈ shifts, crossing D k d

def block (D : Data) (d x y : Wave) : ℤ :=
  (coeff D d / 2) * (dot d x * dot (direction d) y + dot d y * dot (direction d) x)

def forward (D : Data) (i j : Index) : ℤ :=
  ∑ d ∈ shifts, if i.1 + d = j.1 then block D d (frame i.1 i.2) (frame j.1 j.2) else 0

def entry (D : Data) (i j : Index) : ℤ :=
  (if i = j then diagonal D i.1 * dot (frame i.1 i.2) (frame i.1 i.2) else 0) -
    (forward D i j + forward D j i)

theorem entry_symm (D : Data) (i j : Index) : entry D i j = entry D j i := by
  by_cases h : i = j
  · rw [h]
  · simp only [entry, if_neg h, if_neg (Ne.symm h), add_comm (forward D i j)]

def PSD (D : Data) (a : ℤ) : Prop :=
  ∀ x : Index → ℝ, 0 ≤ ∑ i ∈ indices a, ∑ j ∈ indices a, (entry D i j : ℝ) * x i * x j

noncomputable section

/-- Both orientations are included by doubling the positive coefficients.
The maintained shear 12 sin(z) has positive Fourier coefficient -6i. -/
def shear (d : Wave) : Coeff :=
  if d = (0,0,1) then (⟨0,0,0⟩,⟨-12,0,0⟩) else (⟨0,0,0⟩,⟨0,0,0⟩)

def adjoint (c b z : ℝ) (d : Wave) : Coeff :=
  (if d = (0,1,1) then ⟨2*c,0,0⟩
    else if d = (0,1,0) then ⟨0,0,2*b⟩
    else if d = (0,1,2) then ⟨0,-4*z,2*z⟩ else ⟨0,0,0⟩, ⟨0,0,0⟩)

end
end Navier.Shear.Joint.Assembly

/-- info: 'Navier.Shear.Joint.Assembly.entry_symm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Joint.Assembly.entry_symm
