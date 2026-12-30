import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcVariation

/-! # Four powers of the parameter and three signed moments

The first variation of the potential on the entire arc is a single
quadratic times a common physical denominator. Its negative tangent
derivative gives the polynomial below even for a curved arc in space.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcTerms

open Electrostatics BranchArcFrame BranchArcTangent BranchCircleInverse
open BranchCircleMove BranchCircleVariation Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e v : Space} {a b : ℝ}

def charge (p : Fin n → Space) (x : Space) (d : Data n) :=
  ∑ i, d.2 i / dist x (p i)

def offset (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (d : Data n) :=
  ∑ i, weight p q x i * ⟪x-p i,d.1 i⟫

def shift (p : Fin n → Space) (q : Fin n → ℝ) (x y : Space) (d : Data n) :=
  ∑ i, weight p q x i * ⟪y,d.1 i⟫

def poly (v : Space) (a b t u w z : ℝ) :=
  3*S v a b t*(u+w*t+z*t^2) -
    2*N v a b t*(w+2*(z-‖v‖^2*u)*t-‖v‖^2*w*t^2)

def den (v : Space) (a b t : ℝ) :=
  2*H v t*BranchArcFrame.scale v a b t^5*(1-‖v‖^2*t^2)

private theorem clear (r D h k s f q z j y : ℝ) (rp : 0<r) (dp : 0<D)
    (hp : 0<h) (eq : D^2 = k/h) :
    2*h*D^5 * (f / (r*D)^3 * (s*r^2/2) - q / (r*D)^3 * z +
      3*q / (r*D)^5 * (j+h⁻¹*y) * (s*r^2/2)) =
      s*k*(f/r) - 2*k*(q/r^3*z) + 3*s*(h*(q/r^3*j)+q/r^3*y) := by
  rw [← (eq_div_iff hp.ne').mp eq]
  field_simp

private theorem atom_eq (h : Frame p x e v a b) (t : ℝ) (d : Data n)
    (i : Fin n) :
    2*H v t*BranchArcFrame.scale v a b t^5*
      atom (p i) (q i) (point x e v t) (T e v t) (d.1 i) (d.2 i) =
      S v a b t*N v a b t*(d.2 i/dist x (p i)) -
      2*N v a b t*((1-‖v‖^2*t^2)*(weight p q x i*⟪e,d.1 i⟫) +
        2*t*(weight p q x i*⟪v,d.1 i⟫)) +
      3*S v a b t*(H v t*(weight p q x i*⟪x-p i,d.1 i⟫) +
        t*(weight p q x i*⟪e,d.1 i⟫)+t^2*(weight p q x i*⟪v,d.1 i⟫)) := by
  have xeq : ⟪point x e v t-p i,d.1 i⟫ =
      ⟪x-p i,d.1 i⟫ + (H v t)⁻¹*(t*⟪e,d.1 i⟫+t^2*⟪v,d.1 i⟫) := by
    rw [point,add_sub_right_comm,inner_add_left,step,real_inner_smul_left,
      inner_add_left,real_inner_smul_left,real_inner_smul_left]
  rw [atom,scaled h,sample h,xeq,clear _ _ _ _ _ _ _ _ _ _
    (dist_pos.mpr (off h i)) (pos h t) (Hpos v t) (square h t)]
  rw [T,inner_add_left,real_inner_smul_left,real_inner_smul_left,weight]
  ring

theorem formula (h : Frame p x e v a b) (q : Fin n → ℝ) (d : Data n) (t : ℝ) :
    2*H v t*BranchArcFrame.scale v a b t^5*motion p q (point x e v t) (T e v t) d =
      poly v a b t (charge p x d+offset p q x d)
        (a*charge p x d+shift p q x e d)
        ((b+‖v‖^2)*charge p x d+‖v‖^2*offset p q x d+shift p q x v d) := by
  rw [motion,mul_sum]
  simp only [atom_eq h,sum_add_distrib,sum_sub_distrib,← mul_sum]
  unfold poly charge shift offset N S H
  ring

theorem identity [NeZero n] {L M : ℕ} {C : BranchChartLine.Param p q x e L M}
    (D : Chart C) (h : Frame p x e v a b) (zero : ∑ i, weight p q x i = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ d : Data n, den v a b t*variation D d (axial v t) =
      poly v a b t (charge p x d+offset p q x d)
        (a*charge p x d+shift p q x e d)
        ((b+‖v‖^2)*charge p x d+‖v‖^2*offset p q x d+shift p q x v d) := by
  filter_upwards [BranchArcVariation.identity D h zero] with t ht
  intro d
  rw [den,mul_assoc,ht,formula h]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcTerms
