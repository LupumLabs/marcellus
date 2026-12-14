import Navier.Semantics.FreeSurfacePrimitive

/-! Direct weak residual identities on the full canonical H2/H1 spaces.
The correction is reconstructed from its derivative and its zero top value.
No residual identity or finite test-space orthogonality is assumed.
-/

namespace Navier.FreeSurface.PiecewiseCharge

open MeasureTheory
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

@[ext] structure Scales where
  h : ℝ
  rho : ℝ
  mu : ℝ
  q2 : ℝ
  R : ℝ
  h_pos : 0 < h
  rho_pos : 0 < rho
  mu_pos : 0 < mu
  q2_pos : 0 < q2
  R_pos : 0 < R

def Scales.Q (p : Scales) : ℝ := p.q2 * p.h^2

theorem Scales.Q_pos (p : Scales) : 0 < p.Q := by
  unfold Scales.Q
  exact mul_pos p.q2_pos (sq_pos_of_pos p.h_pos)

theorem tail_inner (f g : L2) : inner ℝ (Kstar f) g = inner ℝ f (K g) := by
  rw [real_inner_comm, ← Kstar_adjoint, real_inner_comm]

/-- Every clamped H2 test has curvature x, slope Kx and value K(Kx).
Every bottom-zero H1 test has derivative y and value Ky. -/
def poloidalResidual (p : Scales) (c ct : L2) (eta N S : ℝ) (x : L2) : ℝ :=
  (N-p.R*eta) * trace (K x) + S * trace x -
  (p.rho*p.h) * (inner ℝ (K (K ct)) (K (K x)) + inner ℝ (K ct) (K x) / p.Q) -
  (p.mu/p.h) * (4 * inner ℝ (K c) (K x) +
    inner ℝ (c+p.Q • K (K c)) (x+p.Q • K (K x)) / p.Q)

def transverseResidual (p : Scales) (d dt : L2) (g : ℝ) (y : L2) : ℝ :=
  g * trace y - p.q2 * ((p.rho*p.h) * inner ℝ (K dt) (K y) +
    (p.mu/p.h) * (inner ℝ d y + p.Q * inner ℝ (K d) (K y)))

/-- z is the derivative of the continuous correction whose top value is zero. -/
def beta (p : Scales) (c z : L2) (S : ℝ) : L2 :=
  S • one - (p.mu/(p.h*p.Q)) • (c+p.Q • K (K c)) - Kstar z

def alpha (p : Scales) (c ct z : L2) (eta N S : ℝ) : L2 :=
  (N-p.R*eta) • one - (p.rho*p.h/p.Q) • K ct -
  (4*p.mu/p.h) • K c - (p.rho*p.h) • Kstar (K (K ct)) -
  (p.Q*S) • Kstar one + z - p.Q • Kstar (-Kstar z)

def fluxA (p : Scales) (d zB : L2) (g : ℝ) : L2 :=
  g • one - ((p.mu/p.h)*p.q2) • d - Kstar zB

def fluxB (p : Scales) (d dt zB : L2) : L2 :=
  -p.q2 • ((p.rho*p.h) • K dt + ((p.mu/p.h)*p.Q) • K d) + zB

theorem poloidal_all_tests (p : Scales) (c ct z : L2) (eta N S : ℝ) (x : L2) :
    poloidalResidual p c ct eta N S x =
      inner ℝ (alpha p c ct z eta N S) (K x) +
        inner ℝ (beta p c z S) (x+p.Q • K (K x)) := by
  simp only [poloidalResidual, alpha, beta, inner_add_left, inner_sub_left,
    real_inner_smul_left, inner_add_right, inner_smul_right, inner_neg_left,
    tail_inner]
  have one_pair (f : L2) : inner ℝ one f = trace f := rfl
  simp only [one_pair]
  field_simp [ne_of_gt p.h_pos, ne_of_gt p.Q_pos]
  ring

theorem transverse_all_tests (p : Scales) (d dt zB : L2) (g : ℝ) (y : L2) :
    transverseResidual p d dt g y =
      inner ℝ (fluxA p d zB g) y + inner ℝ (fluxB p d dt zB) (K y) := by
  simp only [transverseResidual, fluxA, fluxB, inner_add_left, inner_sub_left,
    real_inner_smul_left, tail_inner]
  change _ = g * trace y - _ - _ + (_ + _)
  ring

def poloidalDissipation (p : Scales) (x : L2) : ℝ :=
  (p.mu/p.h) * (4*‖K x‖^2 + ‖x+p.Q • K (K x)‖^2/p.Q)

def transverseDissipation (p : Scales) (y : L2) : ℝ :=
  (p.mu/p.h)*p.q2 * (‖y‖^2+p.Q*‖K y‖^2)

def deltaW2 (p : Scales) (c ct z : L2) (eta N S : ℝ) : ℝ :=
  (p.h/p.mu) * (‖alpha p c ct z eta N S‖^2/4+p.Q*‖beta p c z S‖^2)

def deltaB2 (p : Scales) (d dt zB : L2) (g : ℝ) : ℝ :=
  p.h/(p.mu*p.q2) * (‖fluxA p d zB g‖^2+‖fluxB p d dt zB‖^2/p.Q)

theorem weighted_pair_cauchy (a b u v : L2) (w : ℝ) (hw : 0 < w) :
    (inner ℝ a u + inner ℝ b v)^2 ≤
      (‖a‖^2+w*‖b‖^2)*(‖u‖^2+‖v‖^2/w) := by
  have bound : |inner ℝ a u+inner ℝ b v| ≤ ‖a‖*‖u‖+‖b‖*‖v‖ :=
    (abs_add_le _ _).trans
      (add_le_add (abs_real_inner_le_norm a u) (abs_real_inner_le_norm b v))
  have squared := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr bound
  rw [sq_abs] at squared
  apply squared.trans
  apply (mul_le_mul_iff_right₀ hw).mp
  field_simp
  nlinarith [sq_nonneg (‖a‖*‖v‖-w*‖b‖*‖u‖)]

theorem poloidal_dual_bound (p : Scales) (c ct z : L2) (eta N S : ℝ) (x : L2) :
    (poloidalResidual p c ct eta N S x)^2 ≤
      deltaW2 p c ct z eta N S * poloidalDissipation p x := by
  rw [poloidal_all_tests]
  have h := weighted_pair_cauchy (alpha p c ct z eta N S) (beta p c z S)
    (K x) (x+p.Q • K (K x)) (4*p.Q) (by positivity [p.Q_pos])
  convert h using 1
  unfold deltaW2 poloidalDissipation
  field_simp [ne_of_gt p.h_pos, ne_of_gt p.mu_pos, ne_of_gt p.Q_pos]

theorem transverse_dual_bound (p : Scales) (d dt zB : L2) (g : ℝ) (y : L2) :
    (transverseResidual p d dt g y)^2 ≤
      deltaB2 p d dt zB g * transverseDissipation p y := by
  rw [transverse_all_tests]
  have h' := weighted_pair_cauchy (fluxB p d dt zB) (fluxA p d zB g)
    (K y) y p.Q p.Q_pos
  rw [add_comm] at h'
  convert h' using 1
  unfold deltaB2 transverseDissipation
  field_simp [ne_of_gt p.h_pos, ne_of_gt p.mu_pos, ne_of_gt p.q2_pos,
    ne_of_gt p.Q_pos]
  ring

theorem deltaW2_nonneg (p : Scales) (c ct z : L2) (eta N S : ℝ) :
    0 ≤ deltaW2 p c ct z eta N S := by
  unfold deltaW2
  positivity [p.h_pos, p.mu_pos, p.Q_pos]

theorem deltaB2_nonneg (p : Scales) (d dt zB : L2) (g : ℝ) :
    0 ≤ deltaB2 p d dt zB g := by
  unfold deltaB2
  positivity [p.h_pos, p.mu_pos, p.q2_pos, p.Q_pos]

theorem poloidalDissipation_nonneg (p : Scales) (x : L2) :
    0 ≤ poloidalDissipation p x := by
  unfold poloidalDissipation
  positivity [p.mu_pos,p.h_pos,p.Q_pos]

theorem transverseDissipation_nonneg (p : Scales) (y : L2) :
    0 ≤ transverseDissipation p y := by
  unfold transverseDissipation
  positivity [p.mu_pos,p.h_pos,p.q2_pos,p.Q_pos]

/-- Finite orthogonal blocks aggregate by their squared dual bounds. -/
theorem sum_dual_bound {ι : Type*} [Fintype ι] (r d a : ι → ℝ)
    (hd : ∀ i,0 ≤ d i) (ha : ∀ i,0 ≤ a i)
    (hr : ∀ i,(r i)^2 ≤ d i*a i) :
    (∑ i,r i)^2 ≤ (∑ i,d i)*(∑ i,a i) := by
  classical
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => hd i) (fun i _ => ha i) (fun i _ => hr i)

end
end Navier.FreeSurface.PiecewiseCharge
