import Mhd.Frontiers.RankOneKypJointDual

/-! Algebraic data for the finite-radius growth certificate. -/

namespace Mhd.RankOneKypGrowthData

open Matrix RankOneKypLowerCertificates RankOneKypCollisionBase
open RankOneKypJointDual RankOneKypJointDualData RankOneKypRecoveryBounds

noncomputable section

theorem sum_fin_six {α : Type*} [AddCommMonoid α] (f : Fin 6 → α) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

theorem sum_fin_seven {α : Type*} [AddCommMonoid α] (f : Fin 7 → α) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private theorem cons_val_five {α : Type*} {n : ℕ} (x : α) (u : Fin (n + 5) → α) :
    vecCons x u 5 = vecHead (vecTail (vecTail (vecTail (vecTail u)))) := rfl

private theorem cons_val_six {α : Type*} {n : ℕ} (x : α) (u : Fin (n + 6) → α) :
    vecCons x u 6 = vecHead (vecTail (vecTail (vecTail (vecTail (vecTail u))))) := rfl

attribute [local simp] sum_fin_six sum_fin_seven cons_val_two cons_val_three cons_val_four
  cons_val_five cons_val_six vecHead vecTail

def sqNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ := ∑ i, v i ^ 2

/-- The retained entries in the order `x, z, w, y, A, B, W`. -/
def coordinates (p : ReducedPoint) : Fin 7 → ℝ := ![p.x, p.z, p.w, p.y, p.A, p.B, p.W]

def displacement (r : Root) (p : ReducedPoint) : Fin 7 → ℝ :=
  coordinates p - coordinates r.point

def distSq (r : Root) (p : ReducedPoint) : ℝ := sqNorm (displacement r p)

theorem distSq_eq (r : Root) (p : ReducedPoint) :
    distSq r p = (p.x - r.x)^2 + (p.z - r.z)^2 + (p.w - r.w)^2 + (p.y - r.y)^2 +
      (p.A - r.A)^2 + (p.B - r.B)^2 + (p.W - r.W)^2 := by
  norm_num [distSq, sqNorm, displacement, coordinates, Root.point]
  ring

/-- The six independent entries with no rescaling of the off-diagonals. -/
def residual (p : ReducedPoint) : Fin 6 → ℝ :=
  ![p.p1 1, p.p2 1, p.p3 1, p.p4 1, p.p14 1, p.p23 1]

def endpoint (p : ReducedPoint) (r : ℝ) : Mat4 :=
  !![p.p1 r, 0, 0, p.p14 r; 0, p.p2 r, p.p23 r, 0;
     0, p.p23 r, p.p3 r, 0; p.p14 r, 0, 0, p.p4 r]

def jacobian (p : ReducedPoint) : Matrix (Fin 6) (Fin 7) ℝ :=
  let c : ℝ := 15 / 4
  !![-4*p.A, 4*p.W-2*c*p.z, 0, 0, -4*p.x, 0, 4*p.z;
      4*p.A, 0, -2*c*p.w, 0, 4*p.x, 0, 0;
      0, -4*p.W, 0, -4*p.B-2*c*p.y, 0, -4*p.y, -4*p.z;
      0, 0, 0, 4*p.B-2*c*p.y, 0, 4*p.y, 0;
      0, 2*p.B-c*p.y, -2*p.A, 2*p.W-c*p.z, -2*p.w, 2*p.z, 2*p.y;
      -2*p.W, 2*p.A, -2*p.B-c*p.y, -c*p.w, 2*p.z, -2*p.w, -2*p.x]

/-- The homogeneous quadratic remainder of the first endpoint. -/
def remainder (h : Fin 7 → ℝ) : Fin 6 → ℝ :=
  let c : ℝ := 15 / 4
  ![4*h 6*h 1-4*h 4*h 0-c*(h 1)^2,
     4*h 4*h 0-c*(h 2)^2,
     -4*h 6*h 1-4*h 5*h 3-c*(h 3)^2,
     4*h 5*h 3-c*(h 3)^2,
     2*h 5*h 1-2*h 4*h 2+2*h 6*h 3-c*h 1*h 3,
     2*h 4*h 1-2*h 5*h 2-2*h 6*h 0-c*h 2*h 3]

/-- The combined weight in physical objective units, with doubled off-diagonals. -/
def weights (r : Root) (i : Fin 6) : ℝ := 128 * r.W * combined r i

def upperWeight : Mat4 :=
  !![6, 0, 0, 7; 0, 6, 6, 0; 0, 6, 183, 0; 7, 0, 0, 119]

def lowerWeight (r : Root) : Mat4 := blockWeight (weights r) - upperWeight

/-- Half the Hessian of the collision Lagrangian in the retained coordinates. -/
def halfHessian (l : Fin 6 → ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  let c : ℝ := 15 / 4
  !![0, 0, 0, 0, 2*(l 0-l 1), 0, l 5;
     0, c*l 0, 0, (c/2)*l 4, -l 5, -l 4, -2*(l 0-l 2);
     0, 0, c*l 1, (c/2)*l 5, l 4, l 5, 0;
     0, (c/2)*l 4, (c/2)*l 5, c*(l 2+l 3), 0, 2*(l 2-l 3), -l 4;
     2*(l 0-l 1), -l 5, l 4, 0, 0, 0, 0;
     0, -l 4, l 5, 2*(l 2-l 3), 0, 0, 0;
     l 5, -2*(l 0-l 2), 0, -l 4, 0, 0, 64]

def ratioPotential (p : ReducedPoint) : ℝ :=
  -96*p.W^2+708*p.W*p.z+256*p.B*p.y-28*p.B*p.z+28*p.A*p.w
    -28*p.W*p.y-24*p.A*p.z+24*p.B*p.w+24*p.W*p.x

theorem endpoint_trace (p : ReducedPoint) (q : ℝ) :
    trace (endpoint p q) = 4 / 5 - (15 / 4) * (p.z ^ 2 + p.w ^ 2 + 2 * p.y ^ 2) := by
  norm_num [trace, endpoint, Fin.sum_univ_four,
    ReducedPoint.p1, ReducedPoint.p2, ReducedPoint.p3, ReducedPoint.p4]
  ring

theorem residual_expansion (r : Root) (p : ReducedPoint) :
    residual p = jacobian r.point *ᵥ displacement r p + remainder (displacement r p) := by
  obtain ⟨h1, h2, h3, h4, h14, h23⟩ := r.zero_entries
  simp only [ReducedPoint.p1, ReducedPoint.p2, ReducedPoint.p3, ReducedPoint.p4,
    ReducedPoint.p14, ReducedPoint.p23, Root.point] at h1 h2 h3 h4 h14 h23
  funext i
  fin_cases i <;>
    norm_num [residual, jacobian, remainder, displacement, coordinates, Root.point, mulVec, dotProduct,
      ReducedPoint.p1, ReducedPoint.p2, ReducedPoint.p3,
      ReducedPoint.p4, ReducedPoint.p14, ReducedPoint.p23] <;>
    first | linear_combination h1 | linear_combination h2 | linear_combination h3 |
      linear_combination h4 | linear_combination h14 | linear_combination h23

private theorem quadratic_pair (l : Fin 6 → ℝ) (h : Fin 7 → ℝ) :
    h ⬝ᵥ (halfHessian l *ᵥ h) = 64 * (h 6)^2 - l ⬝ᵥ remainder h := by
  norm_num [halfHessian, remainder, mulVec, dotProduct]
  ring

private theorem linear_pair (r : Root) (h : Fin 7 → ℝ) :
    weights r ⬝ᵥ (jacobian r.point *ᵥ h) = 128 * r.W * h 6 := by
  obtain ⟨hx, hz, hw, hy, ha, hb, hW⟩ := combined_stationary r
  norm_num [weights, jacobian, Root.point, mulVec, dotProduct]
  linear_combination (128 * r.W) *
    (h 0 * hx + h 1 * hz + h 2 * hw + h 3 * hy + h 4 * ha + h 5 * hb + h 6 * hW)

private theorem trace_residual (l : Fin 6 → ℝ) (p : ReducedPoint) :
    trace (blockWeight l * endpoint p 1) = l ⬝ᵥ residual p := by
  rw [trace_blockWeight]
  norm_num [endpoint, residual, dotProduct]
  ring

private theorem trace_upper_change (p : ReducedPoint) :
    trace (upperWeight * endpoint p p.ρ) - trace (upperWeight * endpoint p 1) =
      (p.ρ-1) * (-96 * p.W^2 - ratioPotential p) := by
  norm_num [upperWeight, endpoint, ratioPotential, trace, mul_apply, vecMul, dotProduct,
    Fin.sum_univ_four,
    ReducedPoint.p1, ReducedPoint.p2, ReducedPoint.p3, ReducedPoint.p4,
    ReducedPoint.p14, ReducedPoint.p23]
  ring

/-- Exact finite change in cost. Both endpoint weights act on the same point. -/
theorem cost_identity (r : Root) (p : ReducedPoint) :
    p.cost - r.point.cost = trace (lowerWeight r * endpoint p 1) +
      trace (upperWeight * endpoint p p.ρ) +
      (displacement r p) ⬝ᵥ (halfHessian (weights r) *ᵥ displacement r p) +
      (p.ρ - 1) * ratioPotential p - 160 * p.W ^ 2 * (p.ρ - 1)^2 := by
  have hh : displacement r p 6 = p.W - r.W := rfl
  rw [lowerWeight, Matrix.sub_mul, trace_sub, trace_residual, residual_expansion r p,
    dotProduct_add, linear_pair, quadratic_pair, hh]
  have h := trace_upper_change p
  simp only [ReducedPoint.cost, Root.point]
  linear_combination -h

end
end Mhd.RankOneKypGrowthData
