import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Mhd.CurrentCondensation

open Matrix

variable {Face Curl Velocity R : Type*}
  [Fintype Face] [Fintype Curl] [Fintype Velocity] [CommRing R]

/-- Local responses to the trace and to the motional source. -/
structure LocalResponses (H : Matrix Curl Curl R) (B : Matrix Curl Face R)
    (G : Matrix Curl Velocity R) (f : Face → R) (u : Velocity → R) where
  trace : Curl → R
  source : Curl → R
  trace_eq : H *ᵥ trace = B *ᵥ f
  source_eq : H *ᵥ source = G *ᵥ u

variable {H : Matrix Curl Curl R} {B : Matrix Curl Face R}
  {G : Matrix Curl Velocity R} {f : Face → R} {u : Velocity → R}

/-- Back-substitution includes both local responses. -/
def LocalResponses.current (r : LocalResponses H B G f u) : Curl → R :=
  r.source - r.trace

theorem LocalResponses.curl_equation (r : LocalResponses H B G f u) :
    B *ᵥ f + H *ᵥ r.current = G *ᵥ u := by
  rw [LocalResponses.current, mulVec_sub, r.source_eq, r.trace_eq]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

private theorem transpose_pairing {rows cols : Type*} [Fintype rows] [Fintype cols]
    (A : Matrix rows cols R) (x : cols → R) (y : rows → R) :
    x ⬝ᵥ (Aᵀ *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

private theorem response_pairing (h : Hᵀ = H) (r : LocalResponses H B G f u) :
    f ⬝ᵥ (Bᵀ *ᵥ r.source) = r.trace ⬝ᵥ (G *ᵥ u) := by
  calc
    _ = r.source ⬝ᵥ (B *ᵥ f) := transpose_pairing B f r.source
    _ = r.source ⬝ᵥ (H *ᵥ r.trace) := by rw [r.trace_eq]
    _ = r.trace ⬝ᵥ (H *ᵥ r.source) := by
      simpa only [h] using transpose_pairing H r.source r.trace
    _ = _ := by rw [r.source_eq]

/-- Trace energy and local source heat recover the work of the full current. -/
theorem heat_after_elimination (Hff : Matrix Face Face R) (h : Hᵀ = H)
    (r : LocalResponses H B G f u) :
    f ⬝ᵥ (Hff *ᵥ f + Bᵀ *ᵥ r.current) + r.current ⬝ᵥ (B *ᵥ f + H *ᵥ r.current) =
      f ⬝ᵥ (Hff *ᵥ f - Bᵀ *ᵥ r.trace) + r.source ⬝ᵥ (G *ᵥ u) := by
  rw [r.curl_equation]
  simp only [LocalResponses.current, mulVec_sub, dotProduct_add, dotProduct_sub, sub_dotProduct]
  rw [response_pairing h r]
  ring

/-- The trace part of the scatter is adjoint to the condensed source lift. -/
theorem trace_force_adjoint (Gf : Matrix Face Velocity R) (h : Hᵀ = H)
    (r : LocalResponses H B G f u) :
    u ⬝ᵥ (Gfᵀ *ᵥ f - Gᵀ *ᵥ r.trace) =
      f ⬝ᵥ (Gf *ᵥ u - Bᵀ *ᵥ r.source) := by
  simp only [dotProduct_sub, transpose_pairing, response_pairing h r]

/-- Local source feedback completes the force after condensation. -/
theorem force_after_elimination (Gf : Matrix Face Velocity R)
    (r : LocalResponses H B G f u) :
    -(Gfᵀ *ᵥ f + Gᵀ *ᵥ r.current) =
      -(Gfᵀ *ᵥ f - Gᵀ *ᵥ r.trace) - Gᵀ *ᵥ r.source := by
  rw [LocalResponses.current, mulVec_sub]
  ext i
  simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
  ring

theorem two_current_resistance_pos (f z : ℚ) (nonzero : f ≠ 0 ∨ z ≠ 0) :
    0 < 2 * f ^ 2 + 2 * f * z + 2 * z ^ 2 := by
  rw [show 2 * f ^ 2 + 2 * f * z + 2 * z ^ 2 = f ^ 2 + z ^ 2 + (f + z) ^ 2 by ring]
  have hz := sq_nonneg z
  have hf := sq_nonneg f
  have hsum := sq_nonneg (f + z)
  rcases nonzero with hf' | hz'
  · linarith [sq_pos_of_ne_zero hf']
  · linarith [sq_pos_of_ne_zero hz']

/-- An exact trace solve can have zero trace heat and nonzero current heat. -/
theorem trace_only_counterexample :
    let f : ℚ := 0
    let z : ℚ := (2 - f) / 2
    let traceHeat : ℚ := (2 - 1 / 2) * f ^ 2
    (2 - 1 / 2) * f = 1 - 2 / 2 ∧
      f + 2 * z = 2 ∧
      traceHeat = 0 ∧
      2 * f ^ 2 + 2 * f * z + 2 * z ^ 2 = 2 ∧
      -(f + 2 * z) = -2 := by
  norm_num

/--
info: 'Mhd.CurrentCondensation.heat_after_elimination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms heat_after_elimination

/--
info: 'Mhd.CurrentCondensation.trace_force_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_force_adjoint

end Mhd.CurrentCondensation
