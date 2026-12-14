import Mhd.Core.EndpointError
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Complementary error of a feasible mixed endpoint

The coordinates range over bases of the fluid and current constraint kernels. The matrices
are the restrictions of the physical bilinear forms to these bases, so their quadratic
forms include the coordinate weights. The two inverses below refer only to these restricted
matrices. No inverse of a pressure or potential operator, or choice of gauge, is needed.
All data and witnesses are rational. -/

namespace Mhd.EndpointSchur

open scoped Matrix
open Mhd.EndpointError (Field)

variable {n k : ℕ}

/-- The positive fluid and resistance blocks and the common motional-voltage matrix.
The momentum law uses its positive transpose and the voltage residual its negative action. -/
structure System (n k : ℕ) where
  A : Matrix (Fin n) (Fin n) ℚ
  R : Matrix (Fin k) (Fin k) ℚ
  B : Matrix (Fin k) (Fin n) ℚ
  fluid_pos : A.PosDef
  resistance_pos : R.PosDef

def quadratic (A : Matrix (Fin n) (Fin n) ℚ) (x : Field n) : ℚ :=
  Mhd.EndpointError.pairing x (A *ᵥ x)

variable (s : System n k)

structure Solves (β u : Field n) (i : Field k) : Prop where
  momentum : s.A *ᵥ u + s.Bᵀ *ᵥ i = β
  electrical : s.R *ᵥ i = s.B *ᵥ u

/-- Two independently checkable uncoupled inverse actions at the comparison pair `(v,j)`. -/
structure Responses (β v : Field n) (j : Field k) (x : Field n) (y : Field k) : Prop where
  fluid : s.A *ᵥ x = β - s.Bᵀ *ᵥ j
  electrical : s.R *ᵥ y = s.B *ᵥ v

def momentumResidual (β v : Field n) (j : Field k) : Field n := s.A *ᵥ v + s.Bᵀ *ᵥ j - β

def voltageResidual (v : Field n) (j : Field k) : Field k := s.R *ᵥ j - s.B *ᵥ v

/-- Squared residual dual norms evaluated from verified response vectors. -/
def gap (v : Field n) (j : Field k) (x : Field n) (y : Field k) : ℚ :=
  quadratic s.A (v - x) + quadratic s.R (j - y)

noncomputable def velocitySchur : Matrix (Fin n) (Fin n) ℚ := s.A + s.Bᵀ * s.R⁻¹ * s.B

noncomputable def currentSchur : Matrix (Fin k) (Fin k) ℚ := s.R + s.B * s.A⁻¹ * s.Bᵀ

/-- Primal objective at `v` when `R y = B v`. -/
def primal (β v : Field n) (y : Field k) : ℚ :=
  (quadratic s.A v + quadratic s.R y) / 2 - v ⬝ᵥ β

/-- Dual objective at `j` when `A x = β - Bᵀ j`. -/
def dual (j : Field k) (x : Field n) : ℚ := -(quadratic s.A x + quadratic s.R j) / 2

private theorem quadratic_eq (A : Matrix (Fin n) (Fin n) ℚ) (x : Field n) :
    quadratic A x = x ⬝ᵥ (A *ᵥ x) := rfl

private theorem transpose_work (B : Matrix (Fin k) (Fin n) ℚ) (x : Field n) (y : Field k) :
    x ⬝ᵥ (Bᵀ *ᵥ y) = y ⬝ᵥ (B *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

private theorem symmetric_work {A : Matrix (Fin n) (Fin n) ℚ} (positive : A.PosDef)
    (x y : Field n) : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  have h : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp positive.isHermitian
  simpa only [h] using transpose_work A x y

private theorem quadratic_add {A : Matrix (Fin n) (Fin n) ℚ} (positive : A.PosDef)
    (x y : Field n) : quadratic A (x + y) =
    quadratic A x + quadratic A y + 2 * (x ⬝ᵥ (A *ᵥ y)) := by
  simp only [quadratic_eq, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  rw [symmetric_work positive y x]
  ring

private theorem quadratic_sub {A : Matrix (Fin n) (Fin n) ℚ} (positive : A.PosDef)
    (x y : Field n) : quadratic A (x - y) =
    quadratic A x + quadratic A y - 2 * (x ⬝ᵥ (A *ᵥ y)) := by
  simp only [quadratic_eq, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
  rw [symmetric_work positive y x]
  ring

private theorem quadratic_nonneg {A : Matrix (Fin n) (Fin n) ℚ} (positive : A.PosDef)
    (x : Field n) : 0 ≤ quadratic A x := by
  simpa only [quadratic_eq, star_trivial] using positive.posSemidef.dotProduct_mulVec_nonneg x

private theorem inverse_action {A : Matrix (Fin n) (Fin n) ℚ} (positive : A.PosDef)
    {x b : Field n} (checked : A *ᵥ x = b) : A⁻¹ *ᵥ b = x := by
  rw [← checked, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A
    (A.isUnit_iff_isUnit_det.mp positive.isUnit), Matrix.one_mulVec]

private theorem apply_inverse {A : Matrix (Fin n) (Fin n) ℚ} (positive : A.PosDef)
    (b : Field n) : A *ᵥ (A⁻¹ *ᵥ b) = b := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A
    (A.isUnit_iff_isUnit_det.mp positive.isUnit), Matrix.one_mulVec]

variable {s} {β u v x : Field n} {i j y : Field k}

/-- The two response equations have solutions for every comparison pair, including
zero-dimensional constraint kernels. Checking supplied vectors needs only matrix actions. -/
theorem inverse_responses (s : System n k) (β v : Field n) (j : Field k) :
    Responses s β v j (s.A⁻¹ *ᵥ (β - s.Bᵀ *ᵥ j)) (s.R⁻¹ *ᵥ (s.B *ᵥ v)) :=
  ⟨apply_inverse s.fluid_pos _, apply_inverse s.resistance_pos _⟩

theorem velocitySchur_pos (s : System n k) : (velocitySchur s).PosDef := by
  simpa only [velocitySchur, Matrix.conjTranspose_eq_transpose_of_trivial] using
    s.fluid_pos.add_posSemidef (s.resistance_pos.inv.posSemidef.conjTranspose_mul_mul_same s.B)

theorem currentSchur_pos (s : System n k) : (currentSchur s).PosDef := by
  simpa only [currentSchur, Matrix.conjTranspose_eq_transpose_of_trivial] using
    s.resistance_pos.add_posSemidef (s.fluid_pos.inv.posSemidef.mul_mul_conjTranspose_same s.B)

theorem solves_iff_velocity_schur (s : System n k) (β u : Field n) (i : Field k) :
    Solves s β u i ↔ velocitySchur s *ᵥ u = β ∧ s.R *ᵥ i = s.B *ᵥ u := by
  have reduced (hi : s.R *ᵥ i = s.B *ᵥ u) :
      velocitySchur s *ᵥ u = s.A *ᵥ u + s.Bᵀ *ᵥ i := by
    simp only [velocitySchur, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, inverse_action s.resistance_pos hi]
  exact ⟨fun h => ⟨(reduced h.electrical).trans h.momentum, h.electrical⟩,
    fun ⟨hu, hi⟩ => ⟨(reduced hi).symm.trans hu, hi⟩⟩

/-- The two field coordinates exist uniquely for every reduced source. This existence
proof uses the coupled Schur inverse; the certificate itself checks only uncoupled actions. -/
theorem existsUnique_endpoint (s : System n k) (β : Field n) :
    ∃! z : Field n × Field k, Solves s β z.1 z.2 := by
  let u := (velocitySchur s)⁻¹ *ᵥ β
  let i := s.R⁻¹ *ᵥ (s.B *ᵥ u)
  refine ⟨(u,i), (solves_iff_velocity_schur s β u i).mpr
    ⟨apply_inverse (velocitySchur_pos s) β, apply_inverse s.resistance_pos _⟩, ?_⟩
  rintro ⟨v,j⟩ sol
  obtain ⟨hv, hj⟩ := (solves_iff_velocity_schur s β v j).mp sol
  have vu : v = u := (inverse_action (velocitySchur_pos s) hv).symm
  rw [vu] at hj
  exact Prod.ext vu (inverse_action s.resistance_pos hj).symm

theorem residual_actions (h : Responses s β v j x y) :
    s.A *ᵥ (v - x) = momentumResidual s β v j ∧
      s.R *ᵥ (j - y) = voltageResidual s v j := by
  constructor
  · rw [Matrix.mulVec_sub, h.fluid, momentumResidual]
    abel
  · rw [Matrix.mulVec_sub, h.electrical, voltageResidual]

theorem coupling_actions (sol : Solves s β u i) (h : Responses s β v j x y) :
    s.A *ᵥ (u - x) = s.Bᵀ *ᵥ (j - i) ∧
      s.R *ᵥ (y - i) = s.B *ᵥ (v - u) := by
  constructor
  · rw [Matrix.mulVec_sub, h.fluid, ← sol.momentum, Matrix.mulVec_sub]
    abel
  · rw [Matrix.mulVec_sub, h.electrical, sol.electrical, Matrix.mulVec_sub]

/-- The two residuals do exactly the product error work against their respective
errors. The signed coupling terms are adjoints on these same feasible coordinates. -/
theorem residual_work (sol : Solves s β u i) (v : Field n) (j : Field k) :
    (v-u) ⬝ᵥ momentumResidual s β v j + (j-i) ⬝ᵥ voltageResidual s v j =
      quadratic s.A (v-u) + quadratic s.R (j-i) := by
  have ha : momentumResidual s β v j = s.A *ᵥ (v-u) + s.Bᵀ *ᵥ (j-i) := by
    rw [momentumResidual, ← sol.momentum, Matrix.mulVec_sub, Matrix.mulVec_sub]
    abel
  have hr : voltageResidual s v j = s.R *ᵥ (j-i) - s.B *ᵥ (v-u) := by
    rw [voltageResidual, Matrix.mulVec_sub, Matrix.mulVec_sub, sol.electrical]
    abel
  rw [ha, hr, dotProduct_add, dotProduct_sub, transpose_work, quadratic_eq, quadratic_eq]
  ring

/-- T1.2. An arbitrary generator may supply the two vectors, but the exact block equations
are required before their quadratic values can be interpreted as inverse residual work. -/
theorem gap_eq_residual_dual (h : Responses s β v j x y) :
    gap s v j x y =
      (momentumResidual s β v j) ⬝ᵥ (s.A⁻¹ *ᵥ momentumResidual s β v j) +
      (voltageResidual s v j) ⬝ᵥ (s.R⁻¹ *ᵥ voltageResidual s v j) := by
  obtain ⟨ha, hc⟩ := residual_actions h
  rw [inverse_action s.fluid_pos ha, inverse_action s.resistance_pos hc, ← ha, ← hc]
  simp only [gap, quadratic_eq]
  rw [dotProduct_comm (s.A *ᵥ (v - x)), dotProduct_comm (s.R *ᵥ (j - y))]

/-- The squared gap consists of the product field error and the two nonnegative squared
coupling responses. Their cross terms cancel for every rectangular coupling matrix. -/
theorem complementary_identity (sol : Solves s β u i) (h : Responses s β v j x y) :
    gap s v j x y =
      (quadratic s.A (v - u) + quadratic s.R (j - i)) +
      quadratic s.A (u - x) + quadratic s.R (y - i) := by
  obtain ⟨ha, hr⟩ := coupling_actions sol h
  unfold gap
  rw [show v - x = (v - u) + (u - x) by abel,
    show j - y = (j - i) - (y - i) by abel,
    quadratic_add s.fluid_pos, quadratic_sub s.resistance_pos, ha, hr, transpose_work]
  ring

theorem product_error_bound (sol : Solves s β u i) (h : Responses s β v j x y) :
    quadratic s.A (v - u) + quadratic s.R (j - i) ≤ gap s v j x y := by
  rw [complementary_identity sol h]
  linarith only [quadratic_nonneg s.fluid_pos (u - x), quadratic_nonneg s.resistance_pos (y - i)]

private theorem schur_quadratic (A : Matrix (Fin n) (Fin n) ℚ) {R : Matrix (Fin k) (Fin k) ℚ}
    (B : Matrix (Fin k) (Fin n) ℚ) (positive : R.PosDef)
    {e : Field n} {z : Field k} (checked : R *ᵥ z = B *ᵥ e) :
    quadratic (A + Bᵀ * R⁻¹ * B) e = quadratic A e + quadratic R z := by
  simp only [quadratic_eq, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, dotProduct_add]
  rw [inverse_action positive checked, transpose_work, ← checked]

/-- T1.4 in the two actual Schur metrics. No spectral comparison or bound on magnetic
strength is assumed. The inverse matrices can be eliminated using the witness identity. -/
theorem gap_eq_schur_errors (sol : Solves s β u i) (h : Responses s β v j x y) :
    gap s v j x y =
      quadratic (velocitySchur s) (v - u) + quadratic (currentSchur s) (j - i) := by
  obtain ⟨ha, hr⟩ := coupling_actions sol h
  have hv := schur_quadratic s.A s.B s.resistance_pos hr
  have hj := schur_quadratic s.R s.Bᵀ s.fluid_pos ha
  rw [Matrix.transpose_transpose] at hj
  rw [complementary_identity sol h, velocitySchur, currentSchur, hv, hj]
  ring

/-- A Schur response to each residual, checked by four actions of the original blocks.
The auxiliary fields satisfy `A x = Bᵀ q` and `R y = B p`, so no inverse matrix is
required to check `Sᵤ p = rₘ` and `Sⱼ q = rₑ`. -/
structure SchurResponses (s : System n k) (β v : Field n) (j : Field k)
    (p : Field n) (q : Field k) (x : Field n) (y : Field k) : Prop where
  fluid_lift : s.A *ᵥ x = s.Bᵀ *ᵥ q
  current_lift : s.R *ᵥ y = s.B *ᵥ p
  momentum : s.A *ᵥ p + s.Bᵀ *ᵥ y = momentumResidual s β v j
  voltage : s.R *ᵥ q + s.B *ᵥ x = voltageResidual s v j

variable {p : Field n} {q : Field k}

/-- The signed combinations of checked Schur responses reconstruct both field errors. -/
theorem field_errors_of_schur_responses (sol : Solves s β u i)
    (w : SchurResponses s β v j p q x y) : v-u = p-x ∧ j-i = q+y := by
  have hm : s.A *ᵥ (p-x) + s.Bᵀ *ᵥ (q+y) = momentumResidual s β v j := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, w.fluid_lift, ← w.momentum]
    abel
  have hc : s.R *ᵥ (q+y) - s.B *ᵥ (p-x) = voltageResidual s v j := by
    rw [Matrix.mulVec_add, Matrix.mulVec_sub, w.current_lift, ← w.voltage]
    abel
  have corrected : Solves s β (v-(p-x)) (j-(q+y)) := by
    constructor
    · calc
        _ = (s.A *ᵥ v + s.Bᵀ *ᵥ j) - (s.A *ᵥ (p-x) + s.Bᵀ *ᵥ (q+y)) := by
          simp only [Matrix.mulVec_sub]
          abel
        _ = β := by rw [hm, momentumResidual]; abel
    · apply sub_eq_zero.mp
      calc
        _ = (s.R *ᵥ j - s.B *ᵥ v) - (s.R *ᵥ (q+y) - s.B *ᵥ (p-x)) := by
          simp only [Matrix.mulVec_sub]
          abel
        _ = 0 := by rw [hc, voltageResidual, sub_self]
  have same : (v-(p-x), j-(q+y)) = (u,i) := (existsUnique_endpoint s β).unique corrected sol
  have hu : v-(p-x) = u := congrArg Prod.fst same
  have hi : j-(q+y) = i := congrArg Prod.snd same
  rw [← hu, ← hi]
  constructor <;> abel

/-- The product field error is exactly the work of the two residuals against their
checked Schur responses. The right side can be evaluated without the exact endpoint. -/
theorem product_error_eq_schur_witness (sol : Solves s β u i)
    (w : SchurResponses s β v j p q x y) :
    quadratic s.A (v-u) + quadratic s.R (j-i) =
      momentumResidual s β v j ⬝ᵥ p + voltageResidual s v j ⬝ᵥ q := by
  obtain ⟨he,hf⟩ := field_errors_of_schur_responses sol w
  have hx : q ⬝ᵥ (s.B *ᵥ x) = quadratic s.A x := by
    rw [← transpose_work s.B x q, ← w.fluid_lift, quadratic_eq]
  have hy : p ⬝ᵥ (s.Bᵀ *ᵥ y) = quadratic s.R y := by
    rw [transpose_work, ← w.current_lift, quadratic_eq]
  rw [he, hf, quadratic_sub s.fluid_pos, quadratic_add s.resistance_pos, w.fluid_lift,
    w.current_lift, transpose_work s.B p q, dotProduct_comm (momentumResidual s β v j),
    dotProduct_comm (voltageResidual s v j), ← w.momentum, ← w.voltage,
    dotProduct_add, dotProduct_add, hx, hy, ← quadratic_eq, ← quadratic_eq]
  ring

/-- When the restricted Schur actions are available directly, their two response
equations suffice to identify the residual work with the squared product error. -/
theorem product_error_eq_checked_schur_work (sol : Solves s β u i)
    (hp : velocitySchur s *ᵥ p = momentumResidual s β v j)
    (hq : currentSchur s *ᵥ q = voltageResidual s v j) :
    quadratic s.A (v-u) + quadratic s.R (j-i) =
      momentumResidual s β v j ⬝ᵥ p + voltageResidual s v j ⬝ᵥ q := by
  let x := s.A⁻¹ *ᵥ (s.Bᵀ *ᵥ q)
  let y := s.R⁻¹ *ᵥ (s.B *ᵥ p)
  apply product_error_eq_schur_witness (x := x) (y := y) sol
  refine ⟨apply_inverse s.fluid_pos _, apply_inverse s.resistance_pos _, ?_, ?_⟩
  · simpa only [velocitySchur, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, y] using hp
  · simpa only [currentSchur, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, x] using hq

/-- The diagonal inverse Schur metrics on momentum and voltage residuals recover the
exact product error for every coupling strength. Positivity supplies both inverse actions. -/
theorem product_error_eq_inverse_schur_residuals (sol : Solves s β u i)
    (v : Field n) (j : Field k) :
    quadratic s.A (v-u) + quadratic s.R (j-i) =
      quadratic (velocitySchur s)⁻¹ (momentumResidual s β v j) +
      quadratic (currentSchur s)⁻¹ (voltageResidual s v j) :=
  product_error_eq_checked_schur_work sol (apply_inverse (velocitySchur_pos s) _)
    (apply_inverse (currentSchur_pos s) _)

/-- T1.6 identifies the independently evaluated primal and dual objectives with the same
gap. This identity needs only the candidate and its two checked uncoupled responses. -/
theorem twice_primal_dual_gap (h : Responses s β v j x y) :
    2 * (primal s β v y - dual s j x) = gap s v j x y := by
  unfold primal dual gap
  rw [quadratic_sub s.fluid_pos, quadratic_sub s.resistance_pos, h.fluid, h.electrical,
    dotProduct_sub, transpose_work]
  ring

theorem strong_duality (sol : Solves s β u i) : primal s β u i = dual s i u := by
  have exactResponses : Responses s β u i u i := ⟨eq_sub_of_add_eq sol.momentum, sol.electrical⟩
  have h := twice_primal_dual_gap exactResponses
  simp only [gap, sub_self, quadratic_eq, Matrix.mulVec_zero, dotProduct_zero, add_zero] at h
  linarith only [h]

/-- At fixed velocity, using the exact coupled current as the dual witness subtracts
precisely the current Schur error, even when the trial has an exact electrical response. -/
theorem fixed_velocity_gap_excess (sol : Solves s β u i) (h : Responses s β v j x y) :
    gap s v j x y - gap s v i u y = quadratic (currentSchur s) (j - i) := by
  have ideal : Responses s β v i u y := ⟨eq_sub_of_add_eq sol.momentum, h.electrical⟩
  rw [gap_eq_schur_errors sol h, gap_eq_schur_errors sol ideal, sub_self]
  simp [quadratic_eq]

theorem fixed_velocity_gap_strict (sol : Solves s β u i) (h : Responses s β v j x y)
    (different : j ≠ i) : gap s v i u y < gap s v j x y := by
  have hd := fixed_velocity_gap_excess sol h
  have hj := schur_quadratic s.R s.Bᵀ s.fluid_pos (coupling_actions sol h).1
  rw [Matrix.transpose_transpose] at hj
  rw [currentSchur, hj] at hd
  have hp : 0 < quadratic s.R (j - i) := by
    simpa only [quadratic_eq, star_trivial] using s.resistance_pos.dotProduct_mulVec_pos
      (sub_ne_zero.mpr different)
  linarith only [hd, hp, quadratic_nonneg s.fluid_pos (u - x)]

private theorem identity_pos (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℚ).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one
  intro z hz
  simp only [star_trivial, Matrix.one_mulVec]
  apply lt_of_le_of_ne (Finset.sum_nonneg (fun t _ => mul_self_nonneg (z t)))
  exact fun eq => hz (dotProduct_self_eq_zero.mp eq.symm)

namespace Scalar

def field (a : ℚ) : Field 1 := fun _ => a

def system (b : ℚ) : System 1 1 where
  A := 1
  R := 1
  B := fun _ _ => b
  fluid_pos := identity_pos 1
  resistance_pos := identity_pos 1

private theorem coupled (b a : ℚ) : (system b).B *ᵥ field a = field (b * a) := by
  funext t
  simp [system, field, Matrix.mulVec, dotProduct]

private theorem transposed (b a : ℚ) : (system b).Bᵀ *ᵥ field a = field (b * a) := by
  funext t
  simp [system, field, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

private theorem solves_of {b β u i : ℚ} (momentum : u + b * i = β) (electrical : i = b * u) :
    Solves (system b) (field β) (field u) (field i) := by
  constructor
  · change (1 : Matrix (Fin 1) (Fin 1) ℚ) *ᵥ field u + (system b).Bᵀ *ᵥ field i = field β
    rw [Matrix.one_mulVec, transposed]
    funext t
    exact momentum
  · change (1 : Matrix (Fin 1) (Fin 1) ℚ) *ᵥ field i = (system b).B *ᵥ field u
    rw [Matrix.one_mulVec, coupled, electrical]

private theorem responses_of {b β v j x y : ℚ} (fluid : x = β - b * j) (electrical : y = b * v) :
    Responses (system b) (field β) (field v) (field j) (field x) (field y) := by
  constructor
  · change (1 : Matrix (Fin 1) (Fin 1) ℚ) *ᵥ field x = field β - (system b).Bᵀ *ᵥ field j
    rw [Matrix.one_mulVec, transposed]
    funext t
    exact fluid
  · change (1 : Matrix (Fin 1) (Fin 1) ℚ) *ᵥ field y = (system b).B *ᵥ field v
    rw [Matrix.one_mulVec, coupled, electrical]

private theorem gap_value (b v j x y : ℚ) :
    gap (system b) (field v) (field j) (field x) (field y) = (v - x)^2 + (j - y)^2 := by
  simp [gap, quadratic_eq, system, field, dotProduct]
  ring

/-- An exact electrical solve at trial velocity 2 loses a factor `1+b²` in the
squared gap. The exact coupled velocity is 1 and the exact source is nonzero. -/
theorem electrical_response_not_optimal (b : ℚ) (hb : b ≠ 0) :
    let s := system b
    let β := field (1 + b^2)
    let v := field 2
    let j := field (2 * b)
    let x := field (1 - b^2)
    Solves s β (field 1) (field b) ∧ Responses s β v j x j ∧
      Responses s β v (field b) (field 1) j ∧
      gap s v j x j = (1 + b^2)^2 ∧ gap s v (field b) (field 1) j = 1 + b^2 ∧
      gap s v (field b) (field 1) j < gap s v j x j := by
  dsimp only
  have sol : Solves (system b) (field (1+b^2)) (field 1) (field b) := solves_of (by ring) (by ring)
  have h : Responses (system b) (field (1+b^2)) (field 2) (field (2*b))
      (field (1-b^2)) (field (2*b)) := responses_of (by ring) (by ring)
  refine ⟨sol, h, responses_of (by ring) (by ring), ?_, ?_, fixed_velocity_gap_strict sol h ?_⟩
  · rw [gap_value]
    ring
  · rw [gap_value]
    ring
  · intro same
    have eq : 2*b = b := congrFun same 0
    apply hb
    linarith

/-- Keeping the electrical inverse exact but accepting the trial as an unchecked fluid
response reports zero. The true product error is `5a²` and the checked gap is `25a²`. -/
theorem unchecked_fluid_inverse_zero_gap (a : ℚ) (ha : a ≠ 0) :
    let s := system 2
    let v := field a
    let j := field (2*a)
    let z := field 0
    Solves s z z z ∧ s.R *ᵥ j = s.B *ᵥ v ∧ ¬ Responses s z v j v j ∧
      gap s v j v j = 0 ∧
      quadratic s.A (v-z) + quadratic s.R (j-z) = 5*a^2 ∧
      Responses s z v j (field (-4*a)) j ∧ gap s v j (field (-4*a)) j = 25*a^2 := by
  dsimp only
  have good : Responses (system 2) (field 0) (field a) (field (2*a))
      (field (-4*a)) (field (2*a)) := responses_of (by ring) rfl
  refine ⟨solves_of (by norm_num) (by norm_num), good.electrical, ?_, ?_, ?_, good, ?_⟩
  · intro bad
    have eq := bad.fluid.trans good.fluid.symm
    change (1 : Matrix (Fin 1) (Fin 1) ℚ) *ᵥ field a = 1 *ᵥ field (-4*a) at eq
    simp only [Matrix.one_mulVec] at eq
    have impossible : a = -4*a := congrFun eq 0
    exact ha (by linarith)
  · simp [gap, quadratic_eq]
  · change gap (system 2) (field a) (field (2*a)) (field 0) (field 0) = _
    rw [gap_value]
    ring
  · rw [gap_value]
    ring

end Scalar

namespace WrongScatter

/-- One current coordinate driven by the first of two fluid coordinates. -/
def system : System 2 1 where
  A := 1
  R := 1
  B := !![1, 0]
  fluid_pos := identity_pos 2
  resistance_pos := identity_pos 1

def scatter : Matrix (Fin 2) (Fin 1) ℚ := !![1; 1]

private theorem forward (a b : ℚ) : system.B *ᵥ ![a,b] = Scalar.field a := by
  funext t
  fin_cases t
  simp [system, Scalar.field, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem correct_force (a : ℚ) : system.Bᵀ *ᵥ Scalar.field a = ![a,0] := by
  funext t
  fin_cases t <;> simp [system, Scalar.field, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

private theorem wrong_force (a : ℚ) : scatter *ᵥ Scalar.field a = ![a,a] := by
  funext t
  fin_cases t <;> simp [scatter, Scalar.field, Matrix.mulVec, dotProduct]

/-- The incorrect scatter adds the entire current to the second fluid component. It
passes the work test at the trial and both of its block equations hold there. The true
momentum residual is `(0,-a)` and the squared field error is `a²`. -/
theorem trial_work_does_not_certify_adjoint (a : ℚ) :
    let β : Field 2 := ![2*a,a]
    let v : Field 2 := ![a,0]
    let u : Field 2 := ![a,a]
    let j := Scalar.field a
    Solves system β u j ∧
      v ⬝ᵥ (scatter *ᵥ j) = j ⬝ᵥ (system.B *ᵥ v) ∧
      system.A *ᵥ v + scatter *ᵥ j = β ∧ system.R *ᵥ j = system.B *ᵥ v ∧
      momentumResidual system β v j = ![0,-a] ∧
      gap system v j v j = 0 ∧ quadratic system.A (v-u) + quadratic system.R (j-j) = a^2 := by
  dsimp only
  have momentum : (1 : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ ![a,a] +
      system.Bᵀ *ᵥ Scalar.field a = ![2*a,a] := by
    rw [Matrix.one_mulVec, correct_force]
    funext t
    fin_cases t <;> simp
    ring
  have electric (b : ℚ) : system.R *ᵥ Scalar.field a = system.B *ᵥ ![a,b] := by
    rw [forward]
    exact Matrix.one_mulVec _
  refine ⟨⟨momentum, electric a⟩, ?_, ?_, electric 0, ?_, ?_, ?_⟩
  · rw [wrong_force, forward]
    simp [dotProduct, Scalar.field, Fin.sum_univ_two]
  · rw [wrong_force]
    change (1 : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ ![a,0] + ![a,a] = _
    rw [Matrix.one_mulVec]
    funext t
    fin_cases t <;> simp
    ring
  · unfold momentumResidual
    rw [correct_force]
    change (1 : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ ![a,0] + ![a,0] - ![2*a,a] = _
    rw [Matrix.one_mulVec]
    funext t
    fin_cases t <;> simp
    ring
  · simp [gap, quadratic_eq]
  · simp [quadratic_eq, system, dotProduct, Fin.sum_univ_two]
    ring

end WrongScatter

/-- info: 'Mhd.EndpointSchur.existsUnique_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_endpoint

/-- info: 'Mhd.EndpointSchur.complementary_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms complementary_identity

/-- info: 'Mhd.EndpointSchur.gap_eq_schur_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gap_eq_schur_errors

/-- info: 'Mhd.EndpointSchur.product_error_eq_schur_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms product_error_eq_schur_witness

/-- info: 'Mhd.EndpointSchur.product_error_eq_inverse_schur_residuals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms product_error_eq_inverse_schur_residuals

/-- info: 'Mhd.EndpointSchur.twice_primal_dual_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twice_primal_dual_gap

/-- info: 'Mhd.EndpointSchur.Scalar.electrical_response_not_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Scalar.electrical_response_not_optimal

/-- info: 'Mhd.EndpointSchur.Scalar.unchecked_fluid_inverse_zero_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Scalar.unchecked_fluid_inverse_zero_gap

/-- info: 'Mhd.EndpointSchur.WrongScatter.trial_work_does_not_certify_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WrongScatter.trial_work_does_not_certify_adjoint

end Mhd.EndpointSchur
