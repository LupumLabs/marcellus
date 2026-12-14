import Mhd.Joule.JouleCertificate
import Mathlib.Tactic.Abel

/-! Exact finite rational elimination of the constrained velocity. Both divergences count
outflow. The momentum pressure term is minus the transpose of the fluid divergence,
and the electrical potential supplies the positive tail-minus-head voltage in Ohm's law.
The current space includes every charge-free mode, including harmonic currents. -/

namespace Mhd.CurrentSchur

open Matrix
open Mhd.JouleCertificate (IsEquilibrium potential_work_zero)

variable {velocity pressure current potential : Type*}
variable [Fintype velocity] [Fintype pressure] [Fintype current] [Fintype potential]

/-- The Stokes energy controls nonzero solenoidal velocity fields. -/
def PositiveOnSolenoidal (A : Matrix velocity velocity ℚ) (G : Matrix pressure velocity ℚ) :
    Prop :=
  ∀ ⦃u : velocity → ℚ⦄, G *ᵥ u = 0 → u ≠ 0 → 0 < u ⬝ᵥ (A *ᵥ u)

/-- Stokes momentum tested on the kernel of the fluid divergence. -/
structure StokesSolution (A : Matrix velocity velocity ℚ) (G : Matrix pressure velocity ℚ)
    (load u : velocity → ℚ) : Prop where
  feasible : G *ᵥ u = 0
  tested : ∀ v : velocity → ℚ, G *ᵥ v = 0 → v ⬝ᵥ (A *ᵥ u) = v ⬝ᵥ load

/-- A fixed matrix represents the constrained Stokes inverse on all velocity loads.
The response law permits any pressure representative. -/
structure IsStokesInverse (A : Matrix velocity velocity ℚ) (G : Matrix pressure velocity ℚ)
    (S₀ : Matrix velocity velocity ℚ) : Prop where
  feasible : ∀ load : velocity → ℚ, G *ᵥ (S₀ *ᵥ load) = 0
  momentum : ∀ load : velocity → ℚ, ∃ p : pressure → ℚ,
    A *ᵥ (S₀ *ᵥ load) - Gᵀ *ᵥ p = load

private theorem test_momentum {A : Matrix velocity velocity ℚ} {G : Matrix pressure velocity ℚ}
    {load u : velocity → ℚ} {p : pressure → ℚ}
    (momentum : A *ᵥ u - Gᵀ *ᵥ p = load) (v : velocity → ℚ) (hv : G *ᵥ v = 0) :
    v ⬝ᵥ (A *ᵥ u) = v ⬝ᵥ load := by
  simpa only [dotProduct_sub, potential_work_zero hv p, sub_zero] using
    congrArg (fun w => v ⬝ᵥ w) momentum

theorem IsStokesInverse.solves {A S₀ : Matrix velocity velocity ℚ}
    {G : Matrix pressure velocity ℚ} (inverse : IsStokesInverse A G S₀)
    (load : velocity → ℚ) : StokesSolution A G load (S₀ *ᵥ load) := by
  obtain ⟨p, hp⟩ := inverse.momentum load
  exact ⟨inverse.feasible load, test_momentum hp⟩

omit [Fintype pressure] in
theorem StokesSolution.unique {A : Matrix velocity velocity ℚ} {G : Matrix pressure velocity ℚ}
    {load u v : velocity → ℚ} (positive : PositiveOnSolenoidal A G)
    (a : StokesSolution A G load u) (b : StokesSolution A G load v) : u = v := by
  have feasible : G *ᵥ (u - v) = 0 := by
    rw [mulVec_sub, a.feasible, b.feasible, sub_self]
  have energy : (u - v) ⬝ᵥ (A *ᵥ (u - v)) = 0 := by
    rw [mulVec_sub, dotProduct_sub, a.tested _ feasible, b.tested _ feasible, sub_self]
  by_contra different
  exact (ne_of_gt (positive feasible (sub_ne_zero.mpr different))) energy

theorem IsStokesInverse.symmetric {A S₀ : Matrix velocity velocity ℚ}
    {G : Matrix pressure velocity ℚ} (inverse : IsStokesInverse A G S₀)
    (symmetric : A.IsSymm) : S₀.IsSymm := by
  have pairing (x y : velocity → ℚ) : x ⬝ᵥ (S₀ *ᵥ y) = y ⬝ᵥ (S₀ *ᵥ x) := by
    calc
      x ⬝ᵥ (S₀ *ᵥ y) = (S₀ *ᵥ y) ⬝ᵥ x := dotProduct_comm _ _
      _ = (S₀ *ᵥ y) ⬝ᵥ (A *ᵥ (S₀ *ᵥ x)) :=
        ((inverse.solves x).tested _ (inverse.feasible y)).symm
      _ = (S₀ *ᵥ x) ⬝ᵥ (A *ᵥ (S₀ *ᵥ y)) := by
        simpa only [symmetric.eq] using dotProduct_transpose_mulVec A (S₀ *ᵥ y) (S₀ *ᵥ x)
      _ = (S₀ *ᵥ x) ⬝ᵥ y := (inverse.solves y).tested _ (inverse.feasible x)
      _ = y ⬝ᵥ (S₀ *ᵥ x) := dotProduct_comm _ _
  classical
  apply Matrix.IsSymm.ext
  intro i j
  simpa only [single_one_dotProduct, mulVec_single_one, col_apply] using
    pairing (Pi.single j 1) (Pi.single i 1)

theorem IsStokesInverse.response_work {A S₀ : Matrix velocity velocity ℚ}
    {G : Matrix pressure velocity ℚ} (inverse : IsStokesInverse A G S₀)
    (load : velocity → ℚ) :
    load ⬝ᵥ (S₀ *ᵥ load) = (S₀ *ᵥ load) ⬝ᵥ (A *ᵥ (S₀ *ᵥ load)) := by
  rw [dotProduct_comm load, (inverse.solves load).tested _ (inverse.feasible load)]

theorem IsStokesInverse.work_nonneg {A S₀ : Matrix velocity velocity ℚ}
    {G : Matrix pressure velocity ℚ} (inverse : IsStokesInverse A G S₀)
    (positive : PositiveOnSolenoidal A G) (load : velocity → ℚ) :
    0 ≤ load ⬝ᵥ (S₀ *ᵥ load) := by
  rw [inverse.response_work]
  by_cases zero : S₀ *ᵥ load = 0
  · simp [zero]
  · exact (positive (inverse.feasible load) zero).le

/-- A pressure gradient gives zero constrained velocity response. -/
theorem IsStokesInverse.gradient_zero {A S₀ : Matrix velocity velocity ℚ}
    {G : Matrix pressure velocity ℚ} (inverse : IsStokesInverse A G S₀)
    (positive : PositiveOnSolenoidal A G) (p : pressure → ℚ) :
    S₀ *ᵥ (Gᵀ *ᵥ p) = 0 := by
  apply StokesSolution.unique positive (inverse.solves _)
  refine ⟨mulVec_zero _, ?_⟩
  intro v hv
  rw [mulVec_zero, dotProduct_zero, potential_work_zero hv p]

/-- The fixed step matrices. Resistance is C⁻¹ and motional is M in the coupled model. -/
structure Step (velocity pressure current potential : Type*) where
  stokes : Matrix velocity velocity ℚ
  fluidDivergence : Matrix pressure velocity ℚ
  motional : Matrix current velocity ℚ
  resistance : Matrix current current ℚ
  chargeDivergence : Matrix potential current ℚ

section Steps

variable (step : Step velocity pressure current potential)

def Step.velocityLoad (b : velocity → ℚ) (j : current → ℚ) : velocity → ℚ :=
  b - step.motionalᵀ *ᵥ j

def Step.recoverVelocity (S₀ : Matrix velocity velocity ℚ)
    (b : velocity → ℚ) (j : current → ℚ) : velocity → ℚ :=
  S₀ *ᵥ step.velocityLoad b j

def Step.currentOperator (S₀ : Matrix velocity velocity ℚ) : Matrix current current ℚ :=
  step.resistance + step.motional * S₀ * step.motionalᵀ

def Step.currentSource (S₀ : Matrix velocity velocity ℚ) (b : velocity → ℚ) : current → ℚ :=
  step.motional *ᵥ (S₀ *ᵥ b)

structure Step.SolvesMixed (b u : velocity → ℚ) (j : current → ℚ)
    (p : pressure → ℚ) (φ : potential → ℚ) : Prop where
  feasible : step.fluidDivergence *ᵥ u = 0
  momentum : step.stokes *ᵥ u - step.fluidDivergenceᵀ *ᵥ p + step.motionalᵀ *ᵥ j = b
  electrical : IsEquilibrium step.chargeDivergence step.resistance (step.motional *ᵥ u) j φ

structure Step.SolvesSolenoidal (b u : velocity → ℚ) (j : current → ℚ)
    (φ : potential → ℚ) : Prop where
  fluid : StokesSolution step.stokes step.fluidDivergence (step.velocityLoad b j) u
  electrical : IsEquilibrium step.chargeDivergence step.resistance (step.motional *ᵥ u) j φ

/-- The Schur system keeps a scalar potential and the separate current constraint. -/
abbrev Step.SolvesCurrent (S₀ : Matrix velocity velocity ℚ)
    (b : velocity → ℚ) (j : current → ℚ) (φ : potential → ℚ) : Prop :=
  IsEquilibrium step.chargeDivergence (step.currentOperator S₀) (step.currentSource S₀ b) j φ

omit [Fintype pressure] [Fintype potential] in
theorem Step.current_action (S₀ : Matrix velocity velocity ℚ) (j : current → ℚ) :
    step.currentOperator S₀ *ᵥ j =
      step.resistance *ᵥ j + step.motional *ᵥ (S₀ *ᵥ (step.motionalᵀ *ᵥ j)) := by
  simp only [Step.currentOperator, add_mulVec, mulVec_mulVec, Matrix.mul_assoc]

omit [Fintype pressure] in
/-- In the symmetric saddle convention the two off-diagonal blocks have minus signs. -/
theorem Step.current_iff_saddle (S₀ : Matrix velocity velocity ℚ) (b : velocity → ℚ)
    (j : current → ℚ) (φ : potential → ℚ) :
    step.SolvesCurrent S₀ b j φ ↔
      step.currentOperator S₀ *ᵥ j - step.chargeDivergenceᵀ *ᵥ φ = step.currentSource S₀ b ∧
      -(step.chargeDivergence *ᵥ j) = 0 := by
  constructor
  · intro h
    exact ⟨sub_eq_iff_eq_add.mpr (h.constitutive.trans (add_comm _ _)), by rw [h.charge, neg_zero]⟩
  · rintro ⟨law, charge⟩
    exact ⟨(sub_eq_iff_eq_add.mp law).trans (add_comm _ _), neg_eq_zero.mp charge⟩

/-- The symmetric current/potential saddle matrix, before any potential gauge is fixed. -/
def Step.saddleMatrix (S₀ : Matrix velocity velocity ℚ) :
    Matrix (current ⊕ potential) (current ⊕ potential) ℚ :=
  fromBlocks (step.currentOperator S₀) (-step.chargeDivergenceᵀ) (-step.chargeDivergence) 0

omit [Fintype pressure] in
theorem Step.saddle_action (S₀ : Matrix velocity velocity ℚ) (j : current → ℚ)
    (φ : potential → ℚ) :
    step.saddleMatrix S₀ *ᵥ Sum.elim j φ =
      Sum.elim (step.currentOperator S₀ *ᵥ j - step.chargeDivergenceᵀ *ᵥ φ)
        (-(step.chargeDivergence *ᵥ j)) := by
  ext i
  cases i <;> simp [Step.saddleMatrix, fromBlocks_mulVec, Function.comp_def, sub_eq_add_neg, neg_mulVec]

omit [Fintype pressure] in
theorem Step.current_iff_saddle_matrix (S₀ : Matrix velocity velocity ℚ) (b : velocity → ℚ)
    (j : current → ℚ) (φ : potential → ℚ) :
    step.SolvesCurrent S₀ b j φ ↔
      step.saddleMatrix S₀ *ᵥ Sum.elim j φ = Sum.elim (step.currentSource S₀ b) 0 := by
  rw [step.saddle_action, step.current_iff_saddle]
  constructor
  · rintro ⟨top, bottom⟩
    rw [top, bottom]
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩

omit [Fintype pressure] in
theorem Step.current_iff_electrical_at_recovery (S₀ : Matrix velocity velocity ℚ)
    (b : velocity → ℚ) (j : current → ℚ) (φ : potential → ℚ) :
    step.SolvesCurrent S₀ b j φ ↔ IsEquilibrium step.chargeDivergence step.resistance
      (step.motional *ᵥ step.recoverVelocity S₀ b j) j φ := by
  constructor
  · intro h
    have law := h.constitutive
    change step.currentOperator S₀ *ᵥ j = _ at law
    rw [step.current_action] at law
    refine ⟨?_, h.charge⟩
    rw [Step.recoverVelocity, Step.velocityLoad, mulVec_sub, mulVec_sub, ← add_sub_assoc]
    change step.resistance *ᵥ j = (_ + step.currentSource S₀ b) - _
    rw [← law, add_sub_cancel_right]
  · intro h
    have law := h.constitutive
    rw [Step.recoverVelocity, Step.velocityLoad, mulVec_sub, mulVec_sub] at law
    refine ⟨?_, h.charge⟩
    change step.currentOperator S₀ *ᵥ j = _
    rw [step.current_action, Step.currentSource, law]
    abel

/-- The constrained momentum and electrical equations are equivalent to Schur with
the velocity recovered from the same current. -/
theorem Step.solenoidal_iff_current {S₀ : Matrix velocity velocity ℚ}
    (inverse : IsStokesInverse step.stokes step.fluidDivergence S₀)
    (positive : PositiveOnSolenoidal step.stokes step.fluidDivergence)
    (b u : velocity → ℚ) (j : current → ℚ) (φ : potential → ℚ) :
    step.SolvesSolenoidal b u j φ ↔
      u = step.recoverVelocity S₀ b j ∧ step.SolvesCurrent S₀ b j φ := by
  constructor
  · intro h
    have hu : u = step.recoverVelocity S₀ b j :=
      h.fluid.unique positive (inverse.solves (step.velocityLoad b j))
    refine ⟨hu, (step.current_iff_electrical_at_recovery S₀ b j φ).mpr ?_⟩
    simpa only [hu] using h.electrical
  · rintro ⟨rfl, h⟩
    exact ⟨inverse.solves _, (step.current_iff_electrical_at_recovery S₀ b j φ).mp h⟩

/-- The mixed physical equations have some pressure representative exactly when
the current/potential solve and velocity recovery hold. -/
theorem Step.mixed_iff_current {S₀ : Matrix velocity velocity ℚ}
    (inverse : IsStokesInverse step.stokes step.fluidDivergence S₀)
    (positive : PositiveOnSolenoidal step.stokes step.fluidDivergence)
    (b u : velocity → ℚ) (j : current → ℚ) (φ : potential → ℚ) :
    (∃ p, step.SolvesMixed b u j p φ) ↔
      u = step.recoverVelocity S₀ b j ∧ step.SolvesCurrent S₀ b j φ := by
  constructor
  · rintro ⟨p, h⟩
    have hm : step.stokes *ᵥ u - step.fluidDivergenceᵀ *ᵥ p = step.velocityLoad b j :=
      eq_sub_of_add_eq h.momentum
    exact (step.solenoidal_iff_current inverse positive b u j φ).mp
      ⟨⟨h.feasible, test_momentum hm⟩, h.electrical⟩
  · rintro ⟨rfl, h⟩
    obtain ⟨p, hp⟩ := inverse.momentum (step.velocityLoad b j)
    refine ⟨p, inverse.feasible _, ?_, (step.current_iff_electrical_at_recovery S₀ b j φ).mp h⟩
    rw [Step.recoverVelocity, hp, Step.velocityLoad, sub_add_cancel]

theorem Step.mixed_iff_saddle {S₀ : Matrix velocity velocity ℚ}
    (inverse : IsStokesInverse step.stokes step.fluidDivergence S₀)
    (positive : PositiveOnSolenoidal step.stokes step.fluidDivergence)
    (b u : velocity → ℚ) (j : current → ℚ) (φ : potential → ℚ) :
    (∃ p, step.SolvesMixed b u j p φ) ↔
      u = step.recoverVelocity S₀ b j ∧
        step.saddleMatrix S₀ *ᵥ Sum.elim j φ = Sum.elim (step.currentSource S₀ b) 0 := by
  rw [step.mixed_iff_current inverse positive, step.current_iff_saddle_matrix]

omit [Fintype current] [Fintype potential] in
theorem Step.current_symmetric {S₀ : Matrix velocity velocity ℚ}
    (inverse : IsStokesInverse step.stokes step.fluidDivergence S₀)
    (stokesSymm : step.stokes.IsSymm) (resistanceSymm : step.resistance.IsSymm) :
    (step.currentOperator S₀).IsSymm := by
  change (step.currentOperator S₀)ᵀ = step.currentOperator S₀
  simp only [Step.currentOperator, transpose_add, transpose_mul, transpose_transpose,
    resistanceSymm.eq, (inverse.symmetric stokesSymm).eq, Matrix.mul_assoc]

omit [Fintype current] [Fintype potential] in
theorem Step.saddle_symmetric {S₀ : Matrix velocity velocity ℚ}
    (inverse : IsStokesInverse step.stokes step.fluidDivergence S₀)
    (stokesSymm : step.stokes.IsSymm) (resistanceSymm : step.resistance.IsSymm) :
    (step.saddleMatrix S₀).IsSymm :=
  (step.current_symmetric inverse stokesSymm resistanceSymm).fromBlocks (by simp) isSymm_zero

omit [Fintype pressure] [Fintype potential] in
theorem Step.current_work_eq (S₀ : Matrix velocity velocity ℚ) (j : current → ℚ) :
    j ⬝ᵥ (step.currentOperator S₀ *ᵥ j) =
      j ⬝ᵥ (step.resistance *ᵥ j) +
      (step.motionalᵀ *ᵥ j) ⬝ᵥ (S₀ *ᵥ (step.motionalᵀ *ᵥ j)) := by
  rw [step.current_action, dotProduct_add]
  congr 1
  rw [dotProduct_mulVec, ← mulVec_transpose]

omit [Fintype potential] in
/-- The Schur quadratic form dominates resistance on the entire current space. -/
theorem Step.resistance_le_current_work {S₀ : Matrix velocity velocity ℚ}
    (inverse : IsStokesInverse step.stokes step.fluidDivergence S₀)
    (positive : PositiveOnSolenoidal step.stokes step.fluidDivergence)
    (j : current → ℚ) :
    j ⬝ᵥ (step.resistance *ᵥ j) ≤ j ⬝ᵥ (step.currentOperator S₀ *ᵥ j) := by
  rw [step.current_work_eq]
  exact le_add_of_nonneg_right (inverse.work_nonneg positive _)

omit [Fintype potential] in
theorem Step.current_positive {S₀ : Matrix velocity velocity ℚ}
    (inverse : IsStokesInverse step.stokes step.fluidDivergence S₀)
    (positive : PositiveOnSolenoidal step.stokes step.fluidDivergence)
    (resistancePositive : ∀ ⦃j : current → ℚ⦄, j ≠ 0 → 0 < j ⬝ᵥ (step.resistance *ᵥ j))
    {j : current → ℚ} (nonzero : j ≠ 0) : 0 < j ⬝ᵥ (step.currentOperator S₀ *ᵥ j) :=
  lt_of_lt_of_le (resistancePositive nonzero) (step.resistance_le_current_work inverse positive j)

/-- Current and voltage drop are unique. A gauge is needed only to identify the potential. -/
theorem Step.current_and_drop_unique {S₀ : Matrix velocity velocity ℚ}
    (inverse : IsStokesInverse step.stokes step.fluidDivergence S₀)
    (positive : PositiveOnSolenoidal step.stokes step.fluidDivergence)
    (resistancePositive : ∀ ⦃j : current → ℚ⦄, j ≠ 0 → 0 < j ⬝ᵥ (step.resistance *ᵥ j))
    {b : velocity → ℚ} {j k : current → ℚ} {φ ψ : potential → ℚ}
    (a : step.SolvesCurrent S₀ b j φ) (c : step.SolvesCurrent S₀ b k ψ) :
    j = k ∧ step.chargeDivergenceᵀ *ᵥ φ = step.chargeDivergenceᵀ *ᵥ ψ := by
  have positiveSchur : ∀ ⦃x : current → ℚ⦄, x ≠ 0 → 0 < x ⬝ᵥ (step.currentOperator S₀ *ᵥ x) :=
    fun {_} nonzero => step.current_positive inverse positive resistancePositive nonzero
  have hj := Mhd.JouleCertificate.current_unique a c positiveSchur
  subst k
  exact ⟨rfl, add_right_cancel (a.constitutive.symm.trans c.constitutive)⟩

theorem Step.current_and_potential_unique {S₀ : Matrix velocity velocity ℚ}
    (inverse : IsStokesInverse step.stokes step.fluidDivergence S₀)
    (positive : PositiveOnSolenoidal step.stokes step.fluidDivergence)
    (resistancePositive : ∀ ⦃j : current → ℚ⦄, j ≠ 0 → 0 < j ⬝ᵥ (step.resistance *ᵥ j))
    {gauge : Set (potential → ℚ)}
    (injective : Set.InjOn (fun φ => step.chargeDivergenceᵀ *ᵥ φ) gauge)
    {b : velocity → ℚ} {j k : current → ℚ} {φ ψ : potential → ℚ}
    (a : step.SolvesCurrent S₀ b j φ) (c : step.SolvesCurrent S₀ b k ψ)
    (hφ : φ ∈ gauge) (hψ : ψ ∈ gauge) : j = k ∧ φ = ψ := by
  obtain ⟨hj, hdrop⟩ := step.current_and_drop_unique inverse positive resistancePositive a c
  exact ⟨hj, injective hφ hψ hdrop⟩

end Steps

namespace OneCell

/-- The transverse channel of the one-cell example, with timestep two and unit mass,
resistance and magnetic-field magnitude. A self-loop has zero incidence. -/
def step : Step (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
  ⟨!![1 / 2], 0, !![-1], 1, 0⟩

def inverse : Matrix (Fin 1) (Fin 1) ℚ := !![2]

theorem exact_inverse : IsStokesInverse step.stokes step.fluidDivergence inverse := by
  constructor
  · intro b
    simp [step]
  · intro b
    refine ⟨0, ?_⟩
    funext i
    rw [Fin.eq_zero i]
    norm_num [step, inverse, mulVec, dotProduct, Fin.sum_univ_one]
    ring

private def wrongSign : Matrix (Fin 1) (Fin 1) ℚ :=
  step.resistance - step.motional * inverse * step.motionalᵀ

/-- The physical current is nonzero and charge-free. Reversing the Schur correction
rejects this exact solution and makes the current quadratic form negative. -/
theorem wrong_sign_counterexample :
    step.SolvesMixed ![1 / 2] ![1 / 3] ![-1 / 3] 0 0 ∧
      step.SolvesCurrent inverse ![1 / 2] ![-1 / 3] 0 ∧
      (![-1 / 3] : Fin 1 → ℚ) ≠ 0 ∧
      ¬ IsEquilibrium step.chargeDivergence wrongSign (step.currentSource inverse ![1 / 2])
        ![-1 / 3] 0 ∧
      (![-1 / 3] : Fin 1 → ℚ) ⬝ᵥ (wrongSign *ᵥ ![-1 / 3]) < 0 := by
  refine ⟨⟨by simp [step], ?_, ⟨?_, by simp [step]⟩⟩, ⟨?_, by simp [step]⟩, ?_, ?_, ?_⟩
  · funext i
    rw [Fin.eq_zero i]
    norm_num [step, mulVec, dotProduct, Fin.sum_univ_one]
  · funext i
    rw [Fin.eq_zero i]
    norm_num [step, mulVec, dotProduct, Fin.sum_univ_one]
  · funext i
    rw [Fin.eq_zero i]
    norm_num [step, inverse, Step.currentOperator, Step.currentSource, Matrix.mul_apply,
      mulVec, dotProduct, Fin.sum_univ_one, vecHead]
  · intro h
    have atZero := congrFun h (0 : Fin 1)
    norm_num at atZero
  · intro h
    have atZero := congrFun h.constitutive (0 : Fin 1)
    norm_num [step, inverse, wrongSign, Step.currentSource, Matrix.mul_apply,
      mulVec, dotProduct, Fin.sum_univ_one, vecHead] at atZero
  · norm_num [step, inverse, wrongSign, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_one, vecHead]

end OneCell

namespace Krylov

/-- The first zero-start CG iterate, using the exact step length of the residual.
The totalized formula gives the zero vector on the zero right-hand side. -/
def oneCG (A : Matrix velocity velocity ℚ) (b : velocity → ℚ) : velocity → ℚ :=
  fun i => (b ⬝ᵥ b) / (b ⬝ᵥ (A *ᵥ b)) * b i

def diagonalExample : Matrix (Fin 2) (Fin 2) ℚ := diagonal ![1, 2]

theorem diagonal_example_positive {x : Fin 2 → ℚ} (nonzero : x ≠ 0) :
    0 < x ⬝ᵥ (diagonalExample *ᵥ x) := by
  simp only [diagonalExample, dotProduct, Fin.sum_univ_two, mulVec_diagonal,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := by
      intro h1
      apply nonzero
      funext i
      fin_cases i
      · exact h0
      · exact h1
    nlinarith [sq_pos_of_ne_zero h1]
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]

/-- One fixed CG iteration for a positive diagonal matrix is neither additive
nor symmetric in the bilinear pairing. -/
theorem one_cg_nonlinear :
    let a : Fin 2 → ℚ := ![1, 0]
    let b : Fin 2 → ℚ := ![0, 1]
    oneCG diagonalExample (a + b) ≠ oneCG diagonalExample a + oneCG diagonalExample b ∧
      a ⬝ᵥ oneCG diagonalExample (a + b) ≠ (a + b) ⬝ᵥ oneCG diagonalExample a := by
  dsimp only
  constructor
  · intro h
    have atZero := congrFun h (0 : Fin 2)
    norm_num [oneCG, diagonalExample, dotProduct, Fin.sum_univ_two, mulVec_diagonal] at atZero
  · norm_num [oneCG, diagonalExample, dotProduct, Fin.sum_univ_two, mulVec_diagonal]

end Krylov

/-- info: 'Mhd.CurrentSchur.Step.mixed_iff_saddle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Step.mixed_iff_saddle

/-- info: 'Mhd.CurrentSchur.Step.saddle_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Step.saddle_symmetric

/-- info: 'Mhd.CurrentSchur.Step.current_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Step.current_positive

/-- info: 'Mhd.CurrentSchur.OneCell.wrong_sign_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OneCell.wrong_sign_counterexample

/-- info: 'Mhd.CurrentSchur.Krylov.one_cg_nonlinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Krylov.one_cg_nonlinear

end Mhd.CurrentSchur
