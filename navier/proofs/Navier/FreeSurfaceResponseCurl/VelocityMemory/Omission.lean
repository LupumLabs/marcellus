import Navier.FreeSurfaceResponseCurl.VelocityMemory.WeakOperator
import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Existence

/-! Exact pressure-return criterion for a Fourier-orthogonal velocity enrichment. -/

namespace Navier.FreeSurfaceResponseCurl.VelocityMemory

open ReciprocalGraph
open scoped RealInnerProductSpace
open ContinuousLinearMap (adjoint_inner_right)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

abbrev Velocity (U A : Type) := WithLp 2 (U × A)

def retained {U A : Type} [Zero A] (u : U) : Velocity U A := WithLp.toLp 2 (u, 0)

def added {U A : Type} [Zero U] (v : A) : Velocity U A := WithLp.toLp 2 (0, v)

def embed {U A H : Type} [Zero A] (z : EnergyState U H) : EnergyState (Velocity U A) H :=
  WithLp.toLp 2 (retained z.fst, z.snd)

def addedRow {U A H : Type} [Zero U] [Zero H] (v : A) : EnergyState (Velocity U A) H :=
  WithLp.toLp 2 (added v, 0)

/-- Contact conditions for the retained and enriched weak forms, on the
same height space with one frozen graph for both blocks of the trace. -/
structure Blocks (U A H : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] where
  oldMetric : Metric U H
  fullMetric : Metric (Velocity U A) H
  oldV : U →L[ℝ] U
  fullV : Velocity U A →L[ℝ] Velocity U A
  oldTrace : U →L[ℝ] H
  addedTrace : A →L[ℝ] H
  fullTrace : Velocity U A →L[ℝ] H
  massContact : ∀ u, fullMetric.mass (retained u) = retained (oldMetric.mass u)
  viscousContact : ∀ u, fullV (retained u) = retained (oldV u)
  stiffnessContact : ∀ h, fullMetric.stiffness h = oldMetric.stiffness h
  traceContact : ∀ u, fullTrace u = oldTrace u.fst + addedTrace u.snd

section OmittedRows

namespace Blocks

variable {U A H : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "Z" => EnergyState (Velocity U A) H
local notation "Z₀" => EnergyState U H

variable (b : Blocks U A H)

def omittedPressure (h : H) : A := b.addedTrace.adjoint (b.fullMetric.stiffness h)

private theorem split_adjoint (h : H) :
    b.fullTrace.adjoint h = WithLp.toLp 2 (b.oldTrace.adjoint h, b.addedTrace.adjoint h) := by
  apply ext_inner_left ℝ
  intro u
  rw [adjoint_inner_right, b.traceContact, inner_add_left]
  simp only [WithLp.prod_inner_apply, adjoint_inner_right]
  rfl

omit [CompleteSpace U] [CompleteSpace A] [CompleteSpace H] in
private theorem temporal_embed (old : Z₀) (stage : Fin 2 → Z₀) (j : Fin 2) :
    inverseTableau (fun i => (embed (stage i) : Z) - embed old) j =
      embed (inverseTableau (fun i => stage i - old) j) := by
  unfold inverseTableau
  split_ifs <;> (apply WithLp.ofLp_injective 2; apply Prod.ext) <;> simp [embed, retained]
  all_goals apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp

/-- The old weak rows carry over exactly. The only new rows are the
duration-scaled positive pressure transpose on the added velocities. -/
theorem embedded_raw_residual (D : ℝ) (old : Z₀) (wind : Fin 2 → U) (stage : Fin 2 → Z₀) (j : Fin 2) :
    b.fullMetric.rawResidual b.fullV b.fullTrace D (embed old) (fun i => retained (wind i))
        (fun i => embed (stage i)) j =
      embed (b.oldMetric.rawResidual b.oldV b.oldTrace D old wind stage j) +
        addedRow (D • b.omittedPressure (stage j).snd) := by
  simp only [Metric.rawResidual, temporal_embed]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change b.fullMetric.mass (retained _) +
        D • (b.fullV (retained _) + b.fullTrace.adjoint (b.fullMetric.stiffness _) - retained _) = _
    rw [b.massContact, b.viscousContact, b.split_adjoint]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simp [embed, retained, addedRow, added, b.stiffnessContact]
    · simp [embed, retained, addedRow, added, omittedPressure]
  · simp [embed, retained, addedRow, added, b.traceContact]

theorem omitted_rows_of_exact_old (D : ℝ) (old : Z₀) (wind : Fin 2 → U) (stage : Fin 2 → Z₀)
    (solves : ∀ i, b.oldMetric.rawResidual b.oldV b.oldTrace D old wind stage i = 0) (j : Fin 2) :
    b.fullMetric.rawResidual b.fullV b.fullTrace D (embed old) (fun i => retained (wind i))
        (fun i => embed (stage i)) j = addedRow (D • b.omittedPressure (stage j).snd) := by
  rw [b.embedded_raw_residual, solves j]
  have zero : (embed (0 : Z₀) : Z) = 0 := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> rfl
  rw [zero, zero_add]

/-- The signed forcing of the correction is the negative weak residual
of the embedded original stages. The old rows and height equation cancel. -/
def correctionRows (D : ℝ) (stage : Fin 2 → Z₀) (j : Fin 2) : Z :=
  -addedRow (D • b.omittedPressure (stage j).snd)

theorem correction_rows (D : ℝ) (old : Z₀) (wind : Fin 2 → U) (stage : Fin 2 → Z₀)
    (full : Fin 2 → Z)
    (small : ∀ j, b.oldMetric.rawResidual b.oldV b.oldTrace D old wind stage j = 0)
    (large : ∀ j, b.fullMetric.rawResidual b.fullV b.fullTrace D (embed old) (fun i => retained (wind i)) full j = 0)
    (j : Fin 2) :
    b.fullMetric.rawResidual b.fullV b.fullTrace D 0 (fun _ => 0)
      (fun i => full i - embed (stage i)) j = b.correctionRows D stage j := by
  have rows := raw_sub b.fullMetric b.fullV b.fullTrace D (embed old) (embed old)
    (fun i => retained (wind i)) (fun i => retained (wind i)) full (fun i => embed (stage i)) j
  simpa only [sub_self, large j, b.omitted_rows_of_exact_old D old wind stage small, zero_sub, correctionRows] using rows

theorem signed_omission_remainder (D : ℝ) (duration : 0 ≤ D) (old : Z₀) (wind : Fin 2 → U)
    (stage : Fin 2 → Z₀) (full : Fin 2 → Z) (obs : Z) (dual : Fin 2 → Z)
    (passive : ∀ v, 0 ≤ inner ℝ v (b.fullV v))
    (small : ∀ j, b.oldMetric.rawResidual b.oldV b.oldTrace D old wind stage j = 0)
    (large : Stages (b.fullMetric.viscous b.fullV) (b.fullMetric.flux b.fullTrace) D
      (b.fullMetric.state (embed old)) (fun i => WithLp.toLp 2 (b.fullMetric.dual (retained (wind i)), 0))
      (fun i => b.fullMetric.state (full i))) :
    let rhs := b.correctionRows D stage
    let difference := full 1 - embed (stage 1)
    (inner ℝ obs difference - weakPair dual rhs) ^ 2 ≤
      weakSourceSquare b.fullMetric rhs *
        weakDualSquare b.fullMetric (weakDualResidual b.fullMetric b.fullV b.fullTrace D obs dual) := by
  intro rhs difference
  have main (j : Fin 2) :
      b.fullMetric.rawResidual b.fullV b.fullTrace D (embed old) (fun i => retained (wind i)) full j = 0 := by
    simpa only [unscale_state] using b.fullMetric.raw_zero_of_exact_stages b.fullV b.fullTrace D
      (embed old) (fun i => retained (wind i)) (fun i => b.fullMetric.state (full i)) large j
  exact weak_signed_remainder b.fullMetric b.fullV b.fullTrace D (fun i => full i - embed (stage i))
    rhs obs dual duration passive (b.correction_rows D old wind stage full small main)

private theorem raw_to_scaled_stages (s : Metric (Velocity U A) H)
    (K : Velocity U A →L[ℝ] Velocity U A) (B : Velocity U A →L[ℝ] H) (D : ℝ)
    (old : Z) (wind : Fin 2 → Velocity U A) (stage : Fin 2 → Z)
    (rows : ∀ j, s.rawResidual K B D old wind stage j = 0) :
    Stages (s.viscous K) (s.flux B) D (s.state old)
      (fun i => WithLp.toLp 2 (s.dual (wind i), 0)) (fun i => s.state (stage i)) := by
  intro j
  have scaled := raw_riesz s K B D old wind stage j
  rw [rows j] at scaled
  have zero : s.riesz (0 : Z) = 0 := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [Metric.riesz]
  apply sub_eq_zero.mp
  simpa only [zero] using scaled.symm

/-- Exact agreement of both complete stage paths holds precisely when
both old stage heights return zero pressure force to the added rows. -/
theorem entire_paths_agree_iff [FiniteDimensional ℝ U] [FiniteDimensional ℝ A] [FiniteDimensional ℝ H]
    (D : ℝ) (duration : 0 < D) (old : Z₀) (wind : Fin 2 → U) (stage : Fin 2 → Z₀)
    (fullStage : Fin 2 → Z)
    (passive : ∀ v, 0 ≤ inner ℝ v (b.fullV v))
    (small : ∀ i, b.oldMetric.rawResidual b.oldV b.oldTrace D old wind stage i = 0)
    (full : Stages (b.fullMetric.viscous b.fullV) (b.fullMetric.flux b.fullTrace) D
      (b.fullMetric.state (embed old)) (fun i => WithLp.toLp 2 (b.fullMetric.dual (retained (wind i)), 0))
      (fun i => b.fullMetric.state (fullStage i))) :
    fullStage = (fun i => embed (stage i)) ↔ ∀ i, b.omittedPressure (stage i).snd = 0 := by
  constructor
  · intro same j
    have exactRow := b.fullMetric.raw_zero_of_exact_stages b.fullV b.fullTrace D (embed old)
      (fun i => retained (wind i)) (fun i => b.fullMetric.state (fullStage i)) full j
    simp only [unscale_state, same] at exactRow
    rw [b.omitted_rows_of_exact_old D old wind stage small] at exactRow
    have q := congrArg (fun z : Z => z.fst.snd) exactRow
    change D • b.omittedPressure (stage j).snd = 0 at q
    exact (smul_eq_zero.mp q).resolve_left duration.ne'
  · intro vanish
    have embeddedRows (j : Fin 2) : b.fullMetric.rawResidual b.fullV b.fullTrace D (embed old)
        (fun i => retained (wind i)) (fun i => embed (stage i)) j = 0 := by
      rw [b.omitted_rows_of_exact_old D old wind stage small, vanish j, smul_zero]
      rfl
    have embedded := raw_to_scaled_stages b.fullMetric b.fullV b.fullTrace D (embed old)
      (fun i => retained (wind i)) (fun i => embed (stage i)) embeddedRows
    obtain ⟨unique, _, identifies⟩ := exact_stages_exists_unique (b.fullMetric.viscous b.fullV)
      (b.fullMetric.viscous_nonneg _ passive) (b.fullMetric.flux b.fullTrace) D duration.le
      (b.fullMetric.state (embed old)) (fun i => WithLp.toLp 2 (b.fullMetric.dual (retained (wind i)), 0))
    have agreement : (fun i => b.fullMetric.state (fullStage i)) =
        (fun i => b.fullMetric.state (embed (stage i))) :=
      (identifies _ full).trans (identifies _ embedded).symm
    funext j
    have same := congrArg b.fullMetric.unscale (congrFun agreement j)
    simpa only [unscale_state] using same

end Blocks
end OmittedRows

section SourceOnlyControl

private def controlMetric : Metric ℝ ℝ :=
  ⟨ContinuousLinearEquiv.refl ℝ ℝ, ContinuousLinearEquiv.refl ℝ ℝ⟩

private def controlSource : EnergyState ℝ ℝ := WithLp.toLp 2 (1, 0)

private def controlStage (i : Fin 2) : EnergyState ℝ ℝ :=
  if i = 0 then WithLp.toLp 2 (38 / 41, 14 / 41) else WithLp.toLp 2 (22 / 41, 34 / 41)

/-- Exact reduced oscillator stages have nonzero heights despite zero
source height, so an added identity trace sees a nonzero return. -/
theorem source_pressure_zero_stage_return_nonzero :
    (∀ i, controlMetric.rawResidual 0 (ContinuousLinearMap.id ℝ ℝ) 1 controlSource
      (fun _ => 0) controlStage i = 0) ∧
    (ContinuousLinearMap.id ℝ ℝ).adjoint (controlMetric.stiffness controlSource.snd) = 0 ∧
    (∀ i, (ContinuousLinearMap.id ℝ ℝ).adjoint (controlMetric.stiffness (controlStage i).snd) ≠ 0) := by
  constructor
  · intro j
    fin_cases j <;> (apply WithLp.ofLp_injective 2; apply Prod.ext) <;>
      norm_num [Metric.rawResidual, Metric.mass, Metric.stiffness, controlMetric, controlSource,
        controlStage, inverseTableau, smul_eq_mul]
  constructor
  · simp [controlMetric, controlSource, Metric.stiffness]
  · intro j
    fin_cases j <;> norm_num [controlMetric, controlStage, Metric.stiffness]

end SourceOnlyControl

end
end Navier.FreeSurfaceResponseCurl.VelocityMemory
