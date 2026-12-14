import Navier.FreeSurfaceResponseCurl.VelocityMemory.WeakOperator
import Navier.VelocityMemorySource.Meaning
import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.GeometryContact

/-! B5 uses one frozen graph and changes only the stored short-wave velocity. -/

namespace Navier.FreeSurfaceResponseCurl.VelocityMemory

open Aeneas Aeneas.Std Result
open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open NavierVelocityMemorySource (keeps initialFactorWord initial_factor_rows keep_velocity_call)
open ReciprocalGraph
open scoped RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

/-- Extend height on its complete following support, and then perform the
native selection on the velocity words only. -/
def sourceWords {ν κ expanded : Type} (endpoint : StateWords ν κ)
    (prior : expanded → Option κ) (waves : WaveWords ν) (first second : Bool) : StateWords ν expanded :=
  { endpoint.extendHeight prior with
    velocity := fun i => if keeps (waves i 0) (waves i 1) first second then endpoint.velocity i else 0#u64
    finiteVelocity := by
      intro i
      split_ifs
      · exact endpoint.finiteVelocity i
      · simp }

/-- The emitted selector determines every retained velocity word. All stored
B4 heights are reindexed in the same way for every selector setting. -/
theorem source_words_contact {ν κ expanded : Type} (endpoint : StateWords ν κ)
    (prior : expanded → Option κ) (waves : WaveWords ν) (first second : Bool) :
    (sourceWords endpoint prior waves first second).height = (endpoint.extendHeight prior).height ∧
    ∀ i b, NavierVelocityMemorySource.keep_velocity_pair (waves i 0) (waves i 1) first second = ok b →
      (sourceWords endpoint prior waves first second).velocity i = if b then endpoint.velocity i else 0#u64 := by
  refine ⟨rfl, ?_⟩
  intro i b native
  rw [keep_velocity_call, Result.ok.injEq] at native
  simp only [sourceWords, native]

section GenericStage

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "Z" => EnergyState V H

omit [CompleteSpace V] [CompleteSpace H] in
private theorem inverse_constant (z : Z) (j : Fin 2) :
    inverseTableau (fun _ => z) j = ((initialFactorWord j).val : ℝ) • z := by
  rw [inverseTableau_source, ← Finset.sum_smul, initial_factor_rows]

/-- Duration-scaled weak source of the reciprocal B5 homogeneous problem. -/
def initialVelocityRows (s : Metric V H) (δv : V) (j : Fin 2) : Z :=
  WithLp.toLp 2 (((initialFactorWord j).val : ℝ) • s.mass δv, 0)

theorem initial_velocity_square (s : Metric V H) (δv : V) :
    weakSourceSquare s (initialVelocityRows s δv) = 4 * inner ℝ δv (s.mass δv) := by
  have inverseMass : s.massInverse (s.mass δv) = δv := by
    have contact : s.dual (s.mass δv) = s.velocity δv := by
      apply ext_inner_left ℝ
      intro u
      simp [Metric.dual, Metric.mass, ContinuousLinearMap.adjoint_inner_right]
    simp [Metric.massInverse, contact]
  have row (j : Fin 2) : s.normSquare (initialVelocityRows s δv j) =
      ((initialFactorWord j).val : ℝ) ^ 2 * inner ℝ δv (s.mass δv) := by
    simp only [Metric.normSquare, initialVelocityRows, WithLp.toLp_fst, WithLp.toLp_snd,
      inner_zero_left, add_zero, map_smul, real_inner_smul_left, real_inner_smul_right, inverseMass]
    rw [real_inner_comm (s.mass δv) δv]
    ring
  simp only [weakSourceSquare, row]
  norm_num [initialFactorWord]
  ring

private theorem initial_rows (s : Metric V H) (K : V →L[ℝ] V) (B : V →L[ℝ] H)
    (D : ℝ) (δv : V) (stage : Fin 2 → Z) (j : Fin 2)
    (row : s.rawResidual K B D (WithLp.toLp 2 (δv, 0)) (fun _ => 0) stage j = 0) :
    s.rawResidual K B D 0 (fun _ => 0) stage j = initialVelocityRows s δv j := by
  have difference : s.rawResidual K B D 0 (fun _ => 0) stage j -
      s.rawResidual K B D (WithLp.toLp 2 (δv, 0)) (fun _ => 0) stage j = initialVelocityRows s δv j := by
    simp only [Metric.rawResidual, sub_zero, inverseTableau_sub, inverse_constant, initialVelocityRows]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change WithLp.fst (_ - _ : Z) = _
      simp only [WithLp.sub_fst, WithLp.toLp_fst, WithLp.smul_fst, map_sub, map_smul]
      module
    · change WithLp.snd (_ - _ : Z) = (0 : H)
      simp only [WithLp.sub_snd, WithLp.toLp_snd, WithLp.smul_snd, smul_zero, sub_zero, sub_self]
  simpa only [row, sub_zero] using difference

theorem homogeneous_difference (K : V →L[ℝ] V) (B : V →L[ℝ] H) (D : ℝ) (carry reset : Z)
    (wind carryStage resetStage : Fin 2 → Z) (hc : Stages K B D carry wind carryStage)
    (hr : Stages K B D reset wind resetStage) :
    Stages K B D (carry - reset) (fun _ => 0) (fun j => carryStage j - resetStage j) := by
  intro j
  have source : (fun i => (carryStage i - resetStage i) - (carry - reset)) =
      (fun i => (carryStage i - carry) - (resetStage i - reset)) := by
    funext i
    abel
  rw [source, inverseTableau_sub, coupled_sub, smul_sub, smul_zero]
  rw [sub_add_sub_comm, hc j, hr j, sub_self]

theorem homogeneous_add (K : V →L[ℝ] V) (B : V →L[ℝ] H) (D : ℝ) (first second : Z)
    (firstStage secondStage : Fin 2 → Z)
    (hf : Stages K B D first (fun _ => 0) firstStage)
    (hs : Stages K B D second (fun _ => 0) secondStage) :
    Stages K B D (first + second) (fun _ => 0) (fun j => firstStage j + secondStage j) := by
  intro j
  have temporal : inverseTableau (fun i => (firstStage i + secondStage i) - (first + second)) j =
      inverseTableau (fun i => firstStage i - first) j +
        inverseTableau (fun i => secondStage i - second) j := by
    unfold inverseTableau
    split_ifs <;> module
  have coupling (u v : Z) : coupled K B (u + v) = coupled K B u + coupled K B v := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simp [coupled, map_add]
      abel
    · simp [coupled, map_add, add_comm]
  rw [temporal, coupling, smul_add, add_add_add_comm, hf j, hs j, smul_zero, add_zero]

theorem b5_weak_difference (s : Metric V H) (K : V →L[ℝ] V) (B : V →L[ℝ] H)
    (D : ℝ) (carry reset : Z) (wind : Fin 2 → V) (carryStage resetStage : Fin 2 → Z)
    (sameHeight : carry.snd = reset.snd)
    (hc : Stages (s.viscous K) (s.flux B) D (s.state carry)
      (fun j => WithLp.toLp 2 (s.dual (wind j), 0)) carryStage)
    (hr : Stages (s.viscous K) (s.flux B) D (s.state reset)
      (fun j => WithLp.toLp 2 (s.dual (wind j), 0)) resetStage) (j : Fin 2) :
    s.rawResidual K B D 0 (fun _ => 0) (fun i => s.unscale (carryStage i - resetStage i)) j =
      initialVelocityRows s (carry.fst - reset.fst) j := by
  have source : carry - reset = WithLp.toLp 2 (carry.fst - reset.fst, 0) := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl (sub_eq_zero.mpr sameHeight)
  have stages := homogeneous_difference _ _ _ _ _ _ _ _ hc hr
  rw [← state_sub s, source] at stages
  apply initial_rows
  have loadZero : (fun _ : Fin 2 => WithLp.toLp 2 (s.dual (0 : V), (0 : H))) = (fun _ => (0 : Z)) := by
    funext j
    apply WithLp.ofLp_injective 2
    exact Prod.ext (map_zero _) rfl
  exact s.raw_zero_of_exact_stages K B D _ (fun _ => 0) _ (loadZero.symm ▸ stages) j

end GenericStage

section Selectors

variable {ν κ expanded : Type} [Fintype ν] [Fintype expanded]

local notation "Z" => EnergyState (Coordinates ν) (Coordinates expanded)

omit [Fintype ν] [Fintype expanded] in
/-- The sparse native difference vector copies just the removed words. -/
theorem selector_delta_words (endpoint : StateWords ν κ) (prior : expanded → Option κ)
    (waves : WaveWords ν) (first second : Bool) (i : ν) (kept : Bool)
    (called : NavierVelocityMemorySource.keep_velocity_pair (waves i 0) (waves i 1) first second = ok kept) :
    let carry := (sourceWords endpoint prior waves false false).decode
    let reset := (sourceWords endpoint prior waves first second).decode
    (carry.fst - reset.fst) i = wordValue (if kept then 0#u64 else endpoint.velocity i).val := by
  intro carry reset
  have keepAll : NavierVelocityMemorySource.keep_velocity_pair (waves i 0) (waves i 1) false false = ok true := by
    rw [keep_velocity_call]
    rfl
  have wc := (source_words_contact endpoint prior waves false false).2 i true keepAll
  have wr := (source_words_contact endpoint prior waves first second).2 i kept called
  change wordValue ((sourceWords endpoint prior waves false false).velocity i).val -
      wordValue ((sourceWords endpoint prior waves first second).velocity i).val = _
  rw [wc, wr]
  have zero : wordValue (0#u64).val = 0 := by
    have decoded : Navier.Semantics.BinaryEncoding.decode .binary64 0 = some 0 := rfl
    change wordValue 0 = 0
    simp [wordValue, decoded]
  cases kept
  · change wordValue (endpoint.velocity i).val - wordValue (0#u64).val = wordValue (endpoint.velocity i).val
    rw [zero, sub_zero]
  · change wordValue (endpoint.velocity i).val - wordValue (endpoint.velocity i).val = wordValue (0#u64).val
    rw [zero, sub_self]

omit [Fintype ν] [Fintype expanded] in
theorem source_selector_add (endpoint : StateWords ν κ) (prior : expanded → Option κ)
    (waves : WaveWords ν) :
    let carried := (sourceWords endpoint prior waves false false).decode
    let onlyFirst := (sourceWords endpoint prior waves true false).decode
    let onlySecond := (sourceWords endpoint prior waves false true).decode
    let both := (sourceWords endpoint prior waves true true).decode
    (carried - onlyFirst : Z) + (carried - onlySecond) = carried - both := by
  intro carried onlyFirst onlySecond both
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply PiLp.ext
    intro i
    dsimp only [carried, onlyFirst, onlySecond, both, StateWords.decode, sourceWords]
    simp only [WithLp.ofLp_fst, WithLp.sub_fst, WithLp.add_fst, PiLp.sub_apply, PiLp.add_apply,
      WithLp.toLp_fst]
    change wordValue (if keeps (waves i 0) (waves i 1) false false then endpoint.velocity i else 0#u64).val -
      wordValue (if keeps (waves i 0) (waves i 1) true false then endpoint.velocity i else 0#u64).val +
      (wordValue (if keeps (waves i 0) (waves i 1) false false then endpoint.velocity i else 0#u64).val -
        wordValue (if keeps (waves i 0) (waves i 1) false true then endpoint.velocity i else 0#u64).val) =
      wordValue (if keeps (waves i 0) (waves i 1) false false then endpoint.velocity i else 0#u64).val -
        wordValue (if keeps (waves i 0) (waves i 1) true true then endpoint.velocity i else 0#u64).val
    by_cases first : (waves i 0).val = 1 ∧ (waves i 1).val = 4
    · simp [keeps, first]
    · by_cases second : (waves i 0).val = 2 ∧ (waves i 1).val = 4 <;> simp [keeps, first, second]
  · have same (a b : Bool) : (sourceWords endpoint prior waves a b).decode.snd = carried.snd := rfl
    change carried.snd - onlyFirst.snd + (carried.snd - onlySecond.snd) = carried.snd - both.snd
    rw [show onlyFirst.snd = carried.snd from same true false,
      show onlySecond.snd = carried.snd from same false true, show both.snd = carried.snd from same true true]
    simp

/-- Uniqueness on the shared graph gives the exact complete-path split,
so any signed endpoint functional adds across the two physical wave pairs. -/
theorem source_selector_response_add (s : Metric (Coordinates ν) (Coordinates expanded))
    (K : Coordinates ν →L[ℝ] Coordinates ν) (B : Coordinates ν →L[ℝ] Coordinates expanded)
    (D : ℝ) (viscosity : ∀ v, 0 ≤ inner ℝ v (K v)) (duration : 0 ≤ D)
    (endpoint : StateWords ν κ) (prior : expanded → Option κ) (waves : WaveWords ν)
    (first second both : Fin 2 → Z) :
    let carried := (sourceWords endpoint prior waves false false).decode
    let reset := fun a b => (sourceWords endpoint prior waves a b).decode
    let δ := fun a b => s.state (carried - reset a b)
    let solves := fun a b stage => Stages (s.viscous K) (s.flux B) D (δ a b) (fun _ => 0) stage
    solves true false first → solves false true second → solves true true both →
    both = (fun j => first j + second j) := by
  intro carried reset δ solves hf hs hb
  have source : δ true false + δ false true = δ true true := by
    have sum := congrArg s.state (source_selector_add endpoint prior waves)
    change _ = _ at sum
    trans s.state ((carried - reset true false) + (carried - reset false true))
    · apply WithLp.ofLp_injective 2
      apply Prod.ext <;> simp [δ, Metric.state, map_add]
    · exact sum
  have stages := homogeneous_add _ _ D _ _ first second hf hs
  rw [source] at stages
  obtain ⟨unique, _, identical⟩ := exact_stages_exists_unique (s.viscous K) (s.viscous_nonneg K viscosity)
    (s.flux B) D duration (δ true true) (fun _ => 0)
  exact (identical _ hb).trans (identical _ stages).symm

end Selectors
end
end Navier.FreeSurfaceResponseCurl.VelocityMemory
