import Navier.CyclicTail.Capture.Replay
import Navier.CyclicTail.Admissible
import Navier.FourierSchurCapture.Recovery
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Bind the cyclic strong stencil to the six measured Schur maps. -/

namespace Navier.CyclicTail

open Aeneas Aeneas.Std NavierCyclicTailCapture
open FourierResidualHalo (Row Cube Step Stencil port)
open FourierSchurCapture (Core Port Measurement)
open HomPolyCapture.Meaning.FourierSchur (DiskCaps value)
open AccretiveSchurReturn (Blocks recovery)
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

set_option autoImplicit false

theorem Admissible.of_capture {γ : ℝ} (floor : U16)
    (run : hom_poly.cyclic.check_cyclic_tail_floor floor = Result.ok hom_poly.kernel.HomStatus.Ok)
    (h : γ ≤ (floor.val : ℝ) / 10000) : Admissible γ := by
  obtain ⟨_, hu, scan⟩ := check_cyclic_tail_floor_sound floor run
  refine (Admissible.of_near scan (by omega)).mono (h.trans ?_)
  rw [Nat.cast_sub (by omega : floor.val ≤ 10000)]
  push_cast
  linarith

namespace Realization

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    {H : T →L[ℝ] T} (R : Realization H)

/-- Parseval identifies the realization with a subspace of the full lattice. -/
noncomputable def embedding : T →ₗᵢ[ℝ] Lattice where
  toFun y := ⟨fun k => R.coord k y, memℓp_gen (by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (R.parseval y).summable)⟩
  map_add' y z := lp.ext (funext fun k => map_add (R.coord k) y z)
  map_smul' c y := lp.ext (funext fun k => map_smul (R.coord k) c y)
  norm_map' y := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (Lattice.realization.parseval _).unique (R.parseval y)

theorem operator_embedding (y : T) :
    Lattice.operator (R.embedding y) = R.embedding (H y) := by
  apply lp.ext
  funext k
  exact (Lattice.realization.action (R.embedding y) k).trans (R.action y k).symm

include R in
theorem coercive {γ : ℝ} (h : Admissible γ) (y : T) : γ * ‖y‖ ^ 2 ≤ ⟪H y, y⟫_ℝ := by
  simpa only [R.operator_embedding, R.embedding.norm_map, R.embedding.inner_map_map]
    using h (R.embedding y)

noncomputable def component (a : Row) : T →L[ℝ] ℝ :=
  (EuclideanSpace.proj a.2).comp (R.coord a.1)

theorem components (y : T) :
    HasSum (fun a => (R.component a y) ^ 2) (‖y‖ ^ 2) := by
  let f : Row → ℝ := fun a => (R.component a y) ^ 2
  have each (k : Wave) : ∑' i, f (k, i) = ‖R.coord k y‖ ^ 2 := by
    rw [tsum_fintype, EuclideanSpace.real_norm_sq_eq]
    rfl
  have hs : Summable f := (summable_prod_of_nonneg (f := f) (fun _ => sq_nonneg _)).mpr
    ⟨fun _ => (hasSum_fintype _).summable, by simp only [each]; exact (R.parseval y).summable⟩
  have ht : ∑' a, f a = ‖y‖ ^ 2 := by
    rw [hs.tsum_prod]
    simp only [each]
    exact (R.parseval y).tsum_eq
  exact ht ▸ hs.hasSum

private theorem step_neighbor (k : Wave) (j : Fin 3) (s : Bool) :
    Step (neighbor k j s) k := by
  refine ⟨j, ?_, fun i hi => (if_neg hi).symm⟩
  cases s <;> simp [neighbor, sign]

private theorem outside {k : Wave} (h : tail k) : ¬ Cube 2 k := by
  obtain ⟨i, hi⟩ := h
  intro hm
  have := hm i
  omega

variable {n : ℕ} {C W : Core n →L[ℝ] T}

private noncomputable def stencil
    (hc : ∀ x a, a ∉ port → R.component a (C x) = 0)
    (hw : ∀ x a, a ∉ FourierResidualHalo.tail 4 → R.component a (W x) = 0) :
    Stencil R.component C W H where
  source := port
  buffer := FourierResidualHalo.tail 4
  edge q k := ¬Cube 2 k.1 ∧ Step q.1 k.1
  source_zero := hc
  buffer_zero := hw
  locality y k diag off := by
    have zero (j : Fin 3) (s : Bool) : block k.1 j s (R.coord (neighbor k.1 j s) y) = 0 := by
      by_cases h : tail k.1
      · have hv : R.coord (neighbor k.1 j s) y = 0 := by
          ext i
          exact off (neighbor k.1 j s, i) ⟨outside h, step_neighbor k.1 j s⟩
        simp [hv, block, project]
      · simp [block, h]
    change (R.coord k.1 (H y)) k.2 = 0
    simp only [R.action, zero, Finset.sum_const_zero, add_zero]
    exact diag

variable [CompleteSpace T] {b r p : ℕ}

/-- Zero extension and the signed formula determine the residual support and tail floor. -/
theorem certified (L : Blocks (Core n) T) (R : Realization L.H)
    (A : Core n →L[ℝ] Core n) (W : Core n →L[ℝ] T)
    (hc : ∀ x a, a ∉ port → R.component a (L.C x) = 0)
    (hw : ∀ x a, a ∉ FourierResidualHalo.tail 4 → R.component a (W x) = 0)
    (buffer : Fin b ↪ Row) (full : Fin r ↪ Row) (obs : Fin p ↪ Row)
    (hb : FourierResidualHalo.tail 4 ⊆ Set.range buffer)
    (hr : FourierResidualHalo.tail 5 ⊆ Set.range full)
    (J : Port R.component obs (A.comp L.B))
    (caps : DiskCaps) (floor target : U64) {grid a w M₂ : ℝ} (hg : 0 < grid)
    (tailBound : Admissible (value grid floor)) (disk : caps.Accepted floor target)
    (ma : Measurement A EuclideanSpace.proj a)
    (mw : Measurement W (R.component ∘ buffer) w)
    (mp : Measurement (adjoint (A.comp L.B)) (R.component ∘ obs) (value grid caps.row))
    (mr : Measurement (L.residual W) (R.component ∘ full) (value grid caps.residual))
    (mj : Measurement (J.proj.comp (L.residual W)) (R.component ∘ obs) (value grid caps.port_residual))
    (me : Measurement (ContinuousLinearMap.id ℝ (Core n) - A.comp (L.D + L.B.comp W))
      EuclideanSpace.proj (value grid caps.finite))
    (hδ : value grid target < 1)
    (hm : recovery (value grid target) (value grid floor) a w
      (value grid caps.row) (value grid caps.residual) ≤ M₂) :
    L.Certified A (value grid target) M₂ := by
  let F := R.stencil hc hw
  refine FourierSchurCapture.certified L A W R.component R.components F buffer full obs hb ?_
    J caps floor target hg disk ma mw mp mr mj me (R.coercive tailBound) hδ hm
  apply Set.Subset.trans _ hr
  apply F.outgoing_cube _ (Set.Subset.rfl) (fun _ _ h => h)
  rintro a ⟨ha, q, hq, step⟩
  exact ⟨ha, q, hq, step.reverse⟩

end Realization
end Navier.CyclicTail

/-- info: 'Navier.CyclicTail.Admissible.of_capture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Admissible.of_capture

/-- info: 'Navier.CyclicTail.Realization.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Realization.certified
