import Navier.FreeSurfaceResponseCurl.WetChartHandoff.StoredCell

/-! The quadratic Radau reconstruction on the actual B4 word vertices.
Its Reynolds derivative includes the Eulerian velocity derivative. -/

namespace Navier.FreeSurfaceResponseCurl.WetChartHandoff

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open GraphKinetic (kineticEnergy kineticRate)
open NonlinearWetStage
open Transport (SlabVelocity SlabPoint packed)
open scoped ContDiff Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- Source, first Radau node, and stiffly accurate terminal node. -/
def slabValue (a b c t : ℝ) : ℝ :=
  ((3 * t - 1) * (t - 1)) * a + ((9 / 2) * t * (1 - t)) * b + ((t / 2) * (3 * t - 1)) * c

def slabRate (a b c t : ℝ) : ℝ :=
  (6 * t - 4) * a + ((9 / 2) * (1 - 2 * t)) * b + (3 * t - 1 / 2) * c

@[simp] theorem slabValue_zero (a b c : ℝ) : slabValue a b c 0 = a := by simp [slabValue]
@[simp] theorem slabValue_first (a b c : ℝ) : slabValue a b c (1 / 3) = b := by norm_num [slabValue]
@[simp] theorem slabValue_one (a b c : ℝ) : slabValue a b c 1 = c := by norm_num [slabValue]

theorem slabValue_hasDerivAt (a b c t : ℝ) :
    HasDerivAt (slabValue a b c) (slabRate a b c t) t := by
  unfold slabValue slabRate
  have ht := hasDerivAt_id' t
  have h0 := (((ht.const_mul 3).sub_const 1).mul (ht.sub_const 1)).mul_const a
  have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ht
  have h1 := ((ht.const_mul (9 / 2 : ℝ)).mul hsub).mul_const b
  have h2 := ((ht.div_const 2).mul ((ht.const_mul 3).sub_const 1)).mul_const c
  convert (h0.add h1).add h2 using 1 <;> first | rfl | ring

variable {n : ℕ} {ι : Type} [Fintype ι]
  (c : FrozenCell n ι) (b : c.Branch) {ball : c.Ball b} (candidate : c.StoredCandidate b ball)

def velocitySlab (t : ℝ) : SlabVelocity := fun z x i =>
  slabValue (c.velocity c.rows.source.decode.fst z x i)
    (c.velocity (candidate.words 0).decode.fst z x i)
    (c.velocity (candidate.words 1).decode.fst z x i) t

def velocitySlabRate (t : ℝ) : SlabVelocity := fun z x i =>
  slabRate (c.velocity c.rows.source.decode.fst z x i)
    (c.velocity (candidate.words 0).decode.fst z x i)
    (c.velocity (candidate.words 1).decode.fst z x i) t

def elevationSlab (t : ℝ) (x : Horizontal) : ℝ :=
  slabValue (c.rows.frozenGraph x)
    (endpointGraph c (candidate.words 0) x) (endpointGraph c (candidate.words 1) x) t

def elevationSlabRate (t : ℝ) (x : Horizontal) : ℝ :=
  slabRate (c.rows.frozenGraph x)
    (endpointGraph c (candidate.words 0) x) (endpointGraph c (candidate.words 1) x) t

/-- Both sampled stage states and the source state use the original
normalized node coordinates and the complete unprojected elevation. -/
theorem slab_vertices :
    velocitySlab c b candidate 0 = c.velocity c.rows.source.decode.fst ∧
      elevationSlab c b candidate 0 = c.rows.frozenGraph ∧
      ∀ j, velocitySlab c b candidate (FrozenCell.timeNode j) = c.velocity (candidate.words j).decode.fst ∧
        elevationSlab c b candidate (FrozenCell.timeNode j) = endpointGraph c (candidate.words j) := by
  refine ⟨?_, ?_, ?_⟩
  · funext z x i
    exact slabValue_zero _ _ _
  · funext x
    exact slabValue_zero _ _ _
  · intro j
    fin_cases j
    · constructor
      · funext z x i
        exact slabValue_first _ _ _
      · funext x
        exact slabValue_first _ _ _
    · constructor
      · funext z x i
        exact slabValue_one _ _ _
      · funext x
        exact slabValue_one _ _ _

/-- Exact physical kinetic derivative on the stored reconstruction.
The chart-only affine calculation uses a different path through the same
source and terminal graphs and holds the terminal field fixed. -/
theorem slab_kinetic_rate (t : ℝ) :
    HasDerivAt (fun s => kineticEnergy c.receipt.parameters
      (velocitySlab c b candidate s) (elevationSlab c b candidate s))
      (kineticRate c.receipt.parameters (velocitySlab c b candidate t) (velocitySlabRate c b candidate t)
        (elevationSlab c b candidate t) (elevationSlabRate c b candidate t)) t := by
  apply GraphKinetic.kineticEnergy_hasDerivAt
  · intro i
    have snap (a : ReciprocalGraph.Coordinates (Fin n)) :
        ContDiff ℝ ∞ (fun q : ℝ × SlabPoint => packed (fun z x => c.velocity a z x i) q.2) :=
      (c.velocity_smooth a i).comp contDiff_snd
    change ContDiff ℝ ∞ (fun q : ℝ × SlabPoint =>
      slabValue (packed (fun z x => c.velocity c.rows.source.decode.fst z x i) q.2)
        (packed (fun z x => c.velocity (candidate.words 0).decode.fst z x i) q.2)
        (packed (fun z x => c.velocity (candidate.words 1).decode.fst z x i) q.2) q.1)
    unfold slabValue
    have := snap c.rows.source.decode.fst
    have := snap (candidate.words 0).decode.fst
    have := snap (candidate.words 1).decode.fst
    fun_prop
  · have old : ContDiff ℝ ∞ (fun q : ℝ × Horizontal => c.rows.frozenGraph q.2) :=
      c.frozen_smooth.comp contDiff_snd
    have next (j : Fin 2) : ContDiff ℝ ∞ (fun q : ℝ × Horizontal =>
        endpointGraph c (candidate.words j) q.2) :=
      (ReciprocalGraph.frozenGeometry_smooth _ _ _ _).comp contDiff_snd
    change ContDiff ℝ ∞ (fun q : ℝ × Horizontal =>
      slabValue (c.rows.frozenGraph q.2)
        (endpointGraph c (candidate.words 0) q.2) (endpointGraph c (candidate.words 1) q.2) q.1)
    unfold slabValue
    have := next 0
    have := next 1
    fun_prop
  · intro z x i
    exact slabValue_hasDerivAt _ _ _ t
  · intro x
    exact slabValue_hasDerivAt _ _ _ t

end
end Navier.FreeSurfaceResponseCurl.WetChartHandoff
