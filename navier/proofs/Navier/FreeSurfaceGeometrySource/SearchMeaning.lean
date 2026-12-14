import Navier.FreeSurfaceGeometrySource.AdmissionGraph
import Navier.FreeSurfaceGeometrySource.AdmissionRay
import Navier.FreeSurfaceGeometrySource.AdmissionRequirements
import Navier.FreeSurfaceGeometrySource.Calculus
import Navier.FreeSurfaceGeometrySource.WaveBounds
import Mathlib.Topology.Order.IntermediateValue

/-! Concrete original-word query facts and the propositions carried by the
ordered finite search. These are proved admission facts, not runtime flags. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.SearchMeaning

open free_surface.geometry Arithmetic

noncomputable def real (word : I128) : ℝ := (word.val : ℝ)/scale

def In (interval : Interval) (parameter : ℝ) : Prop :=
  real interval.lower ≤ parameter ∧ parameter ≤ real interval.upper

def Domain (query : Query) (parameter : ℝ) : Prop :=
  0 ≤ parameter ∧ parameter ≤ real query.ray.cutoff

def Root (query : Query) (parameter : ℝ) : Prop :=
  Meaning.clearance query.graph query.words parameter = 0

def Exists (query : Query) (interval : Interval) : Prop :=
  ∃ parameter, In interval parameter ∧ Root query parameter

def Excluded (query : Query) (interval : Interval) : Prop :=
  ∀ parameter, In interval parameter → ¬ Root query parameter

def PrefixFree (query : Query) (endpoint : I128) : Prop :=
  ∀ parameter, 0 ≤ parameter → parameter < real endpoint → ¬ Root query parameter

def Miss (query : Query) : Prop :=
  ∀ parameter, Domain query parameter → ¬ Root query parameter

structure Facts (query : Query) : Prop where
  graph : AdmissionGraph.Sound query.graph
  ray : Meaning.RayDecoded query.ray query.words
  requirements : AdmissionRequirements.Sound query.requirements
  above : query.graph.height.val < (Arrays.at3 query.ray.origin 2).lower.val
  cutoff_nonnegative : 0 ≤ query.ray.cutoff.val

theorem query_admitted {graph : Graph} {words : RayWords} {requirements : Requirements}
    {work after : Meter} {cancelled : Bool} {returned : Query}
    (graphSound : AdmissionGraph.Sound graph) (requirementsSound : AdmissionRequirements.Sound requirements)
    (called : admit_query graph words requirements work cancelled = ok (.Ok returned, after)) :
    Facts returned := by
  obtain ⟨sameGraph, sameWords, sameRequirements, rayDecoded, above, cutoffNonnegative⟩ :=
    AdmissionRay.query_decoded called
  constructor
  · rw [sameGraph]
    exact graphSound
  · rw [sameWords]
    exact rayDecoded
  · rw [sameRequirements]
    exact requirementsSound
  · rw [sameGraph]
    exact above
  · exact cutoffNonnegative

theorem height_bound {graph : Graph} (sound : AdmissionGraph.Sound graph) (x y : ℝ) :
    |Meaning.height graph x y| * scale ≤ graph.height.val := by
  have modeBound : ∀ mode : Fin 3,
      |Meaning.modeHeight graph mode x y| * scale ≤ (Arrays.at3 graph.amplitudes mode).val := by
    intro mode
    exact (mul_le_mul_of_nonneg_right
      ((WaveBounds.mode_height_bound graph mode x y).trans (sound.amplitude_bounds mode))
      scale_pos.le).trans_eq (by field_simp [ne_of_gt scale_pos])
  have firstTriangle := abs_add_le (Meaning.modeHeight graph 0 x y) (Meaning.modeHeight graph 1 x y)
  have lastTriangle := abs_add_le
    (Meaning.modeHeight graph 0 x y+Meaning.modeHeight graph 1 x y) (Meaning.modeHeight graph 2 x y)
  have firstScaled := mul_le_mul_of_nonneg_right firstTriangle scale_pos.le
  have lastScaled := mul_le_mul_of_nonneg_right lastTriangle scale_pos.le
  have heightReal : (graph.height.val : ℝ) = (Arrays.at3 graph.amplitudes 0).val+
      (Arrays.at3 graph.amplitudes 1).val+(Arrays.at3 graph.amplitudes 2).val := by
    exact_mod_cast sound.height_sum
  change |Meaning.modeHeight graph 0 x y+Meaning.modeHeight graph 1 x y+
    Meaning.modeHeight graph 2 x y| * scale ≤ graph.height.val
  nlinarith only [firstScaled, lastScaled, modeBound 0, modeBound 1, modeBound 2, heightReal]

theorem clearance_continuous (query : Query) : Continuous (Meaning.clearance query.graph query.words) :=
  (Calculus.clearance_contDiff query.graph query.words).continuous

theorem origin_positive {query : Query} (facts : Facts query) :
    0 < Meaning.clearance query.graph query.words 0 := by
  have zBound := (facts.ray.origin 2).1
  have above : (query.graph.height.val : ℝ) < (Arrays.at3 query.ray.origin 2).lower.val := by
    exact_mod_cast facts.above
  have etaBound := height_bound facts.graph (Meaning.origin query.words 0) (Meaning.origin query.words 1)
  have etaUpper := (mul_le_mul_of_nonneg_right (le_abs_self _) scale_pos.le).trans etaBound
  simp only [Meaning.clearance, Meaning.position, mul_zero, add_zero]
  nlinarith only [zBound, above, etaUpper, scale_pos]

theorem exists_of_endpoint_signs {query : Query} {interval : Interval}
    (ordered : interval.lower.val ≤ interval.upper.val)
    (first : 0 ≤ Meaning.clearance query.graph query.words (real interval.lower))
    (last : Meaning.clearance query.graph query.words (real interval.upper) ≤ 0) :
    Exists query interval := by
  have realOrdered : real interval.lower ≤ real interval.upper :=
    div_le_div_of_nonneg_right (by exact_mod_cast ordered) scale_pos.le
  obtain ⟨parameter, inside, equal⟩ := intermediate_value_Icc' realOrdered
    (clearance_continuous query).continuousOn ⟨last, first⟩
  exact ⟨parameter, inside, equal⟩

#print axioms query_admitted
#print axioms height_bound
#print axioms origin_positive
#print axioms exists_of_endpoint_signs

end Navier.FreeSurfaceGeometrySource.SearchMeaning
