import Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion

/-! Exact cancellation in an actual endpoint fiber. A nonzero tangent harmonic spanning an
integer number of turns contributes zero to every grouped coordinate before interval evaluation. -/

namespace Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion

open scoped BigOperators

noncomputable section

private def atKey (R : Reference) (G : Geometry) (j : Fin 3) (k : Key) (t : Term) : ℝ :=
  if key R G t = k then coefficient R G j t else 0

/-- Contribution of one labelled stress source to a single complete coefficient fiber. -/
def sourceCoefficient (R : Reference) (G : Geometry) (j : Fin 3) (k : Key) (s : Source) : ℝ :=
  ∑ e ∈ endpointChoices (tangentFrequency R G s 0) ×ˢ endpointChoices (tangentFrequency R G s 1),
    ∑ lane : Bool, atKey R G j k (⟨s, e⟩, lane)

/-- The per-source decomposition includes every endpoint at a key with its original multiplicity. -/
theorem groupCoefficient_eq_sum_sources (R : Reference) (G : Geometry) (j : Fin 3) (k : Key) :
    groupCoefficient R G j k = ∑ s ∈ sources R, sourceCoefficient R G j k s := by
  rw [groupCoefficient, AbsolutePatchGrouping.coefficientSum, Finset.sum_filter, terms,
    Finset.sum_product, nodes, Finset.sum_sigma]
  rfl

/-- Vary the endpoint of tangent `d`, keeping the other tangent choice and source fixed. -/
private def endpointNode (s : Source) (d : Fin 2) (upper other : Bool) : Node :=
  ⟨s, if d = 0 then (upper, other) else (other, upper)⟩

private theorem lifted_end (R : Reference) (G : Geometry) (s : Source) (d : Fin 2) (other : Bool) :
    liftedTurns R G (endpointNode s d true other) = liftedTurns R G (endpointNode s d false other) +
      (tangentFrequency R G s d : ℝ) * G.span d := by
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  all_goals simp [liftedTurns, endpointNode, edgeTurns]; ring

private theorem key_end (R : Reference) (G : Geometry) (s : Source) (d : Fin 2)
    (other lane : Bool) {turns : ℤ} (whole : (tangentFrequency R G s d : ℝ) * G.span d = turns) :
    key R G (endpointNode s d true other, lane) = key R G (endpointNode s d false other, lane) := by
  have same : normalizedTurns R G (endpointNode s d true other) =
      normalizedTurns R G (endpointNode s d false other) := by
    rw [normalizedTurns, lifted_end, whole, Int.fract_add_intCast, normalizedTurns]
  change Key.mk _ (normalizedTurns R G (endpointNode s d true other)) lane =
    Key.mk _ (normalizedTurns R G (endpointNode s d false other)) lane
  rw [same]
  rfl

private theorem edgeWeight_end {m : ℤ} (hm : m ≠ 0) (h : ℝ) :
    edgeWeight m h true = -edgeWeight m h false := by simp [edgeWeight, hm, div_eq_mul_inv]

private theorem nodeCoefficient_end (R : Reference) (G : Geometry) (j : Fin 3) (s : Source)
    (d : Fin 2) (other : Bool) (nonzero : tangentFrequency R G s d ≠ 0) :
    nodeCoefficient R G j (endpointNode s d true other) =
      -nodeCoefficient R G j (endpointNode s d false other) := by
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  all_goals
    simp only [nodeCoefficient, nodePower, endpointNode, Fin.isValue, if_pos, one_ne_zero, if_false,
      edgeWeight_end nonzero, Complex.ofReal_neg]
    ring

private theorem atKey_end (R : Reference) (G : Geometry) (j : Fin 3) (k : Key) (s : Source)
    (d : Fin 2) (other lane : Bool) (nonzero : tangentFrequency R G s d ≠ 0)
    {turns : ℤ} (whole : (tangentFrequency R G s d : ℝ) * G.span d = turns) :
    atKey R G j k (endpointNode s d true other, lane) =
      -atKey R G j k (endpointNode s d false other, lane) := by
  simp only [atKey, key_end R G s d other lane whole, coefficient, nodeCoefficient_end R G j s d other nonzero,
    Complex.neg_re, Complex.neg_im]
  split <;> cases lane <;> simp

/-- If a nonzero tangent harmonic spans an integer number of cycles, every individual key
and lane receives opposite endpoint coefficients at identical normalized phase and power. -/
theorem sourceCoefficient_zero_of_integer_span (R : Reference) (G : Geometry) (j : Fin 3) (k : Key)
    (s : Source) (d : Fin 2) (nonzero : tangentFrequency R G s d ≠ 0)
    {turns : ℤ} (whole : (tangentFrequency R G s d : ℝ) * G.span d = turns) :
    sourceCoefficient R G j k s = 0 := by
  rw [sourceCoefficient, Finset.sum_product]
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  · have cancel (v lane : Bool) :
        atKey R G j k (⟨s, true, v⟩, lane) = -atKey R G j k (⟨s, false, v⟩, lane) :=
      atKey_end R G j k s 0 v lane nonzero whole
    rw [endpointChoices, if_neg nonzero, Fintype.sum_bool]
    simp only [cancel, Finset.sum_neg_distrib, neg_add_cancel]
  · have cancel (u lane : Bool) :
        atKey R G j k (⟨s, u, true⟩, lane) = -atKey R G j k (⟨s, u, false⟩, lane) :=
      atKey_end R G j k s 1 u lane nonzero whole
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [endpointChoices, if_neg nonzero, Fintype.sum_bool]
    simp only [cancel, Finset.sum_neg_distrib, neg_add_cancel]

/-- Skipping any such sources leaves each exact group coefficient unchanged, so their
individual endpoint intervals are never charged to the output width. -/
theorem groupCoefficient_skip_integer_spans (R : Reference) (G : Geometry) (j : Fin 3) (k : Key)
    (retained : Finset Source) (subset : retained ⊆ sources R)
    (omitted : ∀ s ∈ sources R, s ∉ retained → ∃ d : Fin 2, tangentFrequency R G s d ≠ 0 ∧
      ∃ turns : ℤ, (tangentFrequency R G s d : ℝ) * G.span d = turns) :
    groupCoefficient R G j k = ∑ s ∈ retained, sourceCoefficient R G j k s := by
  rw [groupCoefficient_eq_sum_sources]
  symm
  refine Finset.sum_subset subset fun s hs missing => ?_
  obtain ⟨d, nonzero, turns, span⟩ := omitted s hs missing
  exact sourceCoefficient_zero_of_integer_span R G j k s d nonzero span

end

end Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion.groupCoefficient_skip_integer_spans'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion.groupCoefficient_skip_integer_spans
