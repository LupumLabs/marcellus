import Mhd.Hall.HallDirectionalBall

/-!
# Measured projection and exact removal of a Hall radical component

The normal field contributes a computable mixed Hall rate. A curl component
annihilated by both gathers contributes only its own residual. Neither field
costs a directional margin, and both remain in the endpoint error.
-/

namespace Mhd.HallMidpoint

open HallAdjoint (hallCross)
open NativeHallGuide

noncomputable section

variable {Site : Type*} (grid : Grid Site) (k : Site → ℝ)

section Algebra

variable {z : Density Site}

theorem bilinearRate_zero_of_gathered_current (hw : gatherEdges grid (current grid z) = 0)
    (u : Density Site) : bilinearRate grid k z u = 0 := by
  have he : (fun q ↦ hallCross (k q) (gatherEdges grid (current grid z) q)
      (gatherEdges grid (pairing grid u) q)) = (0 : Density Site) := by
    funext q
    simp [hw, hallCross]
  rw [bilinearRate, bilinearElectric, he, map_zero, map_zero, neg_zero]

theorem bilinearRate_zero_of_gathered_pairing (hp : gatherEdges grid (pairing grid z) = 0)
    (u : Density Site) : bilinearRate grid k u z = 0 := by
  have he : (fun q ↦ hallCross (k q) (gatherEdges grid (current grid u) q)
      (gatherEdges grid (pairing grid z) q)) = (0 : Density Site) := by
    funext q
    simp [hp, hallCross]
  rw [bilinearRate, bilinearElectric, he, map_zero, map_zero, neg_zero]

/-- A translation by a vector with vanishing gathered current changes only the
magnetic argument. This includes every normal translation. -/
theorem midpointResidual_sub_gathered_null (h : ℝ) (x₀ c : Density Site)
    (hw : gatherEdges grid (current grid z) = 0) :
    midpointResidual grid k 0 h x₀ (c - z) =
      midpointResidual grid k 0 h x₀ c - z + (h / 2) • bilinearRate grid k c z := by
  have he : rate grid k (c - z) = bilinearRate grid k c (c - z) := by
    rw [← bilinearRate_self]
    unfold bilinearRate bilinearElectric
    rw [map_sub, map_sub, hw, sub_zero]
  have hr : rate grid k c = bilinearRate grid k c (c - z) + bilinearRate grid k c z := by
    rw [← bilinearRate_self]
    unfold bilinearRate
    rw [← neg_add, ← map_add, ← bilinearElectric_add_right, sub_add_cancel]
  have hz : constant (0 : HallAdjoint.Triple) = (0 : Density Site) := rfl
  rw [midpointResidual, midpointResidual, hz, add_zero, add_zero, he, hr, smul_add]
  abel

/-- Exact projection identity. The two tangent terms may cancel. -/
theorem midpointResidual_projected (h : ℝ) (x₀ c n : Density Site)
    (hn : current grid n = 0) :
    midpointResidual grid k 0 h x₀ (c - n) =
      midpointResidual grid k 0 h x₀ c - n + (h / 2) • bilinearRate grid k c n :=
  midpointResidual_sub_gathered_null grid k h x₀ c (by rw [hn, map_zero])

/-- This holds at every center, hence also preserves every finite increment. -/
theorem midpointResidual_sub_radical (h : ℝ) (x₀ c : Density Site)
    (hw : gatherEdges grid (current grid z) = 0) (hp : gatherEdges grid (pairing grid z) = 0) :
    midpointResidual grid k 0 h x₀ (c - z) = midpointResidual grid k 0 h x₀ c - z := by
  rw [midpointResidual_sub_gathered_null grid k h x₀ c hw,
    bilinearRate_zero_of_gathered_pairing grid k hp, smul_zero, add_zero]

theorem projected_residual_mem_range (h : ℝ) (x₀ c n : Density Site)
    (hc : c - n - x₀ ∈ LinearMap.range (curl grid)) :
    midpointResidual grid k 0 h x₀ c - n ∈ LinearMap.range (curl grid) := by
  rw [midpointResidual, sub_right_comm, sub_right_comm c]
  exact (LinearMap.range (curl grid)).sub_mem hc
    ((LinearMap.range (curl grid)).smul_mem _ (rate_in_range grid k _))

end Algebra

/-- Input `f` is in midpoint units, half the full endpoint defect. -/
def reducedResidual (h : ℝ) (c n z f : Density Site) : Density Site :=
  f - n + (h / 2) • bilinearRate grid k c n - z

section Gathers

/- The product of all three forward averages commutes with curl and current.
If the gathered current vanishes, this product takes a curl into both the
curl range and its orthogonal complement. The magnetic gather factors through
the same product. No Fourier decomposition or grid parity assumption is needed. -/

open HallAdjoint.Periodic (Field)
open HallGuideCovariance

private def averageAlong (s : Equiv.Perm Site) (u : Density Site) : Density Site :=
  (1 / 2 : ℝ) • (u + u ∘ s)

private def cellAverage (u : Density Site) : Density Site :=
  averageAlong grid.wraps.x (averageAlong grid.wraps.y (averageAlong grid.wraps.z u))

private theorem cellAverage_curl (u : Density Site) :
    cellAverage grid (curl grid u) = curl grid (cellAverage grid u) := by
  simp only [cellAverage, averageAlong, map_smul, map_add,
    curl_translate (CommutesWithWraps.wrapX grid), curl_translate (CommutesWithWraps.wrapY grid),
    curl_translate (CommutesWithWraps.wrapZ grid)]

private theorem cellAverage_current (u : Density Site) :
    cellAverage grid (current grid u) = current grid (cellAverage grid u) := by
  simp only [cellAverage, averageAlong, map_smul, map_add,
    current_translate (CommutesWithWraps.wrapX grid),
    current_translate (CommutesWithWraps.wrapY grid),
    current_translate (CommutesWithWraps.wrapZ grid)]

private theorem cellAverage_gathers (u : Density Site) :
    gatherFaces grid (gatherEdges grid u) = cellAverage grid u ∧
    gatherEdges grid (gatherFaces grid u) = cellAverage grid u := by
  let x := forwardAverage grid.wraps.x
  let y := forwardAverage grid.wraps.y
  let z := forwardAverage grid.wraps.z
  have hx : Commute x (y * z) :=
    (average_commute grid.wraps.xy).mul_right (average_commute grid.wraps.xz)
  have hz : Commute z (x * y) :=
    (average_commute grid.wraps.xz.symm).mul_right (average_commute grid.wraps.yz.symm)
  constructor
  · change Field.ofComponents ((x * (y * z)) u.x) ((y * (z * x)) u.y) ((z * (x * y)) u.z) =
      Field.ofComponents ((x * (y * z)) u.x) ((x * (y * z)) u.y) ((x * (y * z)) u.z)
    rw [← mul_assoc y z x, ← hx.eq, hz.eq, mul_assoc]
  · change Field.ofComponents ((y * z * x) u.x) ((z * x * y) u.y) ((x * y * z) u.z) =
      Field.ofComponents ((x * (y * z)) u.x) ((x * (y * z)) u.y) ((x * (y * z)) u.z)
    rw [← hx.eq, mul_assoc z x y, hz.eq, mul_assoc]

private theorem gatherEdges_scatter (u : Density Site) :
    gatherEdges grid (scatter grid u) = scatter grid (gatherEdges grid u) := by
  have commute {s t : Equiv.Perm Site} (h : Commute s t) (v : Scalar Site) :
      (forwardAverage s * forwardAverage t) ((forwardAverage t.symm * forwardAverage s.symm) v) =
      (forwardAverage t.symm * forwardAverage s.symm) ((forwardAverage s * forwardAverage t) v) := by
    have hc : Commute (forwardAverage s * forwardAverage t)
        (forwardAverage t.symm * forwardAverage s.symm) :=
      ((average_commute h.inv_right).mul_right
        (average_commute (Commute.refl s).inv_right)).mul_left
          ((average_commute (Commute.refl t).inv_right).mul_right
            (average_commute h.symm.inv_right))
    exact DFunLike.congr_fun hc.eq v
  have hcomp {a b c d e f : Scalar Site} (h₁ : a = d) (h₂ : b = e) (h₃ : c = f) :
      Field.ofComponents a b c = Field.ofComponents d e f := by rw [h₁, h₂, h₃]
  exact hcomp (commute grid.wraps.yz u.x)
    (commute grid.wraps.xz.symm u.y) (commute grid.wraps.xy u.z)

variable [Fintype Site]

/-- On the curl sector the gathered current test alone implies the second
gather test, for arbitrary commuting periodic wraps and positive spacings. -/
theorem gathered_pairing_zero_of_gathered_current {z : Density Site}
    (hz : z ∈ LinearMap.range (curl grid)) (hw : gatherEdges grid (current grid z) = 0) :
    gatherEdges grid (pairing grid z) = 0 := by
  have hj : current grid (cellAverage grid z) = 0 := by
    rw [← cellAverage_current, ← (cellAverage_gathers grid _).1, hw, map_zero]
  have ha : cellAverage grid z = 0 := by
    obtain ⟨a, rfl⟩ := hz
    apply (nativeSize_eq_zero_iff grid _).mp
    apply sq_eq_zero_iff.mp
    rw [nativeSize_sq, cellAverage_curl, curl_adjoint, ← cellAverage_curl, hj]
    simp [metricPair, HallAdjoint.Periodic.pair, HallAdjoint.dot]
  rw [pairing, LinearMap.comp_apply, gatherEdges_scatter,
    (cellAverage_gathers grid z).2, ha, map_zero]

end Gathers

variable [Fintype Site]

/-- A local witness suffices. The radical component need only be orthogonal
to the remaining displacement, so a partial projection is admissible. -/
structure HallResidualSplit (x₀ c n z : Density Site) : Prop where
  sector : c - n - x₀ ∈ LinearMap.range (curl grid)
  normal : current grid n = 0
  radical : z ∈ LinearMap.range (curl grid)
  gatheredCurrent : gatherEdges grid (current grid z) = 0
  orthogonal : metricPair grid z (c - n - z - x₀) = 0

theorem HallResidualSplit.of_gathered_current {x₀ c n z : Density Site}
    (hc : c - n - x₀ ∈ LinearMap.range (curl grid)) (hn : current grid n = 0)
    (hz : z ∈ LinearMap.range (curl grid)) (hw : gatherEdges grid (current grid z) = 0)
    (ho : metricPair grid z (c - n - z - x₀) = 0) :
    HallResidualSplit grid x₀ c n z :=
  ⟨hc, hn, hz, hw, ho⟩

theorem bilinearRate_orthogonal_of_gathered_current {z : Density Site}
    (hw : gatherEdges grid (current grid z) = 0) (u v : Density Site) :
    metricPair grid z (bilinearRate grid k u v) = 0 := by
  rw [bilinearRate_skew, bilinearRate_zero_of_gathered_current grid k hw]
  simp [metricPair, HallAdjoint.Periodic.pair, HallAdjoint.dot]

theorem DirectionalCoercive.of_gathered_current {c z : Density Site} {h α : ℝ}
    (hc : DirectionalCoercive grid k h c α) (hw : gatherEdges grid (current grid z) = 0) :
    DirectionalCoercive grid k h (c - z) α := by
  intro d hd
  rw [metricPair_sub_left, ← bilinearRate_self,
    bilinearRate_orthogonal_of_gathered_current grid k hw, sub_zero]
  exact hc d hd

private theorem density_sq_add_orthogonal {u v : Density Site}
    (hu : metricPair grid u v = 0) :
    densityL2 (u + v) ^ 2 = densityL2 u ^ 2 + densityL2 v ^ 2 := by
  apply mul_left_cancel₀ grid.volume_pos.ne'
  rw [mul_add, densityL2_sq, densityL2_sq, densityL2_sq]
  change metricPair grid (u + v) (u + v) = metricPair grid u u + metricPair grid v v
  rw [metricPair_add_left, metricPair_add_right, metricPair_add_right,
    metricPair_comm grid v u, hu, add_zero, zero_add]

namespace HallResidualSplit

variable {grid k} {x₀ c n z m : Density Site} {h α : ℝ}

theorem gatheredPairing (hs : HallResidualSplit grid x₀ c n z) :
    gatherEdges grid (pairing grid z) = 0 :=
  gathered_pairing_zero_of_gathered_current grid hs.radical hs.gatheredCurrent

theorem reduced_sector (hs : HallResidualSplit grid x₀ c n z) :
    c - n - z - x₀ ∈ LinearMap.range (curl grid) := by
  rw [sub_right_comm]
  exact (LinearMap.range (curl grid)).sub_mem hs.sector hs.radical

theorem residual (hs : HallResidualSplit grid x₀ c n z) (k : Site → ℝ) (h : ℝ) :
    midpointResidual grid k 0 h x₀ (c - n - z) =
      reducedResidual grid k h c n z (midpointResidual grid k 0 h x₀ c) := by
  rw [midpointResidual_sub_radical grid k h x₀ _ hs.gatheredCurrent hs.gatheredPairing,
    midpointResidual_projected grid k h x₀ _ _ hs.normal, reducedResidual]

theorem coercive (hs : HallResidualSplit grid x₀ c n z) (hc : DirectionalCoercive grid k h c α) :
    DirectionalCoercive grid k h (c - n - z) α := by
  apply DirectionalCoercive.of_gathered_current grid k _ hs.gatheredCurrent
  exact DirectionalCoercive.of_gathered_current grid k hc (by rw [hs.normal, map_zero])

theorem radical_orthogonal (hs : HallResidualSplit grid x₀ c n z)
    (hm : midpointResidual grid k 0 h x₀ m = 0) :
    metricPair grid z (c - n - z - m) = 0 := by
  rw [← sub_sub_sub_cancel_right (c - n - z) m x₀, metricPair_sub_right, hs.orthogonal,
    sub_eq_zero.mp hm, metricPair_smul_right, ← bilinearRate_self,
    bilinearRate_orthogonal_of_gathered_current grid k hs.gatheredCurrent, mul_zero, sub_zero]

/-- Orthogonal error accounting applies to every root and needs no smallness. -/
theorem error_sq (hs : HallResidualSplit grid x₀ c n z)
    (hm : midpointResidual grid k 0 h x₀ m = 0) :
    densityL2 (c - m) ^ 2 =
      densityL2 n ^ 2 + densityL2 z ^ 2 + densityL2 (m - (c - n - z)) ^ 2 := by
  have hv : c - n - m ∈ LinearMap.range (curl grid) := by
    rw [← sub_sub_sub_cancel_right (c - n) m x₀, sub_eq_zero.mp hm]
    exact (LinearMap.range (curl grid)).sub_mem hs.sector
      ((LinearMap.range (curl grid)).smul_mem _ (rate_in_range grid k _))
  have hn : metricPair grid n (c - n - m) = 0 := by
    obtain ⟨a, ha⟩ := hv
    rw [← ha, curl_adjoint, hs.normal]
    simp [metricPair, HallAdjoint.Periodic.pair, HallAdjoint.dot]
  have hneg (u : Density Site) : densityL2 (-u) ^ 2 = densityL2 u ^ 2 := by
    rw [densityL2_sq, densityL2_sq]
    simp [HallAdjoint.Periodic.pair, HallAdjoint.dot]
  rw [show c - m = n + (c - n - m) by abel, density_sq_add_orthogonal grid hn,
    show c - n - m = z + (c - n - z - m) by abel,
    density_sq_add_orthogonal grid (hs.radical_orthogonal hm), ← neg_sub (c - n - z) m,
    hneg, add_assoc]

end HallResidualSplit

/-- The scalar threshold only charges the measured reduced midpoint residual.
All three contributions to the error are in counting units. -/
theorem directional_split_midpoint (h : ℝ) (x₀ c n z : Density Site) {K α ρ : ℝ}
    (hK : 0 ≤ K) (hk : ∀ p, |k p| ≤ K) (hα : 0 < α)
    (hcoerc : DirectionalCoercive grid k h c α)
    (hs : HallResidualSplit grid x₀ c n z)
    (hres : densityL2 (reducedResidual grid k h c n z (midpointResidual grid k 0 h x₀ c)) ≤ ρ)
    (hlt : |h / 2| * K * frozenCurlSq grid * ρ < α ^ 2) :
    ∃ m, midpointResidual grid k 0 h x₀ m = 0 ∧
      densityL2 (c - m) ^ 2 ≤ densityL2 n ^ 2 + densityL2 z ^ 2 + (ρ / α) ^ 2 ∧
      ∀ v, midpointResidual grid k 0 h x₀ v = 0 → v = m := by
  rw [← hs.residual] at hres
  obtain ⟨m, hm, he, hu⟩ := directional_ball_of_residual grid k 0 h x₀ (c - n - z)
    hK hk hα hs.reduced_sector (hs.coercive hcoerc) hres hlt
  refine ⟨m, hm, ?_, hu⟩
  rw [hs.error_sq hm]
  exact add_le_add le_rfl (pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2)

/-- The full Faraday defect is halved before subtracting the midpoint
components. Squared endpoint error costs four times squared midpoint error. -/
theorem directional_split_endpoint (h : ℝ) (x₀ x n z : Density Site) {K α ρ : ℝ}
    (hK : 0 ≤ K) (hk : ∀ p, |k p| ≤ K) (hα : 0 < α)
    (hcoerc : DirectionalCoercive grid k h (midpoint x₀ x) α)
    (hs : HallResidualSplit grid x₀ (midpoint x₀ x) n z)
    (hres : densityL2 (reducedResidual grid k h (midpoint x₀ x) n z
      ((1 / 2 : ℝ) • faradayResidual grid k h x₀ x)) ≤ ρ)
    (hlt : |h / 2| * K * frozenCurlSq grid * ρ < α ^ 2) :
    ∃ y, faradayResidual grid k h x₀ y = 0 ∧
      densityL2 (x - y) ^ 2 ≤ 4 * (densityL2 n ^ 2 + densityL2 z ^ 2 + (ρ / α) ^ 2) ∧
      ∀ v, faradayResidual grid k h x₀ v = 0 → v = y := by
  have hd (v) : faradayResidual grid k h x₀ v =
      (2 : ℝ) • midpointResidual grid k 0 h x₀ (midpoint x₀ v) := by
    have hz : constant (0 : HallAdjoint.Triple) = (0 : Density Site) := rfl
    simpa only [hz, add_zero] using faradayResidual_eq_two_smul grid k 0 h x₀ v
  rw [hd, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at hres
  obtain ⟨m, hm, he, hu⟩ := directional_split_midpoint grid k h x₀ (midpoint x₀ x) n z
    hK hk hα hcoerc hs hres hlt
  refine ⟨(2 : ℝ) • m - x₀, ?_, ?_, ?_⟩
  · have hmid : midpoint x₀ ((2 : ℝ) • m - x₀) = m := by unfold NativeHallGuide.midpoint; module
    rw [hd, hmid, hm, smul_zero]
  · have herr : x - ((2 : ℝ) • m - x₀) = (2 : ℝ) • (midpoint x₀ x - m) := by
      unfold NativeHallGuide.midpoint
      module
    have htwo (u : Density Site) : densityL2 ((2 : ℝ) • u) ^ 2 = 4 * densityL2 u ^ 2 := by
      apply mul_left_cancel₀ grid.volume_pos.ne'
      rw [mul_left_comm _ 4, densityL2_sq, densityL2_sq]
      change metricPair grid ((2 : ℝ) • u) ((2 : ℝ) • u) = 4 * metricPair grid u u
      rw [metricPair_smul_left, metricPair_smul_right]
      ring
    rw [herr, htwo]
    exact mul_le_mul_of_nonneg_left he (by norm_num)
  · intro v hv
    rw [hd] at hv
    have hmid := hu (midpoint x₀ v) ((smul_eq_zero.mp hv).resolve_left (by norm_num))
    rw [← hmid]
    unfold NativeHallGuide.midpoint
    module

/-- info: 'Mhd.HallMidpoint.gathered_pairing_zero_of_gathered_current' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gathered_pairing_zero_of_gathered_current

/-- info: 'Mhd.HallMidpoint.HallResidualSplit.residual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HallResidualSplit.residual

/-- info: 'Mhd.HallMidpoint.HallResidualSplit.error_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HallResidualSplit.error_sq

/-- info: 'Mhd.HallMidpoint.directional_split_endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms directional_split_endpoint

end

end Mhd.HallMidpoint
