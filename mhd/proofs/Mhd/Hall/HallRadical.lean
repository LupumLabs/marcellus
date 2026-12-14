import Mhd.Hall.HallResidualSplit

/-!
# Projection onto the Hall update space and a checkerboard control

A full orthogonal split exists for every trial. A constant guide plus an
arbitrary radical field gives an exact control for the reduced test.
-/

namespace Mhd.HallMidpoint

open HallAdjoint.Periodic (Field)
open NativeHallGuide

noncomputable section

variable {Site : Type*} (grid : Grid Site)

variable [Fintype Site]

private theorem exists_adjoint_projection (A W : Module.End ℝ (Density Site))
    (hadj : ∀ v a, metricPair grid v (A a) = metricPair grid (W v) a) (u : Density Site) :
    ∃ a, W (u - A a) = 0 := by
  let V := LinearMap.range A
  let T : Module.End ℝ V := (A.comp W).restrict (fun v _ ↦ ⟨W v, rfl⟩)
  have hzero (v : Density Site) (hv : A (W v) = 0) : W v = 0 := by
    apply (nativeSize_eq_zero_iff grid _).mp
    apply sq_eq_zero_iff.mp
    rw [nativeSize_sq, ← hadj, hv]
    simp [metricPair, HallAdjoint.Periodic.pair, HallAdjoint.dot]
  have hi : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hw := hzero v (congrArg Subtype.val hv)
    obtain ⟨a, ha⟩ := v.property
    apply Subtype.ext
    apply (nativeSize_eq_zero_iff grid _).mp
    apply sq_eq_zero_iff.mp
    rw [nativeSize_sq]
    calc
      metricPair grid v v = metricPair grid v (A a) := by rw [ha]
      _ = metricPair grid (W v) a := hadj _ _
      _ = 0 := by rw [hw]; simp [metricPair, HallAdjoint.Periodic.pair, HallAdjoint.dot]
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hi) ⟨A (W u), W u, rfl⟩
  obtain ⟨a, ha⟩ := v.property
  refine ⟨a, hzero (u - A a) ?_⟩
  rw [ha, map_sub, map_sub, sub_eq_zero]
  exact (congrArg Subtype.val hv).symm

/-- Project onto the range of curl after scatter. The normal equation is
invertible after restricting it to the range of curl after scatter. -/
theorem exists_curl_scatter_projection (u : Density Site) :
    ∃ a, gatherEdges grid (current grid (u - curl grid (scatter grid a))) = 0 :=
  exists_adjoint_projection grid ((curl grid).comp (scatter grid))
    ((gatherEdges grid).comp (current grid))
    (by intro v a; rw [LinearMap.comp_apply, LinearMap.comp_apply, curl_adjoint, scatter_adjoint]) u

/-- A full orthogonal split exists for every trial. The last witness places
the remaining displacement in the range of curl after scatter. -/
theorem exists_hall_residual_split (x₀ c : Density Site) :
    ∃ n z a, HallResidualSplit grid x₀ c n z ∧ c - n - z - x₀ = curl grid (scatter grid a) := by
  obtain ⟨p, hp, hn⟩ := exists_curl_projection grid x₀ c
  obtain ⟨a, hw⟩ := exists_curl_scatter_projection grid (p - x₀)
  let z := p - x₀ - curl grid (scatter grid a)
  have he : c - (c - p) - z - x₀ = curl grid (scatter grid a) := by unfold z; abel
  refine ⟨c - p, z, a, HallResidualSplit.of_gathered_current grid ?_ hn ?_ hw ?_, he⟩
  · rwa [sub_sub_cancel]
  · exact (LinearMap.range (curl grid)).sub_mem hp ⟨scatter grid a, rfl⟩
  · rw [he, curl_adjoint, scatter_adjoint]
    unfold z
    rw [hw]
    simp [metricPair, HallAdjoint.Periodic.pair, HallAdjoint.dot]

/-- The guide trial has residual `-z`. The reduced test passes with zero
radius even for unrestricted step, material and radical amplitude. -/
theorem guide_radical_control (k : Site → ℝ) (h : ℝ) (g : HallAdjoint.Triple)
    {z : Density Site} (hz : z ∈ LinearMap.range (curl grid))
    (hw : gatherEdges grid (current grid z) = 0) :
    midpointResidual grid k 0 h (constant g + z) (constant g) = -z ∧
    reducedResidual grid k h (constant g) 0 (-z)
      (midpointResidual grid k 0 h (constant g + z) (constant g)) = 0 ∧
    ∀ m, midpointResidual grid k 0 h (constant g + z) m = 0 ↔ m = constant g + z := by
  have hs : HallResidualSplit grid (constant g + z) (constant g) 0 (-z) := by
    apply HallResidualSplit.of_gathered_current
    · simpa only [sub_zero, sub_add_eq_sub_sub, sub_self, zero_sub] using
        (LinearMap.range (curl grid)).neg_mem hz
    · exact map_zero _
    · exact (LinearMap.range (curl grid)).neg_mem hz
    · rw [map_neg, map_neg, hw, neg_zero]
    · rw [sub_zero, sub_neg_eq_add, sub_self]
      simp [metricPair, HallAdjoint.Periodic.pair, HallAdjoint.dot]
  have hg : gatherEdges grid (current grid (constant g)) = 0 := by rw [current_constant, map_zero]
  have hr : midpointResidual grid k 0 h (constant g + z) (constant g) = -z := by
    have hzero : constant (0 : HallAdjoint.Triple) = (0 : Density Site) := rfl
    rw [midpointResidual, hzero, add_zero, ← bilinearRate_self,
      bilinearRate_zero_of_gathered_current grid k hg, smul_zero]
    abel
  have he : reducedResidual grid k h (constant g) 0 (-z)
      (midpointResidual grid k 0 h (constant g + z) (constant g)) = 0 := by
    rw [reducedResidual, hr, bilinearRate_zero_of_gathered_current grid k hg, smul_zero,
      sub_zero, add_zero, sub_self]
  have hc : DirectionalCoercive grid k h (constant g) 1 := by
    intro d _
    rw [← bilinearRate_self, bilinearRate_orthogonal_of_gathered_current grid k hg,
      mul_zero, add_zero, one_mul]
  let K := ∑ q, |k q|
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hk (q : Site) : |k q| ≤ K :=
    Finset.single_le_sum (f := fun p ↦ |k p|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ q)
  obtain ⟨m, _, _, hu⟩ := directional_split_midpoint grid k h (constant g + z) (constant g) 0 (-z)
    (ρ := 0) hK hk zero_lt_one hc hs
    (by rw [he]; simp [densityL2, HallAdjoint.Periodic.pair, HallAdjoint.dot]) (by simp)
  have ha := (hs.residual k h).trans he
  rw [sub_zero, sub_neg_eq_add] at ha
  exact ⟨hr, he, fun v ↦ ⟨fun hv ↦ (hu v hv).trans (hu _ ha).symm, fun hv ↦ hv.symm ▸ ha⟩⟩

section Checkerboard

open HallAdjoint.Periodic (cartesian)

variable {nx ny nz : ℕ}

private def alternating (A : ℝ) (i : Fin nx) : ℝ := if i.val % 2 = 0 then A else -A

private theorem alternating_rotate (hx : Even nx) (A : ℝ) (i : Fin nx) :
    alternating A (finRotate nx i) = -alternating A i := by
  obtain ⟨m, hm⟩ := hx
  cases nx with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨j, hj⟩ := i
    by_cases h : j < n
    · rw [finRotate_of_lt h]
      unfold alternating
      simp only
      split_ifs <;> first | omega | simp
    · have : j = n := by omega
      subst j
      rw [finRotate_last']
      simp [alternating, show n % 2 ≠ 0 by omega]

/-- A transverse checkerboard on any rectangular native grid with even first
period. The amplitude is in face density units. -/
def transverseCheckerboard (A : ℝ) : Density (Fin nx × Fin ny × Fin nz) :=
  fun p ↦ (0, alternating A p.1, 0)

theorem transverseCheckerboard_radical (m : Grid (Fin nx × Fin ny × Fin nz))
    (hm : m.wraps = cartesian nx ny nz) (hx : Even nx) (A : ℝ) :
    transverseCheckerboard A ∈ LinearMap.range (curl m) ∧
    gatherEdges m (current m (transverseCheckerboard A)) = 0 := by
  have hb (i : Fin nx) : alternating A ((finRotate nx).symm i) = -alternating A i := by
    have ht := alternating_rotate hx A ((finRotate nx).symm i)
    rw [Equiv.apply_symm_apply] at ht
    rw [ht, neg_neg]
  constructor
  · refine ⟨fun p ↦ (0, 0, m.spacing.1 * alternating A p.1 / 2), ?_⟩
    funext ⟨i,j,k⟩
    simp [-finRotate_apply, curl, hm, cartesian, Field.ofComponents, Field.x, Field.y, Field.z,
      transverseCheckerboard, alternating_rotate hx]
    have hpos := m.spacing_pos.1
    field_simp
    ring
  · funext ⟨i,j,k⟩
    simp [-finRotate_apply, -finRotate_symm_apply, current, gatherEdges, Module.End.mul_apply,
      hm, cartesian, Field.ofComponents, Field.x, Field.y, Field.z, transverseCheckerboard,
      alternating_rotate hx, hb, Prod.ext_iff]
    ring

/-- On a unit-volume box the squared physical residual is exactly `A ^ 2`. -/
theorem transverseCheckerboard_size_sq (m : Grid (Fin nx × Fin ny × Fin nz))
    (hvol : m.volume * (nx * (ny * nz) : ℝ) = 1) (A : ℝ) :
    HallTerminalObservation.nativeSize m (transverseCheckerboard A) ^ 2 = A ^ 2 := by
  have hdot (p : Fin nx × Fin ny × Fin nz) :
      HallAdjoint.dot (transverseCheckerboard A p) (transverseCheckerboard A p) = A ^ 2 := by
    unfold transverseCheckerboard alternating HallAdjoint.dot
    split_ifs <;> ring
  rw [nativeSize_sq, metricPair, HallAdjoint.Periodic.pair]
  simp only [hdot, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  rw [← mul_assoc, hvol, one_mul]

end Checkerboard

/-- info: 'Mhd.HallMidpoint.exists_hall_residual_split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_hall_residual_split

/-- info: 'Mhd.HallMidpoint.guide_radical_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guide_radical_control

/-- info: 'Mhd.HallMidpoint.transverseCheckerboard_radical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transverseCheckerboard_radical

end

end Mhd.HallMidpoint
