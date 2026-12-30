import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusSection

/-! # Angular pruning after all failed regular sections

The number M below counts the actual named starts. Any personal
exclusions of total outer area at most M/16 leave angular area
at least 5M/16 on the chosen family. This uses measurable covers
and the regular arrival bound on each bearing. One may choose
the exclusion separately at each named start.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusCost

open Electrostatics BranchCircleInverse BranchPairsData BranchPairsRayFocusRoutes
open BranchPairsRayFocusSheet BranchPairsRayFocusRefusal BranchPairsRayFocusSection
open BranchPairsRayWeakWide BranchPairsRayWeakFloor BranchPairsRayWeakLevel
open BranchPairsRayWeakReplay Diagonal RayIntegral RaySurface RayAtlas
open JointTailMass Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

theorem personal {M K : ℕ} {E : Fin M → Set Plane} (high : 8 ≤ K)
    (small : ∀ j, (2:ℝ≥0∞)^K * volume (E j) ≤ 16) :
    16 * ∑ j, volume (E j) ≤ M := by
  have each (j) : 16 * volume (E j) ≤ 1 := by
    apply (ENNReal.mul_le_mul_iff_right (by norm_num : (16:ℝ≥0∞) ≠ 0) (by finiteness)).mp
    rw [← mul_assoc,mul_one]
    have le : (16:ℝ≥0∞)*16 ≤ 2^K := by
      exact (show (16:ℝ≥0∞)*16 ≤ 2^8 by norm_num).trans
        (pow_le_pow_right₀ (by norm_num) high)
    exact (mul_le_mul_left le _).trans (small j)
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (s := Finset.univ) fun j _ => each j).trans_eq (by simp)

theorem deduct {M : ℕ} {A B C : ℝ≥0∞} (most : 3 * (M:ℝ≥0∞) ≤ 8 * A)
    (paid : A ≤ B+C) (fee : 16 * C ≤ M) : 5 * (M:ℝ≥0∞) ≤ 16 * B := by
  apply (ENNReal.add_le_add_iff_right (by finiteness : (M:ℝ≥0∞) ≠ ⊤)).mp
  calc
    _ = 2 * (3 * (M:ℝ≥0∞)) := by ring
    _ ≤ 2 * (8 * A) := mul_le_mul_right most _
    _ = 16 * A := by ring
    _ ≤ 16 * (B+C) := mul_le_mul_right paid _
    _ = 16 * B + 16 * C := by rw [mul_add]
    _ ≤ _ := add_le_add le_rfl fee

theorem strict {M : ℕ} {A : ℝ≥0∞} (pos : 0 < M) (le : 5 * (M:ℝ≥0∞) ≤ 16*A) :
    (M:ℝ≥0∞) < 4 * A := by
  by_contra! low
  have bad := le.trans ((show 16*A = 4 * (4*A) by ring).le.trans (mul_le_mul_right low _))
  have lim : 5*M ≤ 4*M := by exact_mod_cast bad
  omega

variable {m d D L U K : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space} {i : Fin (N m)}
  {s ε R h δ σ : ℝ} {S T : Set Space} {E : Fin (2*m) → Set Plane}
  {b : Routes a z i (bill (N m) s d) R h δ (width L)}

theorem lower (proof : Result a z i s ε σ d L D S R h δ b) (inj : Function.Injective a.1)
    (active : ∀ i, a.2 i ≠ 0) (small : 16 * ∑ j, volume (E j) ≤ ((2*m:ℕ):ℝ≥0∞)) :
    5 * ((2*m:ℕ):ℝ≥0∞) ≤
      16 * RayApart.charge a.1 a.2 (remaining b.basin.sample E (kept b)) := by
  have sub : kept b ⊆ Domain a.1 a.2 := fun _ h => RayReached.sub b.basin.sample h.1.1.1
  obtain ⟨A⟩ := JointTailSlice.charts inj active b.basin.sample (priceAt a.2 s) d
  have ms : MeasurableSet (JointTailSlice.core b.basin.sample (priceAt a.2 s) d) :=
    A.cover ▸ MeasurableSet.iUnion A.measurable
  have view : Measurable (bearing a.1 a.2) := by
    have mf := RayReached.field_measurable a.1 a.2
    unfold bearing RayAngle.angle
    fun_prop
  have B : Atlas (kept b) := trim A inter_subset_left
    (ms.inter (view (BranchPairsRayFocusArc.measurable (width L))))
  exact deduct proof.ratio (JointTailMass.split b.basin.sample E sub B).le
    ((mul_le_mul_right (bound inj active sub b.basin.sample E) _).trans small)

theorem through (proof : Result a z i s ε σ d L D S R h δ b)
    (inj : Function.Injective a.1) (active : ∀ i, a.2 i ≠ 0)
    (small : 16 * ∑ j, volume (E j) ≤ ((2*m:ℕ):ℝ≥0∞)) (sub : kept b ⊆ T) :
    5 * ((2*m:ℕ):ℝ≥0∞) ≤ 16 * RayApart.charge a.1 a.2 (remaining b.basin.sample E T) := by
  have inc : remaining b.basin.sample E (kept b) ⊆ remaining b.basin.sample E T :=
    fun _ h => ⟨sub h.1,h.2⟩
  exact (lower proof inj active small).trans (mul_le_mul_right (RayApart.mono _ _ inc) _)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusCost
