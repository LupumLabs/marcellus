import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicBox
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatRayCover

/-! # One coarse cover for two derivative tests

A centre qualifies either by a large first derivative or by a large
second derivative. The chart used at that centre does not require any
such condition on its remaining sampled roots. The dyadic grid works
for the full integer array without an a priori bound on the root set.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicCover

open Electrostatics SplitScale BranchSpectrum BranchBinarySlice LiftProject
open HeightMomentBox LiftInteger Finset

set_option autoImplicit false
noncomputable section

variable {n K h L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {a : Fin n → Fin 3 → ℤ} {u : Fin n → ℤ} {T : Finset Space} {c x : Space}

/-- At least one derivative is appreciable at this scale. -/
def Good (p : Fin n → Space) (q : Fin n → ℝ) (K : ℕ) (x : Space) : Prop :=
  ¬ Flat p q x (BranchFlatNormal.level (K+30)) ∨ Large p q x K

def depth (K : ℕ) := 2*K+99

def localBound (n L : ℕ) := 4*(L+22+3*(3+n))

theorem compare (p : Fin n → Space) (c : Space) (K : ℕ) :
    2 * reach p c (depth K) = radius p c (BranchFlatNormal.level (K+30)) := by
  rw [BranchFlatNormal.radius,radius,
    show depth K + 18 = BranchFlatNormal.level (K+30) + 20 + 1 by
      unfold depth BranchFlatNormal.level; omega,pow_succ]
  field_simp

theorem compare_second (off : ∀ i, c ≠ p i) (K : ℕ) :
    2 * reach p c (depth K) ≤ BranchHarmonicBox.radius p c K := by
  rw [compare,radius,BranchHarmonicBox.radial]
  exact div_le_div_of_nonneg_left (gap_pos off).le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by unfold BranchFlatNormal.level; omega))

theorem cell (live : ∃ i, u i ≠ 0) (root : Equilibrium (sites a) (charges u) c)
    (good : Good (sites a) (charges u) K c)
    (reg : ∀ y ∈ T, Nondegenerate (sites a) (charges u) y)
    (close : ∀ y ∈ T, dist c y ≤ reach (sites a) c (depth K))
    (det : ∀ y ∈ T, 1 ≤ (2:ℝ)^L * |relative (sites a) (charges u) y|) :
    T.card ≤ localBound n L := by
  have pos := HeightFloor.active live
  have roots (y) (hy : y ∈ T) := (reg y hy).1
  have size := HeightMomentLoss.size reg
  by_cases flat : Flat (sites a) (charges u) c (BranchFlatNormal.level (K+30))
  · refine BranchHarmonicBox.count (g := 1) pos root flat (good.resolve_left (not_not.mpr flat))
      roots ?_ det size (by omega)
    intro y hy
    rw [pow_one]
    exact (mul_le_mul_of_nonneg_left (close y hy) (by norm_num)).trans (compare_second root.1 K)
  obtain ⟨e,B,inv⟩ := HeightMomentCover.plane live root flat
  refine HeightMomentBox.count (g := 1) pos root inv roots ?_ det size ?_
  · intro y hy
    rw [near,pow_one,← compare]
    exact mul_le_mul_of_nonneg_left (close y hy) (by norm_num)
  unfold localBound
  omega

theorem count (data : HeightData.Data a u h) (inj : Function.Injective (sites a))
    (all : ∀ i, charges u i ≠ 0) (nz : (∑ i, charges u i) ≠ 0)
    (reg : ∀ x ∈ T, Nondegenerate (sites a) (charges u) x)
    (good : ∀ x ∈ T, Good (sites a) (charges u) K x)
    (det : ∀ y ∈ T, 1 ≤ (2:ℝ)^L * |relative (sites a) (charges u) y|) :
    T.card ≤ 2^HeightMomentRate.width n h (depth K) * localBound n L := by
  classical
  let I := BranchFlatRayCover.Index n h (depth K)
  obtain ⟨z,cover⟩ := BranchFlatRayCover.centres data inj all nz
    (fun x hx => (reg x hx).1) (depth K)
  let U (j : I) := T.filter fun y => z j ∈ T ∧ dist (z j) y ≤ reach (sites a) (z j) (depth K)
  have sub : T ⊆ univ.biUnion U := by
    intro y hy
    obtain ⟨j,hj,close,_⟩ := cover y hy
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hy,hj,close⟩⟩
  have live : ∃ i, u i ≠ 0 := ⟨0,Int.cast_ne_zero.mp (all 0)⟩
  have each (j : I) : (U j).card ≤ localBound n L := by
    rcases (U j).eq_empty_or_nonempty with eq|⟨y,hy⟩
    · simp [eq]
    have mem := (mem_filter.mp hy).2.1
    exact cell live (reg _ mem).1 (good _ mem)
      (fun y h => reg y (mem_filter.mp h).1) (fun y h => (mem_filter.mp h).2.2)
      (fun y h => det y (mem_filter.mp h).1)
  refine ((card_le_card sub).trans card_biUnion_le).trans
    ((sum_le_sum (fun j _ => each j)).trans ?_)
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (BranchFlatRayCover.size data.positive _)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicCover
