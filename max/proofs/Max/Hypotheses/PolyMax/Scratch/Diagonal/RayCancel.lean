import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDefect
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCost

/-! # A height-free cancellation problem on reached critical positions

The total field must be smaller than a single physical contribution
by a factor greater than 2^(n/d). This condition contains no atlas or
derivative convention. One may further retain only positions where the
chart normal fails the radial test at the same threshold. The remaining
absolute angular count estimate in either formulation is open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCancel

open Electrostatics Level LevelRecord Challenge RayAtlas RayIntegral RayReached
open RayDefect RayAmplitude RayBad Filter
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {n k h d : ℕ}

def Intrinsic (n h k : ℕ) : Prop :=
  ∀ {m : ℕ} (C : Certificate n m), C.Valid → RegularPosition (sites C) (charges C) →
    DistinctSums h (charges C) → (∑ j, charges C j) ≠ 0 →
      ∀ {z : Fin m → Space} (s : Sample (sites C) (charges C) 0 z),
        RayApart.charge (sites C) (charges C) (hard (sites C) (charges C) k (ends s)) ≤ k

def Combined (n h k : ℕ) : Prop :=
  ∀ {m : ℕ} (C : Certificate n m), C.Valid → RegularPosition (sites C) (charges C) →
    DistinctSums h (charges C) → (∑ j, charges C j) ≠ 0 →
      ∀ {z : Fin m → Space} (s : Sample (sites C) (charges C) 0 z),
        ∃ A : Atlas (ends s), RayApart.charge (sites C) (charges C)
          (hard (sites C) (charges C) k (failure (sites C) (charges C) k A)) ≤ k

theorem necessary (hn : 0 < n) (cap : maxCount n ≤ k) : Intrinsic n h k := by
  intro m C _ pos _ _ z s
  obtain ⟨A⟩ := charts pos.injective pos.active ⟨0,hn⟩ s
  apply (RayApart.mono _ _ (RayDefect.sub ..)).trans
  rw [RayApart.charge,angular A (RayReached.sub s) RayBudget.measurable]
  exact RayRate.necessity hn cap pos.injective pos.active s A _ RayBudget.measurable
    RayBudget.unit

theorem weaken (hn : 0 < n) (r : Intrinsic n h k) : Combined n h k := by
  intro m C valid pos sums net z s
  obtain ⟨A⟩ := charts pos.injective pos.active ⟨0,hn⟩ s
  refine ⟨A,(RayApart.mono _ _ ?_).trans (r C valid pos sums net s)⟩
  exact fun _ hx => ⟨(RayBad.subset _ _ _ A) hx.1,hx.2⟩

theorem failure_anti {p : Fin n → Space} {q : Fin n → ℝ} {S : Set Space}
    (A : Atlas S) {B D : ℝ} (le : B ≤ D) : failure p q D A ⊆ failure p q B A := by
  rintro x ⟨inside,j,hj,h⟩
  refine ⟨inside,j,hj,fun ok => h ?_⟩
  exact ok.trans (mul_le_mul_of_nonneg_right le
    (Finset.sum_nonneg fun _ _ => abs_nonneg _))

theorem sufficient (r : Combined n h k) {L : ℕ} (budget : k^2 * price n + k ≤ L) :
    RayCost.Residual n h L := by
  intro m C valid pos sums net z s
  obtain ⟨A,small⟩ := r C valid pos sums net s
  have hs := RayReached.sub s
  have subF := RayBad.subset (sites C) (charges C) k A
  let D := trim A subF (RayBad.measurable hs k A)
  have paid := RayDefect.remove pos.injective pos.active net (subF.trans hs)
    (Nat.cast_nonneg k) D
  refine ⟨A,(RayApart.mono _ _ (failure_anti A (Nat.cast_le.mpr (show k ≤ L by omega)))).trans
    (paid.trans ((add_le_add le_rfl small).trans ?_))⟩
  rw [ENNReal.ofReal_natCast]
  exact_mod_cast budget

theorem polynomial (hn : 179159041 ≤ n) : price n + 1 ≤ n^16 := by
  have mono (a : ℕ) (h : a ≤ 9) := Nat.pow_le_pow_right (show 0 < n by omega) h
  have cost : RayLines.cost n ≤ 15*n^9 := by
    have h3 := mono 3 (by decide)
    have h4 := mono 4 (by decide)
    have h6 := mono 6 (by decide)
    unfold RayLines.cost
    omega
  have pay : price n ≤ 179159040*n^15 := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 cost)))
    exact le_of_eq (by ring)
  have pos : 1 ≤ n^15 := Nat.one_le_pow _ n (by omega)
  rw [show n^16 = n*n^15 by ring]
  have aux := Nat.mul_le_mul_right (n^15) hn
  omega

theorem absorb (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (2^(n/(4*d)))^2 * price n + 2^(n/(4*d)) ≤ 2^(n/d) := by
  filter_upwards [LevelRate.absorb (show 0 < 32*d by omega),eventually_ge_atTop 179159041]
    with n big hn
  have cheap : n ≤ 2^(n/(32*d)) := by omega
  have fit : n/(32*d) * 16 ≤ n/(2*d) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    rw [mul_assoc,show 16*(2*d) = 32*d by ring]
    exact Nat.div_mul_le_self _ _)
  have bound := (polynomial hn).trans (Nat.pow_le_pow_left cheap 16)
  rw [← pow_mul] at bound
  have half := bound.trans (Nat.pow_le_pow_right (by decide : 0 < 2) fit)
  have cheap' : 2^(n/(4*d)) ≤ (2^(n/(4*d)))^2 :=
    Nat.le_self_pow (by decide) _
  apply le_trans (Nat.add_le_add_left cheap' _)
  rw [← Nat.mul_succ]
  apply le_trans (Nat.mul_le_mul_left _ half)
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have left : n/(4*d) * 2 ≤ n/(2*d) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    rw [mul_assoc,show 2*(2*d) = 4*d by ring]
    exact Nat.div_mul_le_self _ _)
  apply le_trans (Nat.add_le_add_right left _)
  rw [← mul_two]
  exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_assoc]; exact Nat.div_mul_le_self _ _)

theorem combined_iff (h : ℕ → ℕ) :
    Subexp maxCount ↔ RayRate.Small (fun n => Combined n (h n)) := by
  constructor
  · intro rate d hd
    filter_upwards [rate d hd,eventually_gt_atTop 0] with n cap hn
    exact weaken hn (necessary hn cap)
  intro rate
  apply (RayCost.equivalent h).mpr
  intro d hd
  filter_upwards [rate (4*d) (by omega),absorb hd] with n cost budget
  exact sufficient cost budget

theorem intrinsic_iff (h : ℕ → ℕ) :
    Subexp maxCount ↔ RayRate.Small (fun n => Intrinsic n (h n)) := by
  constructor
  · intro rate d hd
    filter_upwards [rate d hd,eventually_gt_atTop 0] with n cap hn
    exact necessary hn cap
  intro rate
  apply (combined_iff h).mpr
  intro d hd
  filter_upwards [rate d hd,eventually_gt_atTop 0] with n cost hn
  exact weaken hn cost

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCancel
