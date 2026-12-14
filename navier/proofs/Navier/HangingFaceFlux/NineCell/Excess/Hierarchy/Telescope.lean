import Navier.HangingFaceFlux.NineCell.Excess.Hierarchy.Detail

/-! Historical refinement steps are expressed in their own native mass norms.
Their linear isometries into one real inner-product space identify restriction
to final leaves. Patch labels include their historical level. -/

namespace Navier.HangingFaceFlux.NineCell.Excess.Hierarchy

noncomputable section

variable {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] {ι : Type*}

/-- Data of one refinement step, with native coarsening, isometric prolongation,
and patches declared independently of the error. `Detail.stable_parts` supplies
the kernel splitting from orthogonal parent bubbles and controlled face lifts. -/
structure Step (old : X →ₗᵢ[ℝ] E) (fine : Y →ₗᵢ[ℝ] E)
    (patch : Finset ι) (V : ι → Submodule ℝ E) where
  prolong : X →ₗᵢ[ℝ] Y
  coarsen : Y →ₗ[ℝ] X
  restrict_eq : ∀ x, fine (prolong x) = old x
  retract : ∀ x, coarsen (prolong x) = x
  coarsen_cost : ∀ y, ‖coarsen y‖ ^ 2 ≤ 4 * ‖y‖ ^ 2
  complement_cost : ∀ y, ‖y - prolong (coarsen y)‖ ^ 2 ≤ 4 * ‖y‖ ^ 2
  split_kernel : ∀ d, coarsen d = 0 → ∃ p : ι → Y,
    (∀ i ∈ patch, fine (p i) ∈ V i) ∧ (∑ i ∈ patch, p i) = d ∧
      (∑ i ∈ patch, ‖p i‖ ^ 2) ≤ (19/3 : ℝ) * ‖d‖ ^ 2

/-- Assemble a refinement step from its parent bubbles, harmonic face
lifts and the two physical one-step estimates. -/
def Step.of_harmonic_details {β φ : Type*}
    (old : X →ₗᵢ[ℝ] E) (fine : Y →ₗᵢ[ℝ] E) (B : Finset β) (F : Finset φ)
    (W : β → Submodule ℝ E) (H : φ → Submodule ℝ E)
    (I : X →ₗᵢ[ℝ] Y) (R : Y →ₗ[ℝ] X)
    (restriction : ∀ x, fine (I x) = old x) (retraction : ∀ x, R (I x) = x)
    (coarse : ∀ y, ‖R y‖ ^ 2 ≤ 4 * ‖y‖ ^ 2)
    (complement : ∀ y, ‖y - I (R y)‖ ^ 2 ≤ 4 * ‖y‖ ^ 2)
    (details : ∀ d, R d = 0 → Nonempty (Detail fine B F W H d)) :
    Step old fine (B.disjSum F) (Sum.elim W H) where
  prolong := I
  coarsen := R
  restrict_eq := restriction
  retract := retraction
  coarsen_cost := coarse
  complement_cost := complement
  split_kernel d hd := (details d hd).elim fun a => a.stable_parts

/-- Evaluated squared detector coefficient at depth `D`. -/
def detectorConstant (D : ℕ) : ℝ := (76/9 : ℝ) * (4 ^ D - 1)

theorem detectorConstant_nonneg (D : ℕ) : 0 ≤ detectorConstant D := by
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 4 ^ D))

theorem detectorConstant_succ (D : ℕ) :
    detectorConstant (D + 1) = 4 * detectorConstant D + 76/3 := by
  simp only [detectorConstant, pow_succ]
  ring

variable {L : ℕ → Type*} [∀ k, NormedAddCommGroup (L k)] [∀ k, InnerProductSpace ℝ (L k)]
  {κ : ℕ → Type*} (P : ∀ k, L k →ₗᵢ[ℝ] E) (patch : ∀ k, Finset (κ k))
  (V : ∀ k, κ k → Submodule ℝ E)

/-- Iterated native coarsening constructs an exact stable decomposition in the
physical ambient space. The only steps required are those below the requested
depth. At depth zero the root hypothesis forces the error to vanish. -/
theorem stable_decomposition (root : ∀ x : L 0, x = 0) (D : ℕ)
    (steps : ∀ k, k < D → Step (P k) (P (k+1)) (patch k) (V k)) (e : L D) :
    ∃ p : ∀ k, κ k → E,
      (∀ k < D, ∀ i ∈ patch k, p k i ∈ V k i) ∧
      (∑ k ∈ Finset.range D, ∑ i ∈ patch k, p k i) = P D e ∧
      (∑ k ∈ Finset.range D, ∑ i ∈ patch k, ‖p k i‖ ^ 2) ≤ detectorConstant D * ‖e‖ ^ 2 := by
  classical
  induction D with
  | zero =>
    exact ⟨fun _ _ => 0, by simp, by simp [root e], by simp [detectorConstant]⟩
  | succ D ih =>
    let a := steps D (Nat.lt_succ_self _)
    obtain ⟨p, hmem, hsum, hcost⟩ :=
      ih (fun k hk => steps k (Nat.lt_succ_of_lt hk)) (a.coarsen e)
    let d := e - a.prolong (a.coarsen e)
    have hd : a.coarsen d = 0 := by simp [d, a.retract]
    obtain ⟨q, qmem, qsum, qcost⟩ := a.split_kernel d hd
    let p' := Function.update p D (fun i => P (D+1) (q i))
    have earlier {k : ℕ} (hk : k < D) : p' k = p k := Function.update_of_ne hk.ne _ _
    have last : p' D = fun i => P (D+1) (q i) := Function.update_self ..
    refine ⟨p', ?_, ?_, ?_⟩
    · intro k hk i hi
      rcases (Nat.lt_succ_iff_lt_or_eq.mp hk) with hk | rfl
      · rw [earlier hk]
        exact hmem k hk i hi
      · rw [last]
        exact qmem i hi
    · have hprior : (∑ k ∈ Finset.range D, ∑ i ∈ patch k, p' k i) =
          ∑ k ∈ Finset.range D, ∑ i ∈ patch k, p k i :=
        Finset.sum_congr rfl fun k hk => by rw [earlier (Finset.mem_range.mp hk)]
      rw [Finset.sum_range_succ, hprior, hsum, last, ← map_sum, qsum]
      simp only [d, map_sub, a.restrict_eq]
      abel
    · have hprior : (∑ k ∈ Finset.range D, ∑ i ∈ patch k, ‖p' k i‖ ^ 2) =
          ∑ k ∈ Finset.range D, ∑ i ∈ patch k, ‖p k i‖ ^ 2 :=
        Finset.sum_congr rfl fun k hk => by rw [earlier (Finset.mem_range.mp hk)]
      rw [Finset.sum_range_succ, hprior, last]
      simp only [LinearIsometry.norm_map]
      have oldCost := hcost.trans (mul_le_mul_of_nonneg_left (a.coarsen_cost e)
        (detectorConstant_nonneg D))
      have newCost := qcost.trans (mul_le_mul_of_nonneg_left (a.complement_cost e)
        (by norm_num : 0 ≤ (19/3 : ℝ)))
      rw [detectorConstant_succ]
      linarith

/-- Unit-weight detector on all historical patches. The right side uses actual
orthogonal projections in the common physical norm. -/
theorem projection_bound [∀ k i, (V k i).HasOrthogonalProjection]
    (root : ∀ x : L 0, x = 0) (D : ℕ)
    (steps : ∀ k, k < D → Step (P k) (P (k+1)) (patch k) (V k)) (e : L D) :
    ‖P D e‖ ^ 2 ≤ detectorConstant D *
      ∑ k ∈ Finset.range D, ∑ i ∈ patch k, ‖(V k i).starProjection (P D e)‖ ^ 2 := by
  obtain ⟨p, hm, hs, hc⟩ := stable_decomposition P patch V root D steps e
  let spaces (j : Sigma κ) := V j.1 j.2
  letI (j : Sigma κ) : (spaces j).HasOrthogonalProjection := inferInstanceAs
    (V j.1 j.2).HasOrthogonalProjection
  have h := norm_sq_le_of_weighted_stable_decomposition spaces ((Finset.range D).sigma patch)
    (fun _ => 1) (by simp) (part := fun j => p j.1 j.2)
    (fun j hj => hm j.1 (Finset.mem_range.mp (Finset.mem_sigma.mp hj).1) j.2
      (Finset.mem_sigma.mp hj).2)
    (by simpa only [Finset.sum_sigma] using hs) (C := detectorConstant D)
    (by simpa only [Finset.sum_sigma, div_one, LinearIsometry.norm_map] using hc)
  simpa only [Finset.sum_sigma, one_mul, spaces] using h

end
end Navier.HangingFaceFlux.NineCell.Excess.Hierarchy
