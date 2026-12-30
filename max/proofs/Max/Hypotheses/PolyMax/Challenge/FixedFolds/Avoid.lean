import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Response
import Max.Hypotheses.PolyMax.Parametric.Submersion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # A generic path misses simultaneous stationary-site profiles -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open MeasureTheory

variable {n : ℕ} {a : Sites n} {q : Fin n → ℝ} {z : Block} {G : Profile}
  {path : ℝ → Sites n} {t : ℝ}

/-- The unused displacement at any active site changes the force at the root. -/
private theorem force_motion (sm : ContDiff ℝ 1 path) (hit : Hit (a+path t) q G z)
    {j : Fin n} (active : q j ≠ 0) (w : Space) (ne : w ≠ 0) :
    (fderiv ℝ (response path q G) (a,t,z) (freeze (Pi.single j w))).2.1 ≠ 0 := by
  let p := a+path t
  let h : Sites n := Pi.single j w
  let X := z.1 - p j
  let v := action X w
  let L := (ContinuousLinearMap.fst ℝ Space (Sites n)).comp
    (ContinuousLinearMap.snd ℝ ℝ (Space × Sites n))
  have d : HasDerivAt (fun r : ℝ => ⟪field (a+r • h+path t) q z.1,v⟫)
      ⟪(fderiv ℝ (response path q G) (a,t,z) (freeze h)).2.1,v⟫ 0 := by
    have dl := L.hasFDerivAt.comp_hasDerivAt (0:ℝ) (frozen_slope sm hit h)
    simpa only [inner_zero_right,zero_add] using! dl.inner ℝ (hasDerivAt_const 0 v)
  let R := ∑ i ∈ Finset.univ.erase j, q i * dipole (z.1-p i) v
  have eq (r : ℝ) : ⟪field (a+r • h+path t) q z.1,v⟫ =
      q j * dipole (z.1 - (p j - r • (-w))) v + R := by
    rw [add_right_comm,field_scalar (p+r • h,q)]
    change (∑ i, q i * dipole (z.1 - (p+r • h) i) v) = _
    rw [← Finset.univ.add_sum_erase _ (Finset.mem_univ j)]
    congr 1
    · simp [h]
    exact Finset.sum_congr rfl fun i hi => by
      simp [h,Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]
  have dl := ((dipole_slope (hit.root.1 j) (-w) v).const_mul (q j)).add_const R
  have e := d.unique (dl.congr_of_eventuallyEq (Eventually.of_forall eq))
  intro zero
  change (fderiv ℝ (response path q G) (a,t,z) (freeze h)).2.1 = 0 at zero
  rw [zero,inner_zero_left,inner_neg_right,action_symm] at e
  exact action_ne (sub_ne_zero.mpr (hit.root.1 j)) ne
    ((inner_self_eq_zero (𝕜 := ℝ)).mp (neg_eq_zero.mp
      ((mul_eq_zero.mp e.symm).resolve_left active)))

private theorem hit_rank (j : Fin n) (active : q j ≠ 0) (sm : ContDiff ℝ 1 path)
    (hit : Hit (a+path t) q G z) :
    ∃ (c : Fin n → PairRows) (k : Fin 3),
      Function.Surjective (fderiv ℝ (project c k ∘ response path q G) (a,t,z)) := by
  obtain ⟨c,k,rank⟩ := project_rank j (first_motion sm hit) (first_fixed sm hit)
    (force_motion sm hit active) (last_slope sm hit) hit.rank
  refine ⟨c,k,?_⟩
  rw [fderiv_comp _ (project c k).differentiableAt
    ((hit.smooth_response sm).differentiableAt one_ne_zero),(project c k).fderiv]
  exact rank

/-- A path supplies thirteen variables including time. The profile
gives two rows per site, one normalization and one force component. -/
theorem ae_no_hit (hn : 6 ≤ n) (hq : ∀ i, q i ≠ 0) (sm : ContDiff ℝ 1 path)
    (G : Profile) :
    ∀ᵐ a : Sites n ∂volume, ∀ t z, ¬ Hit (a+path t) q G z := by
  let F (c : Fin n → PairRows) (k : Fin 3) := project c k ∘ response path q G
  let U (c : Fin n → PairRows) (k : Fin 3) := {u : Input n |
    Hit (u.1 + path u.2.1) q G u.2.2 ∧ Function.Surjective (fderiv ℝ (F c k) u)}
  have dim : Module.finrank ℝ (ℝ × Block) < Module.finrank ℝ (Output n) := by
    norm_num [Block,Output,Space,Module.finrank_prod,Module.finrank_pi_fintype]
    omega
  have avoid (c : Fin n → PairRows) (k : Fin 3) : ∀ᵐ a : Sites n ∂volume,
      ∀ y, (a,y) ∈ U c k → F c k (a,y) ≠ 0 :=
    Parametric.ae_avoid volume dim (fun u hu => (project c k).contDiff.contDiffAt.comp u
      (hu.1.smooth_response sm)) (fun _ hu _ => hu.2)
  filter_upwards [ae_all_iff.mpr fun c => ae_all_iff.mpr (avoid c)] with a ha
  intro t z hit
  let j : Fin n := ⟨0,by omega⟩
  obtain ⟨c,k,rank⟩ := hit_rank j (hq j) sm hit
  apply ha c k (t,z) ⟨hit,rank⟩
  have zero : response path q G (a,t,z) = 0 := by
    change (‖z.2.1‖^2-1,field (a+path t) q z.1,fun i => G z ((a+path t) i)) = 0
    rw [hit.norm,sub_self,hit.root.2,funext hit.zero]
    rfl
  exact (congrArg (project c k) zero).trans (map_zero _)

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds
