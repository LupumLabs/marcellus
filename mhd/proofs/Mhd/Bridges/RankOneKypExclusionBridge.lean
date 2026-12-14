import Mhd.Generated.RankOneKypExclusion
import Mhd.Frontiers.RankOneKypInteriorExclusion

/-! Exact replay of the local exclusion, including both refusal outcomes. -/

namespace Mhd.RankOneKypExclusionBridge

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.RankOneKypExclusion.local_exclusion.kernel
open RankOneKypLowerCertificates RankOneKypOuterProjection RankOneKypSparseChart
open RankOneKypRecoveryArcs RankOneKypWitness RankOneKypInteriorExclusion

private theorem mul_exact (x y : U64) (h : x.val * y.val ≤ U64.max) :
    ∃ z : U64, x * y = ok z ∧ z.val = x.val * y.val :=
  spec_imp_exists (U64.mul_spec h)

/-- Widening is exact and all operations fit, even on rejecting inputs. -/
theorem replay_eq (r c : U16) :
    verify_exclusion r c = ok
      (if r.val < 1000 then .Err .InvalidRatio
       else if 1400 ≤ r.val then .Err .InvalidRatio
       else if 121993219 * 1000000 * c.val < 403875000 * 32 * r.val * (7000 - 5 * r.val)
         then .Ok () else .Err .Inconclusive) := by
  unfold verify_exclusion
  by_cases hl : r.val < 1000
  · rw [if_pos (show r < 1000#u16 from hl), if_pos hl]
  rw [if_neg (show ¬ r < 1000#u16 from hl), if_neg hl]
  by_cases hu : 1400 ≤ r.val
  · rw [if_pos (show r ≥ 1400#u16 from hu), if_pos hu]
  rw [if_neg (show ¬ r ≥ 1400#u16 from hu), if_neg hu]
  have hr : r.val ≤ 1399 := by omega
  obtain ⟨k, hk, vk⟩ := mul_exact 403875000#u64 32#u64
    (by rw [U64.max_eq]; decide)
  change k.val = 403875000 * 32 at vk
  obtain ⟨p, hp, vp⟩ := mul_exact k (UScalar.cast .U64 r)
    (by rw [vk, U16.cast_U64_val_eq, U64.max_eq]; omega)
  rw [vk, U16.cast_U64_val_eq] at vp
  obtain ⟨q, hq, vq⟩ := mul_exact 5#u64 (UScalar.cast .U64 r)
    (by rw [U16.cast_U64_val_eq, U64.max_eq]; change 5 * r.val ≤ 18446744073709551615; omega)
  rw [U16.cast_U64_val_eq] at vq
  change q.val = 5 * r.val at vq
  obtain ⟨s, hs, vs, _⟩ := spec_imp_exists (U64.sub_spec (x := 7000#u64) (y := q)
    (by change q.val ≤ 7000; omega))
  change s.val = 7000 - q.val at vs
  rw [vq] at vs
  have fit := Nat.mul_le_mul (show p.val ≤ 403875000 * 32 * 1399 by omega)
    (show s.val ≤ 7000 by omega)
  obtain ⟨lower, hlow, vlow⟩ := mul_exact p s
    (by rw [U64.max_eq]; omega)
  obtain ⟨d, hd, vd⟩ := mul_exact 121993219#u64 1000000#u64
    (by rw [U64.max_eq]; decide)
  change d.val = 121993219 * 1000000 at vd
  obtain ⟨cost, hc, vc⟩ := mul_exact d (UScalar.cast .U64 c)
    (by rw [vd, U16.cast_U64_val_eq, U64.max_eq]; have := U16.le_max c; omega)
  simp only [lift, bind_tc_ok, hk, hp, hq, hs, hlow, hd, hc, UScalar.lt_equiv,
    vc, vd, U16.cast_U64_val_eq, vlow, vp, vs]
  split <;> rfl

private theorem accepted {r c : U16} (h : verify_exclusion r c = ok (.Ok ())) :
    (r.val : ℝ) / 1000 < 7 / 5 ∧
    121993219 * (c.val : ℝ) <
      403875000 * 32 * (r.val / 1000 : ℝ) * (7 - 5 * (r.val / 1000 : ℝ)) := by
  rw [replay_eq] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hu
  split at h
  · rename_i hc
    have hr : (r.val : ℝ) < 1400 := by exact_mod_cast (lt_of_not_ge hu)
    have hsub : 5 * r.val ≤ 7000 := by omega
    have hc' := (Nat.cast_lt (α := ℝ)).mpr hc
    simp only [Nat.cast_mul, Nat.cast_sub hsub] at hc'
    push_cast at hc'
    constructor <;> linarith
  · cases h

private theorem cost_bound {r c : U16} (h : verify_exclusion r c = ok (.Ok ()))
    {U : Matrix (Fin 4) (Fin 4) ℝ} {a b W ρ : ℝ}
    (ho : RankOneKypTailBounds.OuterFeasible (ofStorage U a b W ρ))
    (hs : InRotationSquare a b) (hρ : ρ ≤ (r.val : ℝ) / 1000) :
    (c.val : ℝ) < 32 * W ^ 2 * ρ * (7 - 5 * ρ) :=
  cost_gt_of_endpoint (p := ofStorage U a b W ρ) rfl rfl hs
    ⟨ho.diag_one, ho.det14_one, ho.det23_one⟩ ho.rho_one_le hρ (accepted h).1 (accepted h).2

/-- Acceptance excludes the entire closed scalar cell for every full terminal storage. -/
theorem terminal_exclusion {r c : U16} (h : verify_exclusion r c = ok (.Ok ()))
    {U : Matrix (Fin 4) (Fin 4) ℝ} {a b W ρ : ℝ} (hf : TerminalFeasible U a b W ρ)
    (hs : InRotationSquare a b) (hρ : ρ ≤ (r.val : ℝ) / 1000) :
    (c.val : ℝ) < 32 * W ^ 2 * ρ * (7 - 5 * ρ) :=
  cost_bound h (outer_of_terminal hf) hs hρ

/-- The same exclusion holds for original strict points. -/
theorem strict_exclusion {r c : U16} (h : verify_exclusion r c = ok (.Ok ()))
    {U : Matrix (Fin 4) (Fin 4) ℝ} {a b W ρ t m : ℝ} (hf : StrictFeasible U a b W ρ t m)
    (hs : InRotationSquare a b) (hρ : ρ ≤ (r.val : ℝ) / 1000) :
    (c.val : ℝ) < 32 * W ^ 2 * ρ * (7 - 5 * ρ) :=
  cost_bound h (outer_of_strict hf) hs hρ

theorem archived_cell {U : Matrix (Fin 4) (Fin 4) ℝ} {a b W ρ : ℝ}
    (hf : TerminalFeasible U a b W ρ) (hs : InRotationSquare a b) (hρ : ρ ≤ 103 / 100) :
    201 < 32 * W ^ 2 * ρ * (7 - 5 * ρ) := by
  have h : verify_exclusion 1030#u16 201#u16 = ok (.Ok ()) := by
    rw [replay_eq]
    rfl
  simpa using terminal_exclusion h hf hs (by norm_num; linarith)

end Mhd.RankOneKypExclusionBridge
