import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyOpen
import Max.Hypotheses.PolyMax.Challenge.Record.Split
import Max.Hypotheses.PolyMax.Resolution.SplitScale

/-! # Uniform failure of the first derivative threshold on a compact set

Split one active source into a pair of opposite large strengths. At
coincidence the derivative is unchanged and one absolute inverse-cube
term grows uniformly. The strict inequality is stable on the compact
set when all sites and strengths are allowed to move.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyQuiet

open Electrostatics Conditioned Resolution.BranchCuspImplicit Challenge.Record
open RayExposeExtend RayCopyRegion Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {K : Set Space}

def test (L : ℕ) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i : Fin n) :=
  2^L * ‖J p q x‖ * dist x (p i)^3

def Quiet (L : ℕ) (p : Fin n → Space) (q : Fin n → ℝ) (K : Set Space) :=
  ∀ x ∈ K, ∀ k ≤ L, 2^k * ‖J p q x‖ < slope p q x

theorem cont {x : Space} (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (i : Fin n) (L : ℕ) :
    ContinuousAt (fun a : Input n × Space => test L a.1.1 a.1.2 a.2 i) ((p,q),x) := by
  have jac : ContinuousAt (fun a : Input n × Space => J a.1.1 a.1.2 a.2) ((p,q),x) :=
    (step (k := 2) (smooth off q)).continuousAt
  have c : Continuous (fun a : Input n × Space => dist a.2 (a.1.1 i)^3) := by fun_prop
  exact (continuousAt_const.mul jac.norm).mul c.continuousAt

theorem persist (cp : IsCompact K) (off : Away p K) (q : Fin n → ℝ) (i : Fin n) (L : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ a in 𝓝 (duplicate p i,split q i t), Quiet L a.1 a.2 K := by
  have ct : ContinuousOn (fun x => test L p q x i) K := by
    intro x hx
    exact ((cont (off x hx) q i L).comp
      (f := fun y => ((p,q),y)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨B,le⟩ := (cp.image_of_continuousOn ct).bddAbove
  filter_upwards [eventually_gt_atTop B] with t big
  have cap (x) (hx : x ∈ K) : test L (duplicate p i) (split q i t) x 0 < |split q i t 0| := by
    have h : test L p q x i < |t| := (le ⟨x,hx,rfl⟩).trans_lt (big.trans_le (le_abs_self _))
    rw [test,J,same,split_zero]
    simpa only [duplicate,Fin.cons_zero,test,J] using h
  have near : ∀ᶠ a in 𝓝 (duplicate p i,split q i t),
      ∀ x ∈ K, test L a.1 a.2 x 0 < |a.2 0| := by
    refine cp.eventually_forall_of_forall_eventually ?_
    have cq : Continuous (fun a : Input (n+1) × Space => |a.1.2 0|) := by fun_prop
    intro x hx
    exact (cont (duplicate_off (off _ hx) i) _ 0 L).eventually_lt cq.continuousAt (cap x hx)
  have safe : ∀ᶠ a in 𝓝 (duplicate p i,split q i t), Away a.1 K :=
    continuousAt_fst.eventually (RayCopyOpen.away cp fun _ h => duplicate_off (off _ h) i)
  filter_upwards [near,safe] with a ha live x hx k hk
  have unpaid := (lt_div_iff₀ (pow_pos (dist_pos.mpr (live _ hx 0)) 3)).mpr (ha _ hx)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) (norm_nonneg _))
      (unpaid.trans_le (Finset.single_le_sum (f := fun j => |a.2 j| / dist x (a.1 j)^3)
        (fun _ _ => by positivity) (Finset.mem_univ 0)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyQuiet
