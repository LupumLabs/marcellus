import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakReplay

/-! # A radial move preserving the field at the chart center

An inward motion of one label breaks an antipodal distance tie. The
square scaling of its signed charge preserves its contribution at the
origin exactly. All other labels and strengths are unchanged.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocus

open Electrostatics BranchCircleInverse BranchPairsData BranchPairsRayJet
open Metric Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {r : ℝ}

def shrink (a : Data n) (i : Fin n) (r : ℝ) : Data n :=
  (Function.update a.1 i ((1-r) • a.1 i),Function.update a.2 i ((1-r)^2 * a.2 i))

theorem fixed (a : Data n) (i : Fin n) (hr : r < 1) :
    field (shrink a i r).1 (shrink a i r).2 0 = field a.1 a.2 0 := by
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k = i
  · subst k
    have p : 0 < 1-r := by linarith
    simp only [Electrostatics.weight,shrink,Function.update_self,zero_sub,dist_zero_left,
      norm_smul,Real.norm_eq_abs,abs_of_pos p,← smul_neg,smul_smul]
    congr 1
    rw [mul_pow,div_mul_eq_mul_div]
    by_cases live : a.1 i = 0
    · simp [live]
    have nz := norm_ne_zero_iff.mpr live
    field_simp
  simp [Electrostatics.weight,shrink,h]

theorem off (a : Data n) (i : Fin n) (hr : r < 1) (safe : ∀ j, (0:Space) ≠ a.1 j) :
    ∀ j, (0:Space) ≠ (shrink a i r).1 j := by
  intro j
  by_cases h : j = i
  · subst j
    simpa [shrink] using (smul_ne_zero (by linarith : 1-r ≠ 0) (safe i).symm).symm
  simpa [shrink,h] using safe j

theorem close (a : Data n) (i : Fin n) (rp : 0 ≤ r) (hr : r < 1) :
    dist (shrink a i r) a ≤ 2 * ‖a‖ * r := by
  have nn : 0 ≤ 2 * ‖a‖ * r := by positivity
  rw [dist_eq_norm,Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg nn).mpr ?_)
    ((pi_norm_le_iff_of_nonneg nn).mpr ?_)
  · intro j
    by_cases h : j = i
    · subst j
      simp only [Prod.fst_sub,Pi.sub_apply,shrink,Function.update_self,sub_smul,one_smul,
        sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg rp]
      have le := (norm_le_pi_norm a.1 i).trans (norm_fst_le a)
      nlinarith only [le,rp,norm_nonneg a]
    simpa [shrink,h] using nn
  intro j
  by_cases h : j = i
  · subst j
    have le := (norm_le_pi_norm a.2 i).trans (norm_snd_le a)
    simp only [Prod.snd_sub,Pi.sub_apply,shrink,Function.update_self]
    rw [show (1-r)^2*a.2 i-a.2 i = -(r*(2-r))*a.2 i by ring,
      norm_mul,norm_neg,Real.norm_eq_abs,abs_of_nonneg (by nlinarith : 0 ≤ r*(2-r))]
    exact (mul_le_mul (by nlinarith : r*(2-r) ≤ 2*r) le (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  simpa [shrink,h] using nn

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocus
