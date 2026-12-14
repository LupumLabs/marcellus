import Mhd.Kyp.Hall.Model.Cycle
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A mode unchanged by the defect

An odd-site cosine centered at site two has zero centered difference
at both modified sites. Its magnetic action therefore agrees with the
homogeneous action for every real contrast.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Mhd.HallCycle Real

variable {m : ℕ} [NeZero (2*m)]

private def phase (i : Fin (2*m)) := ((i.val : ℝ) - 2) * (π / m)

private theorem step (hm : 3 ≤ m) (i : Fin (2*m)) :
    (i+1).val % 2 ≠ i.val % 2 ∧
    (phase (i+1) = phase i + π/m ∨ phase (i+1) + 2*π = phase i + π/m) := by
  by_cases hi : i.val + 1 < 2*m
  · have h := Fin.val_add_one_of_lt' hi
    refine ⟨by omega,Or.inl ?_⟩
    unfold phase
    rw [h]
    push_cast
    ring
  · have h : (i+1).val = 0 := by
      rw [Fin.val_add, show (1 : Fin (2*m)).val = 1 from Nat.mod_eq_of_lt (show 1 < 2*m by omega),
        show i.val + 1 = 2*m by omega, Nat.mod_self]
    have eq : (i.val : ℝ) + 1 = 2*m := by exact_mod_cast show i.val + 1 = 2*m by omega
    refine ⟨by omega,Or.inr ?_⟩
    unfold phase
    rw [h, show (i.val : ℝ) = 2*m - 1 by linarith only [eq]]
    have pos : (0 : ℝ) < m := by exact_mod_cast show 0 < m by omega
    push_cast
    field_simp
    ring

private def wave (i : Fin (2*m)) := if i.val % 2 = 1 then cos (phase i) else 0
private def quadrature (i : Fin (2*m)) := if i.val % 2 = 0 then sin (phase i) else 0

private theorem pair (hm : 3 ≤ m) :
    C (wave (m := m)) = (-sin (π/m)) • quadrature ∧
    C (quadrature (m := m)) = sin (π/m) • wave := by
  have shifts (i : Fin (2*m)) (u : ℝ → ℝ) (hu : ∀ t, u (t + 2*π) = u t) :
      u (phase (i+1)) = u (phase i + π/m) ∧ u (phase (i-1)) = u (phase i - π/m) := by
    constructor
    · rcases (step hm i).2 with h|h
      · rw [h]
      · rw [← hu (phase (i+1)),h]
    · have h := (step hm (i-1)).2
      rw [sub_add_cancel] at h
      rcases h with h|h
      · rw [show phase i - π/m = phase (i-1) by linarith only [h]]
      · rw [show phase i - π/m = phase (i-1) - 2*π by linarith only [h], ← hu (phase (i-1) - 2*π),sub_add_cancel]
  constructor <;> funext i
  all_goals
    have a := (step hm i).1
    have b := (step hm (i-1)).1
    rw [sub_add_cancel] at b
    have e := shifts i cos cos_add_two_pi
    have d := shifts i sin sin_add_two_pi
    rcases (show i.val % 2 = 0 ∨ i.val % 2 = 1 by omega) with h|h
    · simp [C, wave, quadrature, h, show (i+1).val % 2 = 1 by omega,
        show (i-1).val % 2 = 1 by omega, e.1, e.2, cos_add, cos_sub] <;> ring
    · simp [C, wave, quadrature, h, show (i+1).val % 2 = 0 by omega,
        show (i-1).val % 2 = 0 by omega, d.1, d.2, sin_add, sin_sub] <;> ring

/-- The lowest spatial frequency survives arbitrarily large contrast. -/
theorem dark_wave (hm : 3 ≤ m) :
    ∃ f : Field m, f ≠ 0 ∧ C (C f) = (-sin (π/m)^2) • f ∧
      ∀ c, H c f = sin (π/m)^2 • f := by
  obtain ⟨hf,hg⟩ := pair hm
  have hcc : C (C (wave (m := m))) = (-sin (π/m)^2) • wave := by
    rw [hf]
    funext i
    have h := congrFun hg i
    simp only [C,Pi.smul_apply,smul_eq_mul] at h ⊢
    linarith only [congrArg (sin (π/m) * ·) h]
  refine ⟨wave,?_,hcc,fun c => ?_⟩
  · intro h
    have hv := congrFun h ⟨3,by omega⟩
    have hθ : π / (m : ℝ) < π / 2 :=
      div_lt_div_of_pos_left pi_pos (by norm_num) (by exact_mod_cast show 2 < m by omega)
    have hc := cos_pos_of_mem_Ioo (show π / (m : ℝ) ∈ Set.Ioo (-(π/2)) (π/2) from
      ⟨by linarith only [pi_pos, show 0 < π / (m : ℝ) by positivity],hθ⟩)
    norm_num [wave,phase] at hv
    exact hc.ne' hv
  · have fix : (fun i => coefficient c i * C (wave (m := m)) i) = C (wave (m := m)) := by
      funext i
      rw [hf]
      unfold coefficient
      split
      · rename_i h
        rcases h with h|h <;> norm_num [quadrature,phase,h]
      · simp
    rw [H, fix, hcc, neg_smul, neg_neg]

end
end Mhd.Kyp.Hall.Model.Cycle
