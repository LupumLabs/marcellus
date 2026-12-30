import Max.Hypotheses.PolyMax.MarkedSite.Boundary
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Compactness in the chart of the marked distance

Normalize the two parameter lists independently. In the compact set of
normalized solutions the marked gap never vanishes, so dividing every
coordinate by it gives a compact image.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Set

set_option autoImplicit false
noncomputable section

variable {ι κ V : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {e : OrthonormalBasis κ ℝ V}
  {p : ι → V} {c : ι → ℂ} {k l : ℕ} {j : ι} {r : Key κ → ℂ} {u : ι → ℂ}

theorem Contact.scale (h : Contact e p c k l j r u) (a b : ℂ) :
    Contact e p c k l j (a • r) (b • u) := by
  refine ⟨⟨?_,fun y => ?_⟩,fun i => ?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,h.1.1,mul_zero]
  · simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,h.1.2,mul_zero]
  · simp only [gap_smul,Pi.smul_apply,smul_eq_mul,mul_pow]
    linear_combination b^k * a^l * h.2 i

private abbrev Frame (ι κ : Type*) [Fintype ι] [Fintype κ] :=
  Metric.sphere (0 : Key κ → ℂ) 1 × Metric.sphere (0 : ι → ℂ) 1

private theorem unit_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} (hx : x ≠ 0) : ∃ a : ℂ, a ≠ 0 ∧ a • x ∈ Metric.sphere 0 1 := by
  have pos := norm_pos_iff.mpr hx
  refine ⟨(‖x‖ : ℂ)⁻¹,inv_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne'),?_⟩
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos pos,inv_mul_cancel₀ pos.ne']

/-- Two optional homogeneous equations. On the cone the constant term
is the squared norm of the center in the affine chart. Under balance
the second moment is the Coulomb potential. -/
def Cuts (p : ι → V) (cone level : Prop) (r : Key κ → ℂ) (u : ι → ℂ) : Prop :=
  (cone → r none * r (some none) = ∑ s, r (some (some s))^2) ∧
  (level → ∑ i, u i * (‖p i‖^2 : ℝ) = 0)

variable {cone level : Prop}

omit [InnerProductSpace ℝ V] in
theorem Cuts.scale (h : Cuts p cone level r u) (a b : ℂ) :
    Cuts p cone level (a • r) (b • u) := by
  constructor
  · intro hc
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,← h.1 hc]
    ring
  · intro hz
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,h.2 hz,mul_zero]

/-- Exclusion of the marked hyperplane on the projective solution set. -/
def Avoids (e : OrthonormalBasis κ ℝ V) (p : ι → V) (c : ι → ℂ) (k l : ℕ)
    (j : ι) (cone level : Prop) : Prop :=
  ∀ r u, r ≠ 0 → u ≠ 0 → Contact e p c k l j r u →
    Cuts p cone level r u → gap e r (p j) ≠ 0

theorem compact_ratio_of_avoids (safe : Avoids e p c k l j cone level) (s : Key κ) :
    ∃ K : Set ℂ, IsCompact K ∧ ∀ r u, r ≠ 0 → u ≠ 0 →
      Contact e p c k l j r u → Cuts p cone level r u → r s / gap e r (p j) ∈ K := by
  let B := {v : Frame ι κ | Contact e p c k l j v.1.val v.2.val ∧ Cuts p cone level v.1.val v.2.val}
  have c1 (m : Key κ) : Continuous fun v : Frame ι κ => v.1.val m :=
    (continuous_apply m).comp (continuous_subtype_val.comp continuous_fst)
  have c2 (i : ι) : Continuous fun v : Frame ι κ => v.2.val i :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have closed : IsClosed B := by
    simp only [B,Contact,Balance,Cuts,gap,Set.setOf_and,Set.setOf_forall]
    refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ (isClosed_iInter fun y => ?_))
      (isClosed_iInter fun i => ?_)) (IsClosed.inter (isClosed_iInter fun _ => ?_)
        (isClosed_iInter fun _ => ?_))
    all_goals apply isClosed_eq <;> fun_prop
  let f (v : Frame ι κ) := v.1.val s / gap e v.1.val (p j)
  have cont : ContinuousOn f B := by
    refine ContinuousOn.div (c1 s).continuousOn (Continuous.continuousOn (by unfold gap; fun_prop)) ?_
    exact fun v hv => safe _ _
      (norm_ne_zero_iff.mp (by simp)) (norm_ne_zero_iff.mp (by simp)) hv.1 hv.2
  refine ⟨f '' B,closed.isCompact.image_of_continuousOn cont,?_⟩
  intro r u nr nu sol cuts
  obtain ⟨a,na,ha⟩ := unit_scale nr
  obtain ⟨b,_,hb⟩ := unit_scale nu
  refine ⟨(⟨_,ha⟩,⟨_,hb⟩),⟨sol.scale a b,cuts.scale a b⟩,?_⟩
  change (a • r) s / gap e (a • r) (p j) = _
  rw [gap_smul,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ na]

theorem general_avoids [FiniteDimensional ℝ V] (e : OrthonormalBasis κ ℝ V)
    (h : General p j) (active : c j ≠ 0) (k : ℕ) (hl : 0 < l) :
    Avoids e p c k l j False False :=
  fun _ _ nr nu sol _ => marked_ne e h active hl nr nu sol

theorem compact_ratio [FiniteDimensional ℝ V] (e : OrthonormalBasis κ ℝ V)
    (h : General p j) (active : c j ≠ 0) (k : ℕ) (hl : 0 < l) (s : Key κ) :
    ∃ K : Set ℂ, IsCompact K ∧ ∀ r u, r ≠ 0 → u ≠ 0 →
      Contact e p c k l j r u → r s / gap e r (p j) ∈ K := by
  simpa only [Cuts,IsEmpty.forall_iff,and_self,true_implies] using
    compact_ratio_of_avoids (general_avoids e h active k hl) s

end
end Max.Hypotheses.PolyMax.MarkedSite
