import Max.Hypotheses.PolyMax.Scratch.Diagonal.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected

/-! # Continuing through one site

Take a real line through a selected site that misses every other site.
All other radii are real analytic on this line. The selected radius
is a constant multiple of |t|. Continuing an identity from negative
parameters to positive ones reverses exactly its sign. Density of
permitted directions then splits a continuous identity in space.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Lines

open Module Submodule Topology Filter
set_option autoImplicit false
noncomputable section

variable {I : Type*} {p : I → Space} {j i : I} {v : Space}

def directions (p : I → Space) (j : I) :=
  ⋂ i, ((ℝ ∙ (p i-p j) : Submodule ℝ Space) : Set Space)ᶜ

theorem dense [Finite I] (p : I → Space) (j : I) : Dense (directions p j) := by
  apply dense_iInter_of_isOpen
  · exact fun _ => (Submodule.closed_of_finiteDimensional _).isOpen_compl
  intro i
  apply interior_eq_empty_iff_dense_compl.mp
  apply Set.not_nonempty_iff_eq_empty.mp
  intro h
  have top := Submodule.eq_top_of_nonempty_interior' _ h
  have le := finrank_span_le_card (R := ℝ) ({p i-p j} : Set Space)
  rw [top,finrank_top,finrank_euclideanSpace_fin] at le
  simp at le

def line (p : I → Space) (j : I) (v : Space) (t : ℝ) := p j + t • v

theorem avoids (inj : Function.Injective p) (hv : v ∈ directions p j)
    (ne : i ≠ j) (t : ℝ) : line p j v t ≠ p i := by
  intro eq
  have slope : t • v = p i - p j := eq_sub_iff_add_eq.mpr ((add_comm _ _).trans eq)
  have ht : t ≠ 0 := by
    intro z
    exact inj.ne ne (sub_eq_zero.mp (slope.symm.trans (by rw [z,zero_smul])))
  apply Set.mem_iInter.mp hv i
  exact mem_span_singleton.mpr ⟨t⁻¹,by rw [← slope,inv_smul_smul₀ ht]⟩

theorem radius (inj : Function.Injective p) (hv : v ∈ directions p j)
    (ne : i ≠ j) (s : ℝ) : AnalyticAt ℝ (fun t => ‖line p j v t - p i‖) s := by
  have pos (t : ℝ) : 0 < ‖line p j v t - p i‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (avoids inj hv ne t))
  have h : AnalyticAt ℝ (fun t => ‖line p j v t - p i‖^2) s := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    simp only [line,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,sq]
    apply Finset.analyticAt_fun_sum
    intro k _
    have u : AnalyticAt ℝ (fun t => p j k + t * v k - p i k) s :=
      (analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)).fun_sub
        analyticAt_const
    exact u.fun_mul u
  refine (((h.log (pow_pos (pos s) _)).fun_mul (analyticAt_const (v := (1/2:ℝ)))).rexp').congr
    (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Real.log_pow]
  push_cast
  rw [mul_assoc,show (2:ℝ) * (Real.log ‖line p j v t - p i‖ * (1/2)) =
    Real.log ‖line p j v t - p i‖ by ring,Real.exp_log (pos t)]

theorem split {A B : ℝ → ℝ} (ha : ∀ t, AnalyticAt ℝ A t)
    (hb : ∀ t, AnalyticAt ℝ B t) (h : ∀ t, A t + |t| * B t = 0) :
    A 1 = 0 := by
  have cont : AnalyticOnNhd ℝ (fun t => A t - t * B t) Set.univ :=
    fun t _ => (ha t).fun_sub (analyticAt_id.fun_mul (hb t))
  have eq : (fun t => A t - t * B t) = fun _ => (0 : ℝ) := by
    apply cont.eq_of_eventuallyEq analyticOnNhd_const (z₀ := -1)
    filter_upwards [gt_mem_nhds (by norm_num : (-1:ℝ) < 0)] with t ht
    have e := h t
    rw [abs_of_neg ht,neg_mul] at e
    exact e
  have minus : A 1 - 1 * B 1 = 0 := congrFun eq 1
  have plus := h 1
  rw [abs_one] at plus
  linarith

theorem drop [Finite I] {A B : Space → ℝ}
    (hc : Continuous A)
    (ha : ∀ v ∈ directions p j, ∀ t, AnalyticAt ℝ (fun s => A (line p j v s)) t)
    (hb : ∀ v ∈ directions p j, ∀ t, AnalyticAt ℝ (fun s => B (line p j v s)) t)
    (h : ∀ x, A x + ‖x - p j‖ * B x = 0) : ∀ x, A x = 0 := by
  have all : (fun v => A (p j + v)) = fun _ => (0 : ℝ) := by
    apply Continuous.ext_on (dense p j) (hc.comp (continuous_const.add continuous_id))
      continuous_const
    intro v hv
    have z := split (ha v hv)
      (B := fun t => ‖v‖ * B (line p j v t))
      (fun t => analyticAt_const.fun_mul (hb v hv t)) (fun t => by
        simpa only [line,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mul_assoc]
          using h (line p j v t))
    change A (p j + v) = 0
    simpa only [line,one_smul] using z
  intro x
  simpa using congrFun all (x-p j)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Lines
