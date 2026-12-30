import Max.Hypotheses.PolyMax.Witness.Bound
import Max.Hypotheses.PolyMax.Witness.Cast
import Max.Hypotheses.PolyMax.Witness.Contraction
import Max.Hypotheses.PolyMax.Discrete.Basic

/-! # From a passing box to an isolated regular equilibrium -/

namespace Max.Hypotheses.PolyMax.Witness

open Electrostatics Lift Metric

set_option autoImplicit false

variable {σ ι J : Type*}

theorem Apart.disjoint [Fintype σ] {A B : Box σ ℝ} (h : Apart A B) :
    Disjoint (closedBall A.center A.radius) (closedBall B.center B.radius) := by
  obtain ⟨i,gap⟩ := h
  apply Set.disjoint_left.mpr
  intro z ha hb
  have bound : dist A.center B.center ≤ A.radius + B.radius :=
    (dist_triangle _ z _).trans (add_le_add (by rw [dist_comm]; exact ha) hb)
  rw [dist_eq_norm] at bound
  exact gap.not_ge ((Real.norm_eq_abs _).symm.le.trans
    ((norm_le_pi_norm (A.center - B.center) i).trans bound))

variable [Fintype ι] [DecidableEq ι]

/-- A passing box contains the lift of a regular physical root and
excludes the lift of every other equilibrium, including on the boundary. -/
theorem Passes.root {p : ι → Space} {q : ι → ℝ} {B : Box (Coord ι) ℝ}
    (test : Passes (fun i j => p i j) q B) :
    ∃ x, Nondegenerate p q x ∧ encode p x ∈ ball B.center B.radius ∧
      ∀ y, Equilibrium p q y → encode p y ∈ closedBall B.center B.radius → y = x := by
  have small : 2 * ‖rows B.left (system (fun i j => p i j) q B.center)‖ < B.radius := by
    rw [← lt_div_iff₀' (by norm_num : (0:ℝ) < 2)]
    apply (pi_norm_lt_iff (half_pos test.1)).mpr
    intro i
    rw [Real.norm_eq_abs, lt_div_iff₀' (by norm_num : (0:ℝ) < 2)]
    exact test.2.2.1 i
  obtain ⟨z,hz,zero,reg,unique⟩ := contraction_root_unique (rows B.left) test.1
    ((contDiff_system _ _).differentiable one_ne_zero) small test.derivative
  have pos (i : ι) : 0 < z (.inr i) := by
    have d := (norm_le_pi_norm (z - B.center) (.inr i)).trans_lt
      (show ‖z - B.center‖ < B.radius by rwa [mem_ball, dist_eq_norm] at hz)
    rw [Real.norm_eq_abs, Pi.sub_apply] at d
    linarith [(abs_lt.mp d).1, test.2.1 i]
  refine ⟨point z, decode_regular pos zero reg, ?_, fun y hy mem => ?_⟩
  · rwa [← (decode_root pos zero).2]
  · exact congrArg point (unique _ mem (encode_root hy))

theorem family {p : ι → Space} {q : ι → ℝ} {boxes : J → Box (Coord ι) ℝ}
    (pass : ∀ j, Passes (fun i k => p i k) q (boxes j))
    (sep : Pairwise fun j k => Apart (boxes j) (boxes k)) :
    ∃ x : J → Space, Function.Injective x ∧ ∀ j, Nondegenerate p q (x j) := by
  choose x reg mem _ using fun j => (pass j).root (p := p)
  refine ⟨x,fun i j eq => by_contra fun ne => ?_,reg⟩
  exact Set.disjoint_left.mp (sep ne).disjoint (ball_subset_closedBall (mem i))
    (ball_subset_closedBall (eq.symm ▸ mem j))

/-- Soundness for integer inputs. The tested inequalities are all rational. -/
theorem sound {p : ι → Fin 3 → ℤ} {q : ι → ℤ} {boxes : J → Box (Coord ι) ℚ}
    (pass : ∀ j, Passes (fun i k => (p i k : ℚ)) (fun i => (q i : ℚ)) (boxes j))
    (sep : Pairwise fun j k => Apart (boxes j) (boxes k)) :
    ∃ x : J → Space, Function.Injective x ∧
      ∀ j, Nondegenerate (latticeSite ∘ p) (fun i => (q i : ℝ)) (x j) := by
  refine family (boxes := fun j => (boxes j).real) (fun j => ?_) fun j k ne =>
    (apart_real _ _).mpr (sep ne)
  simpa [latticeSite] using! (passes_real _ _ _).mpr (pass j)

end Max.Hypotheses.PolyMax.Witness
