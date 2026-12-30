import Max.Hypotheses.PolyMax.Challenge.Folds.Support

/-! # An augmented equation for singular equilibria -/

namespace Max.Hypotheses.PolyMax.Challenge.Folds

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Path

abbrev State := ℝ × Space × Space

variable {n : ℕ} {z : P n} {x v : Space} {path : ℝ → P n}

def test (z : P n) (x v : Space) : State :=
  (‖v‖^2 - 1, field z.1 z.2 x, jacobian z.1 z.2 x v)

def system (path : ℝ → P n) (s : State) := test (path s.1) s.2.1 s.2.2

def shift (path : ℝ → P n) (a : P n) (t : ℝ) := a + path t

structure Critical (z : P n) (x v : Space) : Prop where
  root : Equilibrium z.1 z.2 x
  unit : ‖v‖^2 = 1
  ker : jacobian z.1 z.2 x v = 0

theorem Critical.ne (h : Critical z x v) : v ≠ 0 :=
  fun e => (zero_ne_one : (0 : ℝ) ≠ 1) (by simpa [e] using h.unit)

theorem Critical.zero (h : Critical z x v) : test z x v = 0 := by
  simp only [test,h.unit,sub_self,h.root.2,h.ker]
  rfl

theorem critical_of_zero (away : ∀ i, x ≠ z.1 i) (eq : test z x v = 0) :
    Critical z x v := by
  simp only [test,Prod.mk_eq_zero,sub_eq_zero] at eq
  exact ⟨⟨away,eq.2.1⟩,eq.1,eq.2.2⟩

def Fold (path : ℝ → P n) (t : ℝ) (x v : Space) :=
  Function.Bijective (fderiv ℝ (system path) (t,x,v))

/-- At most one spatial equilibrium is singular. Its normalized kernel
equations have invertible derivative in time, space and the kernel vector. -/
structure Simple (path : ℝ → P n) (t : ℝ) : Prop where
  fold : ∀ x v, Critical (path t) x v → Fold path t x v
  unique : ∀ x v y w, Critical (path t) x v → Critical (path t) y w → x = y

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → P n} {g h : E → Space} {e : E}

theorem smooth_field (hf : ContDiffAt ℝ 1 f e) (hg : ContDiffAt ℝ 1 g e)
    (away : ∀ i, g e ≠ (f e).1 i) :
    ContDiffAt ℝ 1 (fun u => field (f u).1 (f u).2 (g u)) e := by
  apply ContDiffAt.sum
  intro i _
  have pos := (contDiff_apply ℝ Space i).contDiffAt.comp e hf.fst
  have strength := (contDiff_apply ℝ ℝ i).contDiffAt.comp e hf.snd
  exact (strength.div ((hg.dist ℝ pos (away i)).pow 3)
    (pow_ne_zero _ (dist_ne_zero.mpr (away i)))).smul (hg.sub pos)

theorem smooth_test (hf : ContDiffAt ℝ 1 f e) (hg : ContDiffAt ℝ 1 g e)
    (hh : ContDiffAt ℝ 1 h e) (away : ∀ i, g e ≠ (f e).1 i) :
    ContDiffAt ℝ 1 (fun u => test (f u) (g u) (h u)) e := by
  refine ((hh.norm_sq ℝ).sub contDiffAt_const).prodMk
    ((smooth_field hf hg away).prodMk ?_)
  simp only [jacobian_apply]
  apply ContDiffAt.sum
  intro i _
  have pos := (contDiff_apply ℝ Space i).contDiffAt.comp e hf.fst
  have strength := (contDiff_apply ℝ ℝ i).contDiffAt.comp e hf.snd
  have d := hg.dist ℝ pos (away i)
  have ne := dist_ne_zero.mpr (away i)
  exact ((strength.div (d.pow 3) (pow_ne_zero _ ne)).smul hh).sub
    ((((contDiffAt_const.mul strength).div (d.pow 5) (pow_ne_zero _ ne)).mul
      ((hg.sub pos).inner ℝ hh)).smul (hg.sub pos))

theorem smooth_system (sm : ContDiff ℝ 1 path) {s : State}
    (away : ∀ i, s.2.1 ≠ (path s.1).1 i) : ContDiffAt ℝ 1 (system path) s :=
  smooth_test (f := fun z : State => path z.1)
    (sm.contDiffAt.comp s contDiffAt_fst) contDiffAt_snd.fst contDiffAt_snd.snd away

theorem smooth_shift (a : P n) (sm : ContDiff ℝ 1 path) :
    ContDiff ℝ 1 (shift path a) := contDiff_const.add sm

end Smooth

end
end Max.Hypotheses.PolyMax.Challenge.Folds
