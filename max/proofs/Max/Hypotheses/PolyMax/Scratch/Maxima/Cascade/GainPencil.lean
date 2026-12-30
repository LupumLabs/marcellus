import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainData

/-! # A cyclic vector test along a line of equilibrium data

The test excludes every quadratic relation, including ones coming
from a repeated eigenvalue of a real symmetric three-dimensional map.
It is a polynomial even when the interpolating data collapse.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainPencil

open Electrostatics GainData Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

def probe : Space := WithLp.toLp 2 fun _ => 1

def test (f : Space → Space) : ℝ :=
  let u := f probe
  let w := f u
  (u 0-u 2)*(w 1-w 2) - (u 1-u 2)*(w 0-w 2)

theorem quadratic {f : Space → Space} {a b : ℝ}
    (h : ∀ z, f (f z) = a • f z + b • z) : test f = 0 := by
  unfold test
  dsimp only
  rw [h]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,probe]
  ring

private theorem coord {x : ℝ} {f : ℝ → Space} (h : AnalyticAt ℝ f x) (i : Fin 3) :
    AnalyticAt ℝ (fun t => f t i) x :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt _).comp h

private theorem dot {x : ℝ} {f g : ℝ → Space} (h : AnalyticAt ℝ f x)
    (k : AnalyticAt ℝ g x) : AnalyticAt ℝ (fun t => ⟪f t,g t⟫) x := by
  simp only [PiLp.inner_apply,Real.inner_apply]
  exact Finset.analyticAt_fun_sum _ fun i _ => (coord h i).mul (coord k i)

private theorem step {x : ℝ} {a : ℝ → Fin n → ℝ} {v : ℝ → Fin n → Space}
    {z : ℝ → Space} (ha : ∀ i, AnalyticAt ℝ (fun t => a t i) x)
    (hv : ∀ i, AnalyticAt ℝ (fun t => v t i) x) (hz : AnalyticAt ℝ z x) :
    AnalyticAt ℝ (fun t => action (a t) (v t) (z t)) x := by
  unfold action wt
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact (((ha i).mul (dot (hv i) (hv i))).smul hz).sub
    (((analyticAt_const.mul (ha i)).mul (dot (hv i) hz)).smul (hv i))

theorem dense {a b : Fin n → ℝ} {v w : Fin n → Space} (nz : test (action b w) ≠ 0) :
    ∃ᶠ t in 𝓝 (0 : ℝ),
      test (action ((1-t) • a + t • b) ((1-t) • v + t • w)) ≠ 0 := by
  let L (t : ℝ) := action ((1-t) • a + t • b) ((1-t) • v + t • w)
  have h : AnalyticOnNhd ℝ (fun t => test (L t)) univ := by
    intro x _
    have act {z : ℝ → Space} (hz : AnalyticAt ℝ z x) :
        AnalyticAt ℝ (fun t => L t (z t)) x := by
      refine step ?_ ?_ hz <;> intro i <;> simp only [Pi.add_apply,Pi.smul_apply] <;> fun_prop
    have u := act (analyticAt_const (v := probe))
    have p := coord u
    have q := coord (act u)
    exact ((p 0 |>.sub (p 2)).mul (q 1 |>.sub (q 2))).sub
      ((p 1 |>.sub (p 2)).mul (q 0 |>.sub (q 2)))
  by_contra no
  have eq : (fun t => test (L t)) =ᶠ[𝓝 0] fun _ => 0 := by
    simpa only [not_frequently,not_ne_iff,EventuallyEq,L] using no
  have e := congrFun (h.eq_of_eventuallyEq analyticOnNhd_const eq) 1
  exact nz (by simpa [L] using e)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainPencil
