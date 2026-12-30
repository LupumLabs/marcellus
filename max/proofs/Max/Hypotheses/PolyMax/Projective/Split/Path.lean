import Max.Hypotheses.PolyMax.Projective.Split.Power
import Max.Hypotheses.PolyMax.Projective.Split.Residual
import Max.Hypotheses.PolyMax.Projective.Count.Power
import Max.Hypotheses.PolyMax.Projective.Finite

/-! # A two-stage path from variable powers to the independent power model

First freeze the row weights at the reference solution while lowering
the exponents to zero. Then deform the nonvanishing residual factors
to constants. Both stages are flat at the joining time.
-/

namespace Max.Hypotheses.PolyMax.Projective.Split

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Metric
open scoped Classical

variable {n b : ℕ} {d w c : Fin n → ℝ} {r : Fin b → ℝ}
  {y z a : Fin b → ℂ} {l : Fin b → ℕ} {ε δ : ℝ}

def slow (t : ℝ) := Real.smoothTransition (1 - 2*t)

def fast (t : ℝ) := Real.smoothTransition (2*t - 1)

private theorem slow_smooth : ContDiff ℝ 2 slow :=
  Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ 2 (fun t : ℝ => 1-2*t))

private theorem fast_smooth : ContDiff ℝ 2 fast :=
  Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ 2 (fun t : ℝ => 2*t-1))

def leading (d w : Fin n → ℝ) (z : Fin b → ℂ) (l : Fin b → ℕ) (i : Fin b) :=
  moment d w (z i) (l i)

def path (d w : Fin n → ℝ) (r : Fin b → ℝ) (z : Fin b → ℂ) (l : Fin b → ℕ)
    (p : ((Fin n → ℝ) × ℝ) × ℝ × (Fin b → ℂ)) :=
  let t := p.2.1
  let x := p.2.2
  let u := slow t • r
  let q := thaw d w u z + slow t • p.1.1
  (1 - fast t) • system d q u x + fast t • model z (leading d w z l) l p.1.2 x

theorem start (hn : NoPole d z) (c c' : Fin n → ℝ) (r : Fin b → ℝ)
    (l : Fin b → ℕ) (ε : ℝ) (y : Fin b → ℂ) :
    path d (weights d c r z) r z l ((c'-c,ε),0,y) = system d c' r y := by
  simp [path,slow,fast,thaw_weights _ _ hn,Real.smoothTransition.zero_of_nonpos (by norm_num : (-1:ℝ) ≤ 0)]

theorem finish (d w : Fin n → ℝ) (r : Fin b → ℝ) (l : Fin b → ℕ) (z y : Fin b → ℂ)
    (p : (Fin n → ℝ) × ℝ) :
    path d w r z l (p,1,y) = model z (leading d w z l) l p.2 y := by
  simp [path,fast,show (2:ℝ)-1 = 1 by norm_num]

theorem path_smooth (hn : NoPole d z) (w : Fin n → ℝ) (r : Fin b → ℝ)
    (l : Fin b → ℕ) (t : ℝ) :
    ContDiffAt ℝ 2 (path d w r z l) ((0,0),t,z) := by
  let P := ((Fin n → ℝ) × ℝ) × ℝ × (Fin b → ℂ)
  let p : P := ((0,0),t,z)
  have time : ContDiffAt ℝ 2 (fun p : P => p.2.1) p := contDiffAt_snd.fst
  have point : ContDiffAt ℝ 2 (fun p : P => p.2.2) p := contDiffAt_snd.snd
  have hs := slow_smooth.contDiffAt.comp p time
  have hf := fast_smooth.contDiffAt.comp p time
  have u : ContDiffAt ℝ 2 (fun p : P => slow p.2.1 • r) p := hs.smul contDiffAt_const
  have q : ContDiffAt ℝ 2
      (fun p : P => thaw d w (slow p.2.1 • r) z + slow p.2.1 • p.1.1) p :=
    (((smooth_thaw w hn _).of_le (show (2 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) from
        WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞))))).comp p u).add
      (hs.smul contDiffAt_fst.fst)
  have old := smooth_family (D := fun _ => d) contDiffAt_const q u point hn
  have new := (model_smooth z (leading d w z l) l).contDiffAt.comp p
    (contDiffAt_fst.snd.prodMk point)
  exact ((contDiffAt_const.sub hf).smul old).add (hf.smul new)

end
end Max.Hypotheses.PolyMax.Projective.Split
