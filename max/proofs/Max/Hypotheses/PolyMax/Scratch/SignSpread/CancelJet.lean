import Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelTable
import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldModes

/-! # Continuous physical jets at the moving event

The time coordinate is substituted after taking spatial derivatives.
All sites, strengths, the stopping time and the chosen unit kernel may
vary. No lower bound on the derivative or on the distance to the next
event is used.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelJet

open Electrostatics Challenge Set Filter Topology StableTip StableChart FoldDetRate Transport

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)

variable {n : ℕ} {A : P n} {x : Space} {i : Fin n} {y : Tip}

theorem smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → P n} {z : E → Space} {b : E}
    (ca : ContDiffAt ℝ 2 a b) (cz : ContDiffAt ℝ 2 z b)
    (off : ∀ j, z b ≠ (a b).1 j) :
    ContDiffAt ℝ 2 (fun u => field (a u).1 (a u).2 (z u)) b := by
  apply ContDiffAt.sum
  intro j _
  have p := (contDiff_apply ℝ Space j).contDiffAt.comp b ca.fst
  have q := (contDiff_apply ℝ ℝ j).contDiffAt.comp b ca.snd
  exact (q.div ((cz.dist ℝ p (off j)).pow 3)
    (pow_ne_zero _ (dist_ne_zero.mpr (off j)))).smul (cz.sub p)

theorem first (off : ∀ j, x ≠ A.1 j) :
    ContDiffAt ℝ 1 (fun a : P n × Space => fderiv ℝ (field a.1.1 a.1.2) a.2) (A,x) :=
  ContDiffAt.fderiv (f := fun a : P n × Space => field a.1.1 a.1.2) (g := Prod.snd)
    (smooth contDiffAt_fst.fst contDiffAt_snd off) contDiffAt_snd (by norm_num)

theorem second (off : ∀ j, x ≠ A.1 j) :
    ContinuousAt (fun a : P n × Space =>
      fderiv ℝ (fderiv ℝ (field a.1.1 a.1.2)) a.2) (A,x) := by
  have h : ContDiffAt ℝ 1 (Function.uncurry (fun a : P n × Space =>
      fderiv ℝ (field a.1.1 a.1.2))) ((A,x),x) :=
    (first (A := A) off).comp (f := fun b : (P n × Space) × Space => (b.1.1,b.2))
      ((A,x),x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (h.fderiv (g := Prod.snd) (m := 0) contDiffAt_snd (by simp)).continuousAt

def slope (i : Fin n) (A : P n) (y : Tip) :=
  fderiv ℝ (field A.1 (move A.2 i y.1)) y.2.1

def bend (i : Fin n) (A : P n) (y : Tip) :=
  cubic A.1 (move A.2 i y.1) y.2.1 y.2.2

theorem input (i : Fin n) :
    Continuous (fun a : P n × Tip => (slice i a.1 a.2.1,a.2.2.1)) :=
  ((parameter i).comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd.fst

theorem slopes (off : ∀ j, y.2.1 ≠ A.1 j) (i : Fin n) :
    ContinuousAt (Function.uncurry (slope i)) (A,y) := by
  have h := (first (A := slice i A y.1) off).continuousAt.comp
    (f := fun a : P n × Tip => (slice i a.1 a.2.1,a.2.2.1)) ((input i).continuousAt (x := (A,y)))

  exact h

theorem bends (off : ∀ j, y.2.1 ≠ A.1 j) (i : Fin n) :
    ContinuousAt (Function.uncurry (bend i)) (A,y) := by
  have h := (second (A := slice i A y.1) off).comp
    (f := fun a : P n × Tip => (slice i a.1 a.2.1,a.2.2.1)) ((input i).continuousAt (x := (A,y)))
  have c : ContinuousAt (fun a : P n × Tip => a.2.2.2) (A,y) := by fun_prop
  exact c.inner (𝕜 := ℝ) ((h.clm_apply c).clm_apply c)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelJet
