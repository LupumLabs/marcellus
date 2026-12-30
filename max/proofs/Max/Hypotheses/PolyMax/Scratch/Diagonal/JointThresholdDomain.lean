import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreshold
import Max.Hypotheses.PolyMax.Scratch.Diagonal.FlowLevel
import Mathlib.Analysis.Normed.Module.Connected

/-! # No flat levels at a positive threshold on an array with a start

The complement of the sites is connected. One actual equilibrium
gives a strict negative value of every test. Analytic continuation
therefore excludes a flat germ at every off-site point, even on a
component that no chosen start reaches.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThresholdDomain

open Electrostatics Conditioned JointThreshold JointLimited RayAtlas
open Set Filter Topology MeasureTheory

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x : Space} {t : ℝ}
  {z : Space}

def surface (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (i : Fin n) :=
  Above p q ∩ {x | test p q t i x = 0}

theorem above_open (p : Fin n → Space) (q : Fin n → ℝ) : IsOpen (Above p q) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have a := (finite_range p).isClosed.isOpen_compl.eventually_mem
    (show x ∈ (range p)ᶜ from fun ⟨i,e⟩ => hx.1 i e.symm)
  have ct : ContinuousAt (fun z => field p q z 0) x :=
    (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).continuous.continuousAt.comp
      (analyticAt_field hx.1 q).continuousAt
  filter_upwards [a,ct.eventually (lt_mem_nhds hx.2)] with y hy pos
  exact ⟨fun i e => hy ⟨i,e.symm⟩,pos⟩

theorem analytic (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    AnalyticOnNhd ℝ (test p q t i) (range p)ᶜ := by
  intro x hx
  have away (j) : x ≠ p j := fun e => hx ⟨j,e.symm⟩
  have f : AnalyticAt ℝ (fun y => field p q y 0) x :=
    ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).analyticAt _).comp (analyticAt_field away q)
  apply f.sub
  apply ContDiffAt.analyticAt
  refine (contDiffAt_const.mul (contDiffAt_id.dist ℝ contDiffAt_const (away i))).mul ?_
  apply ContDiffAt.sum
  intro j _
  exact contDiffAt_const.div ((contDiffAt_id.dist ℝ contDiffAt_const (away j)).pow 3)
    (pow_ne_zero 3 (dist_ne_zero.mpr (away j)))

theorem nonflat (active : ∃ j, q j ≠ 0) (root : Equilibrium p q z) (tp : 0 < t)
    (i : Fin n) (off : x ∈ (range p)ᶜ) : ¬ ∀ᶠ y in 𝓝 x, test p q t i y = 0 := by
  intro flat
  have dim : 1 < Module.rank ℝ Space :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [Space])
  have con := ((finite_range p).countable.isConnected_compl_of_one_lt_rank dim).isPreconnected
  have all := (analytic p q t i).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (0:ℝ))) con off flat
  have zero : test p q t i z = 0 := all (show z ∈ (range p)ᶜ from
    fun ⟨j,e⟩ => root.1 j e.symm)
  have nz := (mul_pos (mul_pos tp (dist_pos.mpr (root.1 i))) (slope_pos active root.1)).ne'
  rw [JointThreshold.test,root.2,PiLp.zero_apply,zero_sub,neg_eq_zero] at zero
  exact nz zero

theorem measured (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    MeasurableSet (surface p q t i) := by
  have op : IsOpen {x | x ∈ Above p q ∧ test p q t i x ≠ 0} :=
    isOpen_iff_mem_nhds.mpr fun x h =>
      inter_mem ((above_open p q).mem_nhds h.1)
        ((analytic p q t i x (fun ⟨j,e⟩ => h.1.1 j e.symm)).continuousAt.eventually_ne h.2)
  convert (above_open p q).measurableSet.diff op.measurableSet using 1
  ext x
  by_cases hx : x ∈ Above p q <;> simp [surface,hx]

theorem atlas (active : ∃ j, q j ≠ 0) (root : Equilibrium p q z) (tp : 0 < t) (i : Fin n) :
    Nonempty (Atlas (surface p q t i)) := by
  have sub : surface p q t i ⊆ (range p)ᶜ := fun _ h ⟨j,e⟩ => h.1.1 j e.symm
  exact FlowLevel.atlas (finite_range p).isClosed.isOpen_compl (analytic p q t i)
    sub (measured ..) (fun _ h => h.2) (fun _ h => nonflat active root tp i (sub h))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThresholdDomain
