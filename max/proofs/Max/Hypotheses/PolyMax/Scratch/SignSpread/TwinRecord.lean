import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinConnect
import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinBlock
import Max.Hypotheses.PolyMax.Scratch.SignSpread.TraceReversal

/-! # The observations whose joint occupancy is being tested

One true kernel, unit sightline, transverse Jacobian up to positive
scale, orientation and incoming multiplicity are held fixed. Absolute
position, axial range, size of the Jacobian and reversal time remain
free. The local real trace calculation counts all spatial points in a
small ball. Accessibility is a separate part of the record.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinRecord

open Electrostatics Challenge Folds ReplaySites TwinBlock EndMap Filter Topology Set

set_option autoImplicit false
noncomputable section

open Transport FoldDetRate FoldHeight FoldResponse

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x y z : Space} {t : unitInterval}

def Shape (p : Fin n → Space) (q : Fin n → ℝ) (z : Space) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ v, jacobian p q z v = b • diag 0 1 v

theorem ker (s : Shape p q z) : jacobian p q z axis = 0 := by
  obtain ⟨b,_,h⟩ := s
  rw [h]
  have e : diag 0 1 axis = 0 := by
    ext j
    fin_cases j <;> norm_num [diag,axis,point,Matrix.cons_val_two]
  rw [e,smul_zero]

theorem rank (s : Shape p q z) : FoldOrdinary.Axis p q z axis := by
  obtain ⟨b,bp,h⟩ := s
  intro w hw
  rw [h,smul_eq_zero] at hw
  have d := hw.resolve_left bp.ne'
  have y := congrArg (fun v : Space => v 1) d
  have z := congrArg (fun v : Space => v 2) d
  norm_num [diag,Matrix.cons_val_two] at y z
  refine ⟨w 0,?_⟩
  ext j
  fin_cases j <;> simp [point,axis,y,z,Matrix.cons_val_two]

structure Record (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n)
    (t : unitInterval) (z : Space) : Prop where
  unit : q i = 1
  early : 0 < (t:ℝ) ∧ (t:ℝ) < 1/2
  ray : direction p i z = -axis
  sign : radial p i z axis < 0
  shape : Shape p (move q i t) z
  up : 0 < cubic p (move q i t) z axis
  root : Equilibrium p (move q i t) z

namespace Record

theorem crit (h : Record p q i t z) :
    Critical (Prepared.line p q i (Prepared.time q i t)) z axis := by
  rw [Prepared.path]
  exact ⟨h.root,ReplayKernel.norm,ker h.shape⟩

theorem fold (h : Record p q i t z) :
    Fold (Prepared.line p q i) (Prepared.time q i t) z axis := by
  apply (FoldCriterion.iff h.crit).mpr
  rw [Prepared.path]
  exact ⟨rank h.shape,h.sign.ne,h.up.ne'⟩

theorem event (h : Record p q i t z) : FoldWindow.Event p q i t z := by
  refine ⟨h.root,fun bad => ?_⟩
  have inj := bad.2.1
  rw [fderiv_field h.root.1] at inj
  have e := inj ((ker h.shape).trans (map_zero _).symm)
  simpa [e] using ReplayKernel.norm

theorem lift (h : Record p q i t z) :
    ∃! s, PhysicalSheet.Positive p (move q i t) z s := PhysicalSheet.unique.mpr h.root

theorem exact (h : Record p q i t z) (ne : x ≠ y)
    (a : Ends p q i x t z) (b : Ends p q i y t z) : {v | Ends p q i v t z} = {x,y} :=
  ReplaySharp.exact_pair (h.unit.trans_ne one_ne_zero) h.fold ne a b

theorem death (h : Record p q i t z) (a : Ends p q i x t z) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), TraceReversal.Local p q i z t 1 R :=
  TraceReversal.death (h.unit.trans_ne one_ne_zero) a h.crit h.fold

end Record

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinRecord
