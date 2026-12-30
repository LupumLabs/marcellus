import Max.Hypotheses.PolyMax.ComplexDegree.Geometry.Basic
import Max.Hypotheses.PolyMax.Challenge.Position
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Dense site configurations for the one-anchor count -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Set

variable {n : ℕ}

private theorem analytic (i j : Fin n) :
    AnalyticOnNhd ℝ (fun p : Fin n → Space => sep p i j) univ := by
  intro p _
  have coord (l : Fin n) (k : Fin 3) : AnalyticAt ℝ (fun a : Fin n → Space => a l k) p :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (ContinuousLinearMap.proj l) :
      (Fin n → Space) →L[ℝ] ℝ).analyticAt p
  simp only [sep,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => ((coord i k).sub (coord j k)).pow 2

private def oblique (i j k : Fin n) :=
  {p : Fin n → Space | sep p i k + sep p j k ≠ sep p i j}

private theorem open_oblique (i j k : Fin n) : IsOpen (oblique i j k) :=
  isOpen_ne_fun ((continuousOn_univ.mp (analytic i k).continuousOn).add
    (continuousOn_univ.mp (analytic j k).continuousOn))
    (continuousOn_univ.mp (analytic i j).continuousOn)

private theorem dense_oblique {i j k : Fin n} (hi : i ≠ k) (hj : j ≠ k) :
    Dense (oblique i j k) := by
  intro a
  rw [mem_closure_iff_frequently]
  by_contra h
  have eq : (fun p : Fin n → Space => sep p i k + sep p j k) =ᶠ[𝓝 a]
      (fun p => sep p i j) := by
    simpa only [not_frequently,oblique,mem_setOf_eq,not_ne_iff,EventuallyEq] using h
  let v : Space := EuclideanSpace.single 0 1
  let b (l : Fin n) := if l = k then v else 0
  have bad := congrFun (((analytic i k).add (analytic j k)).eq_of_eventuallyEq
    (analytic i j) eq) b
  simp [b,hi,hj,sep,v] at bad

private def independent (p : Fin n → Space) :=
  ∀ s : Finset (Fin n), s.card ≤ 4 → AffineIndependent ℝ (fun i : s => p i)

private theorem dense_independent : Dense {p : Fin n → Space | independent p} := by
  intro p
  apply mem_closure_iff_frequently.mpr
  apply (Challenge.GeneralPosition.frequently_independent p).mono
  intro a ha s hs
  exact ha (by simpa using hs) (Function.Embedding.subtype _)

private theorem open_independent : IsOpen {p : Fin n → Space | independent p} := by
  simp only [independent,Set.setOf_forall]
  refine isOpen_iInter_of_finite fun s => isOpen_iInter_of_finite fun _ => ?_
  have cont : Continuous (fun a : Fin n → Space => fun i : s => a i) :=
    continuous_pi fun i => continuous_apply i.val
  exact isOpen_setOf_affineIndependent.preimage cont

theorem open_general : IsOpen {p : Fin n → Space | General p} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have all : ∀ᶠ a in 𝓝 p, ∀ i j k, i ≠ j → i ≠ k → j ≠ k → a ∈ oblique i j k :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
      eventually_all.mpr fun e => eventually_all.mpr fun f => eventually_all.mpr fun g =>
        (open_oblique i j k).mem_nhds (hp.oblique i j k e f g)
  filter_upwards [open_independent.mem_nhds hp.affine,all] with a ha h using ⟨ha,h⟩

theorem dense_general : Dense {p : Fin n → Space | General p} := by
  let I := {t : Fin n × Fin n × Fin n // t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}
  let U (t : I) := oblique t.val.1 t.val.2.1 t.val.2.2
  have op (t : I) : IsOpen (U t) := open_oblique ..
  have dense : Dense (⋂ t, U t) :=
    dense_iInter_of_isOpen op (fun t => dense_oblique t.property.1 t.property.2)
  refine (dense_independent.inter_of_isOpen_left dense open_independent).mono ?_
  rintro p ⟨aff,obs⟩
  exact ⟨aff,fun i j k _ e f => mem_iInter.mp obs (⟨(i,j,k),e,f⟩ : I)⟩

theorem near (p : Fin n → Space) : ∃ᶠ w in 𝓝 p, General w :=
  mem_closure_iff_frequently.mp (dense_general p)

end
end Max.Hypotheses.PolyMax.ComplexDegree
