import Max.Hypotheses.PolyMax.Diagonal.RayStrata
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Analytic coordinates for a transverse bias ray

A linear correction parallel to the ray makes the physical field
locally invertible. The full preimage of the target line, rather
than just one chosen incoming path, is straight in this chart.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayChart

open Electrostatics Diagonal Diagonal.RayTransverse Filter Topology Set
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {c x : Space} {k : Fin 3}

def Parallel (c y : Space) := ∃ t : ℝ, y = t • c

def code (c : Space) (k : Fin 3) (y : Space) := y k / c k

theorem pick (ne : c ≠ 0) : ∃ k, c k ≠ 0 := by
  by_contra! eq
  exact ne (by ext k; exact eq k)

theorem continuous (c : Space) (k : Fin 3) : Continuous (code c k) :=
  (EuclideanSpace.proj k : Space →L[ℝ] ℝ).continuous.div_const _

theorem axis (nz : c k ≠ 0) (t : ℝ) : code c k (t • c) = t := by
  rw [code,PiLp.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ nz]

theorem restore (nz : c k ≠ 0) {y : Space} (par : Parallel c y) :
    code c k y • c = y := by
  obtain ⟨t,rfl⟩ := par
  rw [axis nz]

theorem shifted (p : Fin n → Space) (q : Fin n → ℝ) (c x : Space)
    (L : Space →L[ℝ] ℝ) : Parallel c (shift p q c L x) ↔ Parallel c (field p q x) := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t-L x,by rw [sub_smul,← ht,shift,add_sub_cancel_right]⟩
  rintro ⟨t,ht⟩
  exact ⟨t+L x,by rw [add_smul,← ht,shift]⟩

theorem chart (off : ∀ i, x ≠ p i) (h : Transverse p q c x) :
    ∃ e : OpenPartialHomeomorph Space Space, x ∈ e.source ∧
      AnalyticAt ℝ (e.symm : Space → Space) (e x) ∧
      ∀ y, Parallel c (e y) ↔ Parallel c (field p q y) := by
  obtain ⟨L,ok⟩ := h
  have unit := ContinuousLinearMap.isUnit_iff_bijective.mpr ok
  let A := ContinuousLinearEquiv.ofUnit unit.unit
  have hA : HasStrictFDerivAt (shift p q c L) (A : Space →L[ℝ] Space) x := by
    rw [show (A : Space →L[ℝ] Space) = _ from unit.unit_spec,fderiv_field off]
    exact (hasStrictFDerivAt_field off).add (L.hasStrictFDerivAt.smul_const c)
  let e := hA.toOpenPartialHomeomorph (shift p q c L)
  have src : x ∈ e.source := hA.mem_toOpenPartialHomeomorph_source
  refine ⟨e,src,?_,fun y => shifted p q c y L⟩
  have cd : ContDiffAt ℝ ω (shift p q c L) x :=
    (analyticAt_field off q).contDiffAt.add
      (L.contDiff.contDiffAt.smul contDiffAt_const)
  refine (e.contDiffAt_symm (n := ω) (f₀' := A) (e.map_source src) ?_ ?_).analyticAt
  · rw [e.left_inv src]
    exact hA.hasFDerivAt
  rw [e.left_inv src]
  exact cd

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayChart
