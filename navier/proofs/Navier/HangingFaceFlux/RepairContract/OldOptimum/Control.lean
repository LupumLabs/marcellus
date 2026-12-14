import Navier.HangingFaceFlux.RepairContract.OldOptimum.Patch

/-! Exact global optimality for equal-size neighbors. The unchanged exterior supplies its
physical L² space and the graph of its admissible fields and four whole-face constants. -/

open InnerProductSpace
namespace Navier.HangingFaceFlux.RepairContract.OldOptimum

open PhysicalRT0
open TargetGap (Field Scalar HasH1Gradient)

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def avg {X : Type*} [Add X] [SMul ℝ X] (x y : X) : X := (1/2 : ℝ) • (x+y)

def Faces.average (a b : Faces) : Faces :=
  ⟨avg a.west b.west, avg a.east b.east, avg a.south b.south, avg a.north b.north⟩

/-- The graph records the unchanged exterior admissibility constraints (including its source
and its internal normals) and the four coordinate-normal traces seen by the parent. Its
midpoint law follows from linearity. A represented exterior field determines its trace. -/
structure Exterior (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  admits : E → Faces → Prop
  midpoint : ∀ {e e' a b}, admits e a → admits e' b → admits (avg e e') (a.average b)
  trace_unique : ∀ {e a b}, admits e a → admits e b → a = b

namespace Exterior

variable (D : Exterior E)

/-- A state stores the physical four-child L² field and the complete unchanged exterior. -/
abbrev State (E : Type*) := Field × E

def Old (f : ℝ) (t : State E) : Prop := ∃ b : Faces, D.admits t.2 b ∧
  b.parent.Admitted (b.data f) ∧ t.1 = fluxField b.parent.restrict

def Fresh (f : ℝ) (t : State E) : Prop := ∃ b : Faces, D.admits t.2 b ∧
  DiscreteFeasible (b.data f) t.1

def Frozen (f : ℝ) (tH t : State E) : Prop := D.Fresh f t ∧ t.2 = tH.2

/-- Freezing the exterior field also freezes its full inherited interface trace. -/
theorem frozen_trace {f : ℝ} {tH t : State E} {b : Faces} (h : D.Frozen f tH t)
    (hb : D.admits tH.2 b) : DiscreteFeasible (b.data f) t.1 := by
  obtain ⟨b', hb', hlocal⟩ := h.1
  have he : D.admits tH.2 b' := h.2 ▸ hb'
  rw [D.trace_unique he hb] at hlocal
  exact hlocal

/-- For ordinary composition from a square of side h, the unit-patch factor is h²/κ.
The exterior norm already uses its physical measure and weight. -/
def errorSq (weight : ℝ) (q t : State E) : ℝ :=
  weight * ‖q.1-t.1‖^2 + ‖q.2-t.2‖^2

def Best (A : State E → Prop) (weight : ℝ) (q t : State E) : Prop :=
  A t ∧ ∀ s, A s → errorSq weight q t ≤ errorSq weight q s

theorem old_fresh {f : ℝ} {t : State E} (ht : D.Old f t) : D.Fresh f t := by
  obtain ⟨b,hb,hp,he⟩ := ht
  exact ⟨b,hb,b.parent.restrict,b.parent.restriction_admits hp,he⟩

private theorem field_avg (a b : Faces) :
    fluxField (a.average b).parent.restrict = avg (fluxField a.parent.restrict) (fluxField b.parent.restrict) := by
  have h : (a.average b).parent.restrict = avg a.parent.restrict b.parent.restrict := by
    funext k
    fin_cases k <;> norm_num [Faces.average, Faces.parent, avg, ParentRT0.restrict, TargetGap.lo,
      Pi.smul_apply, smul_eq_mul] <;> ring
  simp only [h, avg, ← synthesis_fluxBasis]
  change (Fintype.linearCombination ℝ fluxBasis) (_ • (_ + _)) = _
  rw [map_smul, map_add]
  rfl

private theorem old_avg {f : ℝ} {t s : State E} (ht : D.Old f t) (hs : D.Old f s) :
    D.Old f (avg t.1 s.1, avg t.2 s.2) := by
  obtain ⟨a,ha,pa,et⟩ := ht
  obtain ⟨b,hb,pb,es⟩ := hs
  refine ⟨a.average b,D.midpoint ha hb,?_,?_⟩
  · have h1 := pa.source (0,0)
    have h2 := pb.source (0,0)
    constructor
    · intro c
      dsimp [Faces.data, Faces.parent, Faces.average, avg, smul_eq_mul] at h1 h2 ⊢
      linarith only [h1,h2]
    · intro j; rfl
    · intro j; dsimp [Faces.data, Faces.parent]; ring
    · intro i; rfl
    · intro i; dsimp [Faces.data, Faces.parent]; ring
  · rw [field_avg, et, es]

private theorem avg_error {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (q x y : X) :
    4 * ‖q-avg x y‖^2 + ‖x-y‖^2 = 2 * (‖q-x‖^2 + ‖q-y‖^2) := by
  have e : q - avg x y = avg (q-x) (q-y) := by unfold avg; module
  have h := parallelogram_law_with_norm ℝ (q-x) (q-y)
  rw [sub_sub_sub_cancel_left, norm_sub_rev y x] at h
  rw [e, avg, norm_smul]
  norm_num
  linarith only [h]

theorem best_old_unique {f w : ℝ} (hw : 0 < w) {q t s : State E}
    (ht : Best (D.Old f) w q t) (hs : Best (D.Old f) w q s) : t = s := by
  have both := D.old_avg ht.1 hs.1
  have h1 := ht.2 _ both
  have h2 := hs.2 _ both
  dsimp [errorSq] at h1 h2
  have hp := congrArg (w * ·) (avg_error q.1 t.1 s.1)
  have he := avg_error q.2 t.2 s.2
  have hz : w * ‖t.1-s.1‖^2 + ‖t.2-s.2‖^2 ≤ 0 := by
    linarith only [h1,h2,hp,he]
  have hn := mul_nonneg hw.le (sq_nonneg ‖t.1-s.1‖)
  have eq1 : ‖t.1-s.1‖ = 0 := by
    have hx : w * ‖t.1-s.1‖^2 = 0 := by linarith only [hz,hn,sq_nonneg ‖t.2-s.2‖]
    exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp ((mul_eq_zero.mp hx).resolve_left hw.ne')
  have eq2 : ‖t.2-s.2‖ = 0 := by nlinarith only [hz,hn,sq_nonneg ‖t.2-s.2‖]
  exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp eq1)) (sub_eq_zero.mp (norm_eq_zero.mp eq2))

/-- A fresh candidate is coarsened without changing its exterior. The local equality
is the physical RT₀ Pythagorean identity, including its exact patch weight. -/
theorem coarsen {f w : ℝ} {q t : State E} {v : Scalar} (hq : HasH1Gradient v q.1)
    (ht : D.Fresh f t) : ∃ s, D.Old f s ∧ s.2 = t.2 ∧
    errorSq w q t = errorSq w q s + w * ‖s.1-t.1‖^2 := by
  obtain ⟨b,hb,u,hu,he⟩ := ht
  refine ⟨(fluxField b.parent.restrict,t.2),⟨b,hb,coarsen_admits hu,rfl⟩,rfl,?_⟩
  dsimp [errorSq]
  rw [he, patch_pythagoras hu (h1_gradient_mem hq)]
  ring

/-- The supplied old optimum attains the fresh and frozen minima at the same target.
Every fresh trial has an old competitor with at most its squared error. -/
theorem equal_size_control {f w : ℝ} (hw : 0 < w) {q tH : State E} {v : Scalar}
    (hq : HasH1Gradient v q.1) (hH : Best (D.Old f) w q tH) :
    Best (D.Fresh f) w q tH ∧ Best (D.Frozen f tH) w q tH := by
  have fresh : Best (D.Fresh f) w q tH := by
    refine ⟨D.old_fresh hH.1, ?_⟩
    intro t ht
    obtain ⟨s, hs, _, py⟩ := D.coarsen (w := w) hq ht
    rw [py]
    exact (hH.2 s hs).trans (le_add_of_nonneg_right (mul_nonneg hw.le (sq_nonneg _)))
  exact ⟨fresh, ⟨⟨fresh.1, rfl⟩, fun t ht => fresh.2 t ht.1⟩⟩

/-- Any fresh optimizer coincides with the supplied old optimizer. -/
theorem equal_size_unique {f w : ℝ} (hw : 0 < w) {q tH tG : State E} {v : Scalar}
    (hq : HasH1Gradient v q.1) (hH : Best (D.Old f) w q tH)
    (hG : Best (D.Fresh f) w q tG) : tH = tG := by
  obtain ⟨s,hs,he,py⟩ := D.coarsen (w := w) hq hG.1
  have hGs := hG.2 s (D.old_fresh hs)
  have gap : w * ‖s.1-tG.1‖^2 = 0 := by
    linarith only [py,hGs,mul_nonneg hw.le (sq_nonneg ‖s.1-tG.1‖)]
  have hloc := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ((mul_eq_zero.mp gap).resolve_left hw.ne')
  have hsg : s = tG := Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp hloc)) he
  have hgOld : D.Old f tG := hsg ▸ hs
  exact D.best_old_unique hw hH ⟨hgOld,fun t h => hG.2 t (D.old_fresh h)⟩

end Exterior
end
end Navier.HangingFaceFlux.RepairContract.OldOptimum
