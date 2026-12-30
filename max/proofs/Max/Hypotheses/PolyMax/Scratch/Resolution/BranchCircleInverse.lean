import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleRigidity
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspSmooth

/-! # A joint analytic chart for perturbations of all sources

Site positions and strengths are unchanged in the first block.
The second block uses the transverse inverse at the reference
equilibrium. The joint chart is regular even if the axial field
equation is identically zero along its central curve.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleInverse

open Electrostatics BranchChartMap BranchChartLine BranchCuspSmooth
open scoped RealInnerProductSpace ContDiff

set_option autoImplicit false
noncomputable section

abbrev Data (n : ℕ) := (Fin n → Space) × (Fin n → ℝ)
abbrev Joint (n : ℕ) := Data n × Space

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space}

theorem smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → Data n} {z : E → Space} {b : E}
    (ca : ContDiffAt ℝ ω a b) (cz : ContDiffAt ℝ ω z b)
    (off : ∀ j, z b ≠ (a b).1 j) :
    ContDiffAt ℝ ω (fun u => field (a u).1 (a u).2 (z u)) b := by
  apply ContDiffAt.sum
  intro j _
  have ps := (contDiff_apply ℝ Space j).contDiffAt.comp b ca.fst
  have qs := (contDiff_apply ℝ ℝ j).contDiffAt.comp b ca.snd
  exact (qs.div ((cz.dist ℝ ps (off j)).pow 3)
    (pow_ne_zero _ (dist_ne_zero.mpr (off j)))).smul (cz.sub ps)

variable {L M : ℕ} [NeZero n] (C : Param p q x e L M)

def forward (z : Joint n) : Joint n := (z.1,coord z.1.1 z.1.2 x e C.B z.2)

theorem center : forward C ((p,q),x) = ((p,q),0) := by
  rw [forward,BranchChartMap.zero C.root]

theorem analytic : ContDiffAt ℝ ω (forward C) ((p,q),x) := by
  have f : ContDiffAt ℝ ω (fun a : Joint n => field a.1.1 a.1.2 a.2) ((p,q),x) :=
    smooth contDiffAt_fst contDiffAt_snd C.root.1
  have g : ContDiffAt ℝ ω (fun a : Joint n => a.2-x) ((p,q),x) :=
    contDiffAt_snd.sub contDiffAt_const
  exact contDiffAt_fst.prodMk (((BranchChartPlane.along e).contDiff.contDiffAt.comp _ g).add
    (C.B.contDiff.contDiffAt.comp _ f))

def D := fderiv ℝ (forward C) ((p,q),x)

theorem joint (a : Data n) (v : Space) : (D C (a,v)).1 = a := by
  have h := (analytic C).differentiableAt (by simp)
  have g := (h.hasFDerivAt.fst).unique
    (hasFDerivAt_fst (𝕜 := ℝ) (E := Data n) (F := Space))
  exact DFunLike.congr_fun g (a,v)

theorem vertical (v : Space) : (D C (0,v)).2 = v := by
  have h := (analytic C).differentiableAt (by simp)
  have g : HasFDerivAt (fun y => ((p,q),y))
      (ContinuousLinearMap.inr ℝ (Data n) Space) x :=
    (hasFDerivAt_const (p,q) x (𝕜 := ℝ)).prodMk (hasFDerivAt_id x)
  have f := linear_at C C.root.1
  rw [C.coe] at f
  have eq := DFunLike.congr_fun ((h.hasFDerivAt.snd.comp x g).unique f) v
  have d := difference C x v
  rw [sub_self,map_zero] at d
  exact eq.trans (sub_eq_zero.mp d).symm

structure Chart where
  P : OpenPartialHomeomorph (Joint n) (Joint n)
  coe : (P : Joint n → Joint n) = forward C
  src : ((p,q),x) ∈ P.source
  inv : ContDiffAt ℝ ω P.symm ((p,q),0)

theorem exists_chart : Nonempty (Chart C) := by
  have ker : (D C).toLinearMap.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨a,v⟩ h
    change D C (a,v) = 0 at h
    have zero := joint C a v
    rw [h] at zero
    change 0 = a at zero
    subst a
    have eq := vertical C v
    rw [h] at eq
    exact Prod.ext rfl eq.symm
  let A := ContinuousLinearEquiv.ofBijective (D C) ker (LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker)))
  have h := analytic C
  have d : HasFDerivAt (forward C) (A : Joint n →L[ℝ] Joint n) ((p,q),x) :=
    (h.differentiableAt (by simp)).hasFDerivAt
  have nz : (ω : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨⟨h.toOpenPartialHomeomorph _ d nz,rfl,h.mem_toOpenPartialHomeomorph_source d nz,?_⟩⟩
  rw [← center C]
  exact h.to_localInverse d nz

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleInverse
