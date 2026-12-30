import Max.Hypotheses.PolyMax.Bidegree.Deformation
import Max.Hypotheses.PolyMax.Bidegree.Smooth
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A two-block Bézout bound for simple real zeros

A product of affine forms gives a comparison system with an explicit
reduction budget. Move toward it along a single line of systems. Each
simple real root persists, so the coefficient bound for this line also
bounds any finite family of simple roots of the original system.
-/

namespace Max.Hypotheses.PolyMax.Bidegree

open Set Filter
open scoped Pointwise

set_option autoImplicit false
noncomputable section

variable {α β ι : Type}

open Topology

variable [Fintype α] [Fintype β] [Fintype ι] {F : Point α β → ι → ℝ}

private theorem persist (smoothF : ContDiff ℝ 1 F) (M : ι → Row α β)
    {x : Point α β} (root : F x = 0) (reg : Function.Bijective (fderiv ℝ F x)) :
    ∃ g : ℝ → Point α β, g 0 = x ∧ ContinuousAt g 0 ∧
      ∀ᶠ t in 𝓝 0, ∀ i, F (g t) i + t * (M i).f (g t) = 0 := by
  let G (t : ℝ) (y : Point α β) : ι → ℝ := F y + t • fun i => (M i).f y
  have hm : ContDiff ℝ 1 (fun y => fun i => (M i).f y) :=
    contDiff_pi.mpr fun i => smooth (M i).mem
  have hf : ContDiffAt ℝ 1 (Function.uncurry G) (0,x) :=
    ((smoothF.comp contDiff_snd).add (contDiff_fst.smul (hm.comp contDiff_snd))).contDiffAt
  have base : G 0 = F := by ext; simp [G]
  have hd : fderiv ℝ (Function.uncurry G) (0,x) ∘L
      ContinuousLinearMap.inr ℝ ℝ (Point α β) = fderiv ℝ F x := by
    rw [← base]
    have hi := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).prodMk (hasFDerivAt_id x)
    exact ((hf.differentiableAt one_ne_zero).hasFDerivAt.comp x hi).fderiv.symm
  have inv : (fderiv ℝ (Function.uncurry G) (0,x) ∘L
      ContinuousLinearMap.inr ℝ ℝ (Point α β)).IsInvertible := by
    rw [hd]
    exact ⟨(LinearEquiv.ofBijective (fderiv ℝ F x).toLinearMap reg).toContinuousLinearEquiv,rfl⟩
  refine ⟨_,hf.implicitFunction_apply_self one_ne_zero inv,
    (hf.contDiffAt_implicitFunction one_ne_zero inv).continuousAt,?_⟩
  filter_upwards [hf.eventually_apply_implicitFunction one_ne_zero inv] with t ht i
  exact congrFun (ht.trans (show G 0 x = 0 by rw [base,root])) i

/-- A single interpolating basis remains independent at nearby samples. -/
theorem Interpolates.eventually {J : Type*} [Fintype J] {z : ℝ → J → Point α β} {d : Degree}
    (h : Interpolates (z 0) d) (cont : ∀ i, ContinuousAt (fun t => z t i) 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Interpolates (z t) d := by
  cases isEmpty_or_nonempty J with
  | inl _ => exact Eventually.of_forall fun _ _ => ⟨0,Subsingleton.elim _ _⟩
  | inr _ =>
    choose f hf using fun i => h (Pi.basisFun ℝ J i)
    let B (t : ℝ) (i : J) := eval (z t) (f i).val
    have hc : ContinuousAt B 0 :=
      continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
        (smooth (f i).property).continuous.continuousAt.comp (cont j)
    have base : B 0 = Pi.basisFun ℝ J := funext hf
    have lin : LinearIndependent ℝ (B 0) := by
      rw [base]
      exact (Pi.basisFun ℝ J).linearIndependent
    filter_upwards [hc.eventually lin.eventually] with t ht
    rw [Interpolates,← LinearMap.range_eq_top,eq_top_iff,
      ← ht.span_eq_top_of_card_eq_finrank (Module.finrank_pi _).symm,Submodule.span_le]
    exact range_subset_iff.mpr fun i => ⟨f i,rfl⟩

/-- Transfer one reduction budget through a perturbation of simple roots. -/
theorem bound_at {J : Type*} [Fintype J] {x : J → Point α β} {d : Degree} {k : ℕ}
    {M : ι → Row α β} (red : ReducesAt (range M) d k)
    (deg : ∀ i, (fun z => F z i) ∈ level α β (M i).d)
    (interp : Interpolates x d)
    (roots : ∀ j, F (x j) = 0)
    (simple : ∀ j, Function.Bijective (fderiv ℝ F (x j))) :
    Fintype.card J ≤ k := by
  have hF : ContDiff ℝ 1 F := contDiff_pi.mpr fun i => smooth (deg i)
  choose g base cont hz using fun j => persist hF M (roots j) (simple j)
  have h : Interpolates (fun j => g j 0) d := by simpa only [base] using interp
  exact count_branches_at (F := F) (z := fun r j => g j r) red deg
    (h.eventually cont) (eventually_all.mpr hz)

/-- The coefficient of X^|α| in the product of (a X + b) for row
bidegrees (a,b). Other zeros may be singular or nonisolated. -/
theorem bound {J : Type*} [Fintype J] {x : J → Point α β} (d : ι → Degree)
    (size : Fintype.card ι = Fintype.card α + Fintype.card β)
    (deg : ∀ i, (fun z => F z i) ∈ level α β (d i))
    (inj : Function.Injective x)
    (roots : ∀ j, F (x j) = 0)
    (simple : ∀ j, Function.Bijective (fderiv ℝ F (x j))) :
    Fintype.card J ≤ budget d (Fintype.card α) := by
  let t (i : ι) : ℝ := ((Fintype.equivFin ι i).val : ℝ)
  have ht : Function.Injective t := fun _ _ he =>
    (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective (R := ℝ) he))
  obtain ⟨m,red⟩ := model_reduces (α := α) (β := β) ht d size
  let r := m + Fintype.card J
  have le : Fintype.card J ≤ r := Nat.le_add_left _ _
  exact bound_at (d := (r,r)) (M := fun i => model (t i) (d i))
    (red (r,r) (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    (fun i => by rw [model_d]; exact deg i)
    (interpolates_of_injective inj ⟨le,le⟩) roots simple

end
end Max.Hypotheses.PolyMax.Bidegree
