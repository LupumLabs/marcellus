import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayStrata
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Planar charts of a regular scalar level

A local inverse with one prescribed coordinate supplies a linear
projection to two parameters and a smooth section through the level.
The surface patch under study may be any subset of that level.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySurface

open Set Filter Topology
set_option autoImplicit false
noncomputable section

abbrev Plane := ℝ × ℝ

variable {u x : Space} {g : Space → ℝ} {S T : Set Space}

theorem dimensions : Module.finrank ℝ Space = Module.finrank ℝ (ℝ × Plane) := by
  simp [Space,Plane,Module.finrank_prod]

theorem frame (ne : u ≠ 0) : ∃ e : Space ≃L[ℝ] ℝ × Plane, e u = (1,0) := by
  let A := ContinuousLinearEquiv.ofFinrankEq dimensions
  have nz : A u ≠ 0 := fun e => ne (A.injective (e.trans (map_zero A).symm))
  obtain ⟨B,hB⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) nz
    (show ((1:ℝ),(0:Plane)) ≠ 0 by simp)
  exact ⟨A.trans B,hB⟩

theorem coordinates (L : Space →L[ℝ] ℝ) (nz : L u ≠ 0) :
    ∃ P : Space →L[ℝ] Plane, Function.Bijective (L.prod P) := by
  have ne : u ≠ 0 := by rintro rfl; exact nz (map_zero _)
  obtain ⟨e,eq⟩ := frame ne
  let P := (ContinuousLinearMap.snd ℝ ℝ Plane).comp e.toContinuousLinearMap
  have kill (y : Space) (zero : L.prod P y = 0) : y = 0 := by
    have first : L y = 0 := congrArg Prod.fst zero
    have second : (e y).2 = 0 := congrArg Prod.snd zero
    have parallel : y = (e y).1 • u := by
      apply e.injective
      rw [map_smul,eq]
      exact Prod.ext (by simp) (by simp [second])
    have vanish : (e y).1 = 0 := by
      have h := congrArg L parallel
      rw [first,map_smul,smul_eq_mul] at h
      exact (mul_eq_zero.mp h.symm).resolve_right nz
    exact parallel.trans (by rw [vanish,zero_smul])
  have mono : Function.Injective (L.prod P) :=
    fun y z h => sub_eq_zero.mp (kill (y-z) (by rw [map_sub,h,sub_self]))
  exact ⟨P,mono,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (L.prod P).toLinearMap) dimensions).mp mono⟩

/-- An arbitrary patch is represented without multiplicity by its parameter image. -/
structure Patch (S : Set Space) (P : Space →L[ℝ] Plane) (f : Plane → Space) : Prop where
  inverse : ∀ x ∈ S, f (P x) = x
  smooth : ∀ x ∈ S, ContDiffAt ℝ 1 f (P x)

variable {P : Space →L[ℝ] Plane} {f : Plane → Space}

theorem Patch.mono (s : Patch S P f) (sub : T ⊆ S) : Patch T P f :=
  ⟨fun y h => s.inverse y (sub h),fun y h => s.smooth y (sub h)⟩

theorem Patch.injective (s : Patch S P f) : InjOn P S :=
  fun y hy z hz e => (s.inverse y hy).symm.trans ((congrArg f e).trans (s.inverse z hz))

theorem near (smooth : ContDiffAt ℝ 1 g x) (nz : fderiv ℝ g x u ≠ 0)
    (zero : ∀ y ∈ S, g y = 0) :
    ∃ U ∈ 𝓝 x, ∃ P f, Patch (S ∩ U) P f := by
  obtain ⟨P,h⟩ := coordinates _ nz
  let G (y : Space) := (g y,P y)
  let d := ContinuousLinearEquiv.ofBijective ((fderiv ℝ g x).prod P)
    (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2)
  have hg : ContDiffAt ℝ 1 G x := smooth.prodMk P.contDiff.contDiffAt
  have der : HasFDerivAt G (d : Space →L[ℝ] ℝ × Plane) x :=
    (smooth.differentiableAt one_ne_zero).hasFDerivAt.prodMk P.hasFDerivAt
  let E := hg.toOpenPartialHomeomorph G der one_ne_zero
  have base : x ∈ E.source := hg.mem_toOpenPartialHomeomorph_source der one_ne_zero
  have inv : ContDiffAt ℝ 1 E.symm (G x) := hg.to_localInverse der one_ne_zero
  have reg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 E.symm (G y) :=
    hg.continuousAt.eventually (inv.eventually (by simp))
  refine ⟨_,inter_mem (E.open_source.mem_nhds base) reg,P,fun u => E.symm (0,u),?_,?_⟩
  · intro y hy
    have eq : (0,P y) = E y := Prod.ext (zero y hy.1).symm rfl
    rw [eq,E.left_inv hy.2.1]
  intro y hy
  have ct : ContDiffAt ℝ 1 E.symm (0,P y) := by
    rw [← zero y hy.1]
    exact hy.2.2
  exact ct.comp (P y) (f := fun u : Plane => (0,u)) (contDiffAt_const.prodMk contDiffAt_id)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySurface
