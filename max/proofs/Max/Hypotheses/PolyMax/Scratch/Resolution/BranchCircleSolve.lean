import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleInverse

/-! # A local selector with parameters and varying targets

Both the adjustment of one charge and the construction of an arc
through the adjusted equilibrium use this inverse. The derivative
test involves only directional derivatives in the unknown variable.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSolve

open Filter Topology
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {a : A} {b : B} {F : A → B → B}

def Trivial (F : A → B → B) (a : A) (b : B) :=
  ∀ w, HasDerivAt (fun t : ℝ => F a (b+t • w)) 0 0 → w = 0

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
theorem kernel (sm : ContDiffAt ℝ 1 (Function.uncurry F) (a,b))
    (ker : Trivial F a b) :
    Function.Injective (fderiv ℝ (fun z : A × B => (z.1,F z.1 z.2)) (a,b)) := by
  let f := fun z : A × B => (z.1,F z.1 z.2)
  have d := (contDiffAt_fst.prodMk sm).differentiableAt (by simp)
  change DifferentiableAt ℝ f (a,b) at d
  change Function.Injective (fderiv ℝ f (a,b))
  rw [← ContinuousLinearMap.coe_coe,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨u,v⟩ h
  change fderiv ℝ f (a,b) (u,v) = 0 at h
  have fst := DFunLike.congr_fun
    (d.hasFDerivAt.fst.unique (hasFDerivAt_fst (𝕜 := ℝ) (E := A) (F := B))) (u,v)
  change (fderiv ℝ f (a,b) (u,v)).1 = u at fst
  rw [h] at fst
  change 0 = u at fst
  subst u
  refine Prod.ext rfl (ker v ?_)
  have line : HasDerivAt (fun t : ℝ => (a,b+t • v)) (0,v) 0 := by
    simpa only [one_smul] using! (hasDerivAt_const (0:ℝ) a).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add b)
  have g := d.hasFDerivAt.snd.comp_hasDerivAt_of_eq (0:ℝ) line
    (by simp)
  exact g.congr_deriv (congrArg Prod.snd h)

theorem selector (sm : ContDiffAt ℝ 1 (Function.uncurry F) (a,b))
    (ker : Trivial F a b) (zero : F a b = 0) :
    ∃ g : A × B → B, g (a,0) = b ∧ ContinuousAt g (a,0) ∧
      ∀ᶠ z in 𝓝 (a,(0:B)), F z.1 (g z) = z.2 := by
  let f := fun z : A × B => (z.1,F z.1 z.2)
  have c : ContDiffAt ℝ 1 f (a,b) := contDiffAt_fst.prodMk sm
  have inj := kernel sm ker
  let D := ContinuousLinearEquiv.ofBijective (fderiv ℝ f (a,b)) (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj))
  have d : HasFDerivAt f (D : A × B →L[ℝ] A × B) (a,b) :=
    (c.differentiableAt one_ne_zero).hasFDerivAt
  let P := c.toOpenPartialHomeomorph _ d one_ne_zero
  have src : (a,b) ∈ P.source := c.mem_toOpenPartialHomeomorph_source d one_ne_zero
  have eq : P (a,b) = (a,0) := Prod.ext rfl zero
  have tgt : (a,(0:B)) ∈ P.target := eq ▸ P.map_source src
  refine ⟨fun z => (P.symm z).2,by simp only [← eq,P.left_inv src],(P.symm.continuousAt tgt).snd,?_⟩
  filter_upwards [P.open_target.mem_nhds tgt] with z hz
  have h := P.right_inv hz
  change ((P.symm z).1,F (P.symm z).1 (P.symm z).2) = z at h
  have left := congrArg Prod.fst h
  have right := congrArg Prod.snd h
  change (P.symm z).1 = z.1 at left
  change F (P.symm z).1 (P.symm z).2 = z.2 at right
  rwa [left] at right

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSolve
