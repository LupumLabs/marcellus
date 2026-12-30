import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAtlas

/-! # Directions and transversality in one hemisphere

Write the direction as (1,u,v), with field magnitude in the first
coordinate kept positive. A nonsingular angular derivative on any smooth
parametrization of critical positions implies the rank-one augmentation
condition used for the two-start capacity bound.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAngle

open Electrostatics RaySurface RayAtlas RayTransverse Set Filter Topology
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {a : Plane}
  {f : Plane → Space}

def lift : Plane →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => !₂[0,a.1,a.2]
      map_add' := by intro a b; ext i; fin_cases i <;> simp
      map_smul' := by intro r a; ext i; fin_cases i <;> simp }

def dir (a : Plane) : Space := !₂[1,a.1,a.2]

def angle (y : Space) : Plane := (y 1 / y 0,y 2 / y 0)

def plot (p : Fin n → Space) (q : Fin n → ℝ) (f : Plane → Space) :=
  angle ∘ field p q ∘ f

theorem live (a : Plane) : dir a ≠ 0 := fun h =>
  one_ne_zero (congrArg (fun z : Space => z 0) h)

theorem recover {y : Space} (h : y 0 ≠ 0) : y = y 0 • dir (angle y) := by
  ext j
  fin_cases j <;> simp [dir,angle] <;> field_simp

theorem position :
    RayDirection.Critical p q (dir a) x ↔ x ∈ Domain p q ∧ angle (field p q x) = a := by
  constructor
  · rintro ⟨crit,r,pos,eq⟩
    exact ⟨⟨crit,by simpa [eq,dir] using pos⟩,by simp [eq,angle,dir,pos.ne']⟩
  rintro ⟨h,rfl⟩
  exact ⟨h.1,_,h.2,recover h.2.ne'⟩

theorem smooth (h : f a ∈ Domain p q) (hf : ContDiffAt ℝ 1 f a) :
    ContDiffAt ℝ 1 (plot p q f) a := by
  have F : ContDiffAt ℝ 1 (field p q ∘ f) a :=
    (analyticAt_field h.1.1 q).contDiffAt.comp a hf
  have c (i) := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.contDiffAt.comp a F
  exact ((c 1).div (c 0) h.2.ne').prodMk ((c 2).div (c 0) h.2.ne')

theorem derivative (h : f a ∈ Domain p q) (hf : ContDiffAt ℝ 1 f a) (y : Plane) :
    let J := fderiv ℝ (field p q) (f a)
    let u := J (fderiv ℝ f a y)
    u = field p q (f a) 0 • lift (fderiv ℝ (plot p q f) a y) +
      u 0 • dir (plot p q f a) := by
  have F := ((analyticAt_field h.1.1 q).differentiableAt.hasFDerivAt.comp a
    (hf.differentiableAt one_ne_zero).hasFDerivAt)
  let z (b) := field p q (f b) 0
  have val := (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).hasFDerivAt.comp a F
  have d : HasFDerivAt dir lift (plot p q f a) := by
    have eq : dir = fun b => lift b + !₂[1,0,0] := by
      funext b
      ext i
      fin_cases i <;> simp [lift,dir]
    rw [eq]
    exact lift.hasFDerivAt.add_const _
  have A := (smooth h hf).differentiableAt one_ne_zero
  have localEq : field p q ∘ f =ᶠ[𝓝 a] z • (dir ∘ plot p q f) := by
    filter_upwards [val.continuousAt.eventually_ne h.2.ne'] with b nz
    exact recover nz
  have eq := F.unique ((val.smul (d.comp a A.hasFDerivAt)).congr_of_eventuallyEq localEq)
  exact DFunLike.congr_fun eq y

theorem span (h : f a ∈ Domain p q) (hf : ContDiffAt ℝ 1 f a)
    (onto : Function.Surjective (fderiv ℝ (plot p q f) a)) (w : Space) :
    ∃ v : Space, ∃ r : ℝ, fderiv ℝ (field p q) (f a) v + r • dir (plot p q f a) = w := by
  let d := dir (plot p q f a)
  let t := field p q (f a) 0
  let b : Plane := (w 1-w 0*d 1,w 2-w 0*d 2)
  have eq : lift b + w 0 • d = w := by
    ext j
    fin_cases j <;> simp [b,lift,d,dir]
  obtain ⟨y,hy⟩ := onto (t⁻¹ • b)
  let u := fderiv ℝ (field p q) (f a) (fderiv ℝ f a y)
  have du : u = lift b + u 0 • d := by
    have h' := derivative h hf y
    rw [hy,map_smul,smul_inv_smul₀ h.2.ne'] at h'
    exact h'
  refine ⟨fderiv ℝ f a y,w 0 - u 0,?_⟩
  change u + _ • d = w
  calc
    _ = lift b + u 0 • d + (w 0 - u 0) • d := congrArg (· + (w 0 - u 0) • d) du
    _ = w := by rw [add_assoc,← add_smul,add_sub_cancel,eq]

theorem transverse (h : f a ∈ Domain p q) (hf : ContDiffAt ℝ 1 f a)
    (nz : (fderiv ℝ (plot p q f) a).det ≠ 0) :
    Transverse p q (dir (plot p q f a)) (f a) := by
  let J := fderiv ℝ (field p q) (f a)
  let c := dir (plot p q f a)
  have ker : LinearMap.ker J.toLinearMap ≠ ⊥ := by
    intro zero
    have inj := LinearMap.ker_eq_bot.mp zero
    exact (det_ne_iff_bijective J).mpr ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩ h.1.2
  obtain ⟨k,hk,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ker
  have kill : J k = 0 := hk
  obtain ⟨L,unit⟩ := SeparatingDual.exists_eq_one (R := ℝ) ne
  let B := J + L.smulRight c
  have sur : Function.Surjective B := by
    intro w
    obtain ⟨v,r,eq⟩ := span h hf ((det_ne_iff_bijective _).mp nz).2 w
    refine ⟨v + (r-L v) • k,?_⟩
    simp only [B,add_apply,ContinuousLinearMap.smulRight_apply,map_add,map_smul,kill,
      unit,one_smul,zero_add,add_assoc,← add_smul,add_sub_cancel]
    exact eq
  exact ⟨L,(LinearMap.injective_iff_surjective (f := B.toLinearMap)).mpr sur,sur⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAngle
