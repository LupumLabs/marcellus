import Max.Hypotheses.PolyMax.Balance.Lattice.Global.Rank

/-! # Simultaneous regularity on both meridians and the axis

The two normal coefficients must not vanish at any axial root. Apply
the square-system theorem to the axial force and one coefficient,
with a redundant variable. The derivative in that variable is zero
so a regular value excludes all such roots.
-/

namespace Max.Hypotheses.PolyMax.Balance.Lattice.Family

open Electrostatics MeasureTheory Filter Topology

set_option autoImplicit false
noncomputable section

def vertical (y : ℝ) : Space := y • (!₂[0,1,0] : Space)

def radial (b : Bool) : Space := if b then !₂[1,0,0] else !₂[0,0,1]

def embed (b : Bool) (z : ℝ × ℝ) : Space := z.1 • radial b + vertical z.2

def coord (b : Bool) : Fin 3 := if b then 0 else 2

variable {m : ℕ} (D : Family m)

def Regular (b : Bool) (g : ℝ × ℝ → Space) (t : ℝ × ℝ) : Prop :=
  ∀ z, D.Away (g z) → D.equations b t (g z) = 0 →
    Function.Injective (fderiv ℝ (fun w => D.equations b t (g w)) z)

private theorem ae_slice (b : Bool) (g : ℝ × ℝ → Space) (cg : ContDiff ℝ 1 g) :
    ∀ᵐ t ∂Measure.addHaar, D.Regular b g t := by
  let F (z : (ℝ × ℝ) × ℝ × ℝ) := D.equations b z.1 (g z.2)
  let U := {z : (ℝ × ℝ) × ℝ × ℝ | D.Away (g z.2)}
  have smooth : ∀ z ∈ U, ContDiffAt ℝ 1 F z := fun z hz =>
    (D.smooth hz b z.1).comp z (f := fun w => (w.1,g w.2)) (by fun_prop)
  have rank : ∀ z ∈ U, F z = 0 →
      Function.Surjective (fderiv ℝ (fun t => F (t,z.2)) z.1) :=
    fun z hz _ => D.param_rank hz b z.1
  filter_upwards [Parametric.ae_regular Measure.addHaar smooth rank] with t h z hz hit
  exact (h z hz hit).1

def Axial (t : ℝ × ℝ) : Prop :=
  ∀ y, D.Away (vertical y) → D.Y t (vertical y) = 0 →
    Function.Injective (fderiv ℝ (fun w => D.Y t (vertical w)) y)

private theorem ae_axial : ∀ᵐ t ∂Measure.addHaar, D.Axial t := by
  let F (z : (ℝ × ℝ) × ℝ) := D.Y z.1 (vertical z.2)
  let U := {z : (ℝ × ℝ) × ℝ | D.Away (vertical z.2)}
  have smooth : ∀ z ∈ U, ContDiffAt ℝ 1 F z := fun z hz =>
    ((D.smooth hz false z.1).comp z (f := fun w => (w.1,vertical w.2))
      (by unfold vertical; fun_prop)).fst
  have rank : ∀ z ∈ U, F z = 0 →
      Function.Surjective (fderiv ℝ (fun t => F (t,z.2)) z.1) :=
    fun z hz _ => D.axial_rank hz z.1
  filter_upwards [Parametric.ae_regular Measure.addHaar smooth rank] with t h y hy hit
  exact (h y hy hit).1

theorem spatial {x : Space} (h : D.Away x) (b : Bool) (t : ℝ × ℝ) :
    DifferentiableAt ℝ (D.equations b t) x :=
  ((D.smooth h b t).differentiableAt one_ne_zero).comp x (f := fun y => (t,y)) (by fun_prop)

private theorem ae_normal (b : Bool) :
    ∀ᵐ t ∂Measure.addHaar, ∀ y, D.Away (vertical y) → D.Y t (vertical y) = 0 →
      D.N b t (vertical y) ≠ 0 := by
  let g (z : ℝ × ℝ) := vertical z.2
  have cg : ContDiff ℝ 1 g := by unfold g vertical; fun_prop
  filter_upwards [D.ae_slice b g cg] with t h y hy hit zero
  let z : ℝ × ℝ := (0,y)
  let v : ℝ × ℝ := (1,0)
  let f := fun w => D.equations b t (g w)
  have inj : Function.Injective (fderiv ℝ f z) := h z hy (Prod.ext hit zero)
  have diff : DifferentiableAt ℝ f z := (D.spatial hy b t).comp z
    (f := g) (cg.differentiable one_ne_zero z)
  have d := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  rw [one_smul] at d
  have a : HasFDerivAt f (fderiv ℝ f z) (z + (0:ℝ) • v) := by
    simpa using diff.hasFDerivAt
  have eq : HasDerivAt (fun t : ℝ => f (z + t • v)) 0 0 := by
    refine (hasDerivAt_const 0 (f z)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    simp [f,z,v,g]
  have e := a.comp_hasDerivAt 0 d
  have vv : v = 0 := inj (e.unique eq |>.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst vv)

structure Generic (t : ℝ × ℝ) : Prop where
  slice : ∀ b, D.Regular b (embed b) t
  axis : D.Axial t
  normal : ∀ b y, D.Away (vertical y) → D.Y t (vertical y) = 0 →
    D.N b t (vertical y) ≠ 0

theorem ae_generic : ∀ᵐ t ∂Measure.addHaar, D.Generic t := by
  have slice : ∀ᵐ t ∂Measure.addHaar, ∀ b, D.Regular b (embed b) t :=
    eventually_all.mpr fun b => D.ae_slice b (embed b) (by unfold embed vertical; fun_prop)
  filter_upwards [slice,D.ae_axial,eventually_all.mpr D.ae_normal] with t a b c
  exact ⟨a,b,c⟩

end
end Max.Hypotheses.PolyMax.Balance.Lattice.Family
