import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Generic

/-! # Two independent force and Jacobian variations -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev Signal := Space × Space

def signal (X v w : Space) : Signal := (tidal w X,quad v w X)

variable {n : ℕ} {p : Sites n} {q : Fin n → ℝ} {x v : Space}

private theorem full {a : Space} (span : affineSpan ℝ (Set.range p) = ⊤)
    {d : ℝ} (ha : ∀ i, ⟪x-p i,a⟫ = d) : a = 0 := by
  have incl : vectorSpan ℝ (Set.range p) ≤ LinearMap.ker (innerSL ℝ a).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    apply LinearMap.mem_ker.mpr
    change ⟪a,p i - p j⟫ = 0
    rw [real_inner_comm,show p i - p j = (x-p j) - (x-p i) by abel,inner_sub_left,ha,ha,sub_self]
  rw [← direction_affineSpan,span,AffineSubspace.direction_top] at incl
  exact inner_self_eq_zero.mp (LinearMap.mem_ker.mp
    (incl (show a ∈ (⊤ : Submodule ℝ Space) from Submodule.mem_top)))

theorem euler {X : Space} (hx : X ≠ 0) (v w : Space) :
    ⟪X,(signal X v w).2⟫ = -3 * ⟪(signal X v w).1,v⟫ := by
  change ⟪X,quad v w X⟫ = -3 * ⟪action X w,v⟫
  have sym := ((tidal_source v).balanced hx).symm X w
  change ⟪quad v X X,w⟫ = ⟪X,quad v w X⟫ at sym
  rw [← sym,quad_radial hx,real_inner_smul_left,tidal,action_symm,real_inner_comm v _]

/-- If any nonzero pole velocities all gave proportional pairs, Euler's
identity would place the sites in a plane, first with normal the common
Jacobian response and then with normal the distinguished unit vector. -/
theorem not_proportional (span : affineSpan ℝ (Set.range p) = ⊤)
    (away : ∀ i, x ≠ p i) (hq : ∀ i, q i ≠ 0) (hv : v ≠ 0)
    {w : Sites n} (ne : ∀ i, w i ≠ 0) (u : Signal) (c : Fin n → ℝ)
    (all : ∀ i, q i • signal (x-p i) v (w i) = c i • u) : False := by
  have hx (i) := sub_ne_zero.mpr (away i)
  have nz (i) : c i ≠ 0 := by
    intro h
    have first := congrArg Prod.fst (all i)
    rw [h,zero_smul] at first
    exact smul_ne_zero (hq i) (action_ne (hx i) (ne i)) first
  have proj (i) : ⟪x-p i,u.2⟫ = -3 * ⟪u.1,v⟫ := by
    apply mul_left_cancel₀ (nz i)
    have eq := congrArg (fun r : Signal => ⟪x-p i,r.2⟫ + 3 * ⟪r.1,v⟫) (all i)
    simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,real_inner_smul_left,euler (hx i)] at eq
    linarith only [eq]
  have hz := full span proj
  apply hv
  refine full (x := x) span (d := 0) fun i => ?_
  have second : q i • quad v (w i) (x-p i) = c i • u.2 := congrArg Prod.snd (all i)
  rw [hz,smul_zero] at second
  exact (quad_ker (hx i) (ne i) ((smul_eq_zero.mp second).resolve_left (hq i))).1

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five
