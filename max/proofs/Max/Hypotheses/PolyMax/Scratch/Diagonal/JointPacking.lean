import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointParallel
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatch

/-! # Separation inside the selected columns

Conflicts between distinct columns have already been excluded.
The remaining price is linear in the number of bias directions,
and it is paid once on the chosen anchored group.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPacking

open Electrostatics RaySurface JointScreen JointRows JointPicking JointAvoid RaySignedPlan
open Set MeasureTheory JointColumns JointParallel SignSpread

set_option autoImplicit false
noncomputable section

open scoped ENNReal Classical

variable {κ ι : Type} {n l b L : ℕ} [NeZero n] {C D : ℝ}
  {p : Fin n → Space} {q : Fin n → ℝ} {π : κ → ι → Plan n l}
  {I : Finset κ} {T U V : Finset Space} {W : Set Space} {Y : κ → Set Plane}
  {a : κ → Plane} {g : κ → Space → Space}

def Distinct (p : Fin n → Space) (g : κ → Space → Space)
    (I : Finset κ) (T : Finset Space) :=
  ∀ x ∈ T, ∀ y ∈ T, clash p g I x y → x = y

theorem pack (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Bundle p q π L b D W Y I U a g) (live : I.Nonempty)
    (sub : T ⊆ U) {x : Space} (hx : x ∈ T) :
    ∃ V ⊆ T, x ∈ V ∧ T.card ≤ V.card * JointParallel.cost n I.card ∧ Distinct p g I V := by
  let block (x : Space) := T.filter (clash p g I x)
  obtain ⟨j,hj⟩ := live
  have self (y) (hy : y ∈ T) : y ∈ block y :=
    Finset.mem_filter.mpr ⟨hy,j,hj,0,0,1,one_ne_zero,(one_smul ℝ _).symm⟩
  have sym (y) (hy : y ∈ T) (z) (_ : z ∈ T) (e : z ∈ block y) : y ∈ block z :=
    Finset.mem_filter.mpr ⟨hy,JointParallel.sym (Finset.mem_filter.mp e).2⟩
  obtain ⟨V,inc,keep,size,sep⟩ := ArcPacking.pack hx block self sym
    (fun y _ => degree hp hq (h.restrict sub) y)
  exact ⟨V,inc,keep,size,fun y hy z hz e => sep y hy z hz
    (Finset.mem_filter.mpr ⟨inc hz,e⟩)⟩

omit [NeZero n] in
theorem separate (h : Distinct p g I U) {j : κ} (hj : j ∈ I) {x y : Space}
    (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y)
    (i r : Fin n) (t : ℝ) (nz : t ≠ 0) :
    g j y - p r ≠ t • (g j x - p i) :=
  fun e => ne (h x hx y hy ⟨j,hj,i,r,t,nz,e⟩)

theorem injective (h : Distinct p g I U) {j : κ} (hj : j ∈ I) :
    InjOn (g j) U := by
  intro x hx y hy eq
  exact h x hx y hy ⟨j,hj,0,0,1,one_ne_zero,by rw [eq,one_smul]⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPacking
