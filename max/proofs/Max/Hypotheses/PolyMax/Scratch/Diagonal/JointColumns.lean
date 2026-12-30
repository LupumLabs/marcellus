import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPicking

/-! # A family of bias columns indexed by the original starts

Every column records actual endpoints and the same controlled tests.
Across different columns no two site observations are parallel, even
on the same row. Within one column we keep the two-start capacity for
later use. Exact avoidance includes antiparallel observations.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointColumns

open Electrostatics RaySurface JointScreen JointRows JointPicking JointAvoid RaySignedPlan
open Set MeasureTheory

set_option autoImplicit false
noncomputable section

open scoped ENNReal Classical

variable {κ ι : Type} {n l b L : ℕ} [NeZero n] {C D : ℝ}
  {p : Fin n → Space} {q : Fin n → ℝ} {π : κ → ι → Plan n l}
  {I : Finset κ} {T U V : Finset Space} {W : Set Space} {Y : κ → Set Plane}
  {a : κ → Plane} {g : κ → Space → Space}

def Apart (p : Fin n → Space) (U : Finset Space) (f h : Space → Space) :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ i j, ∀ t : ℝ, t ≠ 0 → f x - p i ≠ t • (h y - p j)

omit [NeZero n] in
theorem flip {f h : Space → Space} (e : Apart p U f h) : Apart p U h f := by
  intro x hx y hy i j t nz eq
  exact e y hy x hx j i t⁻¹ (inv_ne_zero nz) (by rw [eq,inv_smul_smul₀ nz])

structure Bundle (p : Fin n → Space) (q : Fin n → ℝ) (π : κ → ι → Plan n l)
    (L b : ℕ) (D : ℝ) (W : Set Space) (Y : κ → Set Plane) (I : Finset κ)
    (U : Finset Space) (a : κ → Plane) (g : κ → Space → Space) : Prop where
  located : ∀ j ∈ I, a j ∈ Y j
  fresh : ∀ j ∈ I, Fresh p q (a j) W
  runs : ∀ j ∈ I, Column p q (π j) L b D (a j) U (g j)
  different : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → a j ≠ a k ∧ Apart p U (g j) (g k)

theorem Bundle.restrict (h : Bundle p q π L b D W Y I U a g) (sub : V ⊆ U) :
    Bundle p q π L b D W Y I V a g := by
  refine ⟨h.located,h.fresh,fun j hj => keep (h.runs j hj) sub,?_⟩
  intro j hj k hk ne
  obtain ⟨ne,sep⟩ := h.different j hj k hk ne
  exact ⟨ne,fun x hx y hy => sep x (sub hx) y (sub hy)⟩

theorem Bundle.insert (h : Bundle p q π L b D W Y I U a g)
    {j : κ} {f : Space → Space} (new : j ∉ I) {c : Plane} (place : c ∈ Y j)
    (fresh : Fresh p q c W) (col : Column p q (π j) L b D c U f)
    (diff : ∀ k ∈ I, c ≠ a k ∧ Apart p U f (g k)) :
    Bundle p q π L b D W Y (insert j I) U (Function.update a j c) (Function.update g j f) := by
  have ne (k) (hk : k ∈ I) : k ≠ j := fun eq => new (eq ▸ hk)
  constructor
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl|old
    · simpa using place
    simpa only [Function.update_of_ne (ne k old)] using h.located k old
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl|old
    · simpa using fresh
    simpa only [Function.update_of_ne (ne k old)] using h.fresh k old
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl|old
    · simpa using col
    simpa only [Function.update_of_ne (ne k old)] using h.runs k old
  intro u hu v hv uv
  rcases Finset.mem_insert.mp hu with rfl|old
  · have prev := (Finset.mem_insert.mp hv).resolve_left (Ne.symm uv)
    simpa only [Function.update_self,Function.update_of_ne (ne v prev)] using diff v prev
  rcases Finset.mem_insert.mp hv with rfl|prev
  · have pair := diff u old
    rw [Function.update_self,Function.update_self,Function.update_of_ne uv,
      Function.update_of_ne uv]
    exact ⟨pair.1.symm,flip pair.2⟩
  simpa only [Function.update_of_ne (ne u old),Function.update_of_ne (ne v prev)]
    using h.different u old v prev uv

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointColumns
