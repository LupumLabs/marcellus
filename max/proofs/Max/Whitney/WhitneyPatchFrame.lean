import Max.Whitney.WhitneyTetrahedralMoments

/-! One directed edge frame and one owner for every target cell. -/

namespace Max.WhitneyPatchFrame

open AffineTetrahedralOverlap TetrahedronMoments WhitneyTetrahedralMoments
open scoped Classical

set_option autoImplicit false

variable {C E : Type*}

/-- One coefficient per geometric edge, in its chosen direction. -/
def UniqueEndpoints (ends : E → VecQ × VecQ) : Prop :=
  ∀ e f, ends e = ends f ∨ ends e = (ends f).swap → e = f

instance [Fintype E] [DecidableEq E] (ends : E → VecQ × VecQ) : Decidable (UniqueEndpoints ends) := by
  unfold UniqueEndpoints
  infer_instance

/-- Every local incidence uses the same directed edge endpoints. An absent
incidence has no matching local vertex pair. -/
structure Frame (cells : C → Tet) (E : Type*) where
  ends : E → VecQ × VecQ
  distinct : ∀ e, (ends e).1 ≠ (ends e).2
  unique : UniqueEndpoints ends
  incident : C → E → Option (Fin 4 × Fin 4)
  incident_iff : ∀ c e a b, incident c e = some (a, b) ↔
    (cells c).vertex a = (ends e).1 ∧ (cells c).vertex b = (ends e).2

/-- Edges incident to a cell in the owned block. -/
def Frame.active {cells : C → Tet} (frame : Frame cells E) (owned : Finset C) : Set E :=
  {e | ∃ c ∈ owned, (frame.incident c e).isSome}

theorem Frame.absent {cells : C → Tet} (frame : Frame cells E) {owned : Finset C}
    {c : C} (hc : c ∈ owned) {e : E} (he : e ∉ frame.active owned) : frame.incident c e = none := by
  cases eq : frame.incident c e with
  | none => rfl
  | some ends => exact False.elim (he ⟨c, hc, by simp [eq]⟩)

section Owners

variable [Fintype C]

/-- A Boolean owner assignment produces two disjoint cell sets by construction. -/
def owned (owner : C → Bool) (patch : Bool) : Finset C :=
  Finset.univ.filter fun c => owner c = patch

theorem owned_disjoint (owner : C → Bool) : Disjoint (owned owner false) (owned owner true) := by
  simp [owned, Finset.disjoint_left]

theorem owned_union (owner : C → Bool) : owned owner false ∪ owned owner true = Finset.univ := by
  ext c
  cases h : owner c <;> simp [owned, h]

theorem sum_owned {A : Type*} [AddCommMonoid A] (owner : C → Bool) (f : C → A) :
    (∑ c ∈ owned owner false, f c) + (∑ c ∈ owned owner true, f c) = ∑ c, f c := by
  rw [← Finset.sum_union (owned_disjoint owner), owned_union]

end Owners

namespace Standing

private def edge : VecQ × VecQ := (![0, 0, 0], ![1, 0, 0])

theorem duplicate_edges_rejected :
    ¬ UniqueEndpoints (fun _ : Fin 2 => edge) ∧
    ¬ UniqueEndpoints (![edge, edge.swap] : Fin 2 → VecQ × VecQ) := by
  decide +kernel

end Standing

noncomputable section

/-- Extend patch coefficients by zero on the absent edge coordinates. -/
def extend (edges : Set E) : (edges → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun v e := if h : e ∈ edges then v ⟨e, h⟩ else 0
  map_add' x y := by ext e; by_cases h : e ∈ edges <;> simp [h]
  map_smul' s x := by ext e; by_cases h : e ∈ edges <;> simp [h]

@[simp] theorem extend_apply (edges : Set E) (v : edges → ℝ) (e : E) :
    extend edges v e = if h : e ∈ edges then v ⟨e, h⟩ else 0 := rfl

/-- A single globally oriented basis restricted to a cell. -/
def Frame.basis {cells : C → Tet} (frame : Frame cells E) (c : C) (e : E) : Point → Vec :=
  match frame.incident c e with
  | none => 0
  | some (a, b) => whitney (cells c) a b

def Frame.field {cells : C → Tet} [Fintype E] (frame : Frame cells E) (c : C)
    (coefficients : E → ℝ) (p : Point) : Vec :=
  ∑ e, coefficients e • frame.basis c e p

theorem Frame.field_extend_restrict {cells : C → Tet} [Fintype E] (frame : Frame cells E)
    {owned : Finset C} {c : C} (hc : c ∈ owned) (x : E → ℝ) :
    frame.field c (extend (frame.active owned) (fun e => x e.val)) = frame.field c x := by
  funext p
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ frame.active owned
  · simp [he]
  · simp [Frame.basis, frame.absent hc he]

end

end Max.WhitneyPatchFrame
