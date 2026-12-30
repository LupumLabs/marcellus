import Max.Hypotheses.PolyMax.Meridian.Interpolation.Target
import Max.Hypotheses.PolyMax.Meridian.Interpolation.Matrix

/-! # A finite list of prescribed meridian orders

Index the meridian points separately from the rows of the interpolation
problem. A positive height contributes two reflected points, while the
moments at infinity contribute rows only.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Interpolation

open Electrostatics Orders Layers Finset

set_option autoImplicit false
noncomputable section

structure Family (ι : Type) where
  target : ι → Target
  distinct : Function.Injective (fun i => (target i).z)
  infinity : ℕ

namespace Family

variable {ι : Type} (F : Family ι) {n : ℕ} {a q : Fin n → ℝ}

abbrev Points := Σ i, Fin (F.target i).copies
abbrev Row := (Σ i, Fin (F.target i).width) ⊕ Fin F.infinity

def point (p : F.Points) : ℂ := (F.target p.1).location p.2
def order (p : F.Points) := (F.target p.1).order
def row : F.Row → ℝ → ℝ :=
  Sum.elim (fun u t => (F.target u.1).row u.2 t) (fun j t => t^j.val)

/-- The available sites exclude just the prescribed axial points. -/
def domain : Set ℝ := {t | ∀ i, (F.target i).z ≠ (t : ℂ)}

theorem point_injective : Function.Injective F.point := by
  rintro ⟨i,u⟩ ⟨j,v⟩ eq
  change (F.target i).location u = (F.target j).location v at eq
  have e : i = j := F.distinct (Complex.ext
    (by rw [← (F.target i).location_re u, ← (F.target j).location_re v, eq])
    (by rw [← (F.target i).location_height u, ← (F.target j).location_height v, eq]))
  subst j
  rw [(F.target i).location_injective eq]

theorem point_away (inside : ∀ j, a j ∈ F.domain) (p : F.Points) (j) :
    F.point p ≠ (a j : ℂ) :=
  Target.away (inside j p.1) p.2

theorem row_continuous (r : F.Row) : ContinuousOn (F.row r) F.domain := by
  rintro t ht
  cases r with
  | inl u => exact (Target.row_continuous (ht u.1) u.2).continuousWithinAt
  | inr j => exact (continuous_id.pow j.val).continuousAt.continuousWithinAt

/-- Vanishing of the rows gives the spatial jet and moment conditions. -/
theorem constraints (inside : ∀ j, a j ∈ F.domain)
    (null : ∀ r, ∑ j, q j * F.row r (a j) = 0) :
    Constraints a q F.point F.order F.infinity := by
  refine ⟨F.point_injective,fun p => (F.target p.1).pos,F.point_away inside,?_,?_⟩
  · intro p
    exact (F.target p.1).annihilates (fun j => inside j p.1)
      (fun l => null (.inl ⟨p.1,l⟩)) p.2
  · exact fun k lt => null (.inr ⟨k,lt⟩)

variable [Fintype ι]

def cost := (∑ i, (F.target i).width) + F.infinity

theorem card_row : Fintype.card F.Row = F.cost := by
  simp only [Row,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,cost]

theorem sum_order : (∑ p, F.order p) + F.infinity = F.cost := by
  rw [Fintype.sum_sigma]
  simp [order,cost,Target.width]

theorem independent : Independent F.domain F.row := by
  intro m t p inj inside nz null
  rw [F.card_row,← F.sum_order]
  exact (F.constraints inside null).bound inj nz

end Family

end
end Max.Hypotheses.PolyMax.Meridian.Interpolation
