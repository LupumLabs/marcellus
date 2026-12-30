import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaCount
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusOrientation

/-! # Extending squarefree restrictions to physical expressions

On any real subset a member of the filtered span at level D extends
to a global expression of degree at most 3D. The points need not be
distinct. Applying one sample substitution on a whole sign cell then
works at all its points, including possible neighbors of a target zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaExtend

open HeightApolloniusFormula HeightApolloniusSpace HeightApolloniusOrientation
open HeightApolloniusSubstitute HeightApolloniusRestriction Finset

set_option autoImplicit false
noncomputable section

variable {n b d e : ℕ} {J : Type*} {p : Fin n → Space} {x : J → Space}
  {g : J → ℝ} {f : Space → ℝ}

theorem monomial (p : Fin n → Space) (a : Fin 3 → ℕ) (U : Finset (Fin n))
    (fit : ∀ j, a j + U.card ≤ e) : Built p (3*e) (word p id a U) := by
  have coords := HeightApolloniusFormula.prod univ
    (F := fun i t => t i ^ a i) (r := p) (d := e-U.card)
    fun i _ => ((Built.coord i).power (a i)).raise (by have := fit i; omega)
  have radii := HeightApolloniusFormula.prod U (F := fun i t => dist t (p i))
    fun i _ => Built.radius i
  rw [card_univ,Fintype.card_fin] at coords
  exact (coords.mul radii).raise (by have := fit 0; omega)

theorem extend (h : g ∈ stage p x e) :
    ∃ f, Built p (3*e) f ∧ ∀ j, f (x j) = g j := by
  induction h using Submodule.span_induction with
  | mem _ hs =>
    obtain ⟨a,U,fit,rfl⟩ := hs
    exact ⟨_,monomial p a U fit,fun _ => rfl⟩
  | zero => exact ⟨_,fixed 0,fun _ => rfl⟩
  | add _ _ _ _ h k =>
    obtain ⟨_,a,ea⟩ := h
    obtain ⟨_,b,eb⟩ := k
    exact ⟨_,a.add b,fun j => congrArg₂ (· + ·) (ea j) (eb j)⟩
  | smul c _ _ ih =>
    obtain ⟨_,a,ea⟩ := ih
    exact ⟨_,a.scale c,fun j => congrArg (c * ·) (ea j)⟩

def Cell (F : Frame n b d) (p : Fin n → Space) (σ : Set (Fin n)) (t : Space) :=
  Off p t ∧ Live F t ∧ label F t = σ ∧ Law F p t

theorem transfer (h : Built p e f) (F : Frame n b d) (σ : Set (Fin n)) :
    ∃ G, Built F.ref (3*(e+n*(d+b))) G ∧ ∀ t, Cell F p σ t → (G t = 0 ↔ f t = 0) := by
  let T := {t | Cell F p σ t}
  let x (j : T) := j.val
  let C (i : Fin n) (j : T) := read (x j) (F.den i)
  have ready : Paid p F.ref x C (d+b) :=
    paid (F := F) (p := p) (x := x) (σ := σ) (fun j => j.property.2.2.1)
      (fun j => j.property.2.1) (fun j => j.property.2.2.2) (fun j => j.property.1)
  have sub := substitute ready (member (h.cost x))
  rw [Fintype.card_fin] at sub
  obtain ⟨G,hG,eq⟩ := extend (member sub)
  refine ⟨G,hG,fun t ht => ?_⟩
  let j : T := ⟨t,ht⟩
  have nz : clear C j ≠ 0 := prod_ne_zero_iff.mpr fun i _ => ht.2.1 i
  change G (x j) = 0 ↔ f (x j) = 0
  rw [eq,mul_eq_zero,or_iff_right nz]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaExtend
