import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalOutside
import Max.Hypotheses.PolyMax.Conditioned.Network

/-! # Unions of entire small-field components

Disjoint unions cannot both reach past the outer sphere. On the
bounded side the frontier is disjoint from the small-field set,
including when the union contains many components.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalRegions

open Electrostatics JointGlobalOutside Conditioned Set Metric

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {τ : ℝ}
  {X A B : Set Space} {x y : Space}

def region (X A : Set Space) :=
  {y | ∃ x ∈ A, y ∈ connectedComponentIn X x}

theorem sub : region X A ⊆ X := by
  rintro y ⟨x,_,hy⟩
  exact connectedComponentIn_subset _ _ hy

theorem own (h : A ⊆ X) : A ⊆ region X A :=
  fun x hx => ⟨x,hx,mem_connectedComponentIn (h hx)⟩

theorem absorb (hx : x ∈ region X A) : connectedComponentIn X x ⊆ region X A := by
  obtain ⟨z,hz,hit⟩ := hx
  rw [← connectedComponentIn_eq hit]
  exact fun _ hy => ⟨z,hz,hy⟩

theorem opened (op : IsOpen X) (A : Set Space) : IsOpen (region X A) :=
  isOpen_iff_mem_nhds.mpr fun _ h =>
    Filter.mem_of_superset (op.connectedComponentIn.mem_nhds (mem_connectedComponentIn (sub h)))
      (absorb h)

theorem outside (op : IsOpen X) (hy : y ∈ frontier (region X A)) : y ∉ X := by
  intro inX
  obtain ⟨z,hzy,hz⟩ := mem_closure_iff.mp hy.1 (connectedComponentIn X y)
    op.connectedComponentIn (mem_connectedComponentIn inX)
  apply hy.2
  rw [(opened op A).interior_eq]
  apply absorb hz
  rw [← connectedComponentIn_eq hzy]
  exact mem_connectedComponentIn inX

theorem separate (no : ∀ x ∈ A, ∀ y ∈ B, y ∉ connectedComponentIn X x) :
    Disjoint (region X A) (region X B) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,h⟩ ⟨y,hy,k⟩
  apply no x hx y hy
  rw [connectedComponentIn_eq h,← connectedComponentIn_eq k]
  exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨z,k⟩)

theorem compact (last : OneEnd p q τ)
    (sep : Disjoint (region (smallField p q τ) A) (region (smallField p q τ) B)) :
    IsCompact (closure (region (smallField p q τ) A)) ∨
      IsCompact (closure (region (smallField p q τ) B)) := by
  obtain ⟨R,hR⟩ := last
  have cp {W : Set Space} (h : ∀ z ∈ W, ‖z‖ ≤ R) : IsCompact (closure W) :=
    (isCompact_closedBall (0:Space) R).of_isClosed_subset isClosed_closure
      (closure_minimal (fun z hz => mem_closedBall.mpr (by
        rw [dist_zero_right]; exact h z hz)) isClosed_closedBall)
  by_cases h : ∀ z ∈ region (smallField p q τ) A, ‖z‖ ≤ R
  · exact Or.inl (cp h)
  push Not at h
  obtain ⟨x,hx,high⟩ := h
  exact Or.inr (cp fun y hy => le_of_not_gt fun far =>
    Set.disjoint_left.mp sep (absorb hx (hR x (sub hx) high y (sub hy) far)) hy)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalRegions
