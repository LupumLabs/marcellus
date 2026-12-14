import Navier.HangingFaceFlux.NineCell.Excess.RelativeCurl.Reference

/-! The relative edge-to-face complex on the eight children of a single parent. -/

namespace Navier.HangingFaceFlux.NineCell.Octree.Excess.RelativeCurl

attribute [local simp] Matrix.cons_val_two Matrix.head_cons Matrix.tail_cons

@[local simp] private theorem fin3_two (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl

/-- The two positive-axis edge integrals along each centered line, indexed by their half. -/
abbrev CenteredLines := Fin 3 → Fin 2 → ℚ

/-- One integrated positive normal per interior child face, indexed by its two tangential bits. -/
abbrev InteriorFlux := Fin 3 → Fin 2 → Fin 2 → ℚ

/-- Restrict six centered edge hats to a child. The only selected local edge in an axis is at the
midpoint in both transverse directions. -/
def centeredLines (a : CenteredLines) (b : ChildBits) : CellLines :=
  fun t i j => if i = 1 - b (p t) ∧ j = 1 - b (q t) then a t (b t) else 0

theorem centered_traceLine (a : CenteredLines) (b : ChildBits) (t : Fin 3) (e d k : Fin 2) :
    traceLine (centeredLines a b) t e d k =
      if e = 1 - b t then
        if d = 0 then (if k = 1 - b (q t) then a (p t) (b (p t)) else 0)
        else (if k = 1 - b (p t) then a (q t) (b (q t)) else 0)
      else 0 := by
  by_cases he : e = 1 - b t <;> fin_cases d <;> simp [traceLine, centeredLines, he]

/-- The centered hats have zero tangential polynomial on all six faces of their parent. -/
theorem centered_tangentialTrace_boundary (h : ℚ) (a : CenteredLines) (b : ChildBits)
    (t : Fin 3) (d : Fin 2) (x : ℚ) :
    tangentialTrace h (centeredLines a b) t (b t) d x = 0 := by
  simp [tangentialTrace, centered_traceLine, Ne.symm (flip_ne (b t))]

/-- Across a child face internal to the parent, the polynomial trace is shared by both children. -/
theorem centered_tangentialTrace_shared (h : ℚ) (a : CenteredLines) (b c : ChildBits) (t : Fin 3)
    (hp : b (p t) = c (p t)) (hq : b (q t) = c (q t)) (d : Fin 2) (x : ℚ) :
    tangentialTrace h (centeredLines a b) t (1 - b t) d x =
      tangentialTrace h (centeredLines a c) t (1 - c t) d x := by
  simp [tangentialTrace, centered_traceLine, hp, hq]

def bubbleIncidence (a : CenteredLines) (t : Fin 3) (x y : Fin 2) : ℚ :=
  midpointSign x * a (q t) y - midpointSign y * a (p t) x

/-- Both children of an interior face compute the same circulation. Outer circulations vanish. -/
theorem centered_circulation (a : CenteredLines) (b : ChildBits) (t : Fin 3) (e : Fin 2) :
    circulation (centeredLines a b) t e =
      if e = 1 - b t then bubbleIncidence a t (b (p t)) (b (q t)) else 0 := by
  simp only [circulation, centered_traceLine]
  by_cases he : e = 1 - b t
  · generalize b (p t) = x
    generalize b (q t) = y
    fin_cases x <;> fin_cases y <;> norm_num [he, bubbleIncidence, midpointSign]
  · simp [he]

/-- The eight child conservation equations in integrated interior positive-normal coordinates. -/
def InteriorConservative (v : InteriorFlux) : Prop :=
  ∀ b : ChildBits, ∑ t, midpointSign (b t) * v t (b (p t)) (b (q t)) = 0

theorem bubbleIncidence_conservative (a : CenteredLines) : InteriorConservative (bubbleIncidence a) := by
  intro b
  simp [Fin.sum_univ_three, bubbleIncidence, p, q]
  ring

/-- A right inverse with the first positive-axis edge integral fixed to zero. -/
def bubbleLift (v : InteriorFlux) (t : Fin 3) : Fin 2 → ℚ :=
  ![![0, v 1 0 1 + v 1 0 0], ![v 2 0 0, v 2 0 1], ![-v 1 0 0, -v 1 1 0]] t

theorem bubbleIncidence_lift {v : InteriorFlux} (hv : InteriorConservative v) :
    bubbleIncidence (bubbleLift v) = v := by
  have h000 := hv ![0, 0, 0]
  have h001 := hv ![0, 0, 1]
  have h010 := hv ![0, 1, 0]
  have h011 := hv ![0, 1, 1]
  have h100 := hv ![1, 0, 0]
  have h101 := hv ![1, 0, 1]
  have h110 := hv ![1, 1, 0]
  have h111 := hv ![1, 1, 1]
  norm_num [Fin.sum_univ_three, midpointSign, p, q] at h000 h001 h010 h011 h100 h101 h110 h111
  funext t x y
  fin_cases t <;> fin_cases x <;> fin_cases y <;>
    norm_num [bubbleIncidence, bubbleLift, midpointSign, p, q] <;> linarith

theorem bubbleIncidence_range (v : InteriorFlux) :
    (∃ a : CenteredLines, bubbleIncidence a = v) ↔ InteriorConservative v := by
  constructor
  · rintro ⟨a, rfl⟩
    exact bubbleIncidence_conservative a
  · intro hv
    exact ⟨bubbleLift v, bubbleIncidence_lift hv⟩

/-- Edge integrals of the gradient of the trilinear scalar hat with center value `k` and zero
boundary values. Each lower half points toward the center and each upper half points away. -/
def centerGradient (k : ℚ) (_ : Fin 3) (b : Fin 2) : ℚ := midpointSign b * k

theorem bubbleIncidence_kernel (a : CenteredLines) :
    bubbleIncidence a = 0 ↔ ∃ k : ℚ, a = centerGradient k := by
  constructor
  · intro h
    have he (t : Fin 3) (x y : Fin 2) : bubbleIncidence a t x y = 0 := by rw [h]; rfl
    have h100 := he 1 0 0
    have h101 := he 1 0 1
    have h110 := he 1 1 0
    have h200 := he 2 0 0
    have h201 := he 2 0 1
    norm_num [bubbleIncidence, midpointSign, p, q] at h100 h101 h110 h200 h201
    refine ⟨a 0 0, ?_⟩
    funext t b
    fin_cases t <;> fin_cases b <;> norm_num [centerGradient, midpointSign] <;> linarith
  · rintro ⟨k, rfl⟩
    funext t x y
    simp [bubbleIncidence, centerGradient]
    ring

end Navier.HangingFaceFlux.NineCell.Octree.Excess.RelativeCurl
