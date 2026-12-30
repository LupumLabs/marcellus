import Max.Hypotheses.PolyMax.Annulus.Family

/-! # Scaled polynomial equations on the common space of inverse-distance lifts -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

abbrev V := Fin 3 → ℂ

/-- Real vectors in the bilinear complex coordinates of the lift. -/
def embed (v : Space) : V := fun j => v j

@[simp] theorem embed_apply (v : Space) (j : Fin 3) :
    embed v j = (v j : ℂ) := rfl

theorem embed_injective : Function.Injective embed := by
  intro u v e
  ext j
  exact Complex.ofReal_injective (congrFun e j)

/-- Bilinear square, also used at nonzero isotropic vectors. -/
def square (v : V) := v ⬝ᵥ v

theorem square_eq (x : V) : square x = ∑ j, x j ^ 2 := by
  simp only [square, dotProduct, sq]

theorem quad_eq (x : V) (v : Space) : quad x v = square (x - embed v) := by
  simp [square_eq, quad]

theorem square_embed (v : Space) : square (embed v) = (‖v‖ : ℂ)^2 := by
  rw [square_eq, ← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

@[simp] theorem embed_sub (v w : Space) : embed (v - w) = embed v - embed w := by
  ext j : 1
  simp

theorem square_smul (a : ℂ) (v : V) : square (a • v) = a^2 * square v := by
  rw [square_eq, square_eq, Finset.mul_sum]
  simp [mul_pow]

variable {n : ℕ}

abbrev pos (z : Lift.Point n) : V := z ∘ Sum.inl
abbrev invDist (z : Lift.Point n) : Fin n → ℂ := z ∘ Sum.inr

def pack (x : V) (u : Fin n → ℂ) : Lift.Point n := Sum.elim x u

@[simp] theorem pos_pack (x : V) (u : Fin n → ℂ) : pos (pack x u) = x := by
  rfl

@[simp] theorem invDist_pack (x : V) (u : Fin n → ℂ) : invDist (pack x u) = u := by
  rfl

@[simp] theorem pack_parts (z : Lift.Point n) : pack (pos z) (invDist z) = z := by
  funext i
  cases i <;> rfl

theorem point_ext {z w : Lift.Point n} (left : pos z = pos w)
    (right : invDist z = invDist w) : z = w := by
  rw [← pack_parts z, left, right, pack_parts]

/-- Position rows have displacement rate times the unknown vector minus offset.
The target of each inverse-square equation may vanish in a limiting chart. -/
structure Frame (n : ℕ) where
  rate : Fin n → ℂ
  offset : Fin n → V
  mass : Fin n → ℂ
  target : Fin n → ℂ

namespace Frame

def delta (D : Frame n) (x : V) (i : Fin n) : V :=
  D.rate i • x - D.offset i

def force (D : Frame n) (x : V) (u : Fin n → ℂ) : V :=
  ∑ i, (D.mass i * u i ^ 3) • D.delta x i

def system (D : Frame n) (z : Lift.Point n) : Lift.Point n :=
  pack (D.force (pos z) (invDist z)) fun i =>
    invDist z i ^ 2 * square (D.delta (pos z) i) - D.target i

theorem root_iff {D : Frame n} {z : Lift.Point n} :
    D.system z = 0 ↔ D.force (pos z) (invDist z) = 0 ∧
      ∀ i, invDist z i ^ 2 * square (D.delta (pos z) i) = D.target i := by
  constructor
  · exact fun h => ⟨congrArg pos h, fun i => sub_eq_zero.mp (congrFun h (.inr i))⟩
  rintro ⟨e, h⟩
  exact point_ext e (funext fun i => sub_eq_zero.mpr (h i))

end Frame

end
end Max.Hypotheses.PolyMax.ComplexDegree
