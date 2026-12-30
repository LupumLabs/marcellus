import Max.Hypotheses.PolyMax.Sheet.Coordinates
import Max.Hypotheses.PolyMax.Sheet.Soft.Basic

/-! # Relative signed-distance coordinates

The distinguished site has positive sign and unit ratio. Its softened
distance serves as a common numerator in the other signed ratios.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Relative

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

abbrev Spatial := Option (Fin 3)
abbrev Ratio (j : Fin n) := {i : Fin n // i ≠ j}
abbrev Point (j : Fin n) := (Spatial → ℝ) × (Ratio j → ℝ)

/-- Supply the omitted anchor coordinate. -/
def v (j : Fin n) (z : Point j) (i : Fin n) : ℝ :=
  if h : i = j then 1 else z.2 ⟨i,h⟩

/-- Affine in the spatial block, using the extra variable for the squared norm. -/
def D (p : Fin n → Space) (j : Fin n) (t : ℝ) (z : Point j) (i : Fin n) : ℝ :=
  z.1 none + ‖p i‖ ^ 2 + t ^ 2 - 2 * ∑ k, z.1 (some k) * p i k

/-- The first block imposes the graph of the squared norm and the three
cleared field equations. The second imposes the squared ratios. -/
def system (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (t : ℝ) (z : Point j) :
    Spatial ⊕ Ratio j → ℝ :=
  Sum.elim (fun a => a.elim (z.1 none - ∑ k, z.1 (some k) ^ 2)
    (fun k => (∑ i, q i * v j z i ^ 3 * (z.1 (some k) - p i k)) -
      t * (D p j t z j - t^2) * (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Space) k))
    (fun i => z.2 i ^ 2 * D p j t z i.val - D p j t z j)

/-- The signed root branch for a given sign assignment. -/
def lift (p : Fin n → Space) (j : Fin n) (t : ℝ) (s : Signs n) (x : Space) : Point j :=
  (fun a => a.elim (‖x‖ ^ 2) (fun k => x k),
    fun i => polarity (s i.val) * Real.sqrt (Soft.square p t x j) /
      Real.sqrt (Soft.square p t x i.val))

@[simp] theorem system_norm (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (t : ℝ) (z : Point j) :
    system p q j t z (.inl none) = z.1 none - ∑ k, z.1 (some k)^2 := rfl

@[simp] theorem system_force (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (t : ℝ) (z : Point j) (k : Fin 3) :
    system p q j t z (.inl (some k)) =
      (∑ i, q i * v j z i ^ 3 * (z.1 (some k) - p i k)) -
        t * (D p j t z j - t^2) * (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Space) k := rfl

@[simp] theorem system_ratio (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (t : ℝ) (z : Point j) (i : Ratio j) :
    system p q j t z (.inr i) = z.2 i ^ 2 * D p j t z i.val - D p j t z j := rfl

end
end Max.Hypotheses.PolyMax.Sheet.Relative
