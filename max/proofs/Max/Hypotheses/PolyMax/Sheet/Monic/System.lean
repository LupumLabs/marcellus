import Max.Hypotheses.PolyMax.Sheet.Monic.Basic

/-! # The force equations with monic reference coordinates

The common denominator is positive on every real lift. Keep its
polynomial form even where one of the formal distances vanishes. -/

namespace Max.Hypotheses.PolyMax.Sheet.Monic

open Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {E : Finset (Fin n)}

def product (p : Fin n → Space) (t : ℝ) (z : Point j E) : ℝ :=
  ∏ l : Ref j E, D p j E t z l.val.val

def numerator (p : Fin n → Space) (t : ℝ) (z : Point j E) (i : Fin n) : ℝ :=
  if a : i = j then product p t z
  else if b : i ∈ E then product p t z * z.2 ⟨⟨i,a⟩,b⟩
  else
    let h : Ref j E := ⟨⟨i,a⟩,b⟩
    z.1 (.inr h) * ∏ l ∈ univ.erase h, D p j E t z l.val.val

def system (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (E : Finset (Fin n))
    (t : ℝ) (z : Point j E) : X j E ⊕ Test j E → ℝ :=
  Sum.elim (Sum.elim (fun a => a.elim
    (z.1 (.inl none) - ∑ k, z.1 (.inl (some k)) ^ 2)
    (fun k => (∑ i, q i * numerator p t z i ^ 3 * (z.1 (.inl (some k)) - p i k)) -
      t * (D p j E t z j - t^2) * product p t z ^ 3 *
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Space) k))
    (fun i => z.1 (.inr i) ^ 2 - D p j E t z i.val.val * D p j E t z j))
    (fun i => z.2 i ^ 2 * D p j E t z i.val.val - D p j E t z j)

end
end Max.Hypotheses.PolyMax.Sheet.Monic
