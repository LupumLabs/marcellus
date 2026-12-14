import Max.Hypotheses.Electrostatics.KelvinLift

/-! # Distances and signs for an augmented charge pair

The point at infinity has distance one, charge and weight both minus
the potential level. The same cubic identity applies to every pair.
-/

namespace Max.Hypotheses.Electrostatics.Kelvin

set_option autoImplicit false

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {C : ℝ} {σ : Option ι → Option ι} {x : V}

theorem graph_weights (hx : Exceptional p q x) (level : potential p q x = C) :
    (fun i : Option ι => i.elim (-C) q / i.elim 1 (fun j => dist x (p j)) ^ 3) ∈ graph p := by
  have h : (fun i => (augmented p q C x i).re) ∈ graph p := (augmented_mem hx level).1
  simp only [augmented, Complex.ofReal_re] at h
  convert h using 1
  funext i
  cases i <;> simp [weight]

theorem graph_distance
    (law : ∀ w ∈ graph p, ∀ i : Option ι,
      i.elim (-C) q ^ 2 * w i + (σ i).elim (-C) q ^ 2 * w (σ i) = 0)
    (hx : Exceptional p q x) (level : potential p q x = C) (i : Option ι) :
    (σ i).elim (-C) q * i.elim 1 (fun j => dist x (p j)) =
      -i.elim (-C) q * (σ i).elim 1 (fun j => dist x (p j)) := by
  have h := law _ (graph_weights hx level) i
  have nd (k : Option ι) : k.elim 1 (fun j => dist x (p j)) ≠ 0 := by
    cases k with
    | none => exact one_ne_zero
    | some j => exact dist_ne_zero.mpr (hx.1.1 j)
  field_simp [nd] at h
  apply (Odd.pow_inj (by decide : Odd 3)).mp
  linear_combination h

theorem graph_opposite (hq : ∀ i, q i ≠ 0) (nz : C ≠ 0)
    (law : ∀ w ∈ graph p, ∀ i : Option ι,
      i.elim (-C) q ^ 2 * w i + (σ i).elim (-C) q ^ 2 * w (σ i) = 0)
    (hx : Exceptional p q x) (level : potential p q x = C) (i : Option ι) :
    i.elim (-C) q * (σ i).elim (-C) q < 0 := by
  have pos (k : Option ι) : 0 < k.elim 1 (fun j => dist x (p j)) := by
    cases k with
    | none => exact one_pos
    | some j => exact dist_pos.mpr (hx.1.1 j)
  have ne : i.elim (-C) q ≠ 0 := by cases i <;> simp [nz, hq]
  apply neg_of_mul_neg_left _ (pos i).le
  rw [mul_assoc, graph_distance law hx level, ← mul_assoc, mul_neg, ← sq]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero ne)) (pos _)

end Max.Hypotheses.Electrostatics.Kelvin
