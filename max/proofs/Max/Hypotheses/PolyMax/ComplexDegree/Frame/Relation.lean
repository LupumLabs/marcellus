import Max.Hypotheses.PolyMax.ComplexDegree.Frame.Chart

/-! # Exact row and column transformations at nonzero scale -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

namespace Chart

variable {n : ℕ} {j : Fin n} {c : Chart n} {t : ℂ}

private def row (d : Fin n → ℂ) : Lift.Point n →L[ℂ] Lift.Point n :=
  ContinuousLinearMap.pi (fun k =>
    (Sum.elim (fun _ => 1) (fun i => (d i)⁻¹) k) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Lift.Coord n => ℂ) k)

private theorem row_inj {d : Fin n → ℂ} (nz : ∀ i, d i ≠ 0) :
    Function.Injective (row d) := by
  intro z w h
  funext k
  have e := congrFun h k
  cases k <;> simpa [row, nz] using e

private def factor (c : Chart n) (t : ℂ) (k : Fin n) : ℂ :=
  match c with
  | site i => if k = i then t^3 else 1
  | cut _ => 1

private theorem displacement (p : Fin n → Space) (j : Fin n) (b : Fin n → ℂ)
    (t : ℂ) (c : Chart n) (z : Lift.Point n) (k : Fin n) :
    pos ((c.scale p t).decode z) - embed (p k) =
      c.factor t k • (c.frame p j b t).delta (pos z) k := by
  cases c with
  | cut => simp [scale, Scale.decode, factor, frame, Frame.delta]
  | site i =>
    by_cases e : k = i
    · subst k; simp [scale, Scale.decode, factor, frame, Frame.delta]
    simp [scale, Scale.decode, factor, frame, Frame.delta, e]
    abel

private theorem weights (p : Fin n → Space) (b : Fin n → ℂ)
    (hj : j ∉ c.support) (t : ℂ) (k : Fin n) :
    strengths j b t k * c.factor t k =
      (c.frame p j b t).mass k * (c.scale p t).factor k ^ 3 := by
  cases c with
  | site i =>
    simp only [support, Finset.mem_singleton] at hj
    by_cases hi : k = i
    · subst k
      simp [strengths, factor, frame, mass, support, scale, Ne.symm hj]
      ring
    simp [strengths, factor, frame, mass, support, scale, hi]
  | cut s =>
    by_cases hi : k ∈ s
    · have ne : k ≠ j := by rintro rfl; exact hj hi
      simp [strengths, factor, frame, mass, support, scale, hi, ne]
      ring
    simp [strengths, factor, frame, mass, support, scale, hi]

private theorem radial (p : Fin n → Space) (j : Fin n) (b : Fin n → ℂ)
    (t : ℂ) (c : Chart n) (k : Fin n) :
    (c.factor t k)^2 * (c.frame p j b t).target k = (c.scale p t).factor k ^ 2 := by
  cases c with
  | site => simp [factor, frame, scale]
  | cut s =>
    by_cases hk : k ∈ s <;> simp [hk, factor, frame, scale]
    ring

theorem target_ne (p : Fin n → Space) (j : Fin n) (b : Fin n → ℂ)
    (ht : t ≠ 0) (c : Chart n) (k : Fin n) :
    (c.frame p j b t).target k ≠ 0 :=
  right_ne_zero_of_mul (by rw [radial p j b t c k]; exact pow_ne_zero 2 ((c.regular p ht).radial k))

private theorem relation (p : Fin n → Space) (b : Fin n → ℂ) (hj : j ∉ c.support)
    (ht : t ≠ 0) (z : Lift.Point n) :
    Lift.system p (strengths j b t) ((c.scale p t).decode z) =
      row (c.frame p j b t).target ((c.frame p j b t).system z) := by
  funext a
  cases a with
  | inl l =>
    simp only [Lift.system, Sum.elim_inl, row, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply, one_smul,
      Frame.system, pack, Frame.force, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _
    have nz := (c.regular p ht).radial k
    have e := congrFun (displacement p j b t c z k) l
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, embed_apply, pos,
      Function.comp_apply] at e
    rw [e]
    change strengths j b t k * (invDist z k / (c.scale p t).factor k)^3 *
      (c.factor t k * _) = _
    rw [div_pow]
    field_simp
    linear_combination invDist z k ^ 3 * ((c.frame p j b t).delta (pos z) k l) *
      (weights p b hj t k)
  | inr k =>
    change (invDist z k / (c.scale p t).factor k)^2 *
        quad (pos ((c.scale p t).decode z)) (p k) - 1 =
      ((c.frame p j b t).target k)⁻¹ *
        (invDist z k^2 * square ((c.frame p j b t).delta (pos z) k) -
          (c.frame p j b t).target k)
    rw [quad_eq, displacement p j b t c z k, square_smul, div_pow]
    have nz := (c.regular p ht).radial k
    have nt := target_ne p j b ht c k
    field_simp
    linear_combination invDist z k ^ 2 * square ((c.frame p j b t).delta (pos z) k) *
      (radial p j b t c k)

theorem simple {p : Fin n → Space} {b : Fin n → ℂ} {z : Lift.Point n}
    (hj : j ∉ c.support) (ht : t ≠ 0)
    (root : Simple (c.frame p j b t).system z) :
    Simple (Lift.system p (strengths j b t)) ((c.scale p t).decode z) :=
  Scale.simple (c.regular p ht) _ (relation p b hj ht)
    (row_inj (target_ne p j b ht c)) root

theorem encoded_root {p : Fin n → Space} {b : Fin n → ℂ} {z : Lift.Point n}
    (hj : j ∉ c.support) (ht : t ≠ 0)
    (root : Lift.system p (strengths j b t) z = 0) :
    (c.frame p j b t).system ((c.scale p t).encode z) = 0 := by
  apply row_inj (target_ne p j b ht c)
  rw [map_zero, ← relation p b hj ht, (c.regular p ht).decode_encode, root]

end Chart

end
end Max.Hypotheses.PolyMax.ComplexDegree
