import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixFace

/-! # Failure of the line-quotient test reduces directly to two bases

A collision in the full cube puts the exponent vector on a small line.
Otherwise lack of spread yields collisions on two different coordinate
faces whose differences span a plane containing the exponent vector.
The diagonal minor used to solve for the coefficients is nonzero.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPlane

open SixDegree SixProjection SixFace SixAdditive

set_option autoImplicit false
noncomputable section

variable {c u v : Quad} {q d : ℕ} {i : Fin 3}

/-- Multiplying c by a nonzero integer makes it an integral combination
of two short vectors. Each coefficient uses one entry of c. -/
def Planar (c : Quad) (q : ℕ) : Prop :=
  ∃ (u v : Quad) (a b m : ℤ) (r s : Fin 4), m ≠ 0 ∧
    (∀ j, (u j).natAbs ≤ q) ∧ (∀ j, (v j).natAbs ≤ q) ∧
    a.natAbs ≤ q ∧ b.natAbs ≤ q ∧
    ∀ j, m * c j = a * c r * u j + b * c s * v j

theorem line (pivot : c last ≠ 0) (nu : u ≠ 0) (small : ∀ i, (u i).natAbs ≤ q)
    (h : phi c (lift u) = 0) : Planar c q := by
  have e (i : Fin 3) := congrFun h i
  simp only [phi_apply, lift, Pi.zero_apply, sub_eq_zero] at e
  have nz : u last ≠ 0 := by
    intro bad
    apply nu
    apply funext
    refine Fin.lastCases bad fun i => ?_
    apply Int.cast_injective (α := ℚ)
    simp [e i, bad]
  refine ⟨u, u, 1, 0, u last, last, last, nz, small, small,
    (Int.natAbs_pos.mpr nz).trans_le (small _), by simp, ?_⟩
  refine Fin.lastCases (by ring) fun i => ?_
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [e i]
  have pn : (c last : ℚ) ≠ 0 := Int.cast_ne_zero.mpr pivot
  field_simp
  ring

theorem injective (pivot : c last ≠ 0) (free : ¬ Planar c q) :
    Function.Injective (fun x : Box q => phi c (cast (index x))) := by
  intro x y e
  apply diff_eq
  by_contra nz
  apply free
  apply line pivot nz (diff_small x y)
  rw [diff_phi, sub_eq_zero]
  exact e

theorem cardinal (pivot : c last ≠ 0) (free : ¬ Planar c q) : (cube c q).card = q ^ 4 := by
  rw [cube, Finset.card_image_of_injective _ (injective pivot free)]
  simp

theorem plane (pivot : c last ≠ 0) (hu : ∀ j, (u j).natAbs ≤ q)
    (hv : ∀ j, (v j).natAbs ≤ q) (uz : u last = 0) (un : u i.castSucc ≠ 0)
    (vz : v i.castSucc = 0) (nv : v ≠ 0)
    (dep : ∀ j, phi c (lift u) i * phi c (lift v) j = phi c (lift u) j * phi c (lift v) i) :
    Planar c q := by
  have rel (j : Fin 3) : u i.castSucc * v last * c j.castSucc =
      v last * c i.castSucc * u j.castSucc + u i.castSucc * c last * v j.castSucc := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    have e := dep j
    simp only [phi_apply, lift, uz, vz, Int.cast_zero, mul_zero, zero_div, sub_zero] at e
    have nz : (c last : ℚ) ≠ 0 := Int.cast_ne_zero.mpr pivot
    field_simp at e
    linear_combination -e
  have nz : v last ≠ 0 := by
    intro bad
    apply nv
    apply funext
    refine Fin.lastCases bad fun j => ?_
    have t := rel j
    rw [bad, mul_zero, zero_mul, zero_mul, zero_mul, zero_add] at t
    exact (mul_eq_zero.mp t.symm).resolve_left (mul_ne_zero un pivot)
  refine ⟨u, v, v last, u i.castSucc, u i.castSucc * v last, i.castSucc, last,
    mul_ne_zero un nz, hu, hv, hv _, hu _, ?_⟩
  refine Fin.lastCases ?_ rel
  rw [uz]
  ring

theorem spread (pivot : c last ≠ 0) (free : ¬ Planar c q) (big : d < q ^ 3) :
    Spread (cube c q) d := by
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at big
  have inj := injective pivot free
  intro w
  by_contra bad
  have face (k : Fin 4) : ∃ u : Quad, u ≠ 0 ∧ (∀ j, (u j).natAbs ≤ q) ∧ u k = 0 ∧
      ∃ t : ℚ, phi c (lift u) = t • w := by
    let f (p : Face q) := phi c (cast (index (includeFace hq k p)))
    have fi : Function.Injective f := inj.comp (include_injective hq k)
    by_contra no
    apply bad
    refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · rw [Finset.card_image_of_injective _ fi]
      simpa [Face] using big
    intro a ha b hb t eq
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
    by_contra ne
    apply no
    refine ⟨diff (includeFace hq k x) (includeFace hq k y), ?_, diff_small _ _, ?_, t, ?_⟩
    · exact fun h => ne (congrArg f (include_injective hq k (diff_eq h)))
    · simp only [diff, includeFace, Fin.insertNth_apply_same, sub_self]
    rw [diff_phi]
    exact eq
  obtain ⟨u, nu, hu, uz, t, h⟩ := face last
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, u i.castSucc ≠ 0 := by
    by_contra! z
    exact nu (funext (Fin.lastCases uz z))
  obtain ⟨v, nv, hv, vz, s, g⟩ := face i.castSucc
  apply free
  apply plane pivot hu hv uz hi vz nv
  intro j
  rw [h, g]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPlane
