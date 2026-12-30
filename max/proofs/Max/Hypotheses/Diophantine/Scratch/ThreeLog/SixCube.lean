import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixWidth

/-! # Interpolation minor on a projected four-cube

Use one coordinate line for the multiplicative nodes and three cubes
for the additive estimate. All selected exponent vectors have every
entry below 3q + L. The only alternative to the minor is a nonzero
integer relation orthogonal to the exponent vector of height at most q³.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixCube

open SixDegree SixProjection SixRows

set_option autoImplicit false
noncomputable section

variable {K L q : ℕ} {c : Quad} {γ : SixProjection.Vector}

def weight (γ : SixProjection.Vector) (m : Input) := ∏ i, γ i ^ m i

def line (j : Fin L) : Input := Pi.single 0 j.val

def point (c : Quad) (m : Input) := phi c (SixProjection.cast m)

theorem line_value (γ : SixProjection.Vector) (j : Fin L) : weight γ (line j) = γ 0 ^ j.val := by
  simp [weight, line, Pi.single_apply]

theorem positive (pos : ∀ j, 0 < γ j) (m : Input) : 0 < weight γ m :=
  Finset.prod_pos fun j _ => pow_pos (pos j) _

theorem point_add (c : Quad) (a b : Input) : point c (a + b) = point c a + point c b := by
  have e : SixProjection.cast (a + b) = SixProjection.cast a + SixProjection.cast b := by
    ext j
    simp [SixProjection.cast]
  rw [point, e, map_add]
  rfl

theorem weight_add (γ : SixProjection.Vector) (a b : Input) :
    weight γ (a + b) = weight γ a * weight γ b := by
  simp only [weight, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem inside (x y z : Box q) (j : Fin L) :
    ∃ b : Box (3 * q + L), index b = index z + index y + index x + line j := by
  let v := index z + index y + index x + line j
  have bound (i) : v i < 3 * q + L := by
    have a := (x i).isLt
    have b := (y i).isLt
    have d := (z i).isLt
    simp only [v, index, Pi.add_apply, line, Pi.single_apply]
    split <;> omega
  exact ⟨fun i => ⟨_, bound i⟩, rfl⟩

theorem covers (pos : ∀ j, 0 < γ j) (c : Quad) (q L : ℕ) :
    Covers (fun b : Box (3 * q + L) => point c (index b))
      (fun b => weight γ (index b)) (fun j : Fin L => point c (line j))
      (fun j => γ 0 ^ j.val) (cube c q) (cube c q) (cube c q) := by
  intro a ha b hb d hd
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hd
  let v := index z + index y + index x
  refine ⟨weight γ v, (positive pos _).ne', fun i => ?_⟩
  obtain ⟨b, eq⟩ := inside x y z i
  refine ⟨b, ?_, ?_⟩
  · simp only [eq, point_add]; rfl
  change weight γ (index b) = γ 0 ^ i.val * weight γ v
  rw [eq, weight_add, line_value, mul_comm]

def column (γ : SixProjection.Vector) (c : Quad) (m : Input) (r : Row K L) :=
  entry r (point c m) (weight γ m)

def Selected (K L q : ℕ) (γ : SixProjection.Vector) (c : Quad) : Prop :=
  ∃ e : Row K L ↪ Input, (∀ r i, e r i < 3 * q + L) ∧
    (Matrix.of fun r j => column γ c (e j) r).det ≠ 0

theorem determinant (pivot : c last ≠ 0) (free : ¬ Short c (q ^ 3)) (pos : ∀ j, 0 < γ j)
    (ne : γ 0 ≠ 1) (h₂ : L * (K - 1) < q ^ 2) (h₃ : (L * (K - 1)) ^ 2 < q ^ 3)
    (h₄ : (L * (K - 1)) ^ 3 < q ^ 4) : Selected K L q γ c := by
  have inj : Function.Injective (fun i : Fin L => γ 0 ^ i.val) :=
    (pow_right_injective₀ (pos 0) ne).comp Fin.val_injective
  obtain ⟨e, det⟩ := minor inj (fun i => pow_pos (pos 0) _)
    (SixWidth.large pivot free h₂ h₃ h₄) (covers pos c q L)
  have mon : Function.Injective (fun r => index (e r)) := by
    intro a b h
    apply e.injective
    exact funext fun i => Fin.ext (congrFun h i)
  exact ⟨⟨_, mon⟩, fun r i => (e r i).isLt, det⟩

theorem alternative (pivot : c last ≠ 0) (pos : ∀ j, 0 < γ j) (ne : γ 0 ≠ 1)
    (h₂ : L * (K - 1) < q ^ 2) (h₃ : (L * (K - 1)) ^ 2 < q ^ 3)
    (h₄ : (L * (K - 1)) ^ 3 < q ^ 4) : Selected K L q γ c ∨ Short c (q ^ 3) :=
  or_iff_not_imp_right.mpr fun free => determinant pivot free pos ne h₂ h₃ h₄

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixCube
