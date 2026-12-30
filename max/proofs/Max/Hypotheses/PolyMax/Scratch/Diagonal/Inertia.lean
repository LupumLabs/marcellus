import Max.Hypotheses.PolyMax.Scratch.Diagonal.InertiaParity
import Max.Hypotheses.PolyMax.Scratch.Diagonal.InertiaRemainder

/-! # Both signs have unbounded index on the off-site domain

For the fixed two sites 0 and e₁ and any two nonzero strengths,
sampling both reflected points at each of n distinct radii yields
positive and negative subspaces of dimensions at least n−122.
The same sample witnesses both signs. In particular no bounded
number of linear constraints eliminates even one of the signs
uniformly on finite samples of this physical field.

The observations are unrestricted off-site points on a circle.
The sign classes of actual roots remain a separate question.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Inertia

open InertiaCircle InertiaFormula InertiaParity InertiaIndex
set_option autoImplicit false
noncomputable section

variable {J : Type*} [Fintype J] {q : Fin 2 → ℝ} {r : J → Radius}

def table (q : Fin 2 → ℝ) (r : J → Radius) (i j : J × Bool) :=
  Roots.kernel p q (sample (pair r i)) (sample (pair r j))

theorem both (h₀ : q 0 ≠ 0) (h₁ : q 1 ≠ 0) (inj : Function.Injective r) :
    AtLeast (Fintype.card J - 122) (table q r) 1 ∧
    AtLeast (Fintype.card J - 122) (table q r) (-1) := by
  let w := q 0 * (q 1)^2
  have hw : w ≠ 0 := mul_ne_zero h₀ (pow_ne_zero _ h₁)
  have cost := Separation.precomp (InertiaRemainder.cost q) (pair r) (pair r)
  have eq (i j : J × Bool) : table q r i j =
      correction q (pair r i) (pair r j) + principal r w i j :=
    decompose _ _ _
  obtain ⟨c,d,pos,neg⟩ := directions inj hw
  constructor
  · exact transfer eq cost (lift c) (lift_inj c) fun v nz => by simpa using pos v nz
  exact transfer eq cost (lift d) (lift_inj d) fun v nz => by simpa using neg v nz

abbrev Size (n : ℕ) := Fin (n+122) × Bool

theorem witness (h₀ : q 0 ≠ 0) (h₁ : q 1 ≠ 0) (n : ℕ) :
    ∃ z : Size n → Roots.Domain p, Function.Injective z ∧
      AtLeast n (fun i j => Roots.kernel p q (z i) (z j)) 1 ∧
      AtLeast n (fun i j => Roots.kernel p q (z i) (z j)) (-1) := by
  letI : Infinite Radius := Set.Ioo.infinite (by norm_num : (0:ℝ) < 2)
  let r (i : Fin (n+122)) : Radius := Infinite.natEmbedding Radius i.val
  have inj : Function.Injective r := (Infinite.natEmbedding Radius).injective.comp Fin.val_injective
  refine ⟨sample ∘ pair r,sample_inj.comp (pair_inj inj),?_⟩
  change AtLeast n (table q r) 1 ∧ AtLeast n (table q r) (-1)
  simpa only [Fintype.card_fin,Nat.add_sub_cancel] using both h₀ h₁ inj

theorem obstruction (h₀ : q 0 ≠ 0) (h₁ : q 1 ≠ 0) (k : ℕ) :
    ∃ z : Size (k+1) → Roots.Domain p, Function.Injective z ∧
      ∀ g : (Size (k+1) → ℝ) →ₗ[ℝ] (Fin k → ℝ),
        (∃ v, g v = 0 ∧ 0 < form (fun i j => Roots.kernel p q (z i) (z j)) v) ∧
        (∃ v, g v = 0 ∧ form (fun i j => Roots.kernel p q (z i) (z j)) v < 0) := by
  obtain ⟨z,inj,pos,neg⟩ := witness h₀ h₁ (k+1)
  refine ⟨z,inj,fun g => ⟨?_,?_⟩⟩
  · by_contra! h
    exact Nat.not_succ_le_self k (features pos g fun v hz => by simpa using h v hz)
  by_contra! h
  exact Nat.not_succ_le_self k (features neg g fun v hz => by simpa using h v hz)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Inertia
