import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixHeight
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixFace

/-! # The scalar projection test on the four-cube

A small scalar image forces a collision in every two-coordinate square.
The coordinate paired with the nonzero pivot determines a ratio with
small numerator and denominator. The height lemma then produces a
nonzero orthogonal relation. Together with the face test this proves
all additive hypotheses for the interpolation minor.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixWidth

open SixDegree SixProjection SixFactors

set_option autoImplicit false
noncomputable section

variable {c : Quad} {q d : ℕ} {i p : Fin 4} {w : Vector →ₗ[ℚ] ℚ}

def unit (j : Fin 4) : Vector := Pi.single j 1

theorem expand (w : Vector →ₗ[ℚ] ℚ) (v : Vector) :
    ∑ i, w (unit i) * v i = w v := by
  have eq : ∑ i, v i • unit i = v := by
    ext j
    simp [Finset.sum_apply, unit, Pi.single_apply, mul_ite]
  conv_rhs => rw [← eq, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]

def block (hq : 0 < q) (i p : Fin 4) (x : Fin q × Fin q) : Box q :=
  fun j => if j = i then x.1 else if j = p then x.2 else ⟨0, hq⟩

theorem split (hq : 0 < q) (ne : i ≠ p) (x : Fin q × Fin q) :
    cast (index (block hq i p x)) = (x.1.val : ℚ) • unit i + (x.2.val : ℚ) • unit p := by
  ext j
  by_cases e : j = i
  · subst j
    simp [block, SixProjection.cast, index, unit, ne]
  by_cases h : j = p
  · subst j
    simp [block, SixProjection.cast, index, unit, e]
  simp [block, SixProjection.cast, index, unit, e, h]

theorem difference_bound (x y : Fin q) : ((x.val : ℤ) - y.val).natAbs ≤ q := by
  have := x.isLt
  have := y.isLt
  omega

theorem ratio (nz : w (unit p) ≠ 0) (ne : i ≠ p)
    (small : (Finset.univ.image (fun x : Box q => w (cast (index x)))).card < q * q) :
    ∃ d b : ℤ, d ≠ 0 ∧ d.natAbs ≤ q ∧ b.natAbs ≤ q ∧
      d * w (unit i) = b * w (unit p) := by
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at small
  let v (x : Fin q × Fin q) := w (cast (index (block hq i p x)))
  have le : (Finset.univ.image v).card < (Finset.univ : Finset (Fin q × Fin q)).card := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    refine lt_of_le_of_lt (Finset.card_le_card ?_) small
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  obtain ⟨x, _, y, _, diff, eq⟩ := Finset.exists_ne_map_eq_of_card_image_lt le
  simp only [v, split hq ne, map_add, map_smul, smul_eq_mul] at eq
  refine ⟨(x.1.val : ℤ) - y.1.val, (y.2.val : ℤ) - x.2.val, ?_,
    difference_bound _ _, difference_bound _ _, ?_⟩
  · intro z
    have first : x.1 = y.1 := Fin.ext (Int.natCast_inj.mp (sub_eq_zero.mp z))
    rw [first, add_right_inj] at eq
    exact diff (Prod.ext first (Fin.ext (Nat.cast_inj.mp (mul_right_cancel₀ nz eq))))
  push_cast
  linarith only [eq]

theorem wide (pivot : c last ≠ 0) (free : ¬ Short c (q ^ 3)) (big : d < q * q) :
    Wide (cube c q) d := by
  intro f nf
  let w := f.comp (phi c)
  have some : ∃ p, w (unit p) ≠ 0 := by
    by_contra! zero
    apply nf
    apply LinearMap.ext; intro x
    obtain ⟨v, rfl⟩ := phi_surjective c x
    change w v = 0
    rw [← expand]
    simp [zero]
  obtain ⟨p, nz⟩ := some
  have vanish : ∑ i, w (unit i) * c i = 0 := by
    change ∑ i, w (unit i) * lift c i = 0
    rw [expand, LinearMap.comp_apply, phi_zero pivot, map_zero]
  by_contra! small
  rw [cube, Finset.image_image] at small
  exact free (SixHeight.clear (w := fun i => w (unit i)) nz vanish
    (fun _ ne => ratio nz ne (small.trans_lt big)))

theorem large (pivot : c last ≠ 0) (free : ¬ Short c (q ^ 3))
    (h₂ : d < q ^ 2) (h₃ : d ^ 2 < q ^ 3) (h₄ : d ^ 3 < q ^ 4) :
    SixGroup.Large d (cube c q) (cube c q) (cube c q) := by
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at h₂
  refine ⟨wide pivot free (by simpa [sq] using h₂),
    SixFace.spread pivot free ?_ h₃, ?_, zero_mem _ hq, zero_mem _ hq⟩
  · rw [← sq]; exact Nat.pow_le_pow_right hq (by decide)
  rw [cardinal pivot free (Nat.le_self_pow (by decide : 3 ≠ 0) q)]
  exact h₄

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixWidth
