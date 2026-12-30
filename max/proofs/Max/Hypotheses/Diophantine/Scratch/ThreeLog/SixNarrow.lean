import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixFour
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixThree

/-! # A sharper bound for narrow projections of a four-cube

Two coordinate faces sharing a nonzero coefficient suffice. The primitive
triple on either face has height at most D/q by the integral projection
bound. Cross-multiplication gives one common four-variable vector of
height at most (D/q)². No lower bound on a nonzero rational coefficient
is required.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixNarrow

open Max.Arithmetic.CubeProjectionAndThreeLogSchedule
open SixProjection SixWidth SixFactors

set_option autoImplicit false
noncomputable section

variable {c : Quad} {q d N : ℕ} {i p k l : Fin 4} {w : Vector →ₗ[ℚ] ℚ}

theorem face (hq : 0 < q) (w : Vector →ₗ[ℚ] ℚ) (k : Fin 4)
    (a : Pullback.Triple) (t : ℚ) (ht : 0 < t)
    (eq : ∀ j, w (unit (k.succAbove j)) = t * (a j : ℚ)) :
    ((cubeSet q).image (dotCube a)).card ≤
      (Finset.univ.image (fun x : Box q => w (cast (index x)))).card := by
  let f (z : ℤ) := t * (z : ℚ)
  have inj : Function.Injective f :=
    fun _ _ h => Int.cast_injective (mul_left_cancel₀ ht.ne' h)
  rw [← Finset.card_image_of_injective _ inj]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨⟨r,j,u⟩, h, rfl⟩ := Finset.mem_image.mp hm
  simp only [cubeSet, Finset.mem_product, Finset.mem_range] at h
  let x : SixFace.Face q := ![⟨r, h.1⟩, ⟨j, h.2.1⟩, ⟨u, h.2.2⟩]
  refine Finset.mem_image.mpr ⟨SixFace.includeFace hq k x, Finset.mem_univ _, ?_⟩
  rw [← expand, Fin.sum_univ_succAbove _ k, Fin.sum_univ_three]
  simp [SixFace.includeFace, index, SixProjection.cast, Fin.insertNth_apply_succAbove,
    Fin.insertNth_apply_same, eq, x, f, dotCube]
  ring

theorem restrict (nz : w (unit p) ≠ 0) (ne : p ≠ k)
    (small : (Finset.univ.image (fun x : Box q => w (cast (index x)))).card ≤ d)
    (big : d < q * q) (le : ∀ A : ℕ, A * q ≤ d → A ≤ N) :
    ∃ (a : Quad) (t : ℚ), 0 < t ∧ (∀ j, (a j).natAbs ≤ N) ∧
      ∀ j ≠ k, w (unit j) = t * (a j : ℚ) := by
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at big
  have hn : (fun j => w (unit (k.succAbove j))) ≠ 0 := by
    intro bad
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq ne
    exact nz (by rw [← hj]; exact congrFun bad j)
  obtain ⟨a, prim, t, ht, eq⟩ := Pullback.normalize hn
  have h := (face hq w k a t ht eq).trans small
  have size := Schedule.size (le _ (cube_projection_short_relation q d a prim h big))
  refine ⟨k.insertNth (α := fun _ => ℤ) 0 a, t, ht, ?_, ?_⟩
  · intro j
    by_cases e : j = k
    · simp [e]
    obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq e
    simpa only [Fin.insertNth_apply_succAbove] using size u
  intro j e
  obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq e
  simpa only [Fin.insertNth_apply_succAbove] using eq u

theorem glue (nz : w (unit p) ≠ 0) (pk : p ≠ k) (pl : p ≠ l) (kl : k ≠ l)
    (h : ∀ z ≠ p, ∃ (a : Quad) (t : ℚ), 0 < t ∧ (∀ j, (a j).natAbs ≤ N) ∧
      ∀ j ≠ z, w (unit j) = t * (a j : ℚ)) :
    ∃ (b : Quad) (u : ℚ), u ≠ 0 ∧ (∀ j, (b j).natAbs ≤ N ^ 2) ∧
      ∀ j, w (unit j) = u * (b j : ℚ) := by
  obtain ⟨a,t,ht,ha,ea⟩ := h k pk.symm
  obtain ⟨b,s,_,hb,eb⟩ := h l pl.symm
  have e := (ea p pk).symm.trans (eb p pl)
  have nb : (b p : ℚ) ≠ 0 := fun z => nz (by rw [eb p pl,z,mul_zero])
  refine ⟨fun j => if j = k then b j * a p else a j * b p,
    t / b p, div_ne_zero ht.ne' nb, ?_, ?_⟩
  · intro j
    dsimp only
    split <;> rw [Int.natAbs_mul, sq]
    · exact Nat.mul_le_mul (hb _) (ha _)
    exact Nat.mul_le_mul (ha _) (hb _)
  intro j
  dsimp only
  split
  · rename_i je
    subst j
    rw [eb k kl, Int.cast_mul]
    field_simp
    linear_combination -(b k : ℚ) * e
  rename_i je
  rw [ea j je, Int.cast_mul]
  field_simp

theorem wide (pivot : c last ≠ 0) (big : d < q * q) (le : ∀ A : ℕ, A * q ≤ d → A ≤ N)
    (free : ¬ Short c (N ^ 2)) : Wide (cube c q) d := by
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
  by_contra! small
  rw [cube, Finset.image_image] at small
  have ne : p.succAbove 0 ≠ p.succAbove 1 :=
    Fin.succAbove_right_injective.ne (by decide)
  obtain ⟨a,t,nt,size,eq⟩ := glue nz (p.succAbove_ne 0).symm (p.succAbove_ne 1).symm ne
    (fun _ h => restrict nz h.symm small big le)
  apply free
  refine ⟨a, ?_, ?_, size⟩
  · intro e
    exact nz (by rw [eq p, e, Pi.zero_apply, Int.cast_zero, mul_zero])
  have vanish : ∑ i, w (unit i) * (c i : ℚ) = 0 := by
    change ∑ i, w (unit i) * lift c i = 0
    rw [expand, LinearMap.comp_apply, phi_zero pivot, map_zero]
  unfold Relation
  apply Int.cast_injective (α := ℚ)
  apply mul_left_cancel₀ nt
  simp only [Int.cast_sum, Finset.mul_sum, Int.cast_mul, ← mul_assoc, ← eq, Int.cast_zero,
    mul_zero]
  exact vanish

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixNarrow
