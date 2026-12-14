import Max.Arithmetic.DyadicBoundaryNewton
import Max.Arithmetic.DyadicMinor

/-!. Blockwise dominance of the competing slope at depth twelve. -/

namespace Max.Arithmetic.DyadicBoundary

open DyadicBlock DyadicExchange DyadicFrontier Matrix

set_option autoImplicit false

variable {n k : ℕ} {U : ℤ}

private lemma interior (n : ℕ) :
    (∏ i : Core n, pivot i) = (2 : ℤ)^(8*(n-2) + 17*(n-4)) := by
  rw [pow_add, pow_mul, pow_mul, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp [pivot]

private lemma power (a : ℕ) :
    emultiplicity (2 : ℤ) (2 ^ a) = (a : ℕ∞) := by
  rw [← depth_eq]
  exact (depth_iff _ _).mpr ⟨1, odd_one, (mul_one _).symm⟩

/-- Exact full-minor reduction, including the two short orders. In the stable
range n ≥ 4, the tail has two linear rows and four quadratic rows. -/
theorem boundary_iff (hn : 2 ≤ n) (hu : depth (U - 1) = 12) :
    Bound n (unit 81 U) k ↔ ∀ f : Tail n → Fin 12,
      (2 : ℤ)^(k - 12*n - 3*factorialSum n - (8*(n-2) + 17*(n-4))) ∣
        ((matrix n).submatrix row f).det := by
  let e : Rows n ≃ Index n := Fintype.equivOfCardEq (by
    simp only [Rows, Core, Tail, Index, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega)
  let d := (2 : ℤ)^(k - 12*n - 3*factorialSum n)
  let M (x z : Rows n → ℕ) := Matrix.of fun i j =>
    newton (order n) (coefficients n) (x j) (z j) i
  have step (x z : Index n → ℕ) :
      d ∣ (normalized x z).det ↔ d ∣ (M (x ∘ e) (z ∘ e)).det := by
    apply rows_iff e
    intro S
    simpa only [M, normalized, Matrix.of_apply,
      newton_clean hn (x ∘ e) (z ∘ e)] using! clean_iff S hn (x ∘ e) (z ∘ e)
  have transfer : Bound n (unit 81 U) k ↔ ∀ x z, d ∣ (M x z).det := by
    rw [normalized_iff hu]
    constructor
    · intro h x z
      simpa [Function.comp_assoc] using
        (step _ _).mp (h (x ∘ e.symm) (z ∘ e.symm))
    · exact fun h x z => (step x z).mpr (h _ _)
  rw [transfer]
  unfold M
  rw [newton_iff _ (order_injective hn), coefficients, diagonal_iff, interior]
  exact forall_congr' fun _ => scale_iff (power _) _ _

/-- The padding rows go immediately before the true quadratic rows. -/
noncomputable def pad (hn : 2 ≤ n) : Fin (4 - n) ⊕ Tail n ≃ Fin 6 :=
  Equiv.ofBijective (Sum.elim (fun i => ⟨2 + i.val, by omega⟩) row) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro (a | a | a) (b | b | b) h <;>
        simp only [Sum.elim_inl, Sum.elim_inr, row, Fin.ext_iff, Sum.inl.injEq,
          Sum.inr.injEq, reduceCtorEq] at h ⊢ <;> omega
    · simp only [Tail, Fintype.card_sum, Fintype.card_fin]
      omega)

/-- A short block is completed with distinct second-difference columns.
They vanish on all actual rows and cost exactly 17 bits each. -/
theorem padded (hn : 2 ≤ n) (g : Tail n → Fin 12) :
    ∃ f : Fin 6 → Fin 12, ((matrix n).submatrix id f).det =
      (2 : ℤ)^(17*(4-n)) * ((matrix n).submatrix row g).det := by
  let e := pad hn
  let col : Fin (4-n) → Fin 12 := fun i => ⟨8+i.val, by omega⟩
  let f := Sum.elim col g ∘ e.symm
  refine ⟨f, ?_⟩
  have sparse (a : Fin 6) (b : Fin 4) :
      matrix n a ⟨8 + b.val, by omega⟩ = if a.val = 2 + b.val then 131072 else 0 := by
    fin_cases a <;> fin_cases b <;> rfl
  have last (a : Fin 6) (b : Fin (4-n)) :
      matrix n a (col b) = if a.val = 2 + b.val then 131072 else 0 :=
    sparse a ⟨b.val, by omega⟩
  have top (a b : Fin (4-n)) :
      matrix n (e (.inl a)) (col b) = if a = b then 131072 else 0 := by
    simp only [last, show (e (.inl a)).val = 2 + a.val from rfl, Nat.add_right_inj, Fin.ext_iff]
  have bot (a : Tail n) (b : Fin (4-n)) : matrix n (row a) (col b) = 0 := by
    rw [last, if_neg]
    rcases a with i | i <;> simp only [row] <;> omega
  let C := Matrix.of fun (a : Fin (4-n)) (b : Tail n) => matrix n (e (.inl a)) (g b)
  have eq : ((matrix n).submatrix id f).submatrix e e =
      fromBlocks (diagonal (fun _ : Fin (4-n) => 131072)) C 0 ((matrix n).submatrix row g) := by
    ext (i | i) (j | j) <;>
      simp only [submatrix_apply, id_eq, f, Function.comp_apply, Equiv.symm_apply_apply,
        Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, diagonal_apply, top, Matrix.zero_apply]
    · rfl
    · exact bot _ _
    · rfl
  rw [← det_submatrix_equiv_self e, eq, det_fromBlocks_zero₂₁, det_diagonal, pow_mul]
  simp

/-- Every primitive integer block at slope 81 contains the affine
divisor at slope nine. The perturbation is fixed across all columns. -/
theorem lower (hn : 1 ≤ n) (hu : depth (U - 1) = 12)
    (h : k + gain n 9 ≤ constantDepth n 12) : Bound n (unit 81 U) k := by
  rcases hn.eq_or_lt with rfl | hn
  · have hg : depth (81 - 1) = ((4 : ℕ) : ℕ∞) :=
      (depth_iff _ _).mpr ⟨5, by decide, by decide⟩
    have hm : U ≡ 1 [ZMOD 2^4] := by
      apply Int.ModEq.symm
      rw [Int.modEq_iff_dvd, pow_dvd_iff_le_emultiplicity, ← depth_eq, hu]
      decide
    rw [one (by decide : 2 ≤ 4) (by decide) hm (.inl hg)]
    simp [gain, constantDepth, factorialSum] at h
    omega
  · rw [boundary_iff hn hu]
    intro g
    obtain ⟨f, eq⟩ := padded hn g
    have hm := matrix_lower hn f
    rw [eq, scale_iff (power _)] at hm
    unfold constantDepth at h
    exact (pow_dvd_pow (2 : ℤ) (by omega)).trans hm

end Max.Arithmetic.DyadicBoundary
