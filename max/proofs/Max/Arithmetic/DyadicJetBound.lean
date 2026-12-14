import Max.Arithmetic.DyadicJetMinors

/-!. Bound the common determinant depth from above by leaving the
top two derivative orders free and using vertical triples below them. -/

namespace Max.Arithmetic.DyadicBlock

open Matrix DyadicJet DyadicFrontier DyadicExchange

set_option autoImplicit false

variable {n V k : ℕ} {U : ℤ}

private def lower (m : ℕ) (U : ℤ) : Matrix (Index m) (Index m) ℤ :=
  Matrix.of fun i j => jet U i.1.val j.1.val j.2.val i.2

private lemma lower_det (m : ℕ) (U : ℤ) :
    (lower m U).det = (U * (U + 1) * (U - 1) ^ 3) ^ m := by
  have ht : (lower m U).BlockTriangular Prod.fst := by
    intro i j h
    simp [lower, jet, Nat.choose_eq_zero_of_lt (show j.1.val < i.1.val from h)]
  rw [ht.det_fintype]
  suffices (∏ q, ((lower m U).toSquareBlock Prod.fst q).det) =
      ∏ _i : Fin m, U * (U + 1) * (U - 1) ^ 3 by simpa using this
  apply Finset.prod_congr rfl
  intro q _
  let e : Fin 3 ≃ {i : Index m // i.1 = q} := {
    toFun := fun l => ⟨(q, l), rfl⟩
    invFun := fun i => i.val.2
    left_inv := fun _ => rfl
    right_inv := by rintro ⟨⟨i, l⟩, hi⟩; change i = q at hi; subst i; rfl }
  rw [← det_submatrix_equiv_self e]
  change (Matrix.of fun i j : Fin 3 => jet U q.val q.val j.val i).det = _
  simp [det_fin_three, jet]
  ring

private def splitOrders (m : ℕ) : Index m ⊕ Top ≃ Index (m + 2) :=
  (Equiv.sumProdDistrib _ _ _).symm.trans (finSumFinEquiv.prodCongr (Equiv.refl _))

/-- Completing a minor by lower orders costs exactly one vertical
Vandermonde per order. No condition on the new columns is needed. -/
private lemma complete (m : ℕ) (U : ℤ) (x z : Top → ℕ) :
    ∃ X Z : Index (m + 2) → ℕ,
      (Matrix.of fun i j : Index (m + 2) => jet U i.1.val (X j) (Z j) i.2).det =
        (U * (U + 1) * (U - 1) ^ 3) ^ m *
        (Matrix.of fun i j : Top => jet U (m + i.1.val) (x j) (z j) i.2).det := by
  let e := splitOrders m
  let X := Sum.elim (fun j : Index m => j.1.val) x
  let Z := Sum.elim (fun j : Index m => j.2.val) z
  refine ⟨X ∘ e.symm, Z ∘ e.symm, ?_⟩
  rw [← det_submatrix_equiv_self e, ← lower_det]
  let B := Matrix.of fun (i : Index m) (j : Top) => jet U i.1.val (x j) (z j) i.2
  rw [← det_fromBlocks_zero₂₁ _ B]
  congr 1
  ext (i | i) (j | j) <;>
    simp only [submatrix_apply, of_apply, Function.comp_apply, Equiv.symm_apply_apply]
  · rfl
  · rfl
  · change jet U (m + i.1.val) j.1.val j.2.val i.2 = 0
    simp [jet, Nat.choose_eq_zero_of_lt (show j.1.val < m + i.1.val by omega)]
  · rfl

/-- The affine profile is always an upper bound on the common depth
at slope nine, even when projective linearization is impossible. -/
theorem nine_upper (hn : 1 ≤ n) (hv : 4 ≤ V) (hu : depth (U - 1) = V)
    (h : Bound n (unit 9 U) k) :
    k + gain n (V - 3) ≤ constantDepth n V := by
  rcases hn.eq_or_lt with rfl | hn
  · have hU : U ≡ 1 [ZMOD 2 ^ 3] := by
      apply Int.ModEq.symm
      rw [Int.modEq_iff_dvd, pow_dvd_iff_le_emultiplicity, ← depth_eq, hu, ENat.coe_le_coe]
      omega
    have h9 : depth ((9 : ℤ) - 1) = ((3 : ℕ) : ℕ∞) := by
      rw [depth_eq, emultiplicity_eq_coe]
      decide
    have le := (one (g := 9) (by decide : 2 ≤ 3) (by decide) hU (.inl h9)).mp h
    simp [constantDepth, factorialSum, gain, show V - 3 ≠ 0 by omega]
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n from hn)
  obtain ⟨x, z, ht⟩ := witness (U := U) (by omega : 2 ≤ m + 2) hv ((depth_eq _).symm.trans hu)
  rw [Nat.add_sub_cancel] at ht
  obtain ⟨X, Z, he⟩ := complete m U x z
  have hd := DyadicJet.transfer h X Z
  have hp := DyadicThreeNodes.powers (by omega : 2 ≤ V) hu
  rw [depth_eq] at hp
  rw [he, pow_dvd_iff_le_emultiplicity, emultiplicity_mul Int.prime_two,
    emultiplicity_pow Int.prime_two, hp, ← ENat.coe_mul] at hd
  have le := add_le_add_left hd (gain (m + 2) (V - 3) : ℕ∞)
  rw [add_assoc] at le
  have hle := le.trans (add_le_add_right ht _)
  rw [← ENat.coe_add, ← ENat.coe_add, ENat.coe_le_coe] at hle
  rw [constantDepth, Nat.add_mul (m) 2]
  omega

end Max.Arithmetic.DyadicBlock
