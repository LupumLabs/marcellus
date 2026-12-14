import Max.Arithmetic.DyadicJetMarked
import Max.Arithmetic.DyadicIndexThree

/-!
#. A shared column in two denominator images

Use the two scalar images modulo their respective integral lattices.
A single extra generator has the larger of its two projected orders.
The order-three control compares the marked quotient with the raw grid.
-/

namespace Max.Arithmetic.DyadicJetShared

open DyadicJetIntegral DyadicJetMarked DyadicJetSpectrum DyadicPencil.Evaluation
open DyadicIndex Submodule

set_option autoImplicit false

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private theorem divides {a b : R} (ha : (a : ℚ) ≠ 0) (hb : (b : ℚ) ≠ 0)
    (h : padicValRat 2 (a : ℚ) ≤ padicValRat 2 (b : ℚ)) : a ∣ b := by
  have mem : (b : ℚ) / (a : ℚ) ∈ localRing := by
    change 0 ≤ padicValRat 2 ((b : ℚ) / (a : ℚ))
    rw [padicValRat.div hb ha]
    exact sub_nonneg.mpr h
  exact ⟨⟨_, mem⟩, Subtype.ext (mul_div_cancel₀ _ ha).symm⟩

private theorem nested (I J : Submodule R R) : I ≤ J ∨ J ≤ I := by
  by_contra! h
  obtain ⟨a, hai, haj⟩ := Set.not_subset.mp h.1
  obtain ⟨b, hbj, hbi⟩ := Set.not_subset.mp h.2
  have ha : (a : ℚ) ≠ 0 := fun e => haj ((show a = 0 from Subtype.ext e).symm ▸ J.zero_mem)
  have hb : (b : ℚ) ≠ 0 := fun e => hbi ((show b = 0 from Subtype.ext e).symm ▸ I.zero_mem)
  rcases le_total (padicValRat 2 (a : ℚ)) (padicValRat 2 (b : ℚ)) with le | le
  · obtain ⟨c, rfl⟩ := divides ha hb le
    exact hbi (mul_comm c a ▸ I.smul_mem c hai)
  · obtain ⟨c, rfl⟩ := divides hb ha le
    exact haj (mul_comm c b ▸ J.smul_mem c hbj)

/-- Scalars sending the additional generator into the old image. -/
noncomputable def relations (X : Submodule R M) (x : M) : Submodule R R :=
  X.comap (LinearMap.toSpanSingleton R M x)

theorem adjoin (X : Submodule R M) (x : M) :
    Nat.card ↥(X ⊔ R ∙ x) = Nat.card X * Nat.card (R ⧸ relations X x) := by
  let T := X ⊔ R ∙ x
  let q := X.mkQ.comp T.subtype
  let f := X.mkQ.comp (LinearMap.toSpanSingleton R M x)
  have h : q.range = f.range := by
    unfold q f
    rw [LinearMap.range_comp, range_subtype, LinearMap.range_comp]
    rw [show T = X ⊔ R ∙ x from rfl, Submodule.map_sup, mkQ_map_self, bot_sup_eq,
      LinearMap.span_singleton_eq_range]
  rw [card_eq_card_quotient_mul_card q.ker, Nat.card_congr q.quotKerEquivRange.toEquiv,
    h, ← Nat.card_congr f.quotKerEquivRange.toEquiv]
  have hk : q.ker = X.comap T.subtype := by
    unfold q
    rw [LinearMap.ker_comp, ker_mkQ]
  have hf : f.ker = relations X x := by
    unfold f relations
    rw [LinearMap.ker_comp, ker_mkQ]
  rw [hk, hf, Nat.card_congr (comapSubtypeEquivOfLe (show X ≤ T from le_sup_left)).toEquiv]

private theorem larger (I J : Submodule R R) [Finite (R ⧸ I)] [Finite (R ⧸ J)] :
    Nat.card (R ⧸ I ⊓ J) = max (Nat.card (R ⧸ I)) (Nat.card (R ⧸ J)) := by
  rcases nested I J with h | h
  · rw [inf_eq_left.mpr h, max_eq_left (Nat.card_le_card_of_surjective _ (factor_surjective h))]
  · rw [inf_eq_right.mpr h, max_eq_right (Nat.card_le_card_of_surjective _ (factor_surjective h))]

/-- The shared column may be assigned to either channel, taking the larger total.
Only the two projected classes must have finite order. -/
theorem shared (X : Submodule R M) (Y : Submodule R N) (x : M) (y : N)
    [Finite (R ⧸ relations X x)] [Finite (R ⧸ relations Y y)] :
    Nat.card ↥(X.prod Y ⊔ R ∙ (x,y)) =
      max (Nat.card ↥(X ⊔ R ∙ x) * Nat.card Y) (Nat.card X * Nat.card ↥(Y ⊔ R ∙ y)) := by
  have rel : relations (X.prod Y) (x,y) = relations X x ⊓ relations Y y := by
    ext a
    rfl
  let e : ↥(X.prod Y) ≃ X × Y :=
    ⟨fun p => (⟨p.val.1, p.property.1⟩, ⟨p.val.2, p.property.2⟩),
      fun p => ⟨(p.1.val, p.2.val), p.1.property, p.2.property⟩, fun _ => rfl, fun _ => rfl⟩
  rw [adjoin, rel, larger, Nat.card_congr e, Nat.card_prod, adjoin, adjoin,
    ← Nat.mul_max_mul_left, mul_right_comm (Nat.card X) (Nat.card Y),
    mul_assoc (Nat.card X) (Nat.card Y)]

/-- Counting the linear image alone underestimates the raw loss by four.
The raw witness also rules out a higher universal depth. -/
theorem order_three :
    Nat.card (Polynomial R ⧸ kernel 3 4) = 2^50 ∧
    Sharp (Three.column .simple) (plateau 3 - 54) ∧
    Sharp Three.raw (plateau 3 - 54) ∧ ¬ Sharp Three.raw (plateau 3 - (loss 3 4).toNat) := by
  have p : plateau 3 = 93 := by decide +kernel
  have l : loss 3 4 = 50 := by decide +kernel
  rw [cardinality (by decide), p, show ((4 : ℕ) : ℤ) = 4 by rfl, l]
  refine ⟨rfl, Three.control.2.1, Three.raw_sharp.1, fun h => ?_⟩
  have eq := IsLeast.unique Three.raw_sharp.1 h
  exact (by decide : (39 : ℕ) ≠ 43) (congrArg ENat.toNat eq)

end Max.Arithmetic.DyadicJetShared
