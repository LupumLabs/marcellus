import Max.Arithmetic.DyadicJetQuotient

/-! Residues of rationals integral at two, including the unit ideal. -/

namespace Max.Arithmetic.DyadicJetCard

open DyadicJetIntegral DyadicJetQuotient

set_option autoImplicit false

private theorem coprime (x : R) (s : ℕ) : (x : ℚ).den.Coprime (2^s) := by
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  rw [Nat.prime_two.coprime_iff_not_dvd]
  intro h
  have pos := (dvd_iff_padicValNat_ne_zero (x : ℚ).den_ne_zero).mp h
  have ge : 0 ≤ padicValRat 2 (x : ℚ) := x.property
  rw [padicValRat_def, padicValInt] at ge
  have num : 2 ∣ (x : ℚ).num.natAbs := dvd_of_one_le_padicValNat (by omega)
  exact (by decide : (2 : ℕ) ≠ 1) (((x : ℚ).reduced.of_dvd_left num).eq_one_of_dvd h)

private theorem characteristic (s : ℕ) :
    CharP (R ⧸ Ideal.span {(2 : R)^s}) (2^s) := by
  constructor
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have ne : ((n : R) : ℚ) ≠ 0 := by simp [hn]
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(2 : R)^s})) n,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_dvd_iff ne,
    Nat.pow_dvd_iff_le_padicValNat (by decide) hn]
  simp [padicValRat.of_nat]

/-- The integer residues exhaust the quotient because every reduced
denominator maps to a unit. -/
noncomputable def residues (s : ℕ) : ZMod (2^s) ≃+* (R ⧸ Ideal.span {(2 : R)^s}) := by
  let I := Ideal.span {(2 : R)^s}
  letI := characteristic s
  let f := ZMod.castHom (dvd_refl (2^s)) (R ⧸ I)
  refine RingEquiv.ofBijective f ⟨ZMod.castHom_injective _, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  let u := ZMod.unitOfCoprime (x : ℚ).den (coprime x s)
  have hu : f u.val = ((x : ℚ).den : R ⧸ I) := by
    rw [show u.val = _ from ZMod.coe_unitOfCoprime _ _, map_natCast]
  have eq : x * ((x : ℚ).den : R) = ((x : ℚ).num : R) := by
    apply Subtype.ext
    simp
  refine ⟨((x : ℚ).num : ZMod (2^s)) * u⁻¹.val, ?_⟩
  apply (u.isUnit.map f).mul_right_cancel
  rw [← map_mul, mul_assoc, show u⁻¹.val * u.val = 1 from u.inv_val, mul_one, map_intCast, hu,
    ← map_natCast (Ideal.Quotient.mk I), ← map_mul, eq, map_intCast]

theorem card (s : ℕ) : Nat.card (R ⧸ Ideal.span {(2 : R)^s}) = 2^s := by
  rw [← Nat.card_congr (residues s).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

end Max.Arithmetic.DyadicJetCard
