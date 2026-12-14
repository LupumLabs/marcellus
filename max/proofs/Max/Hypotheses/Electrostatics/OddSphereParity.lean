import Max.Hypotheses.Electrostatics.SphereSampling

/-! # Parity of spherical polynomials

The summand with the parity of the degree has triangular dimension.
The other summand already occurs one degree lower.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial

set_option autoImplicit false
noncomputable section

open Module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}

variable (V) in
/-- Degree at most `m`, with the antipodal parity of degree `m`. -/
def parity (m : ℕ) : Submodule ℝ ({x : V // ‖x‖ = 1} → ℝ) where
  carrier := {f | f ∈ restrictions V m ∧
    ∀ x : {x : V // ‖x‖ = 1}, f ⟨-x.val, (norm_neg _).trans x.property⟩ = (-1 : ℝ) ^ m * f x}
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro f g ⟨hf, ef⟩ ⟨hg, eg⟩
    exact ⟨Submodule.add_mem _ hf hg, fun x => by simp only [Pi.add_apply, ef, eg, mul_add]⟩
  smul_mem' := by
    rintro r f ⟨hf, ef⟩
    exact ⟨Submodule.smul_mem _ r hf, fun x => by
      simp only [Pi.smul_apply, smul_eq_mul, ef, mul_left_comm r]⟩

theorem parity_le : parity V m ≤ restrictions V m := fun _ h => h.1

private theorem split_parity {f : V → ℝ} (hf : f ∈ space V m) :
    ∃ a ∈ space V m, ∃ b ∈ space V (m - 1), (m = 0 → b = 0) ∧
      (∀ x, a (-x) = (-1 : ℝ) ^ m * a x) ∧
      (∀ x, b (-x) = -((-1 : ℝ) ^ m) * b x) ∧ a + b = f := by
  refine Submodule.pow_induction_on_left' (affine V)
    (C := fun n g _ => ∃ a ∈ space V n, ∃ b ∈ space V (n - 1), (n = 0 → b = 0) ∧
      (∀ x, a (-x) = (-1 : ℝ) ^ n * a x) ∧
      (∀ x, b (-x) = -((-1 : ℝ) ^ n) * b x) ∧ a + b = g) ?_ ?_ ?_ hf
  · intro r
    exact ⟨_, const_mem r, 0, Submodule.zero_mem _, fun _ => rfl, by simp, by simp,
      add_zero _⟩
  · rintro _ _ n _ _ ⟨a, ha, b, hb, bz, ea, eb, rfl⟩ ⟨c, hc, d, hd, dz, ec, ed, rfl⟩
    exact ⟨_, Submodule.add_mem _ ha hc, _, Submodule.add_mem _ hb hd,
      fun h => by simp [bz h, dz h], fun x => by simp [ea, ec, mul_add],
      fun x => by simp [eb, ed, mul_add], add_add_add_comm _ _ _ _⟩
  · rintro g hg n _ _ ⟨a, ha, b, hb, bz, ea, eb, rfl⟩
    obtain ⟨d, l, hl⟩ := mem_affine.mp hg
    have hlin : (l : V → ℝ) ∈ space V 1 := by
      rw [space_one]
      exact ⟨0, l, by simp⟩
    have hla : (l : V → ℝ) * a ∈ space V (n + 1) :=
      mono (by omega) (mul_mem hlin ha)
    have hlb : (l : V → ℝ) * b ∈ space V n := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [bz hn, mul_zero]
        exact Submodule.zero_mem _
      exact mono (by omega) (mul_mem hlin hb)
    refine ⟨_, Submodule.add_mem _ hla (Submodule.smul_mem _ d (mono (by omega) hb)),
      _, Submodule.add_mem _ hlb (Submodule.smul_mem _ d ha), by simp, ?_, ?_, ?_⟩
    · intro x
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, map_neg, ea, eb, pow_succ, smul_eq_mul]
      ring
    · intro x
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, map_neg, ea, eb, pow_succ, smul_eq_mul]
      ring
    · ext x
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hl]
      ring

theorem parity_sup (m : ℕ) :
    parity V (m + 1) ⊔ parity V m = restrictions V (m + 1) := by
  refine le_antisymm (sup_le parity_le (parity_le.trans
    (Submodule.map_mono (mono (Nat.le_succ m))))) ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨a, ha, b, hb, _, ea, eb, rfl⟩ := split_parity hf
  refine Submodule.mem_sup.mpr ⟨fun x => a x.val, ⟨⟨a, ha, rfl⟩, fun x => ea x.val⟩,
    fun x => b x.val, ⟨⟨b, hb, rfl⟩, fun x => ?_⟩, rfl⟩
  simpa [pow_succ] using eb x.val

theorem parity_disjoint (m : ℕ) :
    Disjoint (parity V (m + 1)) (parity V m) := by
  refine Submodule.disjoint_def.mpr ?_
  intro f hf hg
  ext x
  have h := (hf.2 x).symm.trans (hg.2 x)
  rw [pow_succ, mul_neg_one, neg_mul] at h
  exact (mul_eq_zero.mp (self_eq_neg.mp h.symm)).resolve_left (by simp)

variable [FiniteDimensional ℝ V]

/-- Twice the dimension, avoiding truncated division. -/
theorem parity_finrank (hV : finrank ℝ V = 3) (m : ℕ) :
    2 * finrank ℝ (parity V m) = (m + 1) * (m + 2) := by
  induction m with
  | zero =>
    have he : parity V 0 = restrictions V 0 := by
      refine le_antisymm parity_le ?_
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨a, ha, b, _, bz, ea, _, rfl⟩ := split_parity hf
      rw [bz rfl, add_zero]
      exact ⟨⟨a, ha, rfl⟩, fun x => ea x.val⟩
    rw [he, restrictions_finrank hV]
    decide
  | succ m ih =>
    haveI finite (n : ℕ) : FiniteDimensional ℝ (parity V n) := by
      haveI := (restrictions_dimension hV n).1
      exact Submodule.finiteDimensional_of_le parity_le
    have h := Submodule.finrank_sup_add_finrank_inf_eq (parity V (m + 1)) (parity V m)
    rw [parity_sup, disjoint_iff.mp (parity_disjoint _), finrank_bot, add_zero,
      restrictions_finrank hV] at h
    change 2 * finrank ℝ (parity V (m + 1)) = (m + 1 + 1) * (m + 1 + 2)
    nlinarith

end
end Max.Hypotheses.Electrostatics.SpherePolynomial
