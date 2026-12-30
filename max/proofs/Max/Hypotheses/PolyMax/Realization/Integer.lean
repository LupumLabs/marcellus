import Max.Hypotheses.PolyMax.Realization.Lattice

/-! # Exact integer models of rational root counts

A valid certificate witnesses any requested lower bound on the number of
roots. Common dilations retain additional information about the full system,
including the exact count, global regularity and signs.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics

set_option autoImplicit false

variable {N m : ℕ} {p : Fin N → Space} {q : Fin N → ℝ}

/-- The certificate is valid, and its data are obtained by changing the
length and charge units by positive integer factors. -/
structure IntegerModel (C : Certificate N m) (p : Fin N → Space) (q : Fin N → ℝ) : Prop where
  valid : C.Valid
  scales : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
    latticeSite ∘ C.sites = (a : ℝ) • p ∧ (fun i => (C.charges i : ℝ)) = (b : ℝ) • q

private theorem select_regular (fin : {x | Equilibrium p q x}.Finite)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (lower : m ≤ {x | Equilibrium p q x}.ncard) :
    ∃ x : Fin m → Space, Function.Injective x ∧ ∀ j, Nondegenerate p q (x j) := by
  letI := fin.fintype
  obtain ⟨f⟩ : Nonempty (Fin m ↪ {x | Equilibrium p q x}) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, Set.fintypeCard_eq_ncard]
      exact lower)
  exact ⟨_, Subtype.val_injective.comp f.injective, fun j => reg _ (f j).property⟩

/-- An integral strength vector can be retained exactly, even when the
site coordinates require a large common dilation. -/
theorem integer_of_count_fixed [NeZero N] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (rp : ∃ v : Fin N → Fin 3 → ℚ, ∀ i j, (v i j : ℝ) = p i j)
    {c : Fin N → ℤ} (rq : (fun i => (c i : ℝ)) = q)
    (fin : {x | Equilibrium p q x}.Finite)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (lower : m ≤ {x | Equilibrium p q x}.ncard) :
    ∃ C : Certificate N m, IntegerModel C p q ∧ C.charges = c := by
  obtain ⟨_, inj, good⟩ := select_regular fin reg lower
  have eq : (fun i => (c i : ℝ)) = ((1 : ℕ) : ℝ) • q := by simpa using rq
  obtain ⟨C, a, valid, ha, sites, charges⟩ := lattice_certificate_at hp hq rp zero_lt_one eq inj good
  exact ⟨C, ⟨valid, a, 1, ha, zero_lt_one, sites, by rw [charges]; exact eq⟩, charges⟩

/-- Select any requested number of roots, then clear denominators once
for the whole configuration. -/
theorem integer_of_count [NeZero N] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (rp : ∃ v : Fin N → Fin 3 → ℚ, ∀ i j, (v i j : ℝ) = p i j)
    (rq : ∃ w : Fin N → ℚ, (fun i => (w i : ℝ)) = q)
    (fin : {x | Equilibrium p q x}.Finite)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (lower : m ≤ {x | Equilibrium p q x}.ncard) :
    ∃ C : Certificate N m, IntegerModel C p q := by
  obtain ⟨_, inj, good⟩ := select_regular fin reg lower
  obtain ⟨C, a, b, valid, scale⟩ := lattice_certificate hp hq rp rq inj good
  exact ⟨C, valid, a, b, scale⟩

namespace IntegerModel

variable {C : Certificate N m} (h : IntegerModel C p q)

include h

theorem finite (fin : {x | Equilibrium p q x}.Finite) :
    {x | Equilibrium (latticeSite ∘ C.sites) (fun i => (C.charges i : ℝ)) x}.Finite := by
  obtain ⟨a, b, ha, hb, sites, charges⟩ := h.scales
  rw [sites, charges]
  exact dilate_finite (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb).ne' fin

theorem regular (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    ∀ x, Equilibrium (latticeSite ∘ C.sites) (fun i => (C.charges i : ℝ)) x →
      Nondegenerate (latticeSite ∘ C.sites) (fun i => (C.charges i : ℝ)) x := by
  obtain ⟨a, b, ha, hb, sites, charges⟩ := h.scales
  rw [sites, charges]
  exact dilate_regular (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb).ne' reg

theorem count :
    {x | Equilibrium (latticeSite ∘ C.sites) (fun i => (C.charges i : ℝ)) x}.ncard =
      {x | Equilibrium p q x}.ncard := by
  obtain ⟨a, b, ha, hb, sites, charges⟩ := h.scales
  rw [sites, charges]
  exact dilate_count (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb).ne'

theorem mass (nz : ∑ i, q i ≠ 0) : ∑ i, C.charges i ≠ 0 := by
  obtain ⟨_, b, _, hb, _, charges⟩ := h.scales
  have ne := dilate_mass (show (b : ℝ) ≠ 0 from (Nat.cast_pos.mpr hb).ne') nz
  rw [← charges] at ne
  exact fun hzero => ne (by rw [← Int.cast_sum, hzero, Int.cast_zero])

theorem pos_iff (i) : 0 < C.charges i ↔ 0 < q i := by
  obtain ⟨_, b, _, hb, _, charges⟩ := h.scales
  rw [← Int.cast_pos (R := ℝ), congrFun charges i, Pi.smul_apply,
    smul_pos_iff_of_pos_left (Nat.cast_pos.mpr hb)]

theorem neg_iff (i) : C.charges i < 0 ↔ q i < 0 := by
  obtain ⟨_, b, _, hb, _, charges⟩ := h.scales
  rw [← Int.cast_lt_zero (R := ℝ), congrFun charges i, Pi.smul_apply,
    smul_neg_iff_of_pos_left (Nat.cast_pos.mpr hb)]

theorem positive (pos : ∀ i, 0 < q i) : ∀ i, 0 < C.charges i :=
  fun i => (h.pos_iff i).mpr (pos i)

theorem both_signs (signs : (∃ i, 0 < q i) ∧ ∃ i, q i < 0) :
    (∃ i, 0 < C.charges i) ∧ ∃ i, C.charges i < 0 := by
  simpa only [h.pos_iff, h.neg_iff] using signs

theorem sphere (unit : ∀ i, ‖p i‖ = 1) :
    ∃ a : ℕ, 0 < a ∧ ∀ i, ‖latticeSite (C.sites i)‖ = (a : ℝ) := by
  obtain ⟨a, _, ha, _, sites, _⟩ := h.scales
  refine ⟨a, ha, fun i => ?_⟩
  change ‖(latticeSite ∘ C.sites) i‖ = _
  rw [sites, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), unit, mul_one]

end IntegerModel

/-- A separating linear functional forces both signs. -/
theorem both_signs_of_separation [NeZero N] {x : Space} (hq : ∀ i, q i ≠ 0)
    (hx : Equilibrium p q x) (L : Space →ₗ[ℝ] ℝ) (sep : ∀ i, L x < L (p i)) :
    (∃ i, 0 < q i) ∧ ∃ i, q i < 0 := by
  have sum := congrArg L hx.2
  simp only [field, map_sum, map_smul, map_sub, map_zero, smul_eq_mul] at sum
  have dy (i) := sub_neg.mpr (sep i)
  have den (i) := pow_pos (dist_pos.mpr (hx.1 i)) 3
  constructor
  · by_contra! bad
    exact (Finset.sum_pos (fun i _ => mul_pos_of_neg_of_neg
      (div_neg_of_neg_of_pos (lt_of_le_of_ne (bad i) (hq i)) (den i)) (dy i))
      Finset.univ_nonempty).ne' sum
  · by_contra! bad
    exact (Finset.sum_neg (fun i _ => mul_neg_of_pos_of_neg
      (div_pos (lt_of_le_of_ne' (bad i) (hq i)) (den i)) (dy i)) Finset.univ_nonempty).ne sum

/-- An equilibrium strictly below the entire cap forces both signs. -/
theorem both_signs_of_below [NeZero N] {b : ℝ} {x : Space} (hq : ∀ i, q i ≠ 0)
    (cap : ∀ i, b < p i 1) (hx : Equilibrium p q x) (below : x 1 < b) :
    (∃ i, 0 < q i) ∧ ∃ i, q i < 0 :=
  both_signs_of_separation hq hx (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toLinearMap
    (fun i => below.trans (cap i))

end Max.Hypotheses.PolyMax.Realization
