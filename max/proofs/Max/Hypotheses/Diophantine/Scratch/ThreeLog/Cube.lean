import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Minor
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Pullback

/-! # One line and two cubes

The line supplies L distinct multiplicative coordinates. For the other two sets,
take a projected cube of side q twice. The injective pullback case gives q³
distinct additive points. The middle projection either satisfies the width
condition or yields a primitive short relation. All columns fit the asymmetric
box without using a third cube.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Cube

open Triangle Orbit PositiveGroup Dense Rows Pullback
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

abbrev Bases := Fin 3 → ℚ

/-- No multiplicative independence assumption is needed beyond the first line. -/
structure Good (γ : Bases) : Prop where
  pos : ∀ i, 0 < γ i
  large : 1 < γ 0

def site (c : Triple) (γ : Bases) (i : Index) : Site :=
  (phiMap c i, γ 0 ^ i.1 * γ 1 ^ i.2.1 * γ 2 ^ i.2.2)

def line (c : Triple) (γ : Bases) (L : ℕ) : Finset Site :=
  (Finset.range L).image fun i => site c γ (i, 0, 0)

def cube (c : Triple) (γ : Bases) (q : ℕ) : Finset Site :=
  (cubeSet q).image (site c γ)

/-- Exact coordinate limits of one line plus two cubes. -/
def grid (L q : ℕ) : Finset Index :=
  Finset.range (2 * q + L - 2) ×ˢ (Finset.range (2 * q - 1) ×ˢ Finset.range (2 * q - 1))

def columns (c : Triple) (γ : Bases) (L q : ℕ) : grid L q → Site :=
  fun i => site c γ i.val

def Short (c : Triple) (q D : ℕ) : Prop :=
  ∃ a, IsPrimitive3 a ∧ Orthogonal a c ∧ vecInfNorm a * q ≤ D

variable {K L q : ℕ} {c : Triple} {γ : Bases}

theorem site_pos (h : Good γ) (c : Triple) (i : Index) : 0 < (site c γ i).2 :=
  mul_pos (mul_pos (pow_pos (h.pos _) _) (pow_pos (h.pos _) _)) (pow_pos (h.pos _) _)

theorem line_pos (h : Good γ) (c : Triple) (L : ℕ) : positive (line c γ L) := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact site_pos h c _

theorem cube_pos (h : Good γ) (c : Triple) (q : ℕ) : positive (cube c γ q) := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact site_pos h c _

theorem line_size (h : Good γ) (c : Triple) (L : ℕ) :
    (multiplicative (line c γ L)).card = L := by
  have inj : Function.Injective (fun i : ℕ => (site c γ (i, 0, 0)).2) := by
    simpa [site] using (pow_right_strictMono₀ h.large).injective
  rw [multiplicative, line, Finset.image_image, Function.comp_def,
    Finset.card_image_of_injective _ inj,
    Finset.card_range]

theorem projection (c : Triple) (γ : Bases) (q : ℕ) :
    additive (cube c γ q) = (cubeSet q).image (phiMap c) := by
  rw [additive, cube, Finset.image_image]
  rfl

theorem cube_size (h : IsPrimitive3 c) (hc : c 2 ≠ 0) (hq : q ≤ vecInfNorm c) (γ : Bases) :
    (additive (cube c γ q)).card = q ^ 3 := by
  rw [projection, Finset.card_image_of_injOn (primitive_pullback_injective q c h hc hq)]
  simp only [cubeSet, Finset.card_product, Finset.card_range]
  ring

theorem combine_site (c : Triple) (γ : Bases) (i j : Index) :
    combine (site c γ i) (site c γ j) = site c γ (i + j) := by
  ext <;> simp only [combine, site, phiMap, Prod.fst_add, Prod.snd_add, Nat.cast_add,
    pow_add] <;> ring

theorem grid_iff {i : Index} :
    i ∈ grid L q ↔ i.1 < 2 * q + L - 2 ∧ i.2.1 < 2 * q - 1 ∧ i.2.2 < 2 * q - 1 := by
  simp [grid]

theorem covers (c : Triple) (γ : Bases) (L q : ℕ) :
    Covers (columns c γ L q) (line c γ L) (cube c γ q) (cube c γ q) := by
  intro a ha b hb d hd
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
  rw [combine_site, combine_site]
  have mem : (i, 0, 0) + (j + k) ∈ grid L q := by
    simp only [grid_iff, cubeSet, Finset.mem_product, Finset.mem_range,
      Prod.fst_add, Prod.snd_add] at hi hj hk ⊢
    omega
  exact ⟨⟨_, mem⟩, rfl⟩

/-- The size assumptions used by the degree-squared estimate, with the short
primitive relation explicitly displayed as the only unresolved alternative. -/
theorem samples_or_short (h : IsPrimitive3 c) (hc : c 2 ≠ 0) (hq : q ≤ vecInfNorm c)
    (hg : Good γ) (h₂ : L * (K - 1) < q * q) (h₃ : (L * (K - 1)) ^ 2 < q ^ 3) :
    Samples K L (line c γ L) (cube c γ q) (cube c γ q) ∨ Short c q (L * (K - 1)) := by
  rcases alternative hc h₂ with w | r
  · refine Or.inl ⟨line_pos hg c L, cube_pos hg c q, cube_pos hg c q,
      (line_size hg c L).ge, ?_, ?_⟩
    · rwa [projection]
    rwa [cube_size h hc hq, ← mul_pow]
  exact Or.inr r

/-- Full row rank and a concrete nonzero interpolation minor unless a short
primitive relation is available. The exponent triples are selected injectively. -/
theorem determinant_or_short (h : IsPrimitive3 c) (hc : c 2 ≠ 0) (hq : q ≤ vecInfNorm c)
    (hg : Good γ) (h₂ : L * (K - 1) < q * q) (h₃ : (L * (K - 1)) ^ 2 < q ^ 3) :
    ((table K L (columns c γ L q)).rank = jetRowCount K L ∧
      ∃ e : Row K L ↪ ↥(grid L q),
        (Matrix.of fun r i => entry r (columns c γ L q (e i))).det ≠ 0) ∨
      Short c q (L * (K - 1)) := by
  refine (samples_or_short h hc hq hg h₂ h₃).imp_left fun samples => ?_
  exact ⟨Rows.rank samples (covers c γ L q),
    Minor.interpolation samples (covers c γ L q)⟩

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Cube
