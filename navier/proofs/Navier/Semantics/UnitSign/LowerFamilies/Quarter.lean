import Navier.Semantics.UnitSign.LowerFamilies.Wells
import Navier.Semantics.UnitSign.Separation

/-! W5 headline and W6: the quarter constant refuted, and the sandwich for the wells family.

`quarter_constant_refuted`: no bound `leaves ≤ c d τ + f(d)` with `c < 1/2` holds for all integer
polynomials of degree `d ≥ D₀` with every coefficient at most `2^τ` in absolute value, positive
on `[0, 1]`, whatever the additive term `f(d)`, the formal degree cap `g(d)` (degrees chosen per
leaf) and the threshold `D₀`.
The ledger's T7, `leaves ≤ (d/4) τ + O(d log d)`, is the case `c = 1/4`. Witness: the wells family
at even `d` with `d (1 - 2c) > 2`, `A = 2^s + 1`, `s → ∞` with the degree cap `g(d)` fixed; its
lower bound then grows like `(d - 1) s` against `c d τ ≈ 2 c d s`.
`quarter_constant_refuted_certificates` is the same on valid `Positive`-shape certificates.

`wells_sandwich` (W6): for `A = 2^s + 1`, `2b ≤ 2^C`, `8b ≤ 2^s`, `γ + C + 3 ≤ s`, `d ≤ 2^γ`,
every coefficient is at most `2^τ`, `τ = 2s + 3 + 2C(n - 1)`, and the landed `certificate_height`
gives a certificate of native formal degree `d` with at most
`1 + d/2 + d log₂ d + (d - 1)(τ + log₂ (d + 1) / 2)` leaves, and every `Positive` certificate of
formal degree `≤ 2^γ` has at least `1 + (⌊s d / 2⌋ - γ + 1 - C) + (n - 1)(s - γ - 2 - C)`. As
`s → ∞` with `d`, `C` and `γ` fixed the two grow like `(d - 1) τ` and, for even `d`,
`(d - 1) τ / 2`. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure Curvature

set_option autoImplicit false

noncomputable section

open LowerFamilies

/-- W5 headline, T7 refuted: no bound `leaves ≤ c d τ + f(d)` with `c < 1/2` holds for the least
accepted dyadic tilings of all integer polynomials of degree `d ≥ D₀` with every coefficient at
most `2^τ` in absolute value, positive on `[0, 1]`, for any additive term `f(d)`, any cap `g(d)`
on the formal degrees (chosen per leaf in `[d, g(d)]`) and any threshold `D₀`. In particular the
ledger's `leaves ≤ (d/4) τ + O(d log d)` fails. Witness: the wells family at even `d` with
`d (1 - 2c) > 2` and `A = 2^s + 1`, `s` large. -/
theorem quarter_constant_refuted :
    ¬ ∃ (c : ℝ) (f g : ℕ → ℕ) (D₀ : ℕ), c < 1 / 2 ∧
      ∀ (d τ : ℕ) (p : ℤ[X]), D₀ ≤ d → p.natDegree = d → (∀ i, |p.coeff i| ≤ 2 ^ τ) →
        (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) →
        ∃ leaves : List Leaf, DyadicTiling leaves ∧
          (∀ l ∈ leaves, ∃ N, d ≤ N ∧ N ≤ g d ∧
            LeafPositive N (p.map (Int.castRingHom ℝ)) l) ∧
          (leaves.length : ℝ) ≤ c * d * τ + f d := by
  rintro ⟨c, f, g, D₀, hc, h⟩
  have hc' : 0 < 1 - 2 * c := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - 2 * c) + D₀ + 2)
  have hinv : 0 < 1 / (1 - 2 * c) := by positivity
  have hnD : (D₀ : ℝ) + 2 < n := by linarith
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) < n := by have := Nat.cast_nonneg (α := ℝ) D₀; linarith
    exact_mod_cast this.le
  have hD₀ : D₀ ≤ 2 * n := by
    have : (D₀ : ℝ) ≤ n := by linarith
    have : D₀ ≤ n := by exact_mod_cast this
    omega
  have hslope : 1 ≤ (n : ℝ) * (1 - 2 * c) := by
    have h1 : 1 / (1 - 2 * c) < n := by linarith
    rw [div_lt_iff₀ hc'] at h1
    linarith
  set d := 2 * n with hd_def
  have hdn : d / 2 = n := by omega
  set γ := g d
  set C := 2 * (4 * n + 1)
  have hC : 2 * (4 * (d / 2) + 1) ≤ 2 ^ C := by rw [hdn]; exact Nat.lt_two_pow_self.le
  set m := n - 1 with hm_def
  have e3 : m + 1 = n := by omega
  set M : ℝ := γ + C + m * (γ + 2 + C) + 2 * |c| * n * (3 + 2 * C * m) + f d +
    8 * (4 * n + 1) + 3
  obtain ⟨s, hs⟩ := exists_nat_gt M
  have hM0 : (8 * (4 * n + 1) + 3 : ℝ) + γ + C ≤ M := by
    have : (0 : ℝ) ≤ m * (γ + 2 + C) := by positivity
    have : (0 : ℝ) ≤ 2 * |c| * n * (3 + 2 * C * m) := by positivity
    have : (0 : ℝ) ≤ f d := by positivity
    simp only [M]
    linarith
  have hsbig : 8 * (4 * n + 1) + 3 + γ + C < s := by
    have : ((8 * (4 * n + 1) + 3 + γ + C : ℕ) : ℝ) < s := by push_cast; linarith
    exact_mod_cast this
  have hs8 : 8 * (4 * (d / 2) + 1) ≤ 2 ^ s := by
    rw [hdn]; exact (show 8 * (4 * n + 1) < 2 ^ s from
      lt_of_lt_of_le (by omega) Nat.lt_two_pow_self.le).le
  have hsγ : γ + C + 3 ≤ s := by omega
  set τ := 2 * s + 3 + 2 * C * m
  obtain ⟨leaves, ht, hacc, hlen⟩ := h d τ (wellsPZ d (2 ^ s + 1)) hD₀
    (wellsPZ_natDegree (by omega) _)
    (fun i => by have := wells_height_pow hC (by omega : 1 ≤ s) i; rw [hdn] at this; exact this)
    (wellsPZ_pos d _ (by omega))
  rw [wellsPZ_map] at hacc
  have hL := wells_explicit (by omega) hC hs8 (Nat.lt_two_pow_self (n := g d)).le hsγ ht hacc
  have hsd : s * d / 2 = s * n := by rw [hd_def, mul_comm 2 n, ← mul_assoc]; omega
  rw [hdn, hsd] at hL
  have hsn : γ + C ≤ s * n := by nlinarith
  have e1 : (s * n - γ + 1 - C) + γ + C = s * n + 1 := by omega
  have e2 : (s - γ - 2 - C) + γ + 2 + C = s := by omega
  have hLr : (1 : ℝ) + ((s * n - γ + 1 - C : ℕ) : ℝ) + (m : ℝ) * ((s - γ - 2 - C : ℕ) : ℝ) ≤
      leaves.length := by exact_mod_cast hL
  have e1r : ((s * n - γ + 1 - C : ℕ) : ℝ) = s * n + 1 - γ - C := by
    have := congrArg (fun k : ℕ => (k : ℝ)) e1
    push_cast at this
    linarith
  have e2r : ((s - γ - 2 - C : ℕ) : ℝ) = s - γ - 2 - C := by
    have := congrArg (fun k : ℕ => (k : ℝ)) e2
    push_cast at this
    linarith
  have e3r : (m : ℝ) + 1 = n := by exact_mod_cast e3
  rw [e1r, e2r] at hLr
  have hU : (leaves.length : ℝ) ≤ c * (2 * n) * (2 * s + 3 + 2 * C * m) + f d := by
    have : ((d : ℕ) : ℝ) = 2 * n := by push_cast [hd_def]; ring
    have hτ : ((τ : ℕ) : ℝ) = 2 * s + 3 + 2 * C * m := by push_cast [τ]; ring
    rw [this, hτ] at hlen
    exact hlen
  have k1 : (s : ℝ) ≤ s * (n + m - 4 * c * n) := by
    have : (1 : ℝ) ≤ n + m - 4 * c * n := by linarith
    exact le_mul_of_one_le_right (Nat.cast_nonneg s) this
  have k2 : c * (n * (3 + 2 * C * m)) ≤ |c| * (n * (3 + 2 * C * m)) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
  have hMs : M < s := hs
  simp only [M] at hMs
  linarith [hLr, hU, k1, k2, hMs]

namespace LowerFamilies

theorem wellsPZ_map_rat_real (d A : ℕ) :
    ((wellsPZ d A).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) = wellsP d A := by
  rw [Polynomial.map_map, show (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ from
    RingHom.ext_int _ _, wellsPZ_map]

end LowerFamilies

/-- T7 refuted on certificates: no bound `leaves ≤ c d τ + f(d)`, `c < 1/2`, holds for valid
`Positive`-shape certificates of formal degree at most `g(d)`. -/
theorem quarter_constant_refuted_certificates :
    ¬ ∃ (c : ℝ) (f g : ℕ → ℕ) (D₀ : ℕ), c < 1 / 2 ∧
      ∀ (d τ : ℕ) (p : ℤ[X]), D₀ ≤ d → p.natDegree = d → (∀ i, |p.coeff i| ≤ 2 ^ τ) →
        (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) →
        ∃ cert : Certificate, cert.Valid (p.map (Int.castRingHom ℚ)) ∧ cert.PositiveShape ∧
          cert.degree ≤ g d ∧ (cert.leaves.length : ℝ) ≤ c * d * τ + f d := by
  rintro ⟨c, f, g, D₀, hc, h⟩
  refine quarter_constant_refuted ⟨c, f, g, D₀, hc, fun d τ p hD hdeg hτ hpos => ?_⟩
  obtain ⟨cert, hv, hs, hg, hlen⟩ := h d τ p hD hdeg hτ hpos
  obtain ⟨hN, hpass⟩ := positiveShape_pass hv hs
  have hmap : (p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) = p.map (Int.castRingHom ℝ) := by
    rw [Polynomial.map_map]
    congr 1
  rw [hmap, natDegree_map_eq_of_injective (RingHom.injective_int _), hdeg] at hN
  rw [hmap] at hpass
  exact ⟨cert.leaves, hv.tiling, fun l hl => ⟨cert.degree, hN, hg, hpass l hl⟩, hlen⟩

/-- W6, the sandwich for the wells family with `A = 2^s + 1`, under `2b ≤ 2^C`, `8b ≤ 2^s`,
`γ + C + 3 ≤ s` and `d ≤ 2^γ`: every coefficient is at most `2^τ` in absolute value,
`τ = 2s + 3 + 2C(n - 1)` (the exponent of that height bound). The landed `certificate_height`
gives a `Positive` certificate of native formal degree `d ≤ 2^γ` with at most
`1 + d/2 + d log₂ d + (d - 1)(τ + log₂ (d + 1) / 2)` leaves; every valid `Positive` certificate
of formal degree at most `2^γ` has at least
`1 + (⌊s d / 2⌋ - γ + 1 - C) + (n - 1)(s - γ - 2 - C)` leaves. As `s → ∞` with `d`, `C`, `γ`
fixed these grow like `2 (d - 1) s` and `(d/2 + n - 1) s`. -/
theorem wells_sandwich {d s γ C : ℕ} (hd : 4 ≤ d) (hC : 2 * (4 * (d / 2) + 1) ≤ 2 ^ C)
    (hs8 : 8 * (4 * (d / 2) + 1) ≤ 2 ^ s) (hsγ : γ + C + 3 ≤ s) (hdγ : d ≤ 2 ^ γ) :
    (∀ i, |(wellsPZ d (2 ^ s + 1)).coeff i| ≤ 2 ^ (2 * s + 3 + 2 * C * (d / 2 - 1))) ∧
      (wellsPZ d (2 ^ s + 1)).natDegree = d ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u (wellsPZ d (2 ^ s + 1))) ∧
      (∃ cert : Certificate, cert.Valid ((wellsPZ d (2 ^ s + 1)).map (Int.castRingHom ℚ)) ∧
        cert.PositiveShape ∧ cert.degree = d ∧ cert.degree ≤ 2 ^ γ ∧
        (cert.leaves.length : ℝ) ≤ 1 + (d : ℝ) / 2 + d * Real.logb 2 d +
          ((d : ℝ) - 1) * ((2 * s + 3 + 2 * C * (d / 2 - 1) : ℕ) + Real.logb 2 (d + 1) / 2)) ∧
      (∀ cert : Certificate, cert.Valid ((wellsPZ d (2 ^ s + 1)).map (Int.castRingHom ℚ)) →
        cert.PositiveShape → cert.degree ≤ 2 ^ γ →
        1 + (s * d / 2 - γ + 1 - C) + (d / 2 - 1) * (s - γ - 2 - C) ≤ cert.leaves.length) := by
  have hdeg := wellsPZ_natDegree (by omega : 2 ≤ d) (2 ^ s + 1)
  have hτ := fun i => wells_height_pow (d := d) hC (by omega : 1 ≤ s) i
  have hpos := wellsPZ_pos d (2 ^ s + 1) (by omega)
  have hQdeg : ((wellsPZ d (2 ^ s + 1)).map (Int.castRingHom ℚ)).natDegree = d := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hdeg]
  refine ⟨hτ, hdeg, hpos, ?_, fun cert hv hs hR => ?_⟩
  · obtain ⟨cert, hv, hs, hn, hlen⟩ := certificate_height (wellsPZ d (2 ^ s + 1)) (by omega)
      hτ hpos
    obtain ⟨q, hq, hcof⟩ := positiveShape_cofactor hv hs
    have hcd : cert.degree = d := by rw [hn, hcof, natDegree_C_mul hq.ne', hQdeg]
    rw [hdeg] at hlen
    exact ⟨cert, hv, hs, hcd, hcd ▸ hdγ, hlen⟩
  · obtain ⟨hN, hpass⟩ := positiveShape_pass hv hs
    rw [wellsPZ_map_rat_real, wellsP_natDegree (by omega)] at hN
    rw [wellsPZ_map_rat_real] at hpass
    exact wells_explicit hd hC hs8 hR hsγ hv.tiling fun l hl =>
      ⟨cert.degree, hN, le_rfl, hpass l hl⟩

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.quarter_constant_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.quarter_constant_refuted

/-- info: 'Navier.Semantics.UnitSign.quarter_constant_refuted_certificates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.quarter_constant_refuted_certificates

/-- info: 'Navier.Semantics.UnitSign.wells_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.wells_sandwich
