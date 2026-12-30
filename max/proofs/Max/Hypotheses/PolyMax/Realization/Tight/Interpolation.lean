import Max.Hypotheses.PolyMax.Realization.Modes

/-! # Exact harmonic extraction with one fewer sample

For the prescribed phase, the product of the 2d unit coordinates
determines whether a further Lagrange sample has zero real weight.
-/

namespace Max.Hypotheses.PolyMax.Realization.Tight

open Electrostatics Modes Finset Complex Polynomial
open scoped RealInnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {d : ℕ}

private theorem phase : conj HarmonicJet.α = -HarmonicJet.α * I := by
  have a : HarmonicJet.α = exp (((Real.pi / 4 : ℝ) : ℂ) * I) := by
    simp [HarmonicJet.α]
  rw [a]
  apply Complex.ext <;> simp [-Complex.ofReal_div, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
    Real.cos_pi_div_four, Real.sin_pi_div_four]

private theorem ratio {v u : ℂ} (hv : v * conj v = 1) (hu : u * conj u = 1) :
    conj ((v-u)⁻¹ * -u) = (v-u)⁻¹ * v := by
  have a := left_ne_zero_of_mul (show v * conj v ≠ 0 by rw [hv]; norm_num)
  have b := left_ne_zero_of_mul (show u * conj u ≠ 0 by rw [hu]; norm_num)
  rw [map_mul, map_inv₀, map_sub, map_neg, eq_inv_of_mul_eq_one_right hv,
    eq_inv_of_mul_eq_one_right hu]
  have c : v⁻¹ - u⁻¹ = -(v-u) / (v*u) := by field_simp; ring
  rw [c, inv_div, div_neg, div_eq_mul_inv]
  field_simp

private theorem at_zero [DecidableEq ι] (z : Option ι → ℂ) :
    (Lagrange.basis univ z none).eval 0 =
      ∏ i : ι, ((z none - z (some i))⁻¹ * -z (some i)) := by
  have erase : (univ : Finset (Option ι)).erase none =
      (univ : Finset ι).map ⟨some, Option.some_injective _⟩ := by
    ext i
    cases i <;> simp
  simp only [Lagrange.basis, erase, prod_map, eval_prod, Lagrange.basisDivisor,
    eval_mul, eval_C, eval_sub, eval_X, zero_sub]
  rfl

/-- The extra node has zero coefficient for every choice of its angle. -/
theorem unused [DecidableEq ι] (z : Option ι → ℂ)
    (unit : ∀ i, z i * conj (z i) = 1) (size : 2*d = Fintype.card ι)
    (prod : ∏ i : ι, z (some i) = I) : sampleWeight d HarmonicJet.α z none = 0 := by
  let v := z none
  let L := (Lagrange.basis univ z none).eval 0
  let A := ∏ i : ι, (v - z (some i))⁻¹
  have left : L = A * I := by
    rw [show L = _ from at_zero z, prod_mul_distrib, prod_neg, card_univ, ← size,
      pow_mul, neg_one_sq, one_pow, one_mul, prod]
  have right : conj L = A * v^(2*d) := by
    rw [show L = _ from at_zero z, map_prod]
    simp only [ratio (unit none) (unit _), prod_mul_distrib, prod_const, card_univ, size]
    rfl
  let w := HarmonicJet.α * 2^d * L * v^d
  have zero : w + conj w = 0 := by
    have e : v^(2*d) * conj v ^ d = v^d := by
      rw [two_mul, pow_add, mul_assoc, ← mul_pow, show v * conj v = 1 from unit none, one_pow, mul_one]
    unfold w
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_ofNat, phase, right, left]
    linear_combination -HarmonicJet.α * I * 2^d * A * e
  rw [Complex.add_conj] at zero
  exact (mul_eq_zero.mp (Complex.ofReal_eq_zero.mp zero)).resolve_left (by norm_num)

theorem on_circle {p : ι → Space} {i j : Fin 3}
    (hp : Function.Injective p) (un : ∀ l, ‖p l‖ = 1) (ne : i ≠ j)
    (plane : ∀ l, OnPlane i j (p l)) (size : 2*d = Fintype.card ι)
    (prod : ∏ l, coord i j (p l) = I) :
    ∃ w : ι → ℝ, (∀ x : Space, ∀ k < d, ∑ l, w l * ⟪x,p l⟫^k = 0) ∧
      ∀ x : Space, ∑ l, w l * ⟪x,p l⟫^d =
        (HarmonicJet.α * HarmonicJet.plane i j (fun r => x r)^d).re := by
  classical
  obtain ⟨y, ⟨t, rfl⟩, fresh⟩ :=
    (Set.infinite_range_of_injective (point_injective ne)).exists_notMem_finite (Set.finite_range p)
  let u : Option ι → Space := fun m => m.elim (point i j t) p
  have inj : Function.Injective u := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact (fresh ⟨b,h.symm⟩).elim
    · exact (fresh ⟨a,h⟩).elim
    · exact congrArg some (hp h)
  have unit' (l) : ‖u l‖ = 1 := by
    cases l
    · exact unit ne t
    · exact un _
  have flat' (l) : OnPlane i j (u l) := by
    cases l
    · exact flat _ _ _
    · exact plane _
  let w := sampleWeight d HarmonicJet.α (coord i j ∘ u)
  have h0 : w none = 0 :=
    unused _ (fun l => coord_mul_conj ne (flat' l) (unit' l)) size prod
  obtain ⟨lower, top⟩ := sampleWeight_exact inj unit' ne flat'
    (show 2*d < Fintype.card (Option ι) by rw [Fintype.card_option, size]; omega) HarmonicJet.α
  have sum (x : Space) (k : ℕ) :
      ∑ l, w l * ⟪x,u l⟫^k = ∑ l, w (some l) * ⟪x,p l⟫^k := by
    rw [Fintype.sum_option, h0, zero_mul, zero_add]
    rfl
  exact ⟨w ∘ some, fun x k hk => (sum x k).symm.trans (lower x k hk),
    fun x => (sum x d).symm.trans (top x)⟩

end
end Max.Hypotheses.PolyMax.Realization.Tight
