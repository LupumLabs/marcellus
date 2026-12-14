import Max.Arithmetic.DyadicJetAffine
import Max.Arithmetic.DyadicJetInputs
import Max.Arithmetic.DyadicJetScalar
import Max.Arithmetic.DyadicJetCard

/-!. The denominator module of the marked interpolation problem.
The same paired coordinates work at every scaling depth. -/

namespace Max.Arithmetic.DyadicJetMarked

open DyadicJetIntegral DyadicJetQuotient DyadicJetSymmetry DyadicJetInputs
open DyadicJetSpectrum DyadicJetElimination

set_option autoImplicit false

noncomputable section

private theorem center_integral : ∃ c : R, (c : ℚ) = 64/9 := by
  obtain ⟨u, hu⟩ := units (4 : R)
  refine ⟨64 * u⁻¹.val, ?_⟩
  have eq : u.val * (64 * u⁻¹.val) = 64 := by rw [mul_left_comm]; simp
  rw [hu, show (1 + 2*4 : R) = 9 by norm_num] at eq
  have h : (9 : ℚ) * ((64 * u⁻¹.val : R) : ℚ) = 64 := congrArg Subtype.val eq
  exact (eq_div_iff (by norm_num : (9 : ℚ) ≠ 0)).mpr ((mul_comm _ _).trans h)

private theorem scaled {s : ℕ} {d : R} {e : ℤ} (hd : (d : ℚ) ≠ 0)
    (v : padicValRat 2 (d : ℚ) = (s : ℤ) - e) (V : ℕ) (x : R) :
    (2 : R)^s ∣ d * (2^V * x) ↔ (2 : R)^(e-V).toNat ∣ x := by
  have h : ((d*2^V : R) : ℚ) ≠ 0 := mul_ne_zero hd (by positivity : (2 : ℚ)^V ≠ 0)
  rw [← mul_assoc]
  apply pivot_dvd h
  change padicValRat 2 ((d : ℚ) * 2^V) = _
  rw [padicValRat.mul hd (by positivity), padicValRat.pow, two, v]
  omega

private theorem diagonal_test {n : ℕ} (s V : ℕ) (a b : Fin (n+1) → R)
    (ha : ∀ i, (a i : ℚ) ≠ 0 ∧ padicValRat 2 (a i : ℚ) = (s : ℤ) - start (n+1) i.val ∧
        (b i : ℚ) ≠ 0 ∧ padicValRat 2 (b i : ℚ) =
          (s : ℤ) - (start (n+1) i.val - spacing (n+1)))
    (P : Vectors R n ≃ₗ[R] Vectors R n) (x : Vectors R n) :
    (∃ y, P (fun i => (a i * ((2 : R)^V • x i).1, b i * ((2 : R)^V • x i).2)) =
      (2 : R)^s • y) ↔ ∀ i, (2 : R)^(start (n+1) i.val - V).toNat ∣ (x i).1 ∧
        (2 : R)^(start (n+1) i.val - spacing (n+1) - V).toNat ∣ (x i).2 := by
  have h (i : Fin (n+1)) := ha i
  simp_rw [← scaled (h _).1 (h _).2.1 V, ← scaled (h _).2.2.1 (h _).2.2.2 V]
  constructor
  · rintro ⟨y, he⟩ i
    obtain ⟨z, rfl⟩ := P.surjective y
    rw [← map_smul] at he
    have eq := congrFun (P.injective he) i
    exact ⟨⟨(z i).1, congrArg Prod.fst eq⟩, ⟨(z i).2, congrArg Prod.snd eq⟩⟩
  intro div
  choose u hu using fun i => (div i).1
  choose v hv using fun i => (div i).2
  refine ⟨P (fun i => (u i, v i)), ?_⟩
  rw [← map_smul]
  exact congrArg P (funext fun i => Prod.ext (hu i) (hv i))

/-- One surjective input map tests all scaled marks in reciprocal coordinates. -/
theorem coordinates (n : ℕ) :
    ∃ x : Polynomial R →ₗ[R] Vectors R n, Function.Surjective x ∧
      ∀ (V : ℕ) (p : Polynomial R), Interpolates ℚ (n+1) ((2 : R)^V • p) ↔
        ∀ i, (2 : R)^(start (n+1) i.val - V).toNat ∣ (x p i).1 ∧
          (2 : R)^(start (n+1) i.val - spacing (n+1) - V).toNat ∣ (x p i).2 := by
  obtain ⟨c, hc⟩ := center_integral
  obtain ⟨l, lower⟩ := scalar_factor (n+1) (r := -(1/2)) (.inr rfl)
  obtain ⟨u, upper⟩ := scalar_factor (n+1) (r := 1/2) (.inl rfl)
  let s := max l u
  obtain ⟨f, L, d, hf, low, ldl, hd⟩ := lower s (le_max_left ..)
  obtain ⟨g, M, e, hg, low', mg, he⟩ := upper s (le_max_right ..)
  obtain ⟨P, Q, a, b, val, eq⟩ :=
    DyadicJetChannels.assemble n s c hc f g low ldl hd low' mg he
  let T := inputs c hc (n+1)
  refine ⟨Q.symm.toLinearMap.comp T, Q.symm.surjective.comp (inputs_surjective c hc _), ?_⟩
  intro V p
  rw [interpolates_iff c hc n s f g hf hg, map_smul]
  have q := eq ((2 : R)^V • Q.symm (T p))
  rw [map_smul, Q.apply_symm_apply] at q
  rw [q]
  exact diagonal_test s V a b val P (Q.symm (T p))

/-- Inputs whose scaled mark has an integral representative. -/
def kernel (n V : ℕ) : Submodule R (Polynomial R) :=
  (clears R n (mark (center ℚ n)
    (center ℚ n ^ (n/2) * DyadicJetSeries.eval n (DyadicJetBinomial.F (n/2))))).comap
      ((2 : R)^V • DyadicJetAffine.equiv.toLinearMap)

theorem mem_kernel (n V : ℕ) (p : Polynomial R) :
    p ∈ kernel n V ↔ DyadicJetAffine.Marked n ((2 : R)^V • p) := by
  rw [DyadicJetAffine.marked_iff, map_smul]
  exact mem_iff_interpolates (R := R) (DyadicJetSeries.signs n (n/2)) _

/-- The unit ideal gives a trivial factor whenever a signed exponent
has fallen to or below the requested depth. -/
abbrev factor (e : ℤ) := R ⧸ Ideal.span {(2 : R)^e.toNat}

/-- The complete marked denominator module at nodes 0, 8 and 80.
At V = 0 this gives the full positive spectrum. -/
theorem spectrum {n : ℕ} (hn : 2 ≤ n) (V : ℕ) :
    Nonempty ((Polynomial R ⧸ kernel n V) ≃ₗ[R] (∀ i : Fin n,
      factor (start n i.val - V) × factor (start n i.val - spacing n - V))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨x, surj, test⟩ := coordinates m
  apply decompose (x.comp DyadicJetAffine.equiv.toLinearMap)
    (surj.comp DyadicJetAffine.equiv.surjective)
  intro p
  rw [mem_kernel, DyadicJetAffine.marked_iff, map_smul, test]
  rfl

/-- The executable signed loss gives the exact size of the marked image. -/
theorem cardinality {n : ℕ} (hn : 2 ≤ n) (V : ℕ) :
    Nat.card (Polynomial R ⧸ kernel n V) = 2^(loss n V).toNat := by
  obtain ⟨E⟩ := spectrum hn V
  rw [Nat.card_congr E.toEquiv, Nat.card_pi]
  simp only [Nat.card_prod, factor, DyadicJetCard.card, ← pow_add, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [loss_eq, ← Fin.sum_univ_eq_sum_range]
  suffices h : (↑(∑ i : Fin n, ((start n i.val - V).toNat +
      (start n i.val - spacing n - V).toNat)) : ℤ) =
      ∑ i : Fin n, (max 0 (start n i.val - V) + max 0 (start n i.val - spacing n - V)) by
    rw [← h, Int.toNat_natCast]
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by omega

end
end Max.Arithmetic.DyadicJetMarked
