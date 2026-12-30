import Max.Hypotheses.PolyMax.Genericity.Monomial
import Max.Hypotheses.PolyMax.Genericity.Transfer

/-! # Eliminating the moving distance

At a root the norm of the stationary field determines the remaining
distance. A fourth power removes square roots without choosing a sign.
-/

namespace Max.Hypotheses.PolyMax.OneSite

open Electrostatics Filter MeasureTheory Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → Space} {q : ι → ℝ}
  {j : ι} {h x : Space}

private abbrev fixed {α : Type*} (j : ι) (v : ι → α) : {i // i ≠ j} → α :=
  v ∘ Subtype.val

private theorem field_relation (hx : Equilibrium (move p j h) q x) :
    ‖field (fixed j p) (fixed j q) x‖ ^ 2 * dist x (move p j h j) ^ 4 = q j ^ 2 := by
  have split := hx.2
  rw [field, ← add_sum_erase _ _ (mem_univ j), sum_subtype _ (p := fun i => i ≠ j)
    (by simp) _] at split
  have aux : field (fixed j p) (fixed j q) x =
      -(weight (move p j h) q x j • (x - move p j h j)) := by
    rw [← eq_neg_of_add_eq_zero_right split]
    apply sum_congr rfl
    intro i _
    simp only [weight, move_other p h i.property, fixed, Function.comp_apply]
  have ne := dist_ne_zero.mpr (hx.1 j)
  rw [aux, norm_neg, norm_smul, ← dist_eq_norm, weight, norm_div, norm_pow,
    Real.norm_of_nonneg dist_nonneg, mul_pow, div_pow, Real.norm_eq_abs, sq_abs]
  field_simp

private theorem split_distance (p : ι → Space) (a : ι → ℕ) (j : ι) (h x : Space) :
    distanceMonomial (move p j h) a x =
      dist x (move p j h j) ^ a j * distanceMonomial (fixed j p) (fixed j a) x := by
  rw [distanceMonomial, ← mul_prod_erase _ _ (mem_univ j),
    prod_subtype _ (p := fun i => i ≠ j) (by simp) _]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [move_other p h i.property]
  rfl

private theorem fourth_powers {κ : Type*} [Fintype κ] (v : κ → Space) (a : κ → ℕ)
    (x : Space) (m : ℕ) :
    distanceMonomial v (fun i => a i * 4 + 4 * m) x =
      distanceMonomial v a x ^ 4 * distanceMonomial v (fun _ => 4) x ^ m := by
  simp only [distanceMonomial, pow_add, pow_mul, prod_mul_distrib, prod_pow]

private theorem eliminate (hx : Equilibrium (move p j h) q x)
    {a b : ι → ℕ} {c : ℝ} (eq : distanceMonomial (move p j h) a x =
      c * distanceMonomial (move p j h) b x) {m : ℕ} (em : b j = a j + m) :
    (‖field (fixed j p) (fixed j q) x‖ ^ 2 * distanceMonomial (fixed j p) (fun _ => 4) x) ^ m *
      distanceMonomial (fixed j p) (fun i => fixed j a i * 4) x =
    c ^ 4 * (q j ^ 2) ^ m *
      distanceMonomial (fixed j p) (fun i => fixed j b i * 4 + 4 * m) x := by
  rw [split_distance, split_distance, em, pow_add] at eq
  have red : distanceMonomial (fixed j p) (fixed j a) x =
      c * dist x (move p j h j) ^ m * distanceMonomial (fixed j p) (fixed j b) x := by
    apply mul_left_cancel₀ (pow_ne_zero (a j) (dist_ne_zero.mpr (hx.1 j)))
    rw [eq]
    ring
  have val := fourth_powers (fixed j p) (fixed j a) x 0
  simp only [Nat.mul_zero, Nat.add_zero, pow_zero, mul_one] at val
  rw [val, red, fourth_powers _ (fixed j b), ← field_relation hx, mul_pow, mul_pow, mul_pow,
    mul_pow, ← pow_mul _ m 4, Nat.mul_comm m 4, pow_mul]
  ring

private theorem ae_ordered (j : ι) [Nontrivial {i // i ≠ j}]
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (a b : ι → ℕ) (c : ℝ) (le : a j ≤ b j) :
    ∀ᵐ h ∂volume, ∀ x, Equilibrium (move p j h) q x →
      distanceMonomial (move p j h) a x = c * distanceMonomial (move p j h) b x → a = b := by
  obtain ⟨m,em⟩ := Nat.exists_eq_add_of_le le
  have inj : Function.Injective (fixed j p) := hp.comp Subtype.val_injective
  have nz : ∀ i, fixed j q i ≠ 0 := fun i => hq i.val
  have good := ae_cleared_independent inj nz m (fun i => fixed j a i * 4)
    (fun i => fixed j b i * 4 + 4 * m) (c ^ 4 * (q j ^ 2) ^ m)
  filter_upwards [ae_all_roots p (hq j) good] with h hh x hx eq
  obtain ⟨rfl,ab⟩ := hh x hx (eliminate hx eq em)
  funext i
  by_cases e : i = j
  · simpa [e] using em.symm
  have he := congrFun ab ⟨i,e⟩
  simp [fixed] at he
  exact he

/-- For three or more sites, moving one chosen site almost surely
prevents every prescribed countable collection of monomial ratios at
every root. No condition on the signs of the charges is required. -/
theorem ae_independent (j : ι) (hn : 3 ≤ Fintype.card ι)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) {S : Set ℝ} (hs : S.Countable) :
    ∀ᵐ h ∂volume, ∀ x, Equilibrium (move p j h) q x → DistanceIndependent S (move p j h) x := by
  haveI : Nontrivial {i // i ≠ j} := by
    apply Fintype.one_lt_card_iff_nontrivial.mp
    rw [Fintype.card_subtype_compl (fun i => i = j), Fintype.card_subtype_eq]
    omega
  have avoid (a b : ι → ℕ) (c : ℝ) :
      ∀ᵐ h ∂volume, ∀ x, Equilibrium (move p j h) q x →
        distanceMonomial (move p j h) a x = c * distanceMonomial (move p j h) b x → a = b := by
    rcases le_total (a j) (b j) with le|le
    · exact ae_ordered j hp hq a b c le
    filter_upwards [ae_ordered j hp hq b a c⁻¹ le] with h hh x hx eq
    have ne : c ≠ 0 := by
      intro e
      exact distanceMonomial_ne_zero hx.1 a (eq.trans (by rw [e,zero_mul]))
    exact (hh x hx (by rw [eq, inv_mul_cancel_left₀ ne])).symm
  have all := ae_all_iff.mpr fun a => ae_all_iff.mpr fun b =>
    (ae_ball_iff hs).mpr fun c _ => avoid a b c
  filter_upwards [all] with h hh x hx a b c hc using hh a b c hc x hx

end
end Max.Hypotheses.PolyMax.OneSite
