import Max.Hypotheses.Electrostatics.KelvinSymmetry

/-! # The exact scalar equation on the inversion sphere

Each finite pair gives one term. Every exceptional point lies on this
sphere and has the prescribed potential, even when the pair laws were
originally obtained from just one level.
-/

namespace Max.Hypotheses.Electrostatics.Kelvin

open EuclideanGeometry

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {C : ℝ} {k : ι} {τ : ι → ι} {x : V}

namespace SpherePairs

def scalar [DecidableEq ι] (p : ι → V) (q : ι → ℝ) (k : ι) (τ : ι → ι) (x : V) : ℝ :=
  weight p q x k + ∑ i with i ≠ k ∧ 0 < q i,
    weight p q x i * (1 - q i ^ 2 / q (τ i) ^ 2)

omit [Fintype ι] [InnerProductSpace ℝ V] in
private theorem pair_iff (away : ∀ i, x ≠ p i) (i j : ι) :
    q i ^ 2 * weight p q x i + q j ^ 2 * weight p q x j = 0 ↔
      q j * dist x (p i) = -q i * dist x (p j) := by
  have nd (l) := dist_ne_zero.mpr (away l)
  simp only [weight]
  rw [← (Odd.pow_inj (by decide : Odd 3) (a := q j * dist x (p i))
    (b := -q i * dist x (p j)))]
  field_simp [nd]
  constructor <;> intro h <;> linear_combination h

private theorem scalar_eq [DecidableEq ι] (H : SpherePairs p q C k τ)
    (hq : ∀ i, q i ≠ 0) (pair : ∀ i, i ≠ k →
      q i ^ 2 * weight p q x i + q (τ i) ^ 2 * weight p q x (τ i) = 0) :
    scalar p q k τ x = ∑ i, weight p q x i := by
  rw [H.sum_pairs, scalar]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  field_simp [hq]
  linear_combination -pair i (Finset.mem_filter.mp hi).2.1

variable [FiniteDimensional ℝ V]

theorem on_sphere (H : SpherePairs p q C k τ) (size : Fintype.card ι = 7)
    (dim : Module.finrank ℝ V = 3) (span : affineSpan ℝ (Set.range p) = ⊤)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (hx : Exceptional p q x) :
    dist x (p k) = q k / C := by
  haveI : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp
    (show 1 < Fintype.card ι by omega)
  obtain ⟨i, hi⟩ := exists_ne k
  have pair := H.pair _ ((exceptional_iff ..).mp hx).2 i hi
  exact ((H.geometry size dim span hp hq i hi).2.2 x).mp ((pair_iff hx.1.1 i (τ i)).mp pair)

theorem level (H : SpherePairs p q C k τ) (size : Fintype.card ι = 7)
    (dim : Module.finrank ℝ V = 3) (span : affineSpan ℝ (Set.range p) = ⊤)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (hx : Exceptional p q x) :
    potential p q x = C := by
  have eq := H.center _ ((exceptional_iff ..).mp hx).2 x
  have nz : C ≠ 0 := fun h => H.positive.ne' (by rw [h, div_zero])
  simp only [dist_comm x, mul_comm (weight p q x _), second_moment hx] at eq
  rw [eq, weight, H.on_sphere size dim span hp hq hx]
  field_simp [hq]

theorem reduction [DecidableEq ι] (H : SpherePairs p q C k τ) (size : Fintype.card ι = 7)
    (dim : Module.finrank ℝ V = 3) (span : affineSpan ℝ (Set.range p) = ⊤)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (x : V) :
    Exceptional p q x ↔ dist x (p k) = q k / C ∧ scalar p q k τ x = 0 := by
  constructor
  · intro hx
    have pair := H.pair _ ((exceptional_iff ..).mp hx).2
    exact ⟨H.on_sphere size dim span hp hq hx, (H.scalar_eq hq pair).trans hx.2⟩
  rintro ⟨rad, eq⟩
  have dist (i) (hi : i ≠ k) := ((H.geometry size dim span hp hq i hi).2.2 x).mpr rad
  have away (i) : x ≠ p i := by
    by_cases hi : i = k
    · rw [hi]
      exact dist_pos.mp (rad.symm ▸ H.positive)
    intro e
    have h := dist i hi
    rw [e, dist_self, mul_zero] at h
    exact mul_ne_zero (neg_ne_zero.mpr (hq i))
      (dist_ne_zero.mpr (hp.ne (H.moved hi).symm)) h.symm
  have pair (i) (hi : i ≠ k) := (pair_iff (q := q) away i (τ i)).mpr (dist i hi)
  rw [H.scalar_eq hq pair] at eq
  exact (exceptional_iff ..).mpr ⟨away, H.complete size dim span hq eq pair⟩

theorem unequal (H : SpherePairs p q C k τ) (size : Fintype.card ι = 7)
    (dim : Module.finrank ℝ V = 3) (span : affineSpan ℝ (Set.range p) = ⊤)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i) (hi : i ≠ k) :
    |q (τ i)| ≠ |q i| := by
  intro same
  obtain ⟨inv, law, _⟩ := H.geometry size dim span hp hq i hi
  have e := congrArg abs law
  rw [abs_mul, abs_mul, abs_neg, same, abs_of_nonneg dist_nonneg, abs_of_pos H.positive] at e
  have rad := mul_left_cancel₀ (abs_ne_zero.mpr (hq i)) e
  have shift := inversion_vsub_center (p k) (q k / C) (p i)
  rw [← inv, rad, div_self H.positive.ne', one_pow, one_smul, vsub_eq_sub, vsub_eq_sub] at shift
  exact H.moved hi (hp (sub_left_injective shift))

end SpherePairs
end
end Max.Hypotheses.Electrostatics.Kelvin
