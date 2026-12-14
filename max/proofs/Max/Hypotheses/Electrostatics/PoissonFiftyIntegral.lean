import Max.Hypotheses.Electrostatics.PoissonFiftyArea
import Max.Hypotheses.Electrostatics.SphereBalanceArea

/-! # Probability area moments through degree six

Reflections remove odd powers. Reflecting the first two coordinates
across the line at 22.5 degrees relates fourth and mixed moments,
also with an arbitrary power of the third coordinate. Together with
the sphere equation these relations determine the whole table.
-/

namespace Max.Hypotheses.Electrostatics.Motzkin.PoissonFifty

open TwoShell MeasureTheory SpherePolynomial

set_option autoImplicit false
noncomputable section

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev S := Metric.sphere (0 : E) 1
private abbrev σ := (volume : Measure E).toSphere

private def avg : C(S, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ⨍ x, f x ∂σ
  map_add' f g := by
    have hint (p : C(S, ℝ)) : Integrable p σ :=
      p.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    simp only [ContinuousMap.add_apply, average_eq]
    rw [integral_add (hint f) (hint g), smul_add]
  map_smul' r f := by
    simp only [ContinuousMap.smul_apply, average_eq, RingHom.id_apply]
    rw [integral_smul, smul_comm]

private def mon (a b c : ℕ) : C(S, ℝ) :=
  ⟨fun x => x.val 0 ^ a * x.val 1 ^ b * x.val 2 ^ c, by fun_prop⟩

private def M (a b c : ℕ) := avg (mon a b c)

private theorem invariant (T : E ≃ₗᵢ[ℝ] E) (a b c : ℕ) :
    M a b c = ⨍ x, T x.val 0 ^ a * T x.val 1 ^ b * T x.val 2 ^ c ∂σ :=
  area_invariant T (fun x => x 0 ^ a * x 1 ^ b * x 2 ^ c) (by fun_prop)

private def reflect (r s : ℝ) (h : r^2 + s^2 = 1) : E ≃ₗᵢ[ℝ] E :=
  let T : E →ₗᵢ[ℝ] E :=
    { toFun := fun x => !₂[r * x 0 + s * x 1, s * x 0 - r * x 1, x 2]
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro t x
        ext i
        fin_cases i <;> simp <;> ring
      norm_map' := by
        intro x
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
          Fin.sum_univ_three]
        change (r * x 0 + s * x 1)^2 + (s * x 0 - r * x 1)^2 + (x 2)^2 = _
        linear_combination ((x 0)^2 + (x 1)^2) * h }
  T.toLinearIsometryEquiv rfl

private def swapLast : E ≃ₗᵢ[ℝ] E :=
  let T : E →ₗᵢ[ℝ] E :=
    { toFun := fun x => !₂[x 0, x 2, x 1]
      map_add' := by intro x y; ext i; fin_cases i <;> rfl
      map_smul' := by intro t x; ext i; fin_cases i <;> rfl
      norm_map' := by
        intro x
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
          Fin.sum_univ_three]
        exact add_right_comm _ _ _ }
  T.toLinearIsometryEquiv rfl

private theorem swap_first (a b c : ℕ) : M a b c = M b a c := by
  rw [invariant (reflect 0 1 (by norm_num))]
  change (⨍ x, (0 * x.val 0 + 1 * x.val 1)^a * (1 * x.val 0 - 0 * x.val 1)^b * x.val 2^c ∂σ) =
    ⨍ x, x.val 0^b * x.val 1^a * x.val 2^c ∂σ
  simp [mul_comm]

private theorem swap_last (a b c : ℕ) : M a b c = M a c b := by
  rw [invariant swapLast]
  change (⨍ x, x.val 0^a * x.val 2^b * x.val 1^c ∂σ) =
    ⨍ x, x.val 0^a * x.val 1^c * x.val 2^b ∂σ
  simp only [mul_right_comm]

private theorem odd_first {a : ℕ} (ha : Odd a) (b c : ℕ) : M a b c = 0 := by
  apply self_eq_neg.mp
  conv_lhs => rw [invariant (reflect (-1) 0 (by norm_num)) a b c]
  change (⨍ x, (-1 * x.val 0 + 0 * x.val 1)^a * (0 * x.val 0 - -1 * x.val 1)^b * x.val 2^c ∂σ) =
    -(⨍ x, x.val 0^a * x.val 1^b * x.val 2^c ∂σ)
  simp [ha.neg_pow, average_neg]

private theorem fourth (c : ℕ) : M 4 0 c = 3 * M 2 2 c := by
  let r := Real.sqrt (1 / 2)
  have hr : r ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hr4 : r ^ 4 = 1 / 4 := by rw [show 4 = 2 * 2 by decide, pow_mul, hr]; norm_num
  have h : M 2 2 c =
      avg ((1 / 4 : ℝ) • (mon 4 0 c + mon 0 4 c - (2 : ℝ) • mon 2 2 c)) := by
    rw [invariant (reflect r r (by linarith))]
    apply congrArg (fun F : S → ℝ => ⨍ x, F x ∂σ)
    funext x
    change (r * x.val 0 + r * x.val 1)^2 * (r * x.val 0 - r * x.val 1)^2 * x.val 2^c =
      (1 / 4 : ℝ) * (x.val 0^4 * x.val 1^0 * x.val 2^c + x.val 0^0 * x.val 1^4 * x.val 2^c -
        2 * (x.val 0^2 * x.val 1^2 * x.val 2^c))
    linear_combination ((x.val 0)^2 - (x.val 1)^2)^2 * x.val 2^c * hr4
  rw [map_smul, map_sub, map_add, map_smul, smul_eq_mul, smul_eq_mul] at h
  change M 2 2 c = 1 / 4 * (M 4 0 c + M 0 4 c - 2 * M 2 2 c) at h
  rw [swap_first 0 4] at h
  linarith

private theorem sphere (a b c : ℕ) :
    M (a+2) b c + M a (b+2) c + M a b (c+2) = M a b c := by
  unfold M
  rw [← map_add, ← map_add]
  congr 1
  ext x
  have h : x.val 0 ^ 2 + x.val 1 ^ 2 + x.val 2 ^ 2 = 1 := by
    rw [← Fin.sum_univ_three (fun i => x.val i ^ 2), ← EuclideanSpace.real_norm_sq_eq]
    simp
  simp only [ContinuousMap.add_apply, mon, ContinuousMap.coe_mk, pow_add]
  linear_combination x.val 0 ^ a * x.val 1 ^ b * x.val 2 ^ c * h

private theorem sorted {a b c : ℕ} (hab : b ≤ a) (hbc : c ≤ b) (h : a + b + c ≤ 6) :
    M a b c = area (a, b, c) := by
  by_cases ho : a % 2 = 1 ∨ b % 2 = 1 ∨ c % 2 = 1
  · have check : ∀ i j k : Fin 7, i.val % 2 = 1 ∨ j.val % 2 = 1 ∨ k.val % 2 = 1 →
        areaNumerator (i.val, j.val, k.val) = 0 := by decide
    have hz := check ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ho
    simp only [area, hz, Nat.cast_zero, zero_div]
    rcases ho with ha | hb | hc
    · exact odd_first ⟨a / 2, by omega⟩ _ _
    · rw [swap_first]
      exact odd_first ⟨b / 2, by omega⟩ _ _
    · rw [swap_last, swap_first]
      exact odd_first ⟨c / 2, by omega⟩ _ _
  have h0 : M 0 0 0 = 1 := by
    haveI : NeZero σ := ⟨Measure.toSphere_ne_zero _⟩
    change (⨍ x, x.val 0^0 * x.val 1^0 * x.val 2^0 ∂σ) = 1
    simp [average_const]
  have h2 : M 2 0 0 = 1 / 3 := by
    have hs := sphere 0 0 0
    norm_num only at hs
    rw [swap_last 0 0 2, swap_first 0 2, h0] at hs
    linarith
  have h22 : M 2 2 0 = 1 / 15 := by
    have hs := sphere 2 0 0
    norm_num only at hs
    rw [swap_last 2 0 2, fourth, h2] at hs
    linarith
  have h222 : M 2 2 2 = 1 / 105 := by
    have hs := sphere 2 2 0
    norm_num only at hs
    rw [swap_first 2 4, swap_last 4 2, fourth, h22] at hs
    linarith
  have h6 : M 6 0 0 = 1 / 7 := by
    have hs := sphere 4 0 0
    norm_num only at hs
    rw [swap_last 4 2, fourth 2, fourth 0, h22, h222] at hs
    linarith
  have check : ∀ i j k : Fin 7,
      let a := i.val
      let b := j.val
      let c := k.val
      b ≤ a → c ≤ b → a + b + c ≤ 6 → ¬(a % 2 = 1 ∨ b % 2 = 1 ∨ c % 2 = 1) →
      (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 0) ∨
      (a = 4 ∧ b = 0 ∧ c = 0) ∨ (a = 2 ∧ b = 2 ∧ c = 0) ∨ (a = 6 ∧ b = 0 ∧ c = 0) ∨
      (a = 4 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 2 ∧ c = 2) := by decide
  have cases := check ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ hab hbc h ho
  dsimp only at cases
  rcases cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    norm_num [h0, h2, h22, h222, h6, swap_last 4 2 0, fourth, area, areaNumerator]

theorem area_integral (e : Exponent) (he : e.1 + e.2.1 + e.2.2 ≤ 6) :
    area e = ⨍ x, monomial (fun i => x.val i) e
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  let P (a b c : ℕ) := M a b c = area (a, b, c)
  have first (a b c : ℕ) (h : a + b + c ≤ 6) : P b a c → P a b c := by
    have check : ∀ i j k : Fin 7,
        areaNumerator (i.val, j.val, k.val) = areaNumerator (j.val, i.val, k.val) := by decide
    unfold P area
    rw [swap_first a b, check ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩]
    exact id
  have last (a b c : ℕ) (h : a + b + c ≤ 6) : P a c b → P a b c := by
    have check : ∀ i j k : Fin 7,
        areaNumerator (i.val, j.val, k.val) = areaNumerator (i.val, k.val, j.val) := by decide
    unfold P area
    rw [swap_last a b c, check ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩]
    exact id
  have leading (a b c : ℕ) (h : a + b + c ≤ 6) (hb : b ≤ a) (hc : c ≤ a) : P a b c := by
    rcases le_total c b with hcb | hbc
    · exact sorted hb hcb h
    exact last _ _ _ h (sorted hc hbc (by omega))
  rcases e with ⟨a, b, c⟩
  change a + b + c ≤ 6 at he
  symm
  change P a b c
  by_cases hc : a ≤ c ∧ b ≤ c
  · exact last _ _ _ he (first _ _ _ (by omega) (leading _ _ _ (by omega) hc.1 hc.2))
  rcases le_total b a with hb | ha
  · exact leading _ _ _ he hb (by omega)
  exact first _ _ _ he (leading _ _ _ (by omega) ha (by omega))

end
end Max.Hypotheses.Electrostatics.Motzkin.PoissonFifty
