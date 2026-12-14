import Navier.Semantics.UnitSign.WeightedObstruction.MordellQuartic

/-! Fermat's descent between the two quartic coverings, and its conclusion.

`descent_one`: a primitive solution of `n^2 = quarticF s t`, `t ≠ 0`, gives a primitive solution of
`w^2 = quarticG u v` with `|t| = |u| |v|` or `|t| = 2 |u| |v|`. `descent_two`: a primitive solution
of `w^2 = quarticG u v`, `v ≠ 0`, gives a primitive solution of `n^2 = quarticF s t` or
`n^2 = quarticF t s` with `|v| = |s| |t|`. The second argument of `quarticF` does not grow; it
shrinks strictly unless `|u| = 1` and `|v| = |t|`, which the base cases exclude for `|t| ≥ 2`.
Hence `quartic_descent`: every primitive solution of `n^2 = quarticF σ τ` with `τ ≠ 0` has
`σ^2 = τ^2 = 1`. -/

namespace Navier.Semantics.UnitSign

set_option autoImplicit false

namespace WeightedObstruction

theorem not_dvd_prime_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) : ¬ p ∣ q :=
  fun hd => h ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)

/-- From `F` to `G`. -/
theorem descent_one {s t n : ℤ} (hst : IsCoprime s t) (ht : t ≠ 0) (hn : n ^ 2 = quarticF s t) :
    ∃ u v w : ℤ, IsCoprime u v ∧ u ≠ 0 ∧ v ≠ 0 ∧ w ^ 2 = quarticG u v ∧
      (t.natAbs = u.natAbs * v.natAbs ∨ t.natAbs = 2 * (u.natAbs * v.natAbs)) := by
  have hs := quarticF_odd hst hn
  have hs3 := quarticF_three hst hn
  have hs3' : (s : ZMod 3) ≠ 0 := fun h => hs3 ((ZMod.intCast_zmod_eq_zero_iff_dvd s 3).mp h)
  set m := |n| with hmdef
  have hm0 : 0 ≤ m := abs_nonneg n
  have hmn : m ^ 2 = s ^ 4 - 3 * s ^ 2 * t ^ 2 + 3 * t ^ 4 := by
    rw [hmdef, sq_abs]
    exact hn
  have ht4 : 0 < t ^ 4 := by positivity
  set A := 2 * s ^ 2 - 3 * t ^ 2 with hA
  set P := 2 * m + A with hP
  set M := 2 * m - A with hM
  have hPM : P * M = 3 * t ^ 4 := by
    rw [hP, hM, hA]
    linear_combination 4 * hmn
  have hm_pos : 0 < m := by
    rcases hm0.eq_or_lt with h | h
    · exfalso
      rw [← h] at hmn
      nlinarith [sq_nonneg (2 * s ^ 2 - 3 * t ^ 2)]
    · exact h
  have hP0 : 0 < P := by
    by_contra h
    push Not at h
    have : 0 < M := by rw [hM]; linarith
    nlinarith
  have hM0 : 0 < M := by
    by_contra h
    push Not at h
    nlinarith
  -- a common prime of `P` and `M` is `2`
  have hcommon : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ P → (p : ℤ) ∣ M → p = 2 := by
    intro p hp hpP hpM
    by_contra h2
    have hpA : (p : ℤ) ∣ A := by
      have h2A : (p : ℤ) ∣ ((2 : ℕ) : ℤ) * A := by
        rw [show ((2 : ℕ) : ℤ) * A = P - M by rw [hP, hM]; push_cast; ring]
        exact dvd_sub hpP hpM
      exact int_prime_dvd_of_dvd_mul hp (not_dvd_prime_of_ne hp Nat.prime_two h2) h2A
    by_cases h3 : p = 3
    · subst h3
      apply hs3
      have h1 : ((3 : ℕ) : ℤ) ∣ ((2 : ℕ) : ℤ) * s ^ 2 := by
        rw [show ((2 : ℕ) : ℤ) * s ^ 2 = A + ((3 : ℕ) : ℤ) * t ^ 2 by rw [hA]; push_cast; ring]
        exact dvd_add hpA (dvd_mul_right _ _)
      exact_mod_cast int_prime_dvd_of_dvd_pow Nat.prime_three
        (int_prime_dvd_of_dvd_mul Nat.prime_three (by norm_num) h1)
    · have hpt : (p : ℤ) ∣ t := by
        have h1 : (p : ℤ) ∣ ((3 : ℕ) : ℤ) * t ^ 4 := by
          push_cast
          rw [← hPM]
          exact dvd_mul_of_dvd_left hpP M
        exact int_prime_dvd_of_dvd_pow hp
          (int_prime_dvd_of_dvd_mul hp (not_dvd_prime_of_ne hp Nat.prime_three h3) h1)
      have hps : (p : ℤ) ∣ s := by
        have h1 : (p : ℤ) ∣ ((2 : ℕ) : ℤ) * s ^ 2 := by
          rw [show ((2 : ℕ) : ℤ) * s ^ 2 = A + 3 * t ^ 2 by rw [hA]; push_cast; ring]
          exact dvd_add hpA (dvd_mul_of_dvd_right (dvd_pow hpt (by norm_num : 2 ≠ 0)) 3)
        exact int_prime_dvd_of_dvd_pow hp
          (int_prime_dvd_of_dvd_mul hp (not_dvd_prime_of_ne hp Nat.prime_two h2) h1)
      exact not_dvd_both hp hst hps hpt
  -- the mod-3 exclusion of the order `3 u^4`, `v^4`
  have hmod3 : ∀ c u v : ℤ, (c = 1 ∨ c = 4) →
      c * s ^ 2 ≠ 3 * u ^ 4 + 6 * u ^ 2 * v ^ 2 - v ^ 4 := by
    intro c u v hc h
    have h3 := congrArg (Int.cast : ℤ → ZMod 3) h
    push_cast at h3
    have hc3 : (c : ZMod 3) = 1 := by rcases hc with rfl | rfl <;> decide
    rw [hc3] at h3
    revert h3 hs3'
    generalize (s : ZMod 3) = S
    generalize (u : ZMod 3) = U
    generalize (v : ZMod 3) = V
    revert S U V
    decide
  rcases Int.even_or_odd t with ⟨t₁, ht₁⟩ | htodd
  · -- `t` even: `P = 4 α`, `M = 4 β`
    obtain ⟨a, rfl⟩ := hs
    have ht2 : t = 2 * t₁ := by rw [ht₁]; ring
    have hmodd : Odd m := by
      by_contra h
      rw [Int.not_odd_iff_even] at h
      obtain ⟨b, hb⟩ := h
      have h2 := congrArg (Int.cast : ℤ → ZMod 2) hmn
      rw [hb, ht2] at h2
      push_cast at h2
      revert h2
      generalize (a : ZMod 2) = A'
      generalize (b : ZMod 2) = B'
      generalize (t₁ : ZMod 2) = T
      revert A' B' T
      decide
    obtain ⟨b, hb⟩ := hmodd
    set α := b + 1 + 2 * a ^ 2 + 2 * a - 3 * t₁ ^ 2 with hα
    set β := b - 2 * a ^ 2 - 2 * a + 3 * t₁ ^ 2 with hβ
    have hPα : P = 4 * α := by rw [hP, hA, hb, ht2, hα]; ring
    have hMβ : M = 4 * β := by rw [hM, hA, hb, ht2, hβ]; ring
    have hα0 : 0 < α := by linarith
    have hβ0 : 0 < β := by linarith
    have hαβ : α * β = 3 * t₁ ^ 4 := by
      have h := hPM
      rw [hPα, hMβ, ht2] at h
      linarith
    have hcop : Nat.Coprime α.natAbs β.natAbs := coprime_natAbs_of_primes fun p hp h1 h2 => by
      have hp2 : p = 2 := hcommon p hp (by rw [hPα]; exact dvd_mul_of_dvd_right h1 4)
        (by rw [hMβ]; exact dvd_mul_of_dvd_right h2 4)
      subst hp2
      have h3 := dvd_sub h1 h2
      rw [show α - β = 2 * (2 * a ^ 2 + 2 * a - 3 * t₁ ^ 2) + 1 by rw [hα, hβ]; ring] at h3
      push_cast at h3
      generalize 2 * a ^ 2 + 2 * a - 3 * t₁ ^ 2 = X at h3
      omega
    have hprod : α.natAbs * β.natAbs = 3 * t₁.natAbs ^ 4 := by
      have h := congrArg Int.natAbs hαβ
      rwa [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at h
    obtain ⟨u, v, hc, hcase⟩ := coprime_mul_eq_three_pow_four hcop hprod
    have hαe : (α.natAbs : ℤ) = α := Int.natAbs_of_nonneg hα0.le
    have hβe : (β.natAbs : ℤ) = β := Int.natAbs_of_nonneg hβ0.le
    have ht₁2 : t₁ ^ 2 = ((u : ℤ) * v) ^ 2 := by
      rw [← Int.natAbs_sq t₁, hc]
      push_cast
      ring
    have hs2 : (2 * a + 1) ^ 2 = α - β + 6 * t₁ ^ 2 := by rw [hα, hβ]; ring
    have hne : t₁.natAbs ≠ 0 := by
      intro h
      apply ht
      rw [ht2, Int.natAbs_eq_zero.mp h, mul_zero]
    rw [hc] at hne
    rcases hcase with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exfalso
      have hα' : α = 3 * (u : ℤ) ^ 4 := by rw [← hαe, hu]; push_cast; ring
      have hβ' : β = (v : ℤ) ^ 4 := by rw [← hβe, hv]; push_cast; ring
      apply hmod3 1 u v (Or.inl rfl)
      rw [one_mul, hs2, hα', hβ', ht₁2]
      ring
    · have hα' : α = (u : ℤ) ^ 4 := by rw [← hαe, hu]; push_cast; ring
      have hβ' : β = 3 * (v : ℤ) ^ 4 := by rw [← hβe, hv]; push_cast; ring
      have hcuv : Nat.Coprime u v := by
        rw [hu, hv] at hcop
        exact Nat.Coprime.coprime_dvd_left (dvd_pow_self u (by norm_num))
          (Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self v (by norm_num)) 3)
            hcop)
      refine ⟨u, v, 2 * a + 1, isCoprime_natCast hcuv, ?_, ?_, ?_, Or.inr ?_⟩
      · exact_mod_cast fun h : u = 0 => hne (by rw [h, zero_mul])
      · exact_mod_cast fun h : v = 0 => hne (by rw [h, mul_zero])
      · rw [quarticG, hs2, hα', hβ', ht₁2]
        ring
      · rw [ht2, Int.natAbs_mul, hc]
        simp
  · -- `t` odd: `P` and `M` are coprime
    have hPodd : ¬ (2 : ℤ) ∣ P := by
      obtain ⟨j, hj⟩ := htodd
      rintro ⟨q, hq⟩
      rw [hP, hA, hj] at hq
      have h1 : 2 * (m + s ^ 2 - 6 * j ^ 2 - 6 * j - 2 - q) + 1 = 0 := by linear_combination hq
      generalize m + s ^ 2 - 6 * j ^ 2 - 6 * j - 2 - q = X at h1
      omega
    have hcop : Nat.Coprime P.natAbs M.natAbs := coprime_natAbs_of_primes fun p hp h1 h2 => by
      have hp2 : p = 2 := hcommon p hp h1 h2
      subst hp2
      exact hPodd (by exact_mod_cast h1)
    have hprod : P.natAbs * M.natAbs = 3 * t.natAbs ^ 4 := by
      have h := congrArg Int.natAbs hPM
      rwa [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at h
    obtain ⟨u, v, hc, hcase⟩ := coprime_mul_eq_three_pow_four hcop hprod
    have hPe : (P.natAbs : ℤ) = P := Int.natAbs_of_nonneg hP0.le
    have hMe : (M.natAbs : ℤ) = M := Int.natAbs_of_nonneg hM0.le
    have ht2' : t ^ 2 = ((u : ℤ) * v) ^ 2 := by
      rw [← Int.natAbs_sq t, hc]
      push_cast
      ring
    have hs2 : 4 * s ^ 2 = P - M + 6 * t ^ 2 := by rw [hP, hM, hA]; ring
    have hne : t.natAbs ≠ 0 := fun h => ht (Int.natAbs_eq_zero.mp h)
    rw [hc] at hne
    rcases hcase with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exfalso
      have hP' : P = 3 * (u : ℤ) ^ 4 := by rw [← hPe, hu]; push_cast; ring
      have hM' : M = (v : ℤ) ^ 4 := by rw [← hMe, hv]; push_cast; ring
      apply hmod3 4 u v (Or.inr rfl)
      rw [hs2, hP', hM', ht2']
      ring
    · have hP' : P = (u : ℤ) ^ 4 := by rw [← hPe, hu]; push_cast; ring
      have hM' : M = 3 * (v : ℤ) ^ 4 := by rw [← hMe, hv]; push_cast; ring
      have hcuv : Nat.Coprime u v := by
        rw [hu, hv] at hcop
        exact Nat.Coprime.coprime_dvd_left (dvd_pow_self u (by norm_num))
          (Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self v (by norm_num)) 3)
            hcop)
      refine ⟨u, v, 2 * s, isCoprime_natCast hcuv, ?_, ?_, ?_, Or.inl ?_⟩
      · exact_mod_cast fun h : u = 0 => hne (by rw [h, zero_mul])
      · exact_mod_cast fun h : v = 0 => hne (by rw [h, mul_zero])
      · rw [quarticG, mul_pow, show (2 : ℤ) ^ 2 * s ^ 2 = 4 * s ^ 2 by ring, hs2, hP', hM', ht2']
        ring
      · rw [hc]
        simp

/-- From `G` back to `F`, with the arguments in either order. -/
theorem descent_two {u v w : ℤ} (huv : IsCoprime u v) (hv : v ≠ 0) (hw : w ^ 2 = quarticG u v) :
    ∃ s t n : ℤ, IsCoprime s t ∧ s ≠ 0 ∧ t ≠ 0 ∧ v.natAbs = s.natAbs * t.natAbs ∧
      (n ^ 2 = quarticF s t ∨ n ^ 2 = quarticF t s) := by
  have hu3 := quarticG_three huv hw
  set m := |w| with hmdef
  have hm0 : 0 ≤ m := abs_nonneg w
  have hmw : m ^ 2 = u ^ 4 + 6 * u ^ 2 * v ^ 2 - 3 * v ^ 4 := by
    rw [hmdef, sq_abs]
    exact hw
  have hv4 : 0 < v ^ 4 := by positivity
  have hv2 : 0 < v ^ 2 := by positivity
  set B := u ^ 2 + 3 * v ^ 2 with hB
  set P := B + m with hP
  set M := B - m with hM
  have hPM : P * M = 12 * v ^ 4 := by
    rw [hP, hM, hB]
    linear_combination -hmw
  have hB0 : 0 < B := by rw [hB]; nlinarith [sq_nonneg u]
  have hP0 : 0 < P := by rw [hP]; linarith
  have hM0 : 0 < M := by
    by_contra h
    push Not at h
    nlinarith
  have hP2 : (2 : ℤ) ∣ P := by
    have h2 := congrArg (Int.cast : ℤ → ZMod 2) hmw
    push_cast at h2
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd P 2).mp
    rw [hP, hB]
    push_cast
    revert h2
    generalize (u : ZMod 2) = U
    generalize (v : ZMod 2) = V
    generalize (m : ZMod 2) = W
    revert U V W
    decide
  obtain ⟨α, hα⟩ := hP2
  have hM2 : M = 2 * (α - m) := by rw [hM]; linarith
  set β := α - m with hβ
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by
    by_contra h
    push Not at h
    nlinarith
  have hαβ : α * β = 3 * v ^ 4 := by
    have h := hPM
    rw [hα, hM2] at h
    linarith
  have hBαβ : B = α + β := by rw [hβ]; linarith
  have hcop : Nat.Coprime α.natAbs β.natAbs := coprime_natAbs_of_primes fun p hp h1 h2 => by
    have hpB : (p : ℤ) ∣ B := hBαβ ▸ dvd_add h1 h2
    by_cases h3 : p = 3
    · subst h3
      apply hu3
      have h4 : ((3 : ℕ) : ℤ) ∣ u ^ 2 := by
        rw [show u ^ 2 = B - ((3 : ℕ) : ℤ) * v ^ 2 by rw [hB]; push_cast; ring]
        exact dvd_sub hpB (dvd_mul_right _ _)
      exact_mod_cast int_prime_dvd_of_dvd_pow Nat.prime_three h4
    · have hpv : (p : ℤ) ∣ v := by
        have h4 : (p : ℤ) ∣ ((3 : ℕ) : ℤ) * v ^ 4 := by
          push_cast
          rw [← hαβ]
          exact dvd_mul_of_dvd_left h1 β
        exact int_prime_dvd_of_dvd_pow hp
          (int_prime_dvd_of_dvd_mul hp (not_dvd_prime_of_ne hp Nat.prime_three h3) h4)
      have hpu : (p : ℤ) ∣ u := by
        have h4 : (p : ℤ) ∣ u ^ 2 := by
          rw [show u ^ 2 = B - 3 * v ^ 2 by rw [hB]; ring]
          exact dvd_sub hpB (dvd_mul_of_dvd_right (dvd_pow hpv (by norm_num : 2 ≠ 0)) 3)
        exact int_prime_dvd_of_dvd_pow hp h4
      exact not_dvd_both hp huv hpu hpv
  have hprod : α.natAbs * β.natAbs = 3 * v.natAbs ^ 4 := by
    have h := congrArg Int.natAbs hαβ
    rwa [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at h
  obtain ⟨s, t, hc, hcase⟩ := coprime_mul_eq_three_pow_four hcop hprod
  have hαe : (α.natAbs : ℤ) = α := Int.natAbs_of_nonneg hα0.le
  have hβe : (β.natAbs : ℤ) = β := Int.natAbs_of_nonneg hβ0.le
  have hv2' : v ^ 2 = ((s : ℤ) * t) ^ 2 := by
    rw [← Int.natAbs_sq v, hc]
    push_cast
    ring
  have hu2 : u ^ 2 = α + β - 3 * v ^ 2 := by rw [← hBαβ, hB]; ring
  have hne : v.natAbs ≠ 0 := fun h => hv (Int.natAbs_eq_zero.mp h)
  rw [hc] at hne
  have hs0 : (s : ℤ) ≠ 0 := by exact_mod_cast fun h : s = 0 => hne (by rw [h, zero_mul])
  have ht0 : (t : ℤ) ≠ 0 := by exact_mod_cast fun h : t = 0 => hne (by rw [h, mul_zero])
  have hsize : v.natAbs = (s : ℤ).natAbs * (t : ℤ).natAbs := by rw [hc]; simp
  rcases hcase with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · have hα' : α = 3 * (s : ℤ) ^ 4 := by rw [← hαe, hs]; push_cast; ring
    have hβ' : β = (t : ℤ) ^ 4 := by rw [← hβe, ht]; push_cast; ring
    have hcst : Nat.Coprime s t := by
      rw [hs, ht] at hcop
      exact Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self s (by norm_num)) 3)
        (Nat.Coprime.coprime_dvd_right (dvd_pow_self t (by norm_num)) hcop)
    refine ⟨s, t, u, isCoprime_natCast hcst, hs0, ht0, hsize, Or.inr ?_⟩
    rw [quarticF, hu2, hα', hβ', hv2']
    ring
  · have hα' : α = (s : ℤ) ^ 4 := by rw [← hαe, hs]; push_cast; ring
    have hβ' : β = 3 * (t : ℤ) ^ 4 := by rw [← hβe, ht]; push_cast; ring
    have hcst : Nat.Coprime s t := by
      rw [hs, ht] at hcop
      exact Nat.Coprime.coprime_dvd_left (dvd_pow_self s (by norm_num))
        (Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self t (by norm_num)) 3)
          hcop)
    refine ⟨s, t, u, isCoprime_natCast hcst, hs0, ht0, hsize, Or.inl ?_⟩
    rw [quarticF, hu2, hα', hβ', hv2']
    ring

theorem natAbs_eq_one_of_sq {a : ℤ} (h : a ^ 2 = 1) : a.natAbs = 1 := by
  have h1 : (a.natAbs : ℤ) ^ 2 = 1 := by rw [Int.natAbs_sq]; exact h
  have h2 : a.natAbs ^ 2 = 1 := by exact_mod_cast h1
  rcases pow_eq_one_iff.mp h2 with h | h
  · exact h
  · norm_num at h

theorem sq_of_natAbs {a : ℤ} {k : ℕ} (h : a.natAbs = k) : a ^ 2 = (k : ℤ) ^ 2 := by
  rw [← Int.natAbs_sq a, h]

/-- Fermat's descent: a primitive solution of `n^2 = quarticF σ τ` with `τ ≠ 0` has
`σ^2 = τ^2 = 1`. -/
theorem quartic_descent (k : ℕ) : ∀ σ τ n : ℤ, τ.natAbs = k → IsCoprime σ τ → τ ≠ 0 →
    n ^ 2 = quarticF σ τ → σ ^ 2 = 1 ∧ τ ^ 2 = 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro σ τ n hk hστ hτ hn
  have hk1 : 1 ≤ k := by
    have := Int.natAbs_ne_zero.mpr hτ
    omega
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
  · have hτ2 : τ ^ 2 = 1 := by rw [sq_of_natAbs hk]; norm_num
    exact ⟨quarticF_base_one hτ2 hn, hτ2⟩
  · exfalso
    obtain ⟨u, v, w, huv, hu0, hv0, hw, hsize⟩ := descent_one hστ hτ hn
    obtain ⟨s, t, n', hst, hs0, ht0, hvst, hn'⟩ := descent_two huv hv0 hw
    obtain ⟨σ', τ', h1, h2, h3, h4, h5⟩ : ∃ σ' τ' : ℤ, IsCoprime σ' τ' ∧ τ' ≠ 0 ∧
        n' ^ 2 = quarticF σ' τ' ∧ τ'.natAbs ≤ v.natAbs ∧ σ'.natAbs * τ'.natAbs = v.natAbs := by
      have hs1 := Int.natAbs_pos.mpr hs0
      have ht1 := Int.natAbs_pos.mpr ht0
      rcases hn' with h | h
      · exact ⟨s, t, hst, ht0, h, by rw [hvst]; nlinarith, hvst.symm⟩
      · exact ⟨t, s, hst.symm, hs0, h, by rw [hvst]; nlinarith, by rw [hvst]; ring⟩
    have hu1 := Int.natAbs_pos.mpr hu0
    have hv1 := Int.natAbs_pos.mpr hv0
    have hv_le : v.natAbs ≤ k := by
      rw [← hk]
      rcases hsize with h | h <;> rw [h] <;> nlinarith
    by_cases hlt : τ'.natAbs < k
    · obtain ⟨hσ1, hτ1⟩ := ih _ hlt σ' τ' n' rfl h1 h2 h3
      have hvabs : v.natAbs = 1 := by
        rw [← h5, natAbs_eq_one_of_sq hσ1, natAbs_eq_one_of_sq hτ1]
      have hu2 : u ^ 2 = 1 := quarticG_base_one (by rw [sq_of_natAbs hvabs]; norm_num) hw
      have huabs := natAbs_eq_one_of_sq hu2
      rcases hsize with h | h
      · rw [huabs, hvabs] at h
        omega
      · rw [huabs, hvabs] at h
        have hτ4 : τ ^ 2 = 4 := by rw [sq_of_natAbs h]; norm_num
        exact quarticF_base_two hτ4 (quarticF_odd hστ hn) hn
    · push Not at hlt
      have hvk : v.natAbs = k := le_antisymm hv_le (le_trans hlt h4)
      rcases hsize with h | h
      · have huabs : u.natAbs = 1 := by
          rw [hk, hvk] at h
          nlinarith
        have hu2 : u ^ 2 = 1 := by rw [sq_of_natAbs huabs]; norm_num
        have hv2 := quarticG_base_left hu2 hw
        rw [sq_of_natAbs hvk] at hv2
        have : (2 : ℤ) ≤ k := by exact_mod_cast hk2
        nlinarith
      · rw [hk, hvk] at h
        nlinarith

end WeightedObstruction

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.WeightedObstruction.quartic_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.WeightedObstruction.quartic_descent
