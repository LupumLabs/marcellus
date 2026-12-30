import Max.Hypotheses.PolyMax.Annulus.Probe.Locate

/-! # A uniform field threshold at a prescribed spatial resolution -/

namespace Max.Hypotheses.PolyMax.Annulus.Probe

open Finset WeakCore ComplexDegree

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {o : Fin n} {M K η : ℝ} {t : Fin 10 → ℕ}

/-- Residual tolerance for a spatial cover by balls of radius `η`. -/
def tolerance (n : ℕ) (M η : ℝ) : ℝ :=
  let K := M^14000
  1 / (K^16 * (K^120/η)^degree (n+10))

theorem tolerance_pos (n : ℕ) (pm : 0 < M) (pos : 0 < η) : 0 < tolerance n M η := by
  simp only [tolerance]
  positivity

private theorem comparison (large : 8 ≤ K) (pos : 0 < η) (unit : η ≤ 1)
    {d : ℕ} (pd : 0 < d) :
    let R := (K^120/η)^d
    let δ := η/K^2
    1 < R ∧ K * (1/(K^16*R)) ≤ 1/(8*R) ∧
      δ ≤ 10 * (2*K^100) ∧ 1/R < (δ/(10 * (2*K^100)))^d := by
  have high : 1 < K := by linarith
  have one : 1 ≤ K := high.le
  have lt : 1 < K^120/η := by
    rw [one_lt_div pos]
    exact unit.trans_lt (one_lt_pow₀ high (by decide))
  have big := one_lt_pow₀ lt pd.ne'
  have cost : 8*K ≤ K^16 := calc
    _ ≤ K*K := by gcongr
    _ = K^2 := (sq _).symm
    _ ≤ _ := pow_le_pow_right₀ one (by decide)
  have room := lt_of_lt_of_le (by norm_num : (20:ℝ) < 8^18)
    (show (8:ℝ)^18 ≤ K^18 by gcongr)
  refine ⟨big,?_,?_,?_⟩
  · rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right cost
      (by positivity : 0 ≤ (K^120/η)^d)]
  · exact (div_le_self pos.le (one_le_pow₀ one)).trans (unit.trans
      (by linarith [one_le_pow₀ (n := 100) one]))
  rw [one_div,← inv_pow,inv_div]
  apply pow_lt_pow_left₀ _ (by positivity) pd.ne'
  field_simp
  linarith

theorem locate_at (scale : Scale p o M) (frame : Frame p o M t)
    (peak : |q o| = 1) (cap : ∀ i, |q i| ≤ 1) (pos : 0 < η) (unit : η ≤ 1) :
    ∃ s : Finset (Fin 10 → ℂ), s.card ≤ degree (n+10) ∧
      ∀ x, Small p q M (tolerance n M η) x →
        ∃ z ∈ s, Fits (p o) t (η/(M^14000)^2) z x := by
  have pd : 0 < degree (n+10) := by
    unfold degree
    have : 0 < n+10-1 := by omega
    positivity
  obtain ⟨big,cost,small,room⟩ := comparison frame.scale.large pos unit pd
  exact locate scale frame peak cap big (tolerance_pos _ scale.pos pos) cost
    (by have := scale.pos; positivity) small room

end
end Max.Hypotheses.PolyMax.Annulus.Probe
