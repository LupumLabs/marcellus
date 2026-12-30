import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldWall

/-! # Cubic cost in the number of derivative bits

Use the physical residual map with the varying strength eliminated.
A lower derivative test at K bits buys a barrier at 2K plus a
universal number of bits. The spatial count applies to the entire
line of strengths, including events with no prescribed starting root.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldPrecision

open EventZeros EventBarrier FoldGain FoldWall

set_option autoImplicit false
noncomputable section


variable {C : ℝ}

theorem enough (one : 1 ≤ C) :
    ∃ B : ℕ, ∀ {K L : ℕ}, 2*K+B ≤ L → 2*(tol L * FoldBox.wide C) < tol K * radius C K := by
  have cp : 0 < C := by linarith
  have wp : 0 < FoldBox.wide C := lt_of_lt_of_le (by positivity) (le_max_left ..)
  obtain ⟨B,hb⟩ := pow_unbounded_of_one_lt (32*C*FoldBox.wide C)
    (by norm_num : (1:ℝ) < 2)
  refine ⟨B,?_⟩
  intro K L le
  have sub : tol L ≤ tol (2*K+B) := by
    unfold tol
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le)
  have low : 32*C*FoldBox.wide C / 2^B < 1 := (div_lt_one (by positivity)).mpr hb
  have t := positive K
  calc
    _ ≤ 2*(tol (2*K+B) * FoldBox.wide C) := by gcongr
    _ = tol K^2 / (16*C) * (32*C*FoldBox.wide C / 2^B) := by
      unfold tol
      rw [pow_add,Nat.mul_comm 2 K,pow_mul]
      field_simp
      ring
    _ < tol K^2 / (16*C) := mul_lt_of_lt_one_right (by positivity) low
    _ = _ := by unfold radius; ring

theorem resolved :
    ∃ B : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {i : Fin n} {x : Space} {K L : ℕ}, q i ≠ 0 → Vanishing p q i x →
      Gain p q i x K → 2*K+B ≤ L → Resolved p q i L x := by
  obtain ⟨C,one,control⟩ := FoldControl.uniform
  obtain ⟨B,fit⟩ := enough one
  refine ⟨B,?_⟩
  intro n _ p q i x K L live z lower room
  exact wall one (control z.1 live) live z lower (fit room)

theorem count :
    ∃ A : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {i : Fin n} {K : ℕ}, q i ≠ 0 → ∀ T : Finset Space,
        (∀ x ∈ T, Vanishing p q i x ∧ Gain p q i x K) → T.card ≤ A*n*(K+1)^3 := by
  obtain ⟨B,f⟩ := resolved
  refine ⟨factor*(B+2)^3,?_⟩
  intro n _ p q i K live T good
  have h := EventBarrier.count (p := p) (L := 2*K+B) live T (fun x hx =>
    f live (good x hx).1 (good x hx).2 le_rfl)
  have le : 2*K+B+1 ≤ (B+2)*(K+1) := by nlinarith
  exact h.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 3)).trans_eq (by ring))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldPrecision
