import Max.Arithmetic.DyadicPencilRelations

/-! The order step is controlled by a second difference at the three nodes. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation.Deletion

open Module Polynomial

set_option autoImplicit false

noncomputable section

variable {V n t : ℕ}

/-- At scale 2^V, order translation by this many rows per branch
preserves the marked relations after their common shift. -/
def period (V : ℕ) := 2 ^ (2 * V - 5)

theorem doubling (m : ℕ) :
    ∃ A B : ℤ[X],
      (X - 8) ^ (2 ^ m) = X ^ (2 ^ m) + 8 * 2 ^ m * A ∧
      (X - 80) ^ (2 ^ m) = X ^ (2 ^ m) + 16 * 2 ^ m * A + 64 * 2 ^ m * B ∧
      (0 < m → ∃ R : ℤ[X], B = X ^ (2 ^ m - 2) * (1 - X) + 2 * R) := by
  induction m with
  | zero => exact ⟨-1, -1, by norm_num; ring, by norm_num; ring, by omega⟩
  | succ m ih =>
    obtain ⟨A, B, ha, hb, hr⟩ := ih
    let x := (X : ℤ[X]) ^ (2 ^ m)
    let b := A ^ 2 + 16 * A * B + 32 * B ^ 2
    refine ⟨x * A + 4 * 2 ^ m * A ^ 2, x * B + 2 ^ m * b, ?_, ?_, ?_⟩
    · rw [pow_succ (2 : ℕ), pow_mul, pow_mul, ha, pow_succ (2 : ℤ[X])]
      unfold x
      ring
    · rw [pow_succ (2 : ℕ), pow_mul, pow_mul, hb, pow_succ (2 : ℤ[X])]
      unfold x b
      ring
    · intro _
      cases m with
      | zero =>
        have hA : A = -1 := by
          norm_num at ha
          apply mul_left_cancel₀ (show (8 : ℤ[X]) ≠ 0 by norm_num)
          linear_combination -ha
        have hB : B = -1 := by
          norm_num [hA] at hb
          apply mul_left_cancel₀ (show (64 : ℤ[X]) ≠ 0 by norm_num)
          linear_combination -hb
        exact ⟨24, by norm_num [b, x, hA, hB]; ring⟩
      | succ k =>
        obtain ⟨R, hR⟩ := hr (by omega)
        refine ⟨x * R + 2 ^ k * b, ?_⟩
        have hk : 2 ≤ 2 ^ (k + 1) := by
          rw [pow_succ]
          have : 0 < 2 ^ k := by positivity
          omega
        have he : 2 ^ (k + 1 + 1) - 2 = 2 ^ (k + 1) + (2 ^ (k + 1) - 2) := by
          rw [pow_succ _ (k + 1)]
          omega
        rw [he, pow_add (X : ℤ[X]) (2 ^ (k + 1)), pow_succ (2 : ℤ[X]) k]
        unfold x
        linear_combination X ^ (2 ^ (k + 1)) * hR

theorem period_returns (hv : 3 ≤ V) : Returns (2 ^ V) (period V) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hv
  unfold period
  rw [show 2 * (3 + k) - 5 = k + k + 1 by omega]
  obtain ⟨A, B, ha, hb, _⟩ := doubling (k + k + 1)
  refine ⟨2 ^ k * A, B, ?_, ?_⟩
  · rw [ha, map_pow, C_ofNat]
    ring
  · rw [hb, map_pow, C_ofNat]
    ring

variable {h : ℤ}

private theorem low_even {F A U : ℤ[X]} {k : ℕ} (hk : k < t)
    (hf : X ^ k * F = X ^ t * U + 2 * A) : Even (F.coeff 0) := by
  have hc := congrArg (fun P : ℤ[X] => P.coeff k) hf
  rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_add, coeff_X_pow_mul',
    if_neg (by omega), zero_add, two_mul, coeff_add] at hc
  exact ⟨_, hc⟩

private theorem length_add {E W : Type*} [AddCommGroup E] [Module Binary E]
    [AddCommGroup W] [Module Binary W] {s : End Binary E} {v : E} {s' : End Binary W} {w : W}
    (hv : Dies s v) (hl : ∀ k < t, (s' ^ k) w ≠ 0)
    (he : ∀ k, (s' ^ (t + k)) w = 0 ↔ (s ^ k) v = 0) :
    length s' w = t + length s v := by
  have hu := (he _).mpr (dies_at _ _ hv)
  have hw : Dies s' w := ⟨_, hu⟩
  apply le_antisymm ((length_le_iff _ _ hw _).mpr hu)
  have h₀ := dies_at _ _ hw
  have h₁ : t ≤ length s' w := le_of_not_gt fun h => hl _ h h₀
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le h₁
  rw [hi] at h₀ ⊢
  exact Nat.add_le_add_left ((length_le_iff _ _ hv _).mpr ((he i).mp h₀)) t

theorem dies_all (v : Q n h) : Dies (delta n h) v := by
  have hv : v ∈ orbit (delta n h) (alpha n h) ⊔ orbit (delta n h) (beta n h) := by
    rw [generated]
    trivial
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
  exact ⟨_, dies_add _ _ ⟨_, kill_orbit _ _ (kill_alpha n h) hu⟩
    ⟨_, kill_orbit _ _ (kill_beta n h) hw⟩⟩

theorem pair_length (hh : h ≠ 0) (ht : Returns h t) {F G : ℤ[X]}
    (hp : ¬Even (F.coeff 0) ∨ ¬Even (G.coeff 0)) :
    length (delta (t + n) h) (pair (t + n) h F G) = t + length (delta n h) (pair n h F G) := by
  apply length_add (dies_all _)
  · intro k hk hz
    rw [← pair_shift, pair_return hh ht] at hz
    obtain ⟨A, B, F₀, G₀, hf, hg, _⟩ := hz
    exact hp.elim (fun h => h (low_even hk hf)) fun h => h (low_even hk hg)
  · intro k
    rw [pow_add, End.mul_apply, ← pair_shift, pair_return_shift hh ht, pair_shift]

theorem p_return (hh : h ≠ 0) (ht : Returns h t) (n : ℕ) : p (t + n) h = t + p n h := by
  simpa only [p, pair_constants, one_smul, zero_smul, add_zero] using
    pair_length (n := n) (F := C 1) (G := C 0) hh ht (Or.inl (by simp))

theorem q_return (hh : h ≠ 0) (ht : Returns h t) (n : ℕ) : q (t + n) h = t + q n h := by
  simpa only [q, pair_constants, one_smul, zero_smul, zero_add] using
    pair_length (n := n) (F := C 0) (G := C 1) hh ht (Or.inr (by simp))

theorem coupled_length_return (hh : h ≠ 0) (ht : Returns h t) (n : ℕ) :
    length (delta (t + n) h) (alpha (t + n) h + beta (t + n) h) =
      t + length (delta n h) (alpha n h + beta n h) := by
  simpa only [pair_constants, one_smul] using
    pair_length (n := n) (F := C 1) (G := C 1) hh ht (Or.inl (by simp))

theorem deletion_return (hh : h ≠ 0) (ht : Returns h t) (n : ℕ) :
    simplified (t + n) h = coupled (t + n) h ↔ simplified n h = coupled n h := by
  have hs := simplified_add (t + n) h
  have hc := coupled_add (t + n) h
  rw [p_return hh ht] at hs
  rw [coupled_length_return hh ht] at hc
  have hs₀ := simplified_add n h
  unfold p at hs hs₀
  have := coupled_add n h
  omega

end
end Max.Arithmetic.DyadicPencil.Evaluation.Deletion
