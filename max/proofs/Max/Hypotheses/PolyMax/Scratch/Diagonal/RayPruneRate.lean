import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneRecord

/-! # Fixed positive survival after an unbounded saving

A record also satisfies the one-step jump test. Saving r labels on
that same record costs a factor strictly greater than 2^floor(r/d).
Consequently a fixed positive fraction at a saving tending to infinity
suffices, even if the fraction and the savings depend on d and the
hypothesis is tested only on those records.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneRate

open Challenge SignSpread Filter RayPruneRecord

set_option autoImplicit false

variable {n m d r : ℕ} {α : ℝ}

theorem loss {A B : ℕ} (h : 2*A^d < B^d) : B < 2*d*(B-A) := by
  have ab : A < B := lt_of_not_ge fun bad =>
    h.not_ge ((Nat.pow_le_pow_left bad d).trans (Nat.le_mul_of_pos_left _ (by decide)))
  have bp : 0 < (B:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt ab
  have cmp : (A:ℝ)^d/B^d < 1/2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have ht : (2:ℝ)*A^d < B^d := by exact_mod_cast h
    linarith
  have low := one_add_mul_sub_le_pow (show (-1:ℝ) ≤ (A:ℝ)/B by
    exact le_trans (by norm_num : (-1:ℝ) ≤ 0) (by positivity)) d
  rw [div_pow] at low
  have bound := low.trans_lt cmp
  field_simp at bound
  have ans : (B:ℝ) < 2*d*(((B-A:ℕ):ℝ)) := by
    rw [Nat.cast_sub ab.le]
    linarith
  exact_mod_cast ans

theorem jump (hn : 0 < n) (a : Record n d) : DeleteRate.Jump n d := by
  have step := a.all (n-1) (by omega)
  rw [show n-(n-1) = 1 by omega,pow_one] at step
  refine ⟨high a, (loss step).trans_le ?_⟩
  exact Nat.mul_le_mul_right _ (by omega)

theorem obstruction (a : Record n d) (hm : m < n) (save : r ≤ n-m)
    (kept : α * maxCount n ≤ (maxCount m : ℝ)) :
    (2:ℝ)^(r/d) * α < 1 := by
  have live : 0 < (maxCount n : ℝ) := by
    exact_mod_cast Nat.zero_lt_of_lt (high a)
  apply lt_of_mul_lt_mul_right _ live.le
  rw [mul_assoc,one_mul]
  apply (mul_le_mul_of_nonneg_left kept (by positivity : (0:ℝ) ≤ 2^(r/d))).trans_lt
  exact_mod_cast cap a hm save

theorem recurrence
    (kept : ∀ d : ℕ, 0 < d → ∃ α : ℝ, 0 < α ∧ ∃ r : ℕ → ℕ,
      Tendsto r atTop atTop ∧ ∀ᶠ n in atTop, Record n d →
        ∃ m : ℕ, m+r n ≤ n ∧ α*maxCount n ≤ (maxCount m : ℝ)) : Rate.Subexp := by
  apply criterion.mp
  intro d hd
  obtain ⟨α,pos,r,unbounded,works⟩ := kept d hd
  obtain ⟨k,big⟩ := pow_unbounded_of_one_lt (1/α) (by norm_num : (1:ℝ) < 2)
  filter_upwards [works,(tendsto_atTop.1 unbounded) (k*d+1)] with n witness many
  intro a
  obtain ⟨m,save,hit⟩ := witness a
  have fee := obstruction (m := m) (r := r n) a (by omega) (by omega) hit
  have bits := (Nat.le_div_iff_mul_le hd).mpr (show k*d ≤ r n by omega)
  exact fee.not_ge (((div_lt_iff₀ pos).mp big).le.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) bits) pos.le))

theorem sufficient {r : ℕ → ℕ} (ap : 0 < α) (rising : Tendsto r atTop atTop)
    (kept : ∀ᶠ n in atTop, ∃ m : ℕ, m+r n ≤ n ∧ α*maxCount n ≤ (maxCount m : ℝ)) :
    Rate.Subexp :=
  recurrence fun _ _ => ⟨α,ap,r,rising,kept.mono fun _ save _ => save⟩

end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneRate
