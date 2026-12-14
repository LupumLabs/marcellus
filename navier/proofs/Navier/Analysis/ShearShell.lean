import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exterior localization for the (1,1) shear chain at amplitude 24

The scalar profile uses both links of norm at most 20. We compare on the
infinite half chains directly. A first positive excess over the profile would
propagate outwards, contradicting the decay forced by boundedness and the
growing diffusion diagonal. Zero extension includes a finite compression.
-/

namespace Navier.Shear.Chain

open Set

set_option autoImplicit false
noncomputable section

/-- Radius five contains the sensor and the derivative seeds. -/
def shell : ℕ → ℝ
  | 0 => 1
  | n + 1 => if n + 1 ≤ 5 then 1 else shell n * (40 / ((↑(n + 1) : ℝ)^2 + 2))

theorem shell_pos (n : ℕ) : 0 < shell n := by
  induction n with
  | zero => simp [shell]
  | succ n ih =>
    rw [shell]
    split <;> positivity

theorem shell_core {n : ℕ} (hn : n ≤ 5) : shell n = 1 := by
  cases n with
  | zero => rfl
  | succ n => rw [shell, if_pos hn]

theorem shell_succ {n : ℕ} (hn : 5 ≤ n) :
    shell (n + 1) = shell n * (40 / ((↑(n + 1) : ℝ)^2 + 2)) := by
  rw [shell, if_neg (by omega)]

/-- Imposing monotonicity from the core would reject this profile. -/
theorem shell_six_gt_one : 1 < shell 6 := by
  norm_num [shell]

private theorem diffusion_lower {n : ℕ} (hn : 6 ≤ n) :
    38 ≤ (n : ℝ)^2 + 2 := by
  have h : (6 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- The inward link consumes half the diagonal. The outward one consumes
strictly less, even at the first exterior site. -/
theorem shell_strict {n : ℕ} (hn : 6 ≤ n) :
    20 * (shell (n - 1) + shell (n + 1)) < ((n : ℝ)^2 + 2) * shell n := by
  have hin : ((n : ℝ)^2 + 2) * shell n = 40 * shell (n - 1) := by
    have h := shell_succ (n := n - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
    rw [h, ← mul_div_assoc, mul_div_cancel₀ _ (by positivity : (n : ℝ)^2 + 2 ≠ 0),
      mul_comm]
  have hout : 20 * shell (n + 1) ≤ 16 * shell n := by
    have h : (7 : ℝ) ≤ ↑(n + 1) := by exact_mod_cast (show 7 ≤ n + 1 by omega)
    have hr : 40 / ((↑(n + 1) : ℝ)^2 + 2) ≤ 4 / 5 :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    rw [shell_succ (by omega : 5 ≤ n)]
    linarith only [mul_le_mul_of_nonneg_left hr (shell_pos n).le]
  linarith only [hin, hout, mul_le_mul_of_nonneg_right (diffusion_lower hn) (shell_pos n).le,
    shell_pos n]

/-- Only positive excesses need satisfy the difference inequality. -/
private theorem excess_nonpos {e : ℕ → ℝ} {B : ℝ} (hB : ∀ n, e n ≤ B) (h₅ : e 5 ≤ 0)
    (hd : ∀ n, 6 ≤ n → 0 < e n →
      ((n : ℝ)^2 + 2) * e n ≤ 20 * (e (n - 1) + e (n + 1))) :
    ∀ n, 5 ≤ n → e n ≤ 0 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h₅
  | succ n hn ih =>
    by_contra! hpos
    -- At the first violation the inward excess is nonpositive. From the
    -- next site on, the diagonal dominates the sum of both link bounds.
    have grow : ∀ m, n + 1 ≤ m → e (n + 1) ≤ e m ∧ e m ≤ e (m + 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        refine ⟨le_rfl, ?_⟩
        have h := hd (n + 1) (by omega) hpos
        rw [Nat.add_sub_cancel] at h
        linarith only [h, ih, hpos, mul_le_mul_of_nonneg_right
          (diffusion_lower (by omega : 6 ≤ n + 1)) hpos.le]
      | succ m hm ih' =>
        have hp := hpos.trans_le (ih'.1.trans ih'.2)
        have h := hd (m + 1) (by omega) hp
        rw [Nat.add_sub_cancel] at h
        have hm' : (7 : ℝ) ≤ ↑(m + 1) := by exact_mod_cast (show 7 ≤ m + 1 by omega)
        have hl : 40 ≤ (↑(m + 1) : ℝ)^2 + 2 := by nlinarith
        exact ⟨ih'.1.trans ih'.2, by
          linarith only [ih'.2, h, mul_le_mul_of_nonneg_right hl hp.le]⟩
    -- Bounded neighbors force every positive excess below 40 B / d_m.
    obtain ⟨k, hk⟩ := exists_nat_gt (40 * B / e (n + 1))
    let m := max k (n + 1)
    have hm : n + 1 ≤ m := le_max_right _ _
    have hlow := (grow m hm).1
    have hk' : (k : ℝ) ≤ m := by exact_mod_cast (le_max_left k (n + 1))
    have hlarge : 40 * B < ((m : ℝ)^2 + 2) * e (n + 1) :=
      (div_lt_iff₀ hpos).mp (hk.trans_le (by nlinarith))
    linarith only [hlarge, mul_le_mul_of_nonneg_left hlow (by positivity :
      0 ≤ (m : ℝ)^2 + 2), hd m (by omega) (hpos.trans_le hlow), hB (m - 1), hB (m + 1)]

/-- Infinite half-chain comparison. The uniform bound can be larger than
the boundary value. The recurrence is needed only if the profile is exceeded,
so a maximum attained at the initial time needs no differential inequality. -/
theorem shell_compare {a : ℕ → ℝ} {M B : ℝ} (hM : 0 ≤ M) (hB : ∀ n, a n ≤ B)
    (h₅ : a 5 ≤ M) (hstep : ∀ n, 6 ≤ n → M * shell n < a n →
      ((n : ℝ)^2 + 2) * a n ≤ 20 * (a (n - 1) + a (n + 1))) :
    ∀ n, 5 ≤ n → a n ≤ M * shell n := by
  intro n hn
  apply sub_nonpos.mp
  refine excess_nonpos (e := fun k => a k - M * shell k) (B := B) ?_ ?_ ?_ n hn
  · exact fun k => (sub_le_self _ (mul_nonneg hM (shell_pos k).le)).trans (hB k)
  · simpa [shell_core (le_refl 5)] using sub_nonpos.mpr h₅
  · intro k hk he
    linarith only [hstep k hk (sub_pos.mp he),
      mul_le_mul_of_nonneg_left (shell_strict hk).le hM]

/-- Without a uniform bound, even an everywhere positive profile satisfying
the recurrence at every exterior site can violate comparison at six.
The square of the factorial feeds each site from the next one out. -/
theorem shell_unbounded_counterexample :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧
      (∀ n : ℕ, 6 ≤ n → ((n : ℝ)^2 + 2) * a n ≤ 20 * (a (n - 1) + a (n + 1))) ∧
      a 5 * shell 6 < a 6 := by
  let a := fun n : ℕ => (n.factorial : ℝ)^2
  have hp (n : ℕ) : 0 < a n := by
    have h := Nat.factorial_pos n
    unfold a
    positivity
  refine ⟨a, hp, ?_, by norm_num [a, Nat.factorial, shell]⟩
  intro n _
  have hs : a (n + 1) = ((n : ℝ) + 1)^2 * a n := by
    simp [a, Nat.factorial_succ, mul_pow]
  have hd : (n : ℝ)^2 + 2 ≤ 20 * ((n : ℝ) + 1)^2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [hs]
  linarith only [mul_le_mul_of_nonneg_right hd (hp n).le, hp (n - 1)]

/-- The boundary at ±5 and the two half chains. No symmetry of the data is
required. On the negative side the roles of the two links are interchanged. -/
theorem shell_compare_int {a : ℤ → ℝ} {M B : ℝ} (hM : 0 ≤ M) (hB : ∀ n, a n ≤ B)
    (hcore : ∀ n : ℤ, n.natAbs ≤ 5 → a n ≤ M)
    (hstep : ∀ n : ℤ, 6 ≤ n.natAbs → M * shell n.natAbs < a n →
      ((n : ℝ)^2 + 2) * a n ≤ 20 * (a (n - 1) + a (n + 1))) :
    ∀ n : ℤ, a n ≤ M * shell n.natAbs := by
  intro n
  by_cases h : n.natAbs ≤ 5
  · rw [shell_core h, mul_one]
    exact hcore n h
  rcases le_or_gt 0 n with hn | hn
  · have hp := shell_compare (a := fun k => a k) hM (fun k => hB k)
      (hcore _ (by decide)) (by
        intro k hk he
        have hk' : 1 ≤ k := by omega
        simpa [Nat.cast_sub hk'] using hstep k (by simpa) (by simpa using he))
      n.natAbs (by omega)
    rwa [show (n.natAbs : ℤ) = n by omega] at hp
  · have hp := shell_compare (a := fun k => a (-k)) hM (fun k => hB (-k))
      (hcore _ (by decide)) (by
        intro k hk he
        have hs := hstep (-↑k) (by simpa) (by simpa using he)
        rw [show -(k : ℤ) - 1 = -↑(k + 1) by omega,
          show -(k : ℤ) + 1 = -↑(k - 1) by omega, add_comm (a _)] at hs
        simpa using hs)
      n.natAbs (by omega)
    rwa [show -(n.natAbs : ℤ) = n by omega] at hp

/-! ## Application on a closed slab of physical time -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At a noninitial maximum the left slopes of squared norm are nonnegative,
including at the final time. This avoids differentiating the norm at zero. -/
private theorem max_balance {u : ℝ → E} {f : E} {T t d : ℝ} (ht : t ∈ Ioc 0 T)
    (hm : IsMaxOn (fun s => ‖u s‖) (Icc 0 T) t) (hp : 0 < ‖u t‖)
    (hd : HasDerivWithinAt u (f - d • u t) (Icc 0 T) t) : d * ‖u t‖ ≤ ‖f‖ := by
  have hleft := hd.norm_sq.mono (show Ico 0 t ⊆ Icc 0 T from
    fun _ hx => ⟨hx.1, hx.2.le.trans ht.2⟩)
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Ico 0 t)).mp hleft
  haveI := right_nhdsWithin_Ico_neBot ht.1
  have hsign : 0 ≤ 2 * inner ℝ (u t) (f - d • u t) := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr
      (pow_le_pow_left₀ (norm_nonneg _) (hm ⟨hs.1, hs.2.le.trans ht.2⟩) 2))
      (sub_nonpos.mpr hs.2.le)
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hsign
  apply le_of_mul_le_mul_left _ hp
  linarith only [hsign, real_inner_le_norm (u t) f]

/-- Exterior comparison for a forward or adjoint block trajectory, including
an initially nonzero exterior as needed for the reverse trial. The forcing is
the sum of the two neighboring contributions. A uniform bound on the slab
suffices, with no convergence or attainment assumption at spatial infinity. -/
theorem shell_orbit {u : ℤ → ℝ → E} {M B T : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hc : ∀ n, ContinuousOn (u n) (Icc 0 T))
    (hB : ∀ n, ∀ t ∈ Icc 0 T, ‖u n t‖ ≤ B)
    (hcore : ∀ n : ℤ, n.natAbs ≤ 5 → ∀ t ∈ Icc 0 T, ‖u n t‖ ≤ M)
    (hseed : ∀ n : ℤ, 6 ≤ n.natAbs → ‖u n 0‖ ≤ M * shell n.natAbs)
    (hd : ∀ n : ℤ, 6 ≤ n.natAbs → ∀ t ∈ Ioc 0 T, ∃ f : E,
      HasDerivWithinAt (u n) (f - ((n : ℝ)^2 + 2) • u n t) (Icc 0 T) t ∧
      ‖f‖ ≤ 20 * (‖u (n - 1) t‖ + ‖u (n + 1) t‖)) :
    ∀ n : ℤ, ∀ t ∈ Icc 0 T, ‖u n t‖ ≤ M * shell n.natAbs := by
  choose τ hτ hmax using fun n =>
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) (hc n).norm
  let a := fun n => ‖u n (τ n)‖
  have hstep (n : ℤ) (hn : 6 ≤ n.natAbs) (he : M * shell n.natAbs < a n) :
      ((n : ℝ)^2 + 2) * a n ≤ 20 * (a (n - 1) + a (n + 1)) := by
    have ht : τ n ∈ Ioc 0 T := by
      refine ⟨(hτ n).1.lt_of_ne ?_, (hτ n).2⟩
      intro h
      exact he.not_ge (by simpa [a, ← h] using hseed n hn)
    obtain ⟨f, hf, hlink⟩ := hd n hn _ ht
    have hp := (mul_nonneg hM (shell_pos n.natAbs).le).trans_lt he
    exact (max_balance ht (hmax n) hp hf).trans (hlink.trans
      (mul_le_mul_of_nonneg_left (add_le_add (hmax _ (hτ n)) (hmax _ (hτ n))) (by norm_num)))
  have ha := shell_compare_int (a := a) hM (fun n => hB n _ (hτ n))
    (fun n hn => hcore n hn _ (hτ n)) hstep
  exact fun n _ ht => (hmax n ht).trans (ha n)

end
end Navier.Shear.Chain
