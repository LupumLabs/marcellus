import Max.Heat.TreeCondensationRegressions

/-! # Summary height along a path of fixed seam width

Every patch of the path has the integer energy `2 t² - 2 t u + 2 u²` in its parent seam value
`t` and child seam value `u`; the leaf has `2 t²`. Seams have width one and there are no work
rows. The exact summary at depth `k` is `cₖ t²` with `cₖ = (Dₖ₊₁ - 2 Dₖ) / Dₖ`, where the
continuants satisfy `D₀ = 1`, `D₁ = 4`, `Dₖ₊₂ = 4 Dₖ₊₁ - Dₖ`.

Ledger:
* H9 proved: `height_unbounded`. The recurrence is definitional (`cont_succ_succ`),
  consecutive continuants are coprime (`cont_coprime`), so `cₖ` has denominator exactly `Dₖ`
  (`coef_den`), and `3ᵏ ≤ Dₖ` (`pow_le_cont`). The summaries are the exact tree summaries
  of H5 (`summary_path`).
-/

namespace Max.TreeCondensation.Height

open LinearMap (BilinForm)
open PartialQuad Regressions

set_option autoImplicit false

/-- Continuants of the tridiagonal path. -/
def cont : ℕ → ℤ
  | 0 => 1
  | 1 => 4
  | k + 2 => 4 * cont (k + 1) - cont k

theorem cont_succ_succ (k : ℕ) : cont (k + 2) = 4 * cont (k + 1) - cont k := rfl

theorem cont_growth (k : ℕ) : 0 < cont k ∧ 3 * cont k ≤ cont (k + 1) := by
  induction k with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    obtain ⟨pos, grow⟩ := ih
    refine ⟨by linarith, ?_⟩
    rw [cont_succ_succ]
    linarith

theorem pow_le_cont (k : ℕ) : (3 : ℤ) ^ k ≤ cont k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    linarith [(cont_growth k).2]

/-- Consecutive continuants are coprime. -/
theorem cont_coprime (k : ℕ) : IsCoprime (cont (k + 1)) (cont k) := by
  induction k with
  | zero => exact isCoprime_one_right
  | succ k ih =>
    have := ih.symm.neg_left.add_mul_left_left 4
    rwa [show -cont k + cont (k + 1) * 4 = cont (k + 2) by rw [cont_succ_succ]; ring] at this

/-- The summary coefficient at depth `k`. -/
def coef (k : ℕ) : ℚ := ((cont (k + 1) - 2 * cont k : ℤ) : ℚ) / ((cont k : ℤ) : ℚ)

/-- The coefficient is in lowest terms with denominator `Dₖ`. -/
theorem coef_den (k : ℕ) : ((coef k).den : ℤ) = cont k := by
  apply Rat.den_div_eq_of_coprime (cont_growth k).1
  apply Int.isCoprime_iff_nat_coprime.mp
  have := (cont_coprime k).add_mul_left_left (-2)
  rwa [show cont (k + 1) + cont k * -2 = cont (k + 1) - 2 * cont k by ring] at this

private theorem cont_pos_q (k : ℕ) : (0 : ℚ) < cont k := by exact_mod_cast (cont_growth k).1

theorem coef_nonneg (k : ℕ) : 0 ≤ coef k := by
  apply div_nonneg _ (cont_pos_q k).le
  have := (cont_growth k)
  push_cast
  have h1 : (3 : ℚ) * cont k ≤ cont (k + 1) := by exact_mod_cast this.2
  linarith [cont_pos_q k]

theorem coef_zero : coef 0 = 2 := by
  norm_num [coef, cont]

/-- The leaf-to-root recurrence of the coefficients. -/
theorem coef_succ (k : ℕ) : coef (k + 1) = 2 - 1 / (2 + coef k) := by
  have p := cont_pos_q k
  have p1 := cont_pos_q (k + 1)
  have two : 2 + coef k = cont (k + 1) / cont k := by
    rw [coef]
    push_cast
    field_simp
    ring
  rw [two, coef, cont_succ_succ]
  push_cast
  field_simp
  ring

/-- A square of a linear functional. -/
def sqOf {n : ℕ} (f : (Fin n → ℚ) →ₗ[ℚ] ℚ) : BilinForm ℚ (Fin n → ℚ) :=
  (LinearMap.mul ℚ ℚ).compl₁₂ f f

theorem sqOf_psd {n : ℕ} (f : (Fin n → ℚ) →ₗ[ℚ] ℚ) : (sqOf f).IsPosSemidef :=
  ⟨⟨fun x y => mul_comm (f x) (f y)⟩, ⟨fun x => mul_self_nonneg (f x)⟩⟩

/-- The interior energy `t² + u² + (t - u)²`. -/
def step : BilinForm ℚ (Fin 2 → ℚ) := sqOf (coord 0) + sqOf (coord 1) + sqOf (coord 0 - coord 1)

theorem step_psd : step.IsPosSemidef :=
  ((sqOf_psd _).add (sqOf_psd _)).add (sqOf_psd _)

theorem step_apply (x : Fin 2 → ℚ) : step x x = 2 * x 0 ^ 2 - 2 * x 0 * x 1 + 2 * x 1 ^ 2 := by
  simp [step, sqOf]
  ring

/-- No work rows. -/
abbrev W₀ := Fin 0 → ℚ

/-- The path of depth `k` below a seam of width one. -/
def path : ℕ → PatchTree ℚ W₀ 1
  | 0 => .node 1 (ofForm ((2 : ℚ) • Regressions.sq (0 : Fin 1))
      ((sq_psd (0 : Fin 1)).smul (show (0 : ℚ) ≤ 2 by norm_num)))
      LinearMap.id 0 0 Fin.elim0
      (fun j => j.elim0) fun j => j.elim0
  | k + 1 => .node 2 (ofForm step step_psd) (LinearMap.pi fun _ => coord 0) 0 1 (fun _ => 1)
      (fun _ => LinearMap.pi fun _ => coord 1) fun _ => path k

theorem realizes_path_zero (t : Fin 1 → ℚ) (e : ℚ) :
    Realizes (path 0) t 0 e ↔ 2 * t 0 ^ 2 = e := by
  simp only [path, realizes_leaf]
  constructor
  · rintro ⟨x, -, rfl, -, rfl⟩
    simp [ofForm, pow_two]
  · intro he
    refine ⟨t, Submodule.mem_top, rfl, Subsingleton.elim _ _, ?_⟩
    simp [ofForm, ← he, pow_two]

theorem realizes_path_succ (k : ℕ) (t : Fin 1 → ℚ) (e : ℚ) :
    Realizes (path (k + 1)) t 0 e ↔
      ∃ x : Fin 2 → ℚ, x 0 = t 0 ∧ ∃ e', Realizes (path k) (fun _ => x 1) 0 e' ∧
        step x x + e' = e := by
  simp only [path, Realizes, HubOffers, Fin.sum_univ_one, Fin.forall_fin_one]
  constructor
  · rintro ⟨x, c, es, -, hup, ⟨hd, hr⟩, -, he⟩
    refine ⟨x, by simpa using congrFun hup 0, es 0, ?_, he⟩
    have h1 : (c 0).1 = fun _ => x 1 := by rw [← hd]; rfl
    have h2 : (c 0).2 = 0 := Subsingleton.elim _ _
    rwa [h1, h2] at hr
  · rintro ⟨x, hx, e', hr, he⟩
    refine ⟨x, fun _ => ((fun _ => x 1), 0), fun _ => e', Submodule.mem_top, ?_, ⟨rfl, hr⟩,
      Subsingleton.elim _ _, he⟩
    funext i
    simpa [Fin.fin_one_eq_zero i] using hx

/-- The exact matched minimum at depth `k` is `cₖ t²`. -/
theorem isLeast_path (k : ℕ) (t : Fin 1 → ℚ) :
    IsLeast {e | Realizes (path k) t 0 e} (coef k * t 0 ^ 2) := by
  induction k generalizing t with
  | zero =>
    rw [coef_zero]
    exact ⟨(realizes_path_zero t _).mpr rfl, fun e he => ((realizes_path_zero t e).mp he).le⟩
  | succ k ih =>
    have c0 := coef_nonneg k
    have pos : 0 < 2 + coef k := by linarith
    refine ⟨?_, ?_⟩
    · let u := t 0 / (2 + coef k)
      refine (realizes_path_succ k t _).mpr ⟨![t 0, u], rfl, coef k * u ^ 2, ?_, ?_⟩
      · simpa using (ih fun _ => u).1
      · rw [step_apply, coef_succ]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, u]
        field_simp
        ring
    · intro e he
      obtain ⟨x, hx, e', hr, rfl⟩ := (realizes_path_succ k t e).mp he
      have low := (ih fun _ => x 1).2 hr
      rw [step_apply, coef_succ, ← hx]
      have key : 2 * x 0 ^ 2 - 2 * x 0 * x 1 + 2 * x 1 ^ 2 + coef k * x 1 ^ 2 -
          (2 - 1 / (2 + coef k)) * x 0 ^ 2 = ((2 + coef k) * x 1 - x 0) ^ 2 / (2 + coef k) := by
        field_simp
        ring
      have : 0 ≤ ((2 + coef k) * x 1 - x 0) ^ 2 / (2 + coef k) :=
        div_nonneg (sq_nonneg _) pos.le
      linarith

/-- The exact tree summary at depth `k` is `cₖ t²`. -/
theorem summary_path (k : ℕ) (t : Fin 1 → ℚ) :
    (summary (path k)).val (t, 0) = ((coef k * t 0 ^ 2 : ℚ) : WithTop ℚ) :=
  summary_val_eq_of_isLeast (path k) t 0 (isLeast_path k t)

/-- H9 proved. At fixed seam width one and patch entries in `{2, -1}`, the exact summary
coefficient at depth `k` has denominator `Dₖ ≥ 3ᵏ`, so summary height is unbounded. -/
theorem height_unbounded :
    (∀ k, (summary (path k)).val (fun _ => 1, 0) = ((coef k : ℚ) : WithTop ℚ)) ∧
      (∀ k, ((coef k).den : ℤ) = cont k) ∧ ∀ N : ℕ, ∃ k, N < (coef k).den := by
  refine ⟨fun k => by simpa using summary_path k fun _ => 1, coef_den, fun N => ⟨N, ?_⟩⟩
  have h3 : (N : ℤ) < 3 ^ N := by exact_mod_cast Nat.lt_pow_self (by norm_num)
  have := (pow_le_cont N).trans_eq (coef_den N).symm
  exact_mod_cast h3.trans_le this

end Max.TreeCondensation.Height

/-- info: 'Max.TreeCondensation.Height.cont_coprime' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Height.cont_coprime

/-- info: 'Max.TreeCondensation.Height.summary_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Height.summary_path

/-- info: 'Max.TreeCondensation.Height.height_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Height.height_unbounded
