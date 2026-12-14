import Navier.HangingFaceFlux.WordLattice.Split

/-! W6, arithmetic models of the episode amounts on four children in `ℤ`,
without the `u32` range, not the captured kernel. Proved: `latticeRun_sum`, `rationalRun_sum`,
`carryRun_spec`, `run_drift`, `share_four_near`, `memoryless_summed_drift`,
`share_summed_drift`, `sum_rotShare`, `carry_summed_drift`, `carryRun_summed_drift`. Under every
split rule `ℤ → Fin 4 → ℤ` exact at parent `1`, some child gains at least `3/4` per cycle when
the parent is `1` at every reopening (`memoryless_summed_drift`); for the balanced split with the
same parents child `0` gains exactly `3/4` per cycle (`share_summed_drift`). -/

namespace Navier.HangingFaceFlux.WordLattice

open Finset

/-- Transport by integer outflows, close to the parent, reopen with the balanced split. -/
def latticeCycle (o p : Fin 4 → ℤ) : Fin 4 → ℤ := share (∑ i, (p i - o i)) 4

/-- The same cycle in the rational model, reopening with the equal split. -/
def rationalCycle (o : Fin 4 → ℤ) (x : Fin 4 → ℚ) : Fin 4 → ℚ :=
  fun _ => (∑ i, (x i - o i)) / 4

-- The runs are `noncomputable`: the compiler then adds no recursion auxiliary to the audit.
noncomputable def latticeRun (o : ℕ → Fin 4 → ℤ) (p₀ : Fin 4 → ℤ) : ℕ → Fin 4 → ℤ
  | 0 => p₀
  | t + 1 => latticeCycle (o t) (latticeRun o p₀ t)

noncomputable def rationalRun (o : ℕ → Fin 4 → ℤ) (p₀ : Fin 4 → ℤ) : ℕ → Fin 4 → ℚ
  | 0 => fun i => p₀ i
  | t + 1 => rationalCycle (o t) (rationalRun o p₀ t)

/-- The initial mass less every outflow of the first `t` cycles. -/
def mass (o : ℕ → Fin 4 → ℤ) (p₀ : Fin 4 → ℤ) (t : ℕ) : ℤ :=
  ∑ i, p₀ i - ∑ s ∈ range t, ∑ i, o s i

variable {o : ℕ → Fin 4 → ℤ} {p₀ : Fin 4 → ℤ}

theorem mass_succ (t : ℕ) : mass o p₀ (t + 1) = mass o p₀ t - ∑ i, o t i := by
  simp only [mass, sum_range_succ]
  ring

/-- W6, mass. The lattice run has mass `mass o p₀ t`. -/
theorem latticeRun_sum (t : ℕ) : ∑ i, latticeRun o p₀ t i = mass o p₀ t := by
  induction t with
  | zero => simp [latticeRun, mass]
  | succ t ih =>
    simp only [latticeRun, latticeCycle, sum_share (by norm_num : 0 < 4), sum_sub_distrib, ih,
      mass_succ]

theorem rationalRun_sum (t : ℕ) : ∑ i, rationalRun o p₀ t i = mass o p₀ t := by
  induction t with
  | zero => simp [rationalRun, mass]
  | succ t ih =>
    simp only [rationalRun, rationalCycle, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_sub_distrib, ih, mass_succ]
    push_cast
    ring

theorem latticeRun_succ (t : ℕ) : latticeRun o p₀ (t + 1) = share (mass o p₀ (t + 1)) 4 := by
  simp only [latticeRun, latticeCycle, sum_sub_distrib, latticeRun_sum, mass_succ]

theorem rationalRun_succ (t : ℕ) (i : Fin 4) :
    rationalRun o p₀ (t + 1) i = (mass o p₀ (t + 1) : ℚ) / 4 := by
  simp only [rationalRun, rationalCycle, sum_sub_distrib, rationalRun_sum, mass_succ]
  push_cast
  ring

/-- Each balanced share of four lies within `3/4` of the equal split. -/
theorem share_four_near (P : ℤ) (i : Fin 4) : |(share P 4 i : ℚ) - (P : ℚ) / 4| ≤ 3 / 4 := by
  have h : -3 ≤ 4 * share P 4 i - P ∧ 4 * share P 4 i - P ≤ 3 := by
    fin_cases i <;> simp only [share] <;> norm_num <;> split_ifs <;> omega
  have e : (share P 4 i : ℚ) - (P : ℚ) / 4 = ((4 * share P 4 i - P : ℤ) : ℚ) / 4 := by
    push_cast
    ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 4), div_le_iff₀ (by norm_num)]
  have h' : |((4 * share P 4 i - P : ℤ) : ℚ)| ≤ 3 := by
    rw [abs_le]
    constructor <;> exact_mod_cast (by omega : _)
  linarith

/-- W6, pointwise. After every reopening each child of the lattice run lies
within `3/4` of the rational run. -/
theorem run_drift (t : ℕ) (i : Fin 4) :
    |(latticeRun o p₀ (t + 1) i : ℚ) - rationalRun o p₀ (t + 1) i| ≤ 3 / 4 := by
  rw [latticeRun_succ, rationalRun_succ]
  exact share_four_near _ _

/-! ## Drift summed over cycles -/

/-- Summed drift of child `i` over the first `t` reopenings of a split rule, for the parent
masses `P s` at the reopenings. The rational run reopens at `P s / 4`. -/
def summedDrift (split : ℤ → Fin 4 → ℤ) (P : ℕ → ℤ) (i : Fin 4) (t : ℕ) : ℚ :=
  ∑ s ∈ range t, ((split (P s) i : ℚ) - P s / 4)

/-- W6, summed, without carry. For every split rule
`ℤ → Fin 4 → ℤ` with `∑ i, split 1 i = 1`, some child has summed drift at least `3 t / 4`
after `t` reopenings at parent `1`. -/
theorem memoryless_summed_drift (split : ℤ → Fin 4 → ℤ) (hsplit : ∑ i, split 1 i = 1) :
    ∃ i, ∀ t : ℕ, (3 / 4 : ℚ) * t ≤ summedDrift split (fun _ => 1) i t := by
  have : ∃ i, 1 ≤ split 1 i := by
    by_contra h
    simp only [not_exists, not_le] at h
    have : ∑ i, split 1 i ≤ ∑ _i : Fin 4, (0 : ℤ) := sum_le_sum fun i _ => by
      have := h i
      omega
    simp at this
    omega
  obtain ⟨i, hi⟩ := this
  refine ⟨i, fun t => ?_⟩
  have hi' : (1 : ℚ) ≤ split 1 i := by exact_mod_cast hi
  unfold summedDrift
  have : ∑ _s ∈ range t, (3 / 4 : ℚ) ≤ ∑ s ∈ range t, ((split 1 i : ℚ) - ((1 : ℤ) : ℚ) / 4) :=
    sum_le_sum fun s _ => by push_cast; linarith
  simpa [mul_comm] using this

/-- For the balanced split at parent `1`, child `0` has summed drift
exactly `3 t / 4`. -/
theorem share_summed_drift (t : ℕ) :
    summedDrift (fun P => share P 4) (fun _ => 1) 0 t = 3 / 4 * t := by
  have h : share 1 4 0 = 1 := by decide
  simp only [summedDrift, h]
  norm_num [mul_comm]

/-- The round-robin split: the `P % 4` extra units start at child `off`, cyclically. -/
def rotShare (P off : ℤ) (i : Fin 4) : ℤ := P / 4 + if ((i : ℤ) - off) % 4 < P % 4 then 1 else 0

theorem sum_rotShare (P off : ℤ) : ∑ i, rotShare P off i = P := by
  simp only [Fin.sum_univ_four, rotShare, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  split_ifs <;> omega

/-- The carry: the next reopening starts after the last extra unit placed. -/
noncomputable def carryOffset (P : ℕ → ℤ) (off₀ : ℤ) : ℕ → ℤ
  | 0 => off₀
  | s + 1 => (carryOffset P off₀ s + P s % 4) % 4

/-- Summed drift of child `i` under the round-robin carry. -/
noncomputable def carrySummedDrift (P : ℕ → ℤ) (off₀ : ℤ) (i : Fin 4) (t : ℕ) : ℚ :=
  ∑ s ∈ range t, ((rotShare (P s) (carryOffset P off₀ s) i : ℚ) - P s / 4)

/-- Extra units placed in the first `t` reopenings. -/
def placed (P : ℕ → ℤ) (t : ℕ) : ℤ := ∑ s ∈ range t, P s % 4

private def extra (P off : ℤ) (i : Fin 4) : ℤ := if ((i : ℤ) - off) % 4 < P % 4 then 1 else 0

private theorem carry_count (P : ℕ → ℤ) (off₀ : ℤ) (i : Fin 4) (t : ℕ) :
    carryOffset P off₀ t % 4 = (off₀ + placed P t) % 4 ∧
      ∑ s ∈ range t, extra (P s) (carryOffset P off₀ s) i =
        placed P t / 4 + if ((i : ℤ) - off₀) % 4 < placed P t % 4 then 1 else 0 := by
  have hi : (0 : ℤ) ≤ (i : ℕ) ∧ ((i : ℕ) : ℤ) < 4 := ⟨Int.natCast_nonneg _, by omega⟩
  induction t with
  | zero =>
    simp only [carryOffset, placed, range_zero, sum_empty, add_zero, Int.zero_ediv,
      Int.zero_emod, zero_add]
    refine ⟨trivial, ?_⟩
    split_ifs <;> omega
  | succ t ih =>
    obtain ⟨ho, hc⟩ := ih
    simp only [carryOffset, placed, sum_range_succ] at ho hc ⊢
    rw [hc]
    unfold extra
    refine ⟨by omega, ?_⟩
    split_ifs <;> omega

/-- W6, summed, with carry. Under the round-robin carry the summed drift of every child stays
within `3/4` for every parent sequence and start. -/
theorem carry_summed_drift (P : ℕ → ℤ) (off₀ : ℤ) (i : Fin 4) (t : ℕ) :
    |carrySummedDrift P off₀ i t| ≤ 3 / 4 := by
  have step : ∀ s, ((rotShare (P s) (carryOffset P off₀ s) i : ℤ) : ℚ) - (P s : ℚ) / 4 =
      ((extra (P s) (carryOffset P off₀ s) i : ℤ) : ℚ) - ((P s % 4 : ℤ) : ℚ) / 4 := by
    intro s
    have e : rotShare (P s) (carryOffset P off₀ s) i =
        P s / 4 + extra (P s) (carryOffset P off₀ s) i := rfl
    have d : ((P s : ℤ) : ℚ) = 4 * ((P s / 4 : ℤ) : ℚ) + ((P s % 4 : ℤ) : ℚ) := by
      exact_mod_cast (Int.mul_ediv_add_emod (P s) 4).symm
    rw [e]
    push_cast
    linarith [d]
  have total : carrySummedDrift P off₀ i t =
      ((∑ s ∈ range t, extra (P s) (carryOffset P off₀ s) i : ℤ) : ℚ) -
        ((placed P t : ℤ) : ℚ) / 4 := by
    unfold carrySummedDrift placed
    simp only [step, sum_sub_distrib, ← sum_div]
    push_cast
    ring
  rw [total, (carry_count P off₀ i t).2]
  have hi : (0 : ℤ) ≤ (i : ℕ) ∧ ((i : ℕ) : ℤ) < 4 := ⟨Int.natCast_nonneg _, by omega⟩
  have h : -3 ≤ 4 * (placed P t / 4 + if ((i : ℤ) - off₀) % 4 < placed P t % 4 then 1 else 0) -
      placed P t ∧ 4 * (placed P t / 4 + if ((i : ℤ) - off₀) % 4 < placed P t % 4 then 1 else 0) -
      placed P t ≤ 3 := by
    split_ifs <;> omega
  set b : ℤ := placed P t / 4 + if ((i : ℤ) - off₀) % 4 < placed P t % 4 then 1 else 0
  have e : (b : ℚ) - ((placed P t : ℤ) : ℚ) / 4 = ((4 * b - placed P t : ℤ) : ℚ) / 4 := by
    push_cast
    ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 4), div_le_iff₀ (by norm_num)]
  have h' : |((4 * b - placed P t : ℤ) : ℚ)| ≤ 3 := by
    rw [abs_le]
    constructor <;> exact_mod_cast (by omega : _)
  linarith

/-! ## The run with carry -/

/-- The lattice run reopening with the round-robin carry, from start offset `off₀`. -/
noncomputable def carryRun (o : ℕ → Fin 4 → ℤ) (p₀ : Fin 4 → ℤ) (off₀ : ℤ) : ℕ → (Fin 4 → ℤ) × ℤ
  | 0 => (p₀, off₀)
  | t + 1 =>
    let P := ∑ i, ((carryRun o p₀ off₀ t).1 i - o t i)
    (rotShare P (carryRun o p₀ off₀ t).2, ((carryRun o p₀ off₀ t).2 + P % 4) % 4)

/-- The carry run has mass `mass o p₀ t`, and its offsets are the carry
offsets of the masses `mass o p₀ (s + 1)`. -/
theorem carryRun_spec (off₀ : ℤ) (t : ℕ) :
    ∑ i, (carryRun o p₀ off₀ t).1 i = mass o p₀ t ∧
      (carryRun o p₀ off₀ t).2 = carryOffset (fun s => mass o p₀ (s + 1)) off₀ t := by
  induction t with
  | zero => simp [carryRun, carryOffset, mass]
  | succ t ih =>
    obtain ⟨hs, ho⟩ := ih
    have hP : ∑ i, ((carryRun o p₀ off₀ t).1 i - o t i) = mass o p₀ (t + 1) := by
      rw [sum_sub_distrib, hs, mass_succ]
    simp only [carryRun, hP, sum_rotShare, carryOffset, ho, true_and]

/-- W6, summed, for the carry run: its summed drift against the
rational run stays within `3/4`. -/
theorem carryRun_summed_drift (off₀ : ℤ) (i : Fin 4) (t : ℕ) :
    |∑ s ∈ range t, (((carryRun o p₀ off₀ (s + 1)).1 i : ℚ) - rationalRun o p₀ (s + 1) i)| ≤
      3 / 4 := by
  have e : ∀ s, ((carryRun o p₀ off₀ (s + 1)).1 i : ℚ) - rationalRun o p₀ (s + 1) i =
      (rotShare (mass o p₀ (s + 1)) (carryOffset (fun s => mass o p₀ (s + 1)) off₀ s) i : ℚ) -
        (mass o p₀ (s + 1) : ℚ) / 4 := by
    intro s
    rw [rationalRun_succ]
    have hP : ∑ i, ((carryRun o p₀ off₀ s).1 i - o s i) = mass o p₀ (s + 1) := by
      rw [sum_sub_distrib, (carryRun_spec off₀ s).1, mass_succ]
    simp only [carryRun, hP, (carryRun_spec off₀ s).2]
  simp only [e]
  exact carry_summed_drift (fun s => mass o p₀ (s + 1)) off₀ i t

end Navier.HangingFaceFlux.WordLattice
