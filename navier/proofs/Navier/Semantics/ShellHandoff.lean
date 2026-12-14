import Navier.Semantics.ShellProjection

/-! Conservative grouping, capacity admission, and encoding receipts for radial handoffs. -/

namespace Navier.Semantics.ShellHandoff

open Finset MovingRadial

noncomputable section

/-- Each fine amount has one owner, and every retained group is populated. -/
structure Coarsening (fine coarse : ℕ) where
  owner : Fin fine → Fin coarse
  covered : Function.Surjective owner

namespace Coarsening

variable {fine coarse : ℕ}

def aggregate (plan : Coarsening fine coarse) (values : Fin fine → ℝ)
    (group : Fin coarse) : ℝ :=
  ∑ i, if plan.owner i = group then values i else 0

theorem aggregate_total (plan : Coarsening fine coarse) (values : Fin fine → ℝ) :
    ∑ group, plan.aggregate values group = ∑ i, values i := by
  unfold aggregate
  rw [sum_comm]
  simp

def comp {reduced : ℕ} (outer : Coarsening coarse reduced)
    (inner : Coarsening fine coarse) : Coarsening fine reduced where
  owner := outer.owner ∘ inner.owner
  covered := outer.covered.comp inner.covered

theorem aggregate_comp {reduced : ℕ} (outer : Coarsening coarse reduced)
    (inner : Coarsening fine coarse) (values : Fin fine → ℝ) :
    (outer.comp inner).aggregate values = outer.aggregate (inner.aggregate values) := by
  funext group
  calc
    (outer.comp inner).aggregate values group =
        ∑ i, ∑ j, if inner.owner i = j then
          (if outer.owner j = group then values i else 0) else 0 := by
      simp [aggregate, comp]
      rfl
    _ = ∑ j, ∑ i, if inner.owner i = j then
          (if outer.owner j = group then values i else 0) else 0 := sum_comm
    _ = outer.aggregate (inner.aggregate values) group := by
      apply sum_congr rfl
      intro j _
      by_cases owned : outer.owner j = group <;> simp [aggregate, owned]

theorem aggregate_add (plan : Coarsening fine coarse) (left right : Fin fine → ℝ) :
    plan.aggregate (fun i => left i + right i) =
      fun group => plan.aggregate left group + plan.aggregate right group := by
  funext group
  simp only [aggregate, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp_all

theorem aggregate_sub (plan : Coarsening fine coarse) (left right : Fin fine → ℝ) :
    plan.aggregate (fun i => left i - right i) =
      fun group => plan.aggregate left group - plan.aggregate right group := by
  funext group
  simp only [aggregate, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp_all

theorem aggregate_nonneg (plan : Coarsening fine coarse) (values : Fin fine → ℝ)
    (nonnegative : ∀ i, 0 ≤ values i) (group : Fin coarse) :
    0 ≤ plan.aggregate values group := by
  apply sum_nonneg
  intro i _
  split <;> simp_all

theorem aggregate_mono (plan : Coarsening fine coarse) (left right : Fin fine → ℝ)
    (ordered : ∀ i, left i ≤ right i) (group : Fin coarse) :
    plan.aggregate left group ≤ plan.aggregate right group := by
  apply sum_le_sum
  intro i _
  split <;> simp_all

theorem capacity_pos (plan : Coarsening fine coarse) (volumes : Fin fine → ℝ)
    (positive : ∀ i, 0 < volumes i) (group : Fin coarse) :
    0 < plan.aggregate volumes group := by
  obtain ⟨i, owned⟩ := plan.covered group
  have term : volumes i ≤ plan.aggregate volumes group := by
    calc
      volumes i = (if plan.owner i = group then volumes i else 0) := by simp [owned]
      _ ≤ ∑ j, if plan.owner j = group then volumes j else 0 := by
        apply single_le_sum (s := univ) (f := fun j => if plan.owner j = group then volumes j else 0)
        · intro j _
          split <;> simp_all [le_of_lt]
        · exact mem_univ i
  exact lt_of_lt_of_le (positive i) term

def lift (plan : Coarsening fine coarse) (volumes : Fin fine → ℝ)
    (amounts : Fin coarse → ℝ) (i : Fin fine) : ℝ :=
  volumes i * (amounts (plan.owner i) / plan.aggregate volumes (plan.owner i))

theorem lift_admitted (plan : Coarsening fine coarse) (volumes : Fin fine → ℝ)
    (positive : ∀ i, 0 < volumes i) (amounts : Fin coarse → ℝ)
    (admitted : ∀ group, amounts group ∈ Set.Icc (0 : ℝ) (plan.aggregate volumes group))
    (i : Fin fine) : plan.lift volumes amounts i ∈ Set.Icc (0 : ℝ) (volumes i) := by
  have capacity := plan.capacity_pos volumes positive (plan.owner i)
  have concentration := (ShellProjection.remainder_realization
    (fun j => if plan.owner j = plan.owner i then volumes j else 0)
    (amounts (plan.owner i)) capacity (admitted (plan.owner i))).1
  exact ⟨mul_nonneg (positive i).le concentration.1,
    mul_le_of_le_one_right (positive i).le concentration.2⟩

theorem aggregate_lift (plan : Coarsening fine coarse) (volumes : Fin fine → ℝ)
    (positive : ∀ i, 0 < volumes i) (amounts : Fin coarse → ℝ) :
    plan.aggregate (plan.lift volumes amounts) = amounts := by
  funext group
  calc
    plan.aggregate (plan.lift volumes amounts) group =
        plan.aggregate volumes group * (amounts group / plan.aggregate volumes group) := by
      simp only [aggregate, sum_mul]
      apply sum_congr rfl
      intro i _
      by_cases owned : plan.owner i = group <;> simp [lift, aggregate, owned]
    _ = amounts group := mul_div_cancel₀ _ (ne_of_gt (plan.capacity_pos volumes positive group))

/-- Fine-capacity admission is necessary for every bounded reconstruction, not only a uniform one. -/
theorem realization_iff (plan : Coarsening fine coarse) (volumes : Fin fine → ℝ)
    (positive : ∀ i, 0 < volumes i) (amounts : Fin coarse → ℝ) :
    (∃ fineAmounts, (∀ i, fineAmounts i ∈ Set.Icc (0 : ℝ) (volumes i)) ∧
      plan.aggregate fineAmounts = amounts) ↔
      ∀ group, amounts group ∈ Set.Icc (0 : ℝ) (plan.aggregate volumes group) := by
  constructor
  · rintro ⟨fineAmounts, admitted, rfl⟩ group
    exact ⟨plan.aggregate_nonneg fineAmounts (fun i => (admitted i).1) group,
      plan.aggregate_mono fineAmounts volumes (fun i => (admitted i).2) group⟩
  · intro admitted
    exact ⟨plan.lift volumes amounts, plan.lift_admitted volumes positive amounts admitted,
      plan.aggregate_lift volumes positive amounts⟩

theorem over_capacity_refuses (plan : Coarsening fine coarse) (volumes : Fin fine → ℝ)
    (positive : ∀ i, 0 < volumes i) (amounts : Fin coarse → ℝ) (group : Fin coarse)
    (excess : plan.aggregate volumes group < amounts group) :
    ¬ ∃ fineAmounts, (∀ i, fineAmounts i ∈ Set.Icc (0 : ℝ) (volumes i)) ∧
      plan.aggregate fineAmounts = amounts := by
  intro realization
  exact (not_lt_of_ge ((plan.realization_iff volumes positive amounts).1 realization group).2) excess

theorem aggregate_l1 (plan : Coarsening fine coarse) (values : Fin fine → ℝ) :
    (∑ group, |plan.aggregate values group|) ≤ ∑ i, |values i| := by
  calc
    (∑ group, |plan.aggregate values group|) ≤
        ∑ group, plan.aggregate (fun i => |values i|) group := by
      apply sum_le_sum
      intro group _
      simpa [aggregate, apply_ite abs] using
        (abs_sum_le_sum_abs (fun i => if plan.owner i = group then values i else 0) univ)
    _ = ∑ i, |values i| := plan.aggregate_total _

theorem composed_encoding {reduced : ℕ} (outer : Coarsening coarse reduced)
    (inner : Coarsening fine coarse) (source : Fin fine → ℝ)
    (middle : Fin coarse → ℝ) (target : Fin reduced → ℝ) :
    (fun group => target group - (outer.comp inner).aggregate source group) =
      fun group => (target group - outer.aggregate middle group) +
        outer.aggregate (fun i => middle i - inner.aggregate source i) group := by
  rw [aggregate_comp, aggregate_sub]
  funext group
  ring

theorem composed_encoding_bound {reduced : ℕ} (outer : Coarsening coarse reduced)
    (inner : Coarsening fine coarse) (source : Fin fine → ℝ)
    (middle : Fin coarse → ℝ) (target : Fin reduced → ℝ) :
    (∑ group, |target group - (outer.comp inner).aggregate source group|) ≤
      (∑ i, |middle i - inner.aggregate source i|) +
        ∑ group, |target group - outer.aggregate middle group| := by
  have identity := congrArg (fun values : Fin reduced → ℝ => ∑ group, |values group|)
    (outer.composed_encoding inner source middle target)
  rw [identity]
  calc
    _ ≤ ∑ group, (|target group - outer.aggregate middle group| +
        |outer.aggregate (fun i => middle i - inner.aggregate source i) group|) := by
      apply sum_le_sum
      intro group _
      exact abs_add_le _ _
    _ = (∑ group, |target group - outer.aggregate middle group|) +
        ∑ group, |outer.aggregate (fun i => middle i - inner.aggregate source i) group| :=
      sum_add_distrib
    _ ≤ _ := by linarith [outer.aggregate_l1 (fun i => middle i - inner.aggregate source i)]

/-- Encoding errors compose without charging the discarded fine shape as material loss. -/
theorem roundtrip_bound (plan : Coarsening fine coarse) (volumes : Fin fine → ℝ)
    (positive : ∀ i, 0 < volumes i) (original : Fin coarse → ℝ)
    (encodedFine : Fin fine → ℝ) (encodedCoarse : Fin coarse → ℝ) :
    (∑ group, |encodedCoarse group - original group|) ≤
      (∑ i, |encodedFine i - plan.lift volumes original i|) +
        ∑ group, |encodedCoarse group - plan.aggregate encodedFine group| := by
  have contraction := plan.aggregate_l1 (fun i => encodedFine i - plan.lift volumes original i)
  rw [aggregate_sub, aggregate_lift plan volumes positive original] at contraction
  calc
    _ ≤ ∑ group, (|encodedCoarse group - plan.aggregate encodedFine group| +
        |plan.aggregate encodedFine group - original group|) := by
      apply sum_le_sum
      intro group _
      exact abs_sub_le _ _ _
    _ = (∑ group, |encodedCoarse group - plan.aggregate encodedFine group|) +
        ∑ group, |plan.aggregate encodedFine group - original group| := sum_add_distrib
    _ ≤ _ := by linarith

/-- The receipt is the actual encoded discrepancy; stock and exterior exchange are retained. -/
theorem encoded_ledger (plan : Coarsening fine coarse) (stock escaped : ℝ)
    (source : Fin fine → ℝ) (target : Fin coarse → ℝ) :
    (∑ p, account stock target escaped p) - (∑ p, account stock source escaped p) =
      ∑ group, (target group - plan.aggregate source group) := by
  rw [account_total, account_total, sum_sub_distrib, plan.aggregate_total]
  ring

theorem encoded_ledger_bound (plan : Coarsening fine coarse) (stock escaped : ℝ)
    (source : Fin fine → ℝ) (target : Fin coarse → ℝ) :
    |(∑ p, account stock target escaped p) - (∑ p, account stock source escaped p)| ≤
      ∑ group, |target group - plan.aggregate source group| := by
  rw [plan.encoded_ledger]
  exact abs_sum_le_sum_abs _ _

/-- A subsequent signed face evolution neither repairs nor hides the remap discrepancy. -/
theorem advance_after_remap (plan : Coarsening fine coarse) (stock escaped : ℝ)
    (source : Fin fine → ℝ) (target : Fin coarse → ℝ) (transfer : Fin (coarse + 1) → ℝ) :
    (∑ p, advance (account stock target escaped) transfer p) =
      (∑ p, account stock source escaped p) +
        ∑ group, (target group - plan.aggregate source group) := by
  rw [advance_total]
  linarith [plan.encoded_ledger stock escaped source target]

theorem remap_between_advances (plan : Coarsening fine coarse) (stock₀ escaped₀ stock₁ escaped₁ : ℝ)
    (source₀ source₁ : Fin fine → ℝ) (target : Fin coarse → ℝ)
    (before : Fin (fine + 1) → ℝ) (after : Fin (coarse + 1) → ℝ)
    (fineEvolution : account stock₁ source₁ escaped₁ = advance (account stock₀ source₀ escaped₀) before) :
    (∑ p, advance (account stock₁ target escaped₁) after p) =
      (∑ p, account stock₀ source₀ escaped₀ p) +
        ∑ group, (target group - plan.aggregate source₁ group) := by
  rw [plan.advance_after_remap stock₁ escaped₁ source₁ target after, fineEvolution, advance_total]

end Coarsening

namespace Regression

def groups : Coarsening 3 2 where
  owner := ![0, 1, 1]
  covered := by
    intro group
    fin_cases group
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem unequal_capacity_lift :
    groups.lift ![1, 2, 3] ![1 / 2, 5 / 2] = ![1 / 2, 1, 3 / 2] := by
  funext i
  fin_cases i <;> norm_num [Coarsening.lift, Coarsening.aggregate, groups, Fin.sum_univ_succ]

theorem tiny_excess_refuses :
    ¬ ∃ amounts : Fin 3 → ℝ, (∀ i, amounts i ∈ Set.Icc (0 : ℝ) (![1, 2, 3] i)) ∧
      groups.aggregate amounts = ![1 / 2, 5 + 1 / 2 ^ 57] := by
  refine groups.over_capacity_refuses ![1, 2, 3] ?_ ![1 / 2, 5 + 1 / 2 ^ 57] 1 ?_
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Coarsening.aggregate, groups, Fin.sum_univ_succ]

theorem large_exchange_receipt :
    (∑ p, account 3 (![1, 5 + 1 / 2 ^ 57] : Fin 2 → ℝ) (10 ^ 20) p) -
      (∑ p, account 3 (![1, 2, 3] : Fin 3 → ℝ) (10 ^ 20) p) = 1 / 2 ^ 57 := by
  rw [groups.encoded_ledger 3 (10 ^ 20) ![1, 2, 3] ![1, 5 + 1 / 2 ^ 57]]
  norm_num [Coarsening.aggregate, groups, Fin.sum_univ_succ]

end Regression

end

end Navier.Semantics.ShellHandoff

/-- info: 'Navier.Semantics.ShellHandoff.Coarsening.aggregate_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellHandoff.Coarsening.aggregate_total

/-- info: 'Navier.Semantics.ShellHandoff.Coarsening.aggregate_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellHandoff.Coarsening.aggregate_comp

/-- info: 'Navier.Semantics.ShellHandoff.Coarsening.aggregate_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellHandoff.Coarsening.aggregate_add

/-- info: 'Navier.Semantics.ShellHandoff.Coarsening.aggregate_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellHandoff.Coarsening.aggregate_sub

/-- info: 'Navier.Semantics.ShellHandoff.Coarsening.aggregate_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellHandoff.Coarsening.aggregate_nonneg

/-- info: 'Navier.Semantics.ShellHandoff.Coarsening.aggregate_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellHandoff.Coarsening.aggregate_mono

/-- info: 'Navier.Semantics.ShellHandoff.Coarsening.capacity_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellHandoff.Coarsening.capacity_pos

/-- info: 'Navier.Semantics.ShellHandoff.Coarsening.lift_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellHandoff.Coarsening.lift_admitted

/-- info: 'Navier.Semantics.ShellHandoff.Coarsening.aggregate_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellHandoff.Coarsening.aggregate_lift

/-- info: 'Navier.Semantics.ShellHandoff.Coarsening.realization_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellHandoff.Coarsening.realization_iff

/-- info: 'Navier.Semantics.ShellHandoff.Coarsening.over_capacity_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellHandoff.Coarsening.over_capacity_refuses

/-- info: 'Navier.Semantics.ShellHandoff.Coarsening.aggregate_l1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellHandoff.Coarsening.aggregate_l1

/-- info: 'Navier.Semantics.ShellHandoff.Coarsening.composed_encoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellHandoff.Coarsening.composed_encoding

/-- info: 'Navier.Semantics.ShellHandoff.Coarsening.composed_encoding_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellHandoff.Coarsening.composed_encoding_bound

/-- info: 'Navier.Semantics.ShellHandoff.Coarsening.roundtrip_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellHandoff.Coarsening.roundtrip_bound

/-- info: 'Navier.Semantics.ShellHandoff.Coarsening.encoded_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellHandoff.Coarsening.encoded_ledger

/-- info: 'Navier.Semantics.ShellHandoff.Coarsening.encoded_ledger_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellHandoff.Coarsening.encoded_ledger_bound

/-- info: 'Navier.Semantics.ShellHandoff.Coarsening.advance_after_remap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellHandoff.Coarsening.advance_after_remap

/-- info: 'Navier.Semantics.ShellHandoff.Coarsening.remap_between_advances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellHandoff.Coarsening.remap_between_advances

/-- info: 'Navier.Semantics.ShellHandoff.Regression.unequal_capacity_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellHandoff.Regression.unequal_capacity_lift

/-- info: 'Navier.Semantics.ShellHandoff.Regression.tiny_excess_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellHandoff.Regression.tiny_excess_refuses

/-- info: 'Navier.Semantics.ShellHandoff.Regression.large_exchange_receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ShellHandoff.Regression.large_exchange_receipt
