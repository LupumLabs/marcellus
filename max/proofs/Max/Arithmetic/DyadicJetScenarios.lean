import Max.Arithmetic.DyadicJetSpectrum

/-!
#. The two assignments of the shared column

This starts from the marked scalar determinant cost with consecutive
integer and half-integer indices. The reduction of the jet lattice to
that cost is separate. The penalty on the second assignment is paid
once over all ranks.
-/

namespace Max.Arithmetic.DyadicJetScenarios

open DyadicJetSpectrum Finset

set_option autoImplicit false

/-- Cost of the initial m ordinary powers, including the Vandermonde term. -/
def cost (m : ℕ) : ℤ :=
  3 * (m : ℤ) * (m - 1 : ℤ) + ∑ j ∈ range m, (padicValNat 2 j.factorial : ℤ)

/-- Negative valuation at r half-integer columns, before a possible penalty. -/
def gain (n : ℕ) (V b : ℤ) (r : ℕ) : ℤ :=
  cost n - cost (n-r) - r * (-6 * (↑(n / 2) : ℤ) - 4 + b + V) - cost r +
    (r : ℤ) * (n - r : ℤ)

/-- Maximum over all counts. The empty choice costs no penalty. -/
def optimum (n : ℕ) (V b p : ℤ) : ℤ :=
  (range (n+1)).sup' (nonempty_range_iff.mpr (by omega))
    (fun r => gain n V b r - if r = 0 then 0 else p)

private lemma cost_succ (m : ℕ) :
    cost (m+1) = cost m + 6 * m + padicValNat 2 m.factorial := by
  rw [cost, cost, sum_range_succ]
  push_cast
  ring

@[simp] theorem gain_zero (n : ℕ) (V b : ℤ) : gain n V b 0 = 0 := by
  simp [gain, cost]

theorem gain_step {n i : ℕ} (hi : i < n) (V b : ℤ) :
    gain n V b (i+1) = gain n V b i + (scalar n i - b - V) := by
  unfold gain scalar
  rw [show n-i = n-1-i+1 by omega, show n-(i+1) = n-1-i by omega,
    cost_succ (n-1-i), cost_succ i, Nat.cast_sub (by omega : i ≤ n-1),
    Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  ring

theorem gain_sum {n r : ℕ} (hr : r ≤ n) (V b : ℤ) :
    gain n V b r = ∑ i ∈ range r, (scalar n i - b - V) := by
  exact (sum_range_induction _ (gain n V b) (gain_zero ..) r
    fun i hi => gain_step (hi.trans_le hr) V b).symm

/-- Count strictly profitable half-integer columns before a one-time charge. -/
def active (n : ℕ) (V b : ℤ) : ℕ :=
  cutoff n (V + b - if n % 2 = 0 then 1 else 0)

theorem active_spec (n : ℕ) (V b : ℤ) :
    active n V b ≤ n ∧ ∀ i < n, (i < active n V b ↔ 0 < scalar n i - b - V) := by
  unfold active
  obtain ⟨bound, spec⟩ := cutoff_spec n (V + b - if n % 2 = 0 then 1 else 0)
  refine ⟨bound, fun i hi => ?_⟩
  rw [spec i hi]
  have h := from_scalar hi
  split <;> rename_i hp <;> simp [hp] at h <;> omega

theorem active_gain (n : ℕ) (V b : ℤ) :
    gain n V b (active n V b) = ∑ i ∈ range n, max 0 (scalar n i - b - V) := by
  obtain ⟨bound, spec⟩ := active_spec n V b
  rw [gain_sum bound, ← sum_range_add_sum_Ico _ bound]
  have tail : ∑ i ∈ Ico (active n V b) n, max 0 (scalar n i - b - V) = 0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨ge, lt⟩ := mem_Ico.mp hi
    have := (spec i lt).not.mp ge.not_gt
    omega
  rw [tail, add_zero]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  have := (spec i (h.trans_le bound)).mp h
  omega

theorem optimum_zero (n : ℕ) (V b : ℤ) :
    optimum n V b 0 = ∑ i ∈ range n, max 0 (scalar n i - b - V) := by
  unfold optimum
  simp only [ite_self, sub_zero]
  apply le_antisymm
  · apply sup'_le
    intro r hr
    have le : r ≤ n := Nat.le_of_lt_succ (mem_range.mp hr)
    rw [gain_sum le, ← sum_range_add_sum_Ico _ le]
    exact le_add_of_le_of_nonneg (sum_le_sum fun _ _ => le_max_right ..)
      (sum_nonneg fun _ _ => le_max_left ..)
  rw [← active_gain]
  exact le_sup' (gain n V b) (mem_range.mpr (Nat.lt_succ_of_le (active_spec n V b).1))

theorem optimum_one (n : ℕ) (V b : ℤ) :
    optimum n V b 1 = max 0 (optimum n V b 0 - 1) := by
  unfold optimum
  simp only [ite_self, sub_zero]
  apply le_antisymm
  · apply sup'_le
    intro r hr
    have := le_sup' (gain n V b) hr
    by_cases hz : r = 0
    · simp [hz]
    rw [if_neg hz]
    exact le_trans (sub_le_sub this le_rfl) (le_max_right ..)
  apply max_le
  · have h := le_sup' (fun r => gain n V b r - if r = 0 then 0 else 1)
      (show 0 ∈ range (n+1) by simp)
    simpa using h
  rw [sub_le_iff_le_add]
  apply sup'_le
  intro r hr
  have := le_sup' (fun r => gain n V b r - if r = 0 then 0 else 1) hr
  split at this <;> omega

/-- Even when the one-time charge consumes the entire gain, the same
count attains the optimum. The empty choice can then tie. -/
theorem optimum_at (n : ℕ) (V b : ℤ) (tax : Bool) :
    optimum n V b (if tax then 1 else 0) =
      gain n V b (active n V b) - if tax = true ∧ active n V b ≠ 0 then 1 else 0 := by
  cases tax
  · simp [optimum_zero, active_gain]
  rw [if_pos rfl, optimum_one, optimum_zero, active_gain]
  by_cases z : active n V b = 0
  · simp [← active_gain, z]
  have hi := (active_spec n V b).1
  have pos := ((active_spec n V b).2 0 (by omega)).mp (by omega)
  have h : 0 < ∑ i ∈ range n, max 0 (scalar n i - b - V) :=
    sum_pos' (fun _ _ => le_max_left ..) ⟨0, mem_range.mpr (by omega), by omega⟩
  simp [z]
  omega

/-- Distinct in-range ranks have disjoint seven-unit transition intervals. -/
theorem separated {n i j : ℕ} (hij : i < j) (hj : j < n) :
    scalar n j + 14 ≤ scalar n i := by
  have hs : start n j + 14 ≤ start n i := by
    induction j, hij using Nat.le_induction with
    | base =>
      change start n (i+1) + 14 ≤ start n i
      have := drop hj
      omega
    | succ j _ ih =>
      have := drop hj
      have := ih (by omega)
      omega
  have hi := from_scalar (hij.trans hj)
  have hj' := from_scalar hj
  by_cases h : n % 2 = 0 <;> simp [h] at hi hj' <;> omega

def left (n : ℕ) (V : ℤ) : ℤ := optimum n V 6 0 + optimum n V 2 0

def right (n : ℕ) (V : ℤ) : ℤ := optimum n V 8 0 + optimum n V 0 1

/-- Smallest strictly positive unshifted surplus, or zero. -/
def surplus (n : ℕ) (V : ℤ) : ℤ :=
  let r := active n V 0
  if r = 0 then 0 else start n (r-1) + (if n % 2 = 0 then 1 else 0) - V

private theorem surplus_eq {n : ℕ} {V : ℤ} (h : active n V 0 ≠ 0) :
    surplus n V = scalar n (active n V 0 - 1) - V ∧ 0 < surplus n V := by
  obtain ⟨bound, spec⟩ := active_spec n V 0
  have hi : active n V 0 - 1 < n := by omega
  have := (spec _ hi).mp (by omega)
  have e := from_scalar hi
  simp only [surplus, if_neg h]
  split <;> rename_i hp <;> simp [hp] at e <;> omega

/-- Only the last active rank can contribute in the transition interval. -/
private theorem transition (n : ℕ) (V : ℤ) (f : ℤ → ℤ)
    (outside : ∀ x, x ≤ 0 ∨ 8 ≤ x → f x = 0) :
    ∑ i ∈ range n, f (scalar n i - V) = f (surplus n V) := by
  obtain ⟨bound, spec⟩ := active_spec n V 0
  by_cases z : active n V 0 = 0
  · rw [show surplus n V = 0 by simp [surplus, z], outside 0 (by omega)]
    refine sum_eq_zero fun i hi => outside _ ?_
    have := spec i (mem_range.mp hi)
    omega
  obtain ⟨eq, pos⟩ := surplus_eq z
  rw [eq, sum_eq_single_of_mem (active n V 0 - 1) (mem_range.mpr (by omega))]
  intro i hi ne
  have := spec i (mem_range.mp hi)
  apply outside
  by_cases lt : i < active n V 0 - 1
  · have := separated (n := n) lt (by omega)
    omega
  omega

/-- Exact deficits of both assignments from the marked optimum. -/
theorem deficits {n : ℕ} (hn : n % 2 = 0) (V : ℤ) :
    loss n V - left n V = (if 2 ≤ surplus n V ∧ surplus n V ≤ 6 then 1 else 0) ∧
    loss n V - right n V = (if 8 ≤ surplus n V then 1 else 0) := by
  constructor
  · rw [← transition n V (fun x => if 2 ≤ x ∧ x ≤ 6 then 1 else 0)
      (by intro x hx; split <;> omega), left, optimum_zero, optimum_zero, scalar_loss,
      ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [if_pos hn]
    split <;> omega
  have excess : optimum n V 8 0 + optimum n V 0 0 - loss n V =
      if 1 ≤ surplus n V ∧ surplus n V ≤ 7 then 1 else 0 := by
    rw [← transition n V (fun x => if 1 ≤ x ∧ x ≤ 7 then 1 else 0)
      (by intro x hx; split <;> omega), optimum_zero, optimum_zero, scalar_loss,
      ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [if_pos hn]
    split <;> omega
  have pay := optimum_at n V 0 true
  simp only [↓reduceIte, true_and, active_gain, ← optimum_zero] at pay
  rw [right, pay]
  by_cases z : active n V 0 = 0
  · simp [surplus, z] at excess ⊢
    omega
  have := (surplus_eq z).2
  split_ifs at * <;> omega

theorem even_loss {n : ℕ} (hn : n % 2 = 0) (V : ℤ) :
    max (left n V) (right n V) = loss n V := by
  obtain ⟨l,r⟩ := deficits hn V
  split_ifs at * <;> omega

theorem odd_loss {n : ℕ} (hn : n % 2 ≠ 0) (V : ℤ) :
    optimum n V 0 0 + optimum n V 2 0 = loss n V := by
  rw [optimum_zero, optimum_zero, ← sum_add_distrib, scalar_loss]
  simp [hn]

/-- Marked specialization of the shared-column maximum. -/
theorem scenarios (n : ℕ) (V : ℤ) :
    (if n % 2 = 0 then max (left n V) (right n V)
     else optimum n V 0 0 + optimum n V 2 0) = loss n V := by
  split
  · exact even_loss ‹_› V
  · exact odd_loss ‹_› V

-- Neither fixed assignment works. Omitting the single penalty overcounts at four.
#guard (left 4 4, right 4 4, loss 4 4) == (94, 95, 95)
#guard optimum 4 4 8 0 + optimum 4 4 0 0 == 96
#guard (left 4 8, right 4 8, loss 4 8) == (76, 75, 76)

end Max.Arithmetic.DyadicJetScenarios
