import Max.Arithmetic.DyadicJetExchange

/-!
# One incoming endpoint suffices for single exchanges

Move the incoming index from -(a+1) to -(a+2). Each old deletion has
a deletion at least as cheap for the new index. The outgoing row may
change, even from a half-integer to an integer. For even orders the
one-bit allowance can be needed on only one row of each assignment.
-/

namespace Max.Arithmetic.DyadicJetExchange

open DyadicJetSpectrum DyadicJetScenarios

set_option autoImplicit false

/-- Change on deleting x for the incoming index -(a+1). -/
def ordinaryChange (a m x : ℕ) (V fee : ℤ) : ℤ :=
  2*V + fee - 6 * (↑a + 1 + (↑x : ℤ)) + fact (a+m) - fact a -
    padicValNat 2 (a+1+x) - fact x - fact (m-1-x)

/-- Change on deleting half-integer row j, with k the half-order. -/
def halfChange (a m r j k : ℕ) (V shift fee : ℤ) (tax : Bool) : ℤ :=
  V + fee - 6 * (↑a + 1 + (↑j : ℤ)) + 6 * (↑k : ℤ) + 4 - shift +
    fact (a+m) - fact a - fact j - fact (r-1-j) + m - (↑(r-1) : ℤ) -
      (if tax = true ∧ j = 0 then 1 else 0)

theorem fact_step (n : ℕ) :
    fact (n+1) = fact n + padicValNat 2 (n+1) := by
  rw [fact_eq, fact_eq, Nat.factorial_succ,
    padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)]
  rw [Nat.cast_add, add_comm]

theorem fact_split {x n : ℕ} (h : x ≤ n) :
    fact x + fact (n-x) ≤ fact n := by
  have h' := (padicValNat_dvd_iff_le (p := 2) (Nat.factorial_ne_zero n)).mp
    (dvd_trans pow_padicValNat_dvd (Nat.factorial_mul_factorial_dvd_factorial h))
  rw [padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at h'
  simp only [fact_eq]
  omega

theorem permitted_iff (n : ℕ) (V shift : ℤ) (a : ℕ) (fee slack : ℤ) (tax : Bool) :
    Permitted n V shift a fee slack tax ↔
    let r := active n V shift
    let m := n-r
    (∀ x < m, -slack ≤ ordinaryChange a m x V fee) ∧
    ∀ j < r, -slack ≤ halfChange a m r j (n/2) V shift fee tax := by
  unfold Permitted ordinaryChange halfChange
  dsimp only
  refine and_congr (forall_congr' fun x => forall_congr' fun _ => ?_) Iff.rfl
  rw [show a+1+x = a+x+1 by omega, fact_step]
  omega

private lemma val_sub {a b c : ℕ} (hc : c = a + b) (ha : a ≠ 0) (hb : b ≠ 0) :
    min (padicValNat 2 b) (padicValNat 2 c) ≤ padicValNat 2 a := by
  subst c
  rw [← padicValNat_dvd_iff_le ha]
  exact (Nat.dvd_add_iff_left ((padicValNat_dvd_iff_le hb).mpr (min_le_left ..))).mpr
    ((padicValNat_dvd_iff_le (by omega)).mpr (min_le_right ..))

private lemma val_add {a b c : ℕ} (hc : c = a + b) (ha : a ≠ 0) (hb : b ≠ 0) :
    min (padicValNat 2 a) (padicValNat 2 b) ≤ padicValNat 2 c := by
  subst c
  rw [← padicValNat_dvd_iff_le (by omega)]
  exact dvd_add ((padicValNat_dvd_iff_le ha).mpr (min_le_left ..))
    ((padicValNat_dvd_iff_le hb).mpr (min_le_right ..))

private lemma last_change {m : ℕ} (hm : 0 < m) (a : ℕ) (V fee : ℤ) :
    ordinaryChange (a+1) m (m-1) V fee =
      2*V + fee - 6 * (↑a + 1 + (↑m : ℤ)) + fact (a+m) - fact a -
        padicValNat 2 (a+1) - fact (m-1) := by
  have z : fact 0 = 0 := by simp [fact, bits]
  rw [ordinaryChange, show a+1+1+(m-1) = a+m+1 by omega,
    show a+1+m = a+m+1 by omega, fact_step, fact_step, Nat.sub_self, z]
  omega

/-- The last row works unless a+1+x is more divisible by two than
both a+1 and m-x. In that case shifting x down preserves the cost. -/
theorem ordinary_step {m x : ℕ} (hx : x < m) (a : ℕ) (V fee : ℤ) :
    ordinaryChange (a+1) m (m-1) V fee ≤ ordinaryChange a m x V fee ∨
      (0 < x ∧ ordinaryChange (a+1) m (x-1) V fee = ordinaryChange a m x V fee) := by
  by_cases near : padicValNat 2 (a+1+x) ≤ padicValNat 2 (a+1) + (m-x)
  · left
    rw [last_change (by omega), ordinaryChange]
    have := fact_split (show x ≤ m-1 by omega)
    omega
  have pos : 0 < x := by
    by_contra! h
    rw [show x = 0 by omega, Nat.add_zero] at near
    omega
  have bound := (padicValNat_le_nat_log (p := 2) (m-x)).trans (Nat.log_le_self ..)
  have h₁ := val_sub (show a+1+x = a+1+x by rfl) (by omega) (by omega)
  have h₂ := val_sub (show a+1+x = x+(a+1) by omega) (by omega) (by omega)
  have h₃ := val_sub (show a+m+1 = m-x+(a+1+x) by omega) (by omega) (by omega)
  have h₄ := val_add (show a+m+1 = m-x+(a+1+x) by omega) (by omega) (by omega)
  have ex : padicValNat 2 x = padicValNat 2 (a+1) := by omega
  have em : padicValNat 2 (a+m+1) = padicValNat 2 (m-x) := by omega
  refine Or.inr ⟨pos, ?_⟩
  have fx := fact_step (x-1)
  rw [show x-1+1 = x by omega] at fx
  have fm := fact_step (m-1-x)
  rw [show m-1-x+1 = m-x by omega] at fm
  rw [ordinaryChange, ordinaryChange, show a+1+1+(x-1) = a+1+x by omega,
    show a+1+m = a+m+1 by omega, show m-1-(x-1) = m-x by omega, fact_step, fact_step]
  omega

/-- A jump at the top of the factorial interval can make every half
row worse. The last profitable rank then pays for an ordinary deletion. -/
theorem half_step {n j : ℕ} {V shift : ℤ} (hj : j < active n V shift)
    (a : ℕ) (fee : ℤ) (tax : Bool) :
    let r := active n V shift
    let m := n-r
    halfChange (a+1) m r j (n/2) V shift fee tax ≤ halfChange a m r j (n/2) V shift fee tax ∨
      (0 < m ∧ ordinaryChange (a+1) m (m-1) V fee ≤
        halfChange a m r j (n/2) V shift fee tax) := by
  obtain ⟨bound, spec⟩ := active_spec n V shift
  generalize active n V shift = r at *
  dsimp only
  set m := n-r
  by_cases low : padicValNat 2 (a+1+m) ≤ padicValNat 2 (a+1)
  · left
    rw [halfChange, halfChange, show a+1+m = a+m+1 by omega, fact_step, fact_step]
    rw [show a+1+m = a+m+1 by omega] at low
    omega
  have hm : 0 < m := by
    by_contra! h
    rw [show m = 0 by omega, Nat.add_zero] at low
    omega
  have h := val_sub (show a+1+m = a+1+m by rfl) (by omega) (by omega)
  have sub : padicValNat 2 m ≤ padicValNat 2 (a+1) := by omega
  have rank := (spec (r-1) (by omega)).mp (by omega)
  rw [scalar, show n-1-(r-1) = m by omega, ← fact_eq, ← fact_eq] at rank
  have fm := fact_step (m-1)
  rw [show m-1+1 = m by omega] at fm
  have := fact_split (show j ≤ r-1 by omega)
  refine Or.inr ⟨hm, ?_⟩
  rw [last_change hm, halfChange]
  split <;> omega

theorem permitted_of_le {n a b : ℕ} {V shift fee slack : ℤ} {tax : Bool} (le : a ≤ b)
    (h : Permitted n V shift b fee slack tax) : Permitted n V shift a fee slack tax := by
  induction b, le using Nat.le_induction with
  | base => exact h
  | succ b _ ih =>
    apply ih
    rw [permitted_iff] at h ⊢
    obtain ⟨ord, half⟩ := h
    constructor
    · intro x hx
      rcases ordinary_step hx b V fee with last | ⟨_, prev⟩
      · exact (ord _ (by omega)).trans last
      rw [← prev]
      exact ord _ (by omega)
    intro j hj
    rcases half_step hj b fee tax with same | ⟨_, last⟩
    · exact (half _ hj).trans same
    exact (ord _ (by omega)).trans last

theorem insertion_mono (n : ℕ) (V shift fee slack : ℤ) (tax : Bool) :
    Monotone fun a => insertion n V shift a fee slack tax := by
  intro a b le
  rw [insertion_le]
  exact permitted_of_le le ((insertion_le ..).mp le_rfl)

theorem permitted_prefix {n k : ℕ} {V shift fee slack : ℤ} {tax : Bool} (hk : 0 < k) :
    Permitted n V shift (k-1) fee slack tax ↔
      ∀ a < k, Permitted n V shift a fee slack tax :=
  ⟨fun h _ ha => permitted_of_le (by omega) h, fun h => h _ (by omega)⟩

/-- Single exchanges for every incoming index. Odd order has two extra
projections at -(k+1), of fees zero and one respectively. -/
theorem required_le_all {n : ℕ} (hn : 2 ≤ n) (V : ℤ) (s : ℕ) :
    required n V ≤ s ↔
    let k := n/2
    if n % 2 = 0 then
      let l := loss n V - left n V + s
      let r := loss n V - right n V + s
      ∀ a < k, Permitted n V 6 a 0 l false ∧ Permitted n V 2 a 0 l false ∧
        Permitted n V 8 a 0 r false ∧ Permitted n V 0 a 0 r true
    else
      (∀ a < k, Permitted n V 0 a 0 s false ∧ Permitted n V 2 a 0 s false) ∧
        Permitted n V 0 k 0 s false ∧ Permitted n V 2 k 1 s false := by
  rw [required_le]
  dsimp only
  have hk : 0 < n/2 := by omega
  split
  · simp only [permitted_prefix hk, forall_and]
  simp only [permitted_prefix hk, forall_and]
  exact ⟨fun ⟨p, q, t⟩ => ⟨⟨fun _ h => permitted_of_le h.le p, q⟩, p, t⟩,
    fun ⟨⟨_, q⟩, p, t⟩ => ⟨p, q, t⟩⟩

/-! ## One-bit deficits -/

/-- All shifts of interest can drop at most the last active rank. -/
theorem active_shift {n : ℕ} {V b : ℤ} (lo : 0 ≤ b) (hi : b ≤ 8) :
    active n V b = if surplus n V ≤ b then active n V 0 - 1 else active n V 0 := by
  obtain ⟨bound, ranked⟩ := active_spec n V 0
  obtain ⟨bound', shifted⟩ := active_spec n V b
  have le : active n V b ≤ active n V 0 := by
    by_contra! lt
    have x := (shifted _ (lt.trans_le bound')).mp lt
    have y := (ranked _ (lt.trans_le bound')).not.mp (lt_irrefl _)
    omega
  by_cases z : active n V 0 = 0
  · split <;> omega
  have last : active n V 0 - 1 < n := by omega
  have pos := (ranked _ last).mp (by omega)
  have eq : surplus n V = scalar n (active n V 0 - 1) - V := by
    have e := from_scalar last
    simp only [surplus, if_neg z]
    split <;> rename_i hp <;> simp [hp] at e <;> omega
  have prev : active n V 0 - 1 ≤ active n V b := by
    by_contra! lt
    have x := separated lt last
    have y := (shifted _ (lt.trans last)).not.mp (lt_irrefl _)
    omega
  have := shifted _ last
  split <;> omega

/-- Only the indicated row may violate the unrelaxed entry bound.
Ordinary rows are on the left and half-integer rows on the right. -/
def Confined (n : ℕ) (V shift : ℤ) (a : ℕ) (s : ℤ) (row : ℕ ⊕ ℕ) : Prop :=
  let r := active n V shift
  let m := n-r
  (∀ x < m, ordinaryChange a m x V 0 < -s → Sum.inl x = row) ∧
  ∀ j < r, halfChange a m r j (n/2) V shift 0 false < -s → Sum.inr j = row

private lemma confined_of_safe {n a : ℕ} {V b s : ℤ}
    (h : Permitted n V b a 0 s false) (row : ℕ ⊕ ℕ) : Confined n V b a s row := by
  rw [permitted_iff] at h
  exact ⟨fun x hx lt => ((h.1 _ hx).not_gt lt).elim, fun j hj lt => ((h.2 _ hj).not_gt lt).elim⟩

private lemma lower_shift {n a : ℕ} {V b c s : ℤ} (lt : b < c)
    (same : active n V b = active n V c) (h : Permitted n V c a 0 s false) (tax : Bool) :
    Permitted n V b a 0 s tax := by
  rw [permitted_iff] at h ⊢
  rw [same]
  refine ⟨h.1, fun j hj => ?_⟩
  have := h.2 _ hj
  simp only [halfChange, Bool.false_eq_true, false_and, ↓reduceIte] at this ⊢
  split <;> omega

private lemma confined_half {n a : ℕ} {V b c s : ℤ} {tax : Bool}
    (same : active n V b = active n V c) (safe : Permitted n V c a 0 s tax)
    (h : Permitted n V b a 0 (1+s) false) :
    Confined n V b a s (.inr (active n V b - 1)) := by
  rw [permitted_iff] at h safe
  rw [← same] at safe
  refine ⟨fun x hx lt => ((safe.1 _ hx).not_gt lt).elim, fun j hj lt => ?_⟩
  have last := h.2 (active n V b - 1) (by omega)
  have := fact_split (show j ≤ active n V b - 1 by omega)
  have z : fact 0 = 0 := by simp [fact, bits]
  simp only [halfChange, Nat.sub_self, z, Bool.false_eq_true, false_and, ↓reduceIte] at last lt
  congr 1
  omega

/-- At a rank drop only the newly available ordinary row can be bad.
A decrease on an earlier row forces its cost above the last row's cost. -/
private lemma confined_ordinary {n a : ℕ} {V s : ℤ}
    (drop : active n V 6 = active n V 8 + 1) (safe : Permitted n V 6 a 0 s false)
    (h : Permitted n V 8 a 0 (1+s) false) :
    Confined n V 8 a s (.inl (n - active n V 8 - 1)) := by
  have bound := (active_spec n V 6).1
  rw [permitted_iff] at h safe
  rw [drop] at safe bound
  unfold Confined
  dsimp only at h safe ⊢
  generalize active n V 8 = r at *
  set m := n-(r+1)
  have hm : n-r = m+1 := by omega
  rw [hm] at h ⊢
  constructor
  · intro x hx lt
    rw [Nat.add_sub_cancel]
    by_cases eq : x = m
    · rw [eq]
    have high := safe.1 x (by omega)
    have last := h.1 m (by omega)
    have z : fact 0 = 0 := by simp [fact, bits]
    have fx := fact_step (m-1-x)
    rw [show m-1-x+1 = m-x by omega] at fx
    have sub := fact_split (show x ≤ m by omega)
    have v := val_add (show a+1+m = a+1+x+(m-x) by omega) (by omega) (by omega)
    simp only [ordinaryChange, Nat.add_sub_cancel, Nat.sub_self, z,
      ← Nat.add_assoc a m 1, fact_step (a+m)] at high last lt
    rw [show a+1+m = a+m+1 by omega] at last v
    omega
  intro j hj lt
  have high := safe.2 j (by omega)
  have fj := fact_step (r-1-j)
  rw [show r-1-j+1 = r-j by omega] at fj
  simp only [halfChange, Nat.add_sub_cancel, Bool.false_eq_true, false_and,
    ↓reduceIte, ← Nat.add_assoc a m 1, fact_step (a+m)] at high lt
  omega

/-- Over all incoming indices the exceptions to the bound -s occupy
at most one row per even assignment. At surplus eight the right
exception moves to the last ordinary row. -/
theorem required_single_row {n s : ℕ} {V : ℤ} (hn : 2 ≤ n) (even : n % 2 = 0)
    (h : required n V ≤ s) (a : ℕ) (ha : a < n/2) :
    Permitted n V 6 a 0 s false ∧ Permitted n V 0 a 0 s true ∧
    Confined n V 2 a s (.inr (active n V 2 - 1)) ∧
    Confined n V 8 a s (if surplus n V = 8 then .inl (n - active n V 8 - 1)
      else .inr (active n V 8 - 1)) := by
  obtain ⟨l,r⟩ := deficits even V
  rw [required_le_all hn] at h
  simp only [if_pos even, l, r] at h
  obtain ⟨h6,h2,h8,h0⟩ := h a ha
  have ranks (b : ℤ) (lo : 0 ≤ b) (hi : b ≤ 8) := active_shift (n := n) (V := V) lo hi
  by_cases left : 2 ≤ surplus n V ∧ surplus n V ≤ 6
  · simp only [if_pos left, if_neg (by omega : ¬8 ≤ surplus n V), zero_add] at h6 h2 h8 h0
    have same : active n V 6 = active n V 8 := by
      rw [ranks 6 (by omega) (by omega), ranks 8 (by omega) (by omega)]
      split_ifs <;> omega
    refine ⟨lower_shift (by omega) same h8 false, h0, ?_, confined_of_safe h8 _⟩
    by_cases two : surplus n V ≤ 2
    · have eq : active n V 2 = active n V 8 := by
        rw [ranks 2 (by omega) (by omega), ranks 8 (by omega) (by omega)]
        split_ifs <;> omega
      exact confined_of_safe (lower_shift (by omega) eq h8 false) _
    have eq : active n V 2 = active n V 0 := by rw [ranks 2 (by omega) (by omega), if_neg two]
    exact confined_half eq h0 h2
  simp only [if_neg left, zero_add] at h6 h2
  by_cases right : 8 ≤ surplus n V
  · simp only [if_pos right] at h8
    have eq : active n V 6 = active n V 0 := by
      rw [ranks 6 (by omega) (by omega), if_neg (by omega)]
    refine ⟨h6, lower_shift (by omega) eq.symm h6 true, confined_of_safe h2 _, ?_⟩
    split
    · have pos : active n V 0 ≠ 0 := by
        intro zero
        simp [surplus, zero] at right
      apply confined_ordinary _ h6 h8
      rw [eq, ranks 8 (by omega) (by omega), if_pos (by omega)]
      omega
    apply confined_half _ h6 h8
    rw [eq, ranks 8 (by omega) (by omega), if_neg (by omega)]
  simp only [if_neg right, zero_add] at h8 h0
  exact ⟨h6, h0, confined_of_safe h2 _, confined_of_safe h8 _⟩

end Max.Arithmetic.DyadicJetExchange
