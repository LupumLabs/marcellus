import Max.Arithmetic.FourLogCapIntervals

/-!. A cap partition for an arbitrary list of contiguous feasible runs. -/

namespace Max.Arithmetic.FourLogCapIntervals

open FourLogProjection

set_option autoImplicit false

def Available (f : Run) (c m : Vector4) (h : Fin 4 → ℕ) (E A : ℕ) : Prop :=
  f.a ≤ E ∧ ∃ i ≤ f.last, f.den i ≤ E ∧ f.price c m h i = A

private theorem sorted (xs : List Run) :
    ∃ runs : Fin xs.length → Run, (∀ f, f ∈ xs ↔ ∃ i, runs i = f) ∧
      Antitone fun i => (runs i).a := by
  let le := fun f g : Run => decide (g.a ≤ f.a)
  have trans : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le, decide_eq_true_iff]
    exact fun _ _ _ hab hbc => hbc.trans hab
  have total : ∀ a b, (le a b || le b a) = true := by
    simp only [le, Bool.or_eq_true, decide_eq_true_iff]
    exact fun _ _ => le_total _ _
  have hp := List.mergeSort_perm xs le
  have ho := List.pairwise_mergeSort trans total xs
  rw [← hp.length_eq]
  refine ⟨(xs.mergeSort le).get, fun f => hp.mem_iff.symm.trans List.mem_iff_get, ?_⟩
  intro i j hij
  rcases hij.eq_or_lt with rfl | lt
  · exact le_rfl
  exact of_decide_eq_true (ho.rel_get_of_lt lt)

variable {n : ℕ} {runs : Fin n → Run} {f : Run} {c m : Vector4} {h : Fin 4 → ℕ}
  {E A : ℕ}

theorem Available.minimum (ha : Available f c m h E A) :
    ∃ B ≤ A, f.Minimum c m h E B := by
  obtain ⟨hs, i, hi, he, rfl⟩ := ha
  obtain ⟨j, ⟨hj, hd⟩, low⟩ := (measure (f.price c m h)).wf.has_min
    {k | k ≤ f.last ∧ f.den k ≤ E} ⟨i, hi, he⟩
  exact ⟨_, le_of_not_gt (low i ⟨hi, he⟩), hs, ⟨j, hj, hd, rfl⟩,
    fun k hk hb => le_of_not_gt (low k ⟨hk, hb⟩)⟩

private theorem winner_budget {xs : List Run}
    (mem : ∀ f, f ∈ xs ↔ ∃ i, runs i = f) (E J : ℕ) :
    (∃ f ∈ xs, ∃ A ≤ J, Available f c m h E A) ↔
      ∃ x, Winner runs c m h E x ∧ ∃ A ≤ J, (runs x).Minimum c m h E A := by
  constructor
  · rintro ⟨f, hf, A, hA, ha⟩
    obtain ⟨i, rfl⟩ := (mem f).mp hf
    obtain ⟨B, hb, hm⟩ := ha.minimum
    obtain ⟨x, hx⟩ := (winner_exists_iff (runs := runs) (c := c) (m := m) (h := h)
      (R := E)).mpr ⟨i, hm.active⟩
    refine ⟨x, hx, ?_⟩
    obtain ⟨C, hc, low⟩ := hx
    exact ⟨C, (low i B hm).1.trans (hb.trans hA), hc⟩
  · rintro ⟨x, _, A, hA, hm⟩
    exact ⟨_, (mem _).mpr ⟨x, rfl⟩, A, hA, hm.1, hm.2.1⟩

/-- Zero denotes the inactive prefix. All other labels have a specific
winning index that is constant across the entire label interval. -/
theorem envelope (xs : List Run) (c m : Vector4) (h : Fin 4 → ℕ) :
    ∃ (runs : Fin xs.length → Run) (Q : ℕ → ℕ),
      (∀ f, f ∈ xs ↔ ∃ i, runs i = f) ∧ (Antitone fun i => (runs i).a) ∧
      Monotone Q ∧ (∀ E, Q E ≤ 15 * xs.length ^ 2 + 1) ∧
      (∀ E : ℕ, Q E = 0 ↔ ¬ ∃ x, Winner runs c m h E x) ∧
      (∀ E F : ℕ, Q E = Q F → ∀ x, Winner runs c m h E x ↔ Winner runs c m h F x) ∧
      ∀ E J : ℕ, (∃ f ∈ xs, ∃ A ≤ J, Available f c m h E A) ↔
        ∃ x, Winner runs c m h E x ∧ ∃ A ≤ J, (runs x).Minimum c m h E A := by
  classical
  obtain ⟨runs, mem, ord⟩ := sorted xs
  obtain ⟨q, mono, bound, same⟩ := winner_partition c m h ord
  let active := fun E : ℕ => ∃ x, Winner runs c m h E x
  let Q := fun E : ℕ => if active E then q E + 1 else 0
  have present {E F : ℕ} (he : E ≤ F) (ha : active E) : active F := by
    obtain ⟨x, hx⟩ := winner_exists_iff.mp ha
    exact winner_exists_iff.mpr ⟨x, hx.trans (by omega)⟩
  have move {E F : ℕ} (eq : Q E = Q F) (x) (hx : Winner runs c m h E x) :
      Winner runs c m h F x := by
    have ha : active E := ⟨x, hx⟩
    unfold Q at eq
    rw [if_pos ha] at eq
    split at eq
    · rename_i hf
      obtain ⟨y, hy⟩ := hf
      rwa [same E F x y (Nat.succ.inj eq) hx hy]
    · contradiction
  refine ⟨runs, Q, mem, ord, ?_, ?_, ?_, fun _ _ eq x => ⟨move eq x, move eq.symm x⟩,
    winner_budget mem⟩
  · intro E F he
    unfold Q
    by_cases ha : active E
    · rw [if_pos ha, if_pos (present he ha)]
      exact Nat.succ_le_succ (mono (by omega))
    rw [if_neg ha]
    exact Nat.zero_le _
  · intro E
    unfold Q
    split
    · exact Nat.succ_le_succ (bound E)
    exact Nat.zero_le _
  · intro E
    change Q E = 0 ↔ ¬active E
    simp [Q]

end Max.Arithmetic.FourLogCapIntervals
