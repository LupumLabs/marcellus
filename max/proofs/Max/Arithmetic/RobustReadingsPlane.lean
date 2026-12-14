import Max.Arithmetic.RobustReadings

/-! In rank two, the only obstruction is coloring the survivor sets. -/

namespace Max.Arithmetic.SeparatingReadings

set_option autoImplicit false

variable {p k : ℕ} {S : Finset (Fin k) → Prop}

/-- No prescribed survivor set is contained in a single color class. -/
def Colorable (C : Type*) (S : Finset (Fin k) → Prop) : Prop :=
  ∃ c : Fin k → C, ∀ s, S s → ∀ a, ∃ j ∈ s, c j ≠ a

section Plane

variable [Fact p.Prime]

private def point : Option (ZMod p) → (Fin 2 → ZMod p)
  | none => Pi.single 1 1
  | some a => Pi.single 0 1 + a • Pi.single 1 1

private theorem point_ne_zero (a : Option (ZMod p)) : point a ≠ 0 := by
  intro h
  cases a with
  | none => simpa [point] using congrFun h 1
  | some a => simpa [point] using congrFun h 0

private theorem kernel_point (f : (Fin 2 → ZMod p) →ₗ[ZMod p] ZMod p) :
    ∃ a, f (point a) = 0 := by
  by_cases h : f (Pi.single 1 1) = 0
  · exact ⟨none, h⟩
  refine ⟨some (-f (Pi.single 0 1) / f (Pi.single 1 1)), ?_⟩
  rw [point, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h, add_neg_cancel]

private def row : Option (ZMod p) → (Fin 2 → ZMod p) →ₗ[ZMod p] ZMod p
  | none => LinearMap.proj 0
  | some a => LinearMap.proj 1 - a • LinearMap.proj 0

private theorem kernel_color (x : Fin 2 → ZMod p) (hx : x ≠ 0) :
    ∃ a, ∀ b, row b x = 0 → b = a := by
  by_cases h : x 0 = 0
  · refine ⟨none, ?_⟩
    rintro (_ | a) ha
    · rfl
    change x 1 - a * x 0 = 0 at ha
    rw [h, mul_zero, sub_zero] at ha
    exact (hx (funext (Fin.forall_fin_two.mpr ⟨h, ha⟩))).elim
  · refine ⟨some (x 1 / x 0), ?_⟩
    rintro (_ | a) ha
    · exact (h ha).elim
    exact congrArg some ((eq_div_iff h).mpr (sub_eq_zero.mp ha).symm)

/-- The colors are the points of the projective line over the prime field. -/
theorem hasCode_two_iff : HasCode p 2 S ↔ Colorable (Option (ZMod p)) S := by
  constructor
  · rintro ⟨f, hf⟩
    choose c hc using fun j => kernel_point ((LinearMap.proj j).comp f)
    refine ⟨c, fun s hs a => ?_⟩
    by_contra! h
    exact point_ne_zero a (hf s hs _ fun j hj => by rw [← h j hj]; exact hc j)
  · rintro ⟨c, hc⟩
    refine ⟨LinearMap.pi (fun j => row (c j)), fun s hs x hx => ?_⟩
    by_contra h
    obtain ⟨a, ha⟩ := kernel_color x h
    obtain ⟨j, hj, hne⟩ := hc s hs a
    exact hne (ha _ (hx j hj))

end Plane

/-- No single color can be used more than `m` times. -/
theorem colorable_threshold_iff (C : Type*) [Fintype C] (m : ℕ) :
    Colorable C (fun s : Finset (Fin k) => m < s.card) ↔ k ≤ Fintype.card C * m := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    let u : Finset (Fin k) := Finset.univ
    have bound (a : C) : (u.filter fun j => c j = a).card ≤ m := by
      by_contra! h
      obtain ⟨j, hj, hne⟩ := hc _ h a
      exact hne (Finset.mem_filter.mp hj).2
    calc
      k = u.card := by simp [u]
      _ = ∑ a : C, (u.filter fun j => c j = a).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      _ ≤ ∑ _a : C, m := Finset.sum_le_sum fun a _ => bound a
      _ = Fintype.card C * m := by simp
  · intro h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin k) ≤ Fintype.card (C × Fin m) by simpa using h)
    refine ⟨fun j => (f j).1, fun s hs a => ?_⟩
    by_contra! ha
    have hi : Function.Injective (fun j : s => (f j).2) := by
      intro i j he
      exact Subtype.ext (f.injective (Prod.ext
        ((ha i i.property).trans (ha j j.property).symm) he))
    exact hs.not_ge (by simpa using Fintype.card_le_of_injective _ hi)

theorem hasCode_two_threshold_iff [Fact p.Prime] (m : ℕ) :
    HasCode p 2 (fun s : Finset (Fin k) => m < s.card) ↔ k ≤ (p + 1) * m := by
  rw [hasCode_two_iff, colorable_threshold_iff, Fintype.card_option, ZMod.card]

private theorem lowRank [Fact p.Prime] {d : ℕ} (hd : d ≤ 1)
    (h : ∀ s, S s → s.Nonempty) : HasCode p d S := by
  match d with
  | 0 => exact ⟨0, fun _ _ _ _ => Subsingleton.elim _ _⟩
  | 1 =>
    refine ⟨LinearMap.pi (fun _ => LinearMap.proj 0), fun s hs x hx => ?_⟩
    obtain ⟨j, hj⟩ := h s hs
    exact funext fun i => by rw [Subsingleton.elim i 0]; exact hx j hj
  | d + 2 => omega

variable {A T ι : Type*} [AddCommGroup A] [AddCommGroup T] [Finite A] [Fintype ι]

/-- At maximum rank two, coloring at the smallest prime of rank two suffices
for the entire group, even for nonuniform failure patterns. -/
theorem exists_robust_mixed_colorable_iff (π : ℚ →+ T) (hπ : Function.Surjective π)
    (r : ι → A →+ T) (hr : Separates r) (hA : maxRank A ≤ 2)
    (hp : p.Prime) (hd : primeRank A p = 2)
    (hmin : ∀ q : ℕ, q.Prime → primeRank A q = 2 → p ≤ q) :
    (∃ c : Fin k → ι → ℤ, Robust S (mix r c)) ↔ Colorable (Option (ZMod p)) S := by
  haveI : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨_, hc⟩
    have h := hc.hasCode (p := p) π hπ
    rwa [hd, hasCode_two_iff] at h
  · rintro ⟨c, hc⟩
    apply (exists_robust_mixed_iff π hπ r hr).mpr
    intro q hq
    have hprime := (Nat.mem_primeFactors.mp hq).1
    haveI : Fact q.Prime := ⟨hprime⟩
    have hne (s) (hs : S s) : s.Nonempty := by
      obtain ⟨i, hi, _⟩ := hc s hs none
      exact ⟨i, hi⟩
    rcases ((primeRank_le_maxRank A hprime).trans hA).eq_or_lt with he | he
    · rw [he, hasCode_two_iff]
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (Option (ZMod p)) ≤ Fintype.card (Option (ZMod q)) by
          simpa [Fintype.card_option, ZMod.card] using hmin q hprime he)
      refine ⟨fun j => f (c j), fun s hs a => ?_⟩
      by_contra! ha
      obtain ⟨i, hi⟩ := hne s hs
      obtain ⟨j, hj, hji⟩ := hc s hs (c i)
      exact hji (f.injective ((ha j hj).trans (ha i hi).symm))
    · exact lowRank (Nat.le_of_lt_succ he) hne

/-- An exact survivor threshold. Only the primes attaining rank two constrain
the length, and each such prime permits `m` copies of each direction. -/
theorem exists_robust_mixed_rank_two_iff (π : ℚ →+ T) (hπ : Function.Surjective π)
    (r : ι → A →+ T) (hr : Separates r) (hA : maxRank A ≤ 2) (m : ℕ) :
    (∃ c : Fin k → ι → ℤ, Robust (fun s => m < s.card) (mix r c)) ↔
    ∀ p : ℕ, p.Prime → primeRank A p = 2 → k ≤ (p + 1) * m := by
  constructor
  · rintro ⟨c, hc⟩ p hp he
    haveI : Fact p.Prime := ⟨hp⟩
    have h := hc.hasCode (p := p) π hπ
    rwa [he, hasCode_two_threshold_iff] at h
  · intro h
    apply (exists_robust_mixed_iff π hπ r hr).mpr
    intro p hp
    have hprime := (Nat.mem_primeFactors.mp hp).1
    haveI : Fact p.Prime := ⟨hprime⟩
    rcases ((primeRank_le_maxRank A hprime).trans hA).eq_or_lt with he | he
    · rw [he, hasCode_two_threshold_iff]
      exact h p hprime he
    · exact lowRank (Nat.le_of_lt_succ he) fun _ hs =>
        Finset.card_pos.mp ((Nat.zero_le m).trans_lt hs)

/-- The rank-two length criterion with arbitrary errors and known erasures. -/
theorem exists_correcting_mixed_rank_two_iff (π : ℚ →+ T) (hπ : Function.Surjective π)
    (r : ι → A →+ T) (hr : Separates r) (hA : maxRank A = 2) (u t : ℕ) :
    (∃ c : Fin k → ι → ℤ, Corrects (budget u t) (mix r c)) ↔
    ∀ p : ℕ, p.Prime → primeRank A p = 2 →
      (p + 1) * (u + 2 * t + 1) ≤ p * k := by
  simp only [corrects_budget_iff]
  by_cases hk : u + 2 * t + 1 ≤ k
  · have he : (fun s : Finset (Fin k) => k ≤ s.card + u + 2 * t) =
        (fun s => k - (u + 2 * t + 1) < s.card) := by
      funext s
      exact propext (by omega)
    rw [he, exists_robust_mixed_rank_two_iff π hπ r hr hA.le]
    refine forall_congr' fun p => forall_congr' fun _ => forall_congr' fun _ => ?_
    have heq : (p + 1) * (k - (u + 2 * t + 1)) + (p + 1) * (u + 2 * t + 1) = p * k + k := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hk, Nat.succ_mul]
    omega
  · obtain ⟨p, hp, hlt⟩ := Finset.lt_sup_iff.mp (show 1 < maxRank A by omega)
    haveI : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
    have he : primeRank A p = 2 := le_antisymm
      ((primeRank_le_maxRank A (Nat.mem_primeFactors.mp hp).1).trans hA.le) hlt
    constructor
    · rintro ⟨c, hc⟩
      have h := (hc.hasCode (p := p) π hπ).le_card (s := ∅) (by simp; omega)
      simp [he] at h
    · intro h
      have hle := h p (Nat.mem_primeFactors.mp hp).1 he
      rw [Nat.succ_mul] at hle
      exact (hk (Nat.le_of_mul_le_mul_left (by omega : p * (u + 2 * t + 1) ≤ p * k)
        (Nat.mem_primeFactors.mp hp).1.pos)).elim

/-- At the first odd prime, two unknown errors force a seventh reading. -/
theorem two_errors_at_three (π : ℚ →+ T) (hπ : Function.Surjective π)
    (r : ι → A →+ T) (hr : Separates r) (hA : maxRank A = 2)
    (h₂ : primeRank A 2 < 2) (h₃ : primeRank A 3 = 2) :
    (∃ c : Fin k → ι → ℤ, Corrects (budget 0 2) (mix r c)) ↔ 7 ≤ k := by
  rw [exists_correcting_mixed_rank_two_iff π hπ r hr hA]
  constructor
  · intro h
    have := h 3 Nat.prime_three h₃
    omega
  · intro hk p hp he
    have hp2 := hp.two_le
    have hne : p ≠ 2 := fun h => h₂.ne (h ▸ he)
    have := Nat.mul_le_mul_left p hk
    omega

/-- Five whole-vector readings correct two errors. The same number of
scalar rows cannot do so even on the local two-dimensional space. -/
theorem vector_control :
    Corrects (budget 0 2) (fun _ : Fin 5 => AddMonoidHom.id (Fin 2 → ZMod 3)) ∧
    ¬HasCode 3 2 (fun s : Finset (Fin 5) => 5 ≤ s.card + 0 + 2 * 2) := by
  constructor
  · rw [corrects_budget_iff]
    intro s hs x hx
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    exact hx ⟨j, hj⟩
  · intro h
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact absurd (h.le_card (s := {0}) (by decide)) (by decide)

end Max.Arithmetic.SeparatingReadings
