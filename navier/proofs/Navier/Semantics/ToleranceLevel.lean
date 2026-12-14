import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Order.IsLUB

/-! Finite-sample tolerance level of a calibrated threshold.

Held-out scores `x : Fin n → ℝ` are IID with law `ν`. A threshold `T x` that
covers at least `r` of them has content `ν (Iic (T x)) < 1 - ε` with
probability at most the binomial lower tail
`∑ k ≤ n - r, C(n, k) ε^k (1 - ε)^(n - k)`, for any law `ν`, atoms allowed;
at `r = n` the tail is `(1 - ε)^n`. The calibration kernel's integer level
check is that tail bound at `ε = p / q`, `δ = u / w`. Composition with the
deterministic tube is monotonicity of measure. IID starts are a premise. -/

namespace Navier.Semantics.ToleranceLevel

open Set Filter MeasureTheory Topology
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-! ### Scores of low content -/

/-- Scores whose content is below `c`. -/
def low (ν : Measure ℝ) (c : ℝ≥0∞) : Set ℝ := {t | ν (Iic t) < c}

theorem low_isLowerSet (ν : Measure ℝ) (c : ℝ≥0∞) : IsLowerSet (low ν c) :=
  fun _ _ hba ha => lt_of_le_of_lt (measure_mono (Iic_subset_Iic.mpr hba)) ha

theorem low_measurable (ν : Measure ℝ) (c : ℝ≥0∞) : MeasurableSet (low ν c) :=
  (low_isLowerSet ν c).ordConnected.measurableSet

/-- A nonempty lower set of reals is covered by countably many of its own rays. -/
theorem lowerSet_rays {A : Set ℝ} (hA : IsLowerSet A) (hne : A.Nonempty) :
    ∃ u : ℕ → ℝ, Monotone u ∧ (∀ k, u k ∈ A) ∧ A ⊆ ⋃ k, Iic (u k) := by
  by_cases hb : BddAbove A
  · obtain ⟨u, hmono, htend, hmem⟩ := exists_seq_tendsto_sSup hne hb
    by_cases hs : sSup A ∈ A
    · exact ⟨fun _ => sSup A, monotone_const, fun _ => hs,
        fun a ha => mem_iUnion.mpr ⟨0, le_csSup hb ha⟩⟩
    · refine ⟨u, hmono, hmem, fun a ha => ?_⟩
      have hlt : a < sSup A := lt_of_le_of_ne (le_csSup hb ha) (fun h => hs (h ▸ ha))
      obtain ⟨k, hk⟩ := (htend.eventually (lt_mem_nhds hlt)).exists
      exact mem_iUnion.mpr ⟨k, hk.le⟩
  · have hall : ∀ t, t ∈ A := by
      intro t
      obtain ⟨a, ha, hta⟩ := not_bddAbove_iff.mp hb t
      exact hA hta.le ha
    refine ⟨fun k => k, Nat.mono_cast, fun _ => hall _, fun a _ => mem_iUnion.mpr ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_ge a
    exact ⟨k, hk⟩

/-- Continuity from below on a lower set. -/
theorem measure_lowerSet_le (ν : Measure ℝ) {A : Set ℝ} {c : ℝ≥0∞} (hA : IsLowerSet A)
    (hc : ∀ t ∈ A, ν (Iic t) ≤ c) : ν A ≤ c := by
  rcases A.eq_empty_or_nonempty with h | hne
  · simp [h]
  obtain ⟨u, hmono, hmem, hcover⟩ := lowerSet_rays hA hne
  have rays : Monotone fun k => Iic (u k) := fun _ _ hij => Iic_subset_Iic.mpr (hmono hij)
  calc ν A ≤ ν (⋃ k, Iic (u k)) := measure_mono hcover
    _ = ⨆ k, ν (Iic (u k)) := rays.measure_iUnion
    _ ≤ c := iSup_le fun k => hc _ (hmem k)

/-- The low-content scores have mass at most `c`. -/
theorem low_measure_le (ν : Measure ℝ) (c : ℝ≥0∞) : ν (low ν c) ≤ c :=
  measure_lowerSet_le ν (low_isLowerSet ν c) fun _ ht => ht.le

/-! ### Binomial lower tail -/

/-- `Pr (Bin (n, e) ≤ m)`. -/
def lowerTail (n m : ℕ) (e : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (n.choose k : ℝ) * e ^ k * (1 - e) ^ (n - k)

theorem lowerTail_zero (n : ℕ) (e : ℝ) : lowerTail n 0 e = (1 - e) ^ n := by
  simp [lowerTail]

theorem lowerTail_empty (m : ℕ) (e : ℝ) : lowerTail 0 m e = 1 := by
  unfold lowerTail
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; simp

/-- First draw: a miss leaves `m` misses for the rest, a cover leaves `m + 1`. -/
theorem lowerTail_succ (n m : ℕ) (e : ℝ) :
    lowerTail (n + 1) (m + 1) e = e * lowerTail n m e + (1 - e) * lowerTail n (m + 1) e := by
  have term (k : ℕ) :
      ((n + 1).choose (k + 1) : ℝ) * e ^ (k + 1) * (1 - e) ^ (n + 1 - (k + 1)) =
        e * ((n.choose k : ℝ) * e ^ k * (1 - e) ^ (n - k)) +
          (1 - e) * ((n.choose (k + 1) : ℝ) * e ^ (k + 1) * (1 - e) ^ (n - (k + 1))) := by
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
    rcases Nat.lt_or_ge n (k + 1) with h | h
    · rw [Nat.choose_eq_zero_of_lt h]
      ring
    · have hk : n - k = n - (k + 1) + 1 := by omega
      rw [hk]
      ring
  unfold lowerTail
  rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ (m + 1)]
  simp only [term, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
  ring

theorem lowerTail_step (n m : ℕ) {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) :
    lowerTail n m e ≤ lowerTail n (m + 1) e := by
  unfold lowerTail
  rw [Finset.sum_range_succ _ (m + 1)]
  have : 0 ≤ (n.choose (m + 1) : ℝ) * e ^ (m + 1) * (1 - e) ^ (n - (m + 1)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg he _))
      (pow_nonneg (by linarith) _)
  linarith

/-- More mass per draw leaves fewer draws with few misses. -/
theorem lowerTail_anti (n : ℕ) : ∀ (m : ℕ) {e f : ℝ}, 0 ≤ e → e ≤ f → f ≤ 1 →
    lowerTail n m f ≤ lowerTail n m e := by
  induction n with
  | zero => intro m e f _ _ _; rw [lowerTail_empty, lowerTail_empty]
  | succ n ih =>
    intro m e f he hef hf
    cases m with
    | zero =>
      rw [lowerTail_zero, lowerTail_zero]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    | succ m =>
      rw [lowerTail_succ, lowerTail_succ]
      have first := mul_le_mul_of_nonneg_left (ih m he hef hf) he
      have second := mul_le_mul_of_nonneg_left (ih (m + 1) he hef hf)
        (show 0 ≤ 1 - e by linarith)
      have moved := mul_nonneg (sub_nonneg.mpr hef)
        (sub_nonneg.mpr (lowerTail_step n m (he.trans hef) hf))
      nlinarith

/-! ### Counting misses under the product law -/

theorem sum_cut (n m : ℕ) (g : ℕ → ℝ) (hg : ∀ k, n < k → g k = 0) :
    ∑ k ∈ Finset.range (n + 1), (if k ≤ m then g k else 0) =
      ∑ k ∈ Finset.range (m + 1), g k := by
  rw [← Finset.sum_filter]
  apply Finset.sum_subset
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    omega
  · intro k hk hnot
    simp only [Finset.mem_filter, Finset.mem_range, not_and, not_le] at hk hnot
    apply hg k
    by_contra h
    have := hnot (by omega)
    omega

/-- `(1 - f)` complement mass and `f` miss mass: product over a box. -/
theorem box_product {n : ℕ} (S : Finset (Fin n)) (f : ℝ) :
    ∏ i : Fin n, (if i ∈ S then f else 1 - f) = f ^ S.card * (1 - f) ^ (n - S.card) := by
  classical
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  · have split := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin n => i ∈ S)
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at split
    omega

open Classical in
/-- At most `m` of `n` IID draws miss `A`. -/
theorem miss_measure_le (ν : Measure ℝ) [IsProbabilityMeasure ν] {A : Set ℝ}
    (hA : MeasurableSet A) (n m : ℕ) :
    Measure.pi (fun _ : Fin n => ν) {x | (Finset.univ.filter fun i => x i ∉ A).card ≤ m} ≤
      ENNReal.ofReal (lowerTail n m (ν Aᶜ).toReal) := by
  classical
  set f := (ν Aᶜ).toReal with hf
  have hf0 : 0 ≤ f := ENNReal.toReal_nonneg
  have hmiss : ν Aᶜ = ENNReal.ofReal f := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hcover : ν A = ENNReal.ofReal (1 - f) := by
    have h := prob_compl_eq_one_sub (μ := ν) hA.compl
    rw [compl_compl] at h
    rw [h, hmiss, ENNReal.ofReal_sub 1 hf0, ENNReal.ofReal_one]
  have hf1 : f ≤ 1 := by
    have h : ν Aᶜ ≤ ENNReal.ofReal 1 := by rw [ENNReal.ofReal_one]; exact prob_le_one
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one h
  let F := (Finset.univ : Finset (Fin n)).powerset.filter fun S => S.card ≤ m
  have cover : {x : Fin n → ℝ | (Finset.univ.filter fun i => x i ∉ A).card ≤ m} ⊆
      ⋃ S ∈ F, Set.pi Set.univ (fun i => if i ∈ S then Aᶜ else A) := by
    intro x hx
    refine mem_iUnion₂.mpr ⟨Finset.univ.filter fun i => x i ∉ A, ?_, ?_⟩
    · simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      exact hx
    · intro i _
      by_cases h : x i ∈ A <;> simp [h]
  have box (S : Finset (Fin n)) :
      Measure.pi (fun _ : Fin n => ν) (Set.pi Set.univ (fun i => if i ∈ S then Aᶜ else A)) =
        ENNReal.ofReal (f ^ S.card * (1 - f) ^ (n - S.card)) := by
    rw [Measure.pi_pi, ← box_product S f]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => by split_ifs <;> linarith)]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    · exact hmiss
    · exact hcover
  have total : ∑ S ∈ F, f ^ S.card * (1 - f) ^ (n - S.card) = lowerTail n m f := by
    simp only [F]
    rw [Finset.sum_filter,
      Finset.sum_powerset_apply_card (fun k => if k ≤ m then f ^ k * (1 - f) ^ (n - k) else 0),
      Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul, mul_ite, mul_zero]
    rw [sum_cut n m (fun k => (n.choose k : ℝ) * (f ^ k * (1 - f) ^ (n - k)))
      (fun k hk => by rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_mul])]
    unfold lowerTail
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  calc _ ≤ Measure.pi (fun _ : Fin n => ν)
        (⋃ S ∈ F, Set.pi Set.univ (fun i => if i ∈ S then Aᶜ else A)) := measure_mono cover
    _ ≤ ∑ S ∈ F, Measure.pi (fun _ : Fin n => ν)
        (Set.pi Set.univ (fun i => if i ∈ S then Aᶜ else A)) := measure_biUnion_finset_le _ _
    _ = ∑ S ∈ F, ENNReal.ofReal (f ^ S.card * (1 - f) ^ (n - S.card)) :=
        Finset.sum_congr rfl fun S _ => box S
    _ = ENNReal.ofReal (∑ S ∈ F, f ^ S.card * (1 - f) ^ (n - S.card)) :=
        (ENNReal.ofReal_sum_of_nonneg fun S _ =>
          mul_nonneg (pow_nonneg hf0 _) (pow_nonneg (by linarith) _)).symm
    _ = ENNReal.ofReal (lowerTail n m f) := by rw [total]

/-! ### Tolerance of a checked threshold -/

/-- Rank rule. For any threshold rule `T`, the draws on which `T x` covers at
least `r` scores and still has content below `1 - ε` have probability at most
`∑ k ≤ n - r, C(n, k) ε^k (1 - ε)^(n - k)`. Checking coverage before issuing
is therefore not a selection: the bound is on issuing a bad threshold. -/
theorem tolerance_rank (ν : Measure ℝ) [IsProbabilityMeasure ν] (n r : ℕ)
    (T : (Fin n → ℝ) → ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Measure.pi (fun _ : Fin n => ν)
        {x | r ≤ (Finset.univ.filter fun i => x i ≤ T x).card ∧
          ν (Iic (T x)) < ENNReal.ofReal (1 - ε)} ≤
      ENNReal.ofReal
        (∑ k ∈ Finset.range (n - r + 1), (n.choose k : ℝ) * ε ^ k * (1 - ε) ^ (n - k)) := by
  classical
  set A := low ν (ENNReal.ofReal (1 - ε)) with hAdef
  have hA : MeasurableSet A := low_measurable ν _
  have sub : {x : Fin n → ℝ | r ≤ (Finset.univ.filter fun i => x i ≤ T x).card ∧
        ν (Iic (T x)) < ENNReal.ofReal (1 - ε)} ⊆
      {x | (Finset.univ.filter fun i => x i ∉ A).card ≤ n - r} := by
    rintro x ⟨hr, hx⟩
    have hsub : (Finset.univ.filter fun i => x i ≤ T x) ⊆
        Finset.univ.filter fun i => x i ∈ A := by
      intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun hi => low_isLowerSet ν _ hi hx
    have hcard := Finset.card_le_card hsub
    have split := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin n => x i ∈ A)
    rw [Finset.card_univ, Fintype.card_fin] at split
    show (Finset.univ.filter fun i => x i ∉ A).card ≤ n - r
    omega
  have hlow : ν A ≤ ENNReal.ofReal (1 - ε) := low_measure_le ν _
  have hcompl : ν Aᶜ = 1 - ν A := prob_compl_eq_one_sub hA
  have hmass : (ν A).toReal ≤ 1 - ε := ENNReal.toReal_le_of_le_ofReal (by linarith) hlow
  have hmiss : ε ≤ (ν Aᶜ).toReal := by
    rw [hcompl, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    linarith
  have hmiss1 : (ν Aᶜ).toReal ≤ 1 := by
    have h : ν Aᶜ ≤ ENNReal.ofReal 1 := by rw [ENNReal.ofReal_one]; exact prob_le_one
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one h
  calc _ ≤ Measure.pi (fun _ : Fin n => ν)
        {x | (Finset.univ.filter fun i => x i ∉ A).card ≤ n - r} := measure_mono sub
    _ ≤ ENNReal.ofReal (lowerTail n (n - r) (ν Aᶜ).toReal) := miss_measure_le ν hA n (n - r)
    _ ≤ ENNReal.ofReal (lowerTail n (n - r) ε) :=
        ENNReal.ofReal_le_ofReal (lowerTail_anti n (n - r) hε0 hmiss hmiss1)
    _ = _ := rfl

/-- Maximum rule. The sample maximum has content below `1 - ε` with
probability at most `(1 - ε)^n`. At `n = 0` the maximum is the empty
supremum `0` and the bound is `1`; the kernel refuses `n = 0`. -/
theorem tolerance_maximum (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Measure.pi (fun _ : Fin n => ν) {x | ν (Iic (⨆ i, x i)) < ENNReal.ofReal (1 - ε)} ≤
      ENNReal.ofReal ((1 - ε) ^ n) := by
  classical
  have h := tolerance_rank ν n n (fun x => ⨆ i, x i) hε0 hε1
  have all (x : Fin n → ℝ) : n ≤ (Finset.univ.filter fun i => x i ≤ ⨆ j, x j).card := by
    rw [Finset.filter_true_of_mem fun i _ => le_ciSup (Set.finite_range x).bddAbove i,
      Finset.card_univ, Fintype.card_fin]
  have same : {x : Fin n → ℝ | n ≤ (Finset.univ.filter fun i => x i ≤ ⨆ j, x j).card ∧
      ν (Iic (⨆ i, x i)) < ENNReal.ofReal (1 - ε)} =
      {x | ν (Iic (⨆ i, x i)) < ENNReal.ofReal (1 - ε)} := by
    ext x
    simp only [mem_setOf_eq, and_iff_right (all x)]
  rw [same, Nat.sub_self, zero_add, Finset.sum_range_one] at h
  simpa using h

/-! ### The kernel's integer check -/

/-- The kernel's level check in exact naturals is the tail bound in reals at
`ε = p / q`, `δ = u / w`. -/
theorem level_of_check {p q u w n r : ℕ} (hq : 0 < q) (hw : 0 < w) (hpq : p ≤ q) :
    w * ∑ k ∈ Finset.range (n - r + 1), n.choose k * p ^ k * (q - p) ^ (n - k) ≤ u * q ^ n ↔
      ∑ k ∈ Finset.range (n - r + 1),
          (n.choose k : ℝ) * ((p : ℝ) / q) ^ k * (1 - (p : ℝ) / q) ^ (n - k) ≤
        (u : ℝ) / w := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hqn : (0 : ℝ) < (q : ℝ) ^ n := pow_pos hqR n
  have term : ∀ k ∈ Finset.range (n - r + 1),
      ((n.choose k * p ^ k * (q - p) ^ (n - k) : ℕ) : ℝ) =
        (q : ℝ) ^ n * ((n.choose k : ℝ) * ((p : ℝ) / q) ^ k * (1 - (p : ℝ) / q) ^ (n - k)) := by
    intro k hk
    have hkn : k ≤ n := by
      rw [Finset.mem_range] at hk
      omega
    have split : (q : ℝ) ^ n = (q : ℝ) ^ k * (q : ℝ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkn]
    have complement : (1 : ℝ) - p / q = ((q : ℝ) - p) / q := by
      field_simp
    rw [complement, div_pow, div_pow, split]
    push_cast [Nat.cast_sub hpq]
    field_simp
  rw [← Nat.cast_le (α := ℝ)]
  push_cast only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow]
  rw [show ((∑ k ∈ Finset.range (n - r + 1), (n.choose k : ℝ) * (p : ℝ) ^ k *
      ((q - p : ℕ) : ℝ) ^ (n - k))) =
      ∑ k ∈ Finset.range (n - r + 1), ((n.choose k * p ^ k * (q - p) ^ (n - k) : ℕ) : ℝ) by
    push_cast; rfl]
  rw [Finset.sum_congr rfl term, ← Finset.mul_sum, le_div_iff₀ hwR]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- At `r = n` the check is `w (q - p)^n ≤ u q^n`, i.e. `(1 - ε)^n ≤ δ`. -/
theorem level_of_check_maximum {p q u w n : ℕ} (hq : 0 < q) (hw : 0 < w) (hpq : p ≤ q) :
    w * (q - p) ^ n ≤ u * q ^ n ↔ (1 - (p : ℝ) / q) ^ n ≤ (u : ℝ) / w := by
  have h := level_of_check (r := n) (n := n) (u := u) hq hw hpq
  simpa [Nat.sub_self] using h

/-! ### Composition with the deterministic tube -/

/-- Over the calibration draw `μ`, the issued allowances `Ba c` miss a fresh
start under `P` with probability at most `ε`, with probability at least
`1 - δ`. If coverage of a fresh start implies the tube on every outcome, then
with probability at least `1 - δ` over the calibration draw, a fresh start
violates the tube with probability at most `ε`. -/
theorem tube_of_event {Ωc Ω C : Type*} [MeasurableSpace Ωc] [MeasurableSpace Ω]
    (μ : Measure Ωc) (P : Measure Ω) (Ba : Ωc → C → ℝ) (cost : Ω → C → ℝ)
    (Tube : Ω → (C → ℝ) → Prop)
    (tube : ∀ ω allowance, (∀ j, cost ω j ≤ allowance j) → Tube ω allowance)
    {ε δ : ℝ}
    (content : ENNReal.ofReal (1 - δ) ≤
      μ {c | P {ω | ¬ ∀ j, cost ω j ≤ Ba c j} ≤ ENNReal.ofReal ε}) :
    ENNReal.ofReal (1 - δ) ≤ μ {c | P {ω | ¬ Tube ω (Ba c)} ≤ ENNReal.ofReal ε} := by
  refine content.trans (measure_mono fun c hc => ?_)
  refine le_trans (measure_mono fun ω hω => ?_) hc
  exact fun covered => hω (tube ω (Ba c) covered)

/-- A successful kernel run at rank `r`: `level` is its integer check and the
threshold rule `T` is issued only where it covers `r` held-out scores. With
held-out scores IID with the law of a fresh start's score, with probability
at least `1 - u / w` over the held-out draw, either nothing is issued or a
fresh start violates the tube with probability at most `p / q`. -/
theorem certificate_of_check {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (score : Ω → ℝ) (hs : Measurable score)
    (Tube : Ω → ℝ → Prop) (tube : ∀ ω t, score ω ≤ t → Tube ω t)
    {n r p q u w : ℕ} (hq : 0 < q) (hw : 0 < w) (hpq : p ≤ q)
    (level : w * ∑ k ∈ Finset.range (n - r + 1), n.choose k * p ^ k * (q - p) ^ (n - k) ≤
      u * q ^ n)
    (T : (Fin n → ℝ) → ℝ) :
    ENNReal.ofReal (1 - (u : ℝ) / w) ≤ Measure.pi (fun _ : Fin n => P.map score)
      {x | r ≤ (Finset.univ.filter fun i => x i ≤ T x).card →
        P {ω | ¬ Tube ω (T x)} ≤ ENNReal.ofReal ((p : ℝ) / q)} := by
  classical
  haveI : IsProbabilityMeasure (P.map score) := Measure.isProbabilityMeasure_map hs.aemeasurable
  set ν := P.map score
  set ε : ℝ := (p : ℝ) / q
  set δ : ℝ := (u : ℝ) / w
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hε0 : 0 ≤ ε := div_nonneg (Nat.cast_nonneg _) hqR.le
  have hε1 : ε ≤ 1 := (div_le_one hqR).mpr (by exact_mod_cast hpq)
  have hδ0 : 0 ≤ δ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let μ := Measure.pi (fun _ : Fin n => ν)
  let bad := {x : Fin n → ℝ | r ≤ (Finset.univ.filter fun i => x i ≤ T x).card ∧
    ν (Iic (T x)) < ENNReal.ofReal (1 - ε)}
  have small : μ bad ≤ ENNReal.ofReal δ :=
    (tolerance_rank ν n r T hε0 hε1).trans
      (ENNReal.ofReal_le_ofReal ((level_of_check hq hw hpq).mp level))
  have good : badᶜ ⊆ {x | r ≤ (Finset.univ.filter fun i => x i ≤ T x).card →
      P {ω | ¬ Tube ω (T x)} ≤ ENNReal.ofReal ε} := by
    intro x hx hr
    have hcontent : ENNReal.ofReal (1 - ε) ≤ ν (Iic (T x)) := by
      by_contra h
      exact hx ⟨hr, not_le.mp h⟩
    have tail : P {ω | T x < score ω} = 1 - ν (Iic (T x)) := by
      rw [← prob_compl_eq_one_sub measurableSet_Iic, compl_Iic,
        Measure.map_apply hs measurableSet_Ioi]
      rfl
    calc P {ω | ¬ Tube ω (T x)} ≤ P {ω | T x < score ω} :=
          measure_mono fun ω hω => not_le.mp fun h => hω (tube ω (T x) h)
      _ = 1 - ν (Iic (T x)) := tail
      _ ≤ 1 - ENNReal.ofReal (1 - ε) := tsub_le_tsub_left hcontent 1
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith)]
          congr 1
          ring
  have whole : 1 ≤ μ bad + μ badᶜ := by
    rw [← measure_univ (μ := μ), ← union_compl_self bad]
    exact measure_union_le _ _
  calc ENNReal.ofReal (1 - δ) = 1 - ENNReal.ofReal δ := by
        rw [ENNReal.ofReal_sub 1 hδ0, ENNReal.ofReal_one]
    _ ≤ 1 - μ bad := tsub_le_tsub_left small 1
    _ ≤ μ badᶜ := tsub_le_iff_left.mpr whole
    _ ≤ _ := measure_mono good

end

end Navier.Semantics.ToleranceLevel

/-- info: 'Navier.Semantics.ToleranceLevel.tolerance_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ToleranceLevel.tolerance_rank

/-- info: 'Navier.Semantics.ToleranceLevel.tolerance_maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ToleranceLevel.tolerance_maximum

/-- info: 'Navier.Semantics.ToleranceLevel.level_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ToleranceLevel.level_of_check

/-- info: 'Navier.Semantics.ToleranceLevel.level_of_check_maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ToleranceLevel.level_of_check_maximum

/-- info: 'Navier.Semantics.ToleranceLevel.tube_of_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ToleranceLevel.tube_of_event

/-- info: 'Navier.Semantics.ToleranceLevel.certificate_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ToleranceLevel.certificate_of_check
