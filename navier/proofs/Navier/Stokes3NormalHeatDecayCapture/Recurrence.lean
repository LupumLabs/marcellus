import Navier.Stokes3NormalHeatDecayCapture.Funs

open Aeneas Aeneas.Std Result WP
open NavierStokes3NormalHeatDecayCapture.cartesian.stokes3.certificate.observation.row

namespace NavierStokes3NormalHeatDecayCapture

abbrev scale : Int := 281474976710656

/-- One directed Taylor term in Q48 and the running sum, after `n` terms
past the constant term. -/
def series (x : Int) : Nat → Int × Int
  | 0 => (scale, scale)
  | n + 1 =>
    let (term, sum) := series x n
    let next := (term * x / scale) / (↑n + 1)
    (next, sum + next)

private theorem term_bound (x : Int) (n : Nat) :
    0 ≤ (series x n).1 → 0 ≤ x → x ≤ 8 * scale →
    0 ≤ (series x n).1 * x / scale ∧
    (series x n).1 * x / scale ≤ 8 * (series x n).1 := by
  intro term nonneg upper
  constructor
  · exact Int.ediv_nonneg (Int.mul_nonneg term nonneg) (by decide)
  · calc
      _ ≤ ((series x n).1 * (8 * scale)) / scale :=
        Int.ediv_le_ediv (by decide) (Int.mul_le_mul_of_nonneg_left upper term)
      _ = 8 * (series x n).1 := by
        rw [← Int.mul_assoc, Int.mul_ediv_cancel _ (by decide)]
        exact Int.mul_comm _ _

private theorem series_mono (x y : Int) (nonneg : 0 ≤ x) (order : x ≤ y) (n : Nat) :
    0 ≤ (series x n).1 ∧ (series x n).1 ≤ (series y n).1 ∧
    scale ≤ (series x n).2 ∧ (series x n).2 ≤ (series y n).2 := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    obtain ⟨term, term_le, sum, sum_le⟩ := ih
    have k : 0 < (n : Int) + 1 := by omega
    have product : (series x n).1 * x ≤ (series y n).1 * y :=
      Int.mul_le_mul term_le order nonneg (term.trans term_le)
    have next := Int.ediv_le_ediv k (Int.ediv_le_ediv (by decide : 0 < scale) product)
    have next_nonneg : 0 ≤ (series x n).1 * x / scale / ((n : Int) + 1) :=
      Int.ediv_nonneg (Int.ediv_nonneg (Int.mul_nonneg term nonneg) (by decide)) k.le
    simp only [series]
    exact ⟨next_nonneg, next, by omega, Int.add_le_add sum_le next⟩

private theorem cap_series (n : Nat) (range : n ≤ 24) :
    (series (8 * scale) n).1 ≤ 117122184594981277 ∧
    (series (8 * scale) n).2 ≤ 839064096431190476 := by
  have values : ∀ k : Fin 25,
      (series (8 * scale) k.val).1 ≤ 117122184594981277 ∧
      (series (8 * scale) k.val).2 ≤ 839064096431190476 := by
    decide
  exact values ⟨n, by omega⟩

private theorem series_bounds {x : Int} (nonneg : 0 ≤ x) (upper : x ≤ 8 * scale)
    {n : Nat} (range : n ≤ 24) :
    0 ≤ (series x n).1 ∧ (series x n).1 ≤ 117122184594981277 ∧
    scale ≤ (series x n).2 ∧ (series x n).2 ≤ 839064096431190476 := by
  obtain ⟨term, term_le, sum, sum_le⟩ := series_mono x (8 * scale) nonneg upper n
  obtain ⟨term_cap, sum_cap⟩ := cap_series n range
  exact ⟨term, term_le.trans term_cap, sum, sum_le.trans sum_cap⟩

/-- The initial constant term survives all directed updates. -/
theorem series_sum_ge_scale {x : Int} (nonneg : 0 ≤ x) (n : Nat) :
    scale ≤ (series x n).2 :=
  (series_mono x x nonneg le_rfl n).2.2.1

private theorem i128_mul (x y : I128)
    (lower : I128.min ≤ x.val * y.val) (upper : x.val * y.val ≤ I128.max) :
    ∃ z, x * y = ok z ∧ z.val = x.val * y.val := by
  exact spec_imp_exists (I128.mul_spec lower upper)

private theorem i128_add (x y : I128)
    (lower : I128.min ≤ x.val + y.val) (upper : x.val + y.val ≤ I128.max) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val := by
  exact spec_imp_exists (I128.add_spec lower upper)

private theorem cast_to_u64 {x : I128} (bounds : 0 ≤ x.val ∧ x.val ≤ U64.max) :
    ((IScalar.hcast .U64 x).val : Int) = x.val := by
  have checked : 0 ≤ x.val ∧ x.val ≤ UScalar.max .U64 := by
    simpa only [UScalar.max_UScalarTy_U64_eq] using bounds
  exact IScalar.hcast_inBounds_spec .U64 x checked

private theorem step_at {x term sum k : I128} {n : Nat}
    (nonneg : 0 ≤ x.val) (upper : x.val ≤ 8 * scale) (range : n < 24)
    (term_eq : term.val = (series x.val n).1) (sum_eq : sum.val = (series x.val n).2)
    (k_eq : k.val = (n : Int) + 1) :
    kernel.decay_fixed_loop.body x term sum k ⦃ out =>
      ∃ t s k' : I128, out = .cont (t, s, k') ∧
        t.val = (series x.val (n + 1)).1 ∧ s.val = (series x.val (n + 1)).2 ∧
        k'.val = (n : Int) + 2 ⦄ := by
  obtain ⟨term_nonneg, term_cap, sum_nonneg, sum_cap⟩ :=
    series_bounds nonneg upper (Nat.le_of_lt range)
  rw [← term_eq] at term_nonneg term_cap
  rw [← sum_eq] at sum_nonneg sum_cap
  have product_nonneg : 0 ≤ term.val * x.val := Int.mul_nonneg term_nonneg nonneg
  have product_cap : term.val * x.val ≤ 117122184594981277 * (8 * scale) :=
    Int.mul_le_mul term_cap upper nonneg (by decide)
  obtain ⟨product, product_call, product_value⟩ := i128_mul term x
    (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega)
  obtain ⟨shifted, shift_call, shift_value, _⟩ :=
    spec_imp_exists (I128.ShiftRight_spec product 48#u32 (by decide))
  have scaled_eq : shifted.val = term.val * x.val / scale := by
    rw [shift_value, Int.shiftRight_eq_div_pow, product_value]
    rfl
  obtain ⟨scaled_nonneg, scaled_cap⟩ :=
    term_bound x.val n (term_eq ▸ term_nonneg) nonneg upper
  rw [← term_eq, ← scaled_eq] at scaled_nonneg scaled_cap
  let numer := IScalar.hcast .U64 shifted
  let denom := IScalar.hcast .U64 k
  have numer_eq : (numer.val : Int) = shifted.val := cast_to_u64
    ⟨scaled_nonneg, by rw [U64.max_eq]; omega⟩
  have denom_eq : (denom.val : Int) = k.val := cast_to_u64
    (by rw [U64.max_eq]; omega)
  obtain ⟨word, word_call, word_value⟩ := spec_imp_exists
    (U64.div_spec numer (y := denom) (by omega))
  change IScalar.hcast .U64 shifted / IScalar.hcast .U64 k = ok word at word_call
  let next := UScalar.hcast .I128 word
  have next_value : next.val = word.val := from_u64_spec word
  have next_eq : next.val = (term.val * x.val / scale) / k.val := by
    rw [next_value, word_value, Int.natCast_ediv, numer_eq, denom_eq, scaled_eq]
  have next_nonneg : 0 ≤ next.val := by omega
  have next_cap : next.val ≤ shifted.val := by
    rw [next_eq, ← scaled_eq]
    exact Int.ediv_le_self _ scaled_nonneg
  obtain ⟨s, sum_call, sum_value⟩ := i128_add sum next
    (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega)
  change sum + UScalar.hcast .I128 word = ok s at sum_call
  obtain ⟨k', k_call, k_value⟩ := i128_add k 1#i128
    (by rw [I128.min_eq]; change _ ≤ k.val + 1; omega)
    (by rw [I128.max_eq]; change k.val + 1 ≤ _; omega)
  have loop_condition : k ≤ 24#i128 := by
    change k.val ≤ 24
    omega
  have t_eq : next.val = (series x.val (n + 1)).1 := by
    rw [next_eq, term_eq, k_eq]
    rfl
  have s_eq : s.val = (series x.val (n + 1)).2 := by
    rw [sum_value, sum_eq, t_eq]
    rfl
  have k_next : k'.val = (n : Int) + 2 := by
    change k'.val = k.val + 1 at k_value
    omega
  simp only [kernel.decay_fixed_loop.body, kernel.WEIGHT_ORDER, kernel.FRACTION,
    if_pos loop_condition, product_call, bind_tc_ok, shift_call, lift,
    word_call, sum_call, k_call, spec_ok]
  exact ⟨next, s, k', rfl, t_eq, s_eq, k_next⟩

/-- The emitted loop returns the exact sum of the 25 integer terms on the
entire clamped input interval. Every visited operation succeeds. -/
theorem decay_fixed_loop_series (x : I128) (nonneg : 0 ≤ x.val) (upper : x.val ≤ 8 * scale) :
    kernel.decay_fixed_loop x 281474976710656#i128 281474976710656#i128 1#i128
      ⦃ out => out.val = (series x.val 24).2 ⦄ := by
  unfold kernel.decay_fixed_loop
  apply loop.spec_decr_nat
    (measure := fun state : I128 × I128 × I128 => (25 - state.2.2.val).toNat)
    (inv := fun state => ∃ n : Nat, n ≤ 24 ∧
      state.1.val = (series x.val n).1 ∧ state.2.1.val = (series x.val n).2 ∧
      state.2.2.val = (n : Int) + 1)
  · rintro ⟨term, sum, k⟩ ⟨n, nBound, term_eq, sum_eq, k_eq⟩
    change term.val = (series x.val n).1 at term_eq
    change sum.val = (series x.val n).2 at sum_eq
    change k.val = (n : Int) + 1 at k_eq
    by_cases final : n = 24
    · subst n
      have done : ¬ k ≤ 24#i128 := by change ¬ k.val ≤ 24; omega
      simpa only [kernel.decay_fixed_loop.body, kernel.WEIGHT_ORDER, if_neg done, spec_ok]
        using sum_eq
    · have range : n < 24 := by omega
      obtain ⟨control, call, t, s, k', rfl, t_eq, s_eq, k_next⟩ :=
        spec_imp_exists (step_at nonneg upper range term_eq sum_eq k_eq)
      simp only [call, spec_ok]
      refine ⟨⟨n + 1, by omega, t_eq, s_eq, ?_⟩, ?_⟩
      · omega
      · omega
  · exact ⟨0, by decide, rfl, rfl, rfl⟩

end NavierStokes3NormalHeatDecayCapture

/-- info: 'NavierStokes3NormalHeatDecayCapture.decay_fixed_loop_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3NormalHeatDecayCapture.decay_fixed_loop_series
