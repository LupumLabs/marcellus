import Navier.FreeSurfaceResponse.ExposureMoments.ModelTime
import Navier.FreeSurfaceResponse.ExposureMoments.Outward

/-! Exact decoding in `time.rs`. A binary64 word means `(-1)^s m 2^e`; `local_time` returns
that value at Q62 exactly or nothing, `durations` returns every duration exactly on one common
grid `2^grid`, below `2^57`, and `triple`/`amplitude` enclose `n x y z` and `k0 (d · n) h` at
Q50. The loops `bit_length` and `trailing_zeros` are a bound on the significant bits and a
divisor. These hold for every natural; they describe the Rust words because every identity word
is a `Word`, below `2^64`. -/

namespace Navier.FreeSurfaceResponse.ExposureMoments

set_option autoImplicit false

noncomputable section

/-! ### Values -/

/-- `(-1)^negative mantissa 2^exponent`. -/
def Binary64.value (v : Binary64) : ℝ :=
  (if v.negative then -1 else 1) * v.mantissa * (2 : ℝ) ^ v.exponent

/-- The value of a word, `0` for the non-finite words the producer refuses. -/
def wordValue (bits : ℕ) : ℝ :=
  match decode bits with
  | some v => v.value
  | none => 0

theorem wordValue_of_decode {bits : ℕ} {v : Binary64} (h : decode bits = some v) :
    wordValue bits = v.value := by
  simp [wordValue, h]

theorem decode_mantissa_lt {bits : ℕ} {v : Binary64} (h : decode bits = some v) :
    v.mantissa < 2 ^ 53 := by
  have hf : bits &&& (2 ^ 52 - 1) < 2 ^ 52 := by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by positivity)
  simp only [decode] at h
  split_ifs at h <;> simp only [Option.some.injEq] at h <;> rw [← h]
  · simp only
    omega
  · exact Nat.or_lt_two_pow (by omega) (Nat.pow_lt_pow_right (by norm_num) (by norm_num))

/-! ### Bits -/

theorem shift_and_one (x n : ℕ) : (x >>> n) &&& 1 = x / 2 ^ n % 2 := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]

/-- The `bit_length` loop after `n` passes bounds the low `n` bits. -/
theorem bit_length_loop (x : ℕ) : ∀ n, x % 2 ^ n <
    2 ^ ((List.range n).foldl (fun length index =>
      if (x >>> index) &&& 1 = 1 then index + 1 else length) 0)
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [Nat.mod_pow_succ, shift_and_one]
    split_ifs with h
    · rw [h, mul_one]
      have := Nat.mod_lt x (pow_pos (by norm_num : 0 < 2) n)
      rw [pow_succ]
      omega
    · have h0 : x / 2 ^ n % 2 = 0 := by omega
      rw [h0, mul_zero, add_zero]
      exact bit_length_loop x n

theorem lt_two_pow_bit_length {x : ℕ} (h : x < 2 ^ 128) : x < 2 ^ bit_length x := by
  have := bit_length_loop x 128
  rwa [Nat.mod_eq_of_lt h] at this

/-- The `trailing_zeros` loop read from index `k` up: every bit from `k` below its result is
zero. -/
theorem trailing_zeros_loop (x : ℕ) : ∀ m k, k + m = 64 →
    ∀ j, k ≤ j → j < List.foldr (fun index count =>
      if (x >>> index) &&& 1 = 1 then index else count) 64 (List.range' k m) →
      x.testBit j = false
  | 0, k, hk => by
    intro j hj hlt
    simp at hlt
    omega
  | m + 1, k, hk => by
    intro j hj hlt
    rw [List.range'_succ, List.foldr_cons] at hlt
    split_ifs at hlt with h
    · omega
    · rcases Nat.eq_or_lt_of_le hj with e | e
      · subst e
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
        rw [shift_and_one] at h
        omega
      · exact trailing_zeros_loop x m (k + 1) (by omega) j e hlt

theorem trailing_zeros_eq (x : ℕ) : trailing_zeros x = List.foldr (fun index count =>
    if (x >>> index) &&& 1 = 1 then index else count) 64 (List.range' 0 64) := by
  rw [trailing_zeros, List.foldl_reverse, List.range_eq_range']

/-- `2^(trailing_zeros x)` divides `x`. -/
theorem two_pow_trailing_zeros_dvd (x : ℕ) : 2 ^ trailing_zeros x ∣ x := by
  have bits := trailing_zeros_loop x 64 0 rfl
  rw [← trailing_zeros_eq] at bits
  apply Nat.dvd_of_mod_eq_zero
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases hj : j < trailing_zeros x
  · simp [hj, bits j (Nat.zero_le j) hj]
  · simp [hj]

/-! ### Local times -/

theorem cast_shiftRight (m k : ℕ) : ((((m : ℤ) >>> k : ℤ)) : ℝ) = ((m >>> k : ℕ) : ℝ) := by
  rw [← Int.natCast_shiftRight, Int.cast_natCast]

theorem two_zpow_cast (n : ℕ) : (2 : ℝ) ^ (n : ℤ) = 2 ^ n := zpow_natCast 2 n

/-- `local_time` decodes exactly: `x = value · 2^62`, `0 ≤ x ≤ 2^62`. -/
theorem local_time_exact {bits : ℕ} {x : ℤ} (h : local_time bits = some x) :
    (x : ℝ) = wordValue bits * 2 ^ 62 ∧ 0 ≤ x ∧ x ≤ TIME_ONE := by
  unfold local_time at h
  cases hd : decode bits with
  | none => rw [hd] at h; simp at h
  | some v =>
    rw [hd] at h
    rw [wordValue_of_decode hd]
    simp only [TIME_BITS, Nat.cast_ofNat] at h
    by_cases hm : v.mantissa = 0
    · rw [if_pos hm] at h
      simp only [Option.some.injEq] at h
      subst h
      simp [Binary64.value, hm, TIME_ONE]
    rw [if_neg hm] at h
    by_cases hn : v.negative = true
    · rw [if_pos hn] at h; simp at h
    rw [if_neg hn] at h
    have hn' : v.negative = false := by simpa using hn
    have val : v.value = v.mantissa * (2 : ℝ) ^ v.exponent := by
      simp [Binary64.value, hn']
    rw [val]
    by_cases s1 : v.exponent + 62 > 62
    · rw [if_pos s1] at h; simp at h
    rw [if_neg s1] at h
    by_cases s2 : v.exponent + 62 ≥ 0
    · rw [if_pos s2] at h
      simp only at h
      split_ifs at h with hx
      simp only [Option.some.injEq] at h
      subst h
      set k := (v.exponent + 62).toNat
      have hk : (k : ℤ) = v.exponent + 62 := Int.toNat_of_nonneg s2
      refine ⟨?_, by rw [Int.shiftLeft_eq]; positivity, hx⟩
      rw [Int.shiftLeft_eq]
      push_cast
      rw [← zpow_natCast (2 : ℝ) k, hk, zpow_add₀ (by norm_num)]
      norm_num
      ring
    rw [if_neg s2] at h
    split_ifs at h with s3
    simp only at h
    split_ifs at h with hx
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨?_, Int.natCast_nonneg _, hx⟩
    obtain ⟨_, hzero⟩ := s3
    rw [Nat.and_two_pow_sub_one_eq_mod] at hzero
    set k := (-(v.exponent + 62)).toNat
    have hk : (k : ℤ) = -(v.exponent + 62) := Int.toNat_of_nonneg (by omega)
    have hdiv : v.mantissa = 2 ^ k * (v.mantissa >>> k) := by
      rw [Nat.shiftRight_eq_div_pow]
      exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hzero)).symm
    have e : (v.mantissa : ℝ) = 2 ^ k * ((v.mantissa >>> k : ℕ) : ℝ) := by exact_mod_cast hdiv
    have ex : v.exponent = -(k : ℤ) - 62 := by omega
    rw [e, ex, ← zpow_natCast (2 : ℝ) k]
    have : (2 : ℝ) ^ (k : ℤ) * 2 ^ (-(k : ℤ) - 62) * 2 ^ 62 = 1 := by
      rw [show (2 : ℝ) ^ 62 = 2 ^ (62 : ℤ) by norm_num, ← zpow_add₀ (by norm_num),
        ← zpow_add₀ (by norm_num)]
      ring_nf
      simp
    have key : (((v.mantissa >>> k : ℕ) : ℤ) : ℝ) =
        2 ^ (k : ℤ) * ((v.mantissa >>> k : ℕ) : ℝ) * 2 ^ (-(k : ℤ) - 62) * 2 ^ 62 := by
      calc (((v.mantissa >>> k : ℕ) : ℤ) : ℝ) = ((v.mantissa >>> k : ℕ) : ℝ) * 1 := by
            rw [mul_one]; norm_cast
        _ = _ := by rw [← this]; ring
    rw [← key]

/-! ### Durations -/

/-- What `duration_step` keeps about every accepted part. -/
structure ScanInvariant (scan : DurationScan) : Prop where
  finite : ∀ v ∈ scan.parts, v.negative = false ∧ v.mantissa ≠ 0 ∧ v.mantissa < 2 ^ 53
  grid : ∀ v ∈ scan.parts, scan.grid ≤ v.exponent + trailing_zeros v.mantissa
  top : ∀ v ∈ scan.parts, v.exponent + bit_length v.mantissa ≤ scan.top

/-- The scan state after accepting a part. -/
def acceptPart (scan : DurationScan) (v : Binary64) : DurationScan :=
  ⟨scan.parts ++ [v],
    if v.exponent + trailing_zeros v.mantissa < scan.grid then v.exponent + trailing_zeros v.mantissa
    else scan.grid,
    if v.exponent + bit_length v.mantissa > scan.top then v.exponent + bit_length v.mantissa
    else scan.top, none⟩

theorem duration_step_stuck {scan : DurationScan} (h : scan.failure.isSome) (entry : ℕ × CellWords) :
    duration_step scan entry = scan := by
  simp [duration_step, h]

theorem duration_fold_stuck (l : List (ℕ × CellWords)) {scan : DurationScan}
    (h : scan.failure.isSome) : l.foldl duration_step scan = scan := by
  induction l with
  | nil => rfl
  | cons e r ih => simp only [List.foldl_cons, duration_step_stuck h, ih]

/-- A clean scan accepts exactly the decoded, positive, finite durations. -/
theorem duration_scan (entries : List (ℕ × CellWords)) (scan : DurationScan) (inv : ScanInvariant scan)
    (hfail : scan.failure = none) (h : (entries.foldl duration_step scan).failure = none) :
    ∃ vs, (entries.foldl duration_step scan).parts = scan.parts ++ vs ∧
      List.Forall₂ (fun e v => decode e.2.duration = some v) entries vs ∧
      ScanInvariant (entries.foldl duration_step scan) := by
  induction entries generalizing scan with
  | nil => exact ⟨[], by simp, List.Forall₂.nil, inv⟩
  | cons entry rest ih =>
    simp only [List.foldl_cons] at h ⊢
    cases hd : decode entry.2.duration with
    | none =>
      have hs : (duration_step scan entry).failure.isSome := by simp [duration_step, hfail, hd]
      rw [duration_fold_stuck rest hs] at h
      simp [h] at hs
    | some v =>
      by_cases hv : v.negative = false ∧ v.mantissa ≠ 0
      · have hm := decode_mantissa_lt hd
        have step : duration_step scan entry = acceptPart scan v := by
          simp [duration_step, hfail, hd, hv.1, hv.2, acceptPart]
        rw [step] at h ⊢
        have inv' : ScanInvariant (acceptPart scan v) := by
          refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
          · rcases List.mem_append.mp hw with hw | hw
            · exact inv.finite w hw
            · simp only [List.mem_singleton] at hw
              subst hw
              exact ⟨hv.1, hv.2, hm⟩
          · simp only [acceptPart]
            rcases List.mem_append.mp hw with hw | hw
            · have := inv.grid w hw
              split_ifs <;> omega
            · simp only [List.mem_singleton] at hw
              subst hw
              split_ifs <;> omega
          · simp only [acceptPart]
            rcases List.mem_append.mp hw with hw | hw
            · have := inv.top w hw
              split_ifs <;> omega
            · simp only [List.mem_singleton] at hw
              subst hw
              split_ifs <;> omega
        obtain ⟨vs, hparts, hforall, hinv⟩ := ih _ inv' rfl h
        refine ⟨v :: vs, by rw [hparts]; simp [acceptPart], List.Forall₂.cons hd hforall, hinv⟩
      · have hs : (duration_step scan entry).failure.isSome := by
          simp only [duration_step, hfail, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hd]
          rw [if_neg (by simpa using hv)]
          rfl
        rw [duration_fold_stuck rest hs] at h
        simp [h] at hs

/-- Every duration word is exact on the grid, positive and below `2^57`. -/
theorem durations_exact {cells : List CellWords} {words : List ℤ} (h : durations cells = .ok words) :
    words.length = cells.length ∧ ∃ grid : ℤ, ∀ i (hi : i < cells.length),
      (words.getD i 0 : ℝ) * 2 ^ grid = wordValue (cells[i]).duration ∧
        0 < words.getD i 0 ∧ words.getD i 0 < 2 ^ 57 := by
  unfold durations at h
  dsimp only at h
  set entries := cells.zipIdx.map fun entry => (entry.2, entry.1) with he
  set scan := entries.foldl duration_step ⟨[], 2 ^ 31 - 1, -2 ^ 31, none⟩ with hscan
  have hlen : entries.length = cells.length := by simp [entries]
  cases hf : scan.failure with
  | some r => rw [hf] at h; simp at h
  | none =>
    rw [hf] at h
    simp only at h
    split_ifs at h with hg
    simp only [Except.ok.injEq] at h
    subst h
    obtain ⟨vs, hparts, hforall, inv⟩ := duration_scan entries ⟨[], 2 ^ 31 - 1, -2 ^ 31, none⟩
      ⟨by simp, by simp, by simp⟩ rfl hf
    simp only [List.nil_append] at hparts
    rw [← hscan] at hparts inv
    have hvl : vs.length = cells.length := by rw [← hlen]; exact hforall.length_eq.symm
    refine ⟨by simp [hparts, hvl], scan.grid, fun i hi => ?_⟩
    have hi' : i < vs.length := by omega
    have hdec : decode (cells[i]).duration = some vs[i] := by
      have := (List.forall₂_iff_get.mp hforall).2 i (by omega) hi'
      simpa [entries] using this
    have hmem : vs[i] ∈ scan.parts := by rw [hparts]; exact List.getElem_mem hi'
    set v := vs[i]
    obtain ⟨hneg, hm0, hm53⟩ := inv.finite v hmem
    have hgrid := inv.grid v hmem
    have htop := inv.top v hmem
    have hget : (scan.parts.map (duration_word scan.grid)).getD i 0 = duration_word scan.grid v := by
      rw [hparts, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
    rw [hget, wordValue_of_decode hdec]
    push Not at hg
    simp only [DURATION_BITS] at hg
    have hbl := lt_two_pow_bit_length (x := v.mantissa) (by omega)
    have val : v.value = v.mantissa * (2 : ℝ) ^ v.exponent := by simp [Binary64.value, hneg]
    rw [val]
    simp only [duration_word]
    split_ifs with hs
    · set k := (v.exponent - scan.grid).toNat
      have hk : (k : ℤ) = v.exponent - scan.grid := Int.toNat_of_nonneg hs
      refine ⟨?_, ?_, ?_⟩
      · rw [Int.shiftLeft_eq]
        push_cast
        rw [← zpow_natCast (2 : ℝ) k, hk, mul_assoc, ← zpow_add₀ (by norm_num)]
        ring_nf
      · rw [Int.shiftLeft_eq]
        have : (0 : ℤ) < v.mantissa := by exact_mod_cast Nat.pos_of_ne_zero hm0
        positivity
      · rw [Int.shiftLeft_eq]
        have : (v.mantissa : ℤ) < 2 ^ bit_length v.mantissa := by exact_mod_cast hbl
        calc (v.mantissa : ℤ) * 2 ^ k < 2 ^ bit_length v.mantissa * 2 ^ k :=
              mul_lt_mul_of_pos_right this (by positivity)
          _ = 2 ^ (bit_length v.mantissa + k) := by rw [pow_add]
          _ ≤ 2 ^ 57 := pow_le_pow_right₀ (by norm_num) (by omega)
    · set k := (-(v.exponent - scan.grid)).toNat
      have hk : (k : ℤ) = scan.grid - v.exponent := by
        rw [Int.toNat_of_nonneg (by omega)]; ring
      have hkt : k ≤ trailing_zeros v.mantissa := by omega
      have hdvd : 2 ^ k ∣ v.mantissa :=
        (Nat.pow_dvd_pow 2 hkt).trans (two_pow_trailing_zeros_dvd v.mantissa)
      have hq : v.mantissa = 2 ^ k * (v.mantissa >>> k) := by
        rw [Nat.shiftRight_eq_div_pow]; exact (Nat.mul_div_cancel' hdvd).symm
      refine ⟨?_, ?_, ?_⟩
      · have e : (v.mantissa : ℝ) = 2 ^ k * ((v.mantissa >>> k : ℕ) : ℝ) := by exact_mod_cast hq
        rw [e, ← zpow_natCast (2 : ℝ) k, show v.exponent = scan.grid - (k : ℤ) by omega]
        have : (2 : ℝ) ^ (k : ℤ) * 2 ^ (scan.grid - (k : ℤ)) = 2 ^ scan.grid := by
          rw [← zpow_add₀ (by norm_num)]; ring_nf
        push_cast
        rw [mul_comm ((2 : ℝ) ^ (k : ℤ)), mul_assoc, this]
        norm_cast
      · have : 0 < v.mantissa >>> k := by
          rcases Nat.eq_zero_or_pos (v.mantissa >>> k) with h0 | h0
          · rw [h0, mul_zero] at hq; exact absurd hq hm0
          · exact h0
        exact_mod_cast this
      · have hlt : v.mantissa >>> k < 2 ^ 57 := by
          rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
          exact lt_of_lt_of_le hbl (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast hlt

end

end Navier.FreeSurfaceResponse.ExposureMoments

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.wordValue_of_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.wordValue_of_decode

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.decode_mantissa_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.decode_mantissa_lt

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.shift_and_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.shift_and_one

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.bit_length_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.bit_length_loop

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.lt_two_pow_bit_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.lt_two_pow_bit_length

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.trailing_zeros_loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.trailing_zeros_loop

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.trailing_zeros_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.trailing_zeros_eq

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.two_pow_trailing_zeros_dvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.two_pow_trailing_zeros_dvd

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.cast_shiftRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.cast_shiftRight

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.two_zpow_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.two_zpow_cast

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.local_time_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.local_time_exact

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.duration_step_stuck' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.duration_step_stuck

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.duration_fold_stuck' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.duration_fold_stuck

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.duration_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.duration_scan

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.durations_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.durations_exact
