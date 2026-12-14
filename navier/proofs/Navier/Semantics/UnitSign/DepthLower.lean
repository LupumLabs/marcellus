import Navier.Semantics.UnitSign.DepthLower.Tiling
import Navier.Semantics.UnitSign.DepthLower.Shape
import Mathlib.Analysis.SpecificLimits.Normed

/-! Depth, leaf-count and width lower bounds for dyadic certificates, on the dip family
`X^m + (A X - 1)^2`, `m ≥ 3`, `A ≥ 3` odd: degree `m`, height `A^2`, value `A^(-m)` at `1/A`.

Every valid certificate, under any claim, has cofactor `q * dip` with `q > 0`
(`dip_certificate_shape`). The tiling has a leaf holding `1/A`; at formal degree `R` it has
`A^m ≤ 3 R^2 4^depth`, at the native degree also `2 A^m ≤ 2^(m + 2 depth)`, and the tiling has
`depth + 1` leaves or more. The depth bounds need the formal degree bounded: they degrade as
`R` grows.

For `m = 32`, `A = 3`, a leaf holding `1/3` that passes for `dip` itself at the native degree
has depth `≥ 10`, and the first coefficient of `dip` itself on it, cleared with multiplier
`2^(32 D)`, exceeds `2^127`. A rational multiple of `dip` as cofactor can shrink that
coefficient.

Two real leaves cut at `1/A` suffice (`dip_two_leaves`), and `D + 1` dyadic leaves at the
native degree suffice once `A^(m+2) ≤ 4^D` and `2 A m ≤ 2^D` (`dip_certificate_exists`), so
the depth is the price of aligned cells and, at the native degree, the bounds are tight up to
`O(log m + log A)` levels. -/

namespace Navier.Semantics.UnitSign

open Polynomial DepthLower

set_option autoImplicit false

noncomputable section

namespace DepthLower

theorem inv_mem_unit {A : ℕ} (hA : 0 < A) : (1 / A : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have ha : (1 : ℝ) ≤ A := by exact_mod_cast hA
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact ha⟩

/-- Every leaf of a valid certificate for the dip family passes for the dip itself. -/
theorem dip_leaves_pass {m A : ℕ} (hm : 3 ≤ m) (hA : 0 < A) {c : Certificate}
    (hc : c.Valid (dipQ m A)) :
    m ≤ c.degree ∧ c.cofactor.natDegree = m ∧
      ∀ l ∈ c.leaves, LeafPositive c.degree (dipR m A) l := by
  obtain ⟨-, -, -, -, q, hq, hcof⟩ := dip_certificate_shape hm hA hc
  have hnat : c.cofactor.natDegree = m := by
    rw [hcof, natDegree_C_mul hq.ne', dipQ_natDegree hm]
  refine ⟨hnat ▸ hc.degree_le, hnat, fun l hl => ?_⟩
  have h := hc.leaves_pass l hl
  rw [hcof, Polynomial.map_mul, map_C, dipQ_map] at h
  have hq' : (0 : ℝ) < algebraMap ℚ ℝ q := by
    rw [eq_ratCast]
    exact_mod_cast hq
  exact (passes_C_mul_iff hq' _ _ _).mp h

/-- Exponentials beat powers: some `m ≥ 3` has `3 (16 m)^j < 3^m`. -/
theorem exists_pow_gt (j : ℕ) : ∃ m, 3 ≤ m ∧ 3 * (16 * m) ^ j < 3 ^ m := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt j (by norm_num : (1 : ℝ) < 3)
  have hε : (0 : ℝ) < 1 / (3 * 16 ^ j) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  obtain ⟨M, hM1, hM2⟩ : ∃ M, N ≤ M ∧ 3 ≤ M :=
    ⟨max N 3, le_max_left _ _, le_max_right _ _⟩
  refine ⟨M, hM2, ?_⟩
  have h := hN M hM1
  have h3 : (0 : ℝ) < 3 ^ M := by positivity
  rw [div_lt_div_iff₀ h3 (by positivity), one_mul] at h
  have : ((3 * (16 * M) ^ j : ℕ) : ℝ) < ((3 ^ M : ℕ) : ℝ) := by
    push_cast
    rw [mul_pow]
    linarith
  exact_mod_cast this

end DepthLower

/-- Native tilings: every passing dyadic tiling at the native degree has a leaf with
`2 A^m ≤ 2^(m + 2 D)` and `A^m ≤ 3 m^2 4^D` for its depth `D`, and at least `D + 1` leaves. -/
theorem dip_tiling_native {m A : ℕ} (hm : 2 ≤ m) (hA : 3 ≤ A) (hodd : Odd A)
    {leaves : List Leaf} (ht : DyadicTiling leaves)
    (hpass : ∀ l ∈ leaves, LeafPositive m (X ^ m + (C (A : ℝ) * X - 1) ^ 2) l) :
    ∃ l ∈ leaves, 2 * A ^ m ≤ 2 ^ (m + 2 * l.depth) ∧ A ^ m ≤ 3 * m ^ 2 * 4 ^ l.depth ∧
      l.depth + 1 ≤ leaves.length := by
  obtain ⟨l, hl, hx⟩ := ht.covers (1 / A) (inv_mem_unit (by omega))
  exact ⟨l, hl, dip_leaf_native hm hA hodd l hx (hpass l hl),
    dip_leaf_elevated hm le_rfl hA hodd l hx (hpass l hl), tiling_depth_succ_le_length ht hl⟩

/-- Certificates at any formal degree: every valid certificate for the dip family, under any
claim, has formal degree `R ≥ m` and a leaf with `A^m ≤ 3 R^2 4^D` for its depth `D`; its
tiling has at least `D + 1` leaves. -/
theorem dip_certificate_elevated {m A : ℕ} (hm : 3 ≤ m) (hA : 3 ≤ A) (hodd : Odd A)
    {c : Certificate} (hc : c.Valid (X ^ m + (C (A : ℚ) * X - 1) ^ 2)) :
    m ≤ c.degree ∧ ∃ l ∈ c.leaves, A ^ m ≤ 3 * c.degree ^ 2 * 4 ^ l.depth ∧
      l.depth + 1 ≤ c.leaves.length := by
  obtain ⟨hdeg, -, hpass⟩ := dip_leaves_pass hm (by omega) hc
  obtain ⟨l, hl, hx⟩ := hc.tiling.covers (1 / A) (inv_mem_unit (by omega))
  exact ⟨hdeg, l, hl, dip_leaf_elevated (by omega) hdeg hA hodd l hx (hpass l hl),
    tiling_depth_succ_le_length hc.tiling hl⟩

/-- Certificates at the native degree: a valid certificate whose formal degree is its cofactor
degree has formal degree `m` and a leaf with `2 A^m ≤ 2^(m + 2 D)` and `A^m ≤ 3 m^2 4^D` for
its depth `D`; its tiling has at least `D + 1` leaves. -/
theorem dip_certificate_native {m A : ℕ} (hm : 3 ≤ m) (hA : 3 ≤ A) (hodd : Odd A)
    {c : Certificate} (hc : c.Valid (X ^ m + (C (A : ℚ) * X - 1) ^ 2))
    (hn : c.degree = c.cofactor.natDegree) :
    c.degree = m ∧ ∃ l ∈ c.leaves, 2 * A ^ m ≤ 2 ^ (m + 2 * l.depth) ∧
      A ^ m ≤ 3 * m ^ 2 * 4 ^ l.depth ∧ l.depth + 1 ≤ c.leaves.length := by
  obtain ⟨-, hnat, hpass⟩ := dip_leaves_pass hm (by omega) hc
  have hd : c.degree = m := hn.trans hnat
  rw [hd] at hpass
  exact ⟨hd, dip_tiling_native (by omega) hA hodd hc.tiling hpass⟩

/-- Closed instance `m = 32`, `A = 3`: a leaf whose closed interval holds `1/3` and that
passes for `dip` itself at the native degree has depth at least `10`, and the first
coefficient of `dip` on it cleared with multiplier `2^(32 D)`, the integer
`2^(32 D) dip(a / 2^D)` (`dip_first_cleared`), exceeds `2^127`. -/
theorem dip_thirtytwo_three (l : Leaf) (hx : (1 / 3 : ℝ) ∈ Set.Icc l.low l.high)
    (h : LeafPositive 32 (X ^ 32 + (C (3 : ℝ) * X - 1) ^ 2) l) :
    10 ≤ l.depth ∧
      (2 : ℤ) ^ 127 < l.index ^ 32 + 2 ^ (l.depth * 30) * (3 * l.index - 2 ^ l.depth) ^ 2 := by
  have hx' : (1 / ((3 : ℕ) : ℝ)) ∈ Set.Icc l.low l.high := by simpa using hx
  have h' : LeafPositive 32 (X ^ 32 + (C ((3 : ℕ) : ℝ) * X - 1) ^ 2) l := by simpa using h
  have hd := dip_leaf_native (by norm_num) le_rfl (by decide) l hx' h'
  have h10 : 10 ≤ l.depth := by
    by_contra hlt
    have : 2 ^ (32 + 2 * l.depth) ≤ 2 ^ 50 := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at hd
    omega
  have h6 : 2 * 3 ≤ 2 ^ l.depth :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h10)
  have hi := dip_index_lower (by norm_num) l hx' h6
  have h1024 : 2 ^ 10 ≤ 2 ^ l.depth := Nat.pow_le_pow_right (by norm_num) h10
  have h16 : 16 ≤ l.index := by omega
  have hpow : (2 : ℤ) ^ 127 < (l.index : ℤ) ^ 32 := by
    have : (16 : ℤ) ^ 32 ≤ (l.index : ℤ) ^ 32 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h16) 32
    linarith [show (2 : ℤ) ^ 127 < 16 ^ 32 by norm_num]
  have : (0 : ℤ) ≤ 2 ^ (l.depth * 30) * (3 * l.index - 2 ^ l.depth) ^ 2 := by positivity
  exact ⟨h10, by linarith⟩

/-- Upper bound: `D + 1` dyadic leaves at the native degree certify the positive claim
once `A^(m+2) ≤ 4^D` and `2 A m ≤ 2^D`: the branch toward `1/A` plus its siblings. -/
theorem dip_certificate_exists {m A D : ℕ} (hm : 2 ≤ m) (hA : 0 < A)
    (h1 : A ^ (m + 2) ≤ 4 ^ D) (h2 : 2 * A * m ≤ 2 ^ D) :
    ∃ c : Certificate, c.Valid (X ^ m + (C (A : ℚ) * X - 1) ^ 2) ∧ c.PositiveShape ∧
      c.degree = m ∧ c.leaves.length = D + 1 := by
  have ha : (0 : ℝ) < A := by exact_mod_cast hA
  let c : Certificate :=
    { scale := 1, alpha := 0, beta := 0, square := 1, cofactor := dipQ m A, degree := m,
      leaves := toward (1 / A) D 0 0 }
  refine ⟨c, ⟨one_pos, by simp [c], ?_, ?_, ?_⟩, ⟨rfl, rfl, natDegree_one, one_ne_zero⟩,
    rfl, toward_length _ _ _ _⟩
  · have := dipR_degree hm A
    rwa [← dipQ_map, natDegree_map] at this
  · show Contiguous 0 (toward (1 / A) D 0 0) 1
    have h := toward_contiguous (1 / (A : ℝ)) D 0 0
    simp only [Nat.cast_zero, Nat.zero_add, Nat.cast_one, pow_zero, div_one] at h
    exact h
  · intro l hl
    show Passes m _ l.low l.width
    rw [dipQ_map]
    have hlow : 0 ≤ l.low := by unfold Leaf.low; positivity
    have hw := l.width_pos
    have hx :
        (1 / A : ℝ) ∈ Set.Icc (((0 : ℕ) : ℝ) / 2 ^ 0) (((0 + 1 : ℕ) : ℝ) / 2 ^ 0) := by
      simpa using inv_mem_unit hA
    rcases toward_cases (1 / A) D 0 0 hx l hl with ⟨hd, hin⟩ | hside | hside
    · refine dipR_near hm hA hlow hw.le hin.2 ?_ ?_
      · simp only [Leaf.width, hd, zero_add]
        have h1' : ((A ^ (m + 2) : ℕ) : ℝ) ≤ ((4 ^ D : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h1'
        have e : ((2 : ℝ) ^ D) ^ 2 = 4 ^ D := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        rw [div_pow, one_pow, mul_one_div, e, div_le_one (by positivity)]
        exact h1'
      · simp only [Leaf.width, hd, zero_add]
        have h2' : ((2 * A * m : ℕ) : ℝ) ≤ ((2 ^ D : ℕ) : ℝ) := by exact_mod_cast h2
        push_cast at h2'
        rw [mul_one_div, div_le_one (by positivity)]
        exact h2'
    · refine dipR_far hm A hlow hw.le (mul_nonneg ?_ ?_)
      · have := (div_le_iff₀ ha).mp hside
        linarith
      · have := (div_le_iff₀ ha).mp hside
        nlinarith
    · have hhigh : l.low + l.width ≤ 1 / A := hside
      refine dipR_far hm A hlow hw.le (mul_nonneg_of_nonpos_of_nonpos ?_ ?_)
      · have := (le_div_iff₀ ha).mp hhigh
        nlinarith
      · have := (le_div_iff₀ ha).mp hhigh
        linarith

/-- H9 refuted, with the formal degree capped by a function of the degree (the native
degree is the case `g = id`): no `f, g` give every positive polynomial a valid certificate
with formal degree `≤ g(deg p)` and at most `f(deg p)` leaves. Witness: `dip 3 A` for large
odd `A`. Uncapped elevation is outside this statement. -/
theorem leafCount_hypothesis_refuted :
    ¬ ∃ f g : ℕ → ℕ, ∀ p : ℚ[X], (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) →
      ∃ c : Certificate, c.Valid p ∧ c.degree ≤ g p.natDegree ∧
        c.leaves.length ≤ f p.natDegree := by
  rintro ⟨f, g, hfg⟩
  set B := 3 * g 3 ^ 2 * 4 ^ f 3
  set A := 2 * B + 3
  have hA : 3 ≤ A := by omega
  have hodd : Odd A := ⟨B + 1, by omega⟩
  obtain ⟨c, hc, hdeg, hlen⟩ := hfg (dipQ 3 A) (fun u hu => by
    rw [aeval_eq_eval_map, dipQ_map]
    exact dipR_pos 3 A hu.1)
  rw [dipQ_natDegree le_rfl] at hdeg hlen
  obtain ⟨-, l, hl, hb, hcount⟩ := dip_certificate_elevated le_rfl hA hodd hc
  have h4 : 4 ^ l.depth ≤ 4 ^ f 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hg : c.degree ^ 2 ≤ g 3 ^ 2 := Nat.pow_le_pow_left hdeg 2
  have hB : A ^ 3 ≤ B := hb.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hg) h4)
  have : A ≤ A ^ 3 := Nat.le_self_pow (by norm_num) A
  omega

/-- H8 and H10 refuted: depth is not `O(B + log d)`, even with the formal degree polynomially
bounded. With coefficients below `16` in absolute value (`B = 4`), no `K, E` give, for every
degree `m ≥ 3`, a valid certificate of `dip m 3` with formal degree at most `(16 m)^E` and
every leaf of depth `D` satisfying `2^D ≤ (16 m)^K`, that is `D ≤ K (4 + log2 m)`. -/
theorem depth_hypothesis_refuted :
    ¬ ∃ K E : ℕ, ∀ m, 3 ≤ m → ∃ c : Certificate,
      c.Valid (X ^ m + (C (3 : ℚ) * X - 1) ^ 2) ∧ c.degree ≤ (16 * m) ^ E ∧
        ∀ l ∈ c.leaves, 2 ^ l.depth ≤ (16 * m) ^ K := by
  rintro ⟨K, E, h⟩
  obtain ⟨m, hm, hbig⟩ := exists_pow_gt (2 * (E + K))
  obtain ⟨c, hc, hdeg, hdepth⟩ := h m hm
  have hc' : c.Valid (X ^ m + (C ((3 : ℕ) : ℚ) * X - 1) ^ 2) := by simpa using hc
  obtain ⟨-, l, hl, hb, -⟩ := dip_certificate_elevated hm le_rfl (by decide) hc'
  have h1 : c.degree ^ 2 ≤ (16 * m) ^ (2 * E) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left hdeg 2
  have h2 : 4 ^ l.depth ≤ (16 * m) ^ (2 * K) := by
    have e4 : 4 ^ l.depth = (2 ^ l.depth) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [pow_mul', e4]
    exact Nat.pow_le_pow_left (hdepth l hl) 2
  have h3 : 3 ^ m ≤ 3 * (16 * m) ^ (2 * (E + K)) := by
    calc
      3 ^ m ≤ 3 * c.degree ^ 2 * 4 ^ l.depth := hb
      _ ≤ 3 * (16 * m) ^ (2 * E) * (16 * m) ^ (2 * K) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 3 h1) h2
      _ = 3 * (16 * m) ^ (2 * (E + K)) := by rw [mul_add, pow_add, mul_assoc]
  omega

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.dip_tiling_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.dip_tiling_native

/-- info: 'Navier.Semantics.UnitSign.dip_certificate_elevated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.dip_certificate_elevated

/-- info: 'Navier.Semantics.UnitSign.dip_certificate_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.dip_certificate_native

/-- info: 'Navier.Semantics.UnitSign.dip_thirtytwo_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.dip_thirtytwo_three

/-- info: 'Navier.Semantics.UnitSign.dip_certificate_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.dip_certificate_exists

/-- info: 'Navier.Semantics.UnitSign.leafCount_hypothesis_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.leafCount_hypothesis_refuted

/-- info: 'Navier.Semantics.UnitSign.depth_hypothesis_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.depth_hypothesis_refuted
