import Max.Fracture.FrozenPatchUnknownSupport
import Max.Fracture.FrozenPatchRationalHeatWitness
import Mathlib.Data.Nat.Log

/-! # Exact rational four-atom heat witnesses

Sign bisection produces a rational two-atom fit above the target. Mixing it
with the rational lower-contact fit gives four strictly ordered drives and
preserves the captured moments `(8, 5, 29/8)`.
-/

namespace Max.FrozenPatchRationalFourAtoms

open FrozenPatchReachableSummary (moment read evolve moment_step)
open FrozenPatchMomentCertificates (prescribed_heat)

set_option autoImplicit false

def lowerHeat : ℚ := 20939 / 9216
def upperHeat : ℚ := 2871 / 1024

/-- Heat at zero voltage after one update of the existing rational patch. -/
abbrev heat {n : ℕ} (e g : Fin n → ℚ) : ℚ := (read e (evolve e g 1) 0).heat

/-- The ordered drives and positive weights replay the capture at the requested heat. -/
structure Witness (h : ℚ) {n : ℕ} (e g : Fin n → ℚ) : Prop where
  ordered : StrictMono e
  support : ∀ i, e i ∈ Set.Icc (-1 : ℚ) 1
  positive : ∀ i, 0 < g i
  mass : moment e g 0 = 8
  first : moment e g 1 = 5
  second : moment e g 2 = 29 / 8
  heat_eq : heat e g = h

private def highNodes (t : ℚ) : Fin 2 → ℚ := ![5 / 8 - t, 5 / 8 + 1 / (16 * t)]

private def highWeights (t : ℚ) : Fin 2 → ℚ := ![8 / (16 * t ^ 2 + 1), 128 * t ^ 2 / (16 * t ^ 2 + 1)]

private def lowNodes : Fin 2 → ℚ := ![11 / 24, 1]

private def lowWeights : Fin 2 → ℚ := ![72 / 13, 32 / 13]

private def nodeSum (t : ℚ) : ℚ := 5 / 4 - t + 1 / (16 * t)

/-- The heat of the rational two-atom fit at a positive parameter. -/
def pairHeat (t : ℚ) : ℚ := upperHeat - nodeSum t ^ 2 / 4

private def midpoint (a b : ℚ) : ℚ := (a + b) / 2

private def bisect : ℕ → ℚ × ℚ
  | 0 => (1, 3 / 2)
  | k + 1 =>
    let (a, b) := bisect k
    let m := midpoint a b
    if 0 ≤ nodeSum m then (m, b) else (a, m)

/-- The rational midpoint after `k` sign bisections on `[1, 3/2]`. -/
def bisectionParameter (k : ℕ) : ℚ := midpoint (bisect k).1 (bisect k).2

private theorem bracket (k : ℕ) :
    let (a, b) := bisect k
    1 ≤ a ∧ a < b ∧ b ≤ 3 / 2 ∧ 0 ≤ nodeSum a ∧ nodeSum b ≤ 0 ∧
      b - a = (1 / 2 : ℚ) / 2 ^ k := by
  induction k with
  | zero => norm_num [bisect, nodeSum]
  | succ k ih =>
    rcases hpair : bisect k with ⟨a, b⟩
    rw [hpair] at ih
    obtain ⟨ha, hab, hb, hsa, hsb, hw⟩ := ih
    let m := midpoint a b
    have ham : a < m := by dsimp [m, midpoint]; linarith only [hab]
    have hmb : m < b := by dsimp [m, midpoint]; linarith only [hab]
    have halfWidth : (1 / 2 : ℚ) / 2 ^ (k + 1) = (b - a) / 2 := by
      rw [pow_succ, ← div_div, ← hw]
    rw [bisect, hpair]
    change (let (a', b') := if 0 ≤ nodeSum m then (m, b) else (a, m)
      1 ≤ a' ∧ a' < b' ∧ b' ≤ 3 / 2 ∧ 0 ≤ nodeSum a' ∧ nodeSum b' ≤ 0 ∧
        b' - a' = (1 / 2 : ℚ) / 2 ^ (k + 1))
    split_ifs with hm
    · exact ⟨ha.trans ham.le, hmb, hb, hm, hsb, by rw [halfWidth]; dsimp [m, midpoint]; ring⟩
    · exact ⟨ha, ham, hmb.le.trans hb, hsa, (lt_of_not_ge hm).le,
        by rw [halfWidth]; dsimp [m, midpoint]; ring⟩

theorem bisectionParameter_mem (k : ℕ) :
    bisectionParameter k ∈ Set.Ioo (1 : ℚ) (3 / 2) := by
  unfold bisectionParameter
  have hb := bracket k
  rcases hpair : bisect k with ⟨a, b⟩
  rw [hpair] at hb
  obtain ⟨ha, hab, hb, _, _, _⟩ := hb
  change 1 < midpoint a b ∧ midpoint a b < 3 / 2
  dsimp [midpoint]
  constructor <;> linarith only [ha, hab, hb]

private theorem nodeSum_difference_le {a b : ℚ} (ha : 1 ≤ a) (hab : a ≤ b) :
    nodeSum a - nodeSum b ≤ (17 / 16) * (b - a) := by
  have ha₀ : 0 < a := by linarith only [ha]
  have hb₀ : 0 < b := ha₀.trans_le hab
  have hden : 16 ≤ 16 * a * b := calc
    (16 : ℚ) = 16 * 1 := by ring
    _ ≤ 16 * a := mul_le_mul_of_nonneg_left ha (by norm_num)
    _ ≤ 16 * a * b := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (ha.trans hab) (by positivity : 0 ≤ 16 * a)
  have hbound := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 16) hden
  have difference : nodeSum a - nodeSum b = (b - a) * (1 + 1 / (16 * a * b)) := by
    unfold nodeSum
    field_simp [ha₀.ne', hb₀.ne']
    ring
  rw [difference, mul_comm (17 / 16)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hbound]) (sub_nonneg.mpr hab)

/-- A sufficient heat error after `k` bisections, expressed entirely in rationals. -/
theorem bisection_error (k : ℕ) :
    upperHeat - pairHeat (bisectionParameter k) ≤ (289 / 1024 : ℚ) / 4 ^ k := by
  have hb := bracket k
  unfold bisectionParameter
  rcases hpair : bisect k with ⟨a, b⟩
  rw [hpair] at hb
  obtain ⟨ha, hab, _, hsa, hsb, hw⟩ := hb
  let m := midpoint a b
  have ham : a ≤ m := by dsimp [m, midpoint]; linarith only [hab]
  have hmb : m ≤ b := by dsimp [m, midpoint]; linarith only [hab]
  have hl := nodeSum_difference_le ha ham
  have hu := nodeSum_difference_le (ha.trans ham) hmb
  have hs : (nodeSum m) ^ 2 ≤ ((17 / 16 : ℚ) / 2 ^ k) ^ 2 := by
    have hw' : (17 / 16 : ℚ) * (b - a) ≤ (17 / 16 : ℚ) / 2 ^ k := by
      rw [hw, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    apply sq_le_sq'
    · linarith only [hl, hw', hmb, hsa]
    · linarith only [hu, hw', ham, hsb]
  have hs' := div_le_div_of_nonneg_right hs (by norm_num : (0 : ℚ) ≤ 4)
  change upperHeat - pairHeat m ≤ _
  rw [pairHeat, sub_sub_cancel, ← show (((17 / 16 : ℚ) / 2 ^ k) ^ 2) / 4 =
      (289 / 1024 : ℚ) / 4 ^ k by
    rw [div_pow, ← pow_mul, Nat.mul_comm k, pow_mul]
    norm_num
    ring]
  exact hs'

/-- A denominator-based bisection depth that suffices for any interior target. -/
def sufficientDepth (h : ℚ) : ℕ := Nat.log 4 (289 * h.den) + 1

private theorem upper_gap {h : ℚ} (hh : h < upperHeat) :
    1 / (1024 * (h.den : ℚ)) ≤ upperHeat - h := by
  have hd : 0 < (h.den : ℚ) := by exact_mod_cast h.den_pos
  have scale : (upperHeat - h) * (1024 * (h.den : ℚ)) =
      2871 * (h.den : ℚ) - 1024 * (h.num : ℚ) := by
    have product := (div_eq_iff hd.ne').mp h.num_div_den
    unfold upperHeat
    linear_combination 1024 * product
  have positive : 0 < (2871 : ℤ) * h.den - 1024 * h.num := by
    have pos := mul_pos (sub_pos.mpr hh) (show (0 : ℚ) < 1024 * h.den by positivity)
    rw [scale] at pos
    exact_mod_cast pos
  have one_le : (1 : ℤ) ≤ 2871 * h.den - 1024 * h.num := by omega
  apply (div_le_iff₀ (by positivity)).mpr
  rw [scale]
  exact_mod_cast one_le

theorem sufficientDepth_bound {h : ℚ} (hh : h < upperHeat) :
    (289 / 1024 : ℚ) / 4 ^ sufficientDepth h < upperHeat - h := by
  have hpow : (289 : ℚ) * h.den < 4 ^ sufficientDepth h := by
    exact_mod_cast Nat.lt_pow_succ_log_self (b := 4) (by decide) (289 * h.den)
  have hd : 0 < (h.den : ℚ) := by exact_mod_cast h.den_pos
  refine lt_of_lt_of_le ?_ (upper_gap hh)
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [hpow]

private theorem heat_eq_moments {n : ℕ} (e g : Fin n → ℚ) :
    heat e g = moment e g 2 - moment e g 4 / 2 := by
  simpa [heat, FrozenPatchReachableSummary.read, evolve] using moment_step e g 2

private theorem cast_moment {n : ℕ} (e g : Fin n → ℚ) (k : ℕ) :
    (moment e g k : ℝ) = FrozenPatchMomentCertificates.moment
      (fun i => (e i : ℝ)) (fun i => (g i : ℝ)) k := by
  simp only [moment, FrozenPatchMomentCertificates.moment, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow]

private theorem cast_highNodes (t : ℚ) : (fun i => (highNodes t i : ℝ)) =
    FrozenPatchUnknownSupport.parameterNodes (t : ℝ) := by
  funext i
  fin_cases i <;> simp [highNodes, FrozenPatchUnknownSupport.parameterNodes]

private theorem cast_highWeights (t : ℚ) : (fun i => (highWeights t i : ℝ)) =
    FrozenPatchUnknownSupport.parameterWeights (t : ℝ) := by
  funext i
  fin_cases i <;> simp [highWeights, FrozenPatchUnknownSupport.parameterWeights]

private theorem high_fit {t : ℚ} (ht : 0 < t) :
    moment (highNodes t) (highWeights t) 0 = 8 ∧
    moment (highNodes t) (highWeights t) 1 = 5 ∧
    moment (highNodes t) (highWeights t) 2 = 29 / 8 ∧
    heat (highNodes t) (highWeights t) = pairHeat t := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hc := (FrozenPatchUnknownSupport.parameter_fit ht').2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Rat.cast_injective (α := ℝ)
    rw [cast_moment, cast_highNodes, cast_highWeights, hc.mass, Rat.cast_ofNat]
  · apply Rat.cast_injective (α := ℝ)
    rw [cast_moment, cast_highNodes, cast_highWeights, hc.first, Rat.cast_ofNat]
  · apply Rat.cast_injective (α := ℝ)
    rw [cast_moment, cast_highNodes, cast_highWeights, hc.second]
    push_cast
    rfl
  · apply Rat.cast_injective (α := ℝ)
    rw [prescribed_heat, cast_highNodes, cast_highWeights, Rat.cast_zero]
    change FrozenPatchUnknownSupport.heat _ _ = _
    rw [FrozenPatchUnknownSupport.two_atom_heat hc]
    change FrozenPatchUnknownSupport.upperHeat - FrozenPatchUnknownSupport.nodeSum (t : ℝ) ^ 2 / 4 = _
    rw [FrozenPatchUnknownSupport.nodeSum_eq]
    unfold FrozenPatchUnknownSupport.upperHeat pairHeat upperHeat nodeSum
    push_cast
    rfl

private theorem low_fit : Witness lowerHeat lowNodes lowWeights := by
  constructor
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    norm_num [lowNodes, Matrix.cons_val]
  · intro i
    fin_cases i <;> norm_num [lowNodes]
  · intro i
    fin_cases i <;> norm_num [lowWeights]
  · norm_num [moment, Fin.sum_univ_two, lowNodes, lowWeights]
  · norm_num [moment, Fin.sum_univ_two, lowNodes, lowWeights]
  · norm_num [moment, Fin.sum_univ_two, lowNodes, lowWeights]
  · norm_num [heat_eq_moments, moment, Fin.sum_univ_two, lowNodes, lowWeights, lowerHeat]

/-- The high and lower-contact nodes interleave for parameters in `(1, 3/2)`. -/
def nodes (t : ℚ) : Fin 4 → ℚ := ![highNodes t 0, lowNodes 0, highNodes t 1, lowNodes 1]

private def mixWeights (t w : ℚ) : Fin 4 → ℚ :=
  ![w * highWeights t 0, (1 - w) * lowWeights 0, w * highWeights t 1, (1 - w) * lowWeights 1]

/-- Weights for the mixture of the two pairs at the requested heat. -/
def weights (h t : ℚ) : Fin 4 → ℚ := mixWeights t ((h - lowerHeat) / (pairHeat t - lowerHeat))

private theorem nodes_ordered {t : ℚ} (ht : 1 < t) : StrictMono (nodes t) := by
  have ht₀ : 0 < t := by linarith only [ht]
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · change (5 / 8 : ℚ) - t < 11 / 24
    linarith only [ht]
  · change (11 / 24 : ℚ) < 5 / 8 + 1 / (16 * t)
    linarith only [show (0 : ℚ) < 1 / (16 * t) by positivity]
  · change (5 / 8 : ℚ) + 1 / (16 * t) < 1
    have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 16)
      (show (16 : ℚ) ≤ 16 * t by linarith only [ht])
    linarith only [hinv]

private theorem moment_mix (t w : ℚ) (k : ℕ) :
    moment (nodes t) (mixWeights t w) k =
      w * moment (highNodes t) (highWeights t) k + (1 - w) * moment lowNodes lowWeights k := by
  simp [moment, Fin.sum_univ_four, Fin.sum_univ_two, nodes, mixWeights, Matrix.cons_val]
  ring

/-- An upper bracketing pair yields a positive four-atom witness by rational mixing. -/
theorem mix_correct {h t : ℚ} (ht : t ∈ Set.Ioo (1 : ℚ) (3 / 2))
    (hl : lowerHeat < h) (hh : h < pairHeat t) : Witness h (nodes t) (weights h t) := by
  let w := (h - lowerHeat) / (pairHeat t - lowerHeat)
  have hgap : 0 < pairHeat t - lowerHeat := sub_pos.mpr (hl.trans hh)
  have hw₀ : 0 < w := div_pos (sub_pos.mpr hl) hgap
  have hw₁ : w < 1 := (div_lt_one hgap).mpr (sub_lt_sub_right hh _)
  have hw : w * (pairHeat t - lowerHeat) = h - lowerHeat :=
    (eq_div_iff hgap.ne').mp rfl
  have ht₀ : 0 < t := by linarith only [ht.1]
  have ordered := nodes_ordered ht.1
  obtain ⟨hm, hf, hs, hheat⟩ := high_fit ht₀
  change Witness h (nodes t) (mixWeights t w)
  refine ⟨ordered, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have left : (-1 : ℚ) ≤ nodes t 0 := by
      change (-1 : ℚ) ≤ 5 / 8 - t
      linarith only [ht.2]
    exact ⟨left.trans (ordered.monotone (Fin.zero_le i)),
      ordered.monotone (Fin.le_last i)⟩
  · have hw₁' : 0 < 1 - w := sub_pos.mpr hw₁
    intro i
    fin_cases i
    · exact mul_pos hw₀ (show (0 : ℚ) < 8 / (16 * t ^ 2 + 1) by positivity)
    · exact mul_pos hw₁' (show (0 : ℚ) < 72 / 13 by norm_num)
    · exact mul_pos hw₀ (show (0 : ℚ) < 128 * t ^ 2 / (16 * t ^ 2 + 1) by positivity)
    · exact mul_pos hw₁' (show (0 : ℚ) < 32 / 13 by norm_num)
  · rw [moment_mix, hm, low_fit.mass]; ring
  · rw [moment_mix, hf, low_fit.first]; ring
  · rw [moment_mix, hs, low_fit.second]; ring
  · simp only [heat_eq_moments, moment_mix]
    have hhigh := heat_eq_moments (highNodes t) (highWeights t)
    have hlow := heat_eq_moments lowNodes lowWeights
    rw [hheat] at hhigh
    rw [low_fit.heat_eq] at hlow
    linear_combination hw - w * hhigh - (1 - w) * hlow

/-- Each depth satisfying the stated error bound gives an exact four-atom fit. -/
theorem bisection_correct {h : ℚ} {k : ℕ} (hl : lowerHeat < h)
    (hk : (289 / 1024 : ℚ) / 4 ^ k < upperHeat - h) :
    Witness h (nodes (bisectionParameter k)) (weights h (bisectionParameter k)) := by
  apply mix_correct (bisectionParameter_mem k) hl
  linarith only [bisection_error k, hk]

/-- Construct the four drives and weights using exact rational operations. -/
def produce (h : ℚ) : (Fin 4 → ℚ) × (Fin 4 → ℚ) :=
  let t := bisectionParameter (sufficientDepth h)
  (nodes t, weights h t)

theorem produce_correct {h : ℚ} (hl : lowerHeat < h) (hu : h < upperHeat) :
    Witness h (produce h).1 (produce h).2 :=
  bisection_correct hl (sufficientDepth_bound hu)

/-- Package the producer's drives and weights for the direct rational checker. -/
def produceAtoms (h : ℚ) : Fin 4 → FrozenPatchRationalHeatWitness.Atom :=
  let (e, g) := produce h
  fun i => ⟨e i, g i⟩

theorem produce_checked {h : ℚ} (hl : lowerHeat < h) (hu : h < upperHeat) :
    FrozenPatchRationalHeatWitness.check (produceAtoms h) h = true := by
  apply FrozenPatchRationalHeatWitness.check_iff.mpr
  have fit := produce_correct hl hu
  refine ⟨fit.ordered, ?_, fit.mass, fit.first, fit.second, ?_⟩
  · intro i
    exact ⟨(fit.support i).1, (fit.support i).2, fit.positive i⟩
  · change moment (produce h).1 (produce h).2 4 = 29 / 4 - 2 * h
    have eq := heat_eq_moments (produce h).1 (produce h).2
    rw [fit.heat_eq, fit.second] at eq
    linarith only [eq]

/-- Every rational target strictly between the two contacts has exactly four
strictly ordered rational drives in `[-1,1]` with positive rational weights. -/
theorem exists_four_atoms {h : ℚ} (hl : lowerHeat < h) (hu : h < upperHeat) :
    ∃ e g : Fin 4 → ℚ, Witness h e g :=
  ⟨(produce h).1, (produce h).2, produce_correct hl hu⟩

private theorem cast_lowerHeat : (lowerHeat : ℝ) = FrozenPatchUnknownSupport.lowerHeat := by
  simp [lowerHeat, FrozenPatchUnknownSupport.lowerHeat]

private theorem cast_upperHeat : (upperHeat : ℝ) = FrozenPatchUnknownSupport.upperHeat := by
  simp [upperHeat, FrozenPatchUnknownSupport.upperHeat]

private theorem Witness.real_fit {h : ℚ} {n : ℕ} {e g : Fin n → ℚ} (w : Witness h e g) :
    let er (i : Fin n) := (e i : ℝ)
    let gr (i : Fin n) := (g i : ℝ)
    Function.Injective er ∧ (∀ i, er i ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ i, 0 < gr i) ∧
      FrozenPatchUnknownSupport.MatchesCapture er gr ∧ FrozenPatchUnknownSupport.heat er gr = h := by
  dsimp only
  refine ⟨(Rat.cast_injective (α := ℝ)).comp w.ordered.injective, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨by exact_mod_cast (w.support i).1, by exact_mod_cast (w.support i).2⟩
  · intro i
    exact_mod_cast w.positive i
  · constructor
    · rw [← cast_moment, w.mass, Rat.cast_ofNat]
    · rw [← cast_moment, w.first, Rat.cast_ofNat]
    · rw [← cast_moment, w.second]
      push_cast
      rfl
  · simpa only [Rat.cast_zero, w.heat_eq] using (prescribed_heat e g 1 0).symm

/-- The open interval is the entire rational heat image with exactly four drives. -/
theorem exists_four_atoms_iff (h : ℚ) :
    (∃ e g : Fin 4 → ℚ, Witness h e g) ↔ h ∈ Set.Ioo lowerHeat upperHeat := by
  constructor
  · rintro ⟨e, g, w⟩
    obtain ⟨inj, hs, hg, hc, hh⟩ := w.real_fit
    obtain ⟨hl, hu⟩ := FrozenPatchUnknownSupport.heat_strict_bounds_of_more_than_two
      hc hs hg inj (by simp)
    rw [hh, ← cast_lowerHeat] at hl
    rw [hh, ← cast_upperHeat] at hu
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  · exact fun hh => exists_four_atoms hh.1 hh.2

/-- Allowing up to four drives includes the rational two-atom lower contact. -/
theorem exists_at_most_four_atoms_iff (h : ℚ) :
    (∃ n ≤ 4, ∃ e g : Fin n → ℚ, Witness h e g) ↔ h ∈ Set.Ico lowerHeat upperHeat := by
  constructor
  · rintro ⟨_, _, e, g, w⟩
    obtain ⟨_, hs, hg, hc, hh⟩ := w.real_fit
    have hl := (FrozenPatchUnknownSupport.heat_bounds hc hs (fun i => (hg i).le)).1
    have hu := FrozenPatchUnknownSupport.heat_lt_upper_of_rational_nodes hc hg (fun i => ⟨e i, rfl⟩)
    rw [hh, ← cast_lowerHeat] at hl
    rw [hh, ← cast_upperHeat] at hu
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  · intro hh
    rcases hh.1.eq_or_lt with he | hl
    · exact ⟨2, by decide, lowNodes, lowWeights, he ▸ low_fit⟩
    · obtain ⟨e, g, w⟩ := exists_four_atoms hl hh.2
      exact ⟨4, le_rfl, e, g, w⟩

end Max.FrozenPatchRationalFourAtoms

/-- info: 'Max.FrozenPatchRationalFourAtoms.bisection_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchRationalFourAtoms.bisection_error

/-- info: 'Max.FrozenPatchRationalFourAtoms.produce_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchRationalFourAtoms.produce_correct

/-- info: 'Max.FrozenPatchRationalFourAtoms.produce_checked' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchRationalFourAtoms.produce_checked

/-- info: 'Max.FrozenPatchRationalFourAtoms.exists_four_atoms_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchRationalFourAtoms.exists_four_atoms_iff

/-- info: 'Max.FrozenPatchRationalFourAtoms.exists_at_most_four_atoms_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchRationalFourAtoms.exists_at_most_four_atoms_iff
