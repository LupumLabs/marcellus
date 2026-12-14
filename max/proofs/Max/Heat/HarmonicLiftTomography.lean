import Max.Heat.ConditionalOutageReceipt
import Max.Heat.HarmonicLiftSeparation
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Exterior lift probabilities determine a random ladder

Every atom has a two-edge probe. Each permitted attachment selects at most
one atom, so the maximum error over attachments equals the maximum error
over coordinates of the law.

A rational linear summary with k fields loses a signed direction on any
k+2 atoms. Its two signs give disjoint laws with the same summary. This
also limits approximate predictions and single-threshold decisions.
For n > 0, 2^n - 2 fields attain the sharp error 1 / 2^n by storing
differences of masses within the two halves indexed by the first bit.

The fields count exact rationals. Restricting each mass to a finite alphabet
allows one rational field, without any bound on its bit length.
-/

namespace Max.HarmonicLiftTomography

open Finset HarmonicLiftSeparation
open ConditionalOutageReceipt (Law)

set_option autoImplicit false

abbrev Word (n : ℕ) := Fin n → Bool

variable {n k : ℕ}

theorem card_word (n : ℕ) : Fintype.card (Word n) = 2^n := by
  simp [Word]

/-- The available observations before attaching the exterior are constant. -/
theorem common_observations (v w : Word n) (x y z : ℚ) (a b c : Bool) (d : ℤ) :
    current (List.ofFn v) x y z (harmonic (List.ofFn v) x y z) =
      current (List.ofFn w) x y z (harmonic (List.ofFn w) x y z) ∧
    heat (List.ofFn v) x y z (harmonic (List.ofFn v) x y z) =
      heat (List.ofFn w) x y z (harmonic (List.ofFn w) x y z) ∧
    ((∃ s, Balanced (List.ofFn v) (bit a) (bit b) (bit c) s ∧ OnGrid d (List.ofFn v) s) ↔
      ∃ s, Balanced (List.ofFn w) (bit a) (bit b) (bit c) s ∧ OnGrid d (List.ofFn w) s) := by
  have minimum (u : List Bool) :
      heat u x y z (harmonic u x y z) = reducedHeat u.length x y z :=
    (heat_minimum _ _ _ _ _).2.mpr ((balanced_iff _ _ _ _ _).mpr rfl)
  simp only [current_harmonic, minimum, List.length_ofFn, true_and]
  by_cases h : a = b ∧ b = c
  · obtain ⟨rfl, rfl⟩ := h
    exact iff_of_true (constant_grid _ _ _) (constant_grid _ _ _)
  · simp only [binary_grid_iff _ _ _ _ h, modulus, List.length_ofFn]

def Admissible (n : ℕ) (g h : ℤ) : Prop :=
  0 < g ∧ 0 < h ∧ 3 + 3 * (n : ℤ) + g + h = 2^(3 * n + 3)

open Classical in
noncomputable def readout (v : Word n → ℚ) (g h : ℤ) : ℚ :=
  ∑ w, if ExteriorLift (List.ofFn w) g h then v w else 0

noncomputable def probability (μ : Law (Word n)) (g h : ℤ) : ℚ := readout μ.mass g h

/-- The attachment for one word works simultaneously for every law. -/
theorem probe (w : Word n) :
    ∃ g h, Admissible n g h ∧ ∀ μ : Law (Word n), probability μ g h = μ.mass w := by
  obtain ⟨g, h, hg, hh, total, select⟩ := exterior_selects (List.ofFn w)
  rw [List.length_ofFn] at total
  refine ⟨g, h, ⟨hg, hh, total⟩, fun μ => ?_⟩
  have test (v : Word n) : ExteriorLift (List.ofFn v) g h ↔ v = w :=
    (select _ (by simp)).trans List.ofFn_injective.eq_iff
  simp [probability, readout, test]

theorem probability_eq_iff (μ ν : Law (Word n)) :
    (∀ g h, Admissible n g h → probability μ g h = probability ν g h) ↔ μ = ν := by
  refine ⟨fun same => Law.ext (funext fun w => ?_), by rintro rfl _ _ _; rfl⟩
  obtain ⟨g, h, ok, read⟩ := probe w
  rw [← read μ, ← read ν, same g h ok]

section Collision

variable {A : Type*} [Fintype A]

private def total : (A → ℚ) →ₗ[ℚ] ℚ where
  toFun v := ∑ i, v i
  map_add' _ _ := sum_add_distrib
  map_smul' c v := by simp [mul_sum]

/-- Constrain the total and every coordinate outside the chosen set. -/
private theorem local_kernel (L : (A → ℚ) →ₗ[ℚ] (Fin k → ℚ)) (s : Finset A)
    (large : k + 1 < s.card) :
    ∃ v : A → ℚ, v ≠ 0 ∧ L v = 0 ∧ ∑ i, v i = 0 ∧ ∀ i ∉ s, v i = 0 := by
  classical
  let outside := LinearMap.funLeft ℚ ℚ (fun i : {i // i ∉ s} => i.val)
  let D := (L.prod total).prod outside
  have fail : ¬ Function.Injective D := by
    intro inj
    have h := LinearMap.finrank_le_finrank_of_injective inj
    have card : Fintype.card {i // i ∉ s} = Fintype.card A - s.card := by
      rw [Fintype.card_subtype_compl (fun i => i ∈ s), Fintype.card_coe]
    rw [Module.finrank_pi, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_pi, Module.finrank_self, Module.finrank_pi, Fintype.card_fin, card] at h
    have := s.card_le_univ
    omega
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at fail
  push Not at fail
  obtain ⟨v, zero, ne⟩ := fail
  change ((L v, ∑ i, v i), outside v) = ((0, 0), 0) at zero
  obtain ⟨hl, ho⟩ := Prod.mk.inj zero
  obtain ⟨hl, ht⟩ := Prod.mk.inj hl
  exact ⟨v, ne, hl, ht, fun i hi => congrFun ho ⟨i, hi⟩⟩

private def normalize (p : A → ℚ) (hp : ∀ i, 0 ≤ p i) (t : ℚ)
    (ht : 0 < t) (sum : ∑ i, p i = t) : Law A where
  mass := t⁻¹ • p
  nonneg i := mul_nonneg (inv_nonneg.mpr ht.le) (hp i)
  normalized := by simp [← mul_sum, sum, ht.ne']

/-- Even on a prescribed set of atoms the ambiguity can be total. -/
theorem disjoint_collision (L : (A → ℚ) →ₗ[ℚ] (Fin k → ℚ)) (s : Finset A)
    (large : k + 1 < s.card) :
    ∃ μ ν : Law A, L μ.mass = L ν.mass ∧
      (∀ i ∉ s, μ.mass i = 0 ∧ ν.mass i = 0) ∧ ∀ i, μ.mass i = 0 ∨ ν.mass i = 0 := by
  obtain ⟨v, ne, zero, sum, support⟩ := local_kernel L s large
  let p := fun i => (v i)⁺
  let q := fun i => (v i)⁻
  have diff : p - q = v := funext fun i => posPart_sub_negPart (v i)
  have eq : ∑ i, p i = ∑ i, q i := by
    rw [← sub_eq_zero, ← sum_sub_distrib]
    change ∑ i, (p - q) i = 0
    rw [diff, sum]
  have pos : 0 < ∑ i, p i := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => posPart_nonneg (v i)) ?_
    intro hz
    have hp := (sum_eq_zero_iff_of_nonneg (fun i _ => posPart_nonneg (v i))).mp hz.symm
    have hq := (sum_eq_zero_iff_of_nonneg (fun i _ => negPart_nonneg (v i))).mp
      (eq.symm.trans hz.symm)
    apply ne
    funext i
    exact le_antisymm (posPart_eq_zero.mp (hp i (mem_univ _)))
      (negPart_eq_zero.mp (hq i (mem_univ _)))
  refine ⟨normalize p (fun i => posPart_nonneg _) _ pos rfl,
    normalize q (fun i => negPart_nonneg _) _ pos eq.symm, ?_, ?_, ?_⟩
  · have same : L p = L q := by rw [← sub_eq_zero, ← map_sub, diff, zero]
    simp only [normalize, map_smul, same]
  · intro i hi
    simp [normalize, p, q, support i hi]
  · intro i
    rcases le_total (v i) 0 with h | h
    · left
      simp [normalize, p, posPart_eq_zero.mpr h]
    · right
      simp [normalize, q, negPart_eq_zero.mpr h]

private theorem large_atom (μ : Law A) (s : Finset A) (support : ∀ i ∉ s, μ.mass i = 0)
    {m : ℕ} (small : s.card ≤ m) : ∃ i ∈ s, 1 ≤ (m : ℚ) * μ.mass i := by
  have sum : ∑ i ∈ s, μ.mass i = 1 :=
    (sum_subset (subset_univ _) (fun i _ hi => support i hi)).trans μ.normalized
  have hs : s.Nonempty := by
    by_contra! h
    simp [h] at sum
  obtain ⟨i, hi, hmax⟩ := exists_max_image s μ.mass hs
  refine ⟨i, hi, ?_⟩
  have bound := sum_le_card_nsmul s μ.mass (μ.mass i) hmax
  rw [sum, nsmul_eq_mul] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) (μ.nonneg i))

/-- At least one law occupies at most half the atoms, rounding down. -/
theorem collision_gap (L : (A → ℚ) →ₗ[ℚ] (Fin k → ℚ)) (s : Finset A)
    (large : k + 1 < s.card) :
    ∃ μ ν : Law A, L μ.mass = L ν.mass ∧
      ∃ i ∈ s, ν.mass i = 0 ∧ 1 ≤ (↑(s.card / 2) : ℚ) * μ.mass i := by
  obtain ⟨μ, ν, same, outside, disjoint⟩ := disjoint_collision L s large
  have part := card_filter_add_card_filter_not (s := s) (fun i => μ.mass i = 0)
  by_cases small : (s.filter fun i => μ.mass i = 0).card ≤ s.card / 2
  · have support (i : A) (hi : i ∉ s.filter fun j => μ.mass j = 0) : ν.mass i = 0 := by
      by_cases h : i ∈ s
      · exact (disjoint i).resolve_left fun eq => hi (mem_filter.mpr ⟨h, eq⟩)
      · exact (outside i h).2
    obtain ⟨i, hi, gap⟩ := large_atom ν _ support small
    exact ⟨ν, μ, same.symm, i, (mem_filter.mp hi).1, (mem_filter.mp hi).2, gap⟩
  · have support (i : A) (hi : i ∉ s.filter fun j => ¬ μ.mass j = 0) : μ.mass i = 0 := by
      by_cases h : i ∈ s
      · exact by_contra fun ne => hi (mem_filter.mpr ⟨h, ne⟩)
      · exact (outside i h).1
    obtain ⟨i, hi, gap⟩ := large_atom μ _ support (m := s.card / 2) (by omega)
    exact ⟨μ, ν, same, i, (mem_filter.mp hi).1,
      (disjoint i).resolve_left (mem_filter.mp hi).2, gap⟩

end Collision

/-- On the same attachment one law gives zero and the other at least 1 / (⌊k/2⌋ + 1). -/
theorem exterior_gap (L : (Word n → ℚ) →ₗ[ℚ] (Fin k → ℚ)) (small : k < 2^n - 1) :
    ∃ (μ ν : Law (Word n)) (g h : ℤ), Admissible n g h ∧ L μ.mass = L ν.mass ∧
      probability ν g h = 0 ∧ 1 ≤ (↑(k / 2 + 1) : ℚ) * probability μ g h := by
  have size : k + 2 ≤ (univ : Finset (Word n)).card := by
    rw [card_univ, card_word]
    omega
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq size
  obtain ⟨μ, ν, same, w, _, zero, gap⟩ := collision_gap L s (by omega)
  obtain ⟨g, h, ok, read⟩ := probe w
  refine ⟨μ, ν, g, h, ok, same, (read ν).trans zero, ?_⟩
  rw [read μ, show k / 2 + 1 = s.card / 2 by omega]
  exact gap

/-- Uniform additive error is at least 1 / (2 * (⌊k/2⌋ + 1)) below full rank. -/
theorem error_lower_bound (L : (Word n → ℚ) →ₗ[ℚ] (Fin k → ℚ)) (small : k < 2^n - 1)
    (decode : (Fin k → ℚ) → ℤ → ℤ → ℚ) (ε : ℚ)
    (accurate : ∀ (μ : Law (Word n)) g h, Admissible n g h →
      |decode (L μ.mass) g h - probability μ g h| ≤ ε) :
    1 ≤ (↑(k / 2 + 1) : ℚ) * (2 * ε) := by
  obtain ⟨μ, ν, g, h, ok, same, zero, gap⟩ := exterior_gap L small
  have hμ := (abs_sub_le_iff.mp (accurate μ g h ok)).2
  have hν := (abs_sub_le_iff.mp (accurate ν g h ok)).1
  rw [same] at hμ
  exact gap.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

/-- No regularity or linearity condition on the decoder. -/
theorem field_lower_bound (L : (Word n → ℚ) →ₗ[ℚ] (Fin k → ℚ))
    (decode : (Fin k → ℚ) → ℤ → ℤ → ℚ)
    (correct : ∀ (μ : Law (Word n)) g h, Admissible n g h →
      decode (L μ.mass) g h = probability μ g h) :
    2^n - 1 ≤ k := by
  by_contra! small
  have bound := error_lower_bound L small decode 0
    (fun μ g h ok => by simp [correct μ g h ok])
  norm_num at bound

private theorem card_other (a : Word n) :
    Fintype.card {w : Word n // w ≠ a} = 2^n - 1 := by
  rw [Fintype.card_subtype_compl (fun w => w = a), card_word, Fintype.card_subtype_eq]

/-- Omit any one atom and recover it from normalization. Works also at n = 0. -/
theorem field_upper_bound (a : Word n) :
    ∃ (L : (Word n → ℚ) →ₗ[ℚ] (Fin (2^n - 1) → ℚ))
      (decode : (Fin (2^n - 1) → ℚ) → ℤ → ℤ → ℚ),
      ∀ (μ : Law (Word n)) g h, decode (L μ.mass) g h = probability μ g h := by
  let e := Fintype.equivFinOfCardEq (card_other a)
  let L := LinearMap.funLeft ℚ ℚ (fun j => (e.symm j).val)
  let restore (x : Fin (2^n - 1) → ℚ) (w : Word n) :=
    if hw : w = a then 1 - ∑ i, x (e i) else x (e ⟨w, hw⟩)
  refine ⟨L, fun x => readout (restore x), fun μ g h => ?_⟩
  have recover : restore (L μ.mass) = μ.mass := by
    funext w
    by_cases hw : w = a
    · subst w
      have sum := μ.normalized
      rw [Fintype.sum_eq_add_sum_subtype_ne _ a] at sum
      simp [restore, L]
      linarith
    · simp [restore, hw, L]
  exact congrArg (fun v => readout v g h) recover

/-- On a finite mass alphabet one unrestricted rational field suffices.
The functional may depend on the alphabet, but never on the drawn law. -/
theorem finite_alphabet (n : ℕ) (S : Finset ℚ) :
    ∃ (L : (Word n → ℚ) →ₗ[ℚ] ℚ) (decode : ℚ → ℤ → ℤ → ℚ),
      ∀ μ : Law (Word n), (∀ w, μ.mass w ∈ S) →
        ∀ g h, decode (L μ.mass) g h = probability μ g h := by
  classical
  let X := Word n → ↥S
  let v : X → Word n → ℚ := fun x w => x w
  let I := {p : X × X // p.1 ≠ p.2}
  let diff : I → Word n → ℚ := fun p => v p.val.1 - v p.val.2
  have ne (p : I) : diff p ≠ 0 := by
    intro zero
    have eq := sub_eq_zero.mp (show v p.val.1 - v p.val.2 = 0 from zero)
    exact p.property (funext fun w => Subtype.ext (congrFun eq w))
  obtain ⟨L, sep⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) diff ne
  have inj : Function.Injective (fun x => L (v x)) := by
    intro x y same
    by_contra h
    apply sep ⟨(x, y), h⟩
    change L (v x - v y) = 0
    exact (map_sub _ _ _).trans (sub_eq_zero.mpr same)
  refine ⟨L, Function.extend (fun x => L (v x)) (fun x => readout (v x)) 0, ?_⟩
  intro μ hμ g h
  let x : X := fun w => ⟨μ.mass w, hμ w⟩
  exact congrFun (congrFun (inj.extend_apply (fun y => readout (v y)) 0 x) g) h

/-- Even for strictly positive laws, one fixed comparison per attachment
requires as many linear fields as exact probability prediction. -/
theorem threshold_lower_bound (L : (Word n → ℚ) →ₗ[ℚ] (Fin k → ℚ))
    (t : ℚ) (lo : 0 < t) (hi : t < 1) (accept : (Fin k → ℚ) → ℤ → ℤ → Prop)
    (correct : ∀ μ : Law (Word n), (∀ w, 0 < μ.mass w) →
      ∀ g h, Admissible n g h → (accept (L μ.mass) g h ↔ t < probability μ g h)) :
    2^n - 1 ≤ k := by
  by_contra! small
  obtain ⟨μ, ν, same, w, _, zero, gap⟩ := collision_gap L univ
    (by rw [card_univ, card_word]; omega)
  have pos : 0 < μ.mass w := by
    refine lt_of_le_of_ne (μ.nonneg w) ?_
    intro eq
    rw [← eq, mul_zero] at gap
    norm_num at gap
  obtain ⟨g, h, ok, read⟩ := probe w
  -- Add a common background that puts the second law exactly at the threshold.
  let m : ℚ := ↑(2^n - 1 : ℕ)
  let c := (1 - t) / (m + 1)
  have den : 0 < m + 1 := by unfold m; positivity
  have cp : 0 < c := div_pos (sub_pos.mpr hi) den
  let b := fun i : Word n => if i = w then t else c
  have bp (i : Word n) : 0 < b i := by unfold b; split <;> assumption
  have sum : ∑ i, b i = t + m * c := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w]
    have other (i : {i // i ≠ w}) : b i = c := if_neg i.property
    rw [show b w = t from if_pos rfl]
    simp only [other, sum_const, card_univ, card_other, nsmul_eq_mul, m]
  let shift (ρ : Law (Word n)) : Law (Word n) :=
    { mass := c • ρ.mass + b
      nonneg := fun i => add_nonneg (mul_nonneg cp.le (ρ.nonneg i)) (bp i).le
      normalized := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
          ρ.normalized, sum]
        have eq : c * (m + 1) = 1 - t := (eq_div_iff den.ne').mp rfl
        linarith }
  have full (ρ : Law (Word n)) (i : Word n) : 0 < (shift ρ).mass i :=
    add_pos_of_nonneg_of_pos (mul_nonneg cp.le (ρ.nonneg i)) (bp i)
  have e : L (shift μ).mass = L (shift ν).mass := by
    simp only [shift, map_add, map_smul, same]
  have yes := (correct (shift μ) (full μ) g h ok).mpr (by
    rw [read]
    simpa [shift, b] using mul_pos cp pos)
  rw [e, correct (shift ν) (full ν) g h ok, read] at yes
  simp [shift, b, zero] at yes

/-! ## Exact minimax error with one fewer field -/

/-- A permitted attachment can hit at most one atom. -/
theorem exterior_unique {g h : ℤ} (ok : Admissible n g h) {v w : Word n}
    (hv : ExteriorLift (List.ofFn v) g h) (hw : ExteriorLift (List.ofFn w) g h) : v = w := by
  let e := 3 * n + 3
  have test (u : Word n) : ExteriorLift (List.ofFn u) g h ↔
      (5 : ℤ)^n ∣ 2^e + code (List.ofFn u) * (3 + g) := by
    rw [exterior_iff _ _ _ e (by rw [List.length_ofFn]; exact ok.2.2),
      modulus, List.length_ofFn]
  rw [test] at hv hw
  have unit : IsCoprime ((5 : ℤ)^n) (3 + g) := by
    have hc : IsCoprime ((5 : ℤ)^n) (2^e) :=
      (show IsCoprime (5 : ℤ) 2 from Int.isCoprime_iff_gcd_eq_one.mpr (by decide)).pow
    obtain ⟨r, hr⟩ := hv
    exact (hc.add_mul_left_right (-r)).of_isCoprime_of_dvd_right
      ⟨-code (List.ofFn v), by linarith⟩
  apply List.ofFn_injective
  rw [← code_separates (by simp : (List.ofFn v).length = (List.ofFn w).length),
    modulus, List.length_ofFn]
  apply unit.dvd_of_dvd_mul_right
  rw [sub_mul]
  simpa only [add_sub_add_left_eq_sub] using dvd_sub hv hw

private theorem readout_accurate {g h : ℤ} (ok : Admissible n g h)
    (v : Word n → ℚ) (μ : Law (Word n)) {ε : ℚ} (pos : 0 ≤ ε)
    (close : ∀ w, |v w - μ.mass w| ≤ ε) :
    |readout v g h - probability μ g h| ≤ ε := by
  by_cases any : ∃ w : Word n, ExteriorLift (List.ofFn w) g h
  · obtain ⟨w, hw⟩ := any
    have test (u : Word n) : ExteriorLift (List.ofFn u) g h ↔ u = w :=
      ⟨fun hu => exterior_unique ok hu hw, by rintro rfl; exact hw⟩
    simpa [probability, readout, test] using close w
  · push Not at any
    simpa [probability, readout, any] using pos

/-- Worst-case error over the permitted exteriors is exactly coordinate error. -/
theorem probability_error_iff (μ ν : Law (Word n)) (ε : ℚ) :
    (∀ g h, Admissible n g h → |probability μ g h - probability ν g h| ≤ ε) ↔
      ∀ w, |μ.mass w - ν.mass w| ≤ ε := by
  constructor
  · intro good w
    obtain ⟨g, h, ok, read⟩ := probe w
    rw [← read μ, ← read ν]
    exact good g h ok
  · intro close g h ok
    have pos := (abs_nonneg _).trans (close (fun _ => false))
    exact readout_accurate ok μ.mass ν pos close

private def join (n : ℕ) : Bool × Word n ≃ Word (n + 1) :=
  Fin.consEquiv (fun _ => Bool)

private def anchor (n : ℕ) : Word n := fun _ => false

private abbrev Index (n : ℕ) := Bool × {u : Word n // u ≠ anchor n}

private theorem card_index (n : ℕ) : Fintype.card (Index n) = 2^(n + 1) - 2 := by
  rw [Fintype.card_prod, Fintype.card_bool, card_other, pow_succ]
  omega

/-- Keep differences from a reference word within each half. -/
private def contrasts (n : ℕ) : (Word (n + 1) → ℚ) →ₗ[ℚ] (Index n → ℚ) :=
  LinearMap.funLeft ℚ ℚ (fun i : Index n => join n (i.1, i.2.val)) -
    LinearMap.funLeft ℚ ℚ (fun i : Index n => join n (i.1, anchor n))

private def difference (x : Index n → ℚ) (b : Bool) (u : Word n) : ℚ :=
  if h : u = anchor n then 0 else x (b, ⟨u, h⟩)

private theorem difference_eq (μ : Law (Word (n + 1))) (b : Bool) (u : Word n) :
    difference (contrasts n μ.mass) b u =
      μ.mass (join n (b, u)) - μ.mass (join n (b, anchor n)) := by
  by_cases h : u = anchor n
  · simp [difference, h]
  · rw [difference, dif_neg h]
    rfl

/-- Subtract the minimum in each half. The remaining mass is split uniformly. -/
private def residual (x : Index n → ℚ) (w : Word (n + 1)) : ℚ :=
  let p := (join n).symm w
  difference x p.1 p.2 - univ.inf' univ_nonempty (difference x p.1)

private theorem residual_nonneg (x : Index n → ℚ) (w : Word (n + 1)) : 0 ≤ residual x w :=
  sub_nonneg.mpr (inf'_le _ (mem_univ _))

private def estimate (x : Index n → ℚ) (w : Word (n + 1)) : ℚ :=
  residual x w + (1 - ∑ v, residual x v) / 2^(n + 1)

private theorem estimate_normalized (x : Index n → ℚ) : ∑ w, estimate x w = 1 := by
  simp only [estimate, sum_add_distrib, sum_const, card_univ, card_word, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_div_cancel₀ _ (by positivity), add_sub_cancel]

private theorem estimate_bounds (μ : Law (Word (n + 1))) (w : Word (n + 1)) :
    0 ≤ estimate (contrasts n μ.mass) w ∧
    |estimate (contrasts n μ.mass) w - μ.mass w| ≤ 1 / 2^(n + 1) := by
  let x := contrasts n μ.mass
  let m (b : Bool) :=
    univ.inf' univ_nonempty (difference x b) + μ.mass (join n (b, anchor n))
  have pos (b : Bool) : 0 ≤ m b := by
    obtain ⟨u, _, hu⟩ := exists_mem_eq_inf' univ_nonempty (difference x b)
    unfold m
    rw [hu, show x = contrasts n μ.mass from rfl, difference_eq, sub_add_cancel]
    exact μ.nonneg _
  have res (v : Word (n + 1)) :
      residual x v = μ.mass v - m ((join n).symm v).1 := by
    unfold residual m
    dsimp only
    rw [show x = contrasts n μ.mass from rfl, difference_eq, Prod.mk.eta, Equiv.apply_symm_apply]
    ring
  have missing : 1 - ∑ v, residual x v = 2^n * (m true + m false) := by
    simp_rw [res]
    rw [sum_sub_distrib, μ.normalized, sub_sub_cancel, ← (join n).sum_comp
      (fun v => m ((join n).symm v).1), Fintype.sum_prod_type, Fintype.sum_bool]
    simp [mul_add]
  have total : 2^n * (m true + m false) ≤ 1 := by
    rw [← missing]
    exact sub_le_self _ (sum_nonneg fun v _ => residual_nonneg x v)
  have half : (1 - ∑ v, residual x v) / 2^(n + 1) = (m true + m false) / 2 := by
    rw [missing, pow_succ]
    field_simp
  change 0 ≤ estimate x w ∧ |estimate x w - μ.mass w| ≤ _
  unfold estimate
  rw [half]
  refine ⟨add_nonneg (residual_nonneg _ _) (by linarith [pos true, pos false]), ?_⟩
  have budget : (m true + m false) / 2 ≤ 1 / 2^(n + 1) := by
    rw [le_div_iff₀ (by positivity), pow_succ]
    linarith
  rw [res, abs_le]
  cases ((join n).symm w).1 <;> constructor <;> linarith [pos true, pos false]

/-- The estimate is itself a law. Use a point mass off the attainable range. -/
private def reconstruct (x : Index n → ℚ) : Law (Word (n + 1)) :=
  if h : ∀ w, 0 ≤ estimate x w then ⟨estimate x, h, estimate_normalized x⟩
  else Law.point (anchor _)

/-- The same decoded law approximates every query at once. -/
theorem approximate_law (n : ℕ) (hn : 0 < n) :
    ∃ (L : (Word n → ℚ) →ₗ[ℚ] (Fin (2^n - 2) → ℚ))
      (recover : (Fin (2^n - 2) → ℚ) → Law (Word n)),
      ∀ (μ : Law (Word n)) g h, Admissible n g h →
        |probability (recover (L μ.mass)) g h - probability μ g h| ≤ 1 / 2^n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let e := Fintype.equivFinOfCardEq (card_index n)
  let L := (LinearMap.funLeft ℚ ℚ e.symm).comp (contrasts n)
  refine ⟨L, fun y => reconstruct (fun i => y (e i)), ?_⟩
  intro μ g h ok
  refine (probability_error_iff _ μ _).mpr ?_ g h ok
  intro w
  have eq : (fun i => L μ.mass (e i)) = contrasts n μ.mass := by
    funext i
    simp [L]
  have pos (v : Word (n + 1)) : 0 ≤ estimate (contrasts n μ.mass) v :=
    (estimate_bounds μ v).1
  simp only [eq, reconstruct, dif_pos pos]
  exact (estimate_bounds μ w).2

/-- At 2^n - 2 fields the optimal uniform absolute error is exactly 2^(-n). -/
theorem minimax_error_iff (n : ℕ) (hn : 0 < n) (ε : ℚ) :
    (∃ (L : (Word n → ℚ) →ₗ[ℚ] (Fin (2^n - 2) → ℚ))
      (decode : (Fin (2^n - 2) → ℚ) → ℤ → ℤ → ℚ),
      ∀ (μ : Law (Word n)) g h, Admissible n g h →
        |decode (L μ.mass) g h - probability μ g h| ≤ ε) ↔ 1 / 2^n ≤ ε := by
  constructor
  · rintro ⟨L, decode, accurate⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have pos := Nat.two_pow_pos n
    have small : 2^(n + 1) - 2 < 2^(n + 1) - 1 := by rw [pow_succ]; omega
    have bound := error_lower_bound L small decode ε accurate
    rw [show (2^(n + 1) - 2) / 2 + 1 = 2^n by rw [pow_succ]; omega,
      Nat.cast_pow, Nat.cast_ofNat] at bound
    rw [div_le_iff₀ (by positivity), pow_succ]
    linarith
  · intro enough
    obtain ⟨L, recover, good⟩ := approximate_law n hn
    exact ⟨L, fun x => probability (recover x), fun μ g h ok => (good μ g h ok).trans enough⟩

end Max.HarmonicLiftTomography
