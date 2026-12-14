import Navier.ObservationCertificates.AdaptiveVariance.Suffix
import Navier.ObservationCertificates.AdaptiveVariance.VarianceLift
import Navier.ObservationCertificates.AdaptiveVariance.WordCertificate
import Mathlib.Data.Sym.Card

/-! Store one mass product per unordered pair and omit one centered coordinate.
Unit total mass determines the omitted coordinate. The polynomial identity holds
for signed rows. Its probability-law specialization uses admitted finite path sublaws. -/

namespace Navier.ObservationCertificates.AdaptiveVariance

variable {I O : Type*} [Fintype I] [DecidableEq I]

abbrev CompactState (pivot : I) := (Sym2 I → ℚ) × ({i : I // i ≠ pivot} → ℚ) × ℚ

noncomputable section

open scoped Sym2

private def compressLift (pivot : I) : LiftState I →ₗ[ℚ] CompactState pivot :=
  let pairMass := LinearMap.fst ℚ (I × I → ℚ) ((I → ℚ) × ℚ)
  let centered := (LinearMap.fst ℚ (I → ℚ) ℚ).comp (LinearMap.snd ℚ _ _)
  (LinearMap.pi fun s : Sym2 I => (LinearMap.proj s.out).comp pairMass).prod
    ((LinearMap.pi fun i : {i : I // i ≠ pivot} => (LinearMap.proj i.val).comp centered).prod
      variancePolynomialOutput)

private def expandLift (pivot : I) : CompactState pivot →ₗ[ℚ] LiftState I :=
  let pairMass := LinearMap.fst ℚ (Sym2 I → ℚ) (({i : I // i ≠ pivot} → ℚ) × ℚ)
  let centered := (LinearMap.fst ℚ ({i : I // i ≠ pivot} → ℚ) ℚ).comp (LinearMap.snd ℚ _ _)
  let expandRow := LinearMap.pi fun i : I =>
    if h : i = pivot then -∑ j : {j : I // j ≠ pivot}, LinearMap.proj j
    else LinearMap.proj ⟨i, h⟩
  (LinearMap.pi fun ij : I × I => (LinearMap.proj s(ij.1, ij.2)).comp pairMass).prod
    ((expandRow.comp centered).prod ((LinearMap.snd ℚ _ ℚ).comp (LinearMap.snd ℚ _ _)))

private theorem expand_compress_lift (pivot : I) (z : MomentRows I) (hz : z.totalMass = 1) :
    expandLift pivot (compressLift pivot z.lift) = z.lift := by
  refine Prod.ext (funext fun ij => ?_) (Prod.ext (funext fun i => ?_) rfl)
  · have hout : s((s(ij.1, ij.2)).out.1, (s(ij.1, ij.2)).out.2) = s(ij.1, ij.2) :=
      Quot.out_eq _
    have h := Sym2.mk_eq_mk_iff.mp hout
    change z.mass ((s(ij.1, ij.2)).out.1) * z.mass ((s(ij.1, ij.2)).out.2) =
      z.mass ij.1 * z.mass ij.2
    rcases h with h | h
    · rw [h]
    · rw [h]
      exact mul_comm _ _
  · let c := fun j => z.first j - z.mean * z.mass j
    have hzero : ∑ j, c j = 0 := by
      simp only [c, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change z.mean - z.mean * z.totalMass = 0
      rw [hz, mul_one, sub_self]
    by_cases h : i = pivot
    · subst i
      have herase : (∑ j ∈ (Finset.univ : Finset I).erase pivot, c j) =
          ∑ j : {j : I // j ≠ pivot}, c j.val := by
        exact Finset.sum_subtype _ (by simp) c
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset I) c (Finset.mem_univ pivot)
      rw [herase, hzero] at hsplit
      have hcenter : -(∑ j : {j : I // j ≠ pivot}, c j.val) = c pivot := by
        exact neg_eq_of_add_eq_zero_left hsplit
      simpa [expandLift, compressLift, MomentRows.lift, Function.prod, c] using hcenter
    · simp [expandLift, compressLift, MomentRows.lift, Function.prod, h]

def MomentRows.compactLift (z : MomentRows I) (pivot : I) : CompactState pivot :=
  compressLift pivot z.lift

def compactOutput (pivot : I) : Module.Dual ℚ (CompactState pivot) :=
  (LinearMap.snd ℚ _ ℚ).comp (LinearMap.snd ℚ _ _)

variable [Fintype O]

def compactAdvance (pivot : I) (t : RoutedTable I O) : CompactState pivot →ₗ[ℚ] CompactState pivot :=
  (compressLift pivot).comp ((liftAdvance t).comp (expandLift pivot))

theorem compactAdvance_lift (pivot : I) (z : MomentRows I) (hz : z.totalMass = 1)
    {t : RoutedTable I O} (ht : t.Stochastic) :
    compactAdvance pivot t (z.compactLift pivot) = (z.step t).compactLift pivot := by
  simp only [compactAdvance, MomentRows.compactLift, LinearMap.comp_apply, expand_compress_lift pivot z hz,
    liftAdvance_lift z hz ht]

theorem finrank_compactState (pivot : I) :
    Module.finrank ℚ (CompactState pivot) = (Fintype.card I + 1).choose 2 + Fintype.card I := by
  have hpos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨pivot⟩
  have hcenter : Fintype.card {i : I // i ≠ pivot} + 1 = Fintype.card I := by
    rw [Fintype.card_subtype_compl (· = pivot), Fintype.card_subtype_eq]
    exact Nat.sub_add_cancel hpos
  simp only [CompactState, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_self, Sym2.card, hcenter]

variable {A : Type*} {table : A → RoutedTable I O}

/-- Word tests on arbitrary unit-mass algebraic rows evaluate their variance polynomial. -/
theorem wordTest_compactLift (pivot : I) (valid : ∀ a, (table a).Stochastic)
    (w : List A) (z : MomentRows I) (hz : z.totalMass = 1) :
    wordTest (fun a => compactAdvance pivot (table a)) (compactOutput pivot) w (z.compactLift pivot) =
      (z.replay (w.map table)).variancePolynomial := by
  induction w generalizing z with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons, MomentRows.replay_cons]
    change wordTest (fun a => compactAdvance pivot (table a)) (compactOutput pivot) w
      (compactAdvance pivot (table a) (z.compactLift pivot)) =
        ((z.step (table a)).replay (w.map table)).variancePolynomial
    rw [compactAdvance_lift pivot z hz (valid a)]
    exact ih _ ((z.step_totalMass (valid a)).trans hz)

/-- A compact certificate tests the terminal polynomial for arbitrary unit-mass signed rows. -/
theorem variancePolynomial_agrees_iff_compactCertificate (pivot : I) {n : ℕ} (valid : ∀ a, (table a).Stochastic)
    (cert : WordCertificate (fun a => compactAdvance pivot (table a)) (compactOutput pivot) n)
    (x y : MomentRows I) (hx : x.totalMass = 1) (hy : y.totalMass = 1) :
    (∀ w : List A, (x.replay (w.map table)).variancePolynomial = (y.replay (w.map table)).variancePolynomial) ↔
      ∀ i, (x.replay ((cert.words i).map table)).variancePolynomial =
        (y.replay ((cert.words i).map table)).variancePolynomial := by
  simpa only [wordTest_compactLift pivot valid _ x hx, wordTest_compactLift pivot valid _ y hy] using
    cert.agrees_iff (x.compactLift pivot) (y.compactLift pivot)

omit [Fintype I] [DecidableEq I] in
theorem RoutedTable.mappedWord_stochastic (valid : ∀ a, (table a).Stochastic) (w : List A) :
    ∀ t ∈ w.map table, t.Stochastic := by
  intro t ht
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
  exact valid a

/-- For two normalized path laws and a stochastic table library, the compact
certificate decides equality of genuine terminal variances on every word. -/
theorem variance_agrees_iff_compactCertificate (pivot : I) {n : ℕ} (valid : ∀ a, (table a).Stochastic)
    (cert : WordCertificate (fun a => compactAdvance pivot (table a)) (compactOutput pivot) n)
    {X Y : Type*} [Fintype X] [Fintype Y] (x : PathSublaw I X) (y : PathSublaw I Y)
    (hx : x.mass = 1) (hy : y.mass = 1) :
    (∀ w : List A, x.pathVariance (w.map table) (RoutedTable.mappedWord_stochastic valid w) hx =
      y.pathVariance (w.map table) (RoutedTable.mappedWord_stochastic valid w) hy) ↔
    ∀ i, x.pathVariance ((cert.words i).map table) (RoutedTable.mappedWord_stochastic valid _) hx =
      y.pathVariance ((cert.words i).map table) (RoutedTable.mappedWord_stochastic valid _) hy := by
  have xword (w : List A) := (x.replay_variance_eq_pathVariance _ (RoutedTable.mappedWord_stochastic valid w) hx).2
  have yword (w : List A) := (y.replay_variance_eq_pathVariance _ (RoutedTable.mappedWord_stochastic valid w) hy).2
  simpa only [xword, yword] using variancePolynomial_agrees_iff_compactCertificate pivot valid cert
    x.paths.moments y.paths.moments (x.moments_totalMass.trans hx) (y.moments_totalMass.trans hy)

end

end Navier.ObservationCertificates.AdaptiveVariance
