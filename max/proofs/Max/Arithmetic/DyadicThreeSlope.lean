import Max.Arithmetic.DyadicBlock
import Max.Arithmetic.DyadicBlockSplit
import Max.Arithmetic.DyadicJetBound
import Max.Arithmetic.DyadicTransport
import Max.Arithmetic.DyadicWitnessProfile

/-!. Three ordinate powers. The affine profile bounds the depth at slope
nine from above at every depth. This suffices to discard all deeper classes
in their projective range, even when the profile at nine is no longer exact. -/

namespace Max.Arithmetic.DyadicThreeSlope

open Matrix InterpolationJetRank DyadicEvaluation DyadicThresholdCertificates
open DyadicFrontier DyadicBlock DyadicExchange

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K V s : ℕ} {g U : ℤ}

def Bound (rows : ι → Row K 3) (g U : ℤ) (k : ℕ) : Prop :=
  ∀ x y z : ι → ℕ, (2 : ℤ) ^ k ∣
    (Matrix.of fun i j => entry g U (x j) (y j) (z j) (rows i)).det

def Universal (rows : ι → Row K 3) (V k : ℕ) : Prop :=
  ∀ A B C : ℕ, A ≡ 1 [MOD 8] → B ≡ 1 [MOD 8] → C ≡ 1 [MOD 2 ^ V] →
    ∀ x y z : ι → ℕ, (2 : ℤ) ^ k ∣ (Matrix.of fun i j =>
      DyadicTransport.entry A B C (x j) (y j) (z j) (rows i)).det

theorem reorder (rows : ι → Row K 3) (hr : Function.Bijective rows) (k : ℕ) :
    Bound rows g U k ↔
      ∀ x y z : Row K 3 → ℕ, (2 : ℤ) ^ k ∣ (DyadicBlockSplit.full g U x y z).det := by
  let e := Equiv.ofBijective rows hr
  constructor
  · intro h x y z
    rw [← det_submatrix_equiv_self e]
    exact h (x ∘ e) (y ∘ e) (z ∘ e)
  · intro h x y z
    have he := h (x ∘ e.symm) (y ∘ e.symm) (z ∘ e.symm)
    rw [← det_submatrix_equiv_self e] at he
    convert he using 2
    ext i j
    simp only [DyadicBlockSplit.full, submatrix_apply, of_apply, Function.comp_apply,
      Equiv.symm_apply_apply]
    rfl

/-- Sum the block thresholds and the cost of splitting by the y exponent. -/
def profile (K V s : ℕ) : ℕ :=
  DyadicBlockSplit.depth K fun n => constantDepth n V - gain n (V - s)

theorem profile_mono (K V : ℕ) : Monotone (profile K V) := by
  intro s t h
  unfold profile DyadicBlockSplit.depth
  apply Finset.sum_le_sum
  intro j _
  exact Nat.add_le_add_right (Nat.sub_le_sub_left
    (gain_mono _ (Nat.sub_le_sub_left h V)) _) _

theorem fixed_iff (hs : 2 ≤ s) (hl : V < 3 * s) (hg : Class V s g) (hu : depth (U - 1) = V)
    (rows : ι → Row K 3) (hr : Function.Bijective rows) (k : ℕ) :
    Bound rows g U k ↔ k ≤ profile K V s := by
  rw [reorder rows hr]
  apply DyadicBlockSplit.threshold
  intro n hn _ t
  have ht := DyadicBlock.threshold hn hs hl hg hu
  have le := (ht 0).mp (fun _ _ => by simp)
  rw [zero_add] at le
  exact (ht t).trans (Nat.le_sub_iff_add_le le).symm

private theorem generator (d : ℕ) : depth (perturbation d - 1) = ((d + 3 : ℕ) : ℕ∞) := by
  obtain ⟨a, ha⟩ := DyadicNormalization.generator_step d
  have eq := congrArg (fun t : ℕ => (t : ℤ)) ha
  push_cast at eq
  apply (DyadicExchange.depth_iff _ _).mpr
  exact ⟨_, ⟨(a : ℤ), rfl⟩, by unfold perturbation; linear_combination eq⟩

theorem generator_depth (hv : 3 ≤ V) : depth (perturbation (V - 3) - 1) = V := by
  rw [generator, Nat.sub_add_cancel hv]

private theorem generator_class (hv : 3 ≤ V) (d : Fin (V - 3 + 1)) :
    Class V (d.val + 3) (slope (V - 3) d) := by
  unfold Class slope
  split
  · rename_i hd
    rw [hd, if_pos (by omega)]
    exact ⟨le_rfl, .refl _⟩
  · rw [if_neg (by omega)]
    exact ⟨by omega, generator _⟩

private theorem nine_class (hv : 3 ≤ V) : Class V 3 9 := by
  refine ⟨hv, ?_⟩
  split
  · subst V
    decide
  · exact generator 0

theorem nine_iff (hv : 3 ≤ V) (hl : V ≤ 8) (rows : ι → Row K 3)
    (hr : Function.Bijective rows) (k : ℕ) :
    Bound rows 9 (perturbation (V - 3)) k ↔ k ≤ profile K V 3 :=
  fixed_iff (by decide) (by omega) (nine_class hv) (generator_depth hv) rows hr k

/-- An upper bound at every order for every exact perturbation. -/
theorem nine_upper (hv : 3 ≤ V) (hu : depth (U - 1) = V) (rows : ι → Row K 3)
    (hr : Function.Bijective rows) {k : ℕ} (h : Bound rows 9 U k) : k ≤ profile K V 3 := by
  rcases hv.eq_or_lt with rfl | hv
  · exact (fixed_iff (by decide) (by decide) (nine_class le_rfl) hu rows hr k).mp h
  apply DyadicBlockSplit.upper 9 U K _ _ k ((reorder rows hr k).mp h)
  intro n hn _ t ht
  exact Nat.le_sub_of_add_le (DyadicBlock.nine_upper hn hv hu ht)

private lemma specialize_generator {rows : ι → Row K 3} {k : ℕ}
    (hv : 3 ≤ V) (h : Universal rows V k) (d : ℕ) :
    Bound rows (perturbation d) (perturbation (V - 3)) k := by
  have ha : (9 : ℕ) ^ (2 ^ d) ≡ 1 [MOD 8] := by
    simpa using (show 9 ≡ 1 [MOD 8] by decide).pow (2 ^ d)
  intro x y z
  simpa [DyadicTransport.entry, entry, perturbation] using
    h _ 1 _ ha (by decide) (DyadicTransport.perturbation_mod hv) x y z

/-- Slope nine plus one class per positive index d with 3(d+3) ≤ V. -/
def sweepSize (V : ℕ) : ℕ := V / 3 - 3 + 1

/-- Discard all deeper classes in their projective range. Each determinant
still uses one common slope for all columns. -/
theorem sweep_iff (hv : 3 ≤ V) (rows : ι → Row K 3) (hr : Function.Bijective rows) (k : ℕ) :
    Universal rows V k ↔ ∀ d : Fin (sweepSize V),
      Bound rows (perturbation d.val) (perturbation (V - 3)) k := by
  refine ⟨fun h d => specialize_generator hv h d.val, ?_⟩
  intro h A B C ha hb hc
  apply DyadicTransport.transfer_at hv (le_max_left V k) (le_max_right V k) ha hb hc rows hr
  intro d
  by_cases hd : 3 * (d.val + 3) ≤ V
  · rw [slope, if_neg (by omega)]
    exact h ⟨d.val, by unfold sweepSize; omega⟩
  apply (fixed_iff (by omega) (by omega) (generator_class hv d)
    (generator_depth hv) rows hr k).mpr
  have le := nine_upper hv (generator_depth hv) rows hr (h ⟨0, Nat.zero_lt_succ _⟩)
  exact le.trans (profile_mono K V (by omega))

/-- At depths nine through eleven the exact profile can fail, but every
competing class is still covered by its own projective comparison. -/
theorem shallowest_iff_of_lt_twelve (hv : 3 ≤ V) (hl : V < 12) (rows : ι → Row K 3)
    (hr : Function.Bijective rows) (k : ℕ) :
    Universal rows V k ↔ Bound rows 9 (perturbation (V - 3)) k := by
  rw [sweep_iff hv rows hr, show sweepSize V = 1 by unfold sweepSize; omega]
  refine ⟨fun h => h 0, ?_⟩
  intro h d
  rw [Subsingleton.elim d 0]
  exact h

/-- Specialization to the range of the exact affine formula. -/
theorem shallowest_iff (hv : 3 ≤ V) (hl : V ≤ 8) (rows : ι → Row K 3)
    (hr : Function.Bijective rows) (k : ℕ) :
    Universal rows V k ↔ Bound rows 9 (perturbation (V - 3)) k :=
  shallowest_iff_of_lt_twelve hv (by omega) rows hr k

/-- The greatest common power of two is attained at the indicated
profile, even though the admissible perturbation depth is inclusive. -/
theorem universal_iff (hv : 3 ≤ V) (hl : V ≤ 8) (rows : ι → Row K 3)
    (hr : Function.Bijective rows) (k : ℕ) :
    Universal rows V k ↔ k ≤ profile K V 3 :=
  (shallowest_iff hv hl rows hr k).trans (nine_iff hv hl rows hr k)

/-- The affine prediction at order three, independently of its range of validity. -/
theorem three_profile (hv : 4 ≤ V) : profile 3 V 3 = 7 * V + 46 := by
  have hn : V - 3 ≠ 0 := by omega
  simp [profile, DyadicBlockSplit.depth, Fin.sum_univ_succ, constantDepth, gain, hn,
    show ¬Even 3 by decide, show Even 2 by decide, show ν 4 = 2 by decide +kernel,
    show factorialSum 1 = 0 by decide +kernel, show factorialSum 2 = 0 by decide +kernel,
    show factorialSum 3 = 1 by decide +kernel]
  omega

/-- Beyond depth eight the same eighteen columns violate the prediction
for every odd part of the perturbation, already at the shallowest slope. -/
theorem extrapolation_fails (hv : 9 ≤ V) (hu : depth (U - 1) = V) :
    ¬ Bound DyadicWitnessProfile.rows 9 U (profile 3 V 3) := by
  intro h
  let p := DyadicWitnessProfile.five
  have bad : (2 : ℤ) ^ profile 3 V 3 ∣
      (DyadicWitnessProfile.sample 9 U DyadicWitnessProfile.rows p).det :=
    h (fun j => (p j).1) (fun j => (p j).2.1) (fun j => (p j).2.2)
  rw [pow_dvd_iff_le_emultiplicity, ← depth_eq, DyadicWitnessProfile.five_profile (by omega) hu,
    ENat.coe_le_coe, three_profile (by omega)] at bad
  omega

/-- Exact range of the profile formula for all orders. The range of
single-slope sufficiency is strictly larger. -/
theorem profile_range (hv : 3 ≤ V) :
    (∀ K, Universal (K := K) id V (profile K V 3)) ↔ V ≤ 8 := by
  constructor
  · intro h
    by_contra! hn
    have ht := (reorder id Function.bijective_id _).mp (specialize_generator hv (h 3) 0)
    exact extrapolation_fails hn (generator_depth hv)
      ((reorder DyadicWitnessProfile.rows DyadicWitnessProfile.complete _).mpr ht)
  · intro hl K
    exact (universal_iff hv hl id Function.bijective_id _).mpr le_rfl

-- The first additional classes have slopes 81 at V = 12 and 6561 at V = 15.
#guard [3, 8, 9, 11, 12, 14, 15, 37].map sweepSize == [1, 1, 1, 1, 2, 2, 3, 10]

-- Full-generator replay, including the factorial correction at K = 3.
#guard [3, 4, 5, 6, 7, 8].map (fun V => [1, 2, 3, 4].map (fun n => profile n V 3)) ==
  [[10, 30, 66, 118], [10, 32, 74, 136], [10, 34, 81, 151], [10, 36, 88, 166],
    [10, 38, 95, 181], [10, 40, 102, 196]]

end Max.Arithmetic.DyadicThreeSlope
