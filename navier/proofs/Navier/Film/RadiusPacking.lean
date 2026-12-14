import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Dist

/-! Packing independent neighbours of a vertex in an inclusive planar radius graph. -/

open scoped ComplexConjugate Real

namespace Navier.SourceProofs.Film.RadiusPacking

private theorem squared_chord (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * ‖z‖ * ‖w‖ * Real.cos (z.arg - w.arg) := by
  have dot : (z * conj w).re = ‖z‖ * ‖w‖ * Real.cos (z.arg - w.arg) := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Real.cos_sub,
      ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_cos_arg w,
      ← Complex.norm_mul_sin_arg z, ← Complex.norm_mul_sin_arg w]
    ring
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, dot]
  ring

private theorem separated_angles {z w : ℂ} {q : ℝ}
    (hz : ‖z‖ ^ 2 ≤ q) (hw : ‖w‖ ^ 2 ≤ q) (hfar : q < ‖z - w‖ ^ 2) :
    π / 3 < |z.arg - w.arg| ∧ |z.arg - w.arg| < 5 * π / 3 := by
  have hcos : Real.cos (z.arg - w.arg) < 1 / 2 := by
    by_contra! hc
    have hprod := mul_nonneg (mul_nonneg (norm_nonneg z) (norm_nonneg w)) (sub_nonneg.mpr hc)
    rw [squared_chord] at hfar
    rcases le_total ‖z‖ ‖w‖ with h | h
    · nlinarith only [hfar, hw, hprod, mul_nonneg (norm_nonneg z) (sub_nonneg.mpr h)]
    · nlinarith only [hfar, hz, hprod, mul_nonneg (norm_nonneg w) (sub_nonneg.mpr h)]
  have hsmall {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ π / 3) : 1 / 2 ≤ Real.cos t := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi ht (by linarith [Real.pi_pos]) hu
  rw [← Real.cos_abs (z.arg - w.arg)] at hcos
  constructor
  · by_contra! h
    exact hcos.not_ge (hsmall (abs_nonneg _) h)
  · by_contra! h
    have hc := hsmall (sub_nonneg.mpr (Complex.abs_arg_sub_arg_lt z w).le)
      (show 2 * π - |z.arg - w.arg| ≤ π / 3 by linarith)
    rw [Real.cos_two_pi_sub] at hc
    exact hcos.not_ge hc

private theorem no_six (z : Fin 6 → ℂ) (q : ℝ) (inside : ∀ i, ‖z i‖ ^ 2 ≤ q)
    (separated : ∀ i j, i ≠ j → q < ‖z i - z j‖ ^ 2) : False := by
  let θ := fun i => (z i).arg
  let perm := Tuple.sort θ
  let φ := θ ∘ perm
  have sorted : Monotone φ := Tuple.monotone_sort θ
  have gap (i j : Fin 6) (hij : i < j) :
      π / 3 < φ j - φ i ∧ φ j - φ i < 5 * π / 3 := by
    have hne : perm j ≠ perm i := fun h => hij.ne (perm.injective h).symm
    have h := separated_angles (inside (perm j)) (inside (perm i)) (separated _ _ hne)
    change π / 3 < |φ j - φ i| ∧ |φ j - φ i| < 5 * π / 3 at h
    rwa [abs_of_nonneg (sub_nonneg.mpr (sorted hij.le))] at h
  linarith only [(gap 0 1 (by decide)).1, (gap 1 2 (by decide)).1, (gap 2 3 (by decide)).1,
    (gap 3 4 (by decide)).1, (gap 4 5 (by decide)).1, (gap 0 5 (by decide)).2]

/-- At most five labelled points in a closed planar disc can have all mutual
squared distances strictly greater than the squared radius. Coordinates may coincide.
The chord identity works at the disc centre, including when the radius is zero. -/
theorem card_le_five_sq {α : Type*} (s : Finset α) (point : α → ℂ) (center : ℂ) (q : ℝ)
    (inside : ∀ i ∈ s, ‖point i - center‖ ^ 2 ≤ q)
    (separated : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → q < ‖point i - point j‖ ^ 2) :
    s.card ≤ 5 := by
  by_contra! hc
  have hcard : Fintype.card (Fin 6) ≤ s.card := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset hcard
  have hmem (i : Fin 6) : f i ∈ s := hf ⟨i, rfl⟩
  apply no_six (fun i => point (f i) - center) q (fun i => inside (f i) (hmem i))
  intro i j hij
  simpa only [sub_sub_sub_cancel_right] using
    separated (f i) (hmem i) (f j) (hmem j) (fun h => hij (f.injective h))

/-- The closed-disc packing bound in Euclidean distance, for every nonnegative radius. -/
theorem card_le_five {α : Type*} (s : Finset α) (point : α → ℂ) (center : ℂ) {R : ℝ}
    (hR : 0 ≤ R) (inside : ∀ i ∈ s, dist (point i) center ≤ R)
    (separated : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R < dist (point i) (point j)) :
    s.card ≤ 5 := by
  apply card_le_five_sq s point center (R ^ 2)
  · intro i hi
    apply (sq_le_sq₀ (norm_nonneg _) hR).mpr
    simpa only [dist_eq_norm] using inside i hi
  · intro i hi j hj hne
    apply (sq_lt_sq₀ hR (norm_nonneg _)).mpr
    simpa only [dist_eq_norm] using separated i hi j hj hne

/-- At zero radius all the sites in the disc coincide, so at most one label survives
strict separation. -/
theorem card_le_one_at_zero {α : Type*} (s : Finset α) (point : α → ℂ) (center : ℂ)
    (inside : ∀ i ∈ s, dist (point i) center ≤ 0)
    (separated : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 < dist (point i) (point j)) :
    s.card ≤ 1 := by
  apply Finset.card_le_one_iff_subsingleton.mpr
  intro i hi j hj
  by_contra hne
  have h := separated i hi j hj hne
  rw [dist_le_zero.mp (inside i hi), dist_le_zero.mp (inside j hj), dist_self] at h
  exact lt_irrefl _ h

/-- The unsigned-coordinate squared distance used by the native contact test. -/
def natSquaredDistance (x y u v : ℕ) : ℕ :=
  Nat.dist x u * Nat.dist x u + Nat.dist y v * Nat.dist y v

private def natPoint (x y : ℕ) : ℂ := ⟨x, y⟩

private theorem axis_sq (x u : ℕ) : ((x : ℝ) - u) ^ 2 = (Nat.dist x u : ℝ) ^ 2 := by
  rcases le_total x u with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]

private theorem norm_sq_natPoint_sub (x y u v : ℕ) :
    ‖natPoint x y - natPoint u v‖ ^ 2 = (natSquaredDistance x y u v : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  change ((x : ℝ) - u) * (x - u) + ((y : ℝ) - v) * (y - v) = _
  simp only [natSquaredDistance, Nat.cast_add, Nat.cast_pow, ← sq, axis_sq]

/-- The packing bound directly on natural coordinates and an arbitrary natural squared
threshold. Different labels can denote the same pair of coordinates. -/
theorem card_le_five_nat {α : Type*} (s : Finset α) (x y : α → ℕ) (cx cy q : ℕ)
    (inside : ∀ i ∈ s, natSquaredDistance (x i) (y i) cx cy ≤ q)
    (separated : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → q < natSquaredDistance (x i) (y i) (x j) (y j)) :
    s.card ≤ 5 := by
  apply card_le_five_sq s (fun i => natPoint (x i) (y i)) (natPoint cx cy) (q : ℝ)
  · intro i hi
    rw [norm_sq_natPoint_sub]
    exact_mod_cast inside i hi
  · intro i hi j hj hne
    rw [norm_sq_natPoint_sub]
    exact_mod_cast separated i hi j hj hne

/-- Five labelled integer sites attain the bound in the closed radius-ten disc about `(10,10)`. -/
theorem five_sites_attain_bound :
    ∃ x y : Fin 5 → ℕ, (∀ i, natSquaredDistance (x i) (y i) 10 10 ≤ 100) ∧
      ∀ i j, i ≠ j → 100 < natSquaredDistance (x i) (y i) (x j) (y j) := by
  refine ⟨![10, 19, 16, 4, 1], ![20, 13, 2, 2, 13], ?_⟩
  decide

end Navier.SourceProofs.Film.RadiusPacking
