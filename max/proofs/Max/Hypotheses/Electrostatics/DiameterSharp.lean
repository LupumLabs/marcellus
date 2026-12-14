import Max.Hypotheses.Electrostatics.DiameterCount
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-! # Prescribing all exceptional points on a diameter

Take n+1 distinct latitudes on the unit sphere. Opposite charges on
the two ends of a horizontal chord leave only one scalar condition
per prescribed axial point. The interpolation minors ensure that a
nonzero solution of n such conditions uses every pair.
-/

namespace Max.Hypotheses.Electrostatics.Diameter

open Set EuclideanGeometry

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

/-- Every maximal minor is nonsingular, so a kernel vector uses every column. -/
theorem prescribe {R b : ℝ} (h : Fin (n+1) → ℝ) (inj : Function.Injective h)
    (bound : ∀ i, |h i| ≤ R) (hb : b < 0)
    (z : Fin n → ℝ) (inc : StrictMono z) (inside : ∀ j, z j ∈ Ioo (-R) R) :
    ∃ w : Fin (n+1) → ℝ, (∀ i, w i ≠ 0) ∧
      ∀ j, ∑ i, w i * quad R (h i) (z j) ^ b = 0 := by
  let A : (Fin (n+1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := {
    toFun w j := ∑ i, w i * quad R (h i) (z j) ^ b
    map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [Finset.mul_sum, mul_assoc] }
  obtain ⟨w, hw, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A) (by simp))
  have eq (j) : ∑ i, w i * quad R (h i) (z j) ^ b = 0 :=
    congrFun (LinearMap.mem_ker.mp hw) j
  refine ⟨w, ?_, eq⟩
  intro a ha
  let s := Finset.univ.erase a
  have size : (s.image h).card = n := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_erase_of_mem (Finset.mem_univ a)]
    simp
  have hs (u) (hu : u ∈ s.image h) : |u| ≤ R := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact bound i
  let v := w ∘ Function.invFun h
  have zeros (j) : ∑ u ∈ s.image h, v u * quad R u (z j) ^ b = 0 := by
    rw [Finset.sum_image inj.injOn]
    simp only [v, Function.comp_apply, Function.leftInverse_invFun inj _]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ a), eq, ha, zero_mul, sub_zero]
  have vanish := interpolate _ hs hb v size z inc (fun j => Ioo_subset_Icc_self (inside j))
    (fun j u hu => quad_pos (hs u hu) (inside j)) zeros
  apply ne
  funext i
  by_cases hi : i = a
  · exact hi ▸ ha
  have mem : i ∈ s := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
  simpa only [v, Function.comp_apply, Function.leftInverse_invFun inj i, Pi.zero_apply] using
    vanish (h i) (Finset.mem_image_of_mem _ mem)

namespace Chords

abbrev Point := EuclideanSpace ℝ (Fin 3)

structure Layout (n : ℕ) where
  h : Fin (n+1) → ℝ
  injective : Function.Injective h
  interior : ∀ i, |h i| < 1

namespace Layout

variable (L : Layout n)

def radius (i : Fin (n+1)) := √(1 - L.h i ^ 2)

theorem sq_radius (i : Fin (n+1)) : 0 < 1 - L.h i ^ 2 := by
  nlinarith [L.interior i, abs_nonneg (L.h i), sq_abs (L.h i)]

theorem radius_pos (i : Fin (n+1)) : 0 < L.radius i := Real.sqrt_pos.mpr (L.sq_radius i)

def shell : Shell (Fin (n+1) × Bool) Point where
  e := EuclideanSpace.single 2 1
  unit := by simp
  R := 1
  p i := !₂[if i.2 then L.radius i.1 else -L.radius i.1, 0, L.h i.1]
  radius := by
    rintro ⟨i, s⟩
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    cases s <;> simp [Matrix.cons_val_two, radius, Real.sq_sqrt (L.sq_radius i).le]

theorem projected (i : Fin (n+1) × Bool) : L.shell.height i = L.h i.1 := by
  simp [Shell.height, shell, EuclideanSpace.inner_single_left, Matrix.cons_val_two]

theorem levels : L.shell.levels.card = n + 1 := by
  have eq : L.shell.levels = Finset.univ.image L.h := by
    ext u
    simp [Shell.levels, projected]
  rw [eq, Finset.card_image_of_injective _ L.injective, Finset.card_univ, Fintype.card_fin]

theorem distinct : Function.Injective L.shell.p := by
  rintro ⟨i, b⟩ ⟨j, c⟩ eq
  have height := congrArg (inner ℝ L.shell.e) eq
  have hij : i = j := L.injective ((L.projected (i, b)).symm.trans
    (height.trans (L.projected (j, c))))
  subst j
  have horiz := congrArg (fun v : Point => v 0) eq
  cases b <;> cases c <;> first | rfl | (simp [shell] at horiz; linarith [L.radius_pos i])

def charges (w : Fin (n+1) → ℝ) (i : Fin (n+1) × Bool) : ℝ :=
  (if i.2 then w i.1 else -w i.1) / (2 * L.radius i.1)

theorem nonzero {w : Fin (n+1) → ℝ} (hw : ∀ i, w i ≠ 0) (i : Fin (n+1) × Bool) :
    L.charges w i ≠ 0 := by
  have hr := L.radius_pos i.1
  exact div_ne_zero (by split <;> simp [hw]) (by positivity)

private theorem at_sample {w : Fin (n+1) → ℝ} {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (zero : ∑ i, w i * quad 1 (L.h i) t ^ (-(1 / 2 * (3 : ℕ)) : ℝ) = 0) :
    Exceptional L.shell.p (L.charges w) (t • L.shell.e) := by
  let u (i : Fin (n+1)) := quad 1 (L.h i) t ^ (-(1 / 2 * (3 : ℕ)) : ℝ)
  let W := weight L.shell.p (L.charges w) (t • L.shell.e)
  have read (i : Fin (n+1) × Bool) : W i = L.charges w i * u i.1 := by
    unfold W weight
    rw [div_eq_mul_inv, L.shell.inverse_cube, L.projected]
    rfl
  have cancel (i : Fin (n+1)) : W (i, false) = -W (i, true) := by
    rw [read, read]
    simp [charges, neg_div]
  have moment (i : Fin (n+1)) :
      W (i, true) • L.shell.p (i, true) + W (i, false) • L.shell.p (i, false) =
        (w i * u i) • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
    rw [cancel, neg_smul, ← sub_eq_add_neg, ← smul_sub, read]
    have hr := L.radius_pos i
    ext j
    fin_cases j <;> simp [shell, charges, Matrix.cons_val_two]
    field_simp
    ring
  refine (exceptional_iff ..).mpr ⟨?_, ?_, ?_⟩
  · intro i
    have pos := quad_pos (L.interior i.1).le ht
    rw [← L.projected i] at pos
    have d := L.shell.dist_sq t i
    intro eq
    rw [eq, dist_self, zero_pow (by decide : 2 ≠ 0)] at d
    exact pos.ne d
  · change ∑ i, W i = 0
    simp [Fintype.sum_prod_type, cancel]
  · change ∑ i, W i • L.shell.p i = 0
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, moment, ← Finset.sum_smul]
    exact (congrArg (fun x : ℝ => x • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) zero).trans
      (zero_smul _ _)

private theorem reciprocal {q : Fin (n+1) × Bool → ℝ} {t : ℝ} (ht : t ≠ 0)
    (he : Exceptional L.shell.p q (t • L.shell.e)) :
    Exceptional L.shell.p q (t⁻¹ • L.shell.e) := by
  have rad (i) : dist (0 : Point) (L.shell.p i) = 1 := by
    rw [dist_zero_left, L.shell.radius]; rfl
  have hc : Center L.shell.p 0 := fun i j => (rad i).trans (rad j).symm
  have hi := he.inverse L.distinct hc (0, true)
  rw [rad, inversion, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, dist_zero_right,
    norm_smul, L.shell.unit, mul_one, Real.norm_eq_abs, div_pow, sq_abs, smul_smul,
    one_pow, one_div, sq, mul_inv, inv_mul_cancel_right₀ ht] at hi
  exact hi

/-- For any prescribed distinct positive interior heights, the only
exceptional points on the axis are those samples and their inverses. -/
theorem exact_set (z : Fin n → ℝ) (inc : StrictMono z) (inside : ∀ i, z i ∈ Ioo (0 : ℝ) 1) :
    let points := Sum.elim (fun i => z i • L.shell.e) (fun i => (z i)⁻¹ • L.shell.e)
    Function.Injective points ∧
    ∃ q, (∀ i, q i ≠ 0) ∧ L.shell.axisZeros q = Set.range points ∧
      (L.shell.axisZeros q).encard = 2 * (n : ℕ∞) := by
  intro points
  have mixed (i j) : z i ≠ (z j)⁻¹ :=
    ((inside i).2.trans (one_lt_inv_iff₀.mpr (inside j))).ne
  have unit : L.shell.e ≠ 0 := norm_pos_iff.mp (by rw [L.shell.unit]; norm_num)
  have inj : Function.Injective points := by
    have cancel := smul_left_injective ℝ unit
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (inc.injective (cancel eq))
    · exact (mixed i j (cancel eq)).elim
    · exact (mixed j i (cancel eq.symm)).elim
    · exact congrArg Sum.inr (inc.injective (inv_injective (cancel eq)))
  have domain (i) : z i ∈ Ioo (-1 : ℝ) 1 :=
    ⟨(by norm_num : (-1 : ℝ) < 0).trans (inside i).1, (inside i).2⟩
  obtain ⟨w, nw, zero⟩ := prescribe L.h L.injective (fun i => (L.interior i).le)
    (show (-(1 / 2 * (3 : ℕ)) : ℝ) < 0 by norm_num) z inc domain
  have sample (i) := L.at_sample (domain i) (zero i)
  have lower : Set.range points ⊆ L.shell.axisZeros (L.charges w) := by
    rintro _ ⟨(i|i), rfl⟩
    · exact ⟨⟨_, rfl⟩, sample i⟩
    · exact ⟨⟨_, rfl⟩, L.reciprocal (inside i).1.ne' (sample i)⟩
  have unbalanced : ¬ L.shell.Balanced (L.charges w) := by
    intro hb
    have bound := hb.size L.distinct (L.nonzero nw)
    rw [L.levels, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at bound
    omega
  have upper := Shell.axis_bound L.distinct (show 0 < L.shell.R from zero_lt_one) unbalanced
  rw [L.levels, Nat.add_sub_cancel] at upper
  have le : 2 * (n : ℕ∞) ≤ (Set.range points).encard := by
    have h := Set.encard_le_encard_of_injOn (Set.mapsTo_range points Set.univ) inj.injOn
    simpa [Set.encard_univ, ENat.card_eq_coe_fintype_card, two_mul] using h
  exact ⟨inj, L.charges w, L.nonzero nw,
    ((Set.finite_range points).eq_of_subset_of_encard_le lower (upper.trans le)).symm,
    le_antisymm upper (le.trans (Set.encard_mono lower))⟩

end Layout

private def grid (m : ℕ) (i : Fin m) : ℝ := (i.val + 1 : ℝ) / (m + 1 : ℝ)

private theorem increasing (m : ℕ) : StrictMono (grid m) := by
  intro i j hij
  exact div_lt_div_of_pos_right (add_lt_add_left (Nat.cast_lt.mpr hij) _) (by positivity)

private theorem inside (m : ℕ) (i : Fin m) : grid m i ∈ Ioo (0 : ℝ) 1 := by
  unfold grid
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr
    (add_lt_add_left (Nat.cast_lt.mpr i.isLt) _)⟩

/-- The full-line bound is sharp for every positive number of levels,
already with two sites on each level. -/
theorem sharp (n : ℕ) :
    ∃ (S : Shell (Fin (n+1) × Bool) Point) (q : Fin (n+1) × Bool → ℝ),
      S.R = 1 ∧ Function.Injective S.p ∧ (∀ i, q i ≠ 0) ∧ S.levels.card = n+1 ∧
      (S.axisZeros q).encard = 2 * (n : ℕ∞) := by
  let L : Layout n := ⟨grid (n+1), (increasing _).injective,
    fun i => by rw [abs_of_pos (inside _ i).1]; exact (inside _ i).2⟩
  obtain ⟨_, q, hq, _, count⟩ := L.exact_set _ (increasing n) (inside n)
  exact ⟨L.shell, q, rfl, L.distinct, hq, L.levels, count⟩

end Chords
end
end Max.Hypotheses.Electrostatics.Diameter
