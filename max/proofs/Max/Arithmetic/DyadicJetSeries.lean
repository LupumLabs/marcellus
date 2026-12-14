import Max.Arithmetic.DyadicJetBinomial
import Max.Arithmetic.DyadicJetSymmetryNodes
import Mathlib.RingTheory.PowerSeries.Trunc

/-!. Evaluation of the formal branch on the scalar jets. -/

namespace Max.Arithmetic.DyadicJetSeries

open DyadicJetSymmetry DyadicJetBinomial Polynomial
open PowerSeries (trunc coeff_trunc)

set_option autoImplicit false

noncomputable section

def z (n : ℕ) : Jet ℚ n := center ℚ n - algebraMap ℚ (Jet ℚ n) (64/9)

private theorem kernel (n : ℕ) (f : ℚ[X]) : aeval (z n) f = 0 ↔ X^n ∣ f := by
  constructor
  · intro h
    have he : aeval (center ℚ n) (f.comp (X - C (64/9))) = 0 := by
      rw [aeval_comp, map_sub, aeval_X, aeval_C]
      exact h
    rw [center, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at he
    obtain ⟨g, hg⟩ := he
    refine ⟨g.comp (X + C (64/9)), ?_⟩
    have e : (X - C (64/9 : ℚ)).comp (X + C (64/9)) = X := by
      rw [sub_comp, X_comp, C_comp]
      ring
    have hc := congrArg (fun p : ℚ[X] => p.comp (X + C (64/9))) hg
    rw [comp_assoc, mul_comp, pow_comp, e, comp_X] at hc
    exact hc
  · rintro ⟨g, rfl⟩
    rw [map_mul, map_pow, aeval_X, show z n ^ n = 0 from center_pow ℚ n, zero_mul]

private lemma trunc_poly (n : ℕ) (p : ℚ[X]) :
    aeval (z n) (trunc n (p : PowerSeries ℚ)) = aeval (z n) p := by
  rw [← sub_eq_zero, ← map_sub, kernel, X_pow_dvd_iff]
  intro i hi
  rw [coeff_sub, coeff_trunc, if_pos hi, coeff_coe, sub_self]

def eval (n : ℕ) : PowerSeries ℚ →+* Jet ℚ n where
  toFun f := aeval (z n) (trunc n f)
  map_zero' := by simp
  map_one' := by simpa using trunc_poly n 1
  map_add' f g := by simp
  map_mul' f g := by
    have e := trunc_poly n (trunc n f * trunc n g)
    rw [coe_mul, PowerSeries.trunc_trunc_mul_trunc, map_mul (aeval (z n))] at e
    exact e

theorem eval_sum (n : ℕ) (f : PowerSeries ℚ) :
    eval n f = ∑ i ∈ Finset.range n, algebraMap ℚ (Jet ℚ n) (PowerSeries.coeff i f) * z n ^ i :=
  PowerSeries.eval₂_trunc_eq_sum_range _ _ _ _

theorem eval_eq_iff (n : ℕ) (f g : PowerSeries ℚ) :
    eval n f = eval n g ↔ ∀ i < n, PowerSeries.coeff i f = PowerSeries.coeff i g := by
  change aeval (z n) (trunc n f) = aeval (z n) (trunc n g) ↔ _
  rw [← sub_eq_zero, ← map_sub, kernel, X_pow_dvd_iff]
  simp +contextual [coeff_trunc, sub_eq_zero]

theorem eval_poly (n : ℕ) (p : ℚ[X]) : eval n (p : PowerSeries ℚ) = aeval (z n) p :=
  trunc_poly n p

theorem eval_surjective (n : ℕ) : Function.Surjective (eval n) := by
  intro x
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective x
  refine ⟨(p.comp (X + C (64/9)) : ℚ[X]), ?_⟩
  rw [eval_poly, aeval_comp, map_add, aeval_X, aeval_C, z, sub_add_cancel, center,
    AdjoinRoot.aeval_eq, hp]

theorem eval_C (n : ℕ) (a : ℚ) :
    eval n (PowerSeries.C a) = algebraMap ℚ (Jet ℚ n) a := by
  rw [← coe_C, eval_poly, aeval_C]

theorem eval_X (n : ℕ) : eval n PowerSeries.X = z n := by
  rw [← coe_X, eval_poly, aeval_X]

theorem eval_t (n : ℕ) : eval n t = center ℚ n := by
  rw [t, map_add, eval_C, eval_X, z, add_sub_cancel]

theorem branch (n k : ℕ) :
    (center ℚ n ^ k * eval n (F k))^2 * center ℚ n * (center ℚ n + 4) = 1 := by
  simpa only [map_mul, map_pow, map_add, map_one, map_ofNat, eval_t] using
    congrArg (eval n) (DyadicJetBinomial.branch k)

theorem eval_mem_iff {R : Subring ℚ} (hc : (64/9 : ℚ) ∈ R) (n : ℕ) (f : PowerSeries ℚ) :
    eval n f ∈ Algebra.adjoin R {center ℚ n} ↔ ∀ i < n, PowerSeries.coeff i f ∈ R := by
  let A := Algebra.adjoin R {center ℚ n}
  have hmap : (algebraMap ℚ (Jet ℚ n)).comp R.subtype = algebraMap R (Jet ℚ n) :=
    (IsScalarTower.algebraMap_eq R ℚ (Jet ℚ n)).symm
  have hc' : algebraMap R (Jet ℚ n) ⟨64/9, hc⟩ = algebraMap ℚ (Jet ℚ n) (64/9) := by
    rw [← hmap]; rfl
  constructor
  · intro hf
    obtain ⟨g, hg⟩ := Algebra.adjoin_mem_exists_aeval R (center ℚ n) hf
    let p := g.comp (X + C ⟨64/9, hc⟩)
    have hp : eval n (p.map R.subtype : PowerSeries ℚ) = eval n f := by
      unfold p
      rw [eval_poly, ← aeval_eq_aeval_map hmap, aeval_comp, map_add,
        aeval_X, aeval_C, hc', z, sub_add_cancel, hg]
    intro i hi
    rw [← (eval_eq_iff n _ _).mp hp i hi, coeff_coe, coeff_map]
    exact (p.coeff i).property
  · intro hf
    have hz : z n ∈ A := by
      rw [z, ← hc']
      exact A.sub_mem (Algebra.subset_adjoin (Set.mem_singleton _)) (A.algebraMap_mem _)
    rw [eval_sum]
    apply A.sum_mem
    intro i hi
    apply A.mul_mem _ (A.pow_mem hz _)
    have e := A.algebraMap_mem ⟨_, hf i (Finset.mem_range.mp hi)⟩
    rw [← hmap] at e
    exact e

private lemma boost {A : Type*} [CommRing A] {a b f : A} (ha : a ∣ f)
    (hs : f*f = b*f) (hb : IsUnit b) (n : ℕ) : a^n ∣ f := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← hb.dvd_mul_left, ← hs]
    exact mul_dvd_mul ih ha

section

open QuadraticAlgebra

variable {B : Type*} [CommRing B] {x u : B}

private lemma mark_sq (hu : u^2*x*(x+4) = 1) : mark x u ^ 2 = 1 := by
  rw [sq]
  ext <;> simp [mark]
  · rw [← hu]
    ring
  ring

private lemma linear_mark (x u : B) :
    mark x u = (2*q x - algebraMap B (Outer x) x) * algebraMap B (Outer x) u := by
  ext <;> simp [mark, q]

private lemma root_product (x : B) :
    (9*q x+8)*(q x-8) = (9*algebraMap B (Outer x) x - 64)*(1+q x) := by
  ext <;> simp [q] <;> ring

variable [Algebra ℚ B]

private lemma constant_dvd (h : x - algebraMap ℚ B (64/9) ∣ u - algebraMap ℚ B (9/80)) :
    9*algebraMap B (Outer x) x - 64 ∣ 80*algebraMap B (Outer x) u - 9 := by
  let ι := algebraMap B (Outer x)
  let ρ := ι.comp (algebraMap ℚ B)
  have e : 9 * ρ (64/9) = 64 := by
    simpa only [map_mul, map_ofNat] using congrArg ρ (show (9 : ℚ)*(64/9) = 64 by norm_num)
  have f : 80 * ρ (9/80) = 9 := by
    simpa only [map_mul, map_ofNat] using congrArg ρ (show (80 : ℚ)*(9/80) = 9 by norm_num)
  have h9 : IsUnit (9 : Outer x) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (9 : ℚ) ≠ 0)).map ρ
  have hd : ι x - ρ (64/9) ∣ ι u - ρ (9/80) := by
    simpa only [map_sub, ρ, RingHom.comp_apply] using map_dvd ι h
  have hm := mul_dvd_mul (h9.dvd : (9 : Outer x) ∣ 80) hd
  rw [mul_sub, mul_sub, e, f] at hm
  exact hm

private lemma signs_of_branch (n : ℕ) (hu : u^2*x*(x+4) = 1)
    (h : x - algebraMap ℚ B (64/9) ∣ u - algebraMap ℚ B (9/80)) :
    Signs n (mark x u) := by
  let ι := algebraMap B (Outer x)
  let ρ := ι.comp (algebraMap ℚ B)
  have h2 : IsUnit (2 : Outer x) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).map ρ
  have h80 : IsUnit (80 : Outer x) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (80 : ℚ) ≠ 0)).map ρ
  have hd : (9*q x+8)*(q x-8) ∣ 9*ι x - 64 := by
    rw [root_product]
    exact ⟨star (1+q x), by rw [mul_assoc, reciprocal, mul_one]⟩
  have hA := dvd_trans (dvd_mul_right _ _) hd
  have hB := dvd_trans (dvd_mul_left _ _) hd
  have hD := constant_dvd h
  have hs := mark_sq hu
  constructor
  · apply boost (b := 2) _ _ h2
    · rw [← h80.dvd_mul_left, linear_mark]
      convert dvd_add (dvd_mul_of_dvd_right (hA.trans hD) (2*q x - ι x))
        (dvd_sub (dvd_mul_of_dvd_right (dvd_refl (9*q x+8)) 2) hA) using 1
      unfold ι
      ring
    · linear_combination hs
  · apply boost (b := -2) _ _ h2.neg
    · rw [← h80.dvd_mul_left, linear_mark]
      convert dvd_add (dvd_mul_of_dvd_right (hB.trans hD) (2*q x - ι x))
        (dvd_sub (dvd_mul_of_dvd_right (dvd_refl (q x-8)) 18) hB) using 1
      unfold ι
      ring
    · linear_combination hs

end

theorem signs (n k : ℕ) :
    Signs n (mark (center ℚ n) (center ℚ n ^ k * eval n (F k))) := by
  apply signs_of_branch n (branch n k)
  have h : PowerSeries.X ∣ t^k * F k - PowerSeries.C (9/80 : ℚ) := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, branch_zero, sub_self]
  have e := map_dvd (eval n) h
  rw [eval_X, map_sub, map_mul, map_pow, eval_t, eval_C] at e
  exact e

end
end Max.Arithmetic.DyadicJetSeries
