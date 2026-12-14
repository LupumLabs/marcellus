import Max.Arithmetic.DyadicJetSymmetry
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.NormNum

/-!. The reciprocal reduction at 0, 8 and 80.
In q = (s-8)/9 the centered mark has values -1, 0, 1 at -8/9, 0, 8.
Only the rational outer algebra uses coprimality. -/

namespace Max.Arithmetic.DyadicJetSymmetry

open Polynomial QuadraticAlgebra

set_option autoImplicit false

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The scalar jet algebra in the invariant t-coordinate. -/
abbrev Jet (K : Type*) [Field K] (n : ℕ) := AdjoinRoot ((X - C (64 / 9 : K)) ^ n)

def center (K : Type*) [Field K] (n : ℕ) : Jet K n :=
  AdjoinRoot.root ((X - C (64 / 9 : K)) ^ n)

variable {n : ℕ}

theorem center_pow (K : Type*) [Field K] (n : ℕ) :
    (center K n - algebraMap K (Jet K n) (64 / 9)) ^ n = 0 := by
  have h := AdjoinRoot.mk_self (f := (X - C (64 / 9 : K)) ^ n)
  rwa [← AdjoinRoot.aeval_eq, map_pow, map_sub, aeval_X, aeval_C] at h

private theorem unit_num (m : ℕ) (hm : 0 < m) : IsUnit (m : Jet K n) := by
  have h : IsUnit (m : K) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne')
  simpa using h.map (algebraMap K (Jet K n))

theorem center_unit (K : Type*) [Field K] [CharZero K] (n : ℕ) : IsUnit (center K n) := by
  have hu := (isUnit_iff_ne_zero.mpr (by norm_num : (64 / 9 : K) ≠ 0)).map
    (algebraMap K (Jet K n))
  have h : IsNilpotent (center K n - algebraMap K (Jet K n) (64 / 9)) := ⟨n, center_pow K n⟩
  simpa using h.isUnit_add_right_of_commute hu (Commute.all _ _)

/-- Both outer factors vanish jointly at order n. -/
private theorem joint_zero (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (9 * q (center K n) + 8) ^ n * (q (center K n) - 8) ^ n = 0 := by
  let t := center K n
  have eq : (9 * q t + 8) * (q t - 8) =
      algebraMap (Jet K n) (Outer t) (9 * t - 64) * (1 + q t) := by
    ext <;> simp [q] <;> ring
  have h : (9 * t - 64) ^ n = 0 := by
    have hm : 9 * algebraMap K (Jet K n) (64 / 9) = 64 := by
      simpa only [map_mul, map_ofNat] using congrArg (algebraMap K (Jet K n)) (by norm_num : (9 : K) * (64 / 9) = 64)
    rw [← hm, ← mul_sub, mul_pow, center_pow, mul_zero]
  rw [← mul_pow, eq, mul_pow, ← map_pow, h, map_zero, zero_mul]

private theorem outer_surj (K : Type*) [Field K] (n : ℕ) :
    Function.Surjective (aeval (q (center K n)) : K[X] →ₐ[K] Outer (center K n)) := by
  intro z
  apply Algebra.adjoin_mem_exists_aeval
  rw [mem_order_iff (c := (64 / 9 : K)) ⟨n, center_pow K n⟩]
  simp [center, AdjoinRoot.adjoinRoot_eq_top]

private theorem outer_kernel (f : K[X]) (n : ℕ) :
    aeval (q (center K n)) f = 0 ↔ (9 * X + 8) ^ n * (X - 8) ^ n ∣ f := by
  let p : K[X] := (9 * X + 8) ^ n * (X - 8) ^ n
  let t := center K n
  have da : (9 * X + 8 : K[X]).natDegree = 1 := by
    rw [← map_ofNat C 8, natDegree_add_C, ← map_ofNat C 9, natDegree_C_mul (by norm_num),
      natDegree_X]
  have db : (X - 8 : K[X]).natDegree = 1 := by
    rw [← map_ofNat C 8, natDegree_sub_C, natDegree_X]
  have ha := ne_zero_of_natDegree_gt (da.symm ▸ Nat.one_pos : 0 < (9 * X + 8 : K[X]).natDegree)
  have hb := ne_zero_of_natDegree_gt (db.symm ▸ Nat.one_pos : 0 < (X - 8 : K[X]).natDegree)
  have hp : p ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)
  have he : aeval (q t) p = 0 := by
    simp only [p, map_mul, map_pow, map_add, map_sub, map_ofNat, aeval_X, joint_zero, t]
  let L := AdjoinRoot.liftAlgHom p (Algebra.ofId K (Outer t)) (q t) he
  have hl (g : K[X]) : L (AdjoinRoot.mk p g) = aeval (q t) g :=
    AdjoinRoot.liftAlgHom_mk _ _ _ _ _
  have hs : Function.Surjective L := by
    intro z
    obtain ⟨g, rfl⟩ := outer_surj K n z
    exact ⟨_, hl g⟩
  haveI : Module.Finite K (AdjoinRoot p) := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hp)
  haveI : Module.Finite K (Jet K n) := ((monic_X_sub_C _).pow n).finite_adjoinRoot
  haveI : Module.Finite K (Outer t) := Module.Finite.trans (Jet K n) (Outer t)
  have hd : Module.finrank K (AdjoinRoot p) = Module.finrank K (Outer t) := by
    rw [(linearEquivTuple t t |>.restrictScalars K).finrank_eq, Module.finrank_pi_fintype]
    change Module.finrank K (K[X] ⧸ Ideal.span {p}) =
      ∑ _ : Fin 2, Module.finrank K (K[X] ⧸ Ideal.span {((X - C (64 / 9 : K)) ^ n)})
    simp only [finrank_quotient_span_eq_natDegree, p,
      natDegree_mul (pow_ne_zero n ha) (pow_ne_zero n hb), natDegree_pow, da, db,
      natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hi : Function.Injective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    hd (f := L.toLinearMap)).mpr hs
  change aeval (q t) f = 0 ↔ p ∣ f
  rw [← hl, ← map_zero L, hi.eq_iff, AdjoinRoot.mk_eq_zero]

private theorem coprime_nodes {A : Type*} [CommRing A] (x : A) (hu : IsUnit (80 : A)) (n : ℕ) :
    IsCoprime ((9 * x + 8) ^ n) ((x - 8) ^ n) := by
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  apply IsCoprime.pow
  exact ⟨v, -9 * v, by rw [← hv]; ring⟩

/-- The outer sign is forced by its congruences, including all derivatives. -/
def Signs {B : Type*} [CommRing B] {t : B} (n : ℕ) (D : Outer t) : Prop :=
  (9 * q t + 8) ^ n ∣ D + 1 ∧ (q t - 8) ^ n ∣ D - 1

section

variable {B : Type*} [CommRing B] {t : B}

private theorem swap {a b w : Outer t} (h : (1 + q t) * star a = -b)
    (hw : a ^ n ∣ w) : b ^ n ∣ star w := by
  obtain ⟨v, rfl⟩ := hw
  rw [star_mul, star_pow]
  apply dvd_mul_of_dvd_right
  rw [← ((IsUnit.of_mul_eq_one _ (reciprocal t)).pow n).dvd_mul_left, ← mul_pow, h,
    neg_pow]
  exact dvd_mul_left _ _

private theorem anti (hu : IsUnit (80 : Outer t))
    (hz : (9 * q t + 8) ^ n * (q t - 8) ^ n = 0)
    {D : Outer t} (hd : Signs n D) : star D = -D := by
  have ea : (1 + q t) * star (9 * q t + 8) = -(q t - 8) := by
    ext <;> simp [q] <;> ring
  have eb : (1 + q t) * star (q t - 8) = -(9 * q t + 8) := by
    ext <;> simp [q] <;> ring
  have ha := swap eb hd.2
  have hb := swap ea hd.1
  rw [star_sub, star_one] at ha
  rw [star_add, star_one] at hb
  have h := (coprime_nodes (q t) hu n).mul_dvd (dvd_add ha hd.1) (by
    convert dvd_add hb hd.2 using 1
    ring)
  rw [hz, zero_dvd_iff, show star D - 1 + (D + 1) = star D + D by ring] at h
  exact eq_neg_of_add_eq_zero_left h

end

/-- The scalar F is the branch of t⁻ᵏ / √(t(t+4)) giving sign +1 at q = 8. -/
theorem exists_scalar (K : Type*) [Field K] [CharZero K] (n k : ℕ) :
    ∃ F : Jet K n, Signs n (mark (center K n) (center K n ^ k * F)) ∧
      (center K n ^ k * F) ^ 2 * center K n * (center K n + 4) = 1 := by
  let t := center K n
  have hu : IsUnit (80 : Outer t) := by
    simpa only [map_ofNat] using (show IsUnit (80 : Jet K n) from unit_num 80 (by decide)).map
      (algebraMap (Jet K n) (Outer t))
  have hz := joint_zero K n
  obtain ⟨u, v, h⟩ := coprime_nodes (q t) hu n
  let D := u * (9 * q t + 8) ^ n - v * (q t - 8) ^ n
  have hd : Signs n D := by
    unfold Signs D
    rw [← h]
    exact ⟨⟨2 * u, by ring⟩, ⟨-2 * v, by ring⟩⟩
  have hs := anti hu hz hd
  have h2 : IsUnit (2 : Jet K n) := unit_num 2 (by decide)
  obtain ⟨y, hy⟩ := (h2.mul ((center_unit K n).pow k)).exists_right_inv
  let F := y * D.im
  have hi : 2 * (t ^ k * F) = D.im := by
    unfold F
    rw [← mul_assoc, ← mul_assoc, hy, one_mul]
  have he : mark t (t ^ k * F) = D := by
    apply QuadraticAlgebra.ext _ hi
    apply h2.mul_left_cancel
    change 2 * (-t * (t ^ k * F)) = 2 * D.re
    have hr : D.re + t * D.im = -D.re := congrArg QuadraticAlgebra.re hs
    rw [show 2 * (-t * (t ^ k * F)) = -t * (2 * (t ^ k * F)) by ring, hi,
      neg_mul, show t * D.im = -D.re - D.re from eq_sub_of_add_eq' hr]
    ring
  refine ⟨F, he.symm ▸ hd, ?_⟩
  have H := mul_dvd_mul hd.1 hd.2
  rw [hz, zero_dvd_iff, show (D + 1) * (D - 1) = D * D - 1 by ring, sub_eq_zero, ← he] at H
  have H' := congrArg QuadraticAlgebra.re H
  simp only [mark, re_mul, re_one] at H'
  change (t ^ k * F) ^ 2 * t * (t + 4) = 1
  rw [← H']
  ring

private theorem factor_iff {a b : K[X]} (hp : a * b = (9 * X + 8) ^ n * (X - 8) ^ n)
    (f : K[X]) :
    aeval (q (center K n)) a ∣ aeval (q (center K n)) f ↔ a ∣ f := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨g, rfl⟩ := outer_surj K n z
    rw [← map_mul, ← sub_eq_zero, ← map_sub, outer_kernel, ← hp] at hz
    exact (dvd_sub_left (dvd_mul_right a g)).mp ((dvd_mul_right _ _).trans hz)
  · exact _root_.map_dvd _

private theorem congruences {D : Outer (center K n)} (hd : Signs n D) (f g : K[X]) :
    aeval (q (center K n)) g = D * aeval (q (center K n)) f ↔
      (9 * X + 8) ^ n ∣ g + f ∧ (X - 8) ^ n ∣ g - f := by
  let x := q (center K n)
  have hu : IsUnit (80 : Outer (center K n)) := by
    simpa only [map_ofNat] using (show IsUnit (80 : Jet K n) from unit_num 80 (by decide)).map
      (algebraMap (Jet K n) (Outer (center K n)))
  rw [← factor_iff (n := n) (b := (X - 8) ^ n) rfl,
    ← factor_iff (n := n) (b := (9 * X + 8) ^ n) (mul_comm _ _)]
  simp only [map_pow, map_add, map_sub, map_mul, map_ofNat, aeval_X]
  let y := aeval x f
  let z := aeval x g
  have ha : (9*x+8)^n ∣ z + y ↔ (9*x+8)^n ∣ z - D*y := by
    rw [← dvd_sub_left (dvd_mul_of_dvd_left hd.1 y),
      show z + y - (D + 1) * y = z - D * y by ring]
  have hb : (x-8)^n ∣ z - y ↔ (x-8)^n ∣ z - D*y := by
    rw [← dvd_sub_left (dvd_mul_of_dvd_left hd.2 y),
      show z - y - (D - 1) * y = z - D * y by ring]
  change z = D * y ↔ (9*x+8)^n ∣ z + y ∧ (x-8)^n ∣ z - y
  rw [ha, hb, ← sub_eq_zero]
  constructor
  · intro h
    rw [h]
    exact ⟨dvd_zero _, dvd_zero _⟩
  · rintro ⟨h, h'⟩
    have e := (coprime_nodes x hu n).mul_dvd h h'
    rwa [joint_zero, zero_dvd_iff] at e

variable {R : Type*} [CommRing R] [Algebra R K]

variable (K) in
/-- An integral polynomial interpolates the centered marked output on all three jets. -/
def Interpolates (n : ℕ) (f : R[X]) : Prop :=
  ∃ g : R[X], X ^ n ∣ g ∧ (9 * X + 8) ^ n ∣ (g + f).map (algebraMap R K) ∧
    (X - 8) ^ n ∣ (g - f).map (algebraMap R K)

theorem mem_iff_interpolates {D : Outer (center K n)} (hd : Signs n D) (f : R[X]) :
    f ∈ clears R n D ↔ Interpolates K n f := by
  rw [mem_clears_iff, Interpolates]
  simp only [Polynomial.map_add, Polynomial.map_sub, ← congruences hd, aeval_map_algebraMap]

omit [CharZero K] in
private theorem nilpotent_center {c : R} (hc : algebraMap R K c = 64 / 9) (n : ℕ) :
    IsNilpotent (center K n - algebraMap R (Jet K n) c) := by
  rw [IsScalarTower.algebraMap_apply R K (Jet K n), hc]
  exact ⟨n, center_pow K n⟩

/-- At odd order the whole denominator module splits into scalar images.
Only the center 64/9 must lie in the integral coefficient ring. -/
theorem odd_split {c : R} (hc : algebraMap R K c = 64 / 9) (k : ℕ) :
    let t := center K (2*k+1)
    ∃ (F : Jet K (2*k+1)) (N : Submodule R R[X]),
      Signs (2*k+1) (mark t (t ^ k * F)) ∧ (t ^ k * F) ^ 2 * t * (t + 4) = 1 ∧
      (∀ f, f ∈ N ↔ Interpolates K (2*k+1) f) ∧
      Nonempty ((R[X] ⧸ N) ≃ₗ[R]
        ↥(scalar R t F).range × ↥(scalar R t ((t + 4) * F)).range) := by
  obtain ⟨F, hs, he⟩ := exists_scalar K (2*k+1) k
  exact ⟨F, _, hs, he, mem_iff_interpolates hs,
    ⟨oddEquiv (nilpotent_center hc _) (center_unit K _) k F⟩⟩

/-- At even order the same two coordinates retain one off-diagonal term. -/
theorem even_test {c : R} (hc : algebraMap R K c = 64 / 9) (k : ℕ) :
    let t := center K (2*k)
    ∃ F : Jet K (2*k), Signs (2*k) (mark t (t ^ k * F)) ∧
      (t ^ k * F) ^ 2 * t * (t + 4) = 1 ∧
      ∀ f : R[X], Interpolates K (2*k) f ↔
        let z := aeval (q t) f
        t * F * first z ∈ Algebra.adjoin R {t} ∧
          F * (2 * first z + (t + 4) * z.im) ∈ Algebra.adjoin R {t} := by
  obtain ⟨F, hs, he⟩ := exists_scalar K (2*k) k
  refine ⟨F, hs, he, fun f => ?_⟩
  rw [← mem_iff_interpolates hs]
  exact even_iff (nilpotent_center hc _) (center_unit K _) k F f

end
end Max.Arithmetic.DyadicJetSymmetry
