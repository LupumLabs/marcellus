import Max.Heat.TerminalDenominator
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Completeness of the modular terminal certificate

Use Bézout coefficients of the numerator vector to combine all the rows of
a cleared inverse into a single separating row. For a nonsingular matrix
the adjugate gives the inverse cleared by the signed determinant.

For an arbitrary matrix, use a Smith basis of the image lattice to construct
a partial inverse valid on every drive admitting a positive lift. The least
modulus that works for all these drives is the lcm of the Smith factors.
Any one drive may have smaller order than the required modulus.
-/

namespace Max.TerminalDenominator

open Matrix

set_option autoImplicit false

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (b : Fin n → ℤ)

/-- Only the action of the cleared inverse on the given drive must be exact.
The remaining condition asks that its rows annihilate the lattice modulo `z`.
This version also covers singular systems with such a partial inverse. -/
theorem exists_certificate_of_cleared (B : Matrix (Fin n) (Fin n) ℤ) {z : ℤ} (hz : z ≠ 0)
    (hlift : A *ᵥ (B *ᵥ b) = z • b) (hrow : ∀ i j, z ∣ (B * A) i j) :
    ∃ u r, Certificate A b (z.natAbs / Int.gcd z (Finset.univ.gcd (B *ᵥ b))) z.natAbs u r ∧
      r ⬝ᵥ b = Finset.univ.gcd (B *ᵥ b) := by
  let x := B *ᵥ b
  let g := Int.gcd z (Finset.univ.gcd x)
  have hm := Int.natAbs_pos.mpr hz
  have hd : g ∣ z.natAbs := Nat.gcd_dvd_left _ _
  have hg := Nat.pos_of_dvd_of_pos hd hm
  have hx (i : Fin n) : (g : ℤ) ∣ x i :=
    (Int.gcd_dvd_right _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))
  choose v hv using hx
  have he : x = (g : ℤ) • v := funext hv
  obtain ⟨c, hc⟩ := Finset.gcd_eq_sum_mul Finset.univ x
  have hcb : c ᵥ* B ⬝ᵥ b = Finset.univ.gcd x := by
    rw [← dotProduct_mulVec, dotProduct_comm]
    exact hc.symm
  refine ⟨z.sign • v, c ᵥ* B, ⟨Nat.div_pos (Nat.le_of_dvd hm hd) hg, hm, ?_, ?_, ?_⟩, hcb⟩
  · apply smul_right_injective _ (Int.natCast_ne_zero.mpr hg.ne')
    dsimp only
    rw [← mulVec_smul, smul_comm, ← he, mulVec_smul, hlift, smul_smul,
      Int.sign_mul_self_eq_natAbs, smul_smul, ← Int.natCast_mul, Nat.mul_div_cancel' hd]
  · intro j
    rw [vecMul_vecMul, Int.natAbs_dvd]
    change z ∣ ∑ i, c i * (B * A) i j
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hrow i j) _
  · rw [hcb]
    rfl

/-- Every nonsingular integer matrix admits a single-row certificate at
modulus `|det A|`. Divide that modulus by the gcd it shares with all
the Cramer numerators to obtain the exact scale. -/
theorem exists_certificate_of_det_ne_zero (ha : A.det ≠ 0) :
    ∃ u r, Certificate A b
      (A.det.natAbs / Int.gcd A.det (Finset.univ.gcd (A.adjugate *ᵥ b))) A.det.natAbs u r ∧
      r ⬝ᵥ b = Finset.univ.gcd (A.adjugate *ᵥ b) := by
  apply exists_certificate_of_cleared b A.adjugate ha
  · rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  · intro i j
    rw [adjugate_mul]
    exact dvd_mul_right _ _

/-- A common modulus for all drives that admit an integral lift at some positive scale.
The scale in a certificate may still depend on the drive. -/
def UniformModulus (A : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) : Prop :=
  ∀ (b : Fin n → ℤ) (k : ℕ) (y : Fin n → ℤ), 0 < k → A *ᵥ y = (k : ℤ) • b →
    ∃ d u r, Certificate A b d m u r

variable {l m : ℕ}
  (s : Module.Basis.SmithNormalForm A.mulVecLin.range (Fin n) l)

/-- Extend multiplication by `m` on the image lattice to a map from the
ambient lattice back into the image. Smith coordinates outside the image
are sent to zero. -/
private theorem exists_extension (hd : ∀ i, s.a i ∣ (m : ℤ)) :
    ∃ p : (Fin n → ℤ) →ₗ[ℤ] A.mulVecLin.range,
      ∀ v : A.mulVecLin.range, p v = (m : ℤ) • v := by
  choose q hq using hd
  let w := Function.extend s.f (fun i => q i • s.bN i) 0
  let p := s.bM.constr ℤ w
  have hp : p ∘ₗ A.mulVecLin.range.subtype = (m : ℤ) • LinearMap.id := by
    apply s.bN.ext
    intro i
    change p (s.bN i) = (m : ℤ) • s.bN i
    rw [s.snf, map_smul]
    unfold p w
    rw [Module.Basis.constr_basis, s.f.injective.extend_apply, smul_smul, ← hq]
  exact ⟨p, LinearMap.congr_fun hp⟩

private theorem uniform_of_dvd (hm : 0 < m) (hd : ∀ i, s.a i ∣ (m : ℤ)) :
    UniformModulus A m := by
  obtain ⟨p, hp⟩ := exists_extension s hd
  -- Lift the image lattice back to the domain by an integral linear section.
  obtain ⟨g, hg⟩ := A.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
    A.mulVecLin.range_rangeRestrict
  have hr (v : A.mulVecLin.range) : A *ᵥ g v = v :=
    congrArg Subtype.val (LinearMap.congr_fun hg v)
  let C := g ∘ₗ p
  have hC (v : A.mulVecLin.range) : C v = (m : ℤ) • g v := by
    rw [show C v = g (p v) from rfl, hp, map_smul]
  let B := LinearMap.toMatrix' C
  have hrow (i j : Fin n) : (m : ℤ) ∣ (B * A) i j := by
    change (m : ℤ) ∣ ((B * A).col j) i
    rw [← mulVec_single_one, ← mulVec_mulVec]
    unfold B
    rw [LinearMap.toMatrix'_mulVec]
    change (m : ℤ) ∣ (C (A.mulVecLin.rangeRestrict (Pi.single j 1))) i
    rw [hC]
    exact dvd_mul_right _ _
  intro x k y hk hy
  -- The known lift puts k • x in the image. Cancel k after applying the section.
  have hlift : A *ᵥ (B *ᵥ x) = (m : ℤ) • x := by
    apply smul_right_injective _ (Int.natCast_ne_zero.mpr hk.ne')
    dsimp only
    rw [← mulVec_smul, ← mulVec_smul, ← hy]
    unfold B
    rw [LinearMap.toMatrix'_mulVec]
    change A *ᵥ C (A.mulVecLin.rangeRestrict y) = _
    rw [hC, mulVec_smul, hr]
    change (m : ℤ) • (A *ᵥ y) = _
    rw [hy, smul_comm]
  obtain ⟨u, r, cert, _⟩ :=
    exists_certificate_of_cleared x B (Int.natCast_ne_zero.mpr hm.ne') hlift hrow
  exact ⟨_, u, r, cert⟩

private theorem smith_ne_zero (i : Fin l) : s.a i ≠ 0 := by
  intro h
  apply s.bN.ne_zero i
  apply Subtype.ext
  simpa only [h, zero_smul, Submodule.coe_zero] using s.snf i

/-- A positive modulus works for every liftable drive exactly when it
is a multiple of the lcm of the nonzero Smith factors of the image. -/
theorem uniformModulus_iff (hm : 0 < m) :
    UniformModulus A m ↔ (Finset.univ.lcm fun i => (s.a i).natAbs) ∣ m := by
  constructor
  · intro h
    -- Each occupied Smith direction is liftable. A certificate forces
    -- a lift at scale m itself, so the corresponding factor divides m.
    refine Finset.lcm_dvd fun i _ => ?_
    obtain ⟨y, hy⟩ := (s.bN i).property
    change A *ᵥ y = _ at hy
    obtain ⟨d, u, r, cert⟩ := h (s.bM (s.f i)) (s.a i).natAbs ((s.a i).sign • y)
      (Int.natAbs_pos.mpr (smith_ne_zero s i)) (by
        rw [mulVec_smul, hy, s.snf, smul_smul, Int.sign_mul_self_eq_natAbs])
    have hd : d ∣ m := by
      rw [cert.order]
      exact Nat.div_dvd_of_dvd (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _))
    obtain ⟨w, hw⟩ := (cert.scale_iff m).mpr hd
    apply (Int.natAbs_dvd_natAbs (b := (m : ℤ))).mpr
    refine ⟨s.bN.coord i (A.mulVecLin.rangeRestrict w), ?_⟩
    calc
      (m : ℤ) = s.bM.coord (s.f i) (A *ᵥ w) := by rw [hw, map_smul]; simp
      _ = _ := LinearMap.congr_fun (s.coord_apply_embedding_eq_smul_coord (i := i))
        (A.mulVecLin.rangeRestrict w)
  · intro h
    apply uniform_of_dvd s hm
    intro i
    exact Int.natAbs_dvd_natAbs.mp ((Finset.dvd_lcm (Finset.mem_univ i)).trans h)

/-- All matrices, including singular ones, have a least common certificate
modulus. Its positive multiples are precisely the common moduli. -/
theorem exists_uniform_modulus (A : Matrix (Fin n) (Fin n) ℤ) :
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, 0 < m → (UniformModulus A m ↔ M ∣ m) := by
  obtain ⟨l, s⟩ := A.mulVecLin.range.smithNormalForm (Pi.basisFun ℤ (Fin n))
  refine ⟨Finset.univ.lcm fun i => (s.a i).natAbs, Nat.pos_of_ne_zero ?_,
    fun _ => uniformModulus_iff s⟩
  exact Finset.lcm_ne_zero_iff.mpr fun i _ => Int.natAbs_ne_zero.mpr (smith_ne_zero s i)

/-- A positive integral lift suffices for the existence of an exact
certificate, with no rank assumption on the matrix. -/
theorem exists_certificate_of_lift {k : ℕ} {y : Fin n → ℤ} (hk : 0 < k)
    (hy : A *ᵥ y = (k : ℤ) • b) : ∃ d m u r, Certificate A b d m u r := by
  obtain ⟨M, hM, he⟩ := exists_uniform_modulus A
  obtain ⟨d, u, r, cert⟩ := (he M hM).mpr dvd_rfl b k y hk hy
  exact ⟨d, M, u, r, cert⟩

/-- The equation `4y = 2` needs scale two. A dual row modulo two cannot
distinguish this drive from zero, whereas modulus four certifies the scale. -/
theorem scale_two_requires_larger_modulus :
    Certificate !![4] ![2] 2 4 ![1] ![1] ∧ ¬ ∃ u r, Certificate !![4] ![2] 2 2 u r := by
  constructor
  · refine ⟨by decide, by decide, ?_, ?_, ?_⟩
    · funext i
      simp [mulVec, dotProduct, Fin.eq_zero i]
    · intro j
      simp [vecMul, dotProduct, Fin.eq_zero j]
    · simp [dotProduct]; decide
  · rintro ⟨u, r, h⟩
    have hd : (2 : ℤ) ∣ r ⬝ᵥ ![2] := by
      simp [dotProduct]
    have hg : Int.gcd (2 : ℤ) (r ⬝ᵥ ![2]) = 2 :=
      Int.natCast_inj.mp ((Int.gcd_eq_left_iff_dvd (by decide)).mpr hd)
    have he := h.order
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl, hg] at he
    contradiction

end Max.TerminalDenominator
