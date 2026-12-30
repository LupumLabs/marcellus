import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Additive

/-! # Rational projection pullback on a three-dimensional integer cube

Clearing denominators and the common gcd turns every nonzero rational form on
the projected plane into a primitive integer form on the original cube. Its
image has exactly the same cardinality. A failed width test therefore produces
a short orthogonal relation by the library's cube projection estimate.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Pullback

open Triangle Orbit Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

abbrev Triple := Fin 3 → ℤ

abbrev Index := ℕ × ℕ × ℕ

def Orthogonal (a c : Triple) : Prop := a 0 * c 0 + a 1 * c 1 + a 2 * c 2 = 0

def pull (c : Triple) (v : Point) : Fin 3 → ℚ :=
  ![v.1, v.2, -(v.1 * (c 0 : ℚ) + v.2 * (c 1 : ℚ)) / (c 2 : ℚ)]

variable {c a : Triple} {v : Point} {q D : ℕ}

theorem integral (v : Fin 3 → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ b : Triple, ∀ i, (d : ℚ) * v i = (b i : ℚ) := by
  let d := ∏ i, (v i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (v i).den_pos
  have h (i : Fin 3) : ∃ b : ℤ, (d : ℚ) * v i = b := by
    have div : (v i).den ∣ d := Finset.dvd_prod_of_mem (fun j => (v j).den) (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := div
    refine ⟨k * (v i).num, ?_⟩
    rw [hk, mul_comm (v i).den]
    push_cast
    rw [mul_assoc, Rat.den_mul_eq_num]
  choose b hb using h
  exact ⟨d, hd, b, hb⟩

theorem primitive {b : Triple} (hb : b ≠ 0) :
    ∃ a : Triple, IsPrimitive3 a ∧ ∃ g : ℕ, 0 < g ∧ ∀ i, b i = g * a i := by
  let g := Nat.gcd (b 0).natAbs (Nat.gcd (b 1).natAbs (b 2).natAbs)
  have hg : 0 < g := by
    by_contra! h
    have z := Nat.eq_zero_of_le_zero h
    simp only [g, Nat.gcd_eq_zero_iff, Int.natAbs_eq_zero] at z
    exact hb (by ext i; fin_cases i <;> simp [z.1, z.2.1, z.2.2])
  have div (i : Fin 3) : (g : ℤ) ∣ b i := by
    rw [Int.natCast_dvd]
    fin_cases i
    · exact Nat.gcd_dvd_left ..
    · exact (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..)
    · exact (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)
  choose a ha using div
  refine ⟨a, ?_, g, hg, ha⟩
  have e : g = Nat.gcd (b 0).natAbs (Nat.gcd (b 1).natAbs (b 2).natAbs) := rfl
  rw [ha 0, ha 1, ha 2, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
    Int.natAbs_natCast, Nat.gcd_mul_left, Nat.gcd_mul_left] at e
  exact Nat.eq_of_mul_eq_mul_left hg (e.symm.trans (Nat.mul_one _).symm)

/-- Primitive representation up to a strictly positive rational scale. -/
theorem normalize {x : Fin 3 → ℚ} (hx : x ≠ 0) :
    ∃ a : Triple, IsPrimitive3 a ∧ ∃ w : ℚ, 0 < w ∧ ∀ i, x i = w * (a i : ℚ) := by
  obtain ⟨d, hd, b, hb⟩ := integral x
  have dn : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have bn : b ≠ 0 := by
    intro e
    apply hx
    ext i
    have g := hb i
    rw [e, Pi.zero_apply, Int.cast_zero] at g
    exact (mul_eq_zero.mp g).resolve_left dn
  obtain ⟨a, h, g, hg, ha⟩ := primitive bn
  refine ⟨a, h, (g : ℚ) / d, by positivity, fun i => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff dn, mul_comm, hb, ha]
  push_cast
  rfl

theorem realize (hc : c 2 ≠ 0) (hv : v ≠ 0) :
    ∃ a : Triple, IsPrimitive3 a ∧ Orthogonal a c ∧
      ∃ w : ℚ, 0 < w ∧ ∀ i, linear v (phiMap c i) = w * (dotCube a i : ℚ) := by
  have hn : pull c v ≠ 0 := fun h =>
    hv (Prod.ext (congrFun h 0) (congrFun h 1))
  obtain ⟨a, ha, w, hw, e⟩ := normalize hn
  have h₂ : (c 2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  refine ⟨a, ha, ?_, w, hw, fun i => ?_⟩
  · apply Int.cast_injective (α := ℚ)
    push_cast
    apply mul_left_cancel₀ hw.ne'
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← e, ← e, ← e]
    simp [pull, h₂]
  unfold dotCube
  push_cast
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← e, ← e, ← e]
  simp only [linear, phiMap, pull, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp
  ring

theorem projection (hc : c 2 ≠ 0) (hv : v ≠ 0) :
    ∃ a : Triple, IsPrimitive3 a ∧ Orthogonal a c ∧ ∀ q,
      (((cubeSet q).image (phiMap c)).image (linear v)).card =
        ((cubeSet q).image (dotCube a)).card := by
  obtain ⟨a, ha, orth, w, hw, e⟩ := realize hc hv
  let m (y : ℤ) := w * (y : ℚ)
  have inj : Function.Injective m :=
    fun _ _ h => Int.cast_injective (mul_left_cancel₀ hw.ne' h)
  have eq : linear v ∘ phiMap c = m ∘ dotCube a := funext e
  refine ⟨a, ha, orth, fun q => ?_⟩
  rw [Finset.image_image, eq, ← Finset.image_image, Finset.card_image_of_injective _ inj]

/-- Exactly the middle projection test. A short relation is the only alternative. -/
theorem alternative (hc : c 2 ≠ 0) (hd : D < q * q) :
    Wide ((cubeSet q).image (phiMap c)) D ∨
      ∃ a, IsPrimitive3 a ∧ Orthogonal a c ∧ vecInfNorm a * q ≤ D := by
  by_cases h : Wide ((cubeSet q).image (phiMap c)) D
  · exact Or.inl h
  unfold Wide at h
  push Not at h
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨a, ha, orth, eq⟩ := projection hc hv
  rw [eq] at h
  exact Or.inr ⟨a, ha, orth, cube_projection_short_relation q D a ha h hd⟩

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Pullback
