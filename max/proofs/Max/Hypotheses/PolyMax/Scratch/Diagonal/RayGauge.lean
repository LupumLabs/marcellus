import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySlopeWeight

/-! # Arbitrary finite families of radial scales

Combine three angular entries and one radial reading. A fixed list
of nonnegative lengths is given at each site. The selected label,
length and radial subtraction can vary from point to point. No sign
or magnitude condition on any coefficient is used to choose the list.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayGauge

open Electrostatics RayAdjugate RayLog RayRatio RayCoordinate RayDisplace
open RayCrossover RayCompass

set_option autoImplicit false
noncomputable section

variable {ι : Type} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {B d k : ℝ} (C : Frame p q x) (i : Fin n) (L : Fin n → ι → ℝ) (u : ι)

abbrev Pick (n : ℕ) (ι : Type) := Fin n × Fin 3 × Bool × ι

def chosen : Pick n ι := (i,C.k i,RayDial.slot (coord p x C.k i),u)

def rows (p : Fin n → Space) (q : Fin n → ℝ) (L : Fin n → ι → ℝ)
    (a : Pick n ι) : Axis → Frac
  | none => RayDial.measure (p a.1) a.2.1 a.2.2.1 (L a.1 a.2.2.2)
  | some j => table p q ((a.1,j),(a.1,a.2.1))

def gain (d : ℝ) := RayDial.gain |coord p x C.k i| d

theorem lower (h : 0 ≤ d) : tail (dist x (p i)) d ≤ 8 * gain C i d := by
  apply RayDial.bound (abs_pos.mpr (C.nz i)) h (upper C i)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs]
  linarith only [RayCoordinate.lower C i,sq_nonneg (coord p x C.k i)]

theorem legal (live : q i ≠ 0) (h : 0 ≤ L i u) (j : Axis) :
    Valid (rows p q L (chosen C i u) j) x := by
  cases j with
  | none => exact RayDial.legal (RayCompass.signed C i) h
  | some j => exact side_ok C i live j

theorem derivative (h : 0 ≤ L i u) (v : Space) :
    fderiv ℝ (read (rows p q L (chosen C i u) none)) x v = gain C i (L i u) * rate C i v := by
  have a := RayDial.derivative (RayCompass.signed C i) h v
  change _ = RayDial.gain (RayDial.sign _ * coord p x C.k i) _ * rate C i v at a
  rw [RayDial.signed] at a
  exact a

def column (d k : ℝ) : Axis → Space
  | none => (gain C i d)⁻¹ • diff p q x i k
  | some h => fderiv ℝ (field p q) x (coord p x C.k i • basis h)

theorem control (h : 0 ≤ d) (b : 0 ≤ B)
    (low : ‖diff p q x i k‖ ≤ 524288 * tail (dist x (p i)) d * B) :
    gain C i d • column C i d k none = diff p q x i k ∧
      ‖column C i d k none‖ ≤ 4194304 * B := by
  apply divide (RayDial.nonneg (abs_nonneg _) h) (by positivity)
  change _ ≤ gain C i d * (4194304 * B)
  linarith only [low,mul_le_mul_of_nonneg_right (lower C i h) b]

theorem bounded (h : 0 ≤ d) (b : 0 ≤ B)
    (low : ‖diff p q x i k‖ ≤ 524288 * tail (dist x (p i)) d * B)
    (side : ∀ v, ‖v‖ ≤ dist x (p i) → ‖fderiv ℝ (field p q) x v‖ ≤ 4194304 * B)
    (j : Axis) : ‖column C i d k j‖ ≤ 4194304 * B := by
  cases j with
  | none => exact (control C i h b low).2
  | some j =>
    refine side _ ?_
    rw [norm_smul,Real.norm_eq_abs,basis,OrthonormalBasis.norm_eq_one,mul_one]
    exact upper C i

theorem lift (live : q i ≠ 0) (h : 0 ≤ L i u) (b : 0 ≤ B)
    (low : ‖diff p q x i k‖ ≤ 524288 * tail (dist x (p i)) (L i u) * B) (v : Space) :
    fderiv ℝ (field p q) x v - rate C i v • k • field p q x =
      ∑ j, fderiv ℝ (read (rows p q L (chosen C i u) j)) x v •
        column C i (L i u) k j := by
  have a := congrArg (fderiv ℝ (field p q) x) (recover C i live v)
  rw [map_sum,map_sub,map_smul] at a
  simp only [map_smul] at a
  rw [Fintype.sum_option,derivative C i L u h,mul_comm (gain C i _),mul_smul,
    (control C i h b low).1]
  change _ = _ + ∑ j, ds C i j v • fderiv ℝ (field p q) x (coord p x C.k i • basis j)
  simp only [map_smul]
  rw [a,diff,smul_sub]
  abel

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayGauge
