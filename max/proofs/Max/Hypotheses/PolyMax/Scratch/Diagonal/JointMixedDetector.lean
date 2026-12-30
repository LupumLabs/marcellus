import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedForm

/-! # One test polynomial over a whole transfer

With M the positive chart multiplier, clear the field and unsigned
slope by M and the spatial Jacobian entries by M³. Multiply the
joint test by M¹⁸. The degree is linear in precision and independent
of the number and separation of sites. This remains true for a
polynomial time change of degree at most the kernel precision.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDetector

open Electrostatics Conditioned Packing.Charts SignSpread EventModel Parabolic
open JointWeakDeleteSpine JointMixedForm JointMixedJacobian JointMixedTolerance

set_option autoImplicit false
noncomputable section

variable {n m b : ℕ} {P : Polynomial ℝ} (c : Chart Space) (p : Fin n → Space)
  {q Q : Fin n → ℝ}

def position (c : Chart Space) (a : Params) := point c.center (space a)

theorem mass (sign : Aligned q Q) (deg : P.natDegree ≤ m) (hb : 2^b ≤ m) :
    Form (9*m+8) (fun a => multiplier c m (position c a) *
      unsigned c P p (load q Q (clock b (a none))) (position c a)) := by
  have h := Form.sum (u := fun i a =>
      |load q Q (clock b (a none)) i| * (multiplier c m (position c a) * kernel c P (p i) (position c a)))
    Finset.univ fun i _ => (Form.absolute sign b i).mul (Form.spatial (degree_kernel c P deg (p i)))
  refine (h.mono (by omega)).congr fun a _ => ?_
  rw [unsigned, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm ..

theorem force (q Q : Fin n → ℝ) (deg : P.natDegree ≤ m) (hb : 2^b ≤ m) (j : Axis) :
    Form (9*m+10) (fun a => multiplier c m (position c a) *
      vector c P p (load q Q (clock b (a none))) (position c a) j) := by
  have h := Form.sum (u := fun i a =>
      load q Q (clock b (a none)) i * (multiplier c m (position c a) * kernel c P (p i) (position c a)) *
        (position c a - p i) j) Finset.univ fun i _ =>
      ((Form.strength q Q b i).mul (Form.spatial (degree_kernel c P deg (p i)))).mul
        (Form.spatial (EventGeometry.displacement c.center (p i) j))
  refine (h.mono (by omega)).congr fun a _ => ?_
  simp only [vector, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem entries (q Q : Fin n → ℝ) (deg : P.natDegree ≤ m) (hb : 2^b ≤ m) (j k : Axis) :
    Form (25*m+36) (fun a => (multiplier c m (position c a) ^ 3 •
      matrixAt c P p (load q Q (clock b (a none))) (position c a)) j k) := by
  have h := Form.sum (u := fun i a =>
      load q Q (clock b (a none)) i * (multiplier c m (position c a)^3 * EventTrial.trial c P p (position c a) i) *
        tidal (position c a) (p i) j k) Finset.univ fun i _ =>
      ((Form.strength q Q b i).mul (Form.spatial (EventTrial.cleared c p deg i))).mul
        (Form.spatial (EventGeometry.tide c.center (p i) j k))
  refine (h.mono (by omega)).congr fun a _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, matrixAt, estimate, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem clear (τ r s M : ℝ) (v : Space) (A : Mat) :
    (τ / 16 * r * (M*s)^3 * (M^6))^2 -
      (∑ j, (M * v j)^2) * (M*s)^4 * (M^6)^2 - (r * (M^3 • A).det)^2 =
      M^18 * JointMixedTolerance.score τ r s v A.det := by
  rw [JointMixedTolerance.score, Matrix.det_smul, mul_pow ‖v‖, EuclideanSpace.norm_sq_eq]
  simp only [Axis, Fintype.card_fin, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
  ring

theorem polynomial (sign : Aligned q Q) (deg : P.natDegree ≤ m) (hb : 2^b ≤ m) (τ : ℝ) :
    Form (200*(m+2)) (fun a => multiplier c m (position c a)^18 *
      value c P p (load q Q (clock b (a none))) τ (position c a)) := by
  have s := mass c p sign deg hb
  have r : Form 2 (fun a => dist (position c a) c.center) := Form.spatial (Degree.radial _)
  have fm : Form ((2*m+4)*2) (fun a => multiplier c m (position c a)) := r.pow _
  have v := Form.sum (u := fun j a => (multiplier c m (position c a) *
      vector c P p (load q Q (clock b (a none))) (position c a) j)^2)
    Finset.univ fun j _ => (force c p q Q deg hb j).pow 2
  have d := Form.determinant (fun a => multiplier c m (position c a)^3 •
    matrixAt c P p (load q Q (clock b (a none))) (position c a)) (entries c p q Q deg hb)
  have h := ((((r.scale (τ/16)).mul (s.pow 3)).mul (fm.pow 6)).pow 2).mono
    (show _ ≤ 200*(m+2) by omega)
  have k := ((v.mul (s.pow 4)).mul ((fm.pow 6).pow 2)).mono (show _ ≤ 200*(m+2) by omega)
  have l := ((r.mul d).pow 2).mono (show _ ≤ 200*(m+2) by omega)
  exact ((h.sub k).sub l).congr fun _ _ => clear ..

def degree (L : ℕ) := 200 * (77*(L+55)+2)

theorem test [NeZero n] (sign : Aligned q Q)
    (active : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ i, load q Q t i ≠ 0) (ctr : ∃ i, p i = c.center)
    (L : ℕ) (hb : 2^b ≤ 77*(L+55)) : ∃ R : MvPolynomial Coord ℝ, R.totalDegree ≤ degree L ∧
      ∀ a : Params, a none ∈ Set.Ioo (0:ℝ) 1 → clock b (a none) ∈ Set.Ioo (0:ℝ) 1 →
        Domain p c (position c a) → (∀ i, dist (position c a) c.center ≤ 2 * dist (position c a) (p i)) →
        (position c a ∈ near p (load q Q (clock b (a none))) (((2:ℝ)^L)⁻¹ / 1024) →
          0 < MvPolynomial.eval a R) ∧
        (0 < MvPolynomial.eval a R → position c a ∈ near p (load q Q (clock b (a none))) ((2:ℝ)^L)⁻¹) := by
  obtain ⟨P,deg,fit⟩ := approx L
  obtain ⟨R,d,ev⟩ := polynomial c p sign deg hb ((2:ℝ)^L)⁻¹
  refine ⟨R,d,fun a ha ht g close => ?_⟩
  have pos : 0 < multiplier c (77*(L+55)) (position c a) := pow_pos g.radial _
  rw [ev a ⟨ha.1.le,ha.2.le⟩,mul_pos_iff_of_pos_left (pow_pos pos _)]
  exact comparison fit g ctr close (active _ ht)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDetector
