import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegularTest

/-! # Two polynomial inequalities for the regular part of the transfer -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegularDetector

open Electrostatics Conditioned Packing.Charts SignSpread EventModel Set
open JointWeakDeleteSpine JointMixedJacobian JointMixedForm JointMixedDetector
open JointMixedRegularTest JointMixedTube

set_option autoImplicit false
noncomputable section

variable {n k m b : ℕ} {P : Polynomial ℝ} (c : Chart Space) (p : Fin n → Space)
  {q Q : Fin n → ℝ}

private theorem force_eq (δ r s M : ℝ) (v : Space) :
    (δ/8*r*(M*s))^2 - (∑ j, (M*v j)^2) = M^2 * ((δ/8*r*s)^2 - ‖v‖^2) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs,mul_pow,← Finset.mul_sum]
  ring

private theorem det_eq (δ s M : ℝ) (A : Mat) :
    (M^3 • A).det^2 - (δ/16*(M*s)^3*M^6)^2 = M^18 * (A.det^2 - (δ/16*s^3)^2) := by
  rw [Matrix.det_smul]
  simp only [Axis,Fintype.card_fin]
  ring

theorem polynomial (sign : Aligned q Q) (deg : P.natDegree ≤ k) (hb : 2^b ≤ k) (m : ℕ) :
    Form (200*(k+2)) (fun a => multiplier c k (position c a)^2 *
      forceScore c P p (load q Q (clock b (a none))) m (position c a)) ∧
    Form (200*(k+2)) (fun a => multiplier c k (position c a)^18 *
      detScore c P p (load q Q (clock b (a none))) m (position c a)) := by
  have s := mass c p sign deg hb
  have r : Form 2 (fun a => dist (position c a) c.center) := Form.spatial (Degree.radial _)
  have fm : Form ((2*k+4)*2) (fun a => multiplier c k (position c a)) := r.pow _
  have v := Form.sum (u := fun j a => (multiplier c k (position c a) *
      vector c P p (load q Q (clock b (a none))) (position c a) j)^2)
    Finset.univ fun j _ => (force c p q Q deg hb j).pow 2
  have d := Form.determinant (fun a => multiplier c k (position c a)^3 •
    matrixAt c P p (load q Q (clock b (a none))) (position c a)) (entries c p q Q deg hb)
  have a := (((r.scale (tol (depth m)/8)).mul s).pow 2).mono (show _ ≤ 200*(k+2) by omega)
  have j := (d.pow 2).mono (show _ ≤ 200*(k+2) by omega)
  have t := ((((s.pow 3).scale (tol m/16)).mul (fm.pow 6)).pow 2).mono
    (show _ ≤ 200*(k+2) by omega)
  exact ⟨(a.sub (v.mono (by omega))).congr fun _ _ => force_eq ..,
    (j.sub t).congr fun _ _ => det_eq ..⟩

theorem detects [NeZero n] (sign : Aligned q Q) (live : ActiveLine q Q) (m : ℕ) :
    JointMixedSandwich.Detects p (JointMixedTraverse.pull (turns m) (visible p q Q m))
      (JointMixedTraverse.pull (turns m) (channel p q Q m))
      (2 * JointMixedDetector.degree (depth m) + 2*2^turns m) := by
  apply JointMixedTube.detect (fun _ h => ⟨h.1,h.2.1.1⟩)
  intro c _
  have hb : 2^turns m ≤ 77*(depth m + 55) := by
    unfold depth scaleBits
    have := allowed m
    omega
  obtain ⟨P,deg,fit⟩ := JointMixedTolerance.approx (depth m)
  obtain ⟨⟨R,f,rf⟩,⟨S,g,sg⟩⟩ := polynomial c p sign deg hb m
  refine ⟨R,S,by rw [two_mul]; exact Nat.add_le_add f g,fun a ha ht dom close => ?_⟩
  have pos : 0 < multiplier c (77*(depth m+55)) (position c a) := pow_pos dom.radial _
  rw [rf a ⟨ha.1.le,ha.2.le⟩,sg a ⟨ha.1.le,ha.2.le⟩,mul_pos_iff_of_pos_left (pow_pos pos _),
    mul_pos_iff_of_pos_left (pow_pos pos _)]
  obtain ⟨yes,no⟩ := comparison (m := m) fit dom close (live _ ht)
  exact ⟨fun h => yes h.2,fun h => ⟨ht,no h⟩⟩

theorem separated :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ},
      Aligned q Q → ActiveLine q Q → ∀ (m : ℕ) (T : Finset (ℝ × Space)),
        (∀ w ∈ T, w ∈ visible p q Q m) →
        InjOn (connectedComponentIn (channel p q Q m)) (T : Set (ℝ × Space)) →
        T.card ≤ K*n*(m+1)^3 := by
  obtain ⟨K,pay⟩ := JointMixedTube.cubic
  refine ⟨K*3400000^4,?_⟩
  intro n _ p q Q sign live m T mem sep
  have b : 2*JointMixedDetector.degree (depth m)+2*2^turns m+6 ≤ 3400000*(m+1) := by
    unfold JointMixedDetector.degree depth scaleBits
    have := allowed m
    omega
  exact pay (fun _ h => h.1) (fun _ h => h.1) (inside live) (detects p sign live m) b T mem sep

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegularDetector
