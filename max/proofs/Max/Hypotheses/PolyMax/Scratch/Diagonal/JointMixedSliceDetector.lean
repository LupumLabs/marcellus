import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceComparison
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegularDetector

/-! # Count the sections with a time column using four polynomial variables -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceDetector

open Electrostatics Conditioned Packing.Charts SignSpread EventModel Set
open JointWeakDeleteSpine JointMixedJacobian JointMixedForm JointMixedDetector
open JointMixedRegularTest JointMixedTube JointMixedSliceMap JointMixedSliceSpeed
open JointMixedSliceGain JointMixedSliceChannel JointMixedSliceScore JointMixedSliceComparison

set_option autoImplicit false
noncomputable section

variable {n d l : ℕ} {P : Polynomial ℝ} (c : Chart Space) (p : Fin n → Space)
  {q Q : Fin n → ℝ}

private theorem clear (k : Axis) (m : ℕ) (r w M : ℝ) (v : Space) (A : Mat) :
    (M^3 • replace k A v).det^2 -
        (tol m/64*(M*w)^2*M^6)^2 * ((r*(M*w))^2 + ∑ j, (M*v j)^2) =
      M^18 * JointMixedSliceScore.score k m r w v A := by
  rw [JointMixedSliceScore.score,Matrix.det_smul,EuclideanSpace.norm_sq_eq]
  simp only [Axis,Fintype.card_fin,Real.norm_eq_abs,sq_abs,mul_pow,← Finset.mul_sum]
  ring

theorem column (b : Fin n → ℝ) (deg : P.natDegree ≤ d) (hl : 2^l ≤ d) (i : Axis) :
    Form (11*d+10) (fun a => multiplier c d (position c a) *
      (room (clock l (a none)) • vector c P p b (position c a) : Space) i) := by
  have t : Form (2^l+2^l) (fun a => room (clock l (a none))) :=
    (Form.timing l).mul (((Form.const 1).mono (Nat.zero_le _)).sub (Form.timing l))
  refine ((t.mul (force c p b b deg hl i)).mono (by omega)).congr fun a _ => ?_
  simp only [load,sub_self,smul_zero,add_zero,PiLp.smul_apply,smul_eq_mul,mul_left_comm]

theorem polynomial (sign : Aligned q Q) (deg : P.natDegree ≤ d) (hl : 2^l ≤ d) (k : Axis) (m : ℕ) :
    Form (200*(d+2)) (fun a => multiplier c d (position c a)^18 *
      value c P p (load q Q (clock l (a none))) (Q-q) k m (position c a) (room (clock l (a none)))) := by
  let M (a : Params) := multiplier c d (position c a)
  let u (a : Params) := room (clock l (a none)) • vector c P p (Q-q) (position c a)
  let A (a : Params) := matrixAt c P p (load q Q (clock l (a none))) (position c a)
  have s := mass c p sign deg hl
  have r : Form 2 (fun a => dist (position c a) c.center) := Form.spatial (Degree.radial _)
  have b : Form ((2*d+4)*2) M := r.pow _
  have v (i) : Form (11*d+10) (fun a => M a * (u a) i) := column c p _ deg hl i
  have sq := Form.sum (u := fun j a => (M a * (u a) j)^2)
    Finset.univ fun j _ => (v j).pow 2
  have entry (i j) : Form (25*d+36) (fun a => (M a^3 • replace k (A a) (u a)) i j) := by
    by_cases e : j = k
    · subst j
      refine (((b.pow 2).mul (v i)).mono (by omega)).congr fun a _ => ?_
      rw [Matrix.smul_apply,smul_eq_mul,replace,Matrix.updateCol_self]
      ring
    refine (entries c p q Q deg hl i j).congr fun a _ => ?_
    rw [Matrix.smul_apply,Matrix.smul_apply,replace,Matrix.updateCol_ne e]
  have det := Form.determinant _ entry
  have norm := (((r.mul s).pow 2).mono (show _ ≤ 2*(11*d+10) by omega)).add sq
  have test := (((s.pow 2).scale (tol m/64)).mul (b.pow 6)).pow 2
  have first := (det.pow 2).mono (show _ ≤ 200*(d+2) by omega)
  exact (first.sub ((test.mul norm).mono (by omega))).congr fun _ _ => clear ..

theorem detects [NeZero n] (sign : Aligned q Q) (live : ActiveLine q Q) (k : Axis) (m : ℕ) :
    JointMixedSandwich.Detects p (JointMixedTraverse.pull (turns m) (hits p q Q k m))
      (JointMixedTraverse.pull (turns m) (sectionTube p q Q k m))
      (2 * JointMixedDetector.degree (precision m) + 2*2^turns m) := by
  apply JointMixedTube.detect (fun _ h => ⟨h.1,h.2.1.1⟩)
  intro c center
  have hl : 2^turns m ≤ 77*(precision m + 55) := by
    unfold precision
    have := allowed m
    omega
  obtain ⟨P,deg,fit⟩ := JointMixedTolerance.approx (precision m)
  obtain ⟨R,f,rf⟩ := (JointMixedRegularDetector.polynomial c p sign deg hl (m+13)).1
  obtain ⟨S,g,sg⟩ := polynomial c p sign deg hl k m
  refine ⟨R,S,by rw [two_mul]; exact Nat.add_le_add f g,fun a ha ht dom close => ?_⟩
  have pos : 0 < multiplier c (77*(precision m+55)) (position c a) := pow_pos dom.radial _
  rw [rf a ⟨ha.1.le,ha.2.le⟩,sg a ⟨ha.1.le,ha.2.le⟩,mul_pos_iff_of_pos_left (pow_pos pos _),
    mul_pos_iff_of_pos_left (pow_pos pos _)]
  obtain ⟨yes,no⟩ := JointMixedSliceComparison.comparison (m := m) fit dom center close (live _ ht)
    (room_bounds ht).1 (budget sign ht _ _) k
  exact ⟨fun h => yes h.2,fun h => ⟨ht,no h⟩⟩

theorem separated :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ},
      Aligned q Q → ActiveLine q Q → ∀ (k : Axis) (m : ℕ) (T : Finset Point),
        (∀ w ∈ T, w ∈ hits p q Q k m) →
        InjOn (connectedComponentIn (sectionTube p q Q k m)) (T : Set Point) →
        T.card ≤ K*n*(m+1)^3 := by
  obtain ⟨K,pay⟩ := JointMixedTube.cubic
  refine ⟨K*4200000^4,?_⟩
  intro n _ p q Q sign live k m T mem sep
  have b : 2*JointMixedDetector.degree (precision m)+2*2^turns m+6 ≤ 4200000*(m+1) := by
    unfold JointMixedDetector.degree precision
    have := allowed m
    omega
  exact pay (fun _ h => h.1) (fun _ h => h.1) (JointMixedSliceChannel.subset live)
    (detects p sign live k m) b T mem sep

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceDetector
