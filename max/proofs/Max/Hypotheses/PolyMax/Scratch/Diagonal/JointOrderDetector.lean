import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderTest
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceFreeze

/-! # Three polynomial tests in three spatial parameters

Test the original force once and the two signed transfer columns
separately. Repeating the same column gives the single-transfer test.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderDetector

open Electrostatics Conditioned Packing.Charts SignSpread EventModel Set MvPolynomial
open JointWeakDeleteSpine JointMixedJacobian JointMixedForm JointMixedDetector
open JointMixedRegularTest JointMixedSliceMap JointMixedSliceGain JointOrderScale
open JointOrderTest

set_option autoImplicit false
noncomputable section

variable {n d m : ℕ} {P : Polynomial ℝ} (c : Chart Space) (p : Fin n → Space)
  {q Q R : Fin n → ℝ}

private theorem clear (k : Axis) (m : ℕ) (r w a M : ℝ) (v : Space) (A : Mat) :
    (M^3 • replace k A v).det^2 -
        (tol m/64*(M*w)^2*M^6)^2 * ((r*(M*a))^2 + ∑ j, (M*v j)^2) =
      M^18 * score k m r w a v A := by
  rw [JointOrderTest.score,Matrix.det_smul,EuclideanSpace.norm_sq_eq]
  simp only [Axis,Fintype.card_fin,Real.norm_eq_abs,sq_abs,mul_pow,← Finset.mul_sum]
  ring

theorem aligned (q : Fin n → ℝ) : JointMixedForm.Aligned q q :=
  fun i => (le_total 0 (q i)).imp (fun h => ⟨h,h⟩) (fun h => ⟨h,h⟩)

theorem polynomial (q b : Fin n → ℝ) (deg : P.natDegree ≤ d) (hd : 2^0 ≤ d)
    (k : Axis) (m : ℕ) :
    Form (200*(d+2)) (fun a => multiplier c d (position c a)^18 *
      value c P p q b k m (position c a)) := by
  let M (a : Params) := multiplier c d (position c a)
  let u (a : Params) := vector c P p b (position c a)
  let A (a : Params) := matrixAt c P p q (position c a)
  have fixed (q : Fin n → ℝ) : Form (9*d+8) (fun a => M a * unsigned c P p q (position c a)) := by
    simpa only [load,sub_self,smul_zero,add_zero] using mass c p (aligned q) deg hd
  have r : Form 2 (fun a => dist (position c a) c.center) := Form.spatial (Degree.radial _)
  have bm : Form ((2*d+4)*2) M := r.pow _
  have v (i) : Form (9*d+10) (fun a => M a * (u a) i) := by
    simpa only [load,sub_self,smul_zero,add_zero] using JointMixedDetector.force c p b b deg hd i
  have sq := Form.sum (u := fun j a => (M a * (u a) j)^2)
    Finset.univ fun j _ => (v j).pow 2
  have entry (i j) : Form (25*d+36) (fun a => (M a^3 • replace k (A a) (u a)) i j) := by
    by_cases e : j = k
    · subst j
      refine (((bm.pow 2).mul (v i)).mono (by omega)).congr fun a _ => ?_
      rw [Matrix.smul_apply,smul_eq_mul,replace,Matrix.updateCol_self]
      ring
    refine (entries c p q q deg hd i j).congr fun a _ => ?_
    simp only [load,sub_self,smul_zero,add_zero,Matrix.smul_apply,replace,Matrix.updateCol_ne e]
    rfl
  have det := Form.determinant _ entry
  have norm := (((r.mul (fixed b)).pow 2).mono (show _ ≤ 2*(9*d+10) by omega)).add sq
  have test := ((((fixed q).pow 2).scale (tol m/64)).mul (bm.pow 6)).pow 2
  have first := (det.pow 2).mono (show _ ≤ 200*(d+2) by omega)
  exact (first.sub ((test.mul norm).mono (by omega))).congr fun _ _ => clear ..

abbrev Poly := MvPolynomial (Fin 3) ℝ

theorem freeze {f : Space → ℝ} (h : Form d (fun a => f (position c a))) :
    ∃ A : Poly, A.totalDegree ≤ d ∧ ∀ z, eval z A = f (Parabolic.point c.center z) := by
  obtain ⟨R,deg,test⟩ := h
  obtain ⟨A,da,ev⟩ := JointSliceFreeze.freeze R 0
  exact ⟨A,da.trans deg,fun z => (ev z).trans (test (pack (0,z)) ⟨le_rfl,zero_le_one⟩)⟩

variable [NeZero n]

def Witness (p : Fin n → Space) (q Q R : Fin n → ℝ) (k : Axis) (m : ℕ) (x : Space) :=
  Equilibrium p q x ∧ Visible p q Q k m x ∧ Visible p q R k m x

def chamber (p : Fin n → Space) (q Q R : Fin n → ℝ) (k : Axis) (m : ℕ) :=
  zone p q Q k m ∩ zone p q R k m

def size (m : ℕ) := 3 * JointMixedDetector.degree (precision (m+1))

theorem detect (live : ∃ i, q i ≠ 0) (a : ∃ i, (Q-q) i ≠ 0) (b : ∃ i, (R-q) i ≠ 0)
    (center : ∃ i, p i = c.center) (k : Axis) (m : ℕ) :
    ∃ A B C : Poly, A.totalDegree + B.totalDegree + C.totalDegree ≤ size m ∧
      ∀ z : Parameter, let x := Parabolic.point c.center z
      Domain p c x → (∀ i, dist x c.center ≤ 2 * dist x (p i)) →
      let pass := 0 < eval z A ∧ 0 < eval z B ∧ 0 < eval z C
      (Witness p q Q R k m x → pass) ∧ (pass → x ∈ chamber p q Q R k m) := by
  let d := 77*(precision (m+1)+55)
  have hd : 2^0 ≤ d := by unfold d; omega
  obtain ⟨P,deg,fit⟩ := JointMixedTolerance.approx (precision (m+1))
  have ff : Form (200*(d+2)) (fun a => multiplier c d (position c a)^2 *
      forceScore c P p q (m+1+13) (position c a)) := by
    simpa only [load,sub_self,smul_zero,add_zero] using
      (JointMixedRegularDetector.polynomial c p (aligned q) deg hd (m+1+13)).1
  obtain ⟨A,da,ea⟩ := freeze c (f := fun x => multiplier c d x^2 * forceScore c P p q (m+1+13) x) ff
  have get (v : Fin n → ℝ) := freeze c
    (f := fun x => multiplier c d x^18 * value c P p q v k m x) (polynomial c p q v deg hd k m)
  obtain ⟨B,db,eb⟩ := get (Q-q)
  obtain ⟨C,dc,ec⟩ := get (R-q)
  refine ⟨A,B,C,?_,?_⟩
  · change _ ≤ 3 * (200*(d+2))
    omega
  intro z x dom close
  have base : Resolution.SplitScale.gap p x ≤ dist x c.center := by
    obtain ⟨i,eq⟩ := center
    exact (Resolution.SplitScale.nearest p x i).trans_eq (congrArg (dist x) eq)
  have hi : dist x c.center ≤ 2 * Resolution.SplitScale.gap p x := by
    obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => dist x (p i)
    rw [Resolution.SplitScale.gap,e]
    exact close i
  have pos : 0 < multiplier c d x := pow_pos dom.radial _
  dsimp only
  rw [ea,eb,ec,mul_pos_iff_of_pos_left (pow_pos pos _),mul_pos_iff_of_pos_left (pow_pos pos _),
    mul_pos_iff_of_pos_left (pow_pos pos _)]
  have fm := JointOrderTest.force fit dom hi live
  have bm := JointOrderTest.column fit dom base hi live a k
  have cm := JointOrderTest.column fit dom base hi live b k
  exact ⟨fun h => ⟨fm.1 h.1,bm.1 h.2.1,cm.1 h.2.2⟩,fun h =>
    ⟨⟨fm.2 h.1,bm.2 h.2.1⟩,fm.2 h.1,cm.2 h.2.2⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderDetector
