import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDosePower

/-! # A visible column with sufficient local charge

Measure slope and force in units of the starting field. At
precision m test the original visibility and strength. Resolve
the auxiliary chamber at higher precision to control physical time.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseStrong

open Electrostatics Conditioned Resolution.SplitScale Packing.Charts SignSpread EventModel Set
open JointWeakDeleteSpine JointMixedJacobian JointMixedForm JointMixedDetector
open JointMixedRegularTest JointMixedSliceMap JointMixedSliceGain JointMixedTolerance
open JointOrderScale JointOrderDetector JointOrderTest
open JointDosePower
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ}
  {x y : Space} {k : Axis} {c : Chart Space}

def index (m : ℕ) := 2*m+3

def Strong (p : Fin n → Space) (q Q : Fin n → ℝ) (m : ℕ) (x : Space) :=
  tol m * (gap p x * slope p q x) ≤ magnitude p (Q-q) x

theorem of_slope (off : ∀ l, x ≠ p l) (le : tol m * slope p q x ≤ slope p (Q-q) x) :
    Strong p q Q m x := by
  unfold Strong magnitude
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left le (gap_pos off).le).trans (le_max_left ..)

theorem of_field (le : tol m * (gap p x * slope p q x) ≤ ‖field p (Q-q) x‖) :
    Strong p q Q m x := le.trans (le_max_right ..)

def Test (p : Fin n → Space) (q Q : Fin n → ℝ) (k : Axis) (m : ℕ) (x : Space) :=
  Equilibrium p q x ∧ Visible p q Q k m x ∧ Strong p q Q m x

def room (p : Fin n → Space) (q Q : Fin n → ℝ) (k : Axis) (m : ℕ) :=
  zone p q Q k (index m) ∩
    {x | tol m / 256 * (gap p x * slope p q x) < magnitude p (Q-q) x}

theorem expand (live : ∃ i, q i ≠ 0) (h : Test p q Q k m x) :
    Visible p q Q k (index m) x :=
  le_trans (mul_le_mul_of_nonneg_right
    (show tol (index m) ≤ tol m from inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by unfold index; omega)))
    (pow_pos (slope_pos live h.1.1) 3).le) h.2.1

theorem inside (live : ∃ i, q i ≠ 0) (h : Test p q Q k m x) : x ∈ room p q Q k m := by
  have sp := mul_pos (gap_pos h.1.1) (slope_pos live h.1.1)
  refine ⟨JointOrderScale.inside live h.1 (expand live h),lt_of_lt_of_le ?_ h.2.2⟩
  exact mul_lt_mul_of_pos_right (by linarith [pos m]) sp

theorem opened (act : ∃ i, (Q-q) i ≠ 0) (p : Fin n → Space) (k : Axis) (m : ℕ) :
    IsOpen (room p q Q k m) := by
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  have off := hu.1.1.1
  have gc := (RayLayers.gap_cont p).continuousAt (x := u)
  have ct : ContinuousAt (magnitude p (Q-q)) u :=
    (gc.mul (slope_cont off (Q-q))).max (analyticAt_field off (Q-q)).continuousAt.norm
  exact Filter.inter_mem ((JointOrderScale.opened act p k (index m)).mem_nhds hu.1)
    ((continuousAt_const.mul (gc.mul (slope_cont off q))).eventually_lt ct hu.2)

open MvPolynomial

theorem detect (live : ∃ i, q i ≠ 0) (act : ∃ i, (Q-q) i ≠ 0)
    (center : ∃ i, p i = c.center) (k : Axis) (m : ℕ) :
    ∃ A B C : Poly, A.totalDegree + B.totalDegree + C.totalDegree ≤
      JointOrderDetector.size (index m) ∧
      ∀ z : Parameter, let x := Parabolic.point c.center z
      Domain p c x → (∀ i, dist x c.center ≤ 2 * dist x (p i)) →
      let pass := 0 < eval z A ∧ 0 < eval z B ∧ 0 < eval z C
      (Test p q Q k m x → pass) ∧ (pass → x ∈ room p q Q k m) := by
  let d := 77*(precision (index m+1)+55)
  have hd : 2^0 ≤ d := by unfold d; omega
  obtain ⟨P,deg,fit⟩ := JointMixedTolerance.approx (precision (index m+1))
  have ff : Form (200*(d+2)) (fun a => multiplier c d (position c a)^2 *
      forceScore c P p q (index m+1+13) (position c a)) := by
    simpa only [load,sub_self,smul_zero,add_zero] using
      (JointMixedRegularDetector.polynomial c p (aligned q) deg hd (index m+1+13)).1
  obtain ⟨A,da,ea⟩ := freeze c (f := fun x => multiplier c d x^2 * forceScore c P p q
    (index m+1+13) x) ff
  obtain ⟨B,db,eb⟩ := freeze c
    (f := fun x => multiplier c d x^18 * value c P p q (Q-q) k (index m) x)
    (JointOrderDetector.polynomial c p q (Q-q) deg hd k (index m))
  obtain ⟨C,dc,ec⟩ := freeze c (f := fun x => multiplier c d x^2 * test c P p q (Q-q) m x)
    (JointDosePower.polynomial c p q (Q-q) deg hd m)
  refine ⟨A,B,C,?_,?_⟩
  · change _ ≤ 3 * (200*(d+2))
    omega
  intro z w dom close
  have base : gap p w ≤ dist w c.center := by
    obtain ⟨i,eq⟩ := center
    exact (nearest p w i).trans_eq (congrArg (dist w) eq)
  have hi : dist w c.center ≤ 2 * gap p w := by
    obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => dist w (p i)
    rw [gap,e]
    exact close i
  have mp : 0 < multiplier c d w := pow_pos dom.radial _
  dsimp only
  rw [ea,eb,ec,mul_pos_iff_of_pos_left (pow_pos mp _),mul_pos_iff_of_pos_left (pow_pos mp _),
    mul_pos_iff_of_pos_left (pow_pos mp _)]
  have fm := JointOrderTest.force fit dom hi live
  have bm := JointOrderTest.column fit dom base hi live act k
  have cm := correct fit dom base hi live act m
  exact ⟨fun h => ⟨fm.1 h.1,bm.1 (expand live h),cm.1 h.2.2⟩,
    fun h => ⟨⟨fm.2 h.1,bm.2 h.2.1⟩,cm.2 h.2.2⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseStrong
