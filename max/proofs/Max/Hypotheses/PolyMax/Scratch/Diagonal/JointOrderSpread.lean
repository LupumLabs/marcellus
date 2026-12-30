import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderCharge

/-! # A quantitative test for four signed transfer directions

A budget B represents each signed coordinate vector as a nonnegative
combination of the four columns with sum of coefficients at most B.
Only a single sign of each coordinate vector will be needed. Bounds
use the full Jacobian through the sum of squares of its nine entries.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderSpread

open Electrostatics SignSpread EventModel EventPhysical JointMixedLinear JointMixedSliceMap
open scoped Matrix

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {V : Fin 4 → Space} {B D : ℝ} {A : Mat} {k : Axis}

def axis (k : Axis) := EuclideanSpace.single k (1:ℝ)

def Represents (V : Fin 4 → Space) (B : ℝ) (u : Space) :=
  ∃ w : Fin 4 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ B ∧ ∑ i, w i • V i = u

def Surrounds (V : Fin 4 → Space) (B : ℝ) :=
  ∀ k, Represents V B (axis k) ∧ Represents V B (-axis k)

def read (A : Mat) (k : Axis) : Space →ₗ[ℝ] ℝ where
  toFun u := A.cramer (fun i => u i) k
  map_add' v w := by
    change A.cramer ((fun i => v i) + (fun i => w i)) k = _
    rw [map_add]
    rfl
  map_smul' c v := by
    change A.cramer (c • (fun i => v i)) k = _
    rw [map_smul]
    rfl

theorem read_eq (A : Mat) (k : Axis) (u : Space) : read A k u = (replace k A u).det :=
  A.cramer_apply _ k

theorem lower {f : Space →ₗ[ℝ] ℝ} {u : Space} (rep : Represents V B u)
    (nn : 0 ≤ D) (h : ∀ i, -D ≤ f (V i)) : -(B*D) ≤ f u := by
  obtain ⟨w,nonneg,sum,rfl⟩ := rep
  rw [map_sum]
  calc
    _ ≤ -((∑ i, w i)*D) := neg_le_neg (mul_le_mul_of_nonneg_right sum nn)
    _ = ∑ i, w i * -D := by rw [← Finset.sum_mul,mul_neg]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [map_smul,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h i) (nonneg i)

def target (c : ℝ) (k : Axis) := if 0 ≤ c then axis k else -axis k

theorem directed (c : ℝ) (rep : Represents V B (target c k)) (nn : 0 ≤ D)
    (h : ∀ i, D ≤ |read A k (V i)| → 0 < c * read A k (V i)) :
    -(B*D) ≤ read A k (axis k) := by
  by_cases lo : 0 ≤ c
  · rw [target,if_pos lo] at rep
    refine lower rep nn fun i => ?_
    by_contra! bad
    have neg := bad.trans_le (neg_nonpos.mpr nn)
    exact (h i (by rw [abs_of_neg neg]; linarith)).not_ge
      (mul_nonpos_of_nonneg_of_nonpos lo neg.le)
  rw [target,if_neg lo] at rep
  have one (i) : -D ≤ (-read A k) (V i) := by
    rw [LinearMap.neg_apply,neg_le_neg_iff]
    by_contra! bad
    have pos := nn.trans_lt bad
    exact (h i (by rw [abs_of_pos pos]; exact bad.le)).not_ge
      (mul_nonpos_of_nonpos_of_nonneg (not_le.mp lo).le pos.le)
  simpa only [LinearMap.neg_apply,map_neg,neg_neg] using lower rep nn one

theorem bound (rep : Surrounds V B) (nn : 0 ≤ D) (c : ℝ)
    (h : ∀ i, D ≤ |read A k (V i)| → 0 < c * read A k (V i)) :
    |read A k (axis k)| ≤ B*D := by
  rcases le_or_gt 0 c with lo|hi
  · have one (i) : -D ≤ read A k (V i) := by
      by_contra! bad
      have neg := bad.trans_le (neg_nonpos.mpr nn)
      have large : D ≤ |read A k (V i)| := by rw [abs_of_neg neg]; linarith
      exact (h i large).not_ge (mul_nonpos_of_nonneg_of_nonpos lo neg.le)
    have e := lower (rep k).2 nn one
    rw [map_neg,neg_le_neg_iff] at e
    exact abs_le.mpr ⟨lower (rep k).1 nn one,e⟩
  have one (i) : -D ≤ (-read A k) (V i) := by
    rw [LinearMap.neg_apply,neg_le_neg_iff]
    by_contra! bad
    have pos := nn.trans_lt bad
    exact (h i (by rw [abs_of_pos pos]; exact bad.le)).not_ge
      (mul_nonpos_of_nonpos_of_nonneg hi.le pos.le)
  have l := lower (rep k).1 nn one
  have u := lower (rep k).2 nn one
  rw [LinearMap.neg_apply,neg_le_neg_iff] at l
  rw [LinearMap.neg_apply,map_neg,neg_neg] at u
  exact abs_le.mpr ⟨u,l⟩

def energy (A : Mat) := ∑ r, ∑ s, (A r s)^2

theorem trace_free (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) : (J p q x).trace = 0 := by
  have eq : J p q x = coeff p q x := by
    ext i j
    exact (entries off q i j).symm
  rw [eq,coeff,← LinearMap.trace_eq_matrix_trace]
  exact trace_fderiv_field off q

theorem symmetric (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (r s : Axis) :
    J p q x r s = J p q x s r := by
  simp only [J,JointMixedJacobian.estimate,Matrix.of_apply]
  refine Finset.sum_congr rfl fun _ _ => ?_
  by_cases e : r = s
  · rw [e]
  rw [tidal,tidal,if_neg e,if_neg (Ne.symm e)]
  ring

theorem squares (tr : A.trace = 0) (sym : ∀ r s, A r s = A s r) :
    energy A = -2 * ∑ k, read A k (axis k) := by
  rw [Matrix.trace_fin_three] at tr
  simp only [energy,Fin.sum_univ_three,read_eq,replace,Matrix.det_fin_three,
    Matrix.updateCol_apply,axis,PiLp.single_apply]
  norm_num [show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide,
    show (1:Axis) ≠ 2 by decide,show (0:Axis) ≠ 2 by decide]
  rw [sym 1 0,sym 2 0,sym 2 1]
  linear_combination (A 0 0 + A 1 1 + A 2 2) * tr

theorem cone (off : ∀ i, x ≠ p i) (c : Axis → ℝ)
    (rep : ∀ k, Represents V B (target (c k) k)) (nn : 0 ≤ D)
    (h : ∀ k i, D ≤ |read (J p q x) k (V i)| → 0 < c k * read (J p q x) k (V i)) :
    energy (J p q x) ≤ 6*B*D := by
  have each (k) := directed (c k) (rep k) nn (h k)
  rw [squares (trace_free off q) (symmetric p q x),Fin.sum_univ_three]
  linarith only [each 0,each 1,each 2]

theorem small (off : ∀ i, x ≠ p i) (rep : Surrounds V B) (nn : 0 ≤ D)
    (h : ∀ k, ∃ c : ℝ, ∀ i, D ≤ |read (J p q x) k (V i)| →
      0 < c * read (J p q x) k (V i)) :
    energy (J p q x) ≤ 6*B*D := by
  have each (k) : -(B*D) ≤ read (J p q x) k (axis k) := by
    obtain ⟨c,hc⟩ := h k
    exact (abs_le.mp (bound rep nn c hc)).1
  rw [squares (trace_free off q) (symmetric p q x),Fin.sum_univ_three]
  linarith only [each 0,each 1,each 2]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderSpread
