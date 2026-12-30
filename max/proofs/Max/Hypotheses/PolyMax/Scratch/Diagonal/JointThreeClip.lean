import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeAltitude

/-! # From measured omitted charges to a three-site approximation

The tail sums the original source
magnitudes. No transferred field or receiver correction is
substituted for the omitted original field.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeClip

open Electrostatics Conditioned Resolution Resolution.SplitScale
open BranchMoment BranchCuspKernel BranchCuspImplicit BranchCuspQuartic
open JointThreeKernel JointThreeAngle JointThreeSource JointThreeTest JointThreeBalance
open JointThreeNormal JointThreeBend
open JointThreeProjection JointThreeError JointThreeGap
open JointMixedRegularTest (tol)
open SignSpread.EventModel JointMixedSliceMap JointOrderSpread JointSignalVolume
open JointWeakDeleteMerge (merge)
open JointOrderScale (Visible)
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y e f v w N : Space}
  {R s δ : ℝ}
  {ι : Fin 3 ↪ Fin n}

variable [NeZero n] {L W : ℕ} {B : Space →L[ℝ] Space}
  {k l : Axis} {i j : Fin n} {m : ℕ}

open Finset

def omitSet (ι : Fin 3 ↪ Fin n) := univ.filter fun i => i ∉ Set.range ι

def keep (ι : Fin 3 ↪ Fin n) (q : Fin n → ℝ) (i : Fin n) :=
  if i ∈ Set.range ι then q i else 0

def tail (ι : Fin 3 ↪ Fin n) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  ∑ i ∈ omitSet ι, |q i| / dist x (p i)^2

omit [NeZero n] in
theorem support (ι : Fin 3 ↪ Fin n) (q : Fin n → ℝ) :
    ∀ i ∉ Set.range ι, keep ι q i = 0 := fun _ hi => if_neg hi

omit [NeZero n] in
theorem outside {α : Type} [AddCommMonoid α] (ι : Fin 3 ↪ Fin n) (q : Fin n → ℝ)
    (a : Fin n → ℝ → α) (zero : ∀ i, a i 0 = 0) :
    ∑ i, a i ((keep ι q - q) i) = ∑ i ∈ omitSet ι, a i (-q i) := by
  rw [← sum_subset (subset_univ (omitSet ι))]
  · exact sum_congr rfl fun i hi => by simp [keep,(mem_filter.mp hi).2]
  intro i _ hi
  have mem : i ∈ Set.range ι := by simpa [omitSet] using hi
  simp [keep,mem,zero]

theorem slope_error (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (ι : Fin 3 ↪ Fin n) :
    gap p x*slope p (keep ι q-q) x ≤ tail ι p q x := by
  rw [Conditioned.slope,outside ι q (fun i v => |v| / dist x (p i)^3) (by simp),
    Finset.mul_sum,tail]
  refine sum_le_sum fun i _ => ?_
  have hd := dist_pos.mpr (off i)
  rw [abs_neg]
  exact (mul_le_mul_of_nonneg_right (nearest p x i)
    (by positivity : 0 ≤ |q i| / dist x (p i)^3)).trans_eq (by field_simp)

omit [NeZero n] in
theorem force_error (root : Equilibrium p q x) (ι : Fin 3 ↪ Fin n) :
    ‖field p (keep ι q) x‖ ≤ tail ι p q x := by
  have eq := JointMixedImpulse.affine p q (keep ι q-q) x 1
  rw [one_smul,add_sub_cancel,root.2,zero_add,one_smul] at eq
  rw [eq,field]
  simp only [weight]
  rw [outside ι q (fun i v => (v / dist x (p i)^3) • (x-p i)) (by simp)]
  refine (norm_sum_le ..).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
  have hd := dist_pos.mpr (root.1 i)
  rw [norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (pow_pos hd _),← dist_eq_norm]
  field_simp

theorem model (root : Equilibrium p q x) (sp : 0 < slope p q x)
    (low : tail ι p q x ≤ tol W*(gap p x*slope p q x)) :
    Model ι p q (keep ι q) x (tol W) := by
  refine ⟨root,sp,(JointMixedRegularTest.pos _).le,
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)),support ι q,?_,
    (force_error root ι).trans low⟩
  rw [mul_left_comm] at low
  exact le_of_mul_le_mul_left ((slope_error root.1 q ι).trans low) (gap_pos root.1)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeClip
