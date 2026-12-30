import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteGauge

/-! # Depositing slightly less at the target

Remove the whole first charge, placing the fraction 1−a at the
target. The auxiliary operation need not conserve the net. Its
extra field cost is uniformly small relative to the sum of the
original field norm and the exact transport difference.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteAdjust

open Electrostatics Conditioned.WeakSite Filter Set Topology Finset
open JointWeakDeleteMerge JointWeakDeleteEnds JointWeakDeleteGauge JointWeakDeleteTips

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j k : Fin n}
  {x : Space} {a b t : ℝ}

def adjust (q : Fin n → ℝ) (i j : Fin n) (a : ℝ) (k : Fin n) :=
  merge q i j k - if k = j then a * q i else 0

theorem vanish (q : Fin n → ℝ) (ne : i ≠ j) (a : ℝ) : adjust q i j a i = 0 := by
  simp [adjust,zero q ne,ne]

theorem at_zero (q : Fin n → ℝ) (i j : Fin n) : adjust q i j 0 = merge q i j := by
  ext k
  simp [adjust]

theorem continuous (q : Fin n → ℝ) (i j : Fin n) : Continuous (adjust q i j) := by
  refine continuous_pi fun k => ?_
  unfold adjust
  by_cases eq : k = j <;> simp only [eq,if_true,if_false] <;> fun_prop

theorem no_target (dir : Directed q i j) (hi : q i ≠ 0) (ap : 0 < a) (small : a < 1) :
    0 < tip q (adjust q i j a) (1+a) j := by
  have e : adjust q i j a j - q j = (1-a) * q i := by
    rw [adjust,if_pos rfl,at_target q dir.ne]
    ring
  rw [tip,e,abs_mul,abs_of_pos (sub_pos.mpr small),← mul_assoc]
  have s : (1+a)*(1-a) < 1 := by nlinarith
  exact sub_pos.mpr ((mul_lt_of_lt_one_left (abs_pos.mpr hi) s).trans_le dir.le)

theorem tip_unique (dir : Directed q i j) (active : ∀ i, q i ≠ 0)
    (ap : 0 < a) (small : a < 1) (away : k ≠ i) :
    0 < tip q (adjust q i j a) (1+a) k := by
  by_cases eq : k = j
  · subst k
    exact no_target dir (active i) ap small
  simpa [adjust,tip,eq,unchanged q away eq] using abs_pos.mpr (active k)

theorem fee (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n)
    (off : x ≠ p j) (ap : 0 < a) :
    ‖field p (adjust q i j a) x - field p (merge q i j) x‖ =
      a * |q i| / dist x (p j)^2 := by
  have e : field p (merge q i j) x - field p (adjust q i j a) x = source (a*q i) (x-p j) := by
    rw [← difference,field,sum_eq_single j]
    · simp [weight,adjust,Conditioned.WeakSite.source,dist_eq_norm]
    · intro k _ ne
      simp [weight,adjust,ne]
    simp
  rw [norm_sub_rev,e,norm_source _ (sub_ne_zero.mpr off),← dist_eq_norm,
    abs_mul,abs_of_pos ap]

theorem relative (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (mass : (∑ k, q k) ≠ 0) (ne : i ≠ j) :
    ∃ B > 0, ∀ a > 0, ∀ x, (∀ k, x ≠ p k) →
      ‖field p (adjust q i j a) x - field p (merge q i j) x‖ ≤
        a*B*(‖field p q x‖ + ‖field p (merge q i j) x - field p q x‖) := by
  obtain ⟨h,hp',low⟩ := JointWeakDeleteGauge.floor hp active mass ne
  have hi := abs_pos.mpr (active i)
  refine ⟨|q i|/h,by positivity,fun a ap x off => ?_⟩
  rw [fee p q i (off j) ap]
  have d := dist_pos.mpr (off j)
  have h₁ := low x off
  unfold JointWeakDeleteGauge.gauge at h₁
  field_simp
  exact h₁

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteAdjust
