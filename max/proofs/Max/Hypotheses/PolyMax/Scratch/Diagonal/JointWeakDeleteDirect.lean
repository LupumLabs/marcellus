import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteProjected

/-! # Explicit scales for a surviving sender

Without a directional estimate the test costs 2L+19 bits. The
separate short-solution test costs L+12 bits on the force, and
can therefore certify transfers well beyond that isotropic range.
Both include equality and are for the actual receiver.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteDirect

open Electrostatics Conditioned Resolution.SplitScale JointWeakDeleteRoute
open JointWeakDeleteMerge JointWeakDeleteFlight JointWeakDeleteSignal
open JointWeakDeleteProjected

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {i j : Fin n}

def Paid (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x : Space) (L : ℕ) :=
  2^(2*L+19) * signal p q i j x ≤ gap p x * slope p q x

def Aligned (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x : Space) (L : ℕ) :=
  Short p q (merge q i j) x L ∧ 2^(L+12) * signal p q i j x ≤ gap p x * slope p q x

theorem aligned (active : ∃ i, q i ≠ 0) (root : Nondegenerate p q x)
    (gain : Gain p q x L) (pay : Paid p q i j x L) : Aligned p q i j x L := by
  constructor
  · obtain ⟨u,eq⟩ := root.2.2 (field p (merge q i j) x - field p q x)
    refine ⟨u,eq,?_⟩
    have bound := gain u
    rw [eq,← central] at bound
    have sp := slope_pos active root.1.1
    rw [reach,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ sp
    have h : 2^L * 2^L * 524288 * signal p q i j x ≤ gap p x * slope p q x := by
      unfold Paid at pay
      rw [show 2*L+19 = L+L+19 by omega,pow_add,pow_add] at pay
      norm_num at pay
      exact pay
    linarith only [h,mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ (2:ℝ)^L)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show L+12 ≤ 2*L+19 by omega)) (norm_nonneg _)).trans pay

theorem guarded (active : ∃ i, q i ≠ 0) (root : Nondegenerate p q x)
    (gain : Gain p q x L) (pay : Paid p q i j x L) :
    Guarded p q (merge q i j) x (reach p x L) := by
  have fits := aligned active root gain pay
  exact projected active root.1 gain fits.1 fits.2

theorem short (off : ∀ k, x ≠ p k)
    (pay : 2^(2*L+22) * (|q i| * dist (p j) (p i)) ≤
      gap p x * slope p q x * RaySignedPair.radius x (p j) (p i)^3) :
    Paid p q i j x L := by
  have rp : 0 < RaySignedPair.radius x (p j) (p i) :=
    lt_min (dist_pos.mpr (off j)) (dist_pos.mpr (off i))
  have le := (RaySignedPair.pair (q i) rp le_rfl).1
  apply (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ (2:ℝ)^(2*L+19))).trans
  rw [RaySignedPair.size,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  rw [show 2*L+22 = 2*L+19+3 by omega,pow_add] at pay
  linarith only [pay]

theorem light (off : ∀ k, x ≠ p k)
    (pay : 2^(2*L+19) * (|q i| / dist x (p j)^2 + |q i| / dist x (p i)^2) ≤
      gap p x * slope p q x) : Paid p q i j x L := by
  have le := norm_sub_le (RayEuler.force (q i) x (p j)) (RayEuler.force (q i) x (p i))
  rw [RayEuler.force,RayEuler.force,WeakSite.norm_source _ (sub_ne_zero.mpr (off j)),
    WeakSite.norm_source _ (sub_ne_zero.mpr (off i)),← dist_eq_norm,← dist_eq_norm] at le
  exact (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ (2:ℝ)^(2*L+19))).trans pay

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteDirect
