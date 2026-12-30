import Max.Hypotheses.PolyMax.Challenge.Record.Birth.Basic
import Max.Hypotheses.PolyMax.Challenge.Record.Threshold

/-! # A strict transverse test before splitting a site

The virtual charge at `b` has absolute strength `T`. Its mass must
exceed every old mass, with the old witness `j` still significant.
The strict test is open off the old sites, even when sites coincide.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Transverse

open Electrostatics Record Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x b : Space}
    {i j : Fin n} {T : ℝ}

structure Target (p : Fin n → Space) (q : Fin n → ℝ) (x b : Space)
    (T : ℝ) (j : Fin n) : Prop where
  dominates : ∀ k, mass p q x k < T / ‖x-b‖^3
  significant : T / ‖x-b‖^3 < 1024 * mass p q x j
  angle : |⟪x-b,x-p j⟫| < (15/16 : ℝ) * ‖x-b‖ * ‖x-p j‖

theorem Target.positive (h : Target p q x b T j) : 0 < T / ‖x-b‖^3 :=
  lt_of_le_of_lt (by unfold mass; positivity) (h.dominates j)

theorem Target.away (h : Target p q x b T j) : x ≠ b := by
  rintro rfl
  simpa using h.positive

theorem Target.stable {D : Type*} {l : Filter D} {a : D → Fin n → Space}
    {r : D → Fin n → ℝ} {y v : D → Space} {w : D → ℝ}
    (h : Target p q x b T j) (off : ∀ k, x ≠ p k)
    (ha : Tendsto a l (𝓝 p)) (hr : Tendsto r l (𝓝 q)) (hy : Tendsto y l (𝓝 x))
    (hv : Tendsto v l (𝓝 b)) (hw : Tendsto w l (𝓝 T)) :
    ∀ᶠ t in l, Target (a t) (r t) (y t) (v t) (w t) j := by
  have hu (k) := hy.sub (tendsto_pi_nhds.mp ha k)
  have hm (k) : Tendsto (fun t => mass (a t) (r t) (y t) k) l (𝓝 (mass p q x k)) :=
    (tendsto_pi_nhds.mp hr k).abs.div ((hu k).norm.pow 3)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (off k))))
  have hd := hy.sub hv
  have ht := hw.div (hd.norm.pow 3) (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.away)))
  filter_upwards [eventually_all.mpr fun k => (hm k).eventually_lt ht (h.dominates k),
    ht.eventually_lt (tendsto_const_nhds.mul (hm j)) h.significant,
    (hd.inner (𝕜 := ℝ) (hu j)).abs.eventually_lt
      ((tendsto_const_nhds.mul hd.norm).mul (hu j).norm) h.angle]
    with t big sig ang using ⟨big,sig,ang⟩

theorem Target.cons (h : Target p q x b T j) :
    Target (Fin.cons b p) (Fin.cons 0 q) x b T j.succ := by
  refine ⟨?_,?_,?_⟩
  · rw [Fin.forall_fin_succ]
    exact ⟨by simpa [mass] using h.positive,fun k => by simpa [mass] using h.dominates k⟩
  · simpa [mass] using h.significant
  · simpa using h.angle

/-- Use the sign of the charge being split so the new head has
strictly greater absolute strength than the other half. -/
def tune (u T : ℝ) : ℝ := if u < 0 then -T else T

private theorem tuned {u : ℝ} (hu : u ≠ 0) (lt : |u| < T) :
    |tune u T| = T ∧ |u - tune u T| < T := by
  have pos := (abs_nonneg _).trans_lt lt
  rcases lt_or_gt_of_ne hu with neg|gt
  · rw [tune, if_pos neg, abs_neg, abs_of_pos pos, abs_lt]
    rw [abs_of_neg neg] at lt
    exact ⟨rfl, by constructor <;> linarith⟩
  · rw [tune, if_neg gt.not_gt, abs_of_pos pos, abs_lt]
    rw [abs_of_pos gt] at lt
    exact ⟨rfl, by constructor <;> linarith⟩

theorem Target.tail (h : Target p q x (p i) T j) (ne : j ≠ i) (active : q i ≠ 0) :
    let a := duplicate p i
    let r := split q i (tune (q i) T)
    Target (fun k : Fin n => a k.succ) (fun k : Fin n => r k.succ) x (a 0) |r 0| j := by
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr h.away)
  obtain ⟨ht,lt⟩ := tuned active ((div_lt_div_iff_of_pos_right (pow_pos pos 3)).mp (h.dominates i))
  simp only [duplicate,Fin.cons_succ,Fin.cons_zero,split_zero,ht]
  refine ⟨fun k => ?_,?_,h.angle⟩
  · by_cases eq : k = i
    · subst k
      rw [mass,split_succ_self]
      exact (div_lt_div_iff_of_pos_right (pow_pos pos 3)).mpr lt
    · rw [mass,split_succ_of_ne _ _ eq]
      exact h.dominates k
  · rw [mass,split_succ_of_ne _ _ ne]
    exact h.significant

theorem Target.transverse {a : Fin (n+1) → Space} {r : Fin (n+1) → ℝ}
    (h : Target (fun k : Fin n => a k.succ) (fun k : Fin n => r k.succ) x (a 0) |r 0| j) :
    Record.Transverse a r x := by
  refine ⟨0,Fin.cases le_rfl (fun k => (h.dominates k).le),j.succ,?_,?_⟩
  · have small : mass a r x 0 < 1024 * mass a r x j.succ := h.significant
    have nn : 0 ≤ mass a r x 0 := h.positive.le
    refine (mul_le_mul_of_nonneg_right (div_le_self (by norm_num)
      (show 1 ≤ ((n+1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos n)) nn).trans ?_
    linarith
  · have pos := norm_pos_iff.mpr (sub_ne_zero.mpr h.away)
    rw [axis, real_inner_smul_left,abs_mul,abs_inv,abs_of_pos pos,inv_mul_lt_iff₀ pos]
    exact h.angle.trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Challenge.Transverse
