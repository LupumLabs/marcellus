import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveTranslation

/-! # All component moments with the same n-term recurrence

The measured scalar power sum already includes one output slot. The
quadratic null curve recovers any desired output direction with a loss
of at most 4(k+1), uniformly in the input null direction.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveComponent

open Complex Angular HeightAdaptiveCofactors HeightAdaptivePower HeightAdaptiveTranslation
open HeightAdaptiveExtract HeightAdaptiveDecay SplitScale Finset

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x b : Space} {t M : ℝ}

theorem formula (off : ∀ i, x ≠ p i) (z : NullDirection) (F : Frame)
    (same : ∀ y, z.coord y = HeightAdaptiveConic.base F y)
    (q : Fin n → ℝ) (b : Space) (t : ℝ) (k : ℕ) :
    z.componentMoment p q x b t k = ∑ i, (weight p q x (-t) k i:ℂ)*
      component F (direction p x i) b k := by
  let f (y : Space) := ∑ i, (q i / dist y (p i) : ℝ) * z.scaledNode t (p i) y ^ k
  have d (i) : DifferentiableAt ℝ (z.scaledNode t (p i)) x := by
    change DifferentiableAt ℝ (fun y => -(t:ℂ) * z.node y (p i)) x
    simp only [NullDirection.node_eq]
    have r : ContDiffAt ℝ 1 (fun y => (dist y (p i) : ℂ)) x :=
      ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_id.dist ℝ contDiffAt_const (off i))
    have s : ContDiffAt ℝ 1 (fun y => z.coord (y-p i)) x :=
      z.coord.contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)
    exact ((s.mul ((r.pow 2).inv (pow_ne_zero _
      (ofReal_ne_zero.mpr (dist_ne_zero.mpr (off i)))))).differentiableAt one_ne_zero).const_mul _
  have df : DifferentiableAt ℝ f x := DifferentiableAt.fun_sum
    (fun i _ => (Frame.weight_diff (off i) (q i)).mul ((d i).pow k))
  rw [z.componentMoment_eq off]
  have at0 : HasFDerivAt f (fderiv ℝ f x) (path x b 0) := by rw [path_at]; exact df.hasFDerivAt
  exact (at0.comp_hasDerivAt 0 (motion x b)).unique
    (HasDerivAt.fun_sum fun i _ => term (off i) same (q i) t b k)

theorem transfer (off : ∀ i, x ≠ p i) (one : ‖b‖ = 1) (mp : 0 ≤ M)
    (bound : ∀ z : NullDirection, ‖z.u‖ = 1 → ‖power p q x t z k‖ ≤ M)
    {z : NullDirection} (hz : ‖z.u‖ = 1) :
    ‖z.componentMoment p q x b t k‖ ≤ 4*((k:ℝ)+1)*M := by
  obtain ⟨F,h,e⟩ := Frame.through_pair z hz
  rw [formula off z F (by
    intro y
    rw [HeightAdaptiveConic.base,h,e,NullDirection.coord_apply])]
  refine HeightAdaptivePolar.estimate F (unit off) mp ?_ one
  intro w hw
  have eq : moment (direction p x) (weight p q x (-t) k) (k+1) w =
      (-1:ℂ)^k * power p q x t w k := by
    rw [power,moment,moment,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [weight,show -t / dist x (p i) = -1*(t/dist x (p i)) by ring,
      ofReal_mul,ofReal_pow,ofReal_neg,ofReal_one,mul_pow]
    ring
  rw [eq,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact bound w hw

variable [NeZero n]

theorem adapted (off : ∀ i, x ≠ p i) (one : ‖b‖ = 1) (tp : 0 < t) (mp : 0 ≤ M)
    (h : Initial p q x t M) (room : 2*n*t ≤ gap p x)
    {z : NullDirection} (hz : ‖z.u‖ = 1) (k : ℕ) :
    ‖z.componentMoment p q x b t k‖ ≤
      8*((k:ℝ)+1)*(2*n*t/gap p x)^(k+1-n)*M := by
  have gp := gap_pos off
  have hn := NeZero.pos n
  have far (i) : t ≤ (t/gap p x)*dist x (p i) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ gp]
    exact mul_le_mul_of_nonneg_left (nearest p x i) tp.le
  have bound (w : NullDirection) (hw : ‖w.u‖ = 1) :
      ‖power p q x t w k‖ ≤ (2*M)*(2*n*t/gap p x)^(k+1-n) :=
    HeightAdaptiveRecurrence.decay (recurrence off tp.le far q hw) (by positivity)
      (by positivity) ((div_le_one gp).mpr room) (by positivity)
      (by rw [mul_div_assoc]) (start off h hw) k
  exact (transfer off one (by positivity) bound hz).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveComponent
