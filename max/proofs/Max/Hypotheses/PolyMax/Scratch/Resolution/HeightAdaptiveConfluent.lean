import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveOutput

/-! # Each output row is controlled by its own first 2n jets

Any real linear combination of the physical components is allowed,
without normalizing the coefficients. Its kth Taylor coefficient at
radius t is at most √(8n) · w^(k+1−2n) times the largest of its own
first 2n coefficients over all real unit input directions, for
w = 4nt/gap ≤ 1. This includes arbitrarily weak rows and zero rows.

For a fixed null direction, differentiation of the potential creates
a sequence with two copies of each characteristic root. Collisions
and the zero root are allowed, with no separation payment.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveConfluent

open Electrostatics Angular HeightAdaptiveOutput SplitScale Doubling
open HeightAdaptiveVector (vector component)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x b e : Space}
  {t M ρ : ℝ} {z : NullDirection}

def Initial (p : Fin n → Space) (q : Fin n → ℝ) (x b : Space) (t M : ℝ) :=
  ∀ k < 2*n, ∀ e, ‖e‖ = 1 → |⟪b,HeightAdaptiveVector.vector p q x t k e⟫| ≤ M

theorem recurrence (off : ∀ i, x ≠ p i) (tp : 0 ≤ t)
    (far : ∀ i, t ≤ ρ * dist x (p i)) (q : Fin n → ℝ) (b : Space) (hz : ‖z.u‖ = 1) :
    Recurrence ρ (2*n) (z.componentMoment p q x b t) := by
  let D := data p q x b t
  have eq : z.componentMoment p q x b t = fun k => D.moment k z.coord :=
    funext fun k => (moment_eq off q b t z k).symm
  have le (i) : ‖z.coord (D.X i)‖ ≤ ρ := by
    apply (z.coord_norm_le hz _).trans
    have dp := dist_pos.mpr (off i)
    change ‖Angular.vector t (p i) x‖ ≤ ρ
    rw [Angular.vector,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg tp,
      abs_of_pos (by positivity),← dist_eq_norm,sq,← div_div,
      div_mul_cancel₀ _ dp.ne',div_le_iff₀ dp]
    exact far i
  rw [eq]
  simpa only [Fintype.card_fin,Data.moment] using Recurrence.confluent_sum D.da
    (fun i => D.a i * z.coord (D.Y i)) le

theorem start (off : ∀ i, x ≠ p i) (mp : 0 ≤ M) (h : Initial p q x b t M)
    (hz : ‖z.u‖ = 1) (k : ℕ) (early : k < 2*n) :
    ‖z.componentMoment p q x b t k‖ ≤ Real.sqrt (8*n) * M := by
  apply (estimate off hz (h k early)).trans
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
    (by exact_mod_cast (show 4*k+1 ≤ 8*n by omega))) mp

variable [NeZero n]

theorem adapted (off : ∀ i, x ≠ p i) (tp : 0 < t) (mp : 0 ≤ M)
    (h : Initial p q x b t M) (room : 4*n*t ≤ gap p x) (k : ℕ) (one : ‖e‖ = 1) :
    |⟪b,HeightAdaptiveVector.vector p q x t k e⟫| ≤
      Real.sqrt (8*n)*M*(4*n*t/gap p x)^(k+1-2*n) := by
  have gp := gap_pos off
  have hn := NeZero.pos n
  have far (i) : t ≤ (t/gap p x)*dist x (p i) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ gp]
    exact mul_le_mul_of_nonneg_left (nearest p x i) tp.le
  obtain ⟨F,rfl⟩ := Frame.through one
  rw [component off,HeightAdaptiveLine.coeff]
  apply (Complex.abs_re_le_norm _).trans
  rw [Data.radial]
  apply norm_mean_le
  intro ζ hζ
  let w := F.null ζ hζ
  change ‖(data p q x b t).moment k w.coord‖ ≤ _
  rw [moment_eq off]
  exact HeightAdaptiveRecurrence.decay (recurrence (z := w) off tp.le far q b F.nu)
    (by positivity) (by positivity) ((div_le_one gp).mpr room)
    (by positivity) (by push_cast; exact le_of_eq (by ring))
    (start (z := w) off mp h F.nu) k

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveConfluent
