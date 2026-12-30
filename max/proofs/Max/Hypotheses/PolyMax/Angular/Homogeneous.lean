import Max.Hypotheses.PolyMax.Angular.Expansion

/-! # Homogeneous extension of the field moments off the null cone -/

namespace Max.Hypotheses.PolyMax.Angular

open Complex Finset
set_option autoImplicit false
noncomputable section

/-- Each term records a weight, a vector and their first variations. -/
structure Data (ι : Type*) where
  a : ι → ℂ
  da : ι → ℂ
  X : ι → Space
  Y : ι → Space

def vector (t : ℝ) (a y : Space) := (-t / dist y a ^ 2) • (y-a)

variable {ι : Type*}

def data (p : ι → Space) (q : ι → ℝ) (x b : Space) (t : ℝ) : Data ι where
  a i := Frame.weight (p i) (q i) x
  da i := fderiv ℝ (Frame.weight (p i) (q i)) x (-b)
  X i := vector t (p i) x
  Y i := fderiv ℝ (vector t (p i)) x (-b)

variable [Fintype ι]

namespace Data

variable (D : Data ι)

def moment (k : ℕ) (A : Space → ℂ) :=
  ∑ i, (D.da i * A (D.X i)^k + D.a i * A (D.Y i) * k * A (D.X i)^(k-1))

theorem homogeneous (k : ℕ) (A : Space → ℂ) (c : ℂ) :
    D.moment k (fun y => c * A y) = c^k * D.moment k A := by
  rw [moment, moment, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  cases k with
  | zero => simp
  | succ k => simp only [pow_succ, Nat.add_sub_cancel, mul_pow]; ring

def radial (F : Frame) (k : ℕ) := mean (fun ζ => D.moment k (F.proj ζ))

theorem continuous (F : Frame) (k : ℕ) : Continuous (fun ζ => D.moment k (F.proj ζ)) := by
  simp only [moment, Frame.proj_apply]
  fun_prop

def Bounds (m : ℕ) (B : ℝ) : Prop :=
  ∀ z : NullDirection, ‖z.u‖ = 1 → ∀ k < m, ‖D.moment k z.coord‖ ≤ B

private def envelope (k : ℕ) :=
  ∑ i, (‖D.da i‖ * ‖D.X i‖^k + ‖D.a i‖ * ‖D.Y i‖ * k * ‖D.X i‖^(k-1))

theorem exists_bounds (m : ℕ) : ∃ B, 0 ≤ B ∧ D.Bounds m B := by
  have pos (k : ℕ) (_ : k ∈ range m) : 0 ≤ D.envelope k :=
    sum_nonneg fun _ _ => by positivity
  refine ⟨∑ k ∈ range m, D.envelope k, sum_nonneg pos, ?_⟩
  intro z hz k hk
  refine le_trans ?_ (single_le_sum pos (mem_range.mpr hk))
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  gcongr <;> exact z.coord_norm_le hz _

theorem optimal (m : ℕ) :
    ∃ B, 0 ≤ B ∧ D.Bounds m B ∧ ∀ C, 0 ≤ C → D.Bounds m C → B ≤ C := by
  let S := {r : ℝ | 0 ≤ r ∧ D.Bounds m r}
  obtain ⟨C,hC⟩ := D.exists_bounds m
  have hn : S.Nonempty := ⟨C,hC⟩
  have hp : 0 ≤ sInf S := le_csInf hn fun _ h => h.1
  refine ⟨sInf S, hp, ?_, fun _ hc hb => csInf_le ⟨0,fun _ h => h.1⟩ (show _ ∈ S from ⟨hc,hb⟩)⟩
  intro z hz k hk
  exact le_csInf hn fun _ h => h.2 z hz k hk

end Data

theorem moment_eq {x : Space} {p : ι → Space} (away : ∀ i, x ≠ p i)
    (q : ι → ℝ) (b : Space) (t : ℝ) (z : NullDirection) (k : ℕ) :
    (data p q x b t).moment k z.coord = z.componentMoment p q x b t k := by
  have eq (i : ι) : z.scaledNode t (p i) = z.coord ∘ vector t (p i) := by
    funext y
    rw [NullDirection.scaledNode,NullDirection.node_eq, Function.comp_apply,vector,map_smul,
      Complex.real_smul]
    push_cast
    ring
  have dv (i : ι) : DifferentiableAt ℝ (vector t (p i)) x := by
    have h : ContDiffAt ℝ 1 (vector t (p i)) x :=
      (contDiffAt_const.div ((contDiffAt_id.dist ℝ contDiffAt_const (away i)).pow 2)
        (pow_ne_zero _ (dist_ne_zero.mpr (away i)))).smul (contDiffAt_id.sub contDiffAt_const)
    exact h.differentiableAt one_ne_zero
  have dw (i : ι) := z.coord.differentiableAt.comp x (dv i)
  have da (i : ι) := Frame.weight_diff (away i) (q i)
  rw [z.componentMoment_eq away]
  simp only [eq]
  have di (i : ι) (_ : i ∈ univ) := (da i).fun_mul ((dw i).fun_pow k)
  change _ = fderiv ℝ (fun y => ∑ i, Frame.weight (p i) (q i) y *
    (z.coord ∘ vector t (p i)) y ^ k) x (-b)
  rw [fderiv_fun_sum di, _root_.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [fderiv_fun_mul (da i) ((dw i).fun_pow k), fderiv_fun_pow k (dw i),
    fderiv_comp x z.coord.differentiableAt (dv i), z.coord.fderiv]
  simp only [data,add_apply,smul_apply,smul_eq_mul,nsmul_eq_mul,
    ContinuousLinearMap.comp_apply, Function.comp_apply]
  ring

end
end Max.Hypotheses.PolyMax.Angular
