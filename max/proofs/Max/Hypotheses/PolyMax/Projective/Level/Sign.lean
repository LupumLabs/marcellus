import Max.Hypotheses.PolyMax.Projective.Level.Rolle
import Max.Hypotheses.PolyMax.Projective.Level.Roots
import Max.Hypotheses.PolyMax.Projective.Level.Shared
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! # One sign of the energy is counted without turns

Take strictly increasing nodes, nonzero charges with exactly 2a+1 sign changes
and an exponent α ≥ 1. Let ε times the charge be positive at every pair of
consecutive charges of the same sign, with at least one such pair. Along a
curve of levels parametrized by the missing row s the energy E has derivative
(1-α) s A', where A is the coefficient of degree 2a+1. So |s|^(1/α-1) E has
derivative (1-α)/α s |s|^(1/α-3) (E + α s^2 A'), and ε (E + α s^2 A') is
positive by `energy_speed`. The missing row keeps the sign opposite to the
first charge. Hence along a branch ε |s|^(1/α-1) E does not increase as |s|
grows, and it decreases strictly when α > 1.

So the parameters of a branch with ε E ≤ 0 form an interval. When α > 1 it is
the part of the branch with the largest |s|, and ε E is negative beyond its
first point. On this interval ε A' is positive, and ε A is strictly increasing
in s. Two points joined by a branch, with the same coefficient of degree 2a+1
and both with ε E ≤ 0, therefore coincide. With 2a+1 sign changes no polynomial
with the first 2a+1 rows shares a root with its Cauchy transform.
`nonpos_bound` counts the polynomials with the first 2a+1 rows, a prescribed
coefficient of degree 2a+1 and ε E ≤ 0 by `apart_bound`: at most
1 + (n+1) n^(a+1) for n+1 nodes, with no term for the turns. The polynomials
with ε E > 0 are not counted here.
-/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Filter Topology Finset Polynomial

set_option autoImplicit false
noncomputable section

section Curve

variable {n a : ℕ} {t c : Fin n → ℝ} {α : ℝ} {I : Set ℝ} {γ : ℝ → Fin (2*a+2) → ℝ}
  {s₀ : ℝ}

/-- If poly a (γ s) lies in the level s for all s near s₀ and γ is differentiable at s₀,
then the energy has derivative (1-α) s₀ A' at s₀, where A' is the derivative at s₀ of the
coefficient of degree 2a+1. -/
theorem energy_curve (lvl : ∀ᶠ s in 𝓝 s₀, poly a (γ s) ∈ level t c α a s)
    (diff : DifferentiableAt ℝ γ s₀) :
    HasDerivAt (fun s => energy t c α (poly a (γ s)))
      ((1-α) * s₀ * deriv γ s₀ (Fin.last (2*a+1))) s₀ := by
  have top := hasDerivAt_pi.mp diff.hasDerivAt (Fin.last (2*a+1))
  have eq : (fun s => energy t c α (poly a (γ s))) =ᶠ[𝓝 s₀]
      fun s => moment t c α (poly a (γ s)) (2*a+2) + γ s (Fin.last (2*a+1)) * s := by
    filter_upwards [lvl] with s mem
    rw [energy_eq mem.1,poly_top,mem.2]
  refine (((next lvl diff).add (top.mul (hasDerivAt_id' s₀))).congr_of_eventuallyEq
    eq).congr_deriv ?_
  ring

/-- Let α and s₀ be nonzero. If poly a (γ s) lies in the level s for all s near s₀ and γ is
differentiable at s₀, then |s|^(1/α-1) times the energy has derivative
(1-α)/α s₀ |s₀|^(1/α-3) (E + α s₀^2 A') at s₀. Here E is the energy at s₀ and A' is the
derivative at s₀ of the coefficient of degree 2a+1. -/
theorem scaled_hasDerivAt (lvl : ∀ᶠ s in 𝓝 s₀, poly a (γ s) ∈ level t c α a s)
    (diff : DifferentiableAt ℝ γ s₀) (hα : α ≠ 0) (hs : s₀ ≠ 0) :
    HasDerivAt (fun s => |s| ^ (1/α-1) * energy t c α (poly a (γ s)))
      ((1-α)/α * s₀ * |s₀| ^ (1/α-3) * (energy t c α (poly a (γ s₀)) +
        α * s₀^2 * deriv γ s₀ (Fin.last (2*a+1)))) s₀ := by
  have pos := abs_pos.mpr hs
  have pw := (hasDerivAt_abs hs).rpow_const (p := 1/α-1) (Or.inl pos.ne')
  refine (pw.mul (energy_curve lvl diff)).congr_deriv ?_
  have e₁ : |s₀| ^ (1/α-1-1) = |s₀| ^ (1/α-3) * |s₀| := by
    rw [← Real.rpow_add_one pos.ne']
    congr 1
    ring
  have e₂ : |s₀| ^ (1/α-1) = |s₀| ^ (1/α-3) * s₀^2 := by
    rw [← sq_abs s₀,← Real.rpow_two,← Real.rpow_add pos]
    congr 1
    ring
  have sg : (SignType.sign s₀ : ℝ) * |s₀| = s₀ := sign_mul_abs s₀
  rw [e₁,e₂]
  field_simp
  linear_combination ((1-α) * energy t c α (poly a (γ s₀))) * sg

/-- The energy is continuous along a branch. -/
theorem Branch.energy_continuousOn (h : Branch t c α a I γ) :
    ContinuousOn (fun s => energy t c α (poly a (γ s))) I := by
  simp only [energy]
  refine continuousOn_finsetSum _ fun j _ => ?_
  have ev : ContinuousOn (fun s => (poly a (γ s)).eval (t j)) I := by
    simp only [poly_eval]
    exact continuousOn_const.add (continuousOn_finsetSum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn h.1).mul continuousOn_const)
  exact continuousOn_const.div
    (ev.rpow_const fun s hs => Or.inl ((h.2 s hs).1.1.2.2.1 (t j)).ne')
    fun s hs => (Real.rpow_pos_of_pos ((h.2 s hs).1.1.2.2.1 (t j)) _).ne'

end Curve

variable {n a : ℕ} {t c : Fin (n+1) → ℝ} {α ε : ℝ} {I : Set ℝ}
  {γ : ℝ → Fin (2*a+2) → ℝ}

/-- With strictly increasing nodes, nonzero charges and exactly 2a+1 sign changes, every
parameter of a branch has the sign opposite to the first charge. -/
theorem Branch.row_sign (h : Branch t c α a I γ) (ht : StrictMono t) (nz : ∀ j, c j ≠ 0)
    (odd : changes c = 2*a+1) {s : ℝ} (hs : s ∈ I) : s * c 0 < 0 := by
  have neg := top_sign ht nz odd (h.2 s hs).1.1
  rwa [(h.2 s hs).1.2] at neg

private theorem scaled_continuousOn (ht : StrictMono t) (nz : ∀ j, c j ≠ 0)
    (odd : changes c = 2*a+1) (h : Branch t c α a I γ) :
    ContinuousOn
      (fun s => c 0 * (ε * (|s| ^ (1/α-1) * energy t c α (poly a (γ s))))) I :=
  continuousOn_const.mul (continuousOn_const.mul
    ((continuous_abs.continuousOn.rpow_const fun _ hs => Or.inl (abs_ne_zero.mpr
      (left_ne_zero_of_mul (h.row_sign ht nz odd hs).ne))).mul h.energy_continuousOn))

private theorem scaled_speed (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1)
    (hα : 0 < α) (h : Branch t c α a I γ) (sign : ∀ k ∈ like c, 0 < ε * c k.castSucc)
    (some : (like c).Nonempty) {s : ℝ} (hs : s ∈ interior I) :
    ∃ r > 0, HasDerivAt
      (fun s => c 0 * (ε * (|s| ^ (1/α-1) * energy t c α (poly a (γ s))))) ((α-1) * r) s := by
  have int := mem_interior_iff_mem_nhds.mp hs
  have mem := interior_subset hs
  have neg := h.row_sign ht nz odd mem
  have ne : s ≠ 0 := left_ne_zero_of_mul neg.ne
  obtain ⟨v,dγ,tan,one⟩ := h.velocity hα.ne' int
  have lvl : ∀ᶠ r in 𝓝 s, poly a (γ r) ∈ level t c α a r := by
    filter_upwards [int] with r hr using (h.2 r hr).1
  have sp := energy_speed ht nz odd (h.2 s mem).1.1 tan one sign some
  have coeff : (∑ i : Fin (2*a+2), C (v i) * X ^ (i : ℕ)).coeff (2*a+1) =
      v (Fin.last (2*a+1)) := lower_coeff v (Fin.last (2*a+1))
  rw [(h.2 s mem).1.2,coeff] at sp
  have pw := Real.rpow_pos_of_pos (abs_pos.mpr ne) (1/α-3)
  refine ⟨-(s * c 0) / α * (|s| ^ (1/α-3) *
    (ε * (energy t c α (poly a (γ s)) + α * s^2 * v (Fin.last (2*a+1))))),
    mul_pos (div_pos (neg_pos.mpr neg) hα) (mul_pos pw sp),?_⟩
  refine (((scaled_hasDerivAt lvl dγ.differentiableAt hα.ne' ne).const_mul ε).const_mul
    (c 0)).congr_deriv ?_
  rw [dγ.deriv]
  ring

/-- Monotone scaled energy. Let the nodes increase strictly, with nonzero charges, exactly
2a+1 sign changes and α ≥ 1. Let ε times the charge be positive at every like pair, with
at least one like pair. On a branch over a convex set I, with E the energy at the
parameter s, the product of the first charge, ε and |s|^(1/α-1) E does not decrease as
s grows. -/
theorem scaled_mono (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1)
    (hα : 1 ≤ α) (conv : Convex ℝ I) (h : Branch t c α a I γ)
    (sign : ∀ k ∈ like c, 0 < ε * c k.castSucc) (some : (like c).Nonempty) :
    MonotoneOn (fun s => c 0 * (ε * (|s| ^ (1/α-1) * energy t c α (poly a (γ s))))) I := by
  have speed (s : ℝ) (hs : s ∈ interior I) :=
    scaled_speed ht nz odd (zero_lt_one.trans_le hα) h sign some hs
  refine monotoneOn_of_deriv_nonneg conv (scaled_continuousOn ht nz odd h) (fun s hs => ?_)
    fun s hs => ?_
  · obtain ⟨r,-,d⟩ := speed s hs
    exact d.differentiableAt.differentiableWithinAt
  · obtain ⟨r,pos,d⟩ := speed s hs
    rw [d.deriv]
    exact mul_nonneg (sub_nonneg.mpr hα) pos.le

/-- Strictly monotone scaled energy. Under the hypotheses of `scaled_mono` with α > 1, the
product of the first charge, ε and |s|^(1/α-1) E is strictly increasing in s on the
branch. -/
theorem scaled_strictMono (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1)
    (hα : 1 < α) (conv : Convex ℝ I) (h : Branch t c α a I γ)
    (sign : ∀ k ∈ like c, 0 < ε * c k.castSucc) (some : (like c).Nonempty) :
    StrictMonoOn
      (fun s => c 0 * (ε * (|s| ^ (1/α-1) * energy t c α (poly a (γ s))))) I := by
  refine strictMonoOn_of_deriv_pos conv (scaled_continuousOn ht nz odd h) fun s hs => ?_
  obtain ⟨r,pos,d⟩ := scaled_speed ht nz odd (zero_lt_one.trans hα) h sign some hs
  rw [d.deriv]
  exact mul_pos (sub_pos.mpr hα) pos

/-- Under the hypotheses of `scaled_mono` with α > 1, with E the energy at the parameter s,
the product ε |s|^(1/α-1) E decreases strictly as |s| grows along the branch. -/
theorem scaled_lt (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1)
    (hα : 1 < α) (conv : Convex ℝ I) (h : Branch t c α a I γ)
    (sign : ∀ k ∈ like c, 0 < ε * c k.castSucc) (some : (like c).Nonempty) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) (lt : |x| < |y|) :
    ε * (|y| ^ (1/α-1) * energy t c α (poly a (γ y))) <
      ε * (|x| ^ (1/α-1) * energy t c α (poly a (γ x))) := by
  have mono := scaled_strictMono ht nz odd hα conv h sign some
  have nx := h.row_sign ht nz odd hx
  have ny := h.row_sign ht nz odd hy
  rcases lt_or_gt_of_ne (nz 0) with neg | pos
  · rw [abs_of_pos (pos_of_mul_neg_left nx neg.le),
      abs_of_pos (pos_of_mul_neg_left ny neg.le)] at lt
    exact lt_of_mul_lt_mul_of_nonpos_left (mono hx hy lt) neg.le
  · rw [abs_of_neg (neg_of_mul_neg_left nx pos.le),
      abs_of_neg (neg_of_mul_neg_left ny pos.le)] at lt
    exact lt_of_mul_lt_mul_left (mono hy hx (neg_lt_neg_iff.mp lt)) pos.le

/-- Under the hypotheses of `scaled_mono` with α > 1, if ε times the energy is at most
zero at a parameter x of the branch, it is negative at every parameter y of the branch
with |x| < |y|. -/
theorem energy_neg (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1)
    (hα : 1 < α) (conv : Convex ℝ I) (h : Branch t c α a I γ)
    (sign : ∀ k ∈ like c, 0 < ε * c k.castSucc) (some : (like c).Nonempty) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) (lt : |x| < |y|)
    (neg : ε * energy t c α (poly a (γ x)) ≤ 0) : ε * energy t c α (poly a (γ y)) < 0 := by
  have key := scaled_lt ht nz odd hα conv h sign some hx hy lt
  have px := Real.rpow_pos_of_pos
    (abs_pos.mpr (left_ne_zero_of_mul (h.row_sign ht nz odd hx).ne)) (1/α-1)
  have py := Real.rpow_pos_of_pos
    (abs_pos.mpr (left_ne_zero_of_mul (h.row_sign ht nz odd hy).ne)) (1/α-1)
  rw [mul_left_comm,mul_left_comm ε] at key
  exact neg_of_mul_neg_right (key.trans_le (mul_nonpos_of_nonneg_of_nonpos px.le neg)) py.le

/-- Under the hypotheses of `scaled_mono`, the parameters of the branch at which ε times
the energy is at most zero form an order-connected set. -/
theorem nonpos_ordConnected (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1)
    (hα : 1 ≤ α) (conv : Convex ℝ I) (h : Branch t c α a I γ)
    (sign : ∀ k ∈ like c, 0 < ε * c k.castSucc) (some : (like c).Nonempty) :
    {s ∈ I | ε * energy t c α (poly a (γ s)) ≤ 0}.OrdConnected := by
  have mono := scaled_mono ht nz odd hα conv h sign some
  have scale (s : ℝ) (hs : s ∈ I) : ε * energy t c α (poly a (γ s)) ≤ 0 ↔
      ε * (|s| ^ (1/α-1) * energy t c α (poly a (γ s))) ≤ 0 := by
    have pw := Real.rpow_pos_of_pos
      (abs_pos.mpr (left_ne_zero_of_mul (h.row_sign ht nz odd hs).ne)) (1/α-1)
    rw [mul_left_comm]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos pw.le,fun le => nonpos_of_mul_nonpos_right le pw⟩
  refine ⟨fun x hx y hy z hz => ?_⟩
  have mz : z ∈ I := conv.ordConnected.out hx.1 hy.1 hz
  refine ⟨mz,(scale z mz).mpr ?_⟩
  rcases lt_or_gt_of_ne (nz 0) with neg | pos
  · exact ((mul_le_mul_left_of_neg neg).mp (mono hx.1 mz hz.1)).trans ((scale x hx.1).mp hx.2)
  · exact (le_of_mul_le_mul_left (mono mz hy.1 hz.2) pos).trans ((scale y hy.1).mp hy.2)

/-- Under the hypotheses of `scaled_mono`, ε times the coefficient of degree 2a+1 is
strictly increasing in s on the parameters of the branch at which ε times the energy is
at most zero. -/
theorem coeff_strictMono (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1)
    (hα : 1 ≤ α) (conv : Convex ℝ I) (h : Branch t c α a I γ)
    (sign : ∀ k ∈ like c, 0 < ε * c k.castSucc) (some : (like c).Nonempty) :
    StrictMonoOn (fun s => ε * (poly a (γ s)).coeff (2*a+1))
      {s ∈ I | ε * energy t c α (poly a (γ s)) ≤ 0} := by
  have α0 : 0 < α := zero_lt_one.trans_le hα
  have sub : {s ∈ I | ε * energy t c α (poly a (γ s)) ≤ 0} ⊆ I := fun s hs => hs.1
  refine strictMonoOn_of_deriv_pos (nonpos_ordConnected ht nz odd hα conv h sign some).convex
    ?_ fun s hs => ?_
  · have eq : (fun s => ε * (poly a (γ s)).coeff (2*a+1)) =
        fun s => ε * γ s (Fin.last (2*a+1)) := funext fun s => by rw [poly_top]
    rw [eq]
    exact (continuousOn_const.mul ((continuous_apply _).comp_continuousOn h.1)).mono sub
  · have mem := interior_subset hs
    obtain ⟨P,tan,one,dP⟩ := h.coeff_hasDerivAt α0.ne'
      (mem_of_superset (mem_interior_iff_mem_nhds.mp hs) sub)
    have sp := energy_speed ht nz odd (h.2 s mem.1).1.1 tan one sign some
    rw [(dP.const_mul ε).deriv]
    by_contra not
    have le := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg α0.le (sq_nonneg (top t c α a (poly a (γ s))))) (not_lt.mp not)
    have low := mem.2
    rw [mul_add] at sp
    linarith

/-- Under the hypotheses of `scaled_mono`, the coefficient of degree 2a+1 is injective on
the parameters of the branch at which ε times the energy is at most zero. -/
theorem coeff_injOn (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1)
    (hα : 1 ≤ α) (conv : Convex ℝ I) (h : Branch t c α a I γ)
    (sign : ∀ k ∈ like c, 0 < ε * c k.castSucc) (some : (like c).Nonempty) :
    Set.InjOn (fun s => (poly a (γ s)).coeff (2*a+1))
      {s ∈ I | ε * energy t c α (poly a (γ s)) ≤ 0} := fun _ hx _ hy eq =>
  (coeff_strictMono ht nz odd hα conv h sign some).injOn hx hy (congrArg (ε * ·) eq)

/-- One sign of the energy. Take n+1 strictly increasing nodes, nonzero charges with
exactly 2a+1 sign changes and α ≥ 1. Let ε times the charge be positive at every like
pair, with at least one like pair. Then the polynomials with the first 2a+1 rows, a
prescribed coefficient of degree 2a+1 and ε times the energy at most zero number at most
1 + (n+1) n^(a+1). None of them shares a root with its Cauchy transform, by
`free_of_changes`. -/
theorem nonpos_bound (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1)
    (hα : 1 ≤ α) (sign : ∀ k ∈ like c, 0 < ε * c k.castSucc) (some : (like c).Nonempty)
    (A : ℝ) :
    {Q ∈ Phase.rows t c α (a+1) (2*a+1) |
      Q.coeff (2*a+1) = A ∧ ε * energy t c α Q ≤ 0}.encard ≤
      ((1 + (n+1)*n^(a+1) : ℕ) : ℕ∞) := by
  refine encard_of_samples fun Z sub => ?_
  have le := apart_bound ht nz hα Z
    (fun Q hQ => ⟨(sub Q hQ).1,free_of_changes ht nz (sub Q hQ).1 (by omega)⟩)
    fun Q hQ Q' hQ' ⟨le,γ,br,start,stop⟩ => by
      have key := coeff_injOn ht nz odd hα (convex_Icc _ _) br sign some
        (x₁ := top t c α a Q) (x₂ := top t c α a Q')
        ⟨Set.left_mem_Icc.mpr le,by rw [start]; exact (sub Q hQ).2.2⟩
        ⟨Set.right_mem_Icc.mpr le,by rw [stop]; exact (sub Q' hQ').2.2⟩
        (by
          change (poly a (γ (top t c α a Q))).coeff (2*a+1) =
            (poly a (γ (top t c α a Q'))).coeff (2*a+1)
          rw [start,stop,(sub Q hQ).2.1,(sub Q' hQ').2.1])
      rw [← start,key,stop]
  rwa [odd,budget_eq,odd,show (2*a+1+1)/2 = a+1 by omega,Nat.choose_self,
    show (2*a+1)/2 = a by omega,Nat.choose_succ_self,mul_zero,add_zero,one_mul] at le

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
