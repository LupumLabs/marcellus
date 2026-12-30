import Max.Hypotheses.PolyMax.Projective.Isolation.Jet
import Max.Hypotheses.PolyMax.Projective.Isolation.Rows

/-! # The Euler recurrences for smooth weights -/

namespace Max.Hypotheses.PolyMax.Projective.Isolation

open Finset Filter Topology
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {ι : Type*} [Fintype ι] {y v : ι → ℂ} {p : ι → ℕ}
  {d w : Fin n → ℝ} {W : Fin n → ℝ → ℂ} {a : ι → ℝ}

omit [Fintype ι] in
theorem smooth_form (x : ℝ) (y v : ι → ℂ) (p : ι → ℕ) (h : ι) :
    ContDiffAt ℝ ∞ (fun t => form x (move y p v t h)) 0 :=
  contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.sub
    ((Complex.ofRealCLM.contDiff.contDiffAt.pow _).mul contDiffAt_const)))

theorem active_near (pos : ∀ i, 0 < p i) (off : ∀ i j, form (d j) (y i) ≠ 0)
    (v : ι → ℂ) : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, form (d j) (move y p v t i) ≠ 0 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  apply (smooth_form (d j) y v p i).continuousAt.eventually_ne
  rw [move_zero pos]
  exact off i j

private theorem common_euler {t : ℝ} (dif : ∀ j, DifferentiableAt ℝ (W j) t)
    (eq : ∀ j, (t : ℂ) * deriv (W j) t =
      ∑ h, (a h : ℂ) * (W j t * ratio (d j) y p v h t - W j t)) (i : ι) (m : ℕ) :
    (t : ℂ) * deriv (common d y W i m) t =
      ∑ h, (a h : ℂ) * (turned d y p v W i m h t - common d y W i m t) := by
  have der := HasDerivAt.fun_sum (u := univ)
    (fun j _ => (dif j).hasDerivAt.const_mul (kernel (d j) (y i) m))
  unfold common
  rw [der.deriv]
  simp only [turned,← sum_sub_distrib,mul_sum]
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm,eq,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- An Euler identity for the common node weights implies all the
derivative equations, including those between coincident slots. -/
theorem expansion {l : ι → ℕ} (pos : ∀ i, 0 < p i)
    (orders : ∀ i, Order d w (y i) (l i)) (off : ∀ i j, form (d j) (y i) ≠ 0)
    (smooth : ∀ j, ContDiffAt ℝ ∞ (W j) 0) (initial : ∀ j, W j 0 = (w j : ℂ))
    (euler : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ j, (t : ℂ) * deriv (W j) t =
      ∑ h, (a h : ℂ) * (W j t * ratio (d j) y p v h t - W j t)) :
    Jets y l p v a (fun i m => jet (common d y W i m))
      (fun i m h => jet (turned d y p v W i m h)) := by
  have start (i m) : jet (common d y W i m) 0 = moment d w (y i) m := by
    simp only [jet_zero,common,kernel,initial,moment]
    exact sum_congr rfl fun j _ => by ring
  have cm (i m) : ContDiffAt ℝ ∞ (common d y W i m) 0 :=
    ContDiffAt.sum fun j _ => contDiffAt_const.mul (smooth j)
  have tr (i m h) : ContDiffAt ℝ ∞ (turned d y p v W i m h) 0 := by
    unfold turned ratio
    refine ContDiffAt.sum fun j _ => (contDiffAt_const.mul (smooth j)).mul ?_
    simp only [div_eq_mul_inv]
    exact contDiffAt_const.mul ((smooth_form (d j) y v p h).inv
      ((active_near pos off v).self_of_nhds h j))
  have active := active_near pos off v
  constructor
  · intro i m hm
    rw [start]
    exact (orders i).1 m hm
  · intro i
    rw [start]
    exact (orders i).2
  · intro i m k
    have dif : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, DifferentiableAt ℝ (W j) t := by
      refine eventually_all.mpr fun j => ?_
      filter_upwards [((smooth j).of_le (finite_order 1)).eventually (by simp)] with t ht
      exact ht.differentiableAt (by simp)
    have eq := jet_congr ((dif.and euler).mono fun _ h => common_euler h.1 h.2 i m) k
    rw [jet_euler (cm i m),jet_sum (fun h =>
      contDiffAt_const.mul ((tr i m h).sub (cm i m)))] at eq
    simp only [jet_mul,jet_sub (tr i m _) (cm i m),Pi.sub_apply] at eq
    exact eq
  · intro i m h same k
    have eq := jet_congr (active.mono fun _ ht => turned_same (W := W) off ht same m) k
    rw [jet_sub (tr i m h) (cm i m),jet_shift _ _ (tr i (m+1) h)] at eq
    exact eq
  · intro i h _ k
    have eq := jet_congr (active.mono fun _ ht => turned_first (W := W) off ht i h) k
    rw [jet_mul,jet_sub (tr i 0 h) (cm i 0),jet_shift _ _ ((tr i 0 h).sub (tr h 0 h)),
      jet_sub (tr i 0 h) (tr h 0 h)] at eq
    exact eq
  · intro i m h _ k
    have eq := jet_congr (active.mono fun _ ht => turned_next (W := W) off ht i h m) k
    have hs : ContDiffAt ℝ ∞ (fun t : ℝ => (t:ℂ)^p h * v h) 0 :=
      (Complex.ofRealCLM.contDiff.contDiffAt.pow _).mul contDiffAt_const
    rw [jet_mul,jet_sub (tr i (m+1) h) (cm i (m+1)),
      jet_sub (hs.mul
        (tr i (m+1) h)) ((tr i m h).sub (cm i m)),Pi.sub_apply,Pi.sub_apply,jet_shift _ _ (tr i (m+1) h),
      jet_sub (tr i m h) (cm i m)] at eq
    exact eq

end
end Max.Hypotheses.PolyMax.Projective.Isolation
