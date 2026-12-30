import Max.Hypotheses.PolyMax.Projective.Isolation.Expansion
import Max.Hypotheses.PolyMax.Projective.Smooth

/-! # The actual factors on a weighted time path

A real power of the norm contributes a pair of complex denominators.
Taking the time-scaled derivative avoids any division by time or by a
coefficient of the system.
-/

namespace Max.Hypotheses.PolyMax.Projective.Isolation

open Finset Filter Topology
open scoped ComplexConjugate ContDiff

set_option autoImplicit false
noncomputable section

variable {n b : ℕ} {d : Fin n → ℝ} {y v : Fin b → ℂ} {p : Fin b → ℕ}

def paired (y : Fin b → ℂ) : Fin b ⊕ Fin b → ℂ := Sum.elim y (fun i => conj (y i))

def twice {α : Type*} (x : Fin b → α) : Fin b ⊕ Fin b → α := Sum.elim x x

def scales (p : Fin b → ℕ) (r : Fin b → ℝ) := twice (fun i => r i * p i / 2)

def pathWeight (d c : Fin n → ℝ) (y : Fin b → ℂ) (p : Fin b → ℕ)
    (r : Fin b → ℝ) (v : Fin b → ℂ) (j : Fin n) (t : ℝ) : ℂ :=
  weights d c r (move y p v t) j

private lemma smooth_weight (hn : NoPole d y) (c : Fin n → ℝ) (r : Fin b → ℝ) (j : Fin n) :
    ContDiffAt ℝ ∞ (fun u => (weights d c r u j : ℂ)) y := by
  refine Complex.ofRealCLM.contDiff.contDiffAt.comp y ?_
  refine contDiffAt_const.mul (contDiffAt_prod fun i _ => ?_)
  have sm : ContDiffAt ℝ ∞ (fun u : Fin b → ℂ => form (d j) (u i)) y := by
    unfold form
    fun_prop
  exact (sm.norm_sq ℝ).rpow contDiffAt_const (pow_ne_zero _ (norm_ne_zero_iff.mpr (hn i j)))

theorem pathWeight_smooth (hn : NoPole d y) (pos : ∀ i, 0 < p i)
    (c : Fin n → ℝ) (r : Fin b → ℝ) (v : Fin b → ℂ) (j : Fin n) :
    ContDiffAt ℝ ∞ (pathWeight d c y p r v j) 0 := by
  have h : NoPole d (move y p v 0) := (move_zero pos y v).symm ▸ hn
  refine (smooth_weight h c r j).comp 0 (g := fun _ => _) ?_
  exact contDiffAt_pi.mpr fun i => contDiffAt_const.sub
    ((Complex.ofRealCLM.contDiff.contDiffAt.pow _).mul contDiffAt_const)

private def speed (p : Fin b → ℕ) (v : Fin b → ℂ) (t : ℝ) (i : Fin b) : ℂ :=
  -(((p i : ℝ) * t^(p i - 1) : ℝ) : ℂ) * v i

private lemma move_deriv (p : Fin b → ℕ) (y v : Fin b → ℂ) (t : ℝ) :
    HasDerivAt (move y p v) (speed p v t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  simpa [move,speed] using
    (((hasDerivAt_pow (p i) t).ofReal_comp.mul_const (v i)).const_sub (y i))

private lemma scaled_speed (pos : ∀ i, 0 < p i) (y v : Fin b → ℂ) (t : ℝ) (i : Fin b) :
    (t • speed p v t) i = (p i : ℂ) * (move y p v t i - y i) := by
  simp only [speed,move,Pi.smul_apply,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_pow]
  have eq : (t:ℂ)^p i = t * (t:ℂ)^(p i-1) := by rw [← pow_succ',Nat.sub_add_cancel (pos i)]
  rw [eq]
  ring

private lemma rate_pair {x : ℝ} {z u : ℂ} (off : form x z ≠ 0) (k : ℕ) (r : ℝ) :
    (rate x r z (k * (z-u)) : ℂ) =
      (↑(r * k / 2 : ℝ) : ℂ) * (form x u / form x z - 1) +
      (↑(r * k / 2 : ℝ) : ℂ) * (form x (conj u) / form x (conj z) - 1) := by
  have aux {z u : ℂ} (h : form x z ≠ 0) :
      (x : ℂ) * (k * (z-u)) / form x z = k * (1 - form x u / form x z) := by
    field_simp
    simp only [form]
    ring
  have hb : form x (conj z) ≠ 0 := by
    rw [← conj_form]
    exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr off
  rw [rate_complex,map_mul,map_natCast,map_sub,aux off,aux hb]
  push_cast
  ring

private lemma weight_deriv (hn : NoPole d y) (c : Fin n → ℝ) (r : Fin b → ℝ)
    (j : Fin n) (v : Fin b → ℂ) :
    fderiv ℝ (fun u => (weights d c r u j : ℂ)) y v =
      (weights d c r y j : ℂ) * ∑ i, (rate (d j) (r i) (y i) (v i) : ℂ) := by
  have line : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  let f := fun u => (weights d c r u j : ℂ)
  have diff : HasFDerivAt f (fderiv ℝ f y) (y + (0:ℝ) • v) := by
    simp only [zero_smul,add_zero]
    exact ((smooth_weight hn c r j).differentiableAt (by simp)).hasFDerivAt
  rw [← Complex.ofReal_sum,← Complex.ofReal_mul]
  exact (HasFDerivAt.comp_hasDerivAt (l := f) (f := fun t : ℝ => y + t • v)
    0 diff line).unique (weights_deriv c r hn v j).ofReal_comp

theorem pathWeight_euler (hn : NoPole d y) (pos : ∀ i, 0 < p i)
    (c : Fin n → ℝ) (r : Fin b → ℝ) (v : Fin b → ℂ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ j, (t : ℂ) * deriv (pathWeight d c y p r v j) t =
      ∑ h, (scales p r h : ℂ) * (pathWeight d c y p r v j t *
        ratio (d j) (paired y) (twice p) (paired v) h t - pathWeight d c y p r v j t) := by
  filter_upwards [active_near pos hn v] with t ht j
  have diff := ((smooth_weight ht c r j).differentiableAt (by simp)).hasFDerivAt
  have der : HasDerivAt (pathWeight d c y p r v j)
      (fderiv ℝ (fun u => (weights d c r u j : ℂ)) (move y p v t) (speed p v t)) t :=
    diff.comp_hasDerivAt t (move_deriv p y v t)
  rw [der.deriv,← Complex.real_smul,← map_smul,weight_deriv ht,mul_sum,
    Fintype.sum_sum_type,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [scaled_speed pos y v,rate_pair (ht i j)]
  simp only [ratio,scales,paired,twice,Sum.elim_inl,Sum.elim_inr,pathWeight,move,
    map_sub,map_mul,map_pow,Complex.conj_ofReal]
  ring

end
end Max.Hypotheses.PolyMax.Projective.Isolation
