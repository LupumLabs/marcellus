import Max.Hypotheses.Electrostatics.HarmonicJetIndex
import Max.Hypotheses.Electrostatics.JetPersistence

/-! # One polynomial realizing all adjacent-plane models

Use the gradient's degree for spatial rescaling. The normalized family
extends through zero without division, so each model admits a local branch.
-/

namespace Max.Hypotheses.Electrostatics.HarmonicJet

set_option autoImplicit false
noncomputable section

open Filter Topology Finset

def triangle (n : ℕ) := ∑ i ∈ range n, i

private theorem twice (n : ℕ) : 2 * triangle n + n = n * n := by
  induction n with
  | zero => simp [triangle]
  | succ n ih =>
    rw [triangle, sum_range_succ, ← triangle]
    nlinarith

/-- Exponent after dividing out the stage's common factor. -/
def excess (d l : ℕ) := triangle (d - l) + triangle (l + 1 - d)

theorem excess_zero (d l : ℕ) : excess d l = 0 ↔ l + 1 = d ∨ l = d := by
  have tri (n : ℕ) : triangle n = 0 ↔ n ≤ 1 := by
    have h := twice n
    constructor
    · intro e
      nlinarith
    · intro h'
      interval_cases n <;> omega
  rw [excess, Nat.add_eq_zero_iff, tri, tri]
  omega

theorem normalize {D d l : ℕ} (hd : 2 ≤ d) (hD : d ≤ D) (hl : 2 ≤ l) (hL : l ≤ D) :
    triangle (D-l) + (D-d) * (l-1) =
    triangle (D-d) + (D-d) * (d-1) + excess d l := by
  have a := twice (D-l)
  have b := twice (D-d)
  have c := twice (d-l)
  have e := twice (l+1-d)
  unfold excess
  rcases lt_or_ge l d with h | h
  · rw [Nat.sub_eq_zero_of_le h] at e ⊢
    zify [hD, hL, h.le, show 1 ≤ d by omega, show 1 ≤ l by omega] at a b c e ⊢
    linarith
  · rw [Nat.sub_eq_zero_of_le h] at c ⊢
    zify [hD, hL, show d ≤ l+1 by omega, show 1 ≤ d by omega, show 1 ≤ l by omega] at a b c e ⊢
    linarith

def nested (D : ℕ) (t : ℝ) (x : V) : ℝ :=
  ∑ l ∈ Icc 2 D, t ^ triangle (D-l) • piece l x

def gradient (D : ℕ) (t : ℝ) (x : V) : V :=
  ∑ l ∈ Icc 2 D, t ^ triangle (D-l) • term l x

def model (D d : ℕ) (t : ℝ) (x : V) : V :=
  ∑ l ∈ Icc 2 D, t ^ excess d l • term l x

theorem derivative_nested (D : ℕ) (t : ℝ) (x v : V) :
    fderiv ℝ (nested D t) x v = gradient D t x ⬝ᵥ v := by
  have h := HasFDerivAt.fun_sum (u := Icc 2 D) (fun l _ =>
    ((differentiable_piece l x).hasFDerivAt).const_smul (t ^ triangle (D-l)))
  rw [show fderiv ℝ (nested D t) x = _ from h.fderiv, _root_.sum_apply,
    gradient, sum_dotProduct]
  simp only [smul_apply, fderiv_piece, smul_dotProduct]

theorem gradient_smooth (D : ℕ) (t : ℝ) : ContDiff ℝ 1 (gradient D t) :=
  ContDiff.sum fun l _ => (contDiff_term l).const_smul _

theorem model_smooth (D d : ℕ) : ContDiff ℝ 1 (Function.uncurry (model D d)) :=
  ContDiff.sum (s := Icc 2 D) fun l _ => (contDiff_fst.pow (excess d l)).smul ((contDiff_term l).comp contDiff_snd)

theorem rescale {D d : ℕ} (hd : 2 ≤ d) (hD : d ≤ D) (t : ℝ) (x : V) :
    gradient D t (t ^ (D-d) • x) =
      t ^ (triangle (D-d) + (D-d) * (d-1)) • model D d t x := by
  rw [gradient, model, Finset.smul_sum]
  apply sum_congr rfl
  intro l hl
  obtain ⟨lo, hi⟩ := mem_Icc.mp hl
  rw [term_smul, smul_smul, smul_smul, ← pow_mul, ← pow_add, ← pow_add, normalize hd hD lo hi]

theorem model_zero {D s : ℕ} (h : s + 3 ≤ D) :
    model D (s+3) 0 = grad (p s) (q s) := by
  funext x
  rw [model, ← term_add (even_p s) (odd_q s)]
  have small : {s + 2, s + 3} ⊆ Icc 2 D := by
    intro l hl
    simp at hl
    rw [mem_Icc]
    omega
  rw [← sum_subset small (by
    intro l _ hn
    simp only [mem_insert, mem_singleton] at hn
    rw [zero_pow (by rw [Ne, excess_zero]; omega), zero_smul])]
  rw [sum_insert (by simp), sum_singleton, (excess_zero _ _).mpr (.inl rfl),
    (excess_zero _ _).mpr (.inr rfl), pow_zero, one_smul, one_smul]
  unfold p q
  split
  · rfl
  · exact add_comm _ _

/-- Columns of the derivative in coordinate order. -/
def spatial (f : V → V) (x : V) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => fderiv ℝ f x (Pi.single j 1) i

theorem spatial_grad (p q : ℕ) (x : V) : spatial (grad p q) x = hessian p q x := by
  ext i j
  rw [spatial, fderiv_grad, Matrix.mulVec_single_one, Matrix.col_apply]

/-- The sum of the three pure second partials vanishes everywhere. -/
theorem harmonic (D : ℕ) (t : ℝ) (x : V) : (spatial (gradient D t) x).trace = 0 := by
  have h := HasFDerivAt.fun_sum (u := Icc 2 D) (fun l _ =>
    (((contDiff_term l).differentiable one_ne_zero x).hasFDerivAt).const_smul (t ^ triangle (D-l)))
  have he : spatial (gradient D t) x =
      ∑ l ∈ Icc 2 D, t ^ triangle (D-l) • spatial (term l) x := by
    ext i j
    unfold spatial
    rw [show fderiv ℝ (gradient D t) x = _ from h.fderiv, _root_.sum_apply, Matrix.sum_apply]
    simp only [smul_apply, Finset.sum_apply, Matrix.smul_apply, Pi.smul_apply]
  rw [he, Matrix.trace_sum]
  apply Finset.sum_eq_zero
  intro l _
  rw [Matrix.trace_smul]
  unfold term
  split <;> rw [spatial_grad, trace_hessian, smul_zero]

private theorem continuous_det {F : ℝ → V → V} (hf : ContDiff ℝ 1 (Function.uncurry F))
    {g : ℝ → V} (hg : ContinuousAt g 0) :
    ContinuousAt (fun t => (spatial (F t) (g t)).det) 0 := by
  have joint : ContDiff ℝ 1 (Function.uncurry (fun y : ℝ × V => F y.1)) :=
    hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hd : ContinuousAt (fun t => fderiv ℝ (F t) (g t)) 0 :=
    (joint.fderiv (contDiff_snd (n := 0)) (by simp)).continuous.continuousAt.comp
      (continuousAt_id.prodMk_nhds hg)
  have hc (i j : Fin 3) : ContinuousAt (fun t => spatial (F t) (g t) i j) 0 :=
    continuousAt_pi.mp (hd.clm_apply (continuousAt_const (y := (Pi.single j 1 : V)))) i
  simp only [Matrix.det_fin_three]
  fun_prop

private theorem scalar_bijective {a : ℝ} (ha : a ≠ 0) : Function.Bijective (fun x : V => a • x) :=
  ⟨smul_right_injective V ha, fun y => ⟨a⁻¹ • y, smul_inv_smul₀ ha y⟩⟩

private theorem transport {f g : V → V} {a b : ℝ} {x : V}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (ha : a ≠ 0) (hb : b ≠ 0) (eq : ∀ v, f (a • v) = b • g v)
    (bij : Function.Bijective (fderiv ℝ g x)) :
    Function.Bijective (fderiv ℝ f (a • x)) ∧
      a • spatial f (a • x) = b • spatial g x := by
  have h₁ := (hf (a • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul a)
  have h₂ := (hg x).hasFDerivAt.const_smul b
  rw [show f ∘ (fun v : V => a • v) = b • g from funext eq] at h₁
  have he : ⇑(fderiv ℝ f (a • x)) ∘ (fun v : V => a • v) =
      (fun v : V => b • v) ∘ ⇑(fderiv ℝ g x) :=
    funext fun v => DFunLike.congr_fun (h₁.unique h₂) v
  constructor
  · rw [← Function.Bijective.of_comp_iff _ (scalar_bijective ha), he]
    exact (scalar_bijective hb).comp bij
  ext i j
  have h := congrFun he (Pi.single j 1)
  simp only [Function.comp_apply, map_smul] at h
  exact congrFun h i

variable {D : ℕ}

def center (i : Stages D) : V := root (p i.1) (q i.1) i.2

def scale (i : Stages D) : ℕ := D - (i.1.val + 3)

private theorem center_ne (i : Stages D) : center i ≠ 0 := by
  have h := (root_spec (p_ge_two i.1) (q_ge_two i.1) (adjacent i.1) i.2).1
  exact fun e => h (congrFun e 1)

private theorem center_injective (i j : Stages D) (same : scale i = scale j)
    (eq : center i = center j) : i = j := by
  obtain ⟨s, i⟩ := i
  obtain ⟨s', j⟩ := j
  simp only [scale] at same
  have : s = s' := Fin.ext (by omega)
  subst s'
  exact congrArg (Sigma.mk s) (root_injective (p_ge_two s) (q_ge_two s) (adjacent s) eq)

/-- One branch in model coordinates, with regularity transferred back to
the gradient of the common polynomial at each positive parameter. -/
private theorem branch (i : Stages D) :
    ∃ g : ℝ → V, g 0 = center i ∧ ContinuousAt g 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), gradient D t (t ^ scale i • g t) = 0 ∧
        Function.Bijective (fderiv ℝ (gradient D t) (t ^ scale i • g t)) ∧
        0 < (spatial (gradient D t) (t ^ scale i • g t)).det * (stageHessian i).det := by
  have hd : i.1.val + 3 ≤ D := by omega
  have eq := model_zero hd
  obtain ⟨g, init, hc, he⟩ := JetPersistence.persistence (x := center i)
    (model_smooth D (i.1.val + 3))
    (by rw [eq]; exact (root_spec (p_ge_two _) (q_ge_two _) (adjacent _) i.2).2.1)
    (by rw [eq]; exact root_fderiv_bijective (p_ge_two _) (q_ge_two _) (adjacent _) i.2)
  refine ⟨g, init, hc, ?_⟩
  have stable : ∀ᶠ t in 𝓝 0,
      0 < (spatial (model D (i.1.val + 3) t) (g t)).det * (stageHessian i).det := by
    apply ((continuous_det (model_smooth D (i.1.val + 3)) hc).mul
      (continuousAt_const (y := (stageHessian i).det))).eventually (lt_mem_nhds _)
    rw [Pi.mul_apply, eq, init, spatial_grad]
    exact mul_self_pos.mpr (root_spec (p_ge_two _) (q_ge_two _) (adjacent _) i.2).2.2
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    stable.filter_mono nhdsWithin_le_nhds] with t ht hp sign
  have pos : 0 < t := hp
  have smooth : ContDiff ℝ 1 (model D (i.1.val + 3) t) :=
    (model_smooth D _).comp (contDiff_const.prodMk contDiff_id)
  have h := rescale (by omega : 2 ≤ i.1.val + 3) hd t
  unfold scale
  rw [h, ht.1, smul_zero]
  obtain ⟨bij, matrix⟩ := transport ((gradient_smooth D t).differentiable one_ne_zero)
    (smooth.differentiable one_ne_zero) (pow_ne_zero _ pos.ne') (pow_ne_zero _ pos.ne') h ht.2
  refine ⟨rfl, bij, ?_⟩
  have det := congrArg Matrix.det matrix
  rw [Matrix.det_smul, Matrix.det_smul] at det
  apply pos_of_mul_pos_right _ (pow_nonneg (pow_nonneg pos.le (D - (i.1.val + 3)))
    (Fintype.card (Fin 3)))
  rw [← mul_assoc, det, mul_assoc]
  exact mul_pos (by positivity) sign

/-- All stages persist simultaneously. The count is a lower bound for
one polynomial, with no assertion about physical source realization. -/
theorem signed_roots (D : ℕ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ x : Stages D → V,
      Function.Injective x ∧ ∀ i, x i ≠ 0 ∧ fderiv ℝ (nested D t) (x i) = 0 ∧
        Function.Bijective (fderiv ℝ (gradient D t) (x i)) ∧
        0 < (spatial (gradient D t) (x i)).det * (stageHessian i).det := by
  choose g init hc he using (branch (D := D))
  have hn (i : Stages D) : g i 0 ≠ 0 := by rw [init]; exact center_ne i
  have inj := JetPersistence.scale_separation (e := scale) hc hn
    (fun i j same eq => center_injective i j same (by rwa [init, init] at eq))
  have away (i) : ∀ᶠ t in 𝓝[>] (0 : ℝ), g i t ≠ 0 :=
    ((hc i).eventually_ne (hn i)).filter_mono nhdsWithin_le_nhds
  filter_upwards [inj, eventually_all.mpr he, eventually_all.mpr away, self_mem_nhdsWithin]
    with t distinct regular nonzero pos
  refine ⟨_, distinct, fun i =>
    ⟨smul_ne_zero (pow_ne_zero _ (ne_of_gt (show 0 < t from pos))) (nonzero i), ?_,
      (regular i).2⟩⟩
  ext v
  rw [derivative_nested, (regular i).1, zero_dotProduct]
  rfl

/-- Exact index imbalance among the selected points of one polynomial.
Other critical points, including the origin, are outside this count. -/
theorem nested_roots (D : ℕ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ x : Fin (D * (D-1) * (D-2) / 3) → V,
      Function.Injective x ∧
      (∀ i, x i ≠ 0 ∧ fderiv ℝ (nested D t) (x i) = 0 ∧
        Function.Bijective (fderiv ℝ (gradient D t) (x i))) ∧
      2 * (∑ i, if (spatial (gradient D t) (x i)).det < 0 then 1 else 0) =
        D * (D-1) * (D-2) / 3 + δ D := by
  filter_upwards [signed_roots D] with t ht
  obtain ⟨x, inj, h⟩ := ht
  let e := (Fintype.equivFinOfCardEq (card_stages D)).symm
  refine ⟨_, inj.comp e.injective, fun i => ⟨(h (e i)).1, (h (e i)).2.1, (h (e i)).2.2.1⟩, ?_⟩
  have count := twice_neg D
  rw [card_stages] at count
  rw [← count]
  congr 1
  apply Fintype.sum_equiv e
  intro i
  have same : (spatial (gradient D t) (x (e i))).det < 0 ↔ (stageHessian (e i)).det < 0 := by
    rcases mul_pos_iff.mp (h (e i)).2.2.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact iff_of_false ha.not_gt hb.not_gt
    · exact iff_of_true ha hb
  simp only [Function.comp_apply, same]

end
end Max.Hypotheses.Electrostatics.HarmonicJet
