import Max.Hypotheses.Electrostatics.KernelInterpolationL2
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Complex parameters for words of real operators

Act on complex-valued real-linear functionals by precomposition. This
gives a complex Banach space on which the operator exponential acts,
while its Taylor coefficients still evaluate real operator powers.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

open NormedSpace MeasureTheory

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℕ}

namespace Rotation

abbrev Dual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℂ

def pull (B : E →L[ℝ] E) : Dual E →L[ℂ] Dual E where
  toFun φ := φ.comp B
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ((ContinuousLinearMap.compL ℝ E E ℂ).flip B).continuous

def atVec (f : E) : Dual E →L[ℂ] ℂ where
  toFun φ := φ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousLinearMap.apply ℝ ℂ f).continuous

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

def shift (B : V →L[ℂ] V) (w : ℂ) : V →L[ℂ] V := exp (w • B)

omit [CompleteSpace V] in
theorem shift_zero (B : V →L[ℂ] V) : shift B 0 = 1 := by simp [shift]

theorem analytic_shift (B : V →L[ℂ] V) (w : ℂ) : AnalyticAt ℂ (shift B) w := by
  have h : AnalyticAt ℂ (fun s : ℂ => s • B) w := by fun_prop
  exact (exp_analytic _).comp h

theorem deriv_shift (B : V →L[ℂ] V) (φ : V) (p : V →L[ℂ] ℂ) (w : ℂ) :
    HasDerivAt (fun u => p (shift B u φ)) (p (B (shift B w φ))) w := by
  let q := p.comp (ContinuousLinearMap.apply ℂ V φ)
  exact q.hasFDerivAt.comp_hasDerivAt w (hasDerivAt_exp_smul_const' B w)

theorem hasSum_shift (B : V →L[ℂ] V) (φ : V) (p : V →L[ℂ] ℂ) (w : ℂ) :
    HasSum (fun n : ℕ => w ^ n / n.factorial * p ((B ^ n) φ)) (p (shift B w φ)) := by
  let q := p.comp (ContinuousLinearMap.apply ℂ V φ)
  refine (q.hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) (w • B))).congr_fun ?_
  intro n
  rw [smul_pow, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change _ = _ * (_ * p ((B ^ n) φ))
  ring

def flow (A : Fin a → V →L[ℂ] V) (l : List (Fin a)) (z : Fin a → ℂ) : V →L[ℂ] V :=
  (l.reverse.map fun i => shift (A i) (z i)).prod

theorem analytic_flow (A : Fin a → V →L[ℂ] V) (l : List (Fin a)) (z : Fin a → ℂ) :
    AnalyticAt ℂ (flow A l) z := by
  change AnalyticAt ℂ (fun u => flow A l u) z
  induction l using List.reverseRecOn with
  | nil => simpa [flow] using
      (analyticAt_const (𝕜 := ℂ) (v := (1 : V →L[ℂ] V)) (x := z))
  | append_singleton l i ih =>
    have h : AnalyticAt ℂ (fun w : Fin a → ℂ => shift (A i) (w i)) z :=
      (analytic_shift _ _).comp (f := fun w : Fin a → ℂ => w i)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin a => ℂ) i).analyticAt z)
    simpa [flow] using h.fun_mul ih

end

def step (B : E →L[ℝ] E) (φ : Dual E) (f : E) (w : ℂ) : ℂ :=
  shift (pull B) w φ f

theorem analytic_step (B : E →L[ℝ] E) (φ : Dual E) (f : E) (w : ℂ) :
    AnalyticAt ℂ (step B φ f) w := by
  let p := (atVec f).comp (ContinuousLinearMap.apply ℂ (Dual E) φ)
  exact (p.analyticAt _).comp (analytic_shift (pull B) w)

theorem deriv_step (B : E →L[ℝ] E) (φ : Dual E) (f : E) (w : ℂ) :
    HasDerivAt (step B φ f) (step B φ (B f) w) w :=
  deriv_shift (pull B) φ (atVec f) w

theorem hasSum_step (B : E →L[ℝ] E) (φ : Dual E) (f : E) (w : ℂ) :
    HasSum (fun n : ℕ => w ^ n / n.factorial * φ ((B ^ n) f)) (step B φ f w) := by
  have pow (n : ℕ) (u : E) : (pull B ^ n) φ u = φ ((B ^ n) u) := by
    induction n generalizing u with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ, mul_apply_eq_comp, mul_apply_eq_comp (B ^ n)]
      exact ih (B u)
  refine (hasSum_shift (pull B) φ (atVec f) w).congr_fun ?_
  intro n
  exact congrArg (fun b => w ^ n / n.factorial * b) (pow n f).symm

variable (ev : E →L[ℝ] ℝ) (A : Fin a → E →L[ℝ] E)

def run (l : List (Fin a)) (z : Fin a → ℂ) : Dual E :=
  flow (fun i => pull (A i)) l z (Complex.ofRealCLM.comp ev)

theorem run_nil (z : Fin a → ℂ) (f : E) : run ev A [] z f = ev f := by
  simp [run, flow]

theorem run_snoc (l : List (Fin a)) (i : Fin a) (z : Fin a → ℂ) (f : E) :
    run ev A (l ++ [i]) z f = step (A i) (run ev A l z) f (z i) := by
  simp [run, flow, step]

theorem analytic_run (l : List (Fin a)) (f : E) (z : Fin a → ℂ) :
    AnalyticAt ℂ (fun w => run ev A l w f) z := by
  let p := (atVec f).comp (ContinuousLinearMap.apply ℂ (Dual E) (Complex.ofRealCLM.comp ev))
  exact (p.analyticAt _).comp (analytic_flow (fun i => pull (A i)) l z)

end Rotation

open Rotation

/-- The ordered exponential family, evaluated by a real point functional. -/
def family (ev : E →L[ℝ] ℝ) (A : Fin a → E →L[ℝ] E) (f : E) (z : Fin a → ℂ) : ℂ :=
  run ev A (List.finRange a) z f

variable (ev : E →L[ℝ] ℝ) (A : Fin a → E →L[ℝ] E) (f : E)

theorem analytic_family (z : Fin a → ℂ) : AnalyticAt ℂ (family ev A f) z :=
  analytic_run ev A _ f z

theorem family_zero : family ev A f 0 = ev f := by
  simp [family, run, flow, shift_zero]

private theorem word_snoc {H G : (Fin a → ℂ) → ℂ} (hH : ∀ z, AnalyticAt ℂ H z)
    (hG : ∀ z, AnalyticAt ℂ G z) (l : List (Fin a)) (i : Fin a) (hi : i ∉ l)
    (h : ∀ z : Fin a → ℂ, z i = 0 →
      HasDerivAt (fun u : ℂ => H (z + u • Pi.single i 1)) (G z) 0)
    (z : Fin a → ℂ) (hz : z i = 0) :
    wordDeriv H (l ++ [i]) z = wordDeriv G l z := by
  induction l generalizing z with
  | nil =>
    simpa [wordDeriv] using (hasDerivAt_word hH i [] z 0).unique (h z hz)
  | cons j l ih =>
    have hne : i ≠ j := fun h => hi (List.mem_cons.mpr (.inl h))
    have hi' : i ∉ l := fun h => hi (List.mem_cons_of_mem _ h)
    have hd := (hasDerivAt_word hH j (l ++ [i]) z 0).unique
      ((hasDerivAt_word hG j l z 0).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u => ih hi' _ (by
          simp [hz, Pi.single_eq_of_ne hne])))
    simpa using hd

private theorem word_run (l : List (Fin a)) (hl : l.Nodup) :
    wordDeriv (fun z => run ev A l z f) l 0 =
      ev (l.foldr (fun i v => A i v) f) := by
  induction l using List.reverseRecOn generalizing f with
  | nil => exact run_nil ev A 0 f
  | append_singleton l i ih =>
    obtain ⟨hl', _, hd⟩ := List.nodup_append.mp hl
    have hi : i ∉ l := fun h => hd i h i (by simp) rfl
    rw [word_snoc (analytic_run ev A (l ++ [i]) f) (analytic_run ev A l (A i f))
      l i hi _ 0 rfl]
    · simpa using ih (A i f) hl'
    intro z hz
    have he (u : ℂ) : run ev A l (z + u • Pi.single i 1) = run ev A l z := by
      unfold run flow
      congr 2
      apply List.map_congr_left
      intro j hj
      have hji : j ≠ i := hd j (List.mem_reverse.mp hj) i (by simp)
      simp [Pi.single_eq_of_ne hji]
    have hd₀ := deriv_step (A i) (run ev A l z) f 0
    rw [show step (A i) (run ev A l z) (A i f) 0 = run ev A l z (A i f) by
      simp [step, shift_zero]] at hd₀
    apply hd₀.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun u => by simp [run_snoc, he, hz]

theorem wordDeriv_family :
    wordDeriv (family ev A f) (List.finRange a) 0 =
      ev ((List.finRange a).foldr (fun i v => A i v) f) :=
  word_run ev A f _ (List.nodup_finRange a)

theorem family_measurable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (eval : X → E →L[ℝ] ℝ)
    (hmeas : ∀ v, AEStronglyMeasurable (fun x => eval x v) μ)
    (B : Fin a → E →L[ℝ] E) (v : E) (z : Fin a → ℂ) :
    AEStronglyMeasurable (fun x => family (eval x) B v z) μ := by
  unfold family
  generalize List.finRange a = l
  induction l using List.reverseRecOn generalizing v with
  | nil =>
    simp only [run_nil]
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable (hmeas v)
  | append_singleton l i ih =>
    simp only [run_snoc, ← (hasSum_step _ _ _ _).tsum_eq]
    exact AEStronglyMeasurable.tsum fun n => (ih ((B i ^ n) v)).const_mul _

section Product

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem step_mul (φ : Dual E) (ψ : Dual F) (χ : Dual G)
    (B : E →L[ℝ] E) (C : F →L[ℝ] F) (D : G →L[ℝ] G)
    (m : E → F → G) (he : ∀ u v, χ (m u v) = φ u * ψ v)
    (hd : ∀ u v, D (m u v) = m (B u) v + m u (C v)) (u : E) (v : F) (w : ℂ) :
    step D χ (m u v) w = step B φ u w * step C ψ v w := by
  let δ (x : E) (y : F) := step D χ (m x y) - step B φ x * step C ψ y
  have ha (x : E) (y : F) (z : ℂ) : AnalyticAt ℂ (δ x y) z :=
    (analytic_step _ _ _ _).sub ((analytic_step _ _ _ _).mul (analytic_step _ _ _ _))
  have hδ (x : E) (y : F) : deriv (δ x y) = δ (B x) y + δ x (C y) := by
    funext t
    rw [show deriv (δ x y) t = _ from
      ((deriv_step D χ (m x y) t).sub ((deriv_step B φ x t).mul (deriv_step C ψ y t))).deriv]
    simp only [δ, hd, step, map_add, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  have hz (n : ℕ) (x : E) (y : F) : iteratedDeriv n (δ x y) 0 = 0 := by
    induction n generalizing x y with
    | zero => simp [δ, step, shift_zero, he]
    | succ n ih =>
      rw [iteratedDeriv_succ', hδ, iteratedDeriv_add
        (ha _ _ _).contDiffAt (ha _ _ _).contDiffAt, ih, ih, add_zero]
  have ht : analyticOrderAt (δ u v) 0 = ⊤ := by
    by_contra h
    let N := (analyticOrderAt (δ u v) 0).toNat
    have hle : ↑(N + 1) ≤ analyticOrderAt (δ u v) 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha u v 0)).mpr (fun i _ => hz i u v)
    exact (Nat.not_succ_le_self N) (ENat.coe_le_coe.mp (hle.trans_eq (ENat.coe_toNat h).symm))
  have hA : AnalyticOnNhd ℂ (δ u v) Set.univ := fun z _ => ha u v z
  exact sub_eq_zero.mp (hA.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_univ (Set.mem_univ 0)
    (analyticOrderAt_eq_top.mp ht) (Set.mem_univ w))

/-- The Leibniz rule suffices for a product identity at all complex parameters.
A zero generator on one factor accounts for scalar terms in the other. -/
theorem family_mul (evE : E →L[ℝ] ℝ) (evF : F →L[ℝ] ℝ) (evG : G →L[ℝ] ℝ)
    (B : Fin a → E →L[ℝ] E) (C : Fin a → F →L[ℝ] F) (D : Fin a → G →L[ℝ] G)
    (m : E → F → G) (he : ∀ u v, evG (m u v) = evE u * evF v)
    (hd : ∀ i u v, D i (m u v) = m (B i u) v + m u (C i v))
    (u : E) (v : F) (z : Fin a → ℂ) :
    family evG D (m u v) z = family evE B u z * family evF C v z := by
  unfold family
  generalize List.finRange a = l
  induction l using List.reverseRecOn generalizing u v with
  | nil => simp [run_nil, he]
  | append_singleton l i ih =>
    simp only [run_snoc]
    exact step_mul _ _ _ _ _ _ m ih (hd i) _ _ _

end Product

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
