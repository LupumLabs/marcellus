import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Parameter
import Max.Hypotheses.PolyMax.Annulus.Trace

/-! # Coefficient-independent complex traces on maximal simple fibers -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset

variable {n D : ℕ} {p : Fin n → Space} {a b : Fin n → ℂ}
  {h : Bounded (Lift.system p) D} {F : Lift.Point n → ℂ}

/-- Work away from the coordinate hyperplanes. They may meet the discriminant. -/
def locus (h : Bounded (Lift.system p) D) :=
  {a ∈ h.good | ∀ i, a i ≠ 0}

def trace (h : Bounded (Lift.system p) D) (F : Lift.Point n → ℂ) (a : Fin n → ℂ) :=
  ∑ z ∈ h.fiber a, F z

def switch (i : Fin n) (j : Fin n) := decide (j ≠ i)

theorem trace_flip (ha : a ∈ h.good) (F : Lift.Point n → ℂ) (s : Fin n → Bool) :
    trace h F (Path.flip s a) = ∑ z ∈ h.fiber a, F (Lift.sign s z) := by
  have inj := (Lift.involutive s).injective.comp
    (Subtype.val_injective (p := fun z => z ∈ h.fiber a))
  have sol (j : h.fiber a) := Lift.simple_sign s ((h.mem).mp j.property)
  rw [trace,← (Bounded.complete ha inj sol).2,sum_image inj.injOn]
  exact sum_attach (h.fiber a) (fun z => F (Lift.sign s z))

private theorem regular (ha : a ∈ locus h) :
    ∀ᶠ t : ℂ in cofinite, a + t • b ∈ locus h := by
  have h₀ : a + (0:ℂ) • b ∈ h.good := by simpa using ha.1
  have full := Bounded.generic (h := h) (u := fun t : ℂ => a + t • b) h₀ (Lift.line p a b)
  have live : ∀ᶠ t : ℂ in cofinite, ∀ i, (a + t • b) i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    by_cases hz : b i = 0
    · exact Eventually.of_forall fun t => by simp [hz,ha.2]
    filter_upwards [eventually_cofinite_ne (-a i / b i)] with t ht e
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e
    exact ht ((eq_div_iff hz).mpr (eq_neg_of_add_eq_zero_right e))
  exact full.and live

theorem analytic_trace (an : ∀ a z, Lift.system p a z = 0 → AnalyticAt ℂ F z)
    {u : ℂ → Fin n → ℂ} (pol : Pencil (Lift.system p ∘ u)) {t : ℂ} (ht : u t ∈ h.good) :
    AnalyticAt ℂ (fun v => trace h F (u v)) t := by
  let J := h.fiber (u t)
  have sol (j : J) : Simple (Lift.system p (u t)) j.val := (h.mem).mp j.property
  obtain ⟨g,base,dg,moving⟩ := pol.branches Subtype.val_injective sol
  have each (j : J) : AnalyticAt ℂ (fun w => F (g j w)) t :=
    (an (u t) _ (by rw [base]; exact (sol j).root)).comp (dg j)
  refine (Finset.analyticAt_fun_sum univ (fun j _ => each j)).congr ?_
  filter_upwards [moving] with v hv
  change (∑ j, F (g j v)) = trace h F (u v)
  rw [trace,← (Bounded.complete (b := u v) ht hv.1 hv.2).2,sum_image hv.1.injOn]

private theorem sum_bound {s : Finset (Lift.Point n)} {C : ℝ} (size : s.card ≤ D)
    (pos : 0 ≤ C) (le : ∀ z ∈ s, ‖F z‖ ≤ C) :
    ‖∑ z ∈ s, F z‖ ≤ D * C := by
  refine (norm_sum_le_of_le s le).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) pos

/-- Only the part odd in one radius needs a square-root estimate. -/
structure Test (p : Fin n → Space) (F : Lift.Point n → ℂ) : Prop where
  analytic : ∀ a z, Lift.system p a z = 0 → AnalyticAt ℂ F z
  comparable : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ a : Fin n → ℂ,
    (∀ i, R ≤ ‖a i‖ ∧ ‖a i‖ ≤ 2*R) → ∀ z, Lift.system p a z = 0 → ‖F z‖ ≤ C
  estimate : ∀ a : Fin n → ℂ, (∀ i, a i ≠ 0) → ∀ i, ∃ A B : ℂ → ℝ,
    Continuous A ∧ Continuous B ∧ ∀ t ≠ 0, 0 ≤ A t ∧ 0 ≤ B t ∧
      ∀ z, Lift.system p (slice a i t) z = 0 →
        ‖F z * t‖ ≤ A t ∧ ‖(F z - F (Lift.sign (switch i) z)) * t‖^2 ≤ B t * ‖t‖

private theorem coord (w : Test p F) (ha : a ∈ locus h) (i : Fin n) :
    Reflected (fun t => trace h F (slice a i t)) ∧
      ContinuousAt (fun t => trace h F (slice a i t)) 1 ∧
        ∀ᶠ t in cofinite, slice a i t ∈ locus h := by
  have atOne : slice a i 1 ∈ h.good := by rw [slice_one]; exact ha.1
  have gen := Bounded.generic atOne (Lift.vary p a i)
  have an (t) (ht : slice a i t ∈ h.good) :=
    analytic_trace (h := h) (u := slice a i) w.analytic (Lift.vary p a i) ht
  refine ⟨⟨gen.mono an,?_⟩,(an _ atOne).continuousAt,?_⟩
  · obtain ⟨A,B,ca,cb,le⟩ := w.estimate a ha.2 i
    refine ⟨fun t => D * A t,fun t => (D:ℝ)^2 * B t,by fun_prop,by fun_prop,?_⟩
    filter_upwards [gen,eventually_cofinite_ne (0:ℂ)] with t ht nt
    obtain ⟨pa,pb,e⟩ := le t nt
    have eq : slice a i (-t) = Path.flip (switch i) (slice a i t) := by
      funext j
      by_cases hji : j = i
      · subst j; simp [Path.flip,switch,slice]
      simp [Path.flip,switch,slice,hji]
    constructor
    · rw [trace,sum_mul]
      exact sum_bound (h.card _) pa fun z hz => (e z ((h.mem).mp hz).root).1
    rw [eq,trace_flip ht,trace,← sum_sub_distrib,sum_mul,mul_assoc ((D:ℝ)^2),
      ← Real.sq_sqrt (mul_nonneg pb (norm_nonneg t)),← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact sum_bound (h.card _) (Real.sqrt_nonneg _) fun z hz =>
      Real.le_sqrt_of_sq_le (e z ((h.mem).mp hz).root).2
  filter_upwards [gen,eventually_cofinite_ne (0:ℂ)] with t ht nt
  refine ⟨ht,fun j => ?_⟩
  by_cases ne : j = i
  · subst j; simp [slice,ha.2,nt]
  simp [slice,ne,ha.2]

theorem Test.independent (w : Test p F) (ha : a ∈ locus h) (hb : b ∈ locus h) :
    trace h F a = trace h F b := by
  obtain ⟨C,hC,box⟩ := w.comparable
  refine parameter_independent (f := trace h F) (L := D * C) (fun _ hx => hx.2)
    (fun _ hx _ => regular hx) (fun x y _ hx =>
      analytic_trace (u := fun t : ℂ => x + t • y) w.analytic (Lift.line p x y) hx.1)
    (fun _ hx i => coord w hx i) ?_ ha hb
  intro R hr x _ bounds
  exact sum_bound (h.card x) hC fun z hz => box _ hr _ bounds z ((h.mem).mp hz).root

theorem Test.reflect (w : Test p F) (ha : a ∈ locus h) (s : Fin n → Bool) :
    trace h F a = ∑ z ∈ h.fiber a, F (Lift.sign s z) := by
  rw [← trace_flip ha.1]
  exact w.independent ha ⟨Lift.good_flip ha.1 s, fun i => by
    cases hi : s i <;> simp [Path.flip,hi,ha.2]⟩

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
