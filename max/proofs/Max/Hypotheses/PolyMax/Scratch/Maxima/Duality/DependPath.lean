import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependOpen
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial

/-! # Continuing finite identities along a rational path

Only the germ at zero and the value at one matter. A single fraction realizes
the function at these places. Its denominator may vanish at intermediate
parameters. An identity on a neighbourhood of zero then holds at one.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependPath

open Filter Topology Polynomial

set_option autoImplicit false
noncomputable section

def ends : Filter ℝ := 𝓝 0 ⊔ pure 1

theorem near {P : ℝ → Prop} (h : ∀ᶠ t in ends, P t) : ∀ᶠ t in 𝓝 (0 : ℝ), P t :=
  (eventually_sup.mp h).1

theorem last {P : ℝ → Prop} (h : ∀ᶠ t in ends, P t) : P 1 := (eventually_sup.mp h).2

/-- One fraction represents the function at both ends of the path. -/
def Fraction (f : ℝ → ℝ) : Prop :=
  ∃ p q : ℝ[X], ∀ᶠ t in ends, q.eval t ≠ 0 ∧ f t = p.eval t / q.eval t

namespace Fraction

variable {f g : ℝ → ℝ}

theorem const (r : ℝ) : Fraction (fun _ => r) :=
  ⟨C r,1,Eventually.of_forall (fun _ => by simp)⟩

theorem arg : Fraction (fun t => t) :=
  ⟨X,1,Eventually.of_forall (fun _ => by simp)⟩

theorem congr (hf : Fraction f) (h : ∀ᶠ t in ends, f t = g t) : Fraction g := by
  obtain ⟨p,q,hq⟩ := hf
  exact ⟨p,q, (hq.and h).mono fun _ he => ⟨he.1.1, he.2.symm.trans he.1.2⟩⟩

theorem continuous (hf : Fraction f) : ContinuousAt f 0 := by
  obtain ⟨p,q,hq⟩ := hf
  exact (p.continuousAt.div q.continuousAt (near hq).self_of_nhds.1).congr
    ((near hq).mono (fun t ht => ht.2.symm))

theorem positive (hf : Fraction f) (h₀ : 0 < f 0) (h₁ : 0 < f 1) :
    ∀ᶠ t in ends, 0 < f t :=
  eventually_sup.mpr ⟨hf.continuous.eventually (lt_mem_nhds h₀),h₁⟩

theorem nonzero (hf : Fraction f) (h₀ : f 0 ≠ 0) (h₁ : f 1 ≠ 0) :
    ∀ᶠ t in ends, f t ≠ 0 :=
  eventually_sup.mpr ⟨hf.continuous.eventually_ne h₀,h₁⟩

theorem add (hf : Fraction f) (hg : Fraction g) : Fraction (fun t => f t + g t) := by
  obtain ⟨p,q,hq⟩ := hf
  obtain ⟨u,v,hv⟩ := hg
  refine ⟨p * v + q * u,q * v,?_⟩
  filter_upwards [hq,hv] with t h k
  simp only [eval_mul, eval_add, h.2, k.2]
  exact ⟨mul_ne_zero h.1 k.1, div_add_div _ _ h.1 k.1⟩

theorem mul (hf : Fraction f) (hg : Fraction g) : Fraction (fun t => f t * g t) := by
  obtain ⟨p,q,hq⟩ := hf
  obtain ⟨u,v,hv⟩ := hg
  refine ⟨p * u,q * v,?_⟩
  filter_upwards [hq,hv] with t h k
  simp only [eval_mul, h.2, k.2]
  exact ⟨mul_ne_zero h.1 k.1, div_mul_div_comm ..⟩

theorem sub (hf : Fraction f) (hg : Fraction g) : Fraction (fun t => f t - g t) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem inv (hf : Fraction f) (hne : ∀ᶠ t in ends, f t ≠ 0) :
    Fraction (fun t => (f t)⁻¹) := by
  obtain ⟨p,q,hq⟩ := hf
  refine ⟨q,p,?_⟩
  filter_upwards [hq,hne] with t h k
  exact ⟨fun e => k (by rw [h.2, e, zero_div]), by rw [h.2, inv_div]⟩

theorem div (hf : Fraction f) (hg : Fraction g) (hne : ∀ᶠ t in ends, g t ≠ 0) :
    Fraction (fun t => f t / g t) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hne)

theorem pow (hf : Fraction f) (n : ℕ) : Fraction (fun t => f t ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem sum {ι : Type*} {u : ι → ℝ → ℝ} (s : Finset ι) (h : ∀ i, Fraction (u i)) :
    Fraction (fun t => ∑ i ∈ s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem prod {ι : Type*} {u : ι → ℝ → ℝ} (s : Finset ι) (h : ∀ i, Fraction (u i)) :
    Fraction (fun t => ∏ i ∈ s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const 1
  | insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

/-- The numerator of a nonzero rational expression cannot vanish on an interval. -/
theorem transfer (hf : Fraction f) (hz : ∀ᶠ t in 𝓝 (0 : ℝ), f t = 0) : f 1 = 0 := by
  obtain ⟨p,q,hq⟩ := hf
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), p.IsRoot t := by
    filter_upwards [hz, near hq] with t h e
    exact (div_eq_zero_iff.mp (e.2.symm.trans h)).resolve_right e.1
  have hp : p = 0 := by
    by_contra hn
    exact infinite_of_mem_nhds 0 he (finite_setOf_isRoot hn)
  rw [(last hq).2, hp, eval_zero, zero_div]

theorem frequent (hf : Fraction f) (h : f 1 ≠ 0) :
    ∃ᶠ t in 𝓝 (0 : ℝ), f t ≠ 0 := by
  intro z
  exact h (hf.transfer (z.mono (fun _ e => not_not.mp e)))

end Fraction

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependPath
