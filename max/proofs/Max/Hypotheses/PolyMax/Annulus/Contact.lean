import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! # Local analytic supports for real traces

A continuous function touched from below by real parts of holomorphic
functions satisfies the maximum principle we need. Squared moduli of
local branches supply such supports without a global labeling. -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

/-- A real trace with a local harmonic minorant attaining its value. -/
structure SupportedAt (u : ℂ → ℝ) (w : ℂ) : Prop where
  continuous : ContinuousAt u w
  touch : ∃ f : ℂ → ℂ, AnalyticAt ℂ f w ∧ (f w).re = u w ∧
    ∀ᶠ z in 𝓝 w, (f z).re ≤ u z

namespace SupportedAt

variable {u v : ℂ → ℝ} {w : ℂ} {f : ℂ → ℂ}

theorem congr (h : SupportedAt u w) (eq : u =ᶠ[𝓝 w] v) : SupportedAt v w := by
  obtain ⟨g,ha,he,le⟩ := h.touch
  refine ⟨h.continuous.congr eq, g,ha,he.trans eq.self_of_nhds,?_⟩
  filter_upwards [le,eq] with z hz ez using hz.trans_eq ez

theorem add (a : SupportedAt u w) (b : SupportedAt v w) :
    SupportedAt (fun z => u z + v z) w := by
  obtain ⟨f,hf,ef,lf⟩ := a.touch
  obtain ⟨g,hg,eg,lg⟩ := b.touch
  refine ⟨a.continuous.add b.continuous,fun z => f z + g z,hf.add hg,?_,?_⟩
  · exact congrArg₂ (· + ·) ef eg
  filter_upwards [lf,lg] with z hf hg using add_le_add hf hg

theorem sub_re (a : SupportedAt u w) (b : AnalyticAt ℂ f w) :
    SupportedAt (fun z => u z - (f z).re) w := by
  obtain ⟨g,hg,eg,lg⟩ := a.touch
  refine ⟨a.continuous.sub (Complex.continuous_re.continuousAt.comp b.continuousAt),
    fun z => g z - f z,hg.sub b,?_,?_⟩
  · exact congrArg (· - (f w).re) eg
  filter_upwards [lg] with z le using sub_le_sub le le_rfl

theorem comp (a : SupportedAt u (f w)) (b : AnalyticAt ℂ f w) :
    SupportedAt (u ∘ f) w := by
  obtain ⟨g,hg,eg,lg⟩ := a.touch
  exact ⟨a.continuous.comp b.continuousAt,g ∘ f,hg.comp b,eg,b.continuousAt.eventually lg⟩

theorem reflect (a : SupportedAt u (conj w)) : SupportedAt (fun z => u (conj z)) w := by
  obtain ⟨g,hg,eg,lg⟩ := a.touch
  have c := Complex.continuous_conj.continuousAt (x := w)
  refine ⟨a.continuous.comp c,conj ∘ g ∘ conj,?_,eg,c.eventually lg⟩
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hg ⊢
  exact (c.eventually hg).mono fun _ h => differentiableAt_conj_conj_iff.mpr h

theorem norm_sq (a : AnalyticAt ℂ f w) : SupportedAt (fun z => ‖f z‖^2) w := by
  let g (z : ℂ) := 2 * (f z * conj (f w)) - (‖f w‖^2 : ℝ)
  have gap (z : ℂ) : ‖f z‖^2 - (g z).re = ‖f z - f w‖^2 := by
    simp only [g,Complex.sub_re,Complex.ofReal_re,two_mul,Complex.add_re,
      Complex.sq_norm,Complex.normSq_sub]
    ring
  refine ⟨a.continuousAt.norm.pow 2,g,
    (analyticAt_const.mul (a.mul analyticAt_const)).sub analyticAt_const,?_,?_⟩
  · have eq := gap w
    simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at eq
    exact (sub_eq_zero.mp eq).symm
  exact Eventually.of_forall fun z => sub_nonneg.mp ((sq_nonneg _).trans_eq (gap z).symm)

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℝ}
    (h : ∀ i ∈ s, SupportedAt (f i) w) : SupportedAt (fun z => ∑ i ∈ s, f i z) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨continuousAt_const,fun _ => 0,analyticAt_const,rfl,Eventually.of_forall fun _ => le_rfl⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end SupportedAt

end
end Max.Hypotheses.PolyMax.Annulus
