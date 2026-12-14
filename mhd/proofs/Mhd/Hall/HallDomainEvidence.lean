import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Sequences

/-!
# Domain evidence for a symmetric Hall core

The operator results use partially defined operators on a complex Hilbert space.
They apply to a Hall realization once its Hilbert space, dense symmetric core,
and adjoint have been identified. Mathlib's inner product is linear in its
second argument. Conjugating the Green identity gives the first-argument-linear
convention.
-/

namespace Mhd.HallDomainEvidence

open Filter LinearPMap
open scoped Topology

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →ₗ.[ℂ] H}

/-- Closing a dense closable core preserves its Hilbert-space adjoint, including its domain. -/
theorem adjoint_closure_eq (hd : Dense (T.domain : Set H)) (hc : T.IsClosable) :
    T.closure.adjoint = T.adjoint := by
  have hd' : Dense (T.closure.domain : Set H) := Dense.mono T.le_closure.1 hd
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd',
    LinearPMap.adjoint_graph_eq_graph_adjoint hd, ← hc.graph_closure_eq_closure_graph]
  ext p
  rw [Submodule.mem_adjoint_iff, Submodule.mem_adjoint_iff]
  constructor
  · exact fun h a b hab => h a b (T.graph.le_topologicalClosure hab)
  · intro h a b hab
    have hclosed : IsClosed {q : H × H |
        inner ℂ q.2 p.1 - inner ℂ q.1 p.2 = 0} :=
      isClosed_eq ((continuous_snd.inner continuous_const).sub
        (continuous_fst.inner continuous_const)) continuous_const
    exact closure_minimal (fun q hq => h q.1 q.2 hq) hclosed hab

omit [CompleteSpace H] in
/-- Membership in the closed graph requires one sequence approximating both coordinates. -/
theorem mem_graphClosure_iff {x y : H} :
    (x, y) ∈ T.graph.topologicalClosure ↔
      ∃ u : ℕ → T.domain, Tendsto (fun n => (u n : H)) atTop (𝓝 x) ∧
        Tendsto (fun n => T (u n)) atTop (𝓝 y) := by
  change (x, y) ∈ closure (T.graph : Set (H × H)) ↔ _
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨q, hq, hlim⟩
    choose u hu using fun n => T.mem_graph_iff'.mp (hq n)
    have heq : (fun n => ((u n : H), T (u n))) = q := funext hu
    rw [← heq] at hlim
    exact ⟨u, (Prod.tendsto_iff _ _).mp hlim⟩
  · rintro ⟨u, hx, hy⟩
    exact ⟨_, fun n => T.mem_graph (u n), hx.prodMk_nhds hy⟩

/-- A dense symmetric core closes inside its adjoint. -/
theorem symmetric_closure_le_adjoint (hd : Dense (T.domain : Set H))
    (hs : T.IsFormalAdjoint T) : T.closure ≤ T.adjoint := by
  have hext := hs.le_adjoint hd
  have hclosed := LinearPMap.adjoint_isClosed hd
  have hc := hclosed.isClosable.leIsClosable hext
  apply LinearPMap.le_of_le_graph
  rw [← hc.graph_closure_eq_closure_graph]
  exact T.graph.topologicalClosure_minimal (LinearPMap.le_graph_of_le hext) hclosed

/-- Essential self-adjointness is equivalent to simultaneous approximation of each
adjoint vector and its actual adjoint image by entries of the original core graph. -/
theorem essentiallySelfAdjoint_iff_graphApproximation (hd : Dense (T.domain : Set H))
    (hs : T.IsFormalAdjoint T) :
    IsSelfAdjoint T.closure ↔ ∀ v : T.adjoint.domain, ∃ u : ℕ → T.domain,
      Tendsto (fun n => (u n : H)) atTop (𝓝 (v : H)) ∧
      Tendsto (fun n => T (u n)) atTop (𝓝 (T.adjoint v)) := by
  have hc := (LinearPMap.adjoint_isClosed hd).isClosable.leIsClosable (hs.le_adjoint hd)
  rw [LinearPMap.isSelfAdjoint_def, adjoint_closure_eq hd hc]
  constructor
  · intro heq v
    apply mem_graphClosure_iff.mp
    rw [hc.graph_closure_eq_closure_graph, ← heq]
    exact T.adjoint.mem_graph v
  · intro h
    apply le_antisymm _ (symmetric_closure_le_adjoint hd hs)
    apply LinearPMap.le_of_le_graph
    rw [← hc.graph_closure_eq_closure_graph]
    intro p hp
    obtain ⟨v, rfl⟩ := T.adjoint.mem_graph_iff'.mp hp
    exact mem_graphClosure_iff.mpr (h v)

/-- A core-valued regularizer that converges strongly to the identity proves essential
self-adjointness if its Hall commutator tends to zero on every actual adjoint vector. -/
theorem essentiallySelfAdjoint_of_regularizer (hd : Dense (T.domain : Set H))
    (hs : T.IsFormalAdjoint T) (J : ℕ → H → T.domain)
    (hstrong : ∀ x : H, Tendsto (fun n => (J n x : H)) atTop (𝓝 x))
    (hcomm : ∀ v : T.adjoint.domain,
      Tendsto (fun n => T (J n v) - (J n (T.adjoint v) : H)) atTop (𝓝 0)) :
    IsSelfAdjoint T.closure := by
  apply (essentiallySelfAdjoint_iff_graphApproximation hd hs).mpr
  intro v
  exact ⟨fun n => J n v, hstrong v, by
    simpa using (hcomm v).add (hstrong (T.adjoint v))⟩

/-- The shifted operator on the original core. -/
def coreShift (T : H →ₗ.[ℂ] H) (z : ℂ) : T.domain →ₗ[ℂ] H :=
  T.toFun - z • T.domain.subtype

open scoped ComplexConjugate

/-- The annihilator of the shifted core range is the conjugate eigenspace of the
actual adjoint, including the adjoint-domain membership of the vector. -/
theorem mem_orthogonal_coreShift_iff (hd : Dense (T.domain : Set H)) (z : ℂ) (v : H) :
    v ∈ (coreShift T z).rangeᗮ ↔
      ∃ hv : v ∈ T.adjoint.domain, T.adjoint ⟨v, hv⟩ = conj z • v := by
  rw [Submodule.mem_orthogonal']
  have htest (x : T.domain) : inner ℂ v (coreShift T z x) = 0 ↔
      inner ℂ (conj z • v) (x : H) = inner ℂ v (T x) := by
    change inner ℂ v (T x - z • (x : H)) = 0 ↔ _
    rw [inner_sub_right, inner_smul_right, inner_smul_left, starRingEnd_self_apply, sub_eq_zero]
    exact eq_comm
  constructor
  · intro h
    have heq x := (htest x).mp (h _ ⟨x, rfl⟩)
    have hv := LinearPMap.mem_adjoint_domain_of_exists v ⟨_, heq⟩
    exact ⟨hv, LinearPMap.adjoint_apply_eq hd _ heq⟩
  · rintro ⟨hv, hv'⟩ _ ⟨x, rfl⟩
    apply (htest x).mpr
    rw [← hv']
    exact LinearPMap.adjoint_isFormalAdjoint hd ⟨v, hv⟩ x

omit [CompleteSpace H] in
/-- A symmetric core has an isometric shifted graph norm at `i`. -/
theorem norm_coreShift_I_sq (hs : T.IsFormalAdjoint T) (x : T.domain) :
    ‖coreShift T Complex.I x‖ ^ 2 = ‖T x‖ ^ 2 + ‖(x : H)‖ ^ 2 := by
  have him : (inner ℂ (T x) (x : H)).im = 0 := Complex.conj_eq_iff_im.mp
    ((inner_conj_symm (𝕜 := ℂ) (x : H) (T x)).trans (hs x x).symm)
  change ‖T x - Complex.I • (x : H)‖ ^ 2 = _
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_I, one_mul]
  change ‖T x‖ ^ 2 - 2 * (Complex.I * inner ℂ (T x) (x : H)).re + _ = _
  simp [him]

/-- A nonreal adjoint eigenvector cannot lie in the minimal graph domain unless it vanishes. -/
theorem adjoint_eigenvector_outside_minimal (hd : Dense (T.domain : Set H))
    (hs : T.IsFormalAdjoint T) {z : ℂ} (hz : conj z ≠ z)
    (v : T.adjoint.domain) (he : T.adjoint v = z • (v : H))
    (hv : (v : H) ∈ T.closure.domain) : (v : H) = 0 := by
  have hc := (LinearPMap.adjoint_isClosed hd).isClosable.leIsClosable (hs.le_adjoint hd)
  have hd' : Dense (T.closure.domain : Set H) := Dense.mono T.le_closure.1 hd
  have hpair : T.adjoint.IsFormalAdjoint T.closure := by
    rw [← adjoint_closure_eq hd hc]
    exact LinearPMap.adjoint_isFormalAdjoint hd'
  let u : T.closure.domain := ⟨v, hv⟩
  have hu : T.closure u = T.adjoint v := (symmetric_closure_le_adjoint hd hs).2 rfl
  have h := hpair v u
  change inner ℂ (T.adjoint v) (v : H) = inner ℂ (v : H) (T.closure u) at h
  rw [hu, he, inner_smul_left, inner_smul_right] at h
  by_contra hne
  exact hz (mul_right_cancel₀ (inner_self_ne_zero.mpr hne) h)

/-- Vanishing of both deficiency spaces is equivalent to essential self-adjointness.
The converse approximates the output of `T* − i` on the original core, obtains a
graph limit using the shifted norm identity, and identifies the input by injectivity. -/
theorem essentiallySelfAdjoint_iff_bothDeficiency (hd : Dense (T.domain : Set H))
    (hs : T.IsFormalAdjoint T) :
    IsSelfAdjoint T.closure ↔
      (∀ v : T.adjoint.domain, T.adjoint v = Complex.I • (v : H) → (v : H) = 0) ∧
      (∀ v : T.adjoint.domain, T.adjoint v = (-Complex.I) • (v : H) → (v : H) = 0) := by
  have hc := (LinearPMap.adjoint_isClosed hd).isClosable.leIsClosable (hs.le_adjoint hd)
  constructor
  · intro h
    have heq := LinearPMap.isSelfAdjoint_def.mp h
    rw [adjoint_closure_eq hd hc] at heq
    have hm (v : T.adjoint.domain) : (v : H) ∈ T.closure.domain := by
      rw [← heq]
      exact v.2
    constructor <;> intro v hval
    · exact adjoint_eigenvector_outside_minimal hd hs
        (by rw [Ne, Complex.conj_eq_iff_im]; norm_num) v hval (hm v)
    · exact adjoint_eigenvector_outside_minimal hd hs
        (by rw [Ne, Complex.conj_eq_iff_im]; norm_num) v hval (hm v)
  · rintro ⟨hplus, hminus⟩
    let P := coreShift T Complex.I
    have horth : P.rangeᗮ = ⊥ := by
      apply le_antisymm _ bot_le
      intro v hv
      obtain ⟨hv', he⟩ := (mem_orthogonal_coreShift_iff hd Complex.I v).mp hv
      exact hminus ⟨v, hv'⟩ (by simpa only [Complex.conj_I] using he)
    have hrange : Dense (P.range : Set H) := by
      rw [Submodule.dense_iff_topologicalClosure_eq_top,
        ← P.range.orthogonal_orthogonal_eq_closure, horth, Submodule.bot_orthogonal_eq_top]
    apply (essentiallySelfAdjoint_iff_graphApproximation hd hs).mpr
    intro v
    let y := T.adjoint v - Complex.I • (v : H)
    obtain ⟨q, hq, hqLim⟩ := mem_closure_iff_seq_limit.mp (hrange y)
    choose u hu using hq
    have hPu : Tendsto (fun n => P (u n)) atTop (𝓝 y) := by
      simpa only [show (fun n => P (u n)) = q from funext hu] using hqLim
    have hcon (x : T.domain) : ‖(x : H)‖ ≤ ‖P x‖ := by
      have hnorm := norm_coreShift_I_sq hs x
      change ‖P x‖ ^ 2 = _ at hnorm
      nlinarith [sq_nonneg ‖T x‖, norm_nonneg (P x), norm_nonneg (x : H)]
    have hcauchy : CauchySeq (fun n => (u n : H)) := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hPu.cauchySeq ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      have hdif := hcon (u m - u n)
      rw [_root_.map_sub] at hdif
      exact (show dist (u m : H) (u n : H) ≤ dist (P (u m)) (P (u n)) by
        simpa only [dist_eq_norm, Submodule.coe_sub] using hdif).trans_lt (hN m hm n hn)
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hTu : Tendsto (fun n => T (u n)) atTop (𝓝 (y + Complex.I • w)) := by
      have hh := hPu.add (hw.const_smul Complex.I)
      change Tendsto (fun n => T (u n) - Complex.I • (u n : H) + Complex.I • (u n : H))
        atTop _ at hh
      simpa only [sub_add_cancel] using hh
    have hg : (w, y + Complex.I • w) ∈ T.closure.graph := by
      rw [← hc.graph_closure_eq_closure_graph]
      exact mem_graphClosure_iff.mpr ⟨u, hw, hTu⟩
    have hmax := LinearPMap.le_graph_of_le (symmetric_closure_le_adjoint hd hs) hg
    obtain ⟨u', hu', hAu'⟩ := T.adjoint.mem_graph_iff.mp hmax
    have hdiff : T.adjoint (v - u') = Complex.I • ((v - u' : T.adjoint.domain) : H) := by
      change T.adjoint.toFun (v - u') = _
      rw [_root_.map_sub]
      change T.adjoint v - T.adjoint u' = Complex.I • ((v : H) - (u' : H))
      rw [hAu', hu', smul_sub]
      dsimp [y]
      abel
    have heq : (v : H) = w := by
      have hdif := hplus (v - u') hdiff
      change (v : H) - (u' : H) = 0 at hdif
      exact (sub_eq_zero.mp hdif).trans hu'
    refine ⟨u, heq ▸ hw, ?_⟩
    simpa only [← heq, y, sub_add_cancel] using hTu

variable {A : H →ₗ.[ℂ] H}

/-- Enlarging a dense core shrinks the adjoint in graph inclusion. -/
theorem adjoint_le_of_le (hd : Dense (T.domain : Set H)) (hext : T ≤ A) :
    A.adjoint ≤ T.adjoint := by
  have hdA : Dense (A.domain : Set H) := Dense.mono hext.1 hd
  apply LinearPMap.le_of_le_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hdA,
    LinearPMap.adjoint_graph_eq_graph_adjoint hd]
  intro p hp
  rw [Submodule.mem_adjoint_iff] at hp ⊢
  exact fun x y hxy => hp x y (LinearPMap.le_graph_of_le hext hxy)

/-- For any intermediate realization, adjoint membership is exactly annihilation
of its Green pairing against every test in the realization's actual domain. -/
theorem mem_intermediateAdjoint_iff (hd : Dense (T.domain : Set H)) (hext : T ≤ A)
    (v : T.adjoint.domain) :
    (v : H) ∈ A.adjoint.domain ↔
      ∀ u : A.domain, inner ℂ (T.adjoint v) (u : H) = inner ℂ (v : H) (A u) := by
  constructor
  · intro hv u
    let v' : A.adjoint.domain := ⟨v, hv⟩
    have heq : A.adjoint v' = T.adjoint v := (adjoint_le_of_le hd hext).2 rfl
    rw [← heq]
    exact LinearPMap.adjoint_isFormalAdjoint (Dense.mono hext.1 hd) v' u
  · intro h
    exact LinearPMap.mem_adjoint_domain_of_exists _ ⟨T.adjoint v, h⟩

/-- Exact maximality test between a dense core and its adjoint. It checks the whole
adjoint graph, allowing residual data from all boundary components. -/
theorem isSelfAdjoint_iff_greenAnnihilator (hd : Dense (T.domain : Set H))
    (hext : T ≤ A) (hmax : A ≤ T.adjoint) :
    IsSelfAdjoint A ↔ ∀ v : T.adjoint.domain,
      ((v : H) ∈ A.domain ↔
        ∀ u : A.domain, inner ℂ (T.adjoint v) (u : H) = inner ℂ (v : H) (A u)) := by
  rw [LinearPMap.isSelfAdjoint_def]
  constructor
  · intro h v
    have heq := mem_intermediateAdjoint_iff hd hext v
    rwa [h] at heq
  · intro h
    have hanti := adjoint_le_of_le hd hext
    apply LinearPMap.ext
    · ext x
      constructor
      · intro hx
        let v : T.adjoint.domain := ⟨x, hanti.1 hx⟩
        exact (h v).mpr ((mem_intermediateAdjoint_iff hd hext v).mp hx)
      · intro hx
        let v : T.adjoint.domain := ⟨x, hmax.1 hx⟩
        exact (mem_intermediateAdjoint_iff hd hext v).mpr ((h v).mp hx)
    · intro x hx hy
      let v : T.adjoint.domain := ⟨x, hmax.1 hy⟩
      exact (show A.adjoint ⟨x, hx⟩ = T.adjoint v from hanti.2 rfl).trans
        (show A ⟨x, hy⟩ = T.adjoint v from hmax.2 rfl).symm

/-- Suppose a trace factors the Green form on the entire adjoint graph, and an
intermediate operator is cut out there by a linear boundary condition. Its
self-adjointness is equivalent to the condition coinciding with its Green
annihilator inside the attainable trace range. Surjectivity onto the proposed
ambient trace space is unnecessary for this algebraic criterion. -/
theorem isSelfAdjoint_iff_attainableTraceMaximality {V : Type*}
    [AddCommGroup V] [Module ℂ V] (hd : Dense (T.domain : Set H))
    (hext : T ≤ A) (hmax : A ≤ T.adjoint)
    (Γ : T.adjoint.domain →ₗ[ℂ] V) (L : Submodule ℂ V) (ω : V → V → ℂ)
    (hdom : ∀ v : T.adjoint.domain, (v : H) ∈ A.domain ↔ Γ v ∈ L)
    (hgreen : ∀ v u : T.adjoint.domain,
      inner ℂ (T.adjoint v) (u : H) - inner ℂ (v : H) (T.adjoint u) = ω (Γ v) (Γ u)) :
    IsSelfAdjoint A ↔ ∀ b ∈ Set.range Γ, (b ∈ L ↔
      ∀ a ∈ Set.range Γ, a ∈ L → ω b a = 0) := by
  have htest (v : T.adjoint.domain) :
      (∀ a ∈ Set.range Γ, a ∈ L → ω (Γ v) a = 0) ↔
        ∀ u : A.domain, inner ℂ (T.adjoint v) (u : H) = inner ℂ (v : H) (A u) := by
    constructor
    · intro h u
      let w : T.adjoint.domain := ⟨u, hmax.1 u.2⟩
      have hw : A u = T.adjoint w := hmax.2 rfl
      rw [hw]
      exact sub_eq_zero.mp ((hgreen v w).trans (h _ ⟨w, rfl⟩ ((hdom w).mp u.2)))
    · rintro h _ ⟨w, rfl⟩ hw
      let u : A.domain := ⟨w, (hdom w).mpr hw⟩
      have hu : A u = T.adjoint w := hmax.2 rfl
      rw [← hgreen, ← hu]
      exact sub_eq_zero.mpr (h u)
  rw [isSelfAdjoint_iff_greenAnnihilator hd hext hmax]
  constructor
  · rintro h _ ⟨v, rfl⟩
    exact (hdom v).symm.trans ((h v).trans (htest v).symm)
  · intro h v
    exact (hdom v).trans ((h _ ⟨v, rfl⟩).trans (htest v))

end Operators

section CharacteristicBoundary

open MeasureTheory Set
open scoped ContDiff

/-- A zero of a continuous multiplier prevents a uniform squared `L²` inverse
estimate even on smooth tests compactly supported strictly to its right. -/
theorem smoothPacket_at_multiplier_zero {w : ℝ → ℝ} (hw : Continuous w)
    {a b : ℝ} (hab : a < b) (hwa : w a = 0) (C : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioo a b ∧
      C * (∫ t, (w t * f t) ^ 2) < ∫ t, (f t) ^ 2 := by
  let s := {t : ℝ | t < b ∧ C * (w t) ^ 2 < 1}
  have hs : IsOpen s := isOpen_Iio.inter
    (isOpen_lt (continuous_const.mul (hw.pow 2)) continuous_const)
  have hsa : a ∈ s := ⟨hab, by simp [hwa]⟩
  have hnear : ∀ᶠ t in 𝓝[>] a, t ∈ s := mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hsa)
  obtain ⟨x, hx, hax⟩ := (hnear.and (self_mem_nhdsWithin : Ioi a ∈ 𝓝[>] a)).exists
  obtain ⟨f, hsu, hcomp, hsm, _, hfx⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    ((isOpen_Ioi.inter hs).mem_nhds ⟨hax, hx⟩)
  refine ⟨f, hsm, hcomp, fun t ht => ⟨(hsu ht).1, (hsu ht).2.1⟩, ?_⟩
  let F (t : ℝ) := (f t) ^ 2
  let G (t : ℝ) := C * (w t * f t) ^ 2
  have hFc : Continuous F := hsm.continuous.pow 2
  have hGc : Continuous G := continuous_const.mul ((hw.mul hsm.continuous).pow 2)
  have hFk : HasCompactSupport F :=
    hcomp.comp_left (g := fun z : ℝ => z ^ 2) (by norm_num)
  have hwfk : HasCompactSupport (fun t => w t * f t) := hcomp.mul_left
  have hGk : HasCompactSupport G := hwfk.comp_left (g := fun z => C * z ^ 2) (by simp)
  have hpos : 0 < ∫ t, F t - G t := by
    apply (hFc.sub hGc).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hFk.sub hGk) (x := x)
    · intro t
      change 0 ≤ (f t) ^ 2 - C * (w t * f t) ^ 2
      by_cases hft : f t = 0
      · simp [hft]
      · have ht := (hsu (subset_tsupport f hft)).2.2
        nlinarith only [mul_nonneg (sub_nonneg.mpr ht.le) (sq_nonneg (f t))]
    · change (f x) ^ 2 - C * (w x * f x) ^ 2 ≠ 0
      rw [hfx, mul_one, one_pow]
      exact ne_of_gt (sub_pos.mpr hx.2)
  rw [integral_sub (hFc.integrable_of_hasCompactSupport hFk)
    (hGc.integrable_of_hasCompactSupport hGk)] at hpos
  simpa only [F, G, integral_const_mul, sub_pos] using hpos

/-- For the linear null on a sphere of radius `R`, the normal coefficient is
`w(μ) = R(1−3μ²)` in the coordinate `μ = cos θ`. Even where this coefficient is nonzero
on the entire support, no unweighted inverse bound persists as the support approaches
the northern characteristic latitude. These are scalar tangential-current profiles.
Realizability by graph traces of ball fields is a separate analytic obligation. -/
theorem characteristicLatitude_no_uniform_L2_inverse (R C δ : ℝ) (hR : 0 < R) (hδ : 0 < δ) :
    let a := Real.sqrt (1 / 3)
    let w := fun μ : ℝ => R * (1 - 3 * μ ^ 2)
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Ioo a (min 1 (a + δ)) ∧
      (∀ μ ∈ tsupport f, w μ ≠ 0) ∧ C * (∫ μ, (w μ * f μ) ^ 2) < ∫ μ, (f μ) ^ 2 := by
  intro a w
  have ha : a ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a < 1 := by nlinarith
  have hw : Continuous w := continuous_const.mul
    (continuous_const.sub (continuous_const.mul (continuous_id.pow 2)))
  have hwa : w a = 0 := by simp [w, ha]
  obtain ⟨f, hsm, hk, hs, hgap⟩ := smoothPacket_at_multiplier_zero hw
    (lt_min ha1 (by linarith : a < a + δ)) hwa C
  refine ⟨f, hsm, hk, hs, ?_, hgap⟩
  intro μ hμ
  have hlt := (hs hμ).1
  apply mul_ne_zero hR.ne'
  have : a ^ 2 < μ ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < μ + a)]
  linarith

end CharacteristicBoundary

end Mhd.HallDomainEvidence
