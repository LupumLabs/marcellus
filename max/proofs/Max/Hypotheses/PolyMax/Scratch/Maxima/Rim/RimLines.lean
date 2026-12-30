import Max.Hypotheses.PolyMax.Offplane.Three.Line
import Max.Hypotheses.PolyMax.Offplane.Three.Fold
import Max.Hypotheses.PolyMax.Offplane.Three.Phase

/-!
# `Rim.injOn` with one normal per point (claim S-lines)

`Rim.injOn_of_lines`: the conclusion of `Rim.injOn` (F is injective on K) with the hypothesis
`turns` (for every n ≠ 0 at most one parameter of a period where the image of the derivative of F
is across n) asked only for one normal per point z of K: the normal n of a line through F z and the
image of a cusp. The other hypotheses, `cusps` and `sharp`, are those of `Rim.injOn`.

This is repair (a) of `reports/Rim.txt`, section 5 (claim S-lines; verdict valid in
`reports/RimCheck.txt`, section 6), proposed there for one-sided sums with m ≥ 3 positive charges,
where `turns` itself fails (claim R-turns). The hypothesis `line` holds in both counterexamples B2
and B3 (`Verify.lean`, `v one`) but is not proved.

Written by the checker of the fifteenth session, round two (`RimLines.lean` of `max.oLBHV4sy`):
lines 1 to 599 of the library file `Max/Hypotheses/PolyMax/Offplane/Three/Rim.lean` (module
`Max.Hypotheses.PolyMax.Offplane.Three.Rim`), unchanged, then the new theorem, whose proof is that
of `Rim.injOn` from `have hd` on with `turns n hn` replaced by the set given by `line`. The proof
uses the private lemmas `side_choice`, `Rim.hasLine`, `Rim.crit`, `Rim.cusp_crit`,
`Rim.finish` of that file, so the copy is kept: the structure `Rim` and the lemmas here are copies
of the library's, in the namespace of this module (`Rim` here is not the library's `Rim`). Axioms:
propext, Classical.choice, Quot.sound. Moved with a namespace (and the opens it forces); the
`#print axioms` line is dropped, nothing else is changed.

The library file's docstring follows.
-/

/-!
# A map of a planar region that folds along the frontier

`Rim K F μ x κ` collects the setting. K is an open set of the plane with
compact closure; F is continuous on the closure of K and agrees near
each point of K with a homeomorphism. The frontier of K is the range of
a curve x of period 2π with a derivative that is never zero. Near each
point of the frontier, K is the set where μ is positive and the closure
of K lies where μ is nonnegative; μ vanishes on the frontier with a
derivative that is not zero. F and μ are twice continuously
differentiable at the points of the frontier, and κ ψ is a vector, not
zero, that the derivative of F at x ψ kills: the frontier is a fold of
F. A cusp is a parameter ψ at which the derivative of μ kills κ ψ, so
that the kernel direction is tangent to the frontier.

`Rim.injOn`: F is injective on K under three more hypotheses.

* For each vector n ≠ 0 at most one parameter of a period has the image
  of the derivative of F across n, that is, parallel to the lines across
  n.
* A period holds at most three cusps.
* At a cusp, for each n to which the image of the derivative of F is
  not orthogonal, the combination of μ and of the product of n with F
  that has derivative zero at the cusp has a negative second derivative
  along the kernel direction.

Proof. Let two points of K have one image P, and take the line through P
and the image of a cusp, or any line through P if there is no cusp. The
function "product of n with F minus that of P" along the frontier has a
derivative that vanishes only at cusps and where the image of the
derivative of F is along the line, so at most four times in a period; by
Rolle's theorem on the circle (`Phase.rolle`) the frontier points on the
line number at most that, counted twice where the derivative vanishes.
At a frontier point on the line that is no cusp and where the line is
not along the image, the points of the closure of K sent into the line
form one arc on which the position along the line is injective
(`Fold.injOn`); at a cusp where the line is not along the image the
frontier point is isolated among them (`Fold.isolated`). The count
leaves, on one side of P, at most one frontier point of the first kind
and none of unknown kind, and `Line.subsingleton` gives one point of K
over P.

`Rim.over`: under the first two hypotheses at most two points of the
frontier have a given image P. Take the line through P and the image of
a cusp that is not over P, or any line through P if every cusp is over
P. The parameters over P are zeros of the function above, and a cusp on
the line is a common zero of it and of its derivative. As the derivative
has at most one zero more than there are cusps, `Phase.rolle` leaves at
most two parameters over P.

`Rim.apart`: if F is injective on K, a point z of K and a point w of the
frontier have different images. F is a homeomorphism near z, so the
values near F z are taken near z. If F w = F z, points of K near w have
values near F z, taken a second time near z.
-/


namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Rim.RimLines

open Max.Hypotheses.PolyMax.Offplane
open Set Filter Topology Max.Hypotheses.PolyMax.Offplane.Line
open scoped Real

set_option autoImplicit false

/-- A map F of an open planar set K with compact closure that agrees near each point of K
with a homeomorphism and folds along the frontier: the frontier is the curve x of period 2π,
K is locally the set where μ is positive, and κ spans the kernel direction of the
derivative of F along the frontier. -/
structure Rim (K : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ × ℝ) (μ : ℝ × ℝ → ℝ) (x κ : ℝ → ℝ × ℝ) :
    Prop where
  /-- K is open. -/
  opn : IsOpen K
  /-- The closure of K is compact. -/
  compact : IsCompact (closure K)
  /-- F is continuous on the closure of K. -/
  cont : ContinuousOn F (closure K)
  /-- F agrees near each point of K with a homeomorphism. -/
  loc : ∀ z ∈ K, ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), z ∈ φ.source ∧ EqOn φ F φ.source
  /-- The frontier of K is the range of x. -/
  rim : frontier K = range x
  /-- x has period 2π. -/
  period : ∀ ψ, x (ψ + 2 * π) = x ψ
  /-- x has a derivative. -/
  smooth : ∀ ψ, HasDerivAt x (deriv x ψ) ψ
  /-- The derivative of x is never zero. -/
  speed : ∀ ψ, deriv x ψ ≠ 0
  /-- Near the frontier μ is nonnegative on the closure of K and K holds the points where μ
  is positive. -/
  side : ∀ ψ, ∀ᶠ z in 𝓝 (x ψ), (z ∈ closure K → 0 ≤ μ z) ∧ (0 < μ z → z ∈ K)
  /-- μ is twice continuously differentiable at the frontier. -/
  μ2 : ∀ ψ, ContDiffAt ℝ 2 μ (x ψ)
  /-- F is twice continuously differentiable at the frontier. -/
  F2 : ∀ ψ, ContDiffAt ℝ 2 F (x ψ)
  /-- μ vanishes on the frontier. -/
  zero : ∀ ψ, μ (x ψ) = 0
  /-- The derivative of μ is not zero on the frontier. -/
  dμ : ∀ ψ, fderiv ℝ μ (x ψ) ≠ 0
  /-- κ is not zero. -/
  κ0 : ∀ ψ, κ ψ ≠ 0
  /-- The derivative of F on the frontier kills κ. -/
  ker : ∀ ψ, fderiv ℝ F (x ψ) (κ ψ) = 0

/-- Two vectors of the plane killed by a functional that is not zero are proportional. -/
private lemma plane_ker {ℓ : ℝ × ℝ →L[ℝ] ℝ} (h0 : ℓ ≠ 0) {a b : ℝ × ℝ} (a0 : a ≠ 0)
    (ha : ℓ a = 0) (hb : ℓ b = 0) : ∃ t : ℝ, b = t • a := by
  have form : ∀ v : ℝ × ℝ, ℓ v = v.1 * ℓ (1,0) + v.2 * ℓ (0,1) := fun v => by
    have hv : v = v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ) := by
      ext <;> simp
    conv_lhs => rw [hv]
    simp only [map_add,map_smul,smul_eq_mul]
  have pq : ℓ (1,0) ≠ 0 ∨ ℓ (0,1) ≠ 0 := by
    by_contra h
    rcases not_or.mp h with ⟨h1,h2⟩
    refine h0 (ContinuousLinearMap.ext fun v => ?_)
    rw [form v,not_not.mp h1,not_not.mp h2]
    simp
  rw [form a] at ha
  rw [form b] at hb
  have det : b.1 * a.2 - b.2 * a.1 = 0 := by
    rcases pq with p | q
    · have h : ℓ (1,0) * (b.1 * a.2 - b.2 * a.1) = 0 := by
        linear_combination a.2 * hb - b.2 * ha
      exact (mul_eq_zero.mp h).resolve_left p
    · have h : ℓ (0,1) * (b.1 * a.2 - b.2 * a.1) = 0 := by
        linear_combination b.1 * ha - a.1 * hb
      exact (mul_eq_zero.mp h).resolve_left q
  have a12 : a.1 ≠ 0 ∨ a.2 ≠ 0 := by
    by_contra h
    rcases not_or.mp h with ⟨h1,h2⟩
    exact a0 (Prod.ext (not_not.mp h1) (not_not.mp h2))
  rcases a12 with h | h
  · refine ⟨b.1 / a.1,Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst,smul_eq_mul]
      field_simp
    · simp only [Prod.smul_snd,smul_eq_mul]
      field_simp
      linear_combination -det
  · refine ⟨b.2 / a.2,Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst,smul_eq_mul]
      field_simp
      linear_combination det
    · simp only [Prod.smul_snd,smul_eq_mul]
      field_simp

/-- A functional of the plane that vanishes on a vector, not zero, killed by a second
functional, not zero, is a multiple of the second. -/
private lemma plane_par {ℓ m : ℝ × ℝ →L[ℝ] ℝ} (m0 : m ≠ 0) {a : ℝ × ℝ} (a0 : a ≠ 0)
    (ha : ℓ a = 0) (hm : m a = 0) : ∃ c : ℝ, ∀ v, ℓ v = c * m v := by
  obtain ⟨w,hw⟩ : ∃ w, m w ≠ 0 := by
    by_contra h
    exact m0 (ContinuousLinearMap.ext fun v => by
      by_contra hv
      exact h ⟨v,hv⟩)
  refine ⟨ℓ w / m w,fun v => ?_⟩
  have kill : m (v - (m v / m w) • w) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul]
    field_simp
    ring
  obtain ⟨t,ht⟩ := plane_ker m0 a0 hm kill
  have lin : ℓ (v - (m v / m w) • w) = 0 := by
    rw [ht,map_smul,ha,smul_zero]
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at lin
  rw [lin]
  ring

/-- Of two sets of parameters, one with at most one element and one with at most two, and
with at most one if the first is not empty, one side of a level leaves no element of the
first and at most one of the second. -/
private lemma side_choice {T U : Set ℝ} {h : ℝ → ℝ} (hU : U.Subsingleton) (hT : T.encard ≤ 2)
    (hUT : U.Nonempty → T.Subsingleton) :
    ((∀ ψ ∈ U, ¬0 < h ψ) ∧ {ψ | ψ ∈ T ∧ 0 < h ψ}.Subsingleton) ∨
      ((∀ ψ ∈ U, ¬h ψ < 0) ∧ {ψ | ψ ∈ T ∧ h ψ < 0}.Subsingleton) := by
  by_cases ne : U.Nonempty
  · obtain ⟨u,hu⟩ := ne
    have sub := hUT ⟨u,hu⟩
    by_cases pos : 0 < h u
    · refine Or.inr ⟨fun ψ hψ => ?_,sub.anti fun ψ hψ => hψ.1⟩
      rw [hU hψ hu]
      exact not_lt.mpr pos.le
    · refine Or.inl ⟨fun ψ hψ => ?_,sub.anti fun ψ hψ => hψ.1⟩
      rw [hU hψ hu]
      exact pos
  · have none : ∀ ψ ∈ U, False := fun ψ hψ => ne ⟨ψ,hψ⟩
    by_cases S : {ψ | ψ ∈ T ∧ 0 < h ψ}.Subsingleton
    · exact Or.inl ⟨fun ψ hψ => (none ψ hψ).elim,S⟩
    · refine Or.inr ⟨fun ψ hψ => (none ψ hψ).elim,?_⟩
      obtain ⟨a,ha,b,hb,ab⟩ := not_subsingleton_iff.mp S
      intro c hc d hd
      exfalso
      have ca : c ≠ a := fun e => by
        rw [e] at hc
        exact lt_asymm hc.2 ha.2
      have cb : c ≠ b := fun e => by
        rw [e] at hc
        exact lt_asymm hc.2 hb.2
      have three : ({c, a, b} : Set ℝ).encard = 3 := by
        rw [encard_insert_of_notMem (by
          rintro (e | e)
          · exact ca e
          · exact cb e),encard_pair ab]
        rfl
      have le := encard_le_encard (show ({c, a, b} : Set ℝ) ⊆ T from by
        rintro ψ (e | e | e)
        · exact e ▸ hc.1
        · exact e ▸ ha.1
        · exact e ▸ hb.1)
      rw [three] at le
      exact absurd (le.trans hT) (by decide)

namespace Rim

variable {K : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ} {μ : ℝ × ℝ → ℝ} {x κ : ℝ → ℝ × ℝ}

private lemma hasF (rim : Rim K F μ x κ) (ψ : ℝ) :
    HasFDerivAt F (fderiv ℝ F (x ψ)) (x ψ) :=
  ((rim.F2 ψ).differentiableAt (by norm_num)).hasFDerivAt

private lemma hasμ (rim : Rim K F μ x κ) (ψ : ℝ) :
    HasFDerivAt μ (fderiv ℝ μ (x ψ)) (x ψ) :=
  ((rim.μ2 ψ).differentiableAt (by norm_num)).hasFDerivAt

/-- The product of n with F, less a constant, as a function near the frontier. -/
private lemma hasA (rim : Rim K F μ x κ) (n P : ℝ × ℝ) (ψ : ℝ) :
    HasFDerivAt (fun z => dot n (F z) - dot n P) ((dotL n).comp (fderiv ℝ F (x ψ))) (x ψ) := by
  have h := ((dotL n).hasFDerivAt.comp (x ψ) (rim.hasF ψ)).sub_const (dot n P)
  have e : (fun z => dot n (F z) - dot n P) = fun z => (dotL n ∘ F) z - dot n P := by
    funext z
    rw [Function.comp_apply,dotL_apply]
  rw [e]
  exact h

private lemma contA (rim : Rim K F μ x κ) (n P : ℝ × ℝ) (ψ : ℝ) :
    ContDiffAt ℝ 2 (fun z => dot n (F z) - dot n P) (x ψ) := by
  have h := ((dotL n).contDiff.contDiffAt.comp (x ψ) (rim.F2 ψ)).sub
    (contDiffAt_const (c := dot n P))
  have e : (fun z => dot n (F z) - dot n P) = fun z => (dotL n ∘ F) z - dot n P := by
    funext z
    rw [Function.comp_apply,dotL_apply]
  rw [e]
  exact h

/-- The product of n with F along the frontier, less a constant, and its derivative. -/
private lemma hasLine (rim : Rim K F μ x κ) (n P : ℝ × ℝ) (ψ : ℝ) :
    HasDerivAt (fun ψ => dot n (F (x ψ)) - dot n P)
      (dot n (fderiv ℝ F (x ψ) (deriv x ψ))) ψ := by
  have h1 : HasDerivAt (fun ψ => F (x ψ)) (fderiv ℝ F (x ψ) (deriv x ψ)) ψ :=
    (rim.hasF ψ).comp_hasDerivAt ψ (rim.smooth ψ)
  have h2 := (dotL n).hasFDerivAt.comp_hasDerivAt ψ h1
  simp only [Function.comp_def,dotL_apply] at h2
  exact h2.sub_const _

/-- The velocity of the frontier is killed by the derivative of μ. -/
private lemma tangent (rim : Rim K F μ x κ) (ψ : ℝ) : fderiv ℝ μ (x ψ) (deriv x ψ) = 0 := by
  have h : HasDerivAt (fun ψ => μ (x ψ)) (fderiv ℝ μ (x ψ) (deriv x ψ)) ψ :=
    (rim.hasμ ψ).comp_hasDerivAt ψ (rim.smooth ψ)
  have h0 : HasDerivAt (fun ψ => μ (x ψ)) 0 ψ := by
    simp only [rim.zero]
    exact hasDerivAt_const ψ 0
  exact h.unique h0

/-- Where the derivative of the product along the frontier vanishes, there is a cusp or the
image of the derivative of F is across n. -/
private lemma crit (rim : Rim K F μ x κ) (n : ℝ × ℝ) {ψ : ℝ}
    (h : dot n (fderiv ℝ F (x ψ) (deriv x ψ)) = 0) :
    fderiv ℝ μ (x ψ) (κ ψ) = 0 ∨ ∀ v, dot n (fderiv ℝ F (x ψ) v) = 0 := by
  by_cases cu : fderiv ℝ μ (x ψ) (κ ψ) = 0
  · exact Or.inl cu
  · refine Or.inr fun v => ?_
    have kill : fderiv ℝ μ (x ψ)
        (v - (fderiv ℝ μ (x ψ) v / fderiv ℝ μ (x ψ) (κ ψ)) • κ ψ) = 0 := by
      rw [map_sub,map_smul,smul_eq_mul]
      field_simp
      ring
    obtain ⟨t,ht⟩ := plane_ker (rim.dμ ψ) (rim.speed ψ) (rim.tangent ψ) kill
    have hv : v = (fderiv ℝ μ (x ψ) v / fderiv ℝ μ (x ψ) (κ ψ)) • κ ψ + t • deriv x ψ := by
      rw [← ht]
      abel
    rw [hv,map_add,map_smul,map_smul,rim.ker ψ,smul_zero,zero_add]
    have lin : dot n (t • fderiv ℝ F (x ψ) (deriv x ψ)) =
        t * dot n (fderiv ℝ F (x ψ) (deriv x ψ)) := by
      simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [lin,h,mul_zero]

/-- At a cusp the derivative of the product along the frontier vanishes. -/
private lemma cusp_crit (rim : Rim K F μ x κ) (n : ℝ × ℝ) {ψ : ℝ}
    (cu : fderiv ℝ μ (x ψ) (κ ψ) = 0) : dot n (fderiv ℝ F (x ψ) (deriv x ψ)) = 0 := by
  obtain ⟨t,ht⟩ := plane_ker (rim.dμ ψ) (rim.κ0 ψ) cu (rim.tangent ψ)
  rw [ht,map_smul,rim.ker ψ,smul_zero]
  simp [dot]

/-- A frontier point on the line that is no cusp and where the line is not along the image
of the derivative: the position is injective near it on the fibre. -/
private lemma fold_inj (rim : Rim K F μ x κ) {n : ℝ × ℝ} (hn : n ≠ 0) (P : ℝ × ℝ) {ψ : ℝ}
    (on : dot n (F (x ψ)) = dot n P) (nc : fderiv ℝ μ (x ψ) (κ ψ) ≠ 0)
    (tr : ∃ v, dot n (fderiv ℝ F (x ψ) v) ≠ 0) :
    ∃ W ∈ 𝓝[fibre K F n P] (x ψ), InjOn (fun z => dot (turn n) (F z)) W := by
  have dA := (rim.hasA n P ψ).fderiv
  have hB : ∀ᶠ z in 𝓝 (x ψ), ContinuousAt (fun z => dot (turn n) (F z)) z :=
    ((rim.F2 ψ).eventually (by norm_num)).mono fun z hz =>
      (continuous_dot (turn n)).continuousAt.comp hz.continuousAt
  have A0 : fderiv ℝ (fun z => dot n (F z) - dot n P) (x ψ) ≠ 0 := by
    rw [dA]
    intro h
    obtain ⟨v,hv⟩ := tr
    apply hv
    have hv' := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) h
    simpa only [ContinuousLinearMap.comp_apply,dotL_apply,zero_apply]
      using hv'
  have loc : ∀ᶠ z in 𝓝 (x ψ), 0 < μ z → ∃ U ∈ 𝓝 z,
      InjOn (fun w => (dot n (F w) - dot n P, dot (turn n) (F w))) U :=
    (rim.side ψ).mono fun z hz pos => by
      obtain ⟨φ,zφ,eq⟩ := rim.loc z (hz.2 pos)
      refine ⟨φ.source,φ.open_source.mem_nhds zφ,fun a ha b hb e => ?_⟩
      have e1 : dot n (F a) = dot n (F b) := by
        linarith [(Prod.mk.inj e).1]
      have Fab : F a = F b := Line.ext hn e1 (Prod.mk.inj e).2
      rw [← eq ha,← eq hb] at Fab
      exact φ.injOn ha hb Fab
  obtain ⟨W,hW,inj⟩ := Fold.injOn (A := fun z => dot n (F z) - dot n P) (μ := μ)
    (B := fun z => dot (turn n) (F z)) (y := x ψ) (κ := κ ψ)
    ((rim.contA n P ψ).of_le one_le_two) ((rim.μ2 ψ).of_le one_le_two) hB
    (sub_eq_zero.mpr on) (rim.zero ψ)
    (by rw [dA,ContinuousLinearMap.comp_apply,rim.ker ψ,map_zero]) A0 nc loc
  refine ⟨(W ∩ {z | z ∈ closure K → 0 ≤ μ z}) ∩ fibre K F n P,
    inter_mem (mem_nhdsWithin_of_mem_nhds
      (inter_mem hW ((rim.side ψ).mono fun z hz => hz.1))) self_mem_nhdsWithin,?_⟩
  rintro a ⟨⟨aW,aS⟩,ac,aA⟩ b ⟨⟨bW,bS⟩,bc,bA⟩ e
  exact inj ⟨aW,aS ac,sub_eq_zero.mpr aA⟩ ⟨bW,bS bc,sub_eq_zero.mpr bA⟩ e

/-- A cusp on the line where the line is not along the image of the derivative is isolated
in the fibre. -/
private lemma cusp_iso (rim : Rim K F μ x κ)
    (sharp : ∀ ψ, fderiv ℝ μ (x ψ) (κ ψ) = 0 → ∀ (n : ℝ × ℝ) (b c : ℝ),
      (∃ v, dot n (fderiv ℝ F (x ψ) v) ≠ 0) →
      (∀ v, fderiv ℝ μ (x ψ) v = c * dot n (fderiv ℝ F (x ψ) v)) →
      iteratedDeriv 2 (fun t : ℝ => μ (x ψ + t • κ ψ) -
        c * (dot n (F (x ψ + t • κ ψ)) - b)) 0 < 0)
    {n : ℝ × ℝ} (P : ℝ × ℝ) {ψ : ℝ} (on : dot n (F (x ψ)) = dot n P)
    (cu : fderiv ℝ μ (x ψ) (κ ψ) = 0) (tr : ∃ v, dot n (fderiv ℝ F (x ψ) v) ≠ 0) :
    ∃ W ∈ 𝓝 (x ψ), W ∩ fibre K F n P ⊆ {x ψ} := by
  have dA := (rim.hasA n P ψ).fderiv
  have A0 : (dotL n).comp (fderiv ℝ F (x ψ)) ≠ 0 := by
    intro h
    obtain ⟨v,hv⟩ := tr
    apply hv
    have hv' := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) h
    simpa only [ContinuousLinearMap.comp_apply,dotL_apply,zero_apply]
      using hv'
  obtain ⟨c,hc⟩ := plane_par A0 (rim.κ0 ψ) cu
    (by rw [ContinuousLinearMap.comp_apply,rim.ker ψ,map_zero])
  have hc' : ∀ v, fderiv ℝ μ (x ψ) v = c * dot n (fderiv ℝ F (x ψ) v) := fun v => by
    rw [hc v,ContinuousLinearMap.comp_apply,dotL_apply]
  obtain ⟨W,hW,sub⟩ := Fold.isolated (A := fun z => dot n (F z) - dot n P) (μ := μ)
    (y := x ψ) (κ := κ ψ) (c := c) (rim.contA n P ψ) (rim.μ2 ψ) (sub_eq_zero.mpr on)
    (rim.zero ψ) (by rw [dA,ContinuousLinearMap.comp_apply,rim.ker ψ,map_zero])
    (by rw [dA]; exact A0) (rim.κ0 ψ)
    (by
      rw [dA]
      exact ContinuousLinearMap.ext fun v => by
        rw [hc v,smul_apply,smul_eq_mul])
    (sharp ψ cu n (dot n P) c tr hc')
  exact ⟨W ∩ {z | z ∈ closure K → 0 ≤ μ z},
    inter_mem hW ((rim.side ψ).mono fun z hz => hz.1),
    fun z ⟨⟨zW,zS⟩,zc,zA⟩ => sub ⟨zW,zS zc,sub_eq_zero.mpr zA⟩⟩

/-- One side of P on the line: no frontier point of unknown kind and at most one of the
first kind there give one point of K over P. The relation R is "less than" or its
converse. -/
private lemma finish (rim : Rim K F μ x κ)
    (sharp : ∀ ψ, fderiv ℝ μ (x ψ) (κ ψ) = 0 → ∀ (n : ℝ × ℝ) (b c : ℝ),
      (∃ v, dot n (fderiv ℝ F (x ψ) v) ≠ 0) →
      (∀ v, fderiv ℝ μ (x ψ) v = c * dot n (fderiv ℝ F (x ψ) v)) →
      iteratedDeriv 2 (fun t : ℝ => μ (x ψ + t • κ ψ) -
        c * (dot n (F (x ψ + t • κ ψ)) - b)) 0 < 0)
    {n : ℝ × ℝ} (hn : n ≠ 0) {P z₁ z₂ : ℝ × ℝ} (h₁ : z₁ ∈ K) (h₂ : z₂ ∈ K) (e₁ : F z₁ = P)
    (e₂ : F z₂ = P) {R : ℝ → ℝ → Prop}
    (hR : (∀ a b, R a b ↔ a < b) ∨ ∀ a b, R a b ↔ b < a)
    (noU : ∀ ψ ∈ Ico 0 (2 * π), dot n (F (x ψ)) = dot n P →
      (∀ v, dot n (fderiv ℝ F (x ψ) v) = 0) →
        ¬R (dot (turn n) P) (dot (turn n) (F (x ψ))))
    (oneT : {ψ | ψ ∈ Ico 0 (2 * π) ∧ dot n (F (x ψ)) = dot n P ∧
      dot n (fderiv ℝ F (x ψ) (deriv x ψ)) ≠ 0 ∧
        R (dot (turn n) P) (dot (turn n) (F (x ψ)))}.Subsingleton) : z₁ = z₂ := by
  have per : Function.Periodic x (2 * π) := rim.period
  obtain ⟨y,injy,iso⟩ : ∃ y, (∃ W ∈ 𝓝[fibre K F n P] y,
      InjOn (fun z => dot (turn n) (F z)) W) ∧
      ∀ z ∈ frontier K, dot n (F z) = dot n P →
        R (dot (turn n) P) (dot (turn n) (F z)) → z ≠ y →
          ∃ W ∈ 𝓝 z, W ∩ fibre K F n P ⊆ {z} := by
    -- a frontier point beyond P where the derivative of the product vanishes is isolated
    have flat : ∀ ψ ∈ Ico 0 (2 * π), dot n (F (x ψ)) = dot n P →
        R (dot (turn n) P) (dot (turn n) (F (x ψ))) →
        dot n (fderiv ℝ F (x ψ) (deriv x ψ)) = 0 →
          ∃ W ∈ 𝓝 (x ψ), W ∩ fibre K F n P ⊆ {x ψ} := by
      intro ψ ψI on beyond d
      have tr : ∃ v, dot n (fderiv ℝ F (x ψ) v) ≠ 0 := by
        by_contra h
        exact noU ψ ψI on (fun v => by
          by_contra hv
          exact h ⟨v,hv⟩) beyond
      have cu : fderiv ℝ μ (x ψ) (κ ψ) = 0 := (rim.crit n d).resolve_right fun all => by
        obtain ⟨v,hv⟩ := tr
        exact hv (all v)
      exact rim.cusp_iso sharp P on cu tr
    by_cases ne : {ψ | ψ ∈ Ico 0 (2 * π) ∧ dot n (F (x ψ)) = dot n P ∧
        dot n (fderiv ℝ F (x ψ) (deriv x ψ)) ≠ 0 ∧
          R (dot (turn n) P) (dot (turn n) (F (x ψ)))}.Nonempty
    · obtain ⟨ψy,hy⟩ := ne
      refine ⟨x ψy,rim.fold_inj hn P hy.2.1 (fun cu => hy.2.2.1 (rim.cusp_crit n cu)) ?_,?_⟩
      · by_contra h
        exact hy.2.2.1 (by
          by_contra hv
          exact h ⟨_,hv⟩)
      · intro z zf on beyond zy
        rw [rim.rim] at zf
        obtain ⟨ψ₀,rfl⟩ := zf
        obtain ⟨ψ,ψI,eq⟩ := per.exists_mem_Ico₀ Real.two_pi_pos ψ₀
        rw [eq] at on beyond zy ⊢
        by_cases d : dot n (fderiv ℝ F (x ψ) (deriv x ψ)) = 0
        · exact flat ψ ψI on beyond d
        · exact absurd (congrArg x (oneT ⟨ψI,on,d,beyond⟩ hy)) zy
    · refine ⟨z₁,injOn_nhds rim.loc hn h₁,?_⟩
      intro z zf on beyond _
      rw [rim.rim] at zf
      obtain ⟨ψ₀,rfl⟩ := zf
      obtain ⟨ψ,ψI,eq⟩ := per.exists_mem_Ico₀ Real.two_pi_pos ψ₀
      rw [eq] at on beyond ⊢
      by_cases d : dot n (fderiv ℝ F (x ψ) (deriv x ψ)) = 0
      · exact flat ψ ψI on beyond d
      · exact absurd ⟨ψ,ψI,on,d,beyond⟩ ne
  rcases hR with hR | hR
  · exact Line.subsingleton rim.opn rim.compact rim.cont rim.loc hn injy
      (fun z zf on lt zy => iso z zf on ((hR _ _).mpr lt) zy) ⟨h₁,e₁⟩ ⟨h₂,e₂⟩
  · exact Line.subsingleton' rim.opn rim.compact rim.cont rim.loc hn injy
      (fun z zf on lt zy => iso z zf on ((hR _ _).mpr lt) zy) ⟨h₁,e₁⟩ ⟨h₂,e₂⟩

/-- Let F fold along the frontier of K as in `Rim`. Suppose that for each vector n ≠ 0 at
most one parameter of a period has the image of the derivative of F across n, that a period
holds at most three cusps, and that at each cusp, for each n to which that image is not
orthogonal and each combination of μ and of the product of n with F whose derivative
vanishes at the cusp, the second derivative of the combination along the kernel direction
is negative. Then F is injective on K. -/
theorem injOn (rim : Rim K F μ x κ)
    (turns : ∀ n : ℝ × ℝ, n ≠ 0 →
      {ψ | ψ ∈ Ico 0 (2 * π) ∧ ∀ v, dot n (fderiv ℝ F (x ψ) v) = 0}.Subsingleton)
    (cusps : {ψ | ψ ∈ Ico 0 (2 * π) ∧ fderiv ℝ μ (x ψ) (κ ψ) = 0}.encard ≤ 3)
    (sharp : ∀ ψ, fderiv ℝ μ (x ψ) (κ ψ) = 0 → ∀ (n : ℝ × ℝ) (b c : ℝ),
      (∃ v, dot n (fderiv ℝ F (x ψ) v) ≠ 0) →
      (∀ v, fderiv ℝ μ (x ψ) v = c * dot n (fderiv ℝ F (x ψ) v)) →
      iteratedDeriv 2 (fun t : ℝ => μ (x ψ + t • κ ψ) -
        c * (dot n (F (x ψ + t • κ ψ)) - b)) 0 < 0) :
    InjOn F K := by
  intro z₁ h₁ z₂ h₂ e
  -- a line through the common image and the image of a cusp, if there is one
  obtain ⟨n,hn,hc⟩ : ∃ n : ℝ × ℝ, n ≠ 0 ∧
      ((∃ ψ ∈ Ico 0 (2 * π), fderiv ℝ μ (x ψ) (κ ψ) = 0 ∧ dot n (F (x ψ)) = dot n (F z₁)) ∨
        ∀ ψ ∈ Ico 0 (2 * π), fderiv ℝ μ (x ψ) (κ ψ) ≠ 0) := by
    by_cases ex : ∃ ψ ∈ Ico 0 (2 * π), fderiv ℝ μ (x ψ) (κ ψ) = 0
    · obtain ⟨ψ,ψI,cu⟩ := ex
      by_cases v0 : F (x ψ) = F z₁
      · exact ⟨(1,0),by simp,Or.inl ⟨ψ,ψI,cu,by rw [v0]⟩⟩
      · refine ⟨turn (F (x ψ) - F z₁),?_,Or.inl ⟨ψ,ψI,cu,?_⟩⟩
        · intro h
          apply v0
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          simp only [turn,Prod.fst_zero,Prod.snd_zero,Prod.fst_sub,Prod.snd_sub] at h1 h2
          exact Prod.ext (by linarith) (by linarith)
        · simp only [dot,turn,Prod.fst_sub,Prod.snd_sub]
          ring
    · exact ⟨(1,0),by simp,Or.inr fun ψ ψI cu => ex ⟨ψ,ψI,cu⟩⟩
  -- the count of frontier points on the line
  have hd := fun ψ => rim.hasLine n (F z₁) ψ
  have per : ∀ ψ, (fun ψ => dot n (F (x ψ)) - dot n (F z₁)) (ψ + 2 * π) =
      (fun ψ => dot n (F (x ψ)) - dot n (F z₁)) ψ := fun ψ => by
    simp only [rim.period]
  have rolle := Phase.rolle hd per 0
  simp only [zero_add,sub_eq_zero] at rolle
  obtain ⟨T,hT⟩ : ∃ T : Set ℝ, T = {ψ | ψ ∈ Ico 0 (2 * π) ∧ dot n (F (x ψ)) = dot n (F z₁) ∧
      dot n (fderiv ℝ F (x ψ) (deriv x ψ)) ≠ 0} := ⟨_,rfl⟩
  obtain ⟨ZC,hZC⟩ : ∃ ZC : Set ℝ, ZC = {ψ | ψ ∈ Ico 0 (2 * π) ∧
      dot n (F (x ψ)) = dot n (F z₁) ∧ dot n (fderiv ℝ F (x ψ) (deriv x ψ)) = 0} := ⟨_,rfl⟩
  obtain ⟨Cs,hCs⟩ : ∃ Cs : Set ℝ, Cs = {ψ | ψ ∈ Ico 0 (2 * π) ∧
      dot n (fderiv ℝ F (x ψ) (deriv x ψ)) = 0} := ⟨_,rfl⟩
  obtain ⟨U,hU⟩ : ∃ U : Set ℝ, U = {ψ | ψ ∈ Ico 0 (2 * π) ∧ dot n (F (x ψ)) = dot n (F z₁) ∧
      ∀ v, dot n (fderiv ℝ F (x ψ) v) = 0} := ⟨_,rfl⟩
  have split : {ψ | ψ ∈ Ico 0 (2 * π) ∧ dot n (F (x ψ)) = dot n (F z₁)} = T ∪ ZC := by
    rw [hT,hZC]
    ext ψ
    simp only [mem_setOf_eq,mem_union]
    tauto
  have disj : Disjoint T ZC := by
    rw [hT,hZC]
    exact disjoint_left.mpr fun ψ h1 h2 => h1.2.2 h2.2.2
  rw [split,encard_union_eq disj,← hZC,← hCs] at rolle
  have ZCsub : ZC ⊆ Cs := by
    rw [hZC,hCs]
    exact fun ψ h => ⟨h.1,h.2.2⟩
  have CsSub : Cs ⊆ {ψ | ψ ∈ Ico 0 (2 * π) ∧ fderiv ℝ μ (x ψ) (κ ψ) = 0} ∪
      {ψ | ψ ∈ Ico 0 (2 * π) ∧ ∀ v, dot n (fderiv ℝ F (x ψ) v) = 0} := by
    rw [hCs]
    intro ψ h
    rcases rim.crit n h.2 with cu | all
    · exact Or.inl ⟨h.1,cu⟩
    · exact Or.inr ⟨h.1,all⟩
  have one := encard_le_one_iff_subsingleton.mpr (turns n hn)
  have Cs4 : Cs.encard ≤ ((4 : ℕ) : ℕ∞) :=
    (encard_le_encard CsSub).trans ((encard_union_le _ _).trans
      ((add_le_add cusps one).trans (by norm_num)))
  have finC : Cs.Finite := finite_of_encard_le_coe Cs4
  have finZC : ZC.Finite := finC.subset ZCsub
  have finT : T.Finite := by
    refine finite_of_encard_le_coe (k := 4) ?_
    exact (le_self_add.trans le_self_add).trans (rolle.trans Cs4)
  rw [← finT.cast_ncard_eq,← finZC.cast_ncard_eq,← finC.cast_ncard_eq] at rolle
  rw [← finC.cast_ncard_eq] at Cs4
  have rolle' : T.ncard + ZC.ncard + ZC.ncard ≤ Cs.ncard := by exact_mod_cast rolle
  have Cs4' : Cs.ncard ≤ 4 := by exact_mod_cast Cs4
  have Usub : U.Subsingleton := (turns n hn).anti (by
    rw [hU]
    exact fun ψ h => ⟨h.1,h.2.2⟩)
  have inZC : ∀ ψ, ψ ∈ ZC → 1 ≤ ZC.ncard := fun ψ h => (ncard_pos finZC).mpr ⟨ψ,h⟩
  have noCusp : (∀ ψ ∈ Ico 0 (2 * π), fderiv ℝ μ (x ψ) (κ ψ) ≠ 0) → Cs.ncard ≤ 1 := by
    intro no
    have sub : Cs ⊆ {ψ | ψ ∈ Ico 0 (2 * π) ∧ ∀ v, dot n (fderiv ℝ F (x ψ) v) = 0} :=
      fun ψ h => (CsSub h).resolve_left fun cu => no ψ cu.1 cu.2
    have le := (encard_le_encard sub).trans one
    rw [← finC.cast_ncard_eq] at le
    exact_mod_cast le
  have T2 : T.encard ≤ 2 := by
    rw [← finT.cast_ncard_eq]
    have : T.ncard ≤ 2 := by
      rcases hc with ⟨ψ,ψI,cu,on⟩ | no
      · have := inZC ψ (by
          rw [hZC]
          exact ⟨ψI,on,rim.cusp_crit n cu⟩)
        omega
      · have := noCusp no
        omega
    exact_mod_cast this
  have UT : U.Nonempty → T.Subsingleton := by
    rintro ⟨u,hu⟩
    rw [hU] at hu
    have uZC : u ∈ ZC := by
      rw [hZC]
      exact ⟨hu.1,hu.2.1,hu.2.2 _⟩
    have b1 := inZC u uZC
    rw [← encard_le_one_iff_subsingleton,← finT.cast_ncard_eq]
    have : T.ncard ≤ 1 := by
      by_cases cu : fderiv ℝ μ (x u) (κ u) = 0
      · -- the parameter of unknown kind is a cusp: the derivative vanishes only at cusps
        have sub : Cs ⊆ {ψ | ψ ∈ Ico 0 (2 * π) ∧ fderiv ℝ μ (x ψ) (κ ψ) = 0} := by
          intro ψ h
          rcases CsSub h with c | t
          · exact c
          · rw [turns n hn t ⟨hu.1,hu.2.2⟩]
            exact ⟨hu.1,cu⟩
        have le := (encard_le_encard sub).trans cusps
        rw [← finC.cast_ncard_eq] at le
        have : Cs.ncard ≤ 3 := by exact_mod_cast le
        omega
      · rcases hc with ⟨ψ,ψI,cψ,on⟩ | no
        · have ψZC : ψ ∈ ZC := by
            rw [hZC]
            exact ⟨ψI,on,rim.cusp_crit n cψ⟩
          have ne : ψ ≠ u := fun h => cu (h ▸ cψ)
          have two : 2 ≤ ZC.ncard := by
            have le := ncard_le_ncard (show ({ψ, u} : Set ℝ) ⊆ ZC from by
              rintro t (rfl | rfl)
              · exact ψZC
              · exact uZC) finZC
            rwa [ncard_pair ne] at le
          omega
        · have := noCusp no
          omega
    exact_mod_cast this
  -- one side of the common image
  rcases side_choice (h := fun ψ => dot (turn n) (F (x ψ)) - dot (turn n) (F z₁))
    Usub T2 UT with ⟨noU,oneT⟩ | ⟨noU,oneT⟩
  · refine rim.finish sharp hn h₁ h₂ rfl e.symm (R := fun a b => a < b)
      (Or.inl fun _ _ => Iff.rfl) ?_ ?_
    · intro ψ ψI on all lt
      exact noU ψ (by rw [hU]; exact ⟨ψI,on,all⟩) (sub_pos.mpr lt)
    · intro a ha b hb
      exact oneT ⟨by rw [hT]; exact ⟨ha.1,ha.2.1,ha.2.2.1⟩,sub_pos.mpr ha.2.2.2⟩
        ⟨by rw [hT]; exact ⟨hb.1,hb.2.1,hb.2.2.1⟩,sub_pos.mpr hb.2.2.2⟩
  · refine rim.finish sharp hn h₁ h₂ rfl e.symm (R := fun a b => b < a)
      (Or.inr fun _ _ => Iff.rfl) ?_ ?_
    · intro ψ ψI on all lt
      exact noU ψ (by rw [hU]; exact ⟨ψI,on,all⟩) (sub_neg.mpr lt)
    · intro a ha b hb
      exact oneT ⟨by rw [hT]; exact ⟨ha.1,ha.2.1,ha.2.2.1⟩,sub_neg.mpr ha.2.2.2⟩
        ⟨by rw [hT]; exact ⟨hb.1,hb.2.1,hb.2.2.1⟩,sub_neg.mpr hb.2.2.2⟩


/-- The variant of the verifier: `turns` only for one normal per point, the normal of a line
through the image of the point and the image of a cusp. -/
theorem injOn_of_lines (rim : Rim K F μ x κ)
    (cusps : {ψ | ψ ∈ Ico 0 (2 * π) ∧ fderiv ℝ μ (x ψ) (κ ψ) = 0}.encard ≤ 3)
    (sharp : ∀ ψ, fderiv ℝ μ (x ψ) (κ ψ) = 0 → ∀ (n : ℝ × ℝ) (b c : ℝ),
      (∃ v, dot n (fderiv ℝ F (x ψ) v) ≠ 0) →
      (∀ v, fderiv ℝ μ (x ψ) v = c * dot n (fderiv ℝ F (x ψ) v)) →
      iteratedDeriv 2 (fun t : ℝ => μ (x ψ + t • κ ψ) -
        c * (dot n (F (x ψ + t • κ ψ)) - b)) 0 < 0)
    (line : ∀ z ∈ K, ∃ n : ℝ × ℝ, n ≠ 0 ∧ ∃ ψ ∈ Ico 0 (2 * π),
      fderiv ℝ μ (x ψ) (κ ψ) = 0 ∧ dot n (F (x ψ)) = dot n (F z) ∧
      {ψ | ψ ∈ Ico 0 (2 * π) ∧ ∀ v, dot n (fderiv ℝ F (x ψ) v) = 0}.Subsingleton) :
    InjOn F K := by
  intro z₁ h₁ z₂ h₂ e
  obtain ⟨n,hn,ψc,ψcI,cuc,onc,turnsn⟩ := line z₁ h₁
  have hc : (∃ ψ ∈ Ico 0 (2 * π), fderiv ℝ μ (x ψ) (κ ψ) = 0 ∧ dot n (F (x ψ)) = dot n (F z₁)) ∨
        ∀ ψ ∈ Ico 0 (2 * π), fderiv ℝ μ (x ψ) (κ ψ) ≠ 0 := Or.inl ⟨ψc,ψcI,cuc,onc⟩
  -- the count of frontier points on the line
  have hd := fun ψ => rim.hasLine n (F z₁) ψ
  have per : ∀ ψ, (fun ψ => dot n (F (x ψ)) - dot n (F z₁)) (ψ + 2 * π) =
      (fun ψ => dot n (F (x ψ)) - dot n (F z₁)) ψ := fun ψ => by
    simp only [rim.period]
  have rolle := Phase.rolle hd per 0
  simp only [zero_add,sub_eq_zero] at rolle
  obtain ⟨T,hT⟩ : ∃ T : Set ℝ, T = {ψ | ψ ∈ Ico 0 (2 * π) ∧ dot n (F (x ψ)) = dot n (F z₁) ∧
      dot n (fderiv ℝ F (x ψ) (deriv x ψ)) ≠ 0} := ⟨_,rfl⟩
  obtain ⟨ZC,hZC⟩ : ∃ ZC : Set ℝ, ZC = {ψ | ψ ∈ Ico 0 (2 * π) ∧
      dot n (F (x ψ)) = dot n (F z₁) ∧ dot n (fderiv ℝ F (x ψ) (deriv x ψ)) = 0} := ⟨_,rfl⟩
  obtain ⟨Cs,hCs⟩ : ∃ Cs : Set ℝ, Cs = {ψ | ψ ∈ Ico 0 (2 * π) ∧
      dot n (fderiv ℝ F (x ψ) (deriv x ψ)) = 0} := ⟨_,rfl⟩
  obtain ⟨U,hU⟩ : ∃ U : Set ℝ, U = {ψ | ψ ∈ Ico 0 (2 * π) ∧ dot n (F (x ψ)) = dot n (F z₁) ∧
      ∀ v, dot n (fderiv ℝ F (x ψ) v) = 0} := ⟨_,rfl⟩
  have split : {ψ | ψ ∈ Ico 0 (2 * π) ∧ dot n (F (x ψ)) = dot n (F z₁)} = T ∪ ZC := by
    rw [hT,hZC]
    ext ψ
    simp only [mem_setOf_eq,mem_union]
    tauto
  have disj : Disjoint T ZC := by
    rw [hT,hZC]
    exact disjoint_left.mpr fun ψ h1 h2 => h1.2.2 h2.2.2
  rw [split,encard_union_eq disj,← hZC,← hCs] at rolle
  have ZCsub : ZC ⊆ Cs := by
    rw [hZC,hCs]
    exact fun ψ h => ⟨h.1,h.2.2⟩
  have CsSub : Cs ⊆ {ψ | ψ ∈ Ico 0 (2 * π) ∧ fderiv ℝ μ (x ψ) (κ ψ) = 0} ∪
      {ψ | ψ ∈ Ico 0 (2 * π) ∧ ∀ v, dot n (fderiv ℝ F (x ψ) v) = 0} := by
    rw [hCs]
    intro ψ h
    rcases rim.crit n h.2 with cu | all
    · exact Or.inl ⟨h.1,cu⟩
    · exact Or.inr ⟨h.1,all⟩
  have one := encard_le_one_iff_subsingleton.mpr (turnsn)
  have Cs4 : Cs.encard ≤ ((4 : ℕ) : ℕ∞) :=
    (encard_le_encard CsSub).trans ((encard_union_le _ _).trans
      ((add_le_add cusps one).trans (by norm_num)))
  have finC : Cs.Finite := finite_of_encard_le_coe Cs4
  have finZC : ZC.Finite := finC.subset ZCsub
  have finT : T.Finite := by
    refine finite_of_encard_le_coe (k := 4) ?_
    exact (le_self_add.trans le_self_add).trans (rolle.trans Cs4)
  rw [← finT.cast_ncard_eq,← finZC.cast_ncard_eq,← finC.cast_ncard_eq] at rolle
  rw [← finC.cast_ncard_eq] at Cs4
  have rolle' : T.ncard + ZC.ncard + ZC.ncard ≤ Cs.ncard := by exact_mod_cast rolle
  have Cs4' : Cs.ncard ≤ 4 := by exact_mod_cast Cs4
  have Usub : U.Subsingleton := (turnsn).anti (by
    rw [hU]
    exact fun ψ h => ⟨h.1,h.2.2⟩)
  have inZC : ∀ ψ, ψ ∈ ZC → 1 ≤ ZC.ncard := fun ψ h => (ncard_pos finZC).mpr ⟨ψ,h⟩
  have noCusp : (∀ ψ ∈ Ico 0 (2 * π), fderiv ℝ μ (x ψ) (κ ψ) ≠ 0) → Cs.ncard ≤ 1 := by
    intro no
    have sub : Cs ⊆ {ψ | ψ ∈ Ico 0 (2 * π) ∧ ∀ v, dot n (fderiv ℝ F (x ψ) v) = 0} :=
      fun ψ h => (CsSub h).resolve_left fun cu => no ψ cu.1 cu.2
    have le := (encard_le_encard sub).trans one
    rw [← finC.cast_ncard_eq] at le
    exact_mod_cast le
  have T2 : T.encard ≤ 2 := by
    rw [← finT.cast_ncard_eq]
    have : T.ncard ≤ 2 := by
      rcases hc with ⟨ψ,ψI,cu,on⟩ | no
      · have := inZC ψ (by
          rw [hZC]
          exact ⟨ψI,on,rim.cusp_crit n cu⟩)
        omega
      · have := noCusp no
        omega
    exact_mod_cast this
  have UT : U.Nonempty → T.Subsingleton := by
    rintro ⟨u,hu⟩
    rw [hU] at hu
    have uZC : u ∈ ZC := by
      rw [hZC]
      exact ⟨hu.1,hu.2.1,hu.2.2 _⟩
    have b1 := inZC u uZC
    rw [← encard_le_one_iff_subsingleton,← finT.cast_ncard_eq]
    have : T.ncard ≤ 1 := by
      by_cases cu : fderiv ℝ μ (x u) (κ u) = 0
      · -- the parameter of unknown kind is a cusp: the derivative vanishes only at cusps
        have sub : Cs ⊆ {ψ | ψ ∈ Ico 0 (2 * π) ∧ fderiv ℝ μ (x ψ) (κ ψ) = 0} := by
          intro ψ h
          rcases CsSub h with c | t
          · exact c
          · rw [turnsn t ⟨hu.1,hu.2.2⟩]
            exact ⟨hu.1,cu⟩
        have le := (encard_le_encard sub).trans cusps
        rw [← finC.cast_ncard_eq] at le
        have : Cs.ncard ≤ 3 := by exact_mod_cast le
        omega
      · rcases hc with ⟨ψ,ψI,cψ,on⟩ | no
        · have ψZC : ψ ∈ ZC := by
            rw [hZC]
            exact ⟨ψI,on,rim.cusp_crit n cψ⟩
          have ne : ψ ≠ u := fun h => cu (h ▸ cψ)
          have two : 2 ≤ ZC.ncard := by
            have le := ncard_le_ncard (show ({ψ, u} : Set ℝ) ⊆ ZC from by
              rintro t (rfl | rfl)
              · exact ψZC
              · exact uZC) finZC
            rwa [ncard_pair ne] at le
          omega
        · have := noCusp no
          omega
    exact_mod_cast this
  -- one side of the common image
  rcases side_choice (h := fun ψ => dot (turn n) (F (x ψ)) - dot (turn n) (F z₁))
    Usub T2 UT with ⟨noU,oneT⟩ | ⟨noU,oneT⟩
  · refine rim.finish sharp hn h₁ h₂ rfl e.symm (R := fun a b => a < b)
      (Or.inl fun _ _ => Iff.rfl) ?_ ?_
    · intro ψ ψI on all lt
      exact noU ψ (by rw [hU]; exact ⟨ψI,on,all⟩) (sub_pos.mpr lt)
    · intro a ha b hb
      exact oneT ⟨by rw [hT]; exact ⟨ha.1,ha.2.1,ha.2.2.1⟩,sub_pos.mpr ha.2.2.2⟩
        ⟨by rw [hT]; exact ⟨hb.1,hb.2.1,hb.2.2.1⟩,sub_pos.mpr hb.2.2.2⟩
  · refine rim.finish sharp hn h₁ h₂ rfl e.symm (R := fun a b => b < a)
      (Or.inr fun _ _ => Iff.rfl) ?_ ?_
    · intro ψ ψI on all lt
      exact noU ψ (by rw [hU]; exact ⟨ψI,on,all⟩) (sub_neg.mpr lt)
    · intro a ha b hb
      exact oneT ⟨by rw [hT]; exact ⟨ha.1,ha.2.1,ha.2.2.1⟩,sub_neg.mpr ha.2.2.2⟩
        ⟨by rw [hT]; exact ⟨hb.1,hb.2.1,hb.2.2.1⟩,sub_neg.mpr hb.2.2.2⟩

end Rim

end Max.Hypotheses.PolyMax.Scratch.Maxima.Rim.RimLines
