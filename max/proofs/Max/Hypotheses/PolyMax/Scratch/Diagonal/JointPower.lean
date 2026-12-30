import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointLimited

/-! # Rational cuts on a level of a sum of powers

A level equation can be tested by a finite sum of polynomials times
real powers of positive polynomials. The guard records the physical
poles. For a locally full countable intersection, the sum is nonzero
as a germ on each transverse polynomial curve at each recorded hit.
Allow arbitrary polynomial degrees, paid inside the degree of the
observation. Degree six suffices for the unsigned relative test.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPower

open Electrostatics Resolution Resolution.HeightApolloniusJet JointPolynomial JointBlocks
open Resolution.HeightApolloniusCross Resolution.HeightApolloniusSheet
open Resolution.HeightApolloniusCount Resolution.HeightApolloniusVelocity
open Set Filter Topology MeasureTheory MvPolynomial

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {n N d H : ℕ} {p : Fin n → Space} {S : Set Space}
  {P Q : Poly} {k : Fin 3} {I : Set ℝ} {f : ℝ → Point} {t : ℝ} {g : Space → ℝ}

structure System (ι : Type) [Fintype ι] (p : Fin n → Space) (g : Space → ℝ) (H : ℕ) where
  a : ι → Poly
  b : ι → Poly
  e : ι → ℝ
  lowA : ∀ j, (a j).totalDegree ≤ H
  lowB : ∀ j, (b j).totalDegree ≤ H
  pos : ∀ x : Point, (∀ i, vec x ≠ p i) → ∀ j, 0 < eval x (b j)
  eq : ∀ x : Point, (∀ i, vec x ≠ p i) →
    g (vec x) = ∑ j, eval x (a j) * eval x (b j) ^ e j

abbrev Formula (ι : Type) [Fintype ι] (p : Fin n → Space) (g : Space → ℝ) :=
  System ι p g 6

structure Cut (p : Fin n → Space) (g : Space → ℝ) (P Q : Poly) (S : Set Space) : Prop where
  small : S.Countable
  off : ∀ x ∈ S, ∀ i, x ≠ p i
  zero : ∀ x ∈ S, g x = 0
  equations : S ⊆ JointPolynomial.locus P Q
  transverse : ∀ x ∈ S, Transverse P Q (vec.symm x)
  complete : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ JointPolynomial.locus P Q → g y = 0 → y ∈ S

theorem single (A : System ι p g H) (h : Cut p g P Q S) (G : Chart P Q k I f)
    (live : ∀ s ∈ I, eval (f s) (guard p) ≠ 0)
    (ht : t ∈ I) (inS : vec (f t) ∈ S) :
    Curve.Single (fun s => value f A.a A.b A.e s = 0) t := by
  have off (s : ℝ) (hs : s ∈ I) := (clear _ _).mp (live s hs)
  have an := analytic_value G ht A.a A.b A.e (A.pos _ (off t ht))
  have eq (s) (hs : s ∈ I) : g (vec (f s)) = value f A.a A.b A.e s := A.eq _ (off s hs)
  refine ⟨(eq t ht).symm.trans (h.zero _ inS),?_⟩
  by_contra freq
  have id := an.eventually_eq_zero_or_eventually_ne_zero.resolve_right freq
  have near : ContinuousAt (fun s => vec (f s)) t :=
    vec.continuousAt.comp (G.analytic _ ht).continuousAt
  let proj := fun x : Space => vec.symm x k
  have nb : proj '' S ∈ 𝓝 t := by
    filter_upwards [G.op.eventually_mem ht,id,near.eventually (h.complete _ inS)] with s hs e cut
    have z : vec (f s) ∈ JointPolynomial.locus P Q := by
      simp only [JointPolynomial.locus,mem_setOf_eq,vec.symm_apply_apply]
      exact G.equations _ hs
    exact ⟨_,cut z ((eq s hs).trans e),by simp [proj,G.right s hs]⟩
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp nb
  exact (Metric.measure_ball_pos volume t pos).ne'
    (((h.small.image proj).mono sub).measure_zero volume)

theorem count (A : System ι p g H) (cap : H ≤ d+6)
    (h : Cut p g P Q S) (G : Chart P Q k I f)
    (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ d)
    (live : ∀ s ∈ I, eval (f s) (guard p) ≠ 0)
    (T : Finset ℝ) (hit : ∀ t ∈ T, t ∈ I ∧ vec (f t) ∈ S) :
    T.card ≤ price (d+6) (Fintype.card ι) := by
  apply scalar G (by omega) (dp.trans (by omega)) (dq.trans (by omega))
    (fun i => (A.lowA i).trans cap) (fun i => (A.lowB i).trans cap)
    A.e (fun s hs => A.pos _ ((clear _ _).mp (live s hs)))
  exact fun t ht => ⟨(hit t ht).1,single A h G live (hit t ht).1 (hit t ht).2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPower
