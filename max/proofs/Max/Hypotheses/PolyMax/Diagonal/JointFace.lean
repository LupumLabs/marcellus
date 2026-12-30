import Max.Hypotheses.PolyMax.Discriminant.Paths
import Max.Hypotheses.PolyMax.Diagonal.JointPhysical
import Max.Hypotheses.PolyMax.Resolution.HeightApolloniusCount

/-! # The determinant cannot vanish identically on an observed graph

Assume a countable set contains the entire local critical fiber near
each of its points. Every observed position is then an isolated zero
of the true determinant on its polynomial chart. No simplicity of the
zero, or even nonvanishing of the ambient derivative, is required.
-/
namespace Max.Hypotheses.PolyMax.Diagonal.JointFace

open Electrostatics Resolution Resolution.HeightApolloniusJet JointPolynomial JointBlocks
open Resolution.HeightApolloniusCross Resolution.HeightApolloniusSheet
open Resolution.HeightApolloniusCount Resolution.HeightApolloniusVelocity
open Set Filter Topology MeasureTheory MvPolynomial

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {S : Set Space}
  {P Q : Poly} {k : Fin 3} {I : Set ℝ} {f : ℝ → Point} {t : ℝ}

structure Full (p : Fin n → Space) (q : Fin n → ℝ) (P Q : Poly) (S : Set Space) : Prop where
  small : S.Countable
  physical : ∀ x ∈ S, Discriminant.critical p q x
  equations : S ⊆ JointPolynomial.locus P Q
  transverse : ∀ x ∈ S, Transverse P Q (vec.symm x)
  complete : ∀ x ∈ S, ∀ᶠ y in 𝓝 x,
    y ∈ JointPolynomial.locus P Q → Discriminant.critical p q y → y ∈ S

def signal (p : Fin n → Space) (q : Fin n → ℝ) (f : ℝ → Point) :=
  value f (top p q) (base p) (fun _ => -(5:ℝ)/2)

theorem zero (off : ∀ i, vec (f t) ≠ p i) :
    signal p q f t = 0 ↔ Discriminant.critical p q (vec (f t)) := by
  rw [Discriminant.critical,and_iff_right off,JointPhysical.det q off]
  rfl

theorem single (h : Full p q P Q S) (G : Chart P Q k I f)
    (live : ∀ s ∈ I, eval (f s) (guard p) ≠ 0)
    (ht : t ∈ I) (inS : vec (f t) ∈ S) : Curve.Single (fun s => signal p q f s = 0) t := by
  have off (s : ℝ) (hs : s ∈ I) := (clear _ _).mp (live s hs)
  have an : AnalyticAt ℝ (signal p q f) t :=
    analytic_value G ht _ _ _ (fun i => positive (off t ht) i)
  refine ⟨(zero (off t ht)).mpr (h.physical _ inS),?_⟩
  by_contra freq
  have eq : ∀ᶠ s in 𝓝 t, signal p q f s = 0 :=
    an.eventually_eq_zero_or_eventually_ne_zero.resolve_right freq
  have near : ContinuousAt (fun s => vec (f s)) t :=
    vec.continuousAt.comp (G.analytic _ ht).continuousAt
  let proj := fun x : Space => vec.symm x k
  have nb : proj '' S ∈ 𝓝 t := by
    filter_upwards [G.op.eventually_mem ht,eq,near.eventually (h.complete _ inS)] with s hs e cut
    have a : vec (f s) ∈ JointPolynomial.locus P Q := by
      simp only [JointPolynomial.locus,mem_setOf_eq,vec.symm_apply_apply]
      exact G.equations _ hs
    exact ⟨_,cut a ((zero (off s hs)).mp e),by simp [proj,G.right s hs]⟩
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp nb
  exact (Metric.measure_ball_pos volume t pos).ne'
    (((h.small.image proj).mono sub).measure_zero volume)

theorem count (h : Full p q P Q S) (G : Chart P Q k I f)
    (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ d)
    (live : ∀ s ∈ I, eval (f s) (guard p) ≠ 0)
    (T : Finset ℝ) (hit : ∀ t ∈ T, t ∈ I ∧ vec (f t) ∈ S) :
    T.card ≤ price (d+6) (n^3) := by
  have card : Fintype.card (Row n) = n^3 := by simp [Row]
  rw [← card]
  apply scalar G (by omega) (dp.trans (by omega)) (dq.trans (by omega))
    (fun v => (top_degree p q v).trans (by omega)) (fun v => (base_degree p v).trans (by omega))
    (fun _ => -(5:ℝ)/2) (fun s hs i => positive ((clear _ _).mp (live s hs)) i)
  exact fun t ht => ⟨(hit t ht).1,single h G live (hit t ht).1 (hit t ht).2⟩

end
end Max.Hypotheses.PolyMax.Diagonal.JointFace
