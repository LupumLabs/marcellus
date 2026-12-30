import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalVerify

/-! # Rational approximation on every nearest-site cone

For precision d, use 6n models with 3+2n scalar tests each.
The ratio degrees are at most 2¹⁶ n (d+1). At every off-site position
one model is accurate to 2⁻ᵈ in value relative to its normalizer and
in differentiated normalized error relative to the actual readings.
The normalizer is at most the nearest distance times the unsigned
slope. No separation, aspect ratio, orientation or derivative floor
is required. At least one charge must be nonzero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRational

open RayRationalFrame RayRationalField RayRationalCost RayRationalVerify
open JointProbe Topology Filter

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {f : Chart n}
  {x : Space} {A : JointApprox.Model (Index n)}

structure Records (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n)
    (d : ℕ) (A : JointApprox.Model (Index n)) : Prop where
  low : JointApprox.Low A (degree n d)
  source : ∀ i, Represents p f (A.P i) (model p q f d i)
  amount : Represents p f A.G (normalizer p q f)
  tests : Exact p q f A.test

theorem build (p : Fin n → Space) (q : Fin n → ℝ) (act : ∃ i, q i ≠ 0) (d : ℕ)
    (f : Chart n) : ∃ A, Records p q f d A := by
  choose P lowP evalP using fun i => total (p := p) (q := q) (f := f) i d
  choose T lowT evalT using fun i => probe_cost (p := p) (f := f) act d i
  have cap : n*4 ≤ degree n d :=
    (show n*4 ≤ 2^16*n by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨G,lowG,evalG⟩ := (sum_cost (p := p) (q := q) (f := f)).raise cap
  exact ⟨⟨P,G,T⟩,⟨lowP,lowG,lowT⟩,evalP,evalG,evalT⟩

theorem verify (act : ∃ i, q i ≠ 0) (ok : Records p q f d A)
    (h : Fits p f x) :
    JointApprox.Fits A (1/2^d) p q x (error p q f d) ∧
      ratio A.G x ≤ Resolution.SplitScale.gap p x * Conditioned.slope p q x := by
  have eq := (ok.amount x h.pos).2
  have err (i v) := RayRationalVerify.bound act ok.tests h d i v
  refine ⟨⟨fun i => (ok.source i x h.pos).1,(ok.amount x h.pos).1,?_,
    (positive act h.pos).trans_eq eq.symm,?_,fun i => (err i 0).diff,fun i => (err i 0).size,
    fun i v => (err i v).rate⟩,eq.trans_le (upper q h)⟩
  · intro j
    exact (readings act ok.tests h j).imp_right fun le => le.trans (by norm_num)
  intro i
  filter_upwards [identity act h d i,near (ok.source i) h,near ok.amount h] with y e s g
  rwa [← s,← g]

theorem actual (p : Fin n → Space) (q : Fin n → ℝ) (active : ∃ i, q i ≠ 0) (d : ℕ) :
    ∃ M : Chart n → JointApprox.Model (Index n),
      (∀ f, JointApprox.Low (M f) (2^16*n*(d+1))) ∧ ∀ x, (∀ i, x ≠ p i) →
        ∃ f E, JointApprox.Fits (M f) (1/2^d) p q x E ∧
          ratio (M f).G x ≤ Resolution.SplitScale.gap p x * Conditioned.slope p q x := by
  choose M ok using build p q active d
  refine ⟨M,fun f => (ok f).low,?_⟩
  intro y off
  obtain ⟨a,h⟩ := select off
  exact ⟨a,_,verify active (ok a) h⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRational
