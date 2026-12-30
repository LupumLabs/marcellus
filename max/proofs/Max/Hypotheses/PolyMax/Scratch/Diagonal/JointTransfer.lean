import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointNormalize
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointScalar

/-! # The logarithmic scale is paid once through its own reading

A fixed collection of approximating models carries a polynomial
angular cost at every point where one of them resolves the first
component. No lower bound on that component enters the cost. The
models and their errors may be different at every applicable site
cone. The unresolved set is left untouched.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTransfer

open Electrostatics JointProbe JointCompare JointApprox RaySurface RayAngle RayAtlas RayIntegral
open Set Filter Topology
open JointHead JointNormalize MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {ε : ℝ} {A : Model ι} {E : Fin 3 → Space → ℝ} {i : Fin 3}

theorem row (h : Fits A ε p q x E) (ep : 0 < ε) (hx : x ∈ JointLimited.Above p q)
    (enough : 4 * ε * ratio A.G x ≤ field p q x 0)
    (inside : bearing p q x ∈ RayBudget.square) (nz : i ≠ 0) (v : Space) :
    |fderiv ℝ (component p q i) x v| ≤ 6 * total A ε x v := by
  have a := active h ep enough (components hx inside)
  have rd (k : Fin 3) : DifferentiableAt ℝ (ratio (head A ε k)) x :=
    (good (a (Sum.inl k)).1).differentiableAt one_ne_zero
  have ed (k) := (h.smooth k).const_smul ε⁻¹
  have le : |component p q i x| ≤ 1 := by
    rw [component,abs_div,abs_of_pos hx.2,div_le_iff₀ hx.2,one_mul]
    exact components hx inside i
  have rel := JointScalar.derivative (rd 0) (ed 0) (regular hx i) (rd i) (ed i)
    (equation h ep hx enough nz) v
  exact JointScalar.scalar (weight h ep enough) (small h ep 0) (small h ep i) le
    (use_head A ε 0 x v) (debit h ep 0 v) (use_head A ε i x v) (debit h ep i v) rel

theorem control (h : Fits A ε p q x E) (ep : 0 < ε) (hx : x ∈ JointLimited.Above p q)
    (enough : 4 * ε * ratio A.G x ≤ field p q x 0)
    (inside : bearing p q x ∈ RayBudget.square) :
    Controls (menu A ε) 6 p q x := by
  refine ⟨active h ep enough (components hx inside),fun v => ?_⟩
  have d := (regular hx 1).hasFDerivAt.prodMk (regular hx 2).hasFDerivAt
  rw [show fderiv ℝ (bearing p q) x = _ from d.fderiv,Prod.norm_def,
    Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (row h ep hx enough inside (i := 1) (by decide) v)
    (row h ep hx enough inside (i := 2) (by decide) v)

def price (n d k r : ℕ) := 36 * (k * (3+r)^2 * (JointCritical.price n (d+d) * 16))

theorem over {N : ℕ} {κ : Type} [Fintype κ] {S : Set Space}
    (h : JointLimited.Limited S N (d+d)) (sub : S ⊆ JointLimited.Above p q)
    (C : Atlas S) (M : κ → Model ι) (low : ∀ k, JointApprox.Low (M k) d) (ep : 0 < ε)
    (ok : ∀ x ∈ S, bearing p q x ∈ RayBudget.square →
      ∃ k E, Fits (M k) ε p q x E ∧ 4 * ε * ratio (M k).G x ≤ field p q x 0) :
    RayApart.charge p q S ≤ (price N d (Fintype.card κ) (Fintype.card ι) : ℝ≥0∞) := by
  have h := amount h sub C (fun k => menu (M k) ε) (fun k => cost (low k) ε)
    (by norm_num : (0:ℝ) ≤ 6) (by
      intro x hx sq
      obtain ⟨k,E,fit,hi⟩ := ok x hx sq
      exact ⟨k,control fit ep (sub hx) hi sq⟩)
  norm_num [price,Fintype.card_sum] at h ⊢
  exact h

theorem estimate {κ : Type} [Fintype κ] {S : Set Space}
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n) (sub : S ⊆ Domain p q)
    (C : Atlas S) (M : κ → Model ι) (low : ∀ k, JointApprox.Low (M k) d) (ep : 0 < ε)
    (ok : ∀ x ∈ S, bearing p q x ∈ RayBudget.square →
      ∃ k E, Fits (M k) ε p q x E ∧ 4 * ε * ratio (M k).G x ≤ field p q x 0) :
    RayApart.charge p q S ≤ (price n d (Fintype.card κ) (Fintype.card ι) : ℝ≥0∞) :=
  over (JointLimited.critical hp hq i sub _) (sub.trans (JointLimited.domain p q)) C M low ep ok

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTransfer
