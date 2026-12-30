import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakFloor
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftSigned
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCoulomb

/-! # Losing the signed certificate on one fitted cone

The threshold is the sum of a positive rational scale times a
fixed tolerance and 2^d times the first field coordinate. A failure
on even one fitted cone counts, but every allowed shift and each
of its entries on that cone must fail. At a regular start the
relative term is zero. A common floor excludes all initial losses.
At any later failure the same floor absorbs the absolute part of
the threshold. Charging that failure costs one extra bit.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeak

open Electrostatics RayRationalFrame RayShiftPivot RayShiftGrid RayShiftModel
open JointWeakFloor Resolution.SplitScale RayRationalField
open Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {f : Chart n} {τ : ℝ}

def threshold (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (d : ℕ) (f : Chart n)
    (x : Space) := τ * normalizer p q f x + 2^d * field p q x 0

def Dim (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (d : ℕ) (f : Chart n) (x : Space) :=
  Fits p f x ∧ ∀ j : Fin (width n), ∀ r : Label n,
    |entry p q f (point j) r x| ≤ threshold p q τ d f x

def weak (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (d : ℕ) :=
  {x | ∃ f, Dim p q τ d f x}

theorem strong (out : x ∉ weak p q τ d) (h : Fits p f x)
    (nn : 0 ≤ threshold p q τ d f x) :
    ∃ a, Ready p q a x ∧ a.1 = f ∧ threshold p q τ d f x < pivot p q a x := by
  have some : ¬ ∀ j : Fin (width n), ∀ r : Label n,
      |entry p q f (point j) r x| ≤ threshold p q τ d f x :=
    fun e => out ⟨f,h,e⟩
  push Not at some
  obtain ⟨j,r,hr⟩ := some
  obtain ⟨s,_,top⟩ := Finset.exists_max_image Finset.univ
    (fun s => |entry p q f (point j) s x|) Finset.univ_nonempty
  let a : Key n := (f,j,s,RayDial.slot (entry p q f (point j) s x))
  have e : pivot p q a x = |entry p q f (point j) s x| := RayDial.signed _
  have high (i) : |entry p q f (point j) i x| ≤ pivot p q a x :=
    (top i (Finset.mem_univ _)).trans_eq e.symm
  have big := hr.trans_le (high r)
  exact ⟨a,⟨h,nn.trans_lt big,high⟩,rfl,big⟩

variable [NeZero n]

theorem absorb (floor : Floor p q τ) (hit : x ∈ weak p q τ d) :
    ∃ a, Ready p q a x ∧ pivot p q a x ≤ 2^(d+1) * field p q x 0 := by
  obtain ⟨f,fit,small⟩ := hit
  obtain ⟨a,ha,rfl,_,lo⟩ := JointWeakFloor.select floor fit
  have hi : pivot p q a x ≤ threshold p q τ d a.1 x :=
    (max_eq ha).trans_le (small a.2.1 a.2.2.1)
  refine ⟨a,ha,?_⟩
  rw [pow_succ]
  unfold threshold at hi
  linarith only [hi,lo]

theorem initial (floor : Floor p q τ) (root : Equilibrium p q x) (d : ℕ) :
    x ∉ weak p q τ d := by
  intro hit
  obtain ⟨a,ha,hi⟩ := absorb floor hit
  rw [root.2,PiLp.zero_apply,mul_zero] at hi
  exact ha.pos.not_ge hi

theorem verify (floor : Floor p q τ) (hit : x ∈ weak p q τ d) :
    ∃ a, Ready p q a x ∧
      4 * (1/2^(d+3)) * pivot p q a x ≤ field p q x 0 := by
  obtain ⟨a,ha,lo⟩ := absorb floor hit
  refine ⟨a,ha,(mul_le_mul_of_nonneg_left lo (by positivity)).trans_eq ?_⟩
  rw [pow_add,pow_succ]
  field_simp
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeak
