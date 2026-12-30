import Max.Hypotheses.PolyMax.LocalDegree
import Max.Hypotheses.PolyMax.SignSpread.StableCompact
import Max.Hypotheses.PolyMax.Index.Reduction.Counts

/-! # Preserving the signed degree in a spatial region

The region is open with compact closure. Both arrays must be
offsite on that closure, but they may have different numbers
of sites. A strict boundary inequality traps all the zeros of
the straight interpolation. Singular intermediate zeros are
allowed, as are regions containing no old roots at all.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteRegion

open Electrostatics Set Index

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {P : Fin m → Space} {Q : Fin m → ℝ} {U : Set Space}

def Away (p : Fin n → Space) (U : Set Space) :=
  ∀ y ∈ closure U, ∀ i, y ≠ p i

def Margin (p : Fin n → Space) (q : Fin n → ℝ) (P : Fin m → Space)
    (Q : Fin m → ℝ) (U : Set Space) :=
  ∀ y ∈ frontier U, ‖field P Q y - field p q y‖ < ‖field p q y‖

structure Region (p : Fin n → Space) (q : Fin n → ℝ) (P : Fin m → Space)
    (Q : Fin m → ℝ) (U : Set Space) : Prop where
  op : IsOpen U
  compact : IsCompact (closure U)
  before : Away p U
  after : Away P U
  edge : Margin p q P Q U

def line (p : Fin n → Space) (q : Fin n → ℝ) (P : Fin m → Space) (Q : Fin m → ℝ)
    (w : ℝ × Space) :=
  field p q w.2 + w.1 • (field P Q w.2 - field p q w.2)

theorem smooth (h : Region p q P Q U) (t : ℝ) {x : Space} (hx : x ∈ closure U) :
    ContDiffAt ℝ 2 (line p q P Q) (t,x) := by
  have a : ContDiffAt ℝ 2 (field p q) x := (analyticAt_field (h.before _ hx) q).contDiffAt
  have b : ContDiffAt ℝ 2 (field P Q) x := (analyticAt_field (h.after _ hx) Q).contDiffAt
  have s := a.comp (t,x) (contDiffAt_snd (𝕜 := ℝ))
  have z := b.comp (t,x) (contDiffAt_snd (𝕜 := ℝ))
  exact s.add (contDiffAt_fst.smul (z.sub s))

theorem avoid (h : Region p q P Q U) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {x : Space} (hx : x ∈ frontier U) : line p q P Q (t,x) ≠ 0 := by
  intro bad
  have e : t • (field P Q x - field p q x) = -field p q x := eq_neg_of_add_eq_zero_right bad
  have le := congrArg norm e
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,norm_neg] at le
  exact (h.edge _ hx).not_ge (le.symm.trans_le (mul_le_of_le_one_left (norm_nonneg _) ht.2))

def signed (p : Fin n → Space) (q : Fin n → ℝ) (s : Finset Space) :=
  ∑ x ∈ s, orientation (fderiv ℝ (field p q) x).det

theorem degree (h : Region p q P Q U) {s t : Finset Space}
    (old : ∀ x, x ∈ s ↔ x ∈ U ∧ field p q x = 0)
    (new : ∀ x, x ∈ t ↔ x ∈ U ∧ field P Q x = 0)
    (a : ∀ x ∈ s, Nondegenerate p q x) (b : ∀ x ∈ t, Nondegenerate P Q x) :
    signed p q s = signed P Q t := by
  let F := line p q P Q
  let D := Icc (0:ℝ) 1 ×ˢ closure U
  have compact : IsCompact D := isCompact_Icc.prod h.compact
  have cont : ContinuousOn F D := fun z hz =>
    (smooth h z.1 hz.2).continuousAt.continuousWithinAt
  have cK := (compact.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed compact.isClosed (isClosed_singleton (x := 0)))
    inter_subset_left).image continuous_snd
  have sub : Prod.snd '' (D ∩ F ⁻¹' {0}) ⊆ U := by
    rintro _ ⟨⟨u,y⟩,⟨⟨hu,hy⟩,zero⟩,rfl⟩
    by_contra out
    exact avoid h hu (show y ∈ frontier U from ⟨hy,fun k => out (interior_subset k)⟩) zero
  have first : (fun y => F (0,y)) = field p q := by ext; simp [F,line]
  have last : (fun y => F (1,y)) = field P Q := by ext; simp [F,line]
  unfold signed
  rw [← first,← last]
  apply LocalDegree.invariant h.op
    (fun u _ _ hy => smooth h u (subset_closure hy)) cK sub
    (fun u hu y hy zero => ⟨(u,y),⟨⟨hu,subset_closure hy⟩,zero⟩,rfl⟩)
  · simpa only [F,line,zero_smul,add_zero] using old
  · simpa only [F,line,one_smul,add_sub_cancel] using new
  · rw [first]
    exact fun _ hy => (a _ hy).2
  · rw [last]
    exact fun _ hy => (b _ hy).2

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteRegion
