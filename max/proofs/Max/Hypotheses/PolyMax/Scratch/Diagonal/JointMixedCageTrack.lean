import Max.Hypotheses.PolyMax.LocalDegree
import Max.Hypotheses.PolyMax.Splitting.Coulomb

/-! # A compact initial part of a physical charge transfer

All marked starts lie in a compact set off the sites. Along the chosen
affine interpolation there is no zero on the spatial boundary or the
last time slice. The empty last slice forces every projected zero to
determine time uniquely. The trajectory set can still contain singularities.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCageTrack

open Electrostatics Set Filter Topology
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {b : ℝ} {K : Set Space}
  {x : Space}

def fieldAt (p : Fin n → Space) (q Q : Fin n → ℝ) (z : ℝ × Space) :=
  field p (q + z.1 • (Q-q)) z.2

def track (p : Fin n → Space) (q Q : Fin n → ℝ) (K : Set Space) (b : ℝ) :=
  {z : ℝ × Space | z.1 ∈ Icc (0:ℝ) b ∧ z.2 ∈ K ∧ fieldAt p q Q z = 0}

def proj (u : track p q Q K b) := u.val.2

def Guard (p : Fin n → Space) (q Q : Fin n → ℝ) (K : Set Space) (b : ℝ) :=
  ∀ t ∈ Icc (0:ℝ) b, ∀ x ∈ K, (∀ i, x ≠ p i) ∧
    (field p (q + t • (Q-q)) x = 0 → t < b ∧ x ∈ interior K)

theorem affine (p : Fin n → Space) (q Q : Fin n → ℝ) (z : ℝ × Space) :
    fieldAt p q Q z = field p q z.2 + z.1 • (field p Q z.2 - field p q z.2) := by
  simp only [fieldAt,field,weight,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    add_div,mul_div_assoc,sub_div,add_smul,mul_smul,sub_smul,Finset.sum_add_distrib,
    ← Finset.smul_sum,Finset.sum_sub_distrib]

theorem initial (p : Fin n → Space) (q Q : Fin n → ℝ) (x : Space) :
    fieldAt p q Q (0,x) = field p q x := by simp [fieldAt]

theorem smooth (off : ∀ i, x ≠ p i) (q Q : Fin n → ℝ) (t : ℝ) :
    ContDiffAt ℝ 2 (fieldAt p q Q) (t,x) := by
  rw [show fieldAt p q Q = _ from funext (affine p q Q)]
  have a : ContDiffAt ℝ 2 (field p q) x := (analyticAt_field off q).contDiffAt
  have c : ContDiffAt ℝ 2 (field p Q) x := (analyticAt_field off Q).contDiffAt
  have s := a.comp (t,x) (contDiffAt_snd (𝕜 := ℝ))
  have u := c.comp (t,x) (contDiffAt_snd (𝕜 := ℝ))
  exact s.add (contDiffAt_fst.smul (u.sub s))

theorem compact (cp : IsCompact K) (h : Guard p q Q K b) : IsCompact (track p q Q K b) := by
  let D := Icc (0:ℝ) b ×ˢ K
  have cd : IsCompact D := isCompact_Icc.prod cp
  have cont : ContinuousOn (fieldAt p q Q) D := fun z hz =>
    (smooth (h z.1 hz.1 _ hz.2).1 q Q z.1).continuousAt.continuousWithinAt
  have eq : track p q Q K b = D ∩ fieldAt p q Q ⁻¹' {0} := by
    ext z
    simp [track,D,and_assoc]
  rw [eq]
  exact cd.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed cd.isClosed (isClosed_singleton (x := 0)))
    inter_subset_left

theorem injective (h : Guard p q Q K b) :
    Function.Injective (proj (p := p) (q := q) (Q := Q) (K := K) (b := b)) := by
  rintro ⟨⟨s,x⟩,a⟩ ⟨⟨t,y⟩,c⟩ (eq : x = y)
  subst y
  have first := a.2.2
  have last := c.2.2
  rw [affine] at first last
  have nz : field p Q x ≠ field p q x := by
    intro eq
    have endpt : fieldAt p q Q (b,x) = 0 := by
      rw [affine]
      simp only [eq,sub_self,smul_zero,add_zero] at first ⊢
      exact first
    have bp : 0 ≤ b := a.1.1.trans a.1.2
    exact (lt_irrefl b) ((h b ⟨bp,le_rfl⟩ x a.2.1).2 endpt).1
  have same : s = t := smul_left_injective ℝ (sub_ne_zero.mpr nz)
    (add_left_cancel (first.trans last.symm))
  subst t
  rfl

theorem inside (h : Guard p q Q K b) (u : track p q Q K b) :
    u.val.1 < b ∧ proj u ∈ interior K :=
  (h _ u.property.1 _ u.property.2.1).2 u.property.2.2

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCageTrack
