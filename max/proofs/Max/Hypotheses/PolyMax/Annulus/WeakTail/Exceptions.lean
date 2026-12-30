import Max.Hypotheses.PolyMax.Annulus.WeakTail.Comparison

/-! # Classifying weak-site balls by their background field -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakTail

open Finset Metric Electrostatics WeakCore Conditioned.WeakSite ComplexDegree
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {o i : Fin n} {M : ℝ}
  {T : Finset (Fin n)} {x : Space}

/-- Labels at which the local slope estimate may fail. -/
def exceptional (p : Fin n → Space) (q : Fin n → ℝ) (T : Finset (Fin n))
    (o : Fin n) (M : ℝ) :=
  Tᶜ.filter fun i => ∃ x ∈ patch p M i, ‖target p q i x‖ < |q o|/(depth T.card M)^4

def active (q : Fin n → ℝ) (T : Finset (Fin n)) := Tᶜ.filter fun i => q i ≠ 0

theorem exceptional_bound (scale : Scale p o M) (gap : Gap q o T (base M)) :
    (exceptional p q T o M).card ≤ degree (T.card+10) := by
  let E := exceptional p q T o M
  have mem (i : E) := mem_filter.mp (show i.val ∈ exceptional p q T o M from i.property)
  obtain ⟨k,hk⟩ := labels_hit gap.anchor
  have restricted := Scale.restrict (labels T) k (show Scale p (labels T k) M by rwa [hk])
  let a := |q o|⁻¹ • (q ∘ labels T)
  have pos := abs_pos.mpr gap.active
  have mag (j) : |a j| = |q (labels T j)|/|q o| := by
    simp [a,smul_eq_mul,div_eq_inv_mul]
  have peak : |a k| = 1 := by rw [mag,hk,div_self pos.ne']
  have cap (j) : |a j| ≤ 1 := by rw [mag]; exact div_le_one_of_le₀ (gap.peak _) pos.le
  choose y inside tiny using fun i : E => (mem i).2
  rw [← Fintype.card_coe]
  refine Probe.separated restricted peak cap y (fun i =>
    small scale gap (mem_compl.mp (mem i).1) (inside i) (tiny i)) ?_
  intro i j ne
  exact apart scale (inside i) (inside j) (fun eq => ne (Subtype.ext eq))

theorem background (scale : Scale p o M) (gap : Gap q o T (base M)) (out : i ∉ T)
    (good : i ∉ exceptional p q T o M) :
    Dominant.Background p q o i (depth T.card M) (1/(8*M)) := by
  have pm := scale.pos
  have big := depth_ge T.card scale.large
  have le : M ≤ depth T.card M := by linarith
  refine ⟨by linarith [scale.large], scale.size.trans le, gap.active, gap.peak,
    weak gap out, one_div_le_one_div_of_le (by positivity) big,?_,?_⟩
  · intro x hx j ne
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith :
      2*M ≤ depth T.card M)) (away scale hx ne)
  intro x hx
  exact le_of_not_gt fun h => good (mem_filter.mpr ⟨mem_compl.mpr out,x,hx,h⟩)

end
end Max.Hypotheses.PolyMax.Annulus.WeakTail
