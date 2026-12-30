import Max.Hypotheses.PolyMax.Annulus.WeakTail.Exceptions

/-! # Paying a retained degree only for unclassified weak-site balls -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakTail

open Finset Metric Electrostatics WeakCore ComplexDegree Lift Sheet ComplexRoots
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {o i : Fin n} {M : ℝ}
  {T E : Finset (Fin n)} {x : Space}

def Outside (p : Fin n → Space) (T E : Finset (Fin n)) (M : ℝ) (x : Space) : Prop :=
  ∀ i, i ∉ T → i ∉ E → x ∉ patch p M i

private theorem far (scale : Scale p o M) (out : x ∉ patch p M i) :
    dist x (p o) < M^4 * dist x (p i) := by
  have pm := scale.pos
  have low : 1 < 8*M * dist x (p i) := by
    rw [mul_comm,← div_lt_iff₀ (by positivity)]
    exact lt_of_not_ge (fun e => out (mem_closedBall.mpr e))
  have big : 64 ≤ M^2 := by nlinarith [scale.large]
  have slack : 1 + 16*M^2 < M^4 := by nlinarith [sq_nonneg (M^2-16)]
  calc
    _ ≤ dist x (p i) + (M+M) := (dist_triangle x (p i) (p o)).trans
      (add_le_add le_rfl ((dist_le_norm_add_norm ..).trans
        (add_le_add (scale.sites i) (scale.sites o))))
    _ < (1+16*M^2)*dist x (p i) := by
      linarith only [mul_lt_mul_of_pos_left low pm]
    _ ≤ _ := mul_le_mul_of_nonneg_right slack.le dist_nonneg

private theorem choose_ball (scale : Scale p o M) (outside : Outside p T E M x) :
    ∃ e ∈ insert o E, ∀ i, i ∉ insert e T → x ∉ patch p M i := by
  by_cases hit : ∃ i ∈ E, x ∈ patch p M i
  · obtain ⟨e,he,near⟩ := hit
    exact ⟨e,mem_insert_of_mem he,fun i hi h => hi
      (mem_insert.mpr (Or.inl (disjoint scale h near)))⟩
  refine ⟨o,mem_insert_self ..,fun i hi h => ?_⟩
  by_cases he : i ∈ E
  · exact hit ⟨i,he,h⟩
  exact outside i (fun h' => hi (mem_insert_of_mem h')) he h

private theorem selected (scale : Scale p o M) (outside : Outside p T E M x)
    (root : Equilibrium p q x) (b : Bool) :
    ∃ e ∈ insert o E,
      Selected (insert e T) o (fun _ => 1/M^4) (signed p (fun _ => b) x) := by
  obtain ⟨e,he,ok⟩ := choose_ball scale outside
  refine ⟨e,he,fun i hi => ?_⟩
  have real : ratio o i (signed p (fun _ => b) x) =
      ((dist x (p i) / dist x (p o) : ℝ) : ℂ) := by
    rw [ratio_eq,signed,radii_sign,radii_physical root]
    simp only [Path.flip,dist_eq_norm,Complex.ofReal_div]
    cases b <;> simp
  rw [real,Complex.ofReal_re,div_lt_div_iff₀ (pow_pos scale.pos _)
    (dist_pos.mpr (root.1 o)),one_mul,mul_comm]
  exact far scale (ok i hi)

/-- Count both opposite lifts in every retained family. -/
theorem exterior {J : Type} [Fintype J] (scale : Scale p o M) (gap : Gap q o T (base M))
    {x : J → Space} (inj : Function.Injective x) (regular : ∀ j, Nondegenerate p q (x j))
    (outside : ∀ j, Outside p T E M (x j)) :
    2 * Fintype.card J ≤ (E.card+1) * order (T.card+1) := by
  obtain ⟨c,core,near⟩ := (relax gap scale.pos.le (base_ge scale.large)).normalize scale.large
  let z (j : Bool × J) := signed p (fun _ => j.1) (x j.2)
  have distinct : Function.Injective z := by
    intro j k eq
    obtain ⟨s,h⟩ := ComplexDegree.recover (regular j.2).1.1 eq
    exact Prod.ext (congrFun s o) (inj h)
  have simple (j : Bool × J) :
      Simple (system p (fun i => ((|q o|⁻¹ • q) i : ℂ))) (z j) := by
    apply signed_iff.mpr
    have eq : charges (|q o|⁻¹ • q) (fun _ => j.1) = (polarity j.1 * |q o|⁻¹) • q := by
      funext i
      simp [charges,mul_assoc]
    rw [eq]
    simpa using regular_dilate (regular j.2) (a := 1) zero_lt_one
      (mul_ne_zero (polarity_ne j.1) (inv_ne_zero (abs_pos.mpr gap.active).ne'))
  have bound := localized scale core near (insert o E) ⟨z,distinct,fun j =>
    ⟨simple j,selected scale (outside j.2) (regular j.2).1 j.1⟩⟩
  rw [Fintype.card_prod,Fintype.card_bool] at bound
  exact bound.trans (Nat.mul_le_mul_right _ (card_insert_le ..))

end
end Max.Hypotheses.PolyMax.Annulus.WeakTail
