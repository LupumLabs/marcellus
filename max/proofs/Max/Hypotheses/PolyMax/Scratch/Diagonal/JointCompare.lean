import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWedge
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBox

/-! # From directional derivative bounds to total angular multiplicity

At each position the observer may select any one of the candidate
lists. The bounds use the square of the list length and the first
power of the number of lists, independent of the number of charts
needed for the real critical locus.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCompare

open RaySurface RayAtlas RayIntegral RayPanels RayArea RayBudget JointProbe JointProbeRank
open JointBox JointWedge JointLimited Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n N d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {S : Set Space} {B : ℝ} {A : Atlas S} {f : Plane → Space} {y : Plane} {j : ℕ}
  {T : ι → JointProbe.Quotient} {x : Space}

def Active (T : ι → JointProbe.Quotient) (x : Space) :=
  ∀ i, read (T i).den x ≠ 0 ∧ |ratio (T i) x| ≤ 2

def Controls (T : ι → JointProbe.Quotient) (B : ℝ) (p : Fin n → Space) (q : Fin n → ℝ)
    (x : Space) :=
  Active T x ∧ ∀ v, ‖fderiv ℝ (bearing p q) x v‖ ≤
    B * ∑ i, |fderiv ℝ (ratio (T i)) x v|

def pair (T : ι → JointProbe.Quotient) (k : ι × ι) : JointProbeRank.Pair :=
  (T k.1,T k.2)

omit [Fintype ι] in
theorem valid (ok : Active T x) (k : ι × ι) : Visible (pair T k) x :=
  ⟨⟨(ok k.1).1,(ok k.2).1⟩,abs_le.mp (ok k.1).2,abs_le.mp (ok k.2).2⟩

theorem det (h : f y ∈ Above p q) (hf : ContDiffAt ℝ 1 f y) (b : 0 ≤ B)
    (ok : Controls T B p q (f y)) :
    |(fderiv ℝ (bearing p q ∘ f) y).det| ≤
      B^2 * ∑ k, |(fderiv ℝ (probe (pair T k) ∘ f) y).det| := by
  let V (i : ι) := (fderiv ℝ (ratio (T i)) (f y)).comp (fderiv ℝ f y)
  have fd := (hf.differentiableAt one_ne_zero).hasFDerivAt
  have rd (i) := ((good (ok.1 i).1).differentiableAt one_ne_zero).hasFDerivAt.comp y fd
  have eq (k : ι × ι) : fderiv ℝ (probe (pair T k) ∘ f) y =
      (V k.1).prod (V k.2) := ((rd k.1).prodMk (rd k.2)).fderiv
  simp_rw [eq]
  apply JointWedge.compare _ V b
  intro v
  have bd := ((positive h).differentiableAt one_ne_zero).hasFDerivAt
  rw [(bd.comp y fd).fderiv]
  exact ok.2 _

theorem pay (sub : S ⊆ Above p q) (hy : y ∈ params A j) (b : 0 ≤ B)
    (ok : Controls T B p q (A.param j y)) :
    density (bearing p q ∘ A.param j) y ≤ ENNReal.ofReal (B^2) * ∑ k, fee A (pair T k) j y := by
  have rep := represented A j y hy
  have e := ENNReal.ofReal_le_ofReal (det (sub (A.sub j rep.1)) rep.2.2 b ok)
  simp_rw [fun k => exact_fee hy (valid ok.1 k)]
  rw [ENNReal.ofReal_mul (sq_nonneg B),ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => abs_nonneg _)] at e
  exact e

theorem amount (h : Limited S N d)
    (sub : S ⊆ Above p q) (A : Atlas S) (M : κ → ι → JointProbe.Quotient)
    (low : ∀ k l, Low (M k l) d) (b : 0 ≤ B)
    (paying : ∀ x ∈ S, bearing p q x ∈ square → ∃ k, Controls (M k) B p q x) :
    RayApart.charge p q S ≤ ENNReal.ofReal (B^2) *
      (Fintype.card κ * (Fintype.card ι : ℝ≥0∞)^2 * (JointCritical.price N d * 16)) := by
  let R (k : κ × ι × ι) := pair (M k.1) k.2
  have low' (k) : Budget (R k) d := ⟨low _ _,low _ _⟩
  have card : (Fintype.card (κ × ι × ι) : ℝ≥0∞) = Fintype.card κ * (Fintype.card ι : ℝ≥0∞)^2 := by
    simp [sq]
  rw [← card]
  apply JointBox.menu h sub A R low'
  intro j y hy ins
  obtain ⟨k,ok⟩ := paying _ (A.sub j (represented A j y hy).1) ins
  rw [Fintype.sum_prod_type]
  exact (pay sub hy b ok).trans (mul_le_mul_right (Finset.single_le_sum
    (f := fun k => ∑ l, fee A (pair (M k) l) j y) (fun _ _ => bot_le)
    (Finset.mem_univ k)) _)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCompare
