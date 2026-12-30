import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.PolyMax.Annulus.Patterns

/-! # Cubic growth for cuts of the complex squared distances

The root is complex, but a label varies in three real dimensions.
The squared modulus is a quartic in the coordinates of that label. -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open MvPolynomial

variable {n : ℕ}

/-- Bilinear squared distance, without conjugation. -/
def quad (x : Fin 3 → ℂ) (p : Space) := ∑ j, (x j - (p j : ℂ))^2

/-- All level sets used to control the logarithmic variation. -/
def cuts (p : Fin n → Space) : Set (Set (Fin n)) :=
  {s | ∃ (x : Fin 3 → ℂ) (t : ℝ), s = {i | ‖quad x (p i)‖ ≤ t}}

/-- Strict sign patterns of degree at most four on this sample. -/
def quartics (p : Fin n → Space) : Set (Set (Fin n)) :=
  {s | ∃ f : MvPolynomial (Fin 3) ℝ, f.totalDegree ≤ 4 ∧ (∀ i, eval (fun j => p i j) f ≠ 0) ∧
    ∀ i, i ∈ s ↔ 0 < eval (fun j => p i j) f}

namespace Cuts

private abbrev Poly := MvPolynomial (Fin 3) ℝ

variable (x : Fin 3 → ℂ)

private def realPart : Poly := ∑ j, ((C (x j).re - X j)^2 - C ((x j).im^2))

private def imagPart : Poly := ∑ j, C (2 * (x j).im) * (C (x j).re - X j)

private def square : Poly := realPart x ^ 2 + imagPart x ^ 2

private theorem eval_real (p : Space) : eval (fun j => p j) (realPart x) = (quad x p).re := by
  simp only [realPart,quad,map_sum,map_sub,map_mul,eval_C,eval_X,Complex.re_sum,
    sq,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
    Complex.ofReal_im,sub_zero]

private theorem eval_imag (p : Space) : eval (fun j => p j) (imagPart x) = (quad x p).im := by
  simp only [imagPart,quad,map_sum,map_sub,map_mul,eval_C,eval_X,Complex.im_sum,
    sq,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
    Complex.ofReal_im,sub_zero]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem real_degree : (realPart x).totalDegree ≤ 2 := by
  refine (totalDegree_finsetSum ..).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_sub ..).trans (max_le ?_ (by rw [totalDegree_C]; decide))
  refine (totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 (show _ ≤ 1 from ?_))
  exact (totalDegree_sub ..).trans (by simp)

private theorem imag_degree : (imagPart x).totalDegree ≤ 2 := by
  refine (totalDegree_finsetSum ..).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_mul ..).trans ?_
  simp only [totalDegree_C,zero_add]
  exact (totalDegree_sub ..).trans (by simp)

private theorem ev (p : Space) : eval (fun j => p j) (square x) = ‖quad x p‖^2 := by
  rw [square,map_add,map_pow,map_pow,eval_real,eval_imag,Complex.sq_norm,Complex.normSq_apply,sq,sq]

private theorem degree : (square x).totalDegree ≤ 4 := by
  refine (totalDegree_add ..).trans (max_le ?_ ?_)
  · exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 (real_degree x))
  exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 (imag_degree x))

/-- Move a weak cutoff off the entire finite sample. -/
private theorem shift (u : Fin n → ℝ) (b : ℝ) :
    ∃ c, ∀ i, u i ≠ c ∧ (u i ≤ b ↔ u i < c) := by
  let S := Finset.univ.filter fun i => b < u i
  suffices ∃ c, b < c ∧ ∀ i ∈ S, c < u i by
    obtain ⟨c,hc,small⟩ := this
    refine ⟨c,fun i => ?_⟩
    rcases le_or_gt (u i) b with le|gt
    · exact ⟨(le.trans_lt hc).ne,iff_of_true le (le.trans_lt hc)⟩
    have h := small i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,gt⟩)
    exact ⟨h.ne',iff_of_false gt.not_ge h.not_gt⟩
  rcases S.eq_empty_or_nonempty with empty|ne
  · exact ⟨b+1,lt_add_one _,by simp [empty]⟩
  obtain ⟨j,hj,least⟩ := Finset.exists_min_image S u ne
  obtain ⟨c,hc,hj⟩ := exists_between (Finset.mem_filter.mp hj).2
  exact ⟨c,hc,fun i hi => hj.trans_le (least i hi)⟩

theorem sublevel (p : Fin n → Space) (f : MvPolynomial (Fin 3) ℝ)
    (deg : f.totalDegree ≤ 4) (t : ℝ) :
    {i | eval (fun j => p i j) f ≤ t} ∈ quartics p := by
  obtain ⟨c,hc⟩ := shift (fun i => eval (fun j => p i j) f) t
  refine ⟨C c - f,(totalDegree_sub ..).trans (max_le (by simp) deg),?_,?_⟩
  · intro i
    rw [map_sub,eval_C]
    exact sub_ne_zero.mpr (hc i).1.symm
  intro i
  rw [map_sub,eval_C,sub_pos,mem_setOf_eq]
  exact (hc i).2

/-- Clipping the two coordinates of the squared distance will also use
the negative real and imaginary projections. -/
theorem linear (p : Fin n → Space) (a b t : ℝ) :
    {i | a * (quad x (p i)).re + b * (quad x (p i)).im ≤ t} ∈ quartics p := by
  let f := C a * realPart x + C b * imagPart x
  have deg : f.totalDegree ≤ 4 := by
    refine (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans ?_)
      ((totalDegree_mul ..).trans ?_))
    · rw [totalDegree_C,zero_add]
      exact (real_degree x).trans (by decide)
    rw [totalDegree_C,zero_add]
    exact (imag_degree x).trans (by decide)
  simpa only [f,map_add,map_mul,eval_C,eval_real,eval_imag] using sublevel p f deg t

/-- Every cut has a quartic sign test avoiding zero at all sample points. -/
theorem test (p : Fin n → Space) (s : Set (Fin n)) (hs : s ∈ cuts p) :
    ∃ f : MvPolynomial (Fin 3) ℝ, f.totalDegree ≤ 4 ∧ (∀ i, eval (fun j => p i j) f ≠ 0) ∧
      ∀ i, i ∈ s ↔ 0 < eval (fun j => p i j) f := by
  obtain ⟨x,t,rfl⟩ := hs
  let b := if 0 ≤ t then t^2 else -1
  obtain ⟨c,hc⟩ := shift (fun i => ‖quad x (p i)‖^2) b
  refine ⟨C c - square x,(totalDegree_sub ..).trans (max_le (by simp) (degree x)),?_,?_⟩
  · intro i
    rw [map_sub,eval_C,ev]
    exact sub_ne_zero.mpr (hc i).1.symm
  intro i
  rw [map_sub,eval_C,ev,sub_pos,← (hc i).2,mem_setOf_eq]
  by_cases ht : 0 ≤ t
  · rw [show b = t^2 by simp [b,ht],sq_le_sq₀ (norm_nonneg _) ht]
  rw [show b = -1 by simp [b,ht]]
  exact iff_of_false (not_le.mpr ((lt_of_not_ge ht).trans_le (norm_nonneg _)))
    (not_le.mpr ((neg_lt_zero.mpr zero_lt_one).trans_le (sq_nonneg _)))

end Cuts

theorem quartics_cubic (p : Fin n → Space) : Matching.Cubic (quartics p) (8^3) := by
  intro k s h
  unfold quartics at h
  simp only [mem_setOf_eq] at h
  choose f deg ne sign using h
  refine (sign_patterns (fun i j => p i j) s f deg (fun i j => ne j i)
    (fun i j => sign j i)).trans ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

theorem cuts_cubic (p : Fin n → Space) : Matching.Cubic (cuts p) (8^3) :=
  fun k s h => quartics_cubic p k s fun j => Cuts.test p _ (h j)

end
end Max.Hypotheses.PolyMax.Annulus
