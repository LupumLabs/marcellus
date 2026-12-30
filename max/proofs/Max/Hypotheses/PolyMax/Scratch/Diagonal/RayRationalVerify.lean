import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalCost
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalMix

/-! # Checking the normalized error against actual polynomial ratios

The measured derivatives are those of the chosen polynomial
representatives. Equality on the open half-space transfers their
values and derivatives before the observation direction is chosen.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalVerify

open RayRationalFrame RayRationalField RayRationalCost RayRationalJet RayRationalOrder
open JointProbe Filter Topology Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {f : Chart n}
  {T : Index n → JointProbe.Quotient} {x : Space}

def Represents (p : Fin n → Space) (f : Chart n) (R : JointProbe.Quotient) (g : Space → ℝ) :=
  ∀ y ∈ half p f, read R.den y ≠ 0 ∧ ratio R y = g y

def Exact (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n)
    (T : Index n → JointProbe.Quotient) :=
  ∀ j, Represents p f (T j) (probe p q f j)

theorem near {g : Space → ℝ} {R : JointProbe.Quotient} (ok : Represents p f R g)
    (h : Fits p f x) : g =ᶠ[𝓝 x] ratio R := by
  have c : Continuous (height p f) := by unfold height; fun_prop
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds h.pos)] with y hy
  exact (ok y hy).2.symm

theorem readings (act : ∃ i, q i ≠ 0) (ok : Exact p q f T) (h : Fits p f x)
    (j : Index n) : read (T j).den x ≠ 0 ∧ |ratio (T j) x| ≤ 1 := by
  obtain ⟨live,eq⟩ := ok j x h.pos
  refine ⟨live,eq.symm ▸ ?_⟩
  rcases j with k | i | i
  · exact angle_le h k
  · exact scale_le h i
  exact share_le act h.pos i

def bill (T : Index n → JointProbe.Quotient) (x v : Space) :=
  ∑ j, |fderiv ℝ (ratio (T j)) x v|

theorem controls (act : ∃ i, q i ≠ 0) (ok : Exact p q f T) (h : Fits p f x)
    (v : Space) (j : Index n) : Bound x v (bill T x v) (probe p q f j) 1 := by
  obtain ⟨live,le⟩ := readings act ok h j
  refine Bound.congr (f := ratio (T j)) ⟨(good live).differentiableAt one_ne_zero,le,?_⟩
    (near (ok j) h)
  rw [one_mul,bill]
  exact single_le_sum (f := fun i => |fderiv ℝ (ratio (T i)) x v|)
    (fun _ _ => abs_nonneg _) (mem_univ j)

theorem exposure (ok : Exact p q f T) (h : Fits p f x) (v : Space) :
    ∑ j, |fderiv ℝ (share p q f j) x v| ≤ bill T x v := by
  have e (j : Fin n) : fderiv ℝ (share p q f j) x =
      fderiv ℝ (ratio (T (.inr (.inr j)))) x := (near (ok (.inr (.inr j))) h).fderiv_eq
  simp_rw [e]
  rw [bill,Fintype.sum_sum_type,Fintype.sum_sum_type]
  exact le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_left (by positivity))

theorem bound (act : ∃ i, q i ≠ 0) (ok : Exact p q f T) (h : Fits p f x)
    (d : ℕ) (k : Fin 3) (v : Space) :
    Bound x v (bill T x v) (error p q f d k) (1/2^d) := by
  have input (j) : RayRationalShape.Input p f x v (bill T x v) j :=
    ⟨h,by unfold bill; positivity,fun i => controls act ok h v (.inl i),
      controls act ok h v (.inr (.inl j))⟩
  have smooth (j) : DifferentiableAt ℝ (share p q f j) x :=
    (controls act ok h v (.inr (.inr j))).diff
  have t0 := pos d
  rw [← spare,show (2:ℝ)^24 * tiny d = 2 * (2^23*tiny d) by ring]
  exact RayRationalMix.convex (by positivity : 0 ≤ 2^23*tiny d) smooth
    (share_nonneg act h.pos) (share_sum act h.pos) (exposure ok h v)
    (fun j => RayRationalSource.estimate (input j) q k d)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalVerify
