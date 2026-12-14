import Mhd.Kyp.Hall.Locality.PhysicalPerturbation
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Rate-free modal tests

At inverse rate zero the two residual blocks are affine in four entries.
Positive leading minors and determinants persist for small inverse rates.
Use the squared frequency as the polynomial variable.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
noncomputable section

open Matrix Recovery Filter Topology Polynomial
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

/-- The differentiated entries pay one extra physical site. -/
structure Design (R : ℕ) where
  u : ℝ[X]
  p : ℝ[X]
  w : ℝ[X]
  v : ℝ[X]
  hu : u = 0 ∨ 2*u.natDegree+1 ≤ R
  hp : 2*p.natDegree ≤ R
  hw : 2*w.natDegree ≤ R
  hv : v = 0 ∨ 2*v.natDegree+1 ≤ R

/-- Two order-two tests. The arguments are the values of the polynomials. -/
def Test (y u p w v : ℝ) : Prop :=
  0 < 4*y*(p-u)-1 ∧
  4*y*(p-w+y*v)^2 < (4*y*(p-u)-1)*(7/5+4*y*v) ∧
  0 < 4*y*u-1 ∧
  4*y*(p-w-y*u)^2 < (4*y*u-1)*(7/5-4*y*(p+v))

def Design.Passes {R : ℕ} (D : Design R) (y : ℝ) :=
  Test y (D.u.eval y) (D.p.eval y) (D.w.eval y) (D.v.eval y)

private def pair (a b c x y : ℝ) := a*x^2 + 2*b*x*y + c*y^2

private theorem pos {a b c : ℝ} (ha : 0 < a) (hd : b^2 < a*c) (x y : ℝ) :
    (x = 0 ∧ y = 0 ∧ pair a b c x y = 0) ∨ 0 < pair a b c x y := by
  by_cases hy : y = 0
  · by_cases hx : x = 0
    · simp [hx,hy,pair]
    right
    simpa [hy,pair] using mul_pos ha (sq_pos_of_ne_zero hx)
  right
  apply pos_of_mul_pos_right _ ha.le
  unfold pair
  linarith only [sq_nonneg (a*x+b*y),mul_pos (sub_pos.mpr hd) (sq_pos_of_ne_zero hy)]

private def form (a b c d e f : ℝ) (x : Fin 4 → ℝ) :=
  pair a b c (x 0) (x 3) + pair d e f (x 1) (x 2)

private theorem form_pos (a b c d e f : ℝ) :
    (∀ x, x ≠ 0 → 0 < form a b c d e f x) ↔
      0 < a ∧ b^2 < a*c ∧ 0 < d ∧ e^2 < d*f := by
  constructor
  · intro h
    have ha : 0 < a := by
      simpa [form,pair] using h ![1,0,0,0] (by intro hz; simpa using congrFun hz 0)
    have hd : 0 < d := by
      simpa [form,pair] using h ![0,1,0,0] (by intro hz; simpa using congrFun hz 1)
    have h₁ := h ![-b,0,0,a] (by intro hz; exact ha.ne' (congrFun hz 3))
    have h₂ := h ![0,-e,d,0] (by intro hz; exact hd.ne' (congrFun hz 2))
    simp [form,pair] at h₁ h₂
    refine ⟨ha,?_,hd,?_⟩
    · apply lt_of_mul_lt_mul_left _ ha.le
      linarith only [h₁]
    apply lt_of_mul_lt_mul_left _ hd.le
    linarith only [h₂]
  rintro ⟨ha,hb,hd,he⟩ x hx
  unfold form
  rcases pos ha hb (x 0) (x 3) with ⟨h₀,h₃,h⟩|h <;>
    rcases pos hd he (x 1) (x 2) with ⟨h₁,h₂,k⟩|k
  · exact (hx (by funext i; fin_cases i <;> simp [h₀,h₁,h₂,h₃])).elim
  all_goals linarith only [h,k]

/-- Here the mixed entries include their factor of the frequency. -/
def positive (s u p w v : ℝ) : Prop :=
  ∀ x, x ≠ 0 → 0 < form (4*s*(s*p-u)-1) (2*s*(p-w+s*v)) (7/5+4*s*v)
    (4*s*u-1) (2*s*(p-w-s*u)) (7/5-4*s*(s*p+v)) x

theorem test_iff (s u p w v : ℝ) :
    Test (s^2) u p w v ↔ positive s (s*u) p w (s*v) := by
  rw [positive,form_pos,Test]
  ring_nf

theorem necessary {s l u p w v : ℝ} (h : ModeTrial s l (block u p w v)) :
    positive s (l*u) (l*p) (l*w) (l*v) := by
  intro x hx
  have he := h.strict x hx
  simp [modePerformance,block,modeG,mulVec,dotProduct,Fin.sum_univ_four] at he
  unfold form pair
  linarith only [he,sq_nonneg (p*x 0+v*x 3),sq_nonneg (w*x 1+v*x 2)]

private theorem persist {a b c p q : ℝ} (ha : 0 < a) (hb : b^2 < a*c) :
    ∀ᶠ r : ℝ in 𝓝 0, 0 < a-15/4*r^2*p^2 ∧
      (b-15/4*r^2*p*q)^2 < (a-15/4*r^2*p^2)*(c-15/4*r^2*q^2) := by
  have h : Continuous (fun r : ℝ => a-15/4*r^2*p^2) := by fun_prop
  have g : Continuous (fun r : ℝ =>
      (a-15/4*r^2*p^2)*(c-15/4*r^2*q^2)-(b-15/4*r^2*p*q)^2) := by fun_prop
  have h₀ : 0 < a-15/4*(0:ℝ)^2*p^2 := by simpa
  have g₀ : 0 < (a-15/4*(0:ℝ)^2*p^2)*(c-15/4*(0:ℝ)^2*q^2)-(b-15/4*(0:ℝ)^2*p*q)^2 :=
    by simpa using sub_pos.mpr hb
  exact (h.continuousAt.eventually (lt_mem_nhds h₀)).and
    ((g.continuousAt.eventually (lt_mem_nhds g₀)).mono fun _ e => sub_pos.mp e)

theorem sufficient {s u p w v : ℝ} (h : positive s u p w v) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ModeTrial s r⁻¹ (block (r*u) (r*p) (r*w) (r*v)) := by
  rw [positive,form_pos] at h
  obtain ⟨a,b,c,d⟩ := h
  filter_upwards [(persist (p := p) (q := v) a b).filter_mono nhdsWithin_le_nhds,
    (persist (p := w) (q := v) c d).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with r ha hb hr
  change 0 < r at hr
  have strict (x) (hx : x ≠ 0) : 0 < modePerformance s r⁻¹
      (block (r*u) (r*p) (r*w) (r*v)) x := by
    have e := (form_pos _ _ _ _ _ _).mpr ⟨ha.1,ha.2,hb⟩ x hx
    refine lt_of_lt_of_eq e ?_
    simp [modePerformance,block,modeG,mulVec,dotProduct,Fin.sum_univ_four,form,pair]
    field_simp
    ring
  refine ⟨block_symmetric _ _ _ _,Window.mode (s := s) (l := r⁻¹) (block_symmetric _ _ _ _)
    ?_,strict⟩
  intro x
  by_cases hx : x = 0
  · simp [hx,modePerformance]
  exact (strict x hx).le

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
