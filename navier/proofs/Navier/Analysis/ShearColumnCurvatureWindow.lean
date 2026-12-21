import Navier.Analysis.ShearColumnLaunchTail
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.Orthogonal
/-!
# A paid curvature test on a product of launch balls

The comparison needs only two continuous scalar functions along each ray
and upper bounds on their lower right Dini derivatives. A separate bridge
uses ordinary Fréchet derivatives of a paid comparison functional. The
exterior is the entire orthogonal complement of the selected launch space.
No estimate here identifies a numerical Hessian with the PDE Hessian.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window

open Set Filter
open scoped Topology InnerProductSpace

set_option autoImplicit false
noncomputable section

/-- A bound on the lower right Dini derivative. The favorable sequence
may depend on both the base point and the test level. -/
def RightBound (f : ℝ → ℝ) (t d : ℝ) : Prop :=
  ∀ r, d < r → ∃ᶠ z in 𝓝[>] t, slope f t z < r

/-- Two consecutive scalar comparisons. The auxiliary slope need not
be differentiable or even the actual derivative of the price. -/
theorem segment_upper {f s : ℝ → ℝ} {g k : ℝ}
    (cf : ContinuousOn f (Icc 0 1)) (cs : ContinuousOn s (Icc 0 1))
    (first : ∀ t ∈ Ico 0 1, RightBound f t (s t)) (initial : s 0 ≤ g)
    (second : ∀ t ∈ Ico 0 1, RightBound s t k) :
    f 1 ≤ f 0 + g + k/2 := by
  have upper : ∀ ⦃t⦄, t ∈ Icc (0:ℝ) 1 → s t ≤ g + k*t := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary
      (B := fun t => g + k*t) (B' := fun _ => k) cs (by simpa) (by fun_prop) ?_ second
    intro t _
    simpa using (((hasDerivAt_id' t).const_mul k).const_add g).hasDerivWithinAt
      (s := Ici t)
  let B := fun t => f 0 + g*t + k/2*t^2
  have der (t : ℝ) (_ : t ∈ Ico (0:ℝ) 1) :
      HasDerivWithinAt B (g + k*t) (Ici t) t := by
    have d := (((hasDerivAt_id' t).const_mul g).const_add (f 0)).fun_add
      (((hasDerivAt_id' t).fun_pow 2).const_mul (k/2))
    norm_num at d
    convert! d.hasDerivWithinAt (s := Ici t) using 1
    ring
  have h := image_le_of_liminf_slope_right_le_deriv_boundary cf
    (B := B) (B' := fun t => g + k*t) (by simp [B]) (by unfold B; fun_prop) der
    (fun t ht r hr => first t ht r ((upper ⟨ht.1,ht.2.le⟩).trans_lt hr))
    (right_mem_Icc.mpr zero_le_one)
  simpa [B] using h

/-- Twice the quadratic charge. Both mixed contributions are included. -/
def form (a χ c b r : ℝ) := a*b^2 + 2*χ*b*r + c*r^2

/-- Exact worst-case test given only the three block bounds. Includes
the zero-pivot cases. Necessity concerns the scalar majorant, since the
three operator bounds need not all be attained in one direction. -/
theorem schur_iff {a χ c μ : ℝ} (positive : 0 ≤ χ) :
    (∀ b r : ℝ, 0 ≤ b → 0 ≤ r → form a χ c b r ≤ μ*(b^2+r^2)) ↔
      a ≤ μ ∧ c ≤ μ ∧ χ^2 ≤ (μ-a)*(μ-c) := by
  unfold form
  constructor
  · intro all
    have ha : a ≤ μ := by simpa using all 1 0 zero_le_one le_rfl
    have hc : c ≤ μ := by simpa using all 0 1 le_rfl zero_le_one
    refine ⟨ha,hc,?_⟩
    rcases ha.eq_or_lt with e | lt
    · subst a
      linarith only [all (μ-c+1) χ (by linarith only [hc]) positive,
        mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg χ)]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
    linarith only [all χ (μ-a) positive (sub_nonneg.mpr ha)]
  · rintro ⟨ha,hc,det⟩ b r hb hr
    have h : 2*χ*b*r ≤ (μ-a)*b^2 + (μ-c)*r^2 := by
      apply (sq_le_sq₀ (by positivity)
        (add_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg _))
          (mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg _)))).mp
      linarith only [mul_le_mul_of_nonneg_right det (sq_nonneg (b*r)),
        sq_nonneg ((μ-a)*b^2 - (μ-c)*r^2)]
    linarith only [h]

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The ordered mixed evaluations are added before bounding them.
Orthogonality of the launch split gives no such estimate on its own. -/
structure Blocks (P : Submodule ℝ V) (Q : V →L[ℝ] V →L[ℝ] ℝ) (a χ c : ℝ) : Prop where
  resolved : ∀ w ∈ P, Q w w ≤ a*‖w‖^2
  exterior : ∀ h ∈ Pᗮ, Q h h ≤ c*‖h‖^2
  mixed : ∀ w ∈ P, ∀ h ∈ Pᗮ, Q w h + Q h w ≤ 2*χ*‖w‖*‖h‖

variable {P : Submodule ℝ V} {w h v : V} {a χ c μ L η B R : ℝ}

theorem Blocks.upper {Q : V →L[ℝ] V →L[ℝ] ℝ} (test : Blocks P Q a χ c)
    (hw : w ∈ P) (hh : h ∈ Pᗮ) :
    Q (w+h) (w+h) ≤ form a χ c ‖w‖ ‖h‖ := by
  simp only [map_add,add_apply,form]
  linarith only [test.resolved w hw,test.exterior h hh,test.mixed w hw h hh]

/-- The product of launch balls, translated by the reference launch. -/
def Region (P : Submodule ℝ V) (v : V) (B R : ℝ) : Set V :=
  {x | ∃ w ∈ P, ∃ h ∈ Pᗮ, ‖w‖ ≤ B ∧ ‖h‖ ≤ R ∧ x = v + (w+h)}

theorem ray_mem (hw : w ∈ P) (hh : h ∈ Pᗮ) (bw : ‖w‖ ≤ B) (rh : ‖h‖ ≤ R)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    v + t • (w+h) ∈ Region P v B R := by
  have shrink (u : V) : ‖t • u‖ ≤ ‖u‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  exact ⟨_, P.smul_mem t hw, _, Pᗮ.smul_mem t hh,
    (shrink w).trans bw,(shrink h).trans rh, by rw [smul_add]⟩

/-- D is the derivative of the *paid* functional on the specified
region. Its derivative K must also cover points away from the center.
No extension of the block bounds outside the region is required. -/
structure Test (P : Submodule ℝ V) (v : V) (B R L η a χ c : ℝ)
    (J : V → ℝ) (D : V → V →L[ℝ] ℝ) (K : V → V →L[ℝ] V →L[ℝ] ℝ) : Prop where
  first : ∀ x ∈ Region P v B R, HasFDerivAt J (D x) x
  second : ∀ x ∈ Region P v B R, HasFDerivAt D (K x) x
  low : ∀ w ∈ P, D v w ≤ L*‖w‖
  high : ∀ h ∈ Pᗮ, D v h ≤ η*‖h‖
  blocks : ∀ x ∈ Region P v B R, Blocks P (K x) a χ c

variable {J : V → ℝ} {D : V → V →L[ℝ] ℝ} {K : V → V →L[ℝ] V →L[ℝ] ℝ}

/-- Retaining the anisotropic charge allows a rectangle test even
when the isotropic spectral bound is too expensive. -/
theorem Test.upper (test : Test P v B R L η a χ c J D K)
    (hw : w ∈ P) (hh : h ∈ Pᗮ) (bw : ‖w‖ ≤ B) (rh : ‖h‖ ≤ R) :
    J (v+(w+h)) ≤ J v + (L*‖w‖ + η*‖h‖) + form a χ c ‖w‖ ‖h‖/2 := by
  let q := w+h
  let path := fun t : ℝ => v + t • q
  have inside (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : path t ∈ Region P v B R :=
    ray_mem hw hh bw rh ht
  have line (t : ℝ) : HasDerivAt path q t := by
    simpa [path] using ((hasDerivAt_id' t).smul_const q).const_add v
  have d (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (J ∘ path) (D (path t) q) t :=
    (test.first _ (inside t ht)).comp_hasDerivAt t (line t)
  have dd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun u => D (path u) q) (K (path t) q q) t := by
    simpa [Function.comp_def] using
      ((test.second _ (inside t ht)).comp_hasDerivAt t (line t)).clm_apply
        (hasDerivAt_const t q)
  have init : D (path 0) q ≤ L*‖w‖ + η*‖h‖ := by
    simpa [path,q] using add_le_add (test.low w hw) (test.high h hh)
  have bound := segment_upper (f := J ∘ path) (s := fun t => D (path t) q)
    (k := form a χ c ‖w‖ ‖h‖)
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dd t ht).continuousAt.continuousWithinAt)
    (fun t ht _ hr => (d t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt.liminf_right_slope_le hr) init
    (fun t ht _ hr => (dd t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt.liminf_right_slope_le
      (((test.blocks _ (inside t ⟨ht.1,ht.2.le⟩)).upper hw hh).trans_lt hr))
  simpa [path,q] using bound

/-- Benchmark comparison including a single reserve on top of the
center, which already includes its own error. -/
def benchmark (μ b r : ℝ) :=
  1.67693 + 0.0001 + (0.009*b + 0.0001*r) + μ*(b^2+r^2)/2

private theorem corner {b r : ℝ} (hb : b ∈ Icc (0:ℝ) 0.01) (hr : r ∈ Icc (0:ℝ) 0.1)
    (pos : 0 ≤ μ) : benchmark μ b r ≤ benchmark μ 0.01 0.1 := by
  unfold benchmark
  linarith only [hb.2,hr.2,mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ hb.1 hb.2 2) (pow_le_pow_left₀ hr.1 hr.2 2)) pos]

/-- Necessary and sufficient for this scalar allocation to pass the
entire rectangle. Beyond the threshold the allocation itself fails,
with no conclusion about the actual response. -/
theorem benchmark_iff (μ : ℝ) :
    (∀ b ∈ Icc (0:ℝ) 0.01, ∀ r ∈ Icc (0:ℝ) 0.1, benchmark μ b r ≤ 1.68) ↔
      μ ≤ 287/505 := by
  constructor
  · intro all
    have h := all 0.01 (by constructor <;> norm_num) 0.1 (by constructor <;> norm_num)
    unfold benchmark at h
    linarith only [h]
  · intro fit b hb r hr
    have h := corner (μ := 287/505) hb hr (by norm_num)
    unfold benchmark at h ⊢
    linarith only [h,mul_le_mul_of_nonneg_right fit (add_nonneg (sq_nonneg b) (sq_nonneg r))]

/-- For negative curvature the far corner can underprice the maximum.
Here the maximizer lies in the relative interior of the resolved edge. -/
theorem negative_peak :
    (∀ b ∈ Icc (0:ℝ) 0.01, ∀ r ∈ Icc (0:ℝ) 0.1,
      benchmark (-0.02) b r ≤ 1.67711925) ∧
    benchmark (-0.02) 0.01 0.005 = 1.67711925 ∧
    benchmark (-0.02) 0.01 0.1 < 1.67711925 := by
  refine ⟨?_,by norm_num [benchmark],by norm_num [benchmark]⟩
  intro b hb r _
  unfold benchmark
  linarith only [hb.2,sq_nonneg (b-0.01),sq_nonneg (r-0.005)]

/-- The resolved and exterior tests are uniform over every launch in
the product. The response may differ from J by a separately certified
comparison reserve. There is no stationarity hypothesis. -/
theorem Test.supports {F : V → Response H}
    (test : Test P v 0.01 0.1 0.009 0.0001 a χ c J D K)
    (center : J v ≤ 1.67693)
    (error : ∀ x ∈ Region P v 0.01 0.1, price (F x) ≤ J x + 0.0001)
    (positive : 0 ≤ χ) (schur : a ≤ 0.5 ∧ c ≤ 0.5 ∧ χ^2 ≤ (0.5-a)*(0.5-c)) :
    ∀ x, ∀ _inside : x ∈ Region P v 0.01 0.1, price (F x) ≤ 1.679655 ∧ (F x).Supports 1.68 0.192 := by
  intro x hx
  have reserve := error x hx
  obtain ⟨w,hw,h,hh,bw,rh,rfl⟩ := hx
  have cap := (schur_iff positive).mpr schur ‖w‖ ‖h‖ (norm_nonneg _) (norm_nonneg _)
  have edge := corner (μ := 0.5) ⟨norm_nonneg _,bw⟩ ⟨norm_nonneg _,rh⟩ (by norm_num)
  unfold benchmark at edge
  have bound : price (F (v+(w+h))) ≤ 1.679655 := by
    linarith only [reserve,center,test.upper hw hh bw rh,cap,edge]
  exact ⟨bound,price_iff_supports.mp (bound.trans (by norm_num))⟩

/-- The same allocation, retaining both directional charges. -/
def anisotropic (a χ c b r : ℝ) :=
  1.67693 + 0.0001 + (0.009*b + 0.0001*r) + form a χ c b r/2

/-- For nonnegative entries the exact mixed-block allowance depends
linearly on the two diagonal bounds. -/
theorem anisotropic_iff (ha : 0 ≤ a) (mixed : 0 ≤ χ) (hc : 0 ≤ c) {ceiling : ℝ} :
    (∀ b ∈ Icc (0:ℝ) 0.01, ∀ r ∈ Icc (0:ℝ) 0.1, anisotropic a χ c b r ≤ ceiling) ↔
      1.67713 + 0.00005*a + 0.001*χ + 0.005*c ≤ ceiling := by
  unfold anisotropic form
  constructor
  · intro all
    linarith only [all 0.01 (by constructor <;> norm_num) 0.1 (by constructor <;> norm_num)]
  · intro fit b hb r hr
    linarith only [fit,hb.2,hr.2,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.1 hb.2 2) ha,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 2) hc,
      mul_le_mul_of_nonneg_left (mul_le_mul hb.2 hr.2 hr.1 (by norm_num)) mixed]

/-- The proposed work coefficients 20 and 0.22 become 39.616 and
0.056 after subtracting the velocity price and converting to Hessian
units. The rectangle tolerates a mixed Hessian bound up to 0.6092.
No isotropic majorant of these charges passes the same allocation. -/
theorem anisotropic_gap (mixed : 0 ≤ χ) :
    ((∀ b ∈ Icc (0:ℝ) 0.01, ∀ r ∈ Icc (0:ℝ) 0.1,
        anisotropic 39.616 χ 0.056 b r ≤ 1.68) ↔ χ ≤ 0.6092) ∧
    ¬ ∃ μ, (∀ b r : ℝ, 0 ≤ b → 0 ≤ r → form 39.616 χ 0.056 b r ≤ μ*(b^2+r^2)) ∧
      (∀ b ∈ Icc (0:ℝ) 0.01, ∀ r ∈ Icc (0:ℝ) 0.1, benchmark μ b r ≤ 1.68) := by
  constructor
  · rw [anisotropic_iff (by norm_num) mixed (by norm_num)]
    constructor <;> intro bound <;> linarith only [bound]
  · rintro ⟨μ,major,pass⟩
    linarith only [((schur_iff mixed).mp major).1,(benchmark_iff μ).mp pass]

/-- The direct rectangle route yields the proposed 1.6795908 with
mixed work coefficient 0.1, hence mixed Hessian coefficient 0.2. -/
theorem Test.supports_anisotropic {F : V → Response H}
    (test : Test P v 0.01 0.1 0.009 0.0001 39.616 0.2 0.056 J D K)
    (center : J v ≤ 1.67693)
    (error : ∀ x ∈ Region P v 0.01 0.1, price (F x) ≤ J x + 0.0001) :
    ∀ x, ∀ _inside : x ∈ Region P v 0.01 0.1, price (F x) ≤ 1.6795908 ∧ (F x).Supports 1.68 0.192 := by
  intro x hx
  have reserve := error x hx
  obtain ⟨w,hw,h,hh,bw,rh,rfl⟩ := hx
  have cap := (anisotropic_iff (a := 39.616) (χ := 0.2) (c := 0.056)
    (ceiling := 1.6795908) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
      ‖w‖ ⟨norm_nonneg _,bw⟩ ‖h‖ ⟨norm_nonneg _,rh⟩
  unfold anisotropic at cap
  have bound : price (F (v+(w+h))) ≤ 1.6795908 := by
    linarith only [cap,reserve,center,test.upper hw hh bw rh]
  exact ⟨bound,price_iff_supports.mp (bound.trans (by norm_num))⟩

open Polynomial

/-- Arbitrary finite samples, including the reference and the endpoint,
can see precisely the price, slope and strictly negative curvature of a
safe quadratic even though a polynomial response violates the support
line in the interior. This is an obstruction at the response interface,
without any claim of realizability by a particular flow. -/
theorem finite_grid_escape (grid : Finset ℝ) :
    ∃ (F : ℝ → Response ℝ) (p : Polynomial ℝ),
      (∀ t, price (F t) = p.eval t) ∧
      (∀ t ∈ insert 0 (insert 0.1 grid), price (F t) = 1.67693 - t^2 ∧
        deriv (price ∘ F) t = -2*t ∧ deriv (deriv (price ∘ F)) t = -2) ∧
      ∃ t ∈ Ioo (0:ℝ) 0.1, 1.68005 ≤ price (F t) ∧ ¬ (F t).Supports 1.68 0.192 := by
  classical
  let S := insert (0:ℝ) (insert 0.1 grid)
  obtain ⟨x,hx,outside⟩ := (Ioo_infinite (by norm_num : (0:ℝ) < 0.1)).exists_notMem_finset S
  let q : Polynomial ℝ := ∏ y ∈ S, (X - C y)
  have vanish (t : ℝ) (ht : t ∈ S) : q.eval t = 0 := by
    unfold q
    rw [eval_prod]
    exact Finset.prod_eq_zero ht (by simp)
  have survives : q.eval x ≠ 0 := by
    simp only [q,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun y hy => sub_ne_zero.mpr
      (fun e => outside (e.symm ▸ hy))
  let scale := (0.00312+x^2) / (q.eval x)^4
  let p : Polynomial ℝ := C 1.67693 - X^2 + C scale * q^4
  let F : ℝ → Response ℝ := fun t =>
    ⟨t^2,0,p.eval t + 0.192*t^2,0,le_rfl,by simpa using sq_nonneg t⟩
  have eq (t : ℝ) : price (F t) = p.eval t := by simp [F,price,value]
  refine ⟨F,p,eq,?_,x,hx,?_⟩
  · have diff : deriv (price ∘ F) = fun t => p.derivative.eval t := by
      rw [show price ∘ F = fun t => p.eval t from funext eq]
      exact funext (fun t => p.deriv)
    intro t ht
    rw [eq,diff,Polynomial.deriv]
    norm_num [p,derivative_mul,derivative_pow,vanish t ht]
  · have value : price (F x) = 1.68005 := by
      rw [eq]
      simp only [p,eval_add,eval_sub,eval_C,eval_pow,eval_X,eval_mul,scale,
        div_mul_cancel₀ _ (pow_ne_zero 4 survives)]
      ring
    rw [← price_iff_supports,value]
    norm_num

end
end Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.segment_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.segment_upper

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.schur_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.schur_iff

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Blocks.upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Blocks.upper

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.ray_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.ray_mem

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Test.upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Test.upper

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.benchmark_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.benchmark_iff

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.negative_peak' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.negative_peak

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Test.supports' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Test.supports

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.anisotropic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.anisotropic_iff

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.anisotropic_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.anisotropic_gap

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Test.supports_anisotropic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Test.supports_anisotropic

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.finite_grid_escape' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.finite_grid_escape
