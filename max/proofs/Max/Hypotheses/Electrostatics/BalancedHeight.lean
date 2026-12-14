import Max.Hypotheses.Electrostatics.BalancedSaddle
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Operator.Banach

/-! # The balanced graph and its directional derivatives -/

namespace Max.Hypotheses.Electrostatics.Balanced

open Filter Topology

set_option autoImplicit false

noncomputable section

def coords (a b c : ℝ) : Quad :=
  ![(c + a) / 2, (c - a) / 2, (1 - c + b) / 2, (1 - c - b) / 2]

def lift (x y s : ℝ) : Quad :=
  ![(s + x) / 2, (s - x) / 2, (-s + y) / 2, (-s - y) / 2]

def Graph (a b c : ℝ) : Prop := OnSurface (coords a b c)

variable {a b c d x y s : ℝ} {z : Quad}

theorem graph_iff : Graph a b c ↔ |a| < c ∧ |b| < 1 - c ∧ J (coords a b c) = 0 := by
  constructor
  · intro h
    have h0 := OnSurface.pos h 0
    have h1 := OnSurface.pos h 1
    have h2 := OnSurface.pos h 2
    have h3 := OnSurface.pos h 3
    simp [coords] at h0 h1 h2 h3
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
      OnSurface.balance h⟩
  · rintro ⟨ha, hb, he⟩
    rw [abs_lt] at ha hb
    refine ⟨?_, ?_, he⟩
    · intro i
      fin_cases i <;> simp [coords] <;> linarith
    · simp [mass, coords]
      ring

/-- A vertical displacement larger than both horizontal displacements
would move all four signed terms in the same direction. -/
theorem Graph.dist_le (hp : Graph a b c) (hq : Graph x y d) :
    dist c d ≤ dist (a, b) (x, y) := by
  have aux {a b c x y d : ℝ} (hp : Graph a b c) (hq : Graph x y d) :
      d - c ≤ dist (a, b) (x, y) := by
    by_contra! lt
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt] at lt
    have h0 := Real.rpow_lt_rpow_of_neg (OnSurface.pos hp 0)
      (y := coords x y d 0) (by simp [coords]; linarith) (by norm_num : (-3 / 2 : ℝ) < 0)
    have h1 := Real.rpow_lt_rpow_of_neg (OnSurface.pos hp 1)
      (y := coords x y d 1) (by simp [coords]; linarith) (by norm_num : (-3 / 2 : ℝ) < 0)
    have h2 := Real.rpow_lt_rpow_of_neg (OnSurface.pos hq 2)
      (y := coords a b c 2) (by simp [coords]; linarith) (by norm_num : (-3 / 2 : ℝ) < 0)
    have h3 := Real.rpow_lt_rpow_of_neg (OnSurface.pos hq 3)
      (y := coords a b c 3) (by simp [coords]; linarith) (by norm_num : (-3 / 2 : ℝ) < 0)
    have ep := OnSurface.balance hp
    have eq := OnSurface.balance hq
    unfold J at ep eq
    linarith
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [aux hp hq], (aux hq hp).trans_eq (dist_comm _ _)⟩

theorem Graph.unique (hc : Graph a b c) (hd : Graph a b d) : c = d := by
  simpa using hc.dist_le hd

theorem center_coords : coords 0 0 (1 / 2) = fun _ => 1 / 4 := by
  ext i
  fin_cases i <;> norm_num [coords]

theorem center : Graph 0 0 (1 / 2) := by
  rw [graph_iff]
  rw [center_coords]
  exact ⟨by norm_num, by norm_num, by unfold J; ring⟩

open Classical in
/-- Only values on the open diamond describe the graph. -/
def height (a b : ℝ) : ℝ :=
  if h : ∃ c, Graph a b c then h.choose else 0

theorem Graph.height_eq (h : Graph a b c) : height a b = c := by
  have he : ∃ c, Graph a b c := ⟨_, h⟩
  rw [height, dif_pos he]
  exact he.choose_spec.unique h

def slice (a b x y : ℝ) (t : ℝ) : ℝ := height (a + t * x) (b + t * y)

def total (z : Quad) : ℝ := u (z 0) + u (z 1) + u (z 2) + u (z 3)

theorem total_pos (hz : ∀ i, 0 < z i) : 0 < total z :=
  add_pos (add_pos (add_pos (u_pos (hz 0)) (u_pos (hz 1))) (u_pos (hz 2))) (u_pos (hz 3))

theorem first_lift (z : Quad) (x y s : ℝ) :
    first z (lift x y s) = 3 / 4 * ((u (z 1) - u (z 0)) * x +
      (u (z 2) - u (z 3)) * y - total z * s) := by
  simp [first, total, lift]
  ring

theorem vertical (h : Graph a b c) :
    HasDerivAt (fun k => J (coords a b k)) (-3 / 4 * total (coords a b c)) c := by
  have hd := (line_derivatives (OnSurface.pos h) (lift 0 0 1)).1
  have ht : HasDerivAt (fun t => t - c) 1 c := (hasDerivAt_id' c).sub_const c
  have he : (fun t => J (coords a b t)) =
      (fun t : ℝ => J (coords a b c + t • lift 0 0 1)) ∘ (fun t => t - c) := by
    ext t
    simp only [Function.comp_apply]
    congr 1
    ext i
    fin_cases i <;> simp [coords, lift] <;> ring
  rw [he]
  have hd' : HasDerivAt (fun t : ℝ => J (coords a b c + t • lift 0 0 1))
      (-3 / 4 * total (coords a b c)) ((fun t => t - c) c) := by
    rw [first_lift] at hd
    convert! hd using 1 <;> ring
  simpa only [mul_one] using hd'.comp (h := fun t => t - c) c ht

/-- The implicit branch agrees with the chosen height by strict vertical monotonicity. -/
theorem Graph.smooth (h : Graph a b c) (x y : ℝ) :
    ContDiffAt ℝ 2 (slice a b x y) 0 ∧
      ∀ᶠ t in 𝓝 0, Graph (a + t * x) (b + t * y) (slice a b x y t) := by
  let Z := fun p : ℝ × ℝ => coords (a + p.1 * x) (b + p.1 * y) p.2
  let F := fun p => J (Z p)
  have hZ (i) : ContDiffAt ℝ 2 (fun p => Z p i) (0, c) := by
    fin_cases i <;> simp [Z, coords] <;> fun_prop
  have hp (i) : 0 < Z (0, c) i := by simpa [Z] using OnSurface.pos h i
  have hf : ContDiffAt ℝ 2 F (0, c) := by
    have hh (i) := (hZ i).rpow_const_of_ne (p := -3 / 2) (hp i).ne'
    exact (((hh 0).add (hh 1)).sub (hh 2)).sub (hh 3)
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hinv : (fderiv ℝ F (0, c) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    have hi := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) c).prodMk (hasFDerivAt_id c)
    have he : fderiv ℝ (fun t => J (coords a b t)) c =
        fderiv ℝ F (0, c) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ := by
      have hcomp := ((hf.differentiableAt hn).hasFDerivAt.comp c hi).fderiv
      simp only [Function.comp_def, F, Z, zero_mul, add_zero] at hcomp
      exact hcomp
    rw [← he, (vertical h).hasFDerivAt.fderiv]
    have hne : -3 / 4 * total (coords a b c) ≠ 0 :=
      mul_ne_zero (by norm_num) (total_pos (OnSurface.pos h)).ne'
    have hu := ContinuousLinearMap.isUnit_iff_bijective.mpr
      (show Function.Bijective (ContinuousLinearMap.toSpanSingleton ℝ
        (-3 / 4 * total (coords a b c))) from
        ⟨fun _ _ heq => mul_right_cancel₀ hne heq,
          fun w => ⟨_, div_mul_cancel₀ w hne⟩⟩)
    exact ⟨ContinuousLinearEquiv.ofUnit hu.unit, hu.unit_spec⟩
  let g := hf.implicitFunction hn hinv
  have hg : g 0 = c := hf.implicitFunction_apply_self hn hinv
  have hc : ContDiffAt ℝ 2 g 0 := hf.contDiffAt_implicitFunction hn hinv
  have ht : Tendsto (fun t => (t, g t)) (𝓝 0) (𝓝 (0, c)) := by
    rw [← hg]
    exact continuousAt_id.prodMk_nhds hc.continuousAt
  have hg' : ∀ᶠ t in 𝓝 (0 : ℝ), Graph (a + t * x) (b + t * y) (g t) := by
    have hpos : ∀ᶠ p in 𝓝 (0, c), ∀ i, 0 < Z p i :=
      eventually_all.mpr fun i => (hZ i).continuousAt.eventually (lt_mem_nhds (hp i))
    filter_upwards [ht.eventually hpos, hf.eventually_apply_implicitFunction hn hinv]
      with t hzt het
    refine ⟨hzt, ?_, het.trans ?_⟩
    · simp [mass, coords]
      ring
    · simpa [F, Z] using OnSurface.balance h
  have he : slice a b x y =ᶠ[𝓝 0] g := hg'.mono fun _ hg => hg.height_eq
  refine ⟨hc.congr_of_eventuallyEq he, ?_⟩
  filter_upwards [he, hg'] with t he' ht'
  rwa [he']

def slope (z : Quad) (x y : ℝ) : ℝ :=
  ((u (z 1) - u (z 0)) * x + (u (z 2) - u (z 3)) * y) / total z

theorem slope_eq (hz : ∀ i, 0 < z i) (h : first z (lift x y s) = 0) :
    slope z x y = s := by
  rw [first_lift] at h
  rw [slope, div_eq_iff (total_pos hz).ne']
  linarith

def curvature (a b x y : ℝ) : ℝ := deriv (deriv (slice a b x y)) 0

theorem Graph.derivatives (h : Graph a b c) (x y : ℝ) :
    deriv (slice a b x y) 0 = slope (coords a b c) x y ∧
    curvature a b x y =
      second (coords a b c) (lift x y (slope (coords a b c) x y)) /
        (3 / 4 * total (coords a b c)) := by
  obtain ⟨hs, he⟩ := h.smooth x y
  let f := slice a b x y
  have hf : Jet f c (deriv f 0) (curvature a b x y) := by
    refine ⟨by simp [f, slice, h.height_eq], deriv f, ?_, rfl, ?_⟩
    · filter_upwards [hs.eventually (by norm_num)] with t ht
      exact (ht.differentiableAt (by norm_num)).hasDerivAt
    · exact ((hs.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  let γ := fun t => coords (a + t * x) (b + t * y) (f t)
  have h1 : Jet (fun _ => 1) 1 0 0 := by simpa using Jet.affine 1 0
  have hj : ∀ i, Jet (fun t => γ t i) (coords a b c i) (lift x y (deriv f 0) i)
      (lift 0 0 (curvature a b x y) i) := by
    intro i
    fin_cases i
    · exact (hf.add (Jet.affine a x)).half
    · exact (hf.sub (Jet.affine a x)).half
    · simpa [γ, coords, lift] using ((h1.sub hf).add (Jet.affine b y)).half
    · simpa [γ, coords, lift] using ((h1.sub hf).sub (Jet.affine b y)).half
  have hz := OnSurface.pos h
  obtain ⟨hd, hd'⟩ := (curve_jet (γ := γ) (v := lift x y (deriv f 0))
    (r := lift 0 0 (curvature a b x y)) hz hj).derivatives
  have hzero : (fun t => J (γ t)) =ᶠ[𝓝 0] fun _ => 0 :=
    he.mono fun _ ht => OnSurface.balance ht
  have heq := hd.deriv.symm.trans (hzero.deriv_eq.trans (deriv_const _ _))
  have heq' : _ = (0 : ℝ) := hd'.deriv.symm.trans (hzero.deriv.deriv_eq.trans (by simp))
  have hslope := (slope_eq hz heq).symm
  refine ⟨hslope, ?_⟩
  rw [hslope, first_lift] at heq'
  rw [eq_div_iff (mul_pos (by norm_num) (total_pos hz)).ne']
  linarith

/-- Each simplex tangent vector is the lift of its two affine coordinates. -/
theorem tangent_lift {v : Quad} (hz : ∀ i, 0 < z i) (hv : Tangent z v) :
    ∃ x y, lift x y (slope z x y) = v := by
  let x := v 0 - v 1
  let y := v 2 - v 3
  have ht : lift x y (v 0 + v 1) = v := by
    have hm := hv.1
    unfold mass at hm
    ext i
    fin_cases i <;> simp [lift, x, y] <;> linarith
  exact ⟨x, y, by rw [slope_eq hz (show first z (lift x y (v 0 + v 1)) = 0 by
    rw [ht]; exact hv.2), ht]⟩

theorem Graph.saddle (h : Graph a b c) :
    (∃ x y, 0 < curvature a b x y) ∧ (∃ x y, curvature a b x y < 0) := by
  have hz := OnSurface.pos h
  have hp : 0 < 3 / 4 * total (coords a b c) := mul_pos (by norm_num) (total_pos hz)
  obtain ⟨⟨v, hv, hpos⟩, ⟨r, hr, hneg⟩⟩ := OnSurface.saddle h
  obtain ⟨x, y, rfl⟩ := tangent_lift hz hv
  obtain ⟨s, t, rfl⟩ := tangent_lift hz hr
  refine ⟨⟨x, y, ?_⟩, ⟨s, t, ?_⟩⟩
  · rw [(h.derivatives x y).2]
    exact div_pos hpos hp
  · rw [(h.derivatives s t).2]
    exact div_neg_of_neg_of_pos hneg hp

private theorem lower_sign (a b t : ℝ) (ht : 0 < t)
    (he : |a| + |b| + 12 * t = 1) : 0 < J (coords a b (|a| + 2 * t)) := by
  let z := coords a b (|a| + 2 * t)
  have h2 : 4 * t < z 2 := by
    simp [z, coords]
    linarith [neg_le_abs b]
  have h3 : 4 * t < z 3 := by
    simp [z, coords]
    linarith [le_abs_self b]
  have hsmall {u : ℝ} (hu : 4 * t < u) : u ^ (-3 / 2 : ℝ) < 1 / 4 * t ^ (-3 / 2 : ℝ) := by
    apply lt_of_lt_of_le (Real.rpow_lt_rpow_of_neg (by positivity) hu (by norm_num))
    rw [Real.mul_rpow (by norm_num) ht.le]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos ht _).le
    calc
      _ ≤ (4 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := by norm_num
  have hpair : t ^ (-3 / 2 : ℝ) ≤ z 0 ^ (-3 / 2 : ℝ) + z 1 ^ (-3 / 2 : ℝ) := by
    rcases le_total 0 a with ha | ha
    · have hz : z 1 = t := by simp [z, coords, abs_of_nonneg ha]
      rw [hz]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (by
        simp [z, coords, abs_of_nonneg ha]; linarith) _)
    · have hz : z 0 = t := by simp [z, coords, abs_of_nonpos ha]
      rw [hz]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (by
        simp [z, coords, abs_of_nonpos ha]; linarith) _)
  change 0 < J z
  unfold J
  linarith [hsmall h2, hsmall h3, Real.rpow_pos_of_pos ht (-3 / 2 : ℝ)]

/-- A bracket strictly inside the allowed vertical interval avoids singular endpoints. -/
theorem graph_height (hd : |a| + |b| < 1) : Graph a b (height a b) := by
  let t := (1 - |a| - |b|) / 12
  have ht : 0 < t := by unfold t; linarith
  have he : |a| + |b| + 12 * t = 1 := by unfold t; ring
  let L := |a| + 2 * t
  let R := 1 - (|b| + 2 * t)
  have hl : 0 < J (coords a b L) := lower_sign a b t ht he
  have hr : J (coords a b R) < 0 := by
    have h := lower_sign b a t ht (by linarith)
    simp [R, J, coords] at h ⊢
    linarith
  have hi {k} (hk : k ∈ Set.Icc L R) : |a| < k ∧ |b| < 1 - k := by
    simp only [Set.mem_Icc, L, R] at hk
    constructor <;> linarith
  have hc : ContinuousOn (fun k => J (coords a b k)) (Set.Icc L R) := by
    intro k hk
    obtain ⟨ha, hb⟩ := hi hk
    rw [abs_lt] at ha hb
    have hcoord (i : Fin 4) : ContinuousAt (fun k => coords a b k i ^ (-3 / 2 : ℝ)) k := by
      have hp : 0 < coords a b k i := by fin_cases i <;> simp [coords] <;> linarith
      have hc : ContinuousAt (fun k => coords a b k i) k := by
        fin_cases i <;> simp [coords] <;> fun_prop
      exact hc.rpow_const (Or.inl hp.ne')
    exact ((((hcoord 0).add (hcoord 1)).sub (hcoord 2)).sub (hcoord 3)).continuousWithinAt
  have hLR : L ≤ R := by unfold L R; linarith
  obtain ⟨k, hk, heq⟩ := intermediate_value_Icc' hLR hc ⟨hr.le, hl.le⟩
  have h : Graph a b k := graph_iff.mpr ⟨(hi hk).1, (hi hk).2, heq⟩
  rw [h.height_eq]
  exact h

theorem saddle (hd : |a| + |b| < 1) :
    (∃ x y, 0 < curvature a b x y) ∧ (∃ x y, curvature a b x y < 0) :=
  (graph_height hd).saddle

def diamond : Set (ℝ × ℝ) := {p | |p.1| + |p.2| < 1}

def restrict (Q : (ℝ × ℝ) × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := Q (p, height p.1 p.2)

theorem height_lipschitz : LipschitzOnWith 1 (fun p => height p.1 p.2) diamond :=
  LipschitzOnWith.mk_one fun _ hp _ hq => (graph_height hp).dist_le (graph_height hq)

theorem restrict_continuous {Q : (ℝ × ℝ) × ℝ → ℝ} (hQ : Continuous Q) :
    ContinuousOn (restrict Q) diamond :=
  hQ.comp_continuousOn (continuousOn_id.prodMk height_lipschitz.continuousOn)

end
end Max.Hypotheses.Electrostatics.Balanced
