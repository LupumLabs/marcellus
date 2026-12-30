import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Chord
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Rigid
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # The triangle of three like charges: lit sites

Three sites s of space, not on one line. Write u(x) for the vector of the
inverse distances of the point of a parameter x from the sites. A vector
O is a centre (`Triangle.Centre`) when the charges of each parameter of
the closure of the region pair with O to less than 1, and distinct
parameters of the closure give distinct rays from O through their
vectors u. The origin is a centre (`Triangle.centre_zero`). The sites
are lit from O (`Triangle.LitFrom`) when, for x on the frontier of the
region, y in the region and 0 < t < 1, the vector
(1 − t) (u(x) − O) + t (u(y) − O) is a positive multiple of u(z) − O for
some z in the region. They are lit (`Triangle.Lit`) when they are lit
from the origin (`Triangle.lit_iff`).

Sites lit from a centre satisfy the inequality on the frontier
(`Triangle.edge_of_lit_from`, `Triangle.edge_of_lit`). The parameters z,
one for each t, with x and y at the ends, form a chord of
`Triangle.centred`, whose hypothesis on O the centre gives. The chord is
continuous: on the compact closure of the region u(z) − O is not zero,
since the charges of z pair with u(z) to 1, and its direction is
continuous and injective in z, so it determines the parameter
continuously, and along the chord it is the direction of an affine
function of t.

The cone from O over the region, the positive multiples of u(z) − O for
z in the region, is open when the charges of each z in the region pair
with O to less than 1 (`Triangle.coneFrom_open`, `Triangle.cone_open`),
by the inverse function theorem for (z, k) ↦ k (u(z) − O). Its
derivative is injective: if c (u(z) − O) + k ∂u(z)[α] vanishes, pairing
with the charges of z, whose point is an equilibrium of them, gives c
times 1 minus their pairing with O, so c = 0; then the direction of α is
orthogonal to the vectors from the sites to the point, so α = 0.

The sites are lit from a centre O when the cone from O over the region
is convex (`Triangle.lit_from_of_convex`, `Triangle.lit_of_convex`):
u(x) − O is in the closure of the cone and u(y) − O in the cone, which
is open. So the inequality on the frontier holds for sites whose cone
from a centre over the region is convex (`Triangle.edge_of_convex_from`,
`Triangle.edge_of_convex`).

The library proves `Lit`, `LitFrom` and convexity of a cone for no
triangle.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Triangle

open Electrostatics Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space} {O : Fin 3 → ℝ}

/-- The sites are lit when, for x on the frontier of the region, y in the region and
0 < t < 1, the vector (1 - t) a + t b, with a and b the inverse distances of the points of x
and y from the sites, is a positive multiple of the inverse distances of the point of some
parameter in the region. -/
def Lit (s : Fin 3 → Space) : Prop :=
  ∀ x ∈ frontier (region s), ∀ y ∈ region s, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
    ∃ z ∈ region s, ∃ k : ℝ, 0 < k ∧ ∀ i, (dist (point s z) (s i))⁻¹ =
      k * ((1 - t) * (dist (point s x) (s i))⁻¹ + t * (dist (point s y) (s i))⁻¹)

/-- The sites are lit from O when, for x on the frontier of the region, y in the region and
0 < t < 1, the vector (1 - t) (a - O) + t (b - O), with a and b the inverse distances of the
points of x and y from the sites, is a positive multiple of the inverse distances, minus O,
of the point of some parameter in the region. -/
def LitFrom (s : Fin 3 → Space) (O : Fin 3 → ℝ) : Prop :=
  ∀ x ∈ frontier (region s), ∀ y ∈ region s, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
    ∃ z ∈ region s, ∃ k : ℝ, 0 < k ∧ ∀ i, (dist (point s z) (s i))⁻¹ - O i =
      k * ((1 - t) * ((dist (point s x) (s i))⁻¹ - O i) +
        t * ((dist (point s y) (s i))⁻¹ - O i))

/-- O is a centre for the sites when the charges of each parameter of the closure of the
region pair with O to less than 1, and two parameters of the closure whose inverse
distances minus O are positive multiples of each other are equal. -/
structure Centre (s : Fin 3 → Space) (O : Fin 3 → ℝ) : Prop where
  /-- The charges of each parameter of the closure of the region pair with O to less
  than 1. -/
  below : ∀ z ∈ closure (region s), ∑ i, charge s z i * O i < 1
  /-- Two parameters of the closure whose inverse distances minus O are positive multiples
  of each other are equal. -/
  apart : ∀ x ∈ closure (region s), ∀ y ∈ closure (region s), ∀ k : ℝ, 0 < k →
    (∀ i, (dist (point s y) (s i))⁻¹ - O i = k * ((dist (point s x) (s i))⁻¹ - O i)) → x = y

/-- The point of a parameter in the closure of the region is not a site. -/
private theorem off (line : ¬Collinear ℝ (Set.range s)) {x : ℝ × ℝ}
    (hx : x ∈ closure (region s)) (i : Fin 3) : point s x ≠ s i := by
  intro h
  obtain ⟨c,hc,zero⟩ : ∃ c : ℝ × ℝ, point s c = s i ∧
      ∀ j, weights c j * dist (s i) (s j) ^ 2 = 0 := by
    fin_cases i
    · exact ⟨(0,0),by simp [point,weights,Fin.sum_univ_three],
        fun j => by fin_cases j <;> simp [weights]⟩
    · exact ⟨(1,0),by simp [point,weights,Fin.sum_univ_three],
        fun j => by fin_cases j <;> simp [weights]⟩
    · exact ⟨(0,1),by simp [point,weights,Fin.sum_univ_three],
        fun j => by fin_cases j <;> simp [weights]⟩
  have P := power_pos line hx
  rw [power,h,point_injective line (h.trans hc.symm)] at P
  simp only [zero,Finset.sum_const_zero,lt_self_iff_false] at P

/-- For sites not on one line the origin is a centre. -/
theorem centre_zero (line : ¬Collinear ℝ (Set.range s)) : Centre s 0 where
  below _ _ := by simp
  apart x hx y hy k _ h := by
    have p (i : Fin 3) : dist (point s y) (s i) = k⁻¹ * dist (point s x) (s i) := by
      have e := h i
      simp only [Pi.zero_apply,sub_zero] at e
      rw [← inv_inv (dist (point s y) (s i)),e,mul_inv,inv_inv]
    exact point_injective line (Frontier.eq_of_proportional (weights_sum x) rfl
      (power_pos line hx) (weights_sum y) rfl (power_pos line hy) p).symm

/-- Sites are lit exactly when they are lit from the origin. -/
theorem lit_iff : Lit s ↔ LitFrom s 0 := by
  simp only [Lit,LitFrom,Pi.zero_apply,sub_zero]

/-- At a parameter of the closure of the region the inverse distances of the point from the
sites differ from a centre: the sum of the absolute values of the differences is
positive. -/
private theorem gap (line : ¬Collinear ℝ (Set.range s)) (centre : Centre s O) {x : ℝ × ℝ}
    (hx : x ∈ closure (region s)) : 0 < ∑ i, |(dist (point s x) (s i))⁻¹ - O i| := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => abs_nonneg _) fun h => ?_
  have z := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _).mp h.symm
  have p := unit (power_pos line hx).ne'
  rw [Lone.Dual.Chord.pairing] at p
  refine (centre.below x hx).ne ?_
  rw [← p]
  exact Finset.sum_congr rfl fun i _ => by
    rw [sub_eq_zero.mp (abs_eq_zero.mp (z i (Finset.mem_univ i)))]

/-- Sites not on one line that are lit from a centre satisfy the inequality on the
frontier. -/
theorem edge_of_lit_from (line : ¬Collinear ℝ (Set.range s)) (centre : Centre s O)
    (lit : LitFrom s O) : Edge s := by
  intro x hx y hy
  obtain ⟨v,hv,c,level⟩ := three_level s
  have cx := frontier_subset_closure hx
  choose! z hz k hk hzk using lit x hx y hy
  obtain ⟨a,ha⟩ : ∃ a : Fin 3 → ℝ, ∀ i, a i = (dist (point s x) (s i))⁻¹ - O i :=
    ⟨_,fun _ => rfl⟩
  obtain ⟨b,hb⟩ : ∃ b : Fin 3 → ℝ, ∀ i, b i = (dist (point s y) (s i))⁻¹ - O i :=
    ⟨_,fun _ => rfl⟩
  obtain ⟨γ,hγ⟩ : ∃ γ : ℝ → ℝ × ℝ, ∀ t, γ t = if t ≤ 0 then x else if 1 ≤ t then y else z t :=
    ⟨_,fun _ => rfl⟩
  have g0 : γ 0 = x := by rw [hγ,if_pos le_rfl]
  have g1 : γ 1 = y := by rw [hγ,if_neg (not_le.mpr one_pos),if_pos le_rfl]
  have gz : ∀ t ∈ Ioo (0 : ℝ) 1, γ t = z t := fun t ht => by
    rw [hγ,if_neg (not_le.mpr ht.1),if_neg (not_le.mpr ht.2)]
  have inside : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ region s := fun t ht => by
    rw [gz t ht]
    exact hz t ht
  have mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closure (region s) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · rw [g0]
      exact cx
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · rw [g1]
      exact subset_closure hy
    exact subset_closure (inside t ⟨h0,h1⟩)
  have prop : ∀ t ∈ Icc (0 : ℝ) 1, ∃ m : ℝ, 0 < m ∧ ∀ i,
      (dist (point s (γ t)) (s i))⁻¹ - O i = m * (a i + t * (b i - a i)) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact ⟨1,one_pos,fun i => by rw [g0,← ha]; ring⟩
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · exact ⟨1,one_pos,fun i => by rw [g1,← hb]; ring⟩
    refine ⟨k t,hk t ⟨h0,h1⟩,fun i => ?_⟩
    rw [gz t ⟨h0,h1⟩,hzk t ⟨h0,h1⟩ i,← ha,← hb]
    ring
  have scaled (t m : ℝ) (hm : 0 < m)
      (e : ∀ i, (dist (point s (γ t)) (s i))⁻¹ - O i = m * (a i + t * (b i - a i))) :
      ∑ i, |(dist (point s (γ t)) (s i))⁻¹ - O i| = m * ∑ i, |a i + t * (b i - a i)| := by
    simp only [e,abs_mul,abs_of_pos hm,← Finset.mul_sum]
  have L : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ∑ i, |a i + t * (b i - a i)| := fun t ht => by
    obtain ⟨m,hm,e⟩ := prop t ht
    have g := gap line centre (mem t ht)
    rw [scaled t m hm e] at g
    exact pos_of_mul_pos_right g hm.le
  have u (i : Fin 3) :
      Continuous fun w : closure (region s) => (dist (point s w) (s i))⁻¹ - O i :=
    (((cont_dist i).comp continuous_subtype_val).inv₀ fun w =>
      dist_ne_zero.mpr (off line w.2 i)).sub continuous_const
  have path : ContinuousOn γ (Icc 0 1) := by
    have := isCompact_iff_compactSpace.mp (region_compact line)
    have emb : Topology.IsClosedEmbedding fun (w : closure (region s)) (i : Fin 3) =>
        ((dist (point s w) (s i))⁻¹ - O i) / ∑ j, |(dist (point s w) (s j))⁻¹ - O j| := by
      refine Continuous.isClosedEmbedding (continuous_pi fun i => (u i).div
        (continuous_finsetSum _ fun j _ => (u j).abs) fun w => (gap line centre w.2).ne') ?_
      rintro ⟨w,hw⟩ ⟨w',hw'⟩ h
      have n := gap line centre hw
      have n' := gap line centre hw'
      refine Subtype.ext (centre.apart w hw w' hw' _ (div_pos n' n) fun i => ?_)
      have e := congrFun h i
      dsimp only at e
      rw [div_eq_div_iff n.ne' n'.ne'] at e
      rw [div_mul_eq_mul_div,eq_div_iff n.ne']
      linarith
    have g : Continuous fun t : Icc (0 : ℝ) 1 => (⟨γ t,mem t t.2⟩ : closure (region s)) := by
      rw [emb.isInducing.continuous_iff]
      have e : ∀ t : Icc (0 : ℝ) 1,
          (fun i => ((dist (point s (γ t)) (s i))⁻¹ - O i) /
            ∑ j, |(dist (point s (γ t)) (s j))⁻¹ - O j|) =
          fun i => (a i + t * (b i - a i)) / ∑ j, |a j + t * (b j - a j)| := fun t => by
        obtain ⟨m,hm,e⟩ := prop t t.2
        funext i
        rw [scaled t m hm e,e,mul_div_mul_left _ _ hm.ne']
      refine (continuous_congr e).mpr ?_
      have f (i : Fin 3) : Continuous fun t : Icc (0 : ℝ) 1 => a i + t * (b i - a i) :=
        continuous_const.add (continuous_subtype_val.mul continuous_const)
      exact continuous_pi fun i => (f i).div (continuous_finsetSum _ fun j _ => (f j).abs)
        fun t => (L t t.2).ne'
    rw [continuousOn_iff_continuous_restrict]
    exact continuous_subtype_val.comp g
  obtain ⟨σ,hσ⟩ : ∃ σ : ℝ → ℝ, ∀ t, σ t = (∑ i, |(dist (point s (γ t)) (s i))⁻¹ - O i|) /
      ∑ i, |a i + t * (b i - a i)| := ⟨_,fun _ => rfl⟩
  have scale : ContinuousOn σ (Icc 0 1) := by
    refine (continuousOn_congr fun t _ => hσ t).mpr ?_
    have d (i : Fin 3) :
        ContinuousOn (fun t => (dist (point s (γ t)) (s i))⁻¹ - O i) (Icc 0 1) :=
      (((cont_dist i).comp_continuousOn path).inv₀ fun t ht =>
        dist_ne_zero.mpr (off line (mem t ht) i)).sub continuousOn_const
    exact (continuousOn_finsetSum _ fun i _ => (d i).abs).div
      (continuousOn_finsetSum _ fun i _ =>
        (continuousOn_const.add (continuousOn_id.mul continuousOn_const)).abs)
      fun t ht => (L t ht).ne'
  have pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < σ t := fun t ht => by
    rw [hσ]
    exact div_pos (gap line centre (mem t ht)) (L t ht)
  have chart : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (dist (point s (γ t)) (s i))⁻¹ =
      O i + σ t * (a i + t * (b i - a i)) := by
    intro t ht i
    obtain ⟨m,hm,e⟩ := prop t ht
    rw [hσ,scaled t m hm e,mul_div_assoc,div_self (L t ht).ne',mul_one,← e i]
    ring
  have h := centred (B := fun i => b i - a i) hv level line path inside scale pos
    (fun t ht => centre.below _ (mem t (Ioo_subset_Icc_self ht))) chart
  rwa [g0,g1] at h

/-- For lit sites not on one line the inequality on the frontier holds. -/
theorem edge_of_lit (line : ¬Collinear ℝ (Set.range s)) (lit : Lit s) : Edge s :=
  edge_of_lit_from line (centre_zero line) (lit_iff.mp lit)

/-- The cone over the region: the positive multiples of the vectors of inverse distances of
the points of the region from the sites. -/
def cone (s : Fin 3 → Space) : Set (Fin 3 → ℝ) :=
  {w | ∃ z ∈ region s, ∃ k : ℝ, 0 < k ∧ ∀ i, w i = k * (dist (point s z) (s i))⁻¹}

/-- The cone from O over the region: the positive multiples of the vectors of inverse
distances, minus O, of the points of the region from the sites. -/
def coneFrom (s : Fin 3 → Space) (O : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {w | ∃ z ∈ region s, ∃ k : ℝ, 0 < k ∧ ∀ i, w i = k * ((dist (point s z) (s i))⁻¹ - O i)}

/-- The cone over the region is the cone from the origin. -/
theorem cone_eq : cone s = coneFrom s 0 := by
  simp only [cone,coneFrom,Pi.zero_apply,sub_zero]

/-- The point is the first site plus the direction. -/
private theorem point_eq (w : ℝ × ℝ) : point s w = s 0 + dir s w := by
  simp only [point,dir,weights,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,sub_smul,smul_sub,one_smul]
  abel

/-- The point moves along the direction. -/
private theorem point_add (z α : ℝ × ℝ) (t : ℝ) :
    point s (z + t • α) = point s z + t • dir s α := by
  rw [point_eq,point_eq]
  simp only [dir,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,add_smul,
    mul_smul,smul_add]
  abel

/-- A multiple of the inverse distances, minus O, of the point from the sites, as a function
of the parameter and the multiple. -/
private def lift (s : Fin 3 → Space) (O : Fin 3 → ℝ) (q : (ℝ × ℝ) × ℝ) : Fin 3 → ℝ :=
  fun i => q.2 * ((dist (point s q.1) (s i))⁻¹ - O i)

/-- Where the point is not a site the lift is continuously differentiable. -/
private theorem smooth {q : (ℝ × ℝ) × ℝ} (hq : ∀ i, point s q.1 ≠ s i) :
    ContDiffAt ℝ 1 (lift s O) q := by
  have hp : ContDiff ℝ 1 (point s) := by
    rw [show point s = fun w => s 0 + dir s w from funext point_eq]
    unfold dir
    fun_prop
  refine contDiffAt_pi.mpr fun i => ?_
  show ContDiffAt ℝ 1 (fun q : (ℝ × ℝ) × ℝ => q.2 * ((dist (point s q.1) (s i))⁻¹ - O i)) q
  exact contDiffAt_snd.mul ((((hp.comp contDiff_fst).contDiffAt.dist ℝ contDiffAt_const
    (hq i)).inv (dist_ne_zero.mpr (hq i))).sub contDiffAt_const)

/-- At a parameter of the region whose charges pair with O to less than 1, and a positive
multiple, the derivative of the lift is injective. -/
private theorem inj (line : ¬Collinear ℝ (Set.range s)) {z : ℝ × ℝ} (hz : z ∈ region s)
    {k : ℝ} (hk : 0 < k) (below : ∑ i, charge s z i * O i < 1) :
    Function.Injective (fderiv ℝ (lift s O) (z,k)) := by
  have az := away line hz.1
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨α,c⟩ h0
  have D := ((smooth (O := O) (q := (z,k)) az).differentiableAt one_ne_zero).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => (z,k) + t • (α,c)) (α,c) 0 := by
    simpa using ((hasDerivAt_id' (x := (0 : ℝ))).smul_const (α,c)).const_add (z,k)
  have h := D.comp_hasDerivAt_of_eq 0 hl (by simp)
  rw [h0] at h
  have key (i : Fin 3) : c * (dist (point s z) (s i) ^ 2 - O i * dist (point s z) (s i) ^ 3) =
      k * ⟪point s z - s i, dir s α⟫ := by
    have r := dist_pos.mpr (az i)
    have n0 : ‖point s z - s i + (0 : ℝ) • dir s α‖ ^ 2 ≠ 0 := by
      rw [zero_smul,add_zero,← dist_eq_norm]
      positivity
    have s0 : √(‖point s z - s i + (0 : ℝ) • dir s α‖ ^ 2) ≠ 0 := by
      rw [zero_smul,add_zero,Real.sqrt_sq (norm_nonneg _),← dist_eq_norm]
      exact r.ne'
    have ex := ((hasDerivAt_mul_const c).const_add k).mul
      ((((((hasDerivAt_id' (x := (0 : ℝ))).smul_const (dir s α)).const_add
        (point s z - s i)).norm_sq.sqrt n0).inv s0).sub_const (O i))
    have e := (hasDerivAt_pi.mp h i).unique (ex.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_))
    · simp only [zero_smul,add_zero,one_smul,zero_mul,Real.sqrt_sq_eq_abs,abs_norm,Pi.inv_apply,
        Pi.zero_apply,← dist_eq_norm,abs_dist] at e
      field_simp at e
      linear_combination -e
    · simp only [Function.comp_apply,lift,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,Pi.inv_apply,
        Pi.mul_apply,point_add,Real.sqrt_sq_eq_abs,abs_norm,dist_eq_norm,add_sub_right_comm]
  have c0 : c = 0 := by
    have hP := power_pos_of_pos line hz.1
    have w := congrArg (fun w => k * ⟪w, dir s α⟫) (point_sub s z)
    simp only [sum_inner,real_inner_smul_left,inner_zero_left,mul_zero,Finset.mul_sum] at w
    have p : c * (power s z - ∑ i, weights z i * dist (point s z) (s i) ^ 3 * O i) = 0 := by
      rw [power,← Finset.sum_sub_distrib,Finset.mul_sum,← w]
      exact Finset.sum_congr rfl fun i _ => by linear_combination weights z i * key i
    have q : ∑ i, weights z i * dist (point s z) (s i) ^ 3 * O i =
        power s z * ∑ i, charge s z i * O i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hP.ne'
      rw [charge]
      field_simp
    have e : c * (power s z * (1 - ∑ i, charge s z i * O i)) = 0 := by
      rw [← p,q]
      ring
    exact (mul_eq_zero.mp e).resolve_right (mul_pos hP (sub_pos.mpr below)).ne'
  have perp (i : Fin 3) : ⟪point s z - s i, dir s α⟫ = 0 := by
    have e := key i
    rw [c0,zero_mul] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hk.ne'
  have dd : ⟪dir s α, dir s α⟫ = 0 :=
    calc ⟪dir s α, dir s α⟫ = ⟪α.1 • ((point s z - s 0) - (point s z - s 1)) +
          α.2 • ((point s z - s 0) - (point s z - s 2)), dir s α⟫ := by
          rw [sub_sub_sub_cancel_left,sub_sub_sub_cancel_left]
          rfl
      _ = 0 := by simp only [inner_add_left,real_inner_smul_left,inner_sub_left,perp,sub_self,
          mul_zero,add_zero]
  have a0 : α = 0 :=
    point_injective line (by rw [point_eq,point_eq,inner_self_eq_zero.mp dd]; simp [dir])
  rw [a0,c0]
  rfl

/-- For sites not on one line the cone from O over the region is open when the charges of
each parameter of the region pair with O to less than 1. -/
theorem coneFrom_open (line : ¬Collinear ℝ (Set.range s))
    (below : ∀ z ∈ region s, ∑ i, charge s z i * O i < 1) : IsOpen (coneFrom s O) := by
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨z,hz,k,hk,hw⟩
  have e : w = lift s O (z,k) := funext hw
  have strict := (smooth (O := O) (q := (z,k)) (away line hz.1)).hasStrictFDerivAt one_ne_zero
  have m := strict.map_nhds_eq_of_surj (by
    rw [LinearMap.range_eq_top]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp
      (inj line hz hk (below z hz)))
  rw [e,← m]
  refine Filter.mem_of_superset (Filter.image_mem_map
    (((region_open line).prod isOpen_Ioi).mem_nhds ⟨hz,hk⟩)) ?_
  rintro _ ⟨⟨z',k'⟩,⟨hz',hk'⟩,rfl⟩
  exact ⟨z',hz',k',hk',fun i => rfl⟩

/-- For sites not on one line the cone over the region is open. -/
theorem cone_open (line : ¬Collinear ℝ (Set.range s)) : IsOpen (cone s) := by
  rw [cone_eq]
  exact coneFrom_open line fun _ _ => by simp

/-- Sites not on one line whose cone from a centre O over the region is convex are lit
from O. -/
theorem lit_from_of_convex (line : ¬Collinear ℝ (Set.range s)) (centre : Centre s O)
    (convex : Convex ℝ (coneFrom s O)) : LitFrom s O := by
  intro x hx y hy t ht
  have op := coneFrom_open line fun z hz => centre.below z (subset_closure hz)
  have cx := frontier_subset_closure hx
  have sub : (fun z i => (dist (point s z) (s i))⁻¹ - O i) '' region s ⊆ coneFrom s O := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,hz,1,one_pos,fun i => (one_mul _).symm⟩
  have ux : (fun i => (dist (point s x) (s i))⁻¹ - O i) ∈ closure (coneFrom s O) := by
    have cont : ContinuousAt (fun z i => (dist (point s z) (s i))⁻¹ - O i) x :=
      continuousAt_pi.mpr fun i => ((cont_dist i).continuousAt.inv₀
        (dist_ne_zero.mpr (off line cx i))).sub continuousAt_const
    exact closure_mono sub (cont.continuousWithinAt.mem_closure_image cx)
  have uy : (fun i => (dist (point s y) (s i))⁻¹ - O i) ∈ interior (coneFrom s O) := by
    rw [op.interior_eq]
    exact sub ⟨y,hy,rfl⟩
  have h := convex.openSegment_closure_interior_subset_interior ux uy
    ⟨1 - t,t,sub_pos.mpr ht.2,ht.1,by ring,rfl⟩
  rw [op.interior_eq] at h
  obtain ⟨z,hz,m,hm,e⟩ := h
  refine ⟨z,hz,m⁻¹,inv_pos.mpr hm,fun i => ?_⟩
  have ei := e i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at ei
  rw [ei,← mul_assoc,inv_mul_cancel₀ hm.ne',one_mul]

/-- Sites not on one line whose cone over the region is convex are lit. -/
theorem lit_of_convex (line : ¬Collinear ℝ (Set.range s)) (convex : Convex ℝ (cone s)) :
    Lit s := by
  rw [cone_eq] at convex
  exact lit_iff.mpr (lit_from_of_convex line (centre_zero line) convex)

/-- For sites not on one line whose cone from a centre O over the region is convex the
inequality on the frontier holds. -/
theorem edge_of_convex_from (line : ¬Collinear ℝ (Set.range s)) (centre : Centre s O)
    (convex : Convex ℝ (coneFrom s O)) : Edge s :=
  edge_of_lit_from line centre (lit_from_of_convex line centre convex)

/-- For sites not on one line whose cone over the region is convex the inequality on the
frontier holds. -/
theorem edge_of_convex (line : ¬Collinear ℝ (Set.range s)) (convex : Convex ℝ (cone s)) :
    Edge s :=
  edge_of_lit line (lit_of_convex line convex)

end

end Max.Hypotheses.PolyMax.Offplane.Triangle
