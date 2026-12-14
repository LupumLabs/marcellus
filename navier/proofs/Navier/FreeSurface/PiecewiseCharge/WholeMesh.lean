import Navier.FreeSurface.PiecewiseCharge.T9Coordinates
import Navier.FreeSurface.PiecewiseCharge.DirectFlux
import Navier.Semantics.FreeSurfacePrimitive
import Mathlib.Order.Interval.Set.Union
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-! Whole-mesh L2 denotation and the primitive/conformity adapter. Values at
individual mesh points do not define L2 classes; their continuous canonical
representatives are recovered by the proved integration-by-parts identity.
-/

namespace Navier.FreeSurface.PiecewiseCharge

open Polynomial Finset Set Filter MeasureTheory
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfacePolynomialDenotation
open PiecewisePolynomial

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

abbrev Pieces := Fin 9 → Polynomial ℚ

def left (e : Fin 9) : ℚ := t9.left e
def right (e : Fin 9) : ℚ := t9.right e
def width (e : Fin 9) : ℚ := t9.width e
def cell (e : Fin 9) : Set ℝ := Ioc (left e : ℝ) (right e : ℝ)
def localValue (p : Pieces) (e : Fin 9) : ℝ → ℝ := value (left e) (width e) (p e)

theorem width_pos (e : Fin 9) : 0 < width e := t9.width_positive e

theorem left_lt_right (e : Fin 9) : left e < right e := by
  have h : 0 < right e-left e := by
    simpa [right,left,width,Mesh.width] using width_pos e
  exact sub_pos.mp h

@[simp] theorem node_zero : t9.node 0 = 0 := t9.first_node
@[simp] theorem node_nine : t9.node 9 = 1 := t9.last_node

theorem right_eq (e : Fin 9) : right e = left e + width e := by
  unfold right left width Mesh.width
  ring

theorem node_mono : StrictMono t9.node := by
  intro i j hij
  dsimp [Mesh.node]
  exact div_lt_div_of_pos_right (by exact_mod_cast t9.increasing hij) (by norm_num)

theorem cell_subset_unit (e : Fin 9) : cell e ⊆ Icc (0 : ℝ) 1 := by
  have ha : (0 : ℚ) ≤ left e := by
    simpa [left,Mesh.left] using node_mono.monotone (Fin.zero_le e.castSucc)
  have hb : right e ≤ (1 : ℚ) := by
    simpa [right,Mesh.right] using node_mono.monotone (Fin.le_last e.succ)
  intro r hr
  have haR : (0 : ℝ) ≤ left e := by exact_mod_cast ha
  have hbR : (right e : ℝ) ≤ 1 := by exact_mod_cast hb
  exact ⟨haR.trans hr.1.le, hr.2.trans hbR⟩

def whole (p : Pieces) (r : ℝ) : ℝ :=
  ∑ e, (cell e).indicator (localValue p e) r

theorem local_memLp (p : Pieces) (e : Fin 9) : MemLp (localValue p e) 2 unitMeasure :=
  continuous_memLp (value_continuous _ _ _)

theorem whole_memLp (p : Pieces) : MemLp (whole p) 2 unitMeasure := by
  apply memLp_finsetSum
  intro e _
  exact (local_memLp p e).indicator measurableSet_Ioc

def denote (p : Pieces) : L2 := (whole_memLp p).toLp (whole p)

theorem denote_coe (p : Pieces) : denote p =ᵐ[unitMeasure] whole p :=
  MemLp.coeFn_toLp _

theorem inner_denote (p : Pieces) (g : L2) :
    inner ℝ (denote p) g =
      ∑ e, ∫ r in (left e : ℝ)..(right e : ℝ), localValue p e r * g r := by
  have int (e : Fin 9) : Integrable
      (fun r => (cell e).indicator (localValue p e) r * g r) unitMeasure :=
    integrable_product ((local_memLp p e).indicator measurableSet_Ioc) (Lp.memLp g)
  rw [MeasureTheory.L2.inner_def]
  have first : (∫ r, inner ℝ (denote p r) (g r) ∂unitMeasure) =
      ∫ r, ∑ e, (cell e).indicator (localValue p e) r * g r ∂unitMeasure := by
    apply integral_congr_ae
    filter_upwards [denote_coe p] with r hr
    simp only [hr, whole, RCLike.inner_apply, conj_trivial]
    rw [mul_sum]
    apply sum_congr rfl
    intro e _
    ring
  rw [first, integral_finsetSum _ (fun e _ => int e)]
  apply sum_congr rfl
  intro e _
  rw [show (fun r => (cell e).indicator (localValue p e) r * g r) =
      (cell e).indicator (fun r => localValue p e r * g r) by
        funext r; by_cases h : r ∈ cell e <;> simp [h]]
  rw [integral_indicator (show MeasurableSet (cell e) from measurableSet_Ioc)]
  have hm : unitMeasure.restrict (cell e) = volume.restrict (cell e) := by
    unfold unitMeasure
    rw [Measure.restrict_restrict (show MeasurableSet (cell e) from measurableSet_Ioc),
      inter_eq_left.mpr (cell_subset_unit e)]
  rw [hm]
  have hle : (left e : ℝ) ≤ right e := by exact_mod_cast (left_lt_right e).le
  rw [intervalIntegral.integral_of_le hle]
  rfl

def derivativePieces (p : Pieces) : Pieces :=
  fun e => C ((width e)⁻¹) * (p e).derivative

theorem derivativePieces_smul (r : ℚ) (p : Pieces) :
    derivativePieces (r • p)=r • derivativePieces p := by
  funext e
  simp only [derivativePieces,Pi.smul_apply,Polynomial.smul_eq_C_mul,
    Polynomial.derivative_C_mul]
  ring

theorem derivativePieces_zero : derivativePieces (0 : Pieces)=0 := by
  funext e
  simp [derivativePieces]

theorem local_hasDerivAt (p : Pieces) (e : Fin 9) (r : ℝ) :
    HasDerivAt (localValue p e) (localValue (derivativePieces p) e r) r := by
  simpa [localValue, derivativePieces, value, realPolynomial, div_eq_mul_inv,
    mul_comm] using value_hasDerivAt (left e) (width e) (p e) r

def Conforming (p : Pieces) : Prop :=
  ∃ y : Fin 10 → ℚ, ∀ e : Fin 9,
    (p e).eval 0 = y e.castSucc ∧ (p e).eval 1 = y e.succ

theorem primal_conforming (a : Primal) : Conforming (primalLocal a) := by
  exact ⟨primalNode a, fun e => ⟨local_left _ _ _ _, local_right _ (by omega) _ _ _⟩⟩

theorem dual_conforming (a : Dual) : Conforming (dualLocal a) := by
  exact ⟨dualNode a, fun e => ⟨local_left _ _ _ _, local_right _ (by omega) _ _ _⟩⟩

theorem telescope (f : Fin 10 → ℝ) :
    (∑ e : Fin 9, (f e.succ-f e.castSucc)) = f 9-f 0 := by
  simp only [Fin.sum_univ_succ]
  change (f 1-f 0)+((f 2-f 1)+((f 3-f 2)+((f 4-f 3)+((f 5-f 4)+
    ((f 6-f 5)+((f 7-f 6)+((f 8-f 7)+((f 9-f 8)+0)))))))) = _
  ring

theorem ae_closed_to_interval {a b : ℝ} (hab : a ≤ b) {P : ℝ → Prop}
    (h : ∀ᵐ r ∂volume.restrict (Icc a b), P r) :
    ∀ᵐ r ∂volume.restrict (uIoc a b), P r := by
  apply ae_mono _ h
  apply Measure.restrict_mono _ le_rfl
  rw [Set.uIoc_of_le hab]
  exact Ioc_subset_Icc_self

/-- Integration by parts on one arbitrary interval, with supplied a.e. jets. -/
theorem parts_interval (a b : ℝ) (hab : a ≤ b) (f df g dg : ℝ → ℝ)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hd : ∀ᵐ r ∂volume.restrict (Icc a b), HasDerivAt f (df r) r)
    (he : ∀ᵐ r ∂volume.restrict (Icc a b), HasDerivAt g (dg r) r) :
    (∫ r in a..b, df r*g r) + (∫ r in a..b, f r*dg r) = f b*g b-f a*g a := by
  have h := hf.integral_mul_deriv_eq_deriv_mul hg
  have first : (∫ r in a..b, df r*g r) = ∫ r in a..b, deriv f r*g r := by
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [ae_closed_to_interval hab hd] with r hr
    rw [hr.deriv]
  have second : (∫ r in a..b, f r*dg r) = ∫ r in a..b, f r*deriv g r := by
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [ae_closed_to_interval hab he] with r hr
    rw [hr.deriv]
  rw [first, second]
  linarith

theorem piecewise_parts (p : Pieces) (hp : Conforming p)
    (g dg : ℝ → ℝ) (hg : AbsolutelyContinuousOnInterval g 0 1)
    (he : ∀ᵐ r ∂unitMeasure, HasDerivAt g (dg r) r)
    (hg2 : MemLp g 2 unitMeasure) (hdg2 : MemLp dg 2 unitMeasure) :
    inner ℝ (denote (derivativePieces p)) (hg2.toLp g) +
      inner ℝ (denote p) (hdg2.toLp dg) =
        ((p 8).eval 1 : ℚ)*g 1-((p 0).eval 0 : ℚ)*g 0 := by
  obtain ⟨y,hy⟩ := hp
  rw [inner_denote, inner_denote, ← sum_add_distrib]
  have localParts (e : Fin 9) :
      (∫ r in (left e : ℝ)..(right e : ℝ),
        localValue (derivativePieces p) e r * (hg2.toLp g) r) +
      (∫ r in (left e : ℝ)..(right e : ℝ),
        localValue p e r * (hdg2.toLp dg) r) =
      (y e.succ : ℝ)*g (right e)-(y e.castSucc : ℝ)*g (left e) := by
    have sub : Icc (left e : ℝ) (right e : ℝ) ⊆ Icc (0 : ℝ) 1 := by
      have ha := cell_subset_unit e
      have hpos : (left e : ℝ) < right e := by exact_mod_cast left_lt_right e
      intro r hr
      have ends := ha (show (right e : ℝ) ∈ cell e from ⟨hpos,le_rfl⟩)
      have lo : (0 : ℝ) ≤ left e := by
        have hh := node_mono.monotone (Fin.zero_le e.castSucc)
        have : (0 : ℚ) ≤ left e := by simpa [left,Mesh.left] using hh
        exact_mod_cast this
      exact ⟨lo.trans hr.1, hr.2.trans ends.2⟩
    have first : (∫ r in (left e : ℝ)..(right e : ℝ),
        localValue (derivativePieces p) e r * (hg2.toLp g) r) =
        ∫ r in (left e : ℝ)..(right e : ℝ), localValue (derivativePieces p) e r*g r := by
      apply intervalIntegral.integral_congr_ae_restrict
      filter_upwards [ae_closed_to_interval (by exact_mod_cast (left_lt_right e).le)
        (ae_mono (Measure.restrict_mono sub le_rfl) hg2.coeFn_toLp)] with r hr
      rw [hr]
    have second : (∫ r in (left e : ℝ)..(right e : ℝ),
        localValue p e r * (hdg2.toLp dg) r) =
        ∫ r in (left e : ℝ)..(right e : ℝ), localValue p e r*dg r := by
      apply intervalIntegral.integral_congr_ae_restrict
      filter_upwards [ae_closed_to_interval (by exact_mod_cast (left_lt_right e).le)
        (ae_mono (Measure.restrict_mono sub le_rfl) hdg2.coeFn_toLp)] with r hr
      rw [hr]
    rw [first,second]
    have smooth : ContDiff ℝ 1 (localValue p e) := by
      unfold localValue value chart
      exact ((realPolynomial (p e)).contDiff_aeval 1).comp
        ((contDiff_id.sub contDiff_const).div_const _)
    have hparts := parts_interval (left e) (right e)
      (by exact_mod_cast (left_lt_right e).le) _ _ g dg
      smooth.contDiffOn.absolutelyContinuousOnInterval
      (hg.mono (by
        rw [Set.uIcc_of_le (by exact_mod_cast (left_lt_right e).le),
          Set.uIcc_of_le zero_le_one]
        exact sub))
      (Eventually.of_forall (local_hasDerivAt p e))
      (ae_mono (Measure.restrict_mono sub le_rfl) he)
    have hright : localValue p e (right e) = (((p e).eval 1 : ℚ) : ℝ) := by
      rw [right_eq e, Rat.cast_add]
      exact value_right _ _ _ (ne_of_gt (width_pos e))
    have hleft : localValue p e (left e) = (((p e).eval 0 : ℚ) : ℝ) := value_left _ _ _
    simpa only [hright,hleft,(hy e).1,(hy e).2] using hparts
  simp_rw [localParts]
  have ht := telescope (fun i => (y i : ℝ)*g (t9.node i))
  simpa [left,right,Mesh.left,Mesh.right,t9.first_node,t9.last_node,
    (hy 8).2,(hy 0).1] using ht

theorem toLp_self (x : L2) : (Lp.memLp x).toLp (fun r => x r) = x := by
  apply Lp.ext
  exact MemLp.coeFn_toLp _

def primitiveMem (x : L2) : MemLp (primitive x) 2 unitMeasure :=
  continuous_memLp (primitive_continuous x)

theorem primitive_toLp (x : L2) : (primitiveMem x).toLp (primitive x) = K x := by
  apply Lp.ext
  exact (MemLp.coeFn_toLp _).trans (K_coe x).symm

theorem primitive_derivative_clean (x : L2) :
    ∀ᵐ r ∂unitMeasure, HasDerivAt (primitive x) (x r) r := by
  filter_upwards [primitive_derivative x,zeroExtend_ae x] with r hd he
  simpa only [he] using hd

def tailRep (x : L2) (r : ℝ) : ℝ := trace x-primitive x r

theorem tailRep_continuous (x : L2) : Continuous (tailRep x) :=
  continuous_const.sub (primitive_continuous x)

theorem tailRep_ac (x : L2) : AbsolutelyContinuousOnInterval (tailRep x) 0 1 :=
  ((contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => trace x)).contDiffOn.absolutelyContinuousOnInterval).sub
    (primitive_ac x)

theorem tailRep_derivative (x : L2) :
    ∀ᵐ r ∂unitMeasure, HasDerivAt (tailRep x) (-x r) r := by
  filter_upwards [primitive_derivative_clean x] with r hd
  exact hd.const_sub (trace x)

theorem tailRep_toLp (x : L2) :
    (continuous_memLp (tailRep_continuous x)).toLp (tailRep x) = Kstar x := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (continuous_memLp (tailRep_continuous x)),
    Lp.coeFn_sub (trace x • one) (K x),Lp.coeFn_smul (trace x) one,
    one_coe,K_coe x] with r ht hs hm ho hk
  change _ = (trace x • one-K x) r
  rw [ht,hs]
  simp only [Pi.sub_apply,hm,Pi.smul_apply,smul_eq_mul,ho,hk,mul_one,tailRep]

/-- A conforming packet with bottom zero is the primitive of its local
derivative on the entire mesh, not only at its endpoints. -/
theorem canonical_bottom_zero (p : Pieces) (hp : Conforming p)
    (bottom : (p 0).eval 0 = 0) : K (denote (derivativePieces p)) = denote p := by
  apply ext_inner_right ℝ
  intro x
  have h := piecewise_parts p hp (tailRep x) (fun r => -x r) (tailRep_ac x)
    (tailRep_derivative x) (continuous_memLp (tailRep_continuous x)) (Lp.memLp x).neg
  have neg_toLp : ((Lp.memLp x).neg).toLp (fun r => -x r) = -x := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp _).trans (Lp.coeFn_neg x).symm
  rw [tailRep_toLp,neg_toLp,bottom] at h
  simp only [tailRep,← trace_primitive,sub_self,mul_zero,Rat.cast_zero,zero_mul,
    inner_neg_right] at h
  rw [Kstar_adjoint]
  linarith

/-- The top-zero correction is exactly minus the backward primitive of its
local derivative. Its bottom value is free. -/
theorem canonical_top_zero (p : Pieces) (hp : Conforming p)
    (top : (p 8).eval 1 = 0) : denote p = -Kstar (denote (derivativePieces p)) := by
  apply ext_inner_right ℝ
  intro x
  have h := piecewise_parts p hp (primitive x) (fun r => x r) (primitive_ac x)
    (primitive_derivative_clean x) (primitiveMem x) (Lp.memLp x)
  rw [primitive_toLp,toLp_self,top] at h
  simp only [Rat.cast_zero,zero_mul,primitive_zero,mul_zero,sub_self] at h
  rw [inner_neg_left,tail_inner]
  linarith

theorem primal_canonical (a : Primal) :
    K (denote (derivativePieces (primalLocal a))) = denote (primalLocal a) :=
  canonical_bottom_zero _ (primal_conforming a) (primal_bottom a)

theorem dual_canonical (a : Dual) :
    denote (dualLocal a) = -Kstar (denote (derivativePieces (dualLocal a))) :=
  canonical_top_zero _ (dual_conforming a) (dual_top a)

def increments (p : Pieces) (e : Fin 9) : ℚ :=
  width e*Navier.Semantics.FreeSurfacePolynomial.moment (p e)
def forwardPieces (p : Pieces) : Pieces :=
  fun e => PiecewisePolynomial.primitive (width e) (cumulative (increments p) e.val) (p e)

theorem forward_conforming (p : Pieces) : Conforming (forwardPieces p) := by
  refine ⟨fun i => cumulative (increments p) i.val,fun e => ⟨?_,?_⟩⟩
  · exact primitive_left _ _ _
  · rw [forwardPieces,primitive_right]
    change _ = cumulative (increments p) (e.val+1)
    rw [prefix_step]
    rfl

theorem derivative_forward (p : Pieces) : derivativePieces (forwardPieces p) = p := by
  funext e
  simp only [derivativePieces,forwardPieces,PiecewisePolynomial.primitive_derivative,
    ← mul_assoc,← C_mul,inv_mul_cancel₀ (ne_of_gt (width_pos e)),map_one,one_mul]

theorem K_denote (p : Pieces) : K (denote p) = denote (forwardPieces p) := by
  have h := canonical_bottom_zero (forwardPieces p) (forward_conforming p) (by
    simp [forwardPieces])
  rwa [derivative_forward] at h

theorem right_le_left {e f : Fin 9} (h : e < f) : right e ≤ left f := by
  apply node_mono.monotone
  change e.val+1 ≤ f.val
  exact Nat.succ_le_of_lt h

theorem cell_unique {e f : Fin 9} {r : ℝ} (he : r ∈ cell e) (hf : r ∈ cell f) : e=f := by
  rcases lt_trichotomy e f with h|h|h
  · have hh : (right e : ℝ) ≤ left f := by exact_mod_cast right_le_left h
    exact False.elim (not_lt_of_ge (he.2.trans hh) hf.1)
  · exact h
  · have hh : (right f : ℝ) ≤ left e := by exact_mod_cast right_le_left h
    exact False.elim (not_lt_of_ge (hf.2.trans hh) he.1)

theorem whole_on_cell (p : Pieces) (e : Fin 9) {r : ℝ} (hr : r ∈ cell e) :
    whole p r = localValue p e r := by
  unfold whole
  rw [sum_eq_single e]
  · exact indicator_of_mem hr _
  · intro f _ hne
    apply indicator_of_notMem
    intro hf
    exact hne (cell_unique hf hr)
  · simp

def productMoment (p q : Pieces) : ℚ :=
  ∑ e, width e*Navier.Semantics.FreeSurfacePolynomial.moment (p e*q e)

theorem inner_denote_denote (p q : Pieces) :
    inner ℝ (denote p) (denote q) = (productMoment p q : ℝ) := by
  rw [inner_denote]
  simp only [productMoment,Rat.cast_sum]
  apply sum_congr rfl
  intro e _
  have hle : (left e : ℝ) ≤ right e := by exact_mod_cast (left_lt_right e).le
  have heq : (∫ r in (left e : ℝ)..(right e : ℝ), localValue p e r*denote q r) =
      ∫ r in (left e : ℝ)..(right e : ℝ), localValue p e r*localValue q e r := by
    apply intervalIntegral.integral_congr_ae_restrict
    have hae : denote q =ᵐ[volume.restrict (cell e)] whole q :=
      ae_mono (Measure.restrict_mono (cell_subset_unit e) le_rfl) (denote_coe q)
    rw [Set.uIoc_of_le hle]
    filter_upwards [hae,ae_restrict_mem measurableSet_Ioc] with r hq hr
    rw [hq,whole_on_cell q e hr]
  rw [heq,right_eq e,Rat.cast_add]
  exact integral_product _ _ _ _ (ne_of_gt (width_pos e))

theorem norm_denote_sq (p : Pieces) : ‖denote p‖^2 = (productMoment p p : ℝ) := by
  rw [← real_inner_self_eq_norm_sq,inner_denote_denote]

theorem whole_add (p q : Pieces) (r : ℝ) : whole (p+q) r=whole p r+whole q r := by
  unfold whole
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hr : r ∈ cell e <;>
    simp [hr,localValue,value,realPolynomial]

theorem denote_add (p q : Pieces) : denote (p+q)=denote p+denote q := by
  apply Lp.ext
  filter_upwards [denote_coe (p+q),denote_coe p,denote_coe q,
    Lp.coeFn_add (denote p) (denote q)] with r ha hp hq hs
  rw [ha,hs]
  simp only [Pi.add_apply,hp,hq,whole_add]

theorem whole_smul (a : ℚ) (p : Pieces) (r : ℝ) : whole (a • p) r=(a : ℝ)*whole p r := by
  unfold whole
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases hr : r ∈ cell e <;>
    simp [hr,localValue,value,realPolynomial,Polynomial.map_smul]

theorem denote_smul (a : ℚ) (p : Pieces) : denote (a • p)=(a : ℝ) • denote p := by
  apply Lp.ext
  filter_upwards [denote_coe (a • p),denote_coe p,Lp.coeFn_smul (a : ℝ) (denote p)]
    with r ha hp hs
  rw [ha,hs]
  simp only [Pi.smul_apply,smul_eq_mul,hp,whole_smul]

theorem denote_neg (p : Pieces) : denote (-p) = -denote p := by
  simpa only [neg_one_smul,Rat.cast_neg,Rat.cast_one] using denote_smul (-1) p

theorem denote_sub (p q : Pieces) : denote (p-q)=denote p-denote q := by
  rw [sub_eq_add_neg,denote_add,denote_neg,sub_eq_add_neg]

theorem denote_zero : denote (0 : Pieces)=0 := by
  have h := denote_smul 0 (0 : Pieces)
  simpa using h

theorem cell_cover {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) : ∃ e : Fin 9, r ∈ cell e := by
  let node : Nat → ℝ := fun i => (t9.node ⟨min i 9,by omega⟩ : ℝ)
  have h : r ∈ Ioc (node 0) (node 9) := by simpa [node] using hr
  have union := Ioc_subset_biUnion_Ioc 9 node h
  simp only [mem_iUnion] at union
  obtain ⟨i,hi,hcell⟩ := union
  have hi9 : i < 9 := mem_range.mp hi
  refine ⟨⟨i,hi9⟩,?_⟩
  simpa [node,cell,left,right,Mesh.left,Mesh.right,min_eq_left (by omega : i ≤ 9),
    min_eq_left (by omega : i+1 ≤ 9)] using hcell

def constants (a : ℚ) : Pieces := fun _ => C a

theorem denote_constant (a : ℚ) : denote (constants a)=(a : ℝ) • one := by
  apply Lp.ext
  have nonzero : ∀ᵐ r ∂unitMeasure, r ≠ (0 : ℝ) := by
    exact ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [denote_coe (constants a),one_coe,
    Lp.coeFn_smul (a : ℝ) one,ae_restrict_mem measurableSet_Icc,nonzero]
    with r hp ho hs hr hn
  obtain ⟨e,he⟩ := cell_cover (show r ∈ Ioc (0 : ℝ) 1 from
    ⟨lt_of_le_of_ne hr.1 (Ne.symm hn),hr.2⟩)
  rw [hp,whole_on_cell _ e he,hs]
  simp [constants,localValue,value,realPolynomial,Pi.smul_apply,ho]

def tailPieces (p : Pieces) : Pieces :=
  constants (∑ e, increments p e)-forwardPieces p

theorem trace_denote (p : Pieces) : trace (denote p)=(∑ e, increments p e : ℚ) := by
  change inner ℝ one (denote p) = _
  rw [real_inner_comm]
  have h := inner_denote_denote p (constants 1)
  rw [denote_constant] at h
  simpa [productMoment,increments,constants] using h

theorem Kstar_denote (p : Pieces) : Kstar (denote p)=denote (tailPieces p) := by
  rw [tailPieces,denote_sub,denote_constant,← K_denote,← trace_denote]
  rfl

end
end Navier.FreeSurface.PiecewiseCharge
