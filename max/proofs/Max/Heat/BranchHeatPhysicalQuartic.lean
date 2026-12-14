import Max.Heat.BranchHeatRealProjection
import Max.Heat.BranchHeatVirtualSubstitution
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! # A physical two-band query requiring quartic event sections

One common baseline, two genuinely closed power bands and the strict heat threshold
1/8 give a change in fibre feasibility inside the compliance interval [1/2,3/5].
All readings and the threshold are rational. -/

namespace Max.BranchHeatPhysicalQuartic
open BranchHeatProjection (Endpoints)
open BranchHeatRealProjection

def baseline : Reading := ⟨0,by norm_num,0,1,.closed,.closed,by norm_num [Endpoints.pair,Endpoints.allows]⟩
def edited : Reading := ⟨1,by norm_num,0,1/2,.closed,.closed,by norm_num [Endpoints.pair,Endpoints.allows]⟩

def transcript : Transcript 1 where
  scale := ⟨1, by norm_num⟩
  reading := ![baseline, edited]
  baseline := rfl
  edited := by decide +kernel

/-- Existence concerns one physical shared baseline and a strict heat exceedance. -/
def exceeds (a : ℝ) : Prop := ∃ z b : ℝ,
  Domain a z ∧ transcript.Fits a z b ∧ 1/8 < heat transcript.scale z

noncomputable def residual (a z : ℝ) := (1+a)*z-z^2-a*(1+a)/2

noncomputable def dropCut := Real.sqrt (1/8 : ℝ)

theorem dropCut_sq : dropCut^2=1/8 := Real.sq_sqrt (by norm_num)

theorem dropCut_bounds : 1/3 < dropCut ∧ dropCut < 3/8 := by
  have h := dropCut_sq
  have hn : 0 ≤ dropCut := Real.sqrt_nonneg _
  constructor <;> nlinarith

/-- On the compliance interval, exactly the edited floor residual can restrict
an otherwise admissible drop. All pair tests and the baseline floor are replayed. -/
theorem fit_iff_residual {a z : ℝ} (ha : 1/2 ≤ a) (hd : Domain a z) :
    (∃ b : ℝ, transcript.Fits a z b) ↔ residual a z ≤ 0 := by
  rw [←transcript.projected_iff hd]
  have hz := hd.nonnegativeDrop
  have hcap := hd.cap
  have zu : z ≤ 1/2 := by linarith
  have zsq := mul_self_le_mul_self hz zu
  have ha0 := hd.positiveCompliance
  constructor
  · intro hs
    have h := hs.2 (1 : Fin 2)
    norm_num [transcript,edited,Endpoints.allows,floorResidual,denominator,heat] at h
    unfold residual
    linarith only [h]
  · intro h
    unfold residual at h
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [transcript,baseline,edited,Endpoints.pair,Endpoints.allows,pairResidual,denominator,heat] <;>
        nlinarith [sq_nonneg z]
    · intro j
      fin_cases j <;> norm_num [transcript,baseline,edited,Endpoints.allows,floorResidual,denominator,heat] <;>
        nlinarith [sq_nonneg z]

/-- For these nonnegative changes and lower endpoints, the physical floor itself
is a valid common baseline whenever any shared baseline exists. -/
theorem canonical_baseline {a z : ℝ} (ha : 1/2≤a) (hd : Domain a z) (ok : residual a z≤0) :
    transcript.Fits a z (floorPower transcript.scale a z) := by
  obtain ⟨b,hb⟩ := (fit_iff_residual ha hd).mpr ok
  have hn : 0≤floorPower transcript.scale a z := by
    simp only [floorPower,transcript,Rat.cast_one,one_mul]
    exact div_nonneg (mul_nonneg hd.nonnegativeDrop (by linarith [hd.cap,hd.positiveCompliance])) hd.positiveCompliance.le
  refine ⟨le_rfl,fun i => ?_⟩
  have up := (hb.2 i).2
  have shr := add_le_add hb.1 (le_refl (rise transcript.scale a z (transcript.reading i)))
  fin_cases i
  · exact ⟨by simpa [transcript,baseline,Endpoints.allows,rise,heat,denominator] using hn,shr.trans up⟩
  · have nonnegative : 0≤rise transcript.scale a z edited := by
      simp only [rise,heat,transcript,edited,denominator,Rat.cast_one,one_mul,mul_one]
      exact div_nonneg (sq_nonneg _) (by linarith [hd.positiveCompliance])
    exact ⟨by simpa [transcript,edited,Endpoints.allows] using add_nonneg hn nonnegative,shr.trans up⟩


theorem residual_strict_drop {a u v : ℝ} (ha : 1/2≤a) (hu : u<v) (hv : v≤1-a) :
    residual a u < residual a v := by
  have h := mul_pos (sub_pos.mpr hu) (show 0<1+a-u-v by linarith)
  unfold residual
  nlinarith only [h]

theorem residual_strict_compliance {a b : ℝ} (ha : 1/2≤a) (hab : a<b) :
    residual b dropCut < residual a dropCut := by
  have h := mul_pos (sub_pos.mpr hab) (show 0<(1+a+b)/2-dropCut by linarith [dropCut_bounds.2])
  unfold residual
  nlinarith only [h]

/-- The strict heat exceedance requires strictly negative slack at the algebraic
threshold drop. Equality there would allow the threshold itself only. -/
theorem exceeds_iff {a : ℝ} (ha : 1/2≤a) (hA : a≤3/5) :
    exceeds a ↔ residual a dropCut<0 := by
  have rlo := dropCut_bounds.1
  have rhi := dropCut_bounds.2
  have rs := dropCut_sq
  constructor
  · rintro ⟨z,b,hd,hb,hheat⟩
    have hz : 1/8<z^2 := by simpa [heat,transcript] using hheat
    have hrz : dropCut<z := by
      by_contra! h
      nlinarith only [mul_self_le_mul_self hd.nonnegativeDrop h,hz,rs]
    exact (residual_strict_drop ha hrz (by linarith [hd.cap])).trans_le
      ((fit_iff_residual ha hd).mp ⟨b,hb⟩)
  · intro h
    let δ := min ((1-a-dropCut)/2) (-(residual a dropCut)/4)
    have hδ : 0<δ := lt_min (by linarith) (by linarith)
    have hc : δ ≤ (1-a-dropCut)/2 := min_le_left ..
    have hs : δ ≤ -(residual a dropCut)/4 := min_le_right ..
    have hd : Domain a (dropCut+δ) := ⟨by linarith,by linarith,by linarith⟩
    have change : residual a (dropCut+δ) - residual a dropCut = δ*(1+a-2*dropCut-δ) := by unfold residual; ring
    have cost := mul_le_mul_of_nonneg_left (show 1+a-2*dropCut-δ≤2 by linarith) hδ.le
    obtain ⟨b,hb⟩ := (fit_iff_residual ha hd).mpr (by linarith only [h,hs,cost,change])
    refine ⟨dropCut+δ,b,hd,hb,?_⟩
    simp only [heat,transcript,Rat.cast_one,one_mul]
    nlinarith [mul_pos (show 0<dropCut by linarith) hδ,sq_pos_of_pos hδ]

theorem opposite_outcomes : 0<residual (1/2) dropCut ∧ residual (3/5) dropCut<0 := by
  unfold residual
  rw [dropCut_sq]
  constructor <;> linarith [dropCut_bounds.1,dropCut_bounds.2]

theorem boundary_exists : ∃ a∈Set.Ioo (1/2:ℝ) (3/5), residual a dropCut=0 := by
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc' (by norm_num : (1/2:ℝ)≤3/5)
    (f:=fun a => residual a dropCut) (by unfold residual; fun_prop)
    (show (0:ℝ)∈Set.Icc (residual (3/5) dropCut) (residual (1/2) dropCut) from
      ⟨opposite_outcomes.2.le,opposite_outcomes.1.le⟩)
  exact ⟨a,⟨lt_of_le_of_ne ha.1 (by rintro rfl; linarith [opposite_outcomes.1]),
    lt_of_le_of_ne ha.2 (by rintro rfl; linarith [opposite_outcomes.2])⟩,he⟩

/-- The boundary is an attained heat value with a concrete shared baseline.
Respecting the strict query gives the opposite Boolean outcome at this same point. -/
theorem attained_boundary {a : ℝ} (ha : a∈Set.Icc (1/2:ℝ) (3/5)) (zero : residual a dropCut=0) :
    Domain a dropCut ∧ transcript.Fits a dropCut (floorPower transcript.scale a dropCut) ∧
    heat transcript.scale dropCut=1/8 ∧ ¬exceeds a := by
  have hd : Domain a dropCut := ⟨by linarith [ha.1],by linarith [dropCut_bounds.1],by linarith [ha.2,dropCut_bounds.2]⟩
  refine ⟨hd,canonical_baseline ha.1 hd zero.le,by simpa [heat,transcript] using dropCut_sq,?_⟩
  rw [exceeds_iff ha.1 ha.2,zero]
  exact lt_irrefl _

/-- Rational regression with compliance 3/5, drop 9/25, baseline 48/125.
The heat is 81/625 and the edited predicted power is 93/200. -/
theorem rational_control :
    ¬exceeds (1/2) ∧ Domain (3/5) (9/25) ∧ transcript.Fits (3/5) (9/25) (48/125) ∧
    heat transcript.scale (9/25)=81/625 ∧ (1:ℝ)/8<81/625 ∧
    48/125+rise transcript.scale (3/5) (9/25) edited=93/200 := by
  refine ⟨fun h => (not_lt_of_gt opposite_outcomes.1) ((exceeds_iff (by norm_num) (by norm_num)).mp h),
    ⟨by norm_num,by norm_num,by norm_num⟩,?_,by norm_num [heat,transcript],by norm_num,?_⟩
  · refine ⟨by norm_num [floorPower,transcript],fun i => ?_⟩
    fin_cases i <;> norm_num [transcript,baseline,edited,Endpoints.allows,rise,heat,denominator]
  · norm_num [transcript,edited,rise,heat,denominator]

theorem threshold_quartic {a : ℝ} (h : residual a dropCut=0) :
    (2*a+1)^4-2*((2*a+1)+1)^2=0 := by
  have rs := dropCut_sq
  unfold residual at h
  have e : (2*a+1)^2=4*dropCut*(2*a+1+1) := by linarith only [rs,h]
  calc
    _ = ((2*a+1)^2)^2-2*(2*a+1+1)^2 := by ring
    _ = 0 := by rw [e]; linear_combination 16*(2*a+1+1)^2*rs

/-- Every admissible parameter strictly beyond the unique cut has a witness.
A parameter at or below the cut has none. -/
theorem exceeds_iff_after {cut a : ℝ} (hc : cut∈Set.Ioo (1/2:ℝ) (3/5)) (hz : residual cut dropCut=0)
    (ha : a∈Set.Icc (1/2:ℝ) (3/5)) : exceeds a ↔ cut<a := by
  rw [exceeds_iff ha.1 ha.2]
  constructor
  · intro yes
    rcases lt_trichotomy a cut with h|rfl|h
    · linarith [residual_strict_compliance ha.1 h]
    · exact (lt_irrefl _ (hz ▸ yes)).elim
    · exact h
  · intro h; linarith [residual_strict_compliance hc.1.le h]

open Polynomial
open BranchHeatVirtualSubstitution (sgn Sign)
open BranchHeatVirtualSubstitution.Param (value)

/-- Physical boundary equation in the original compliance coordinate. -/
theorem compliance_quartic {a : ℝ} (h : residual a dropCut=0) :
    16*a^4+32*a^3+16*a^2-8*a-7=0 := by
  linear_combination threshold_quartic h

/-- One rational quartic sign is sufficient on the specified physical interval.
The conjugate factor is strictly positive there, fixing the orientation and
retaining equality as a rejection of the strict exceedance. -/
theorem exceeds_iff_quartic {a : ℝ} (ha : a∈Set.Icc (1/2:ℝ) (3/5)) :
    exceeds a ↔ 0 < 16*a^4+32*a^3+16*a^2-8*a-7 := by
  have pos : 0 < (2*a+1)^2+4*dropCut*(2*a+2) :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by linarith [dropCut_bounds.1]) (by linarith [ha.1]))
  have lin : (2*a+1)^2-4*dropCut*(2*a+2)= -8*residual a dropCut := by
    unfold residual
    linarith only [dropCut_sq]
  have factor : 16*a^4+32*a^3+16*a^2-8*a-7 =
      ((2*a+1)^2-4*dropCut*(2*a+2))*((2*a+1)^2+4*dropCut*(2*a+2)) := by
    linear_combination 16*(2*a+2)^2*dropCut_sq
  rw [exceeds_iff ha.1 ha.2,factor,lin,mul_pos_iff_of_pos_right pos]
  constructor <;> intro h <;> linarith

private noncomputable def translatedPoly (R : Type*) [CommRing R] : R[X] :=
  X^4-C 2*X^2-C 4*X-C 2

/-- Changing to t=2a+1 makes the exact boundary polynomial Eisenstein at two. -/
theorem boundary_irreducible : Irreducible (X^4-C 2*X^2-C 4*X-C 2 : ℚ[X]) := by
  have mon : (translatedPoly ℤ).Monic := by unfold translatedPoly; monicity!
  have deg : (translatedPoly ℤ).natDegree=4 := by unfold translatedPoly; compute_degree!
  have prime : (Ideal.span ({2}:Set ℤ)).IsPrime := (Ideal.span_singleton_prime (by decide)).mpr
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 2))
  have irre : Irreducible (translatedPoly ℤ) := by
    apply irreducible_of_eisenstein_criterion prime _ _ _ _ mon.isPrimitive
    · rw [mon.leadingCoeff,Ideal.mem_span_singleton]; decide
    · intro n hn
      have hlt := coe_lt_degree.mp hn
      rw [deg] at hlt
      interval_cases n <;> norm_num [translatedPoly,Ideal.mem_span_singleton,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
    · apply natDegree_pos_iff_degree_pos.mp
      rw [deg]; decide
    · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      norm_num [translatedPoly,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  have hr := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp irre
  simpa [translatedPoly,Polynomial.C_ofNat] using hr

/-- A nonzero cubic rational column cannot vanish at the physical transition,
including a column chosen from outside the symbolic heat compiler. -/
theorem no_cubic_section {a : ℝ} (h : residual a dropCut=0) (p : ℚ[X]) (hp : p≠0)
    (degreeBound : p.natDegree≤3) : value a p≠0 := by
  intro ho
  let t := 2*a+1
  have tj := threshold_quartic h
  have root : aeval t (translatedPoly ℚ)=0 := by
    simp [translatedPoly,t]
    linarith only [tj]
  have hm : (translatedPoly ℚ).Monic := by unfold translatedPoly; monicity!
  have eqn := minpoly.eq_of_irreducible_of_monic boundary_irreducible root hm
  let affine : ℚ[X] := C (1/2)*X-C (1/2)
  have ainv : aeval t affine=a := by simp [affine,t]; ring
  have peval : aeval a p=0 := ho
  have hz : aeval t (p.comp affine)=0 := by rw [aeval_comp,ainv,peval]
  have hn : p.comp affine≠0 := by
    intro hzero
    have back := congrArg (fun f : ℚ[X] => f.comp (C 2*X+1)) hzero
    have kk : (C (1/2:ℚ)*C 2 : ℚ[X])=1 := by rw [←map_mul]; norm_num
    have undo : affine.comp (C 2*X+1)=X := by
      calc
        _ = C (1/2:ℚ)*C 2*X := by simp [affine,sub_comp,mul_comp]; ring
        _ = _ := by rw [kk,one_mul]
    simp only [comp_assoc,undo,comp_X,zero_comp] at back
    exact hp back
  have divides := minpoly.dvd ℚ t hz
  rw [←eqn] at divides
  have low := natDegree_le_of_dvd divides hn
  have dg : (translatedPoly ℚ).natDegree=4 := by unfold translatedPoly; compute_degree!
  have da : affine.natDegree=1 := by unfold affine; compute_degree!
  have high : (p.comp affine).natDegree≤p.natDegree := natDegree_comp_le.trans (by rw [da,mul_one])
  change (translatedPoly ℚ).natDegree≤(p.comp affine).natDegree at low
  rw [dg] at low
  omega

open Filter Topology

private theorem column_stable {a : ℝ} (cut : residual a dropCut=0) (p : ℚ[X]) (hd : p.natDegree≤3) :
    ∀ᶠ b in 𝓝 a, sgn (value b p)=sgn (value a p) := by
  by_cases hp : p=0
  · simp [hp]
  have cont : ContinuousAt (fun b : ℝ => value b p) a := (p.continuous_eval₂ (Rat.castHom ℝ)).continuousAt
  rcases lt_or_gt_of_ne (no_cubic_section cut p hp hd) with h|h
  · filter_upwards [cont.eventually_lt (g:=fun _ => 0) continuousAt_const h] with b hb
    rw [BranchHeatVirtualSubstitution.sgn_neg hb,BranchHeatVirtualSubstitution.sgn_neg h]
  · filter_upwards [continuousAt_const.eventually_lt cont h] with b hb
    rw [BranchHeatVirtualSubstitution.sgn_pos hb,BranchHeatVirtualSubstitution.sgn_pos h]

private theorem signs_stable {a : ℝ} (cut : residual a dropCut=0) (L : List ℚ[X]) (hd : ∀ p∈L,p.natDegree≤3) :
    ∀ᶠ b in 𝓝 a, L.map (fun p => sgn (value b p))=L.map (fun p => sgn (value a p)) := by
  induction L with
  | nil => simp
  | cons p tl ih =>
    filter_upwards [column_stable cut p (hd p List.mem_cons_self),
      ih (fun q hq => hd q (List.mem_cons_of_mem _ hq))] with b hb htl
    simp only [List.map_cons,hb,htl]

/-- Sharp lower bound for a real physical transcript. No finite collection of
rational event columns of degree at most three, followed by any predicate of
their signs, decides this single strict fibre query throughout [1/2,3/5]. -/
theorem physical_cubic_signs_incomplete (L : List ℚ[X]) (hd : ∀ p∈L,p.natDegree≤3) (rule : List Sign → Prop) :
    ¬∀ a∈Set.Icc (1/2:ℝ) (3/5), rule (L.map (fun p => sgn (value a p))) ↔ exceeds a := by
  intro correct
  obtain ⟨a,ha,zero⟩ := boundary_exists
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (signs_stable zero L hd)
  let δ := min ε (3/5-a)/2
  have hδ : 0<δ := div_pos (lt_min hε (sub_pos.mpr ha.2)) (by norm_num)
  have hδe : δ<ε := by dsimp [δ]; linarith [min_le_left ε (3/5-a)]
  have ha' : a∈Set.Icc (1/2:ℝ) (3/5) := ⟨ha.1.le,ha.2.le⟩
  have hb : a+δ∈Set.Icc (1/2:ℝ) (3/5) :=
    ⟨by linarith [ha.1],by dsimp [δ]; linarith [min_le_right ε (3/5-a),ha.2]⟩
  have heq : L.map (fun p => sgn (value (a+δ) p))=L.map (fun p => sgn (value a p)) :=
    hball (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hδ] using hδe)
  have yes := (correct _ hb).mpr ((exceeds_iff_after ha zero hb).mpr (by linarith))
  have no := (correct a ha').mp (heq ▸ yes)
  exact lt_irrefl a ((exceeds_iff_after ha zero ha').mp no)

end Max.BranchHeatPhysicalQuartic
