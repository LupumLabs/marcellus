import Navier.RegisteredSchur.CoupledTrace
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair.Primitive

/-!
# Registered scalar traces

The thirteen ordinary edge pairs and the three hanging pairs determine thirty-two
normalized polynomial moments. The coherent coarse trace has a generally nonzero
midpoint on the shared horizontal side of the two adjacent fine cells. Keeping that
contribution gives the uniform squared coefficient recovery factor `1584`.
-/

namespace Navier.RegisteredSchur.RegisteredTrace

open Polynomial TraceSchur
open Navier.HangingFaceFlux.RepairContract
open Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling
open DegreeEdgeTraceRepair (coarsePair finePair)
set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem increasing_mode (n : ℕ) :
    mode n = (-1 : ℝ)^n • DegreeEdgeTraceRepair.mode n := by
  simp [mode, DegreeEdgeTraceRepair.mode, PhysicalRTk.legendre, smul_eq_C_mul, map_map,
    RingHom.ext_int ((algebraMap ℚ ℝ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℝ)]

private theorem mode_low {i j : ℕ} (h : i < j) : mode i ∈ degreeLT ℝ j := by
  rw [increasing_mode]
  exact Submodule.smul_mem _ _ (mem_degreeLT.mpr (degree_le_natDegree.trans_lt
    (by rw [DegreeEdgeTraceRepair.mode_natDegree]; exact_mod_cast h)))

theorem mode_gram (i j : ℕ) : coarsePair (mode i) (mode j) =
    if i = j then 1 / (2 * (i : ℝ) + 1) else 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg h.ne, DegreeEdgeTraceRepair.coarsePair_comm, increasing_mode j]
    simp [DegreeEdgeTraceRepair.mode_orthogonal j (mode_low h)]
  · simp only [increasing_mode, if_true, map_smul, LinearMap.smul_apply, smul_eq_mul,
      DegreeEdgeTraceRepair.mode_mass, ← mul_assoc, ← mul_pow]
    norm_num
  · rw [if_neg h.ne', increasing_mode i]
    simp [DegreeEdgeTraceRepair.mode_orthogonal i (mode_low h)]

/-- Oriented tangential primitive of the normalized full-side Legendre moment. -/
def primitive (n : ℕ) : ℝ[X] :=
  ((2 * (n : ℝ) + 1) * (-1)^n) • DegreeEdgeTraceRepair.primitive n

theorem primitive_derivative (n : ℕ) :
    (primitive n).derivative = (2 * (n : ℝ) + 1) • mode n := by
  rw [primitive, derivative_smul, DegreeEdgeTraceRepair.primitive_derivative, increasing_mode,
    smul_smul]

theorem primitive_is_registered (k : ℕ) : primitive (k+1) = (1/2 : ℝ) • edgeMode (k+2) := by
  rw [primitive, DegreeEdgeTraceRepair.primitive_adjacent, smul_smul, edgeMode,
    Nat.add_sub_cancel, increasing_mode, increasing_mode, pow_succ, pow_add]
  norm_num
  have he : (2 * ((k:ℝ)+1) + 1) ≠ 0 := by positivity
  field_simp
  module

theorem primitive_ends {n : ℕ} (hn : 0 < n) :
    (primitive n).eval 0 = 0 ∧ (primitive n).eval 1 = 0 := by
  have h := DegreeEdgeTraceRepair.primitive_endpoints hn
  simp [primitive, eval_smul, h.1, h.2]

theorem primitive_mass {n : ℕ} (hn : 0 < n) : coarsePair (primitive n) (primitive n) =
    (1 / (2 * (n : ℝ) + 3) + 1 / (2 * n - 1)) / 4 := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hsign : (-1:ℝ)^n * (-1)^n = 1 := by rw [← mul_pow]; norm_num
  simp only [primitive, map_smul, LinearMap.smul_apply, smul_eq_mul,
    DegreeEdgeTraceRepair.primitive_mass hn]
  have hp : 2 * (n:ℝ) - 1 ≠ 0 := by linarith
  rw [show ∀ a m : ℝ, (a * (-1)^n) * ((a * (-1)^n) * m) = a^2*m from fun a m => by
    calc
      _ = a^2 * (((-1:ℝ)^n * (-1)^n) * m) := by ring
      _ = _ := by rw [hsign, one_mul]]
  field_simp
  ring

theorem primitive_derivative_mass (n : ℕ) :
    coarsePair (primitive n).derivative (primitive n).derivative = 2 * (n : ℝ) + 1 := by
  simp only [primitive_derivative, map_smul, LinearMap.smul_apply, smul_eq_mul, mode_gram,
    if_true]
  field_simp

private theorem pow_mass (k : ℕ) : coarsePair (X^k) (X^k) = 1 / (2*(k:ℝ)+1) := by
  change (∫ x in (0:ℝ)..1, ((X^k:ℝ[X]).eval x) * ((X^k:ℝ[X]).eval x)) = _
  simp [← pow_add, integral_pow]
  ring

private theorem pow_derivative_mass (k : ℕ) : coarsePair (X^(k+1)).derivative
    (X^(k+1)).derivative = ((k:ℝ)+1)^2 / (2*k+1) := by
  rw [derivative_X_pow, Nat.add_sub_cancel, ← smul_eq_C_mul]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, pow_mass, Nat.cast_succ]
  ring

/-- Exact two-component square integral of the curl in the unit side chart. -/
def squareCurlEnergy (normal tangent : ℝ[X]) : ℝ :=
  coarsePair normal normal * coarsePair tangent.derivative tangent.derivative +
    coarsePair normal.derivative normal.derivative * coarsePair tangent tangent

theorem registered_curl_norm {p n : ℕ} (hp : 4 ≤ p) (hn : 0 < n) :
    squareCurlEnergy (X^(3*p)) (primitive n) = curlEnergy p n := by
  obtain ⟨k,hk⟩ : ∃ k, 3*p = k+1 := by exact ⟨3*p-1, by omega⟩
  have he : (k:ℝ) + 1 = 3*(p:ℝ) := by exact_mod_cast hk.symm
  rw [squareCurlEnergy, primitive_mass hn, primitive_derivative_mass, pow_mass, hk,
    pow_derivative_mass, curlEnergy]
  push_cast
  rw [he, show 2*(k:ℝ)+1 = 6*p-1 by linarith]
  ring

theorem registered_curl_norm_le {p n : ℕ} (hp : 4 ≤ p) (hn : p ≤ n) (hn' : n ≤ p+1) :
    squareCurlEnergy (X^(3*p)) (primitive n) ≤ 1 :=
  (registered_curl_norm hp (by omega)).le.trans (curlEnergy_le_one hp hn hn')

/-- The two inverse Jacobians from the differentiated fields cancel the
physical area of either a coarse or a fine square. -/
theorem square_metric_scale {h : ℝ} (hh : 0 < h) (ux uy vx vy : ℝ) :
    h^2 * ((ux/h)*(vx/h)+(uy/h)*(vy/h)) = ux*vx+uy*vy := by field_simp

/-- Physical gradient work against a registered full-side curl equals the
normalized moment of the actual boundary polynomial. -/
theorem full_side_work {p n : ℕ} (hp : 4 ≤ p) (hn : 0 < n) (a b : ℝ[X]) :
    curlWork a b (X^(3*p)) (primitive n) =
      a.eval 1 * ((2*(n:ℝ)+1) * coarsePair b (mode n)) := by
  have hz : 3*p ≠ 0 := by omega
  rw [east_curl_extracts a b _ _ (by simp [hz]) (by simp) (primitive_ends hn).1
    (primitive_ends hn).2, primitive_derivative]
  change _ * coarsePair b (_ • _) = _
  simp


/-- The auxiliary trace in both local side coordinates. Each component keeps its
entire polynomial, including its two lower Legendre modes. -/
def auxiliaryTrace (p : ℕ) (v : Halves) : DegreeEdgeTraceRepair.Halves :=
  (coherentTrace p v.1, coherentTrace p v.2)

def physicalReverse (p : ℕ) (v : Halves) : Pair :=
  let test := fun n => DegreeEdgeTraceRepair.restrict (mode n)
  let u := auxiliaryTrace p v
  ((2*(p:ℝ)+1)*finePair (test p) u, (2*(p:ℝ)+3)*finePair (test (p+1)) u)

private theorem coherent_smul (p : ℕ) (v : Pair) : coherentTrace p v =
    v.1 • edgeMode p + v.2 • edgeMode (p+1) := by simp [coherentTrace, smul_eq_C_mul]

private theorem coherent_mass {p : ℕ} (hp : 4 ≤ p) (v : Pair) :
    coarsePair (coherentTrace p v) (coherentTrace p v) ≤
    (1/(2*(p:ℝ)+1) + 1/(2*p-3)) * pairSq v := by
  obtain ⟨k, rfl⟩ : ∃ k, p=k+2 := ⟨p-2, by omega⟩
  simp only [coherent_smul, edgeMode, Nat.add_sub_cancel, show k+2+1-2=k+1 by omega,
    map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, mode_gram, pairSq]
  simp (disch := omega) only [if_neg]
  push_cast
  have hlow : 1/(2*((k:ℝ)+2+1)+1) ≤ 1/(2*(k+2)+1) := by
    apply one_div_le_one_div_of_le (by positivity); linarith
  have hhigh : 1/(2*((k:ℝ)+1)+1) ≤ 1/(2*k+1) := by
    apply one_div_le_one_div_of_le (by positivity); linarith
  rw [show 2*((k:ℝ)+2)-3=2*k+1 by ring]
  nlinarith only [mul_le_mul_of_nonneg_right hlow (sq_nonneg v.2),
    mul_le_mul_of_nonneg_right hhigh (sq_nonneg v.2)]

private theorem auxiliary_mass {p : ℕ} (hp : 4 ≤ p) (v : Halves) :
    finePair (auxiliaryTrace p v) (auxiliaryTrace p v) ≤
    ((1/(2*(p:ℝ)+1) + 1/(2*p-3))/2) * halvesSq v := by
  rw [DegreeEdgeTraceRepair.finePair_apply]
  unfold auxiliaryTrace halvesSq
  dsimp only
  linarith only [coherent_mass hp v.1, coherent_mass hp v.2]

private theorem split_bessel (u v z : DegreeEdgeTraceRepair.Halves) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : finePair u u = 1/a) (hv : finePair v v = 1/b)
    (huv : finePair u v = 0) : a*(finePair u z)^2 + b*(finePair v z)^2 ≤ finePair z z := by
  let w := z - (a * finePair u z) • u - (b * finePair v z) • v
  have h : 0 ≤ finePair w w := by
    rw [DegreeEdgeTraceRepair.finePair_apply]
    exact div_nonneg (add_nonneg (DegreeEdgeTraceRepair.coarsePair_self_nonneg _)
      (DegreeEdgeTraceRepair.coarsePair_self_nonneg _)) (by norm_num)
  have eqn : finePair w w = finePair z z - (a*(finePair u z)^2 + b*(finePair v z)^2) := by
    simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hu,hv,huv,show finePair v u=0 by rw [DegreeEdgeTraceRepair.finePair_comm,huv],
      show finePair z u=finePair u z from DegreeEdgeTraceRepair.finePair_comm ..,
      show finePair z v=finePair v z from DegreeEdgeTraceRepair.finePair_comm ..]
    field_simp [ha.ne',hb.ne']
    ring
  linarith only [h,eqn]

/-- The reverse block is the physical full-side projection of the two
auxiliary half traces, with the Jacobian one half on both halves. -/
theorem physicalReverse_bound {p : ℕ} (hp : 4 ≤ p) (v : Halves) :
    pairSq (physicalReverse p v) ≤ 2*halvesSq v := by
  let l := DegreeEdgeTraceRepair.restrict (mode p)
  let h := DegreeEdgeTraceRepair.restrict (mode (p+1))
  let z := auxiliaryTrace p v
  have pr : 4 ≤ (p : ℝ) := by exact_mod_cast hp
  have ap : 0 < 2 * (p : ℝ) + 1 := by positivity
  have bp : 0 < 2 * (p : ℝ) + 3 := by positivity
  have cp : 0 < 2 * (p : ℝ) - 3 := by linarith
  have hl : finePair l l = 1/(2*(p:ℝ)+1) := by
    simp [l, DegreeEdgeTraceRepair.restrict_isometry, mode_gram]
  have hh : finePair h h = 1/(2*(p:ℝ)+3) := by
    simp [h, DegreeEdgeTraceRepair.restrict_isometry, mode_gram]
    ring
  have hlh : finePair l h = 0 := by simp [l,h,DegreeEdgeTraceRepair.restrict_isometry,mode_gram]
  have bessel := split_bessel l h z ap bp hl hh hlh
  have product := mul_le_mul_of_nonneg_left (bessel.trans (auxiliary_mass hp v)) bp.le
  have ratio : (2 * (p : ℝ) + 3) * ((1/(2*p+1)+1/(2*p-3))/2) ≤ 2 := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr pr) (show (0:ℝ) ≤ p by positivity)]
  have small := mul_le_mul_of_nonneg_right ratio (show 0 ≤ halvesSq v by unfold halvesSq pairSq; positivity)
  change ((2*(p:ℝ)+1)*finePair l z)^2 + ((2*(p:ℝ)+3)*finePair h z)^2 ≤ _
  nlinarith only [product,small,mul_nonneg ap.le (sq_nonneg (finePair l z))]

/-- Two normalized unit-side Legendre moments of a boundary polynomial. -/
def moments (p : ℕ) (f : ℝ[X]) : Pair :=
  ((2*(p:ℝ)+1)*coarsePair (mode p) f, (2*(p:ℝ)+3)*coarsePair (mode (p+1)) f)

theorem moments_add (p : ℕ) (f g : ℝ[X]) : moments p (f+g) = moments p f + moments p g := by
  ext <;> simp [moments,mul_add]

theorem moments_coherent {p : ℕ} (hp : 4 ≤ p) (v : Pair) : moments p (coherentTrace p v) = v := by
  obtain ⟨k,rfl⟩ : ∃ k, p=k+2 := ⟨p-2,by omega⟩
  ext <;> simp only [moments,coherent_smul,edgeMode,Nat.add_sub_cancel,
    show k+2+1-2=k+1 by omega, map_add,map_sub,map_smul,smul_eq_mul,mode_gram]
  all_goals simp (disch := omega) only [if_neg]; push_cast; field_simp; ring

theorem moments_top {p : ℕ} (hp : 4 ≤ p) {f : ℝ[X]} (hf : f.natDegree ≤ p+1) :
    moments p f = topCoordinates p f := by
  let v := topCoordinates p f
  let r := f-coherentTrace p v
  have hr : r.natDegree < p := coherent_remainder_low hp f hf
  have van (n : ℕ) (hn : p ≤ n) : coarsePair (mode n) r = 0 := by
    rw [increasing_mode]
    simp [DegreeEdgeTraceRepair.mode_orthogonal n (q := r)
      (mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast hr.trans_le hn)))]
  have hv : moments p r = 0 := by simp [moments,van p le_rfl,van (p+1) (by omega)]
  have he : f=coherentTrace p v+r := by simp [r]
  calc
    moments p f = moments p (coherentTrace p v+r) := congrArg _ he
    _ = v := by rw [moments_add,moments_coherent hp,hv,add_zero]

private theorem coherent_degree_bound (p : ℕ) (v : Pair) : (coherentTrace p v).natDegree ≤ p+1 := by
  have h (i : ℕ) : (mode i).natDegree = i := by
    rw [increasing_mode,natDegree_smul _ (by positivity),DegreeEdgeTraceRepair.mode_natDegree]
  unfold coherentTrace edgeMode
  apply natDegree_add_le_of_degree_le
  all_goals apply (natDegree_C_mul_le ..).trans; apply (natDegree_sub_le ..).trans; rw [h,h]; omega

theorem hanging_fine_moments {p : ℕ} (hp : 4 ≤ p) (v : Pair) :
    let r := DegreeEdgeTraceRepair.restrict (coherentTrace p v)
    (moments p r.1, moments p r.2) = restrictTop p v := by
  let q := coherentTrace p v
  let r := DegreeEdgeTraceRepair.restrict q
  have hdeg := DegreeEdgeTraceRepair.restrict_mem_degree (n := p+1) (p := q)
    (mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp (coherent_degree_bound p v)))
  have heu : r.2 = taylor 1 r.1 := by
    change q.comp (C (1/2) * (X+1)) = taylor 1 (q.comp (C (1/2) * X))
    rw [taylor_apply,comp_assoc]
    simp [mul_comp]
  change (moments p r.1,moments p r.2) = _
  rw [moments_top hp (natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp hdeg.1)),
    moments_top hp (natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp hdeg.2)),heu]
  exact coherent_half_coordinates hp v

/-- Full coarse moments of the coherent plus both auxiliary traces. -/
theorem hanging_coarse_moments {p : ℕ} (hp : 4 ≤ p) (v : Pair) (a : Halves) :
    let r := DegreeEdgeTraceRepair.restrict (coherentTrace p v) + auxiliaryTrace p a
    ((2*(p:ℝ)+1)*finePair (DegreeEdgeTraceRepair.restrict (mode p)) r,
     (2*(p:ℝ)+3)*finePair (DegreeEdgeTraceRepair.restrict (mode (p+1))) r) =
      v + physicalReverse p a := by
  have h := moments_coherent hp v
  dsimp only
  conv_rhs => rw [← h]
  simp [physicalReverse,moments,DegreeEdgeTraceRepair.restrict_isometry,mul_add]


private theorem point_energy (q : ℝ[X]) (h0 : q.eval 0=0) {A : ℝ} (hA : 0<A) :
    (q.eval (1/2))^2 ≤ A * coarsePair q q + (1/A) * coarsePair q.derivative q.derivative := by
  let f (x : ℝ) := 2*q.eval x*q.derivative.eval x
  let g (x : ℝ) := A*(q.eval x*q.eval x) + (1/A)*(q.derivative.eval x*q.derivative.eval x)
  have cf : Continuous f := by dsimp [f]; fun_prop
  have cg : Continuous g := by dsimp [g]; fun_prop
  have hft : (∫ x in (0:ℝ)..1/2, f x) = (q.eval (1/2))^2 := by
    have he (x : ℝ) : (q*q).derivative.eval x = f x := by
      simp [f,derivative_mul]; ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => (q*q).eval x)
      (a := (0:ℝ)) (b := 1/2) (fun x _ => (q*q).hasDerivAt x)
      ((q*q).derivative.continuous.intervalIntegrable ..)
    simpa only [he,eval_mul,h0,mul_zero,sub_zero,pow_two] using h
  have hfg : ∀ x, f x ≤ g x := by
    intro x
    dsimp [f,g]
    have h := sq_nonneg (A*q.eval x-q.derivative.eval x)
    apply (le_of_mul_le_mul_left (a := A) _ hA)
    field_simp
    nlinarith
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (0:ℝ) ≤ 1/2)
    (cf.intervalIntegrable ..) (cg.intervalIntegrable ..) (fun x _ => hfg x)
  have hext := intervalIntegral.integral_mono_interval (μ := MeasureTheory.volume) (f := g)
    (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1)
    (Filter.Eventually.of_forall (fun x => add_nonneg (mul_nonneg hA.le (mul_self_nonneg _))
      (mul_nonneg (by positivity) (mul_self_nonneg _)))) (cg.intervalIntegrable ..)
  rw [← hft]
  refine (hmono.trans hext).trans_eq ?_
  dsimp only [g]
  rw [intervalIntegral.integral_add (by exact Continuous.intervalIntegrable (by fun_prop) ..)
    (by exact Continuous.intervalIntegrable (by fun_prop) ..)]
  simp only [intervalIntegral.integral_const_mul]
  rfl

theorem midpoint_edgeMode {j : ℕ} (hj : 3 ≤ j) : ((edgeMode j).eval (1/2))^2 ≤ 8 := by
  obtain ⟨k,rfl⟩ : ∃ k, j=k+2 := ⟨j-2,by omega⟩
  let n := k+1
  have hn : 0<n := by dsimp [n]; omega
  have h := point_energy (primitive n) (primitive_ends hn).1
    (show 0 < 2*(n:ℝ)+1 by positivity)
  rw [primitive_mass hn, primitive_derivative_mass] at h
  have pr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hm : (2*(n:ℝ)+1) * ((1/(2*n+3)+1/(2*n-1))/4) ≤ 1 := by
    have hp : 0 < 2*(n:ℝ)-1 := by linarith
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr pr) (show (0:ℝ)≤n by positivity)]
  have ht : (1/(2*(n:ℝ)+1))*(2*n+1)=1 := by field_simp
  rw [ht] at h
  change (primitive (k+1)).eval _ ^ 2 ≤ _ at h
  rw [primitive_is_registered, eval_smul,smul_eq_mul] at h
  nlinarith only [h,hm]

theorem midpoint_coherent {p : ℕ} (hp : 4 ≤ p) (v : Pair) :
    ((coherentTrace p v).eval (1/2))^2 ≤ 16 * pairSq v := by
  have hl := mul_le_mul_of_nonneg_left (midpoint_edgeMode (j := p) (by omega)) (sq_nonneg v.1)
  have hh := mul_le_mul_of_nonneg_left (midpoint_edgeMode (j := p+1) (by omega)) (sq_nonneg v.2)
  simp only [coherent_smul,eval_add,eval_smul,smul_eq_mul,pairSq]
  nlinarith only [hl,hh,sq_nonneg (v.1*(edgeMode p).eval (1/2)-v.2*(edgeMode (p+1)).eval (1/2))]

private theorem west_mass (m : ℕ) : coarsePair ((1-X)^m) ((1-X)^m) = 1/(2*(m:ℝ)+1) := by
  change (∫ x in (0:ℝ)..1, (((1-X)^m:ℝ[X]).eval x) * (((1-X)^m:ℝ[X]).eval x)) = _
  simp only [eval_pow,eval_sub,eval_one,eval_X]
  have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1)
    (fun x : ℝ => x^m*x^m) 1
  simpa only [sub_self,sub_zero,← pow_add,integral_pow,zero_pow (by omega : m+m+1≠0),
    one_pow,sub_zero,Nat.cast_add,Nat.cast_one] using h.trans (by
    simp [←pow_add,integral_pow]; ring)

theorem west_moments_bound {p : ℕ} (hp : 4 ≤ p) :
    pairSq (moments p ((1-X)^(3*p))) ≤ 1 := by
  let f : ℝ[X] := (1-X)^(3*p)
  let r := DegreeEdgeTraceRepair.restrict
  let c := coarsePair (mode p) f
  let d := coarsePair (mode (p+1)) f
  have ap : 0 < 2*(p:ℝ)+1 := by positivity
  have bp : 0 < 2*(p:ℝ)+3 := by positivity
  have hl : finePair (r (mode p)) (r (mode p)) = 1/(2*(p:ℝ)+1) := by
    simp [r,DegreeEdgeTraceRepair.restrict_isometry,mode_gram]
  have hh : finePair (r (mode (p+1))) (r (mode (p+1))) = 1/(2*(p:ℝ)+3) := by
    simp [r,DegreeEdgeTraceRepair.restrict_isometry,mode_gram]; ring
  have ho : finePair (r (mode p)) (r (mode (p+1))) = 0 := by
    simp [r,DegreeEdgeTraceRepair.restrict_isometry,mode_gram]
  have hb := split_bessel _ _ (r f) ap bp hl hh ho
  simp only [r,DegreeEdgeTraceRepair.restrict_isometry] at hb
  change (2*(p:ℝ)+1)*c^2+(2*p+3)*d^2 ≤ coarsePair f f at hb
  change ((2*(p:ℝ)+1)*c)^2+((2*p+3)*d)^2 ≤ 1
  have mulb := mul_le_mul_of_nonneg_left hb bp.le
  have hem : (2*(p:ℝ)+3)*coarsePair f f ≤ 1 := by
    dsimp [f]; rw [west_mass]; push_cast
    field_simp
    have pr : 4 ≤ (p:ℝ) := by exact_mod_cast hp
    linarith
  nlinarith only [mulb,hem,mul_nonneg ap.le (sq_nonneg c)]

def midpointSpill (p : ℕ) (v : Pair) : Pair :=
  moments p (((coherentTrace p v).eval (1/2)) • ((1-X)^(3*p)))

theorem midpointSpill_bound {p : ℕ} (hp : 4 ≤ p) (v : Pair) :
    pairSq (midpointSpill p v) ≤ 16 * pairSq v := by
  let s := (coherentTrace p v).eval (1/2)
  have he : pairSq (midpointSpill p v) = s^2*pairSq (moments p ((1-X)^(3*p))) := by
    simp [s,midpointSpill,moments,pairSq]
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left (west_moments_bound hp) (sq_nonneg s)).trans
    (by simpa [s] using midpoint_coherent hp v)

private theorem mode_four : mode 4 = 70*X^4-140*X^3+90*X^2-20*X+1 := by
  norm_num [mode,shiftedLegendre,Finset.sum_range_succ,Nat.choose]; ring

private theorem mode_two : mode 2 = 6*X^2-6*X+1 := by
  norm_num [mode,shiftedLegendre,Finset.sum_range_succ,Nat.choose]; ring

/-- Pure coherent data at degree four has a nonzero ordinary horizontal
moment through its value at the fine interface midpoint. -/
theorem midpointSpill_four : (midpointSpill 4 (1,0)).1 = 891/7072 := by
  have hj : (coherentTrace 4 (1,0)).eval (1/2) = 7/8 := by
    norm_num [coherentTrace,edgeMode,mode_four,mode_two,eval_sub,eval_add,eval_mul,eval_pow]
  let w : ℝ[X] := 1-X
  let Q : ℝ[X] := -(C (70/17) * w^17 - C (140/16) * w^16 + C (90/15) * w^15 -
    C (20/14) * w^14 + C (1/13) * w^13)
  have hd : Q.derivative = mode 4 * w^12 := by
    simp only [Q,w,mode_four,derivative_neg,derivative_add,derivative_sub,derivative_C_mul,
      derivative_pow,derivative_one,derivative_X]
    apply Polynomial.funext; intro x
    simp; ring
  have hh : coarsePair (mode 4) (w^12) = 99/6188 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Q.eval x)
      (a := (0:ℝ)) (b := 1) (fun x _ => Q.hasDerivAt x) (Q.derivative.continuous.intervalIntegrable ..)
    rw [hd] at h
    change (∫ x in (0:ℝ)..1, (mode 4).eval x * (w^12).eval x) = _
    simp [Q,w,eval_mul] at h ⊢
    norm_num at h
    exact h
  change (2*(4:ℝ)+1)*coarsePair (mode 4) (_ • w^12) = _
  rw [hj,map_smul,hh]
  norm_num

/-- Sides in increasing Cartesian coordinates, with no parity reversal. -/
inductive Side where | west | east | south | north deriving DecidableEq, Fintype

/-- Endpoint evaluation of an actual scalar tensor product in the selected chart. -/
def tensorTrace (s : Side) (f g : ℝ[X]) : ℝ[X] :=
  match s with
  | .west => f.eval 0 • g
  | .east => f.eval 1 • g
  | .south => g.eval 0 • f
  | .north => g.eval 1 • f

def sideTensor (p : ℕ) (s : Side) (q : ℝ[X]) : ℝ[X] × ℝ[X] :=
  match s with
  | .west => ((1-X)^(3*p),q)
  | .east => (X^(3*p),q)
  | .south => (q,(1-X)^(3*p))
  | .north => (q,X^(3*p))

def liftTrace (p : ℕ) (s t : Side) (q : ℝ[X]) : ℝ[X] :=
  let z := sideTensor p s q
  tensorTrace t z.1 z.2

theorem liftTrace_ends {p : ℕ} (hp : 4 ≤ p) (s t : Side) (q : ℝ[X])
    (h₀ : q.eval 0=0) (h₁ : q.eval 1=0) :
    liftTrace p s t q = if s=t then q else 0 := by
  have hn : 3*p≠0 := by omega
  cases s <;> cases t <;> simp [liftTrace,sideTensor,tensorTrace,hn,h₀,h₁]

theorem bubbleTensor_trace (s : Side) {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) :
    tensorTrace s (edgeMode i) (edgeMode j) = 0 := by
  obtain ⟨hi₀,hi₁⟩ := edgeMode_at_endpoints hi
  obtain ⟨hj₀,hj₁⟩ := edgeMode_at_endpoints hj
  cases s <;> simp [tensorTrace,hi₀,hi₁,hj₀,hj₁]

theorem coherent_zero_one {p : ℕ} (hp : 4≤p) (v : Pair) :
    (coherentTrace p v).eval 0=0 ∧ (coherentTrace p v).eval 1=0 := by
  obtain ⟨a,b⟩ := edgeMode_at_endpoints (n := p) (by omega)
  obtain ⟨c,d⟩ := edgeMode_at_endpoints (n := p+1) (by omega)
  simp [coherent_smul,eval_smul,a,b,c,d]

/-- Source incidence of the nine exterior and four ordinary interior pairs. A
shared interior side uses the same coefficients on each incident cell. -/
def ordinarySlot : Fin 5 → Side → Option (Fin 13)
  | 0,.west => some 0 | 0,.south => some 1 | 0,.north => some 2
  | 1,.south => some 3 | 2,.south => some 4 | 3,.north => some 5 | 4,.north => some 6
  | 2,.east => some 7 | 4,.east => some 8
  | 1,.east | 2,.west => some 9
  | 3,.east | 4,.west => some 10
  | 1,.north | 3,.south => some 11
  | 2,.north | 4,.south => some 12
  | _,_ => none

def canonicalSide : Fin 13 → Fin 5 × Side
  | 0 => (0,.west) | 1 => (0,.south) | 2 => (0,.north)
  | 3 => (1,.south) | 4 => (2,.south) | 5 => (3,.north) | 6 => (4,.north)
  | 7 => (2,.east) | 8 => (4,.east) | 9 => (1,.east) | 10 => (3,.east)
  | 11 => (1,.north) | 12 => (2,.north)

def ordinaryData (e : EdgeData) (k : Fin 5) (s : Side) : Pair :=
  (ordinarySlot k s).elim 0 e.ordinary

def ordinaryTrace (p : ℕ) (e : EdgeData) (k : Fin 5) (s : Side) : ℝ[X] :=
  let F := fun t => liftTrace p t s (coherentTrace p (ordinaryData e k t))
  F .west + F .east + F .south + F .north

theorem ordinaryTrace_eq {p : ℕ} (hp : 4≤p) (e : EdgeData) (k : Fin 5) (s : Side) :
    ordinaryTrace p e k s = coherentTrace p (ordinaryData e k s) := by
  have h (d : Side) := liftTrace_ends hp d s _ (coherent_zero_one hp (ordinaryData e k d)).1
    (coherent_zero_one hp (ordinaryData e k d)).2
  simp only [ordinaryTrace,h]
  cases s <;> simp

/-- Hanging and auxiliary tests on the intact cells. The two additional
coarse quarter supports are recorded separately in their own side charts. -/
def intactHangingTrace (p : ℕ) (e : EdgeData) (k : Fin 5) (s : Side) : ℝ[X] :=
  let f := coherentTrace p e.coarse
  let h := DegreeEdgeTraceRepair.restrict f
  match k with
  | 0 => liftTrace p .east s f
  | 1 => liftTrace p .west s h.1 + liftTrace p .west s (coherentTrace p e.halves.1)
  | 3 => liftTrace p .west s h.2 + liftTrace p .west s (coherentTrace p e.halves.2)
  | _ => 0

/-- Boundary traces from the two supported coarse quarter squares.
Each pair is ordered in the increasing tangential coordinate of the coarse side. -/
def quartersTrace (p : ℕ) (a : Halves) : Side → DegreeEdgeTraceRepair.Halves
  | .west => 0
  | .east => (liftTrace p .east .east (coherentTrace p a.1),
              liftTrace p .east .east (coherentTrace p a.2))
  | .south => (0,liftTrace p .east .south (coherentTrace p a.1))
  | .north => (0,liftTrace p .east .north (coherentTrace p a.2))

theorem quartersTrace_eq {p : ℕ} (hp : 4≤p) (a : Halves) (s : Side) :
    quartersTrace p a s = if s=.east then auxiliaryTrace p a else 0 := by
  have h (v : Pair) (t : Side) := liftTrace_ends hp .east t _ (coherent_zero_one hp v).1
    (coherent_zero_one hp v).2
  cases s <;> simp [quartersTrace,h,auxiliaryTrace]

/-- The registered boundary evaluated from every scalar lift on the incident
cell. Both half-polynomials are kept, including all coherent lower modes. -/
def registeredBoundary (p : ℕ) (e : EdgeData) (k : Fin 5) (s : Side) :
    DegreeEdgeTraceRepair.Halves :=
  DegreeEdgeTraceRepair.restrict (ordinaryTrace p e k s + intactHangingTrace p e k s) +
    if k=0 then quartersTrace p e.halves s else 0

def splitMoments (p : ℕ) (f : DegreeEdgeTraceRepair.Halves) : Pair :=
  ((2*(p:ℝ)+1)*finePair (DegreeEdgeTraceRepair.restrict (mode p)) f,
   (2*(p:ℝ)+3)*finePair (DegreeEdgeTraceRepair.restrict (mode (p+1))) f)

theorem splitMoments_restrict (p : ℕ) (f : ℝ[X]) :
    splitMoments p (DegreeEdgeTraceRepair.restrict f)=moments p f := by
  simp [splitMoments,moments,DegreeEdgeTraceRepair.restrict_isometry]

theorem splitMoments_add (p : ℕ) (f g : DegreeEdgeTraceRepair.Halves) :
    splitMoments p (f+g) = splitMoments p f + splitMoments p g := by
  ext <;> simp [splitMoments,mul_add]

private theorem restrict_ends (f : ℝ[X]) :
    let r := DegreeEdgeTraceRepair.restrict f
    r.1.eval 0=f.eval 0 ∧ r.1.eval 1=f.eval (1/2) ∧
    r.2.eval 0=f.eval (1/2) ∧ r.2.eval 1=f.eval 1 := by
  simp [DegreeEdgeTraceRepair.restrict,lowerHalf,upperHalf,
    eval_comp]; norm_num

theorem ordinary_registered_moments {p : ℕ} (hp : 4≤p) (e : EdgeData) (i : Fin 13) :
    let z := canonicalSide i
    splitMoments p (registeredBoundary p e z.1 z.2) =
      e.ordinary i + if i=11 then midpointSpill p e.coarse else 0 := by
  let f := coherentTrace p e.coarse
  let r := DegreeEdgeTraceRepair.restrict f
  have h (v : Pair) (d t : Side) := liftTrace_ends hp d t _ (coherent_zero_one hp v).1
    (coherent_zero_one hp v).2
  obtain ⟨l0,l1,u0,u1⟩ := restrict_ends f
  have hn : 3*p≠0 := by omega
  have fe₀ := (coherent_zero_one hp e.coarse).1
  have fe₁ := (coherent_zero_one hp e.coarse).2
  have lower (s : Side) : liftTrace p .west s r.1 =
      match s with | .west => r.1 | .east | .south => 0 | .north => f.eval (1/2) • ((1-X)^(3*p)) := by
    cases s <;> simp [liftTrace,sideTensor,tensorTrace,r,hn,l0,l1,f,fe₀]
  have upper (s : Side) : liftTrace p .west s r.2 =
      match s with | .west => r.2 | .east | .north => 0 | .south => f.eval (1/2) • ((1-X)^(3*p)) := by
    cases s <;> simp [liftTrace,sideTensor,tensorTrace,r,hn,u0,u1,f,fe₁]
  dsimp only [r,f] at lower upper
  dsimp only
  rw [registeredBoundary,ordinaryTrace_eq hp,quartersTrace_eq hp]
  fin_cases i <;> simp [canonicalSide,intactHangingTrace,ordinaryData,ordinarySlot,h,
    lower,upper,splitMoments_restrict,splitMoments_add,moments_coherent hp,midpointSpill]
  rw [← map_smul,splitMoments_restrict]


private theorem coherent_zero (p : ℕ) : coherentTrace p 0=0 := by simp [coherent_smul]

theorem coarse_registered_moments {p : ℕ} (hp : 4≤p) (e : EdgeData) :
    splitMoments p (registeredBoundary p e 0 .east) = e.coarse + physicalReverse p e.halves := by
  have h := liftTrace_ends hp .east .east _ (coherent_zero_one hp e.coarse).1
    (coherent_zero_one hp e.coarse).2
  simp only [registeredBoundary,ordinaryTrace_eq hp,quartersTrace_eq hp]
  change splitMoments p (DegreeEdgeTraceRepair.restrict
    (coherentTrace p 0 + liftTrace p .east .east (coherentTrace p e.coarse)) + _) = _
  rw [coherent_zero,zero_add,h,if_pos rfl]
  exact hanging_coarse_moments hp e.coarse e.halves

theorem fine_registered_moments {p : ℕ} (hp : 4≤p) (e : EdgeData) :
    (splitMoments p (registeredBoundary p e 1 .west),splitMoments p (registeredBoundary p e 3 .west)) =
      e.halves + restrictTop p e.coarse := by
  let r := DegreeEdgeTraceRepair.restrict (coherentTrace p e.coarse)
  have h (q : ℝ[X]) : liftTrace p .west .west q=q := by simp [liftTrace,sideTensor,tensorTrace]
  have hh := hanging_fine_moments hp e.coarse
  change (moments p r.1,moments p r.2)=_ at hh
  rw [← hh]
  have ho (c : Fin 5) (hc : ordinaryData e c .west=0) :
      ordinaryTrace p e c .west=0 := by rw [ordinaryTrace_eq hp,hc,coherent_zero]
  rw [registeredBoundary,registeredBoundary,ho 1 rfl,ho 3 rfl]
  simp [intactHangingTrace,h,splitMoments_add,splitMoments_restrict,moments_coherent hp,r,
    add_comm]
  rfl

/-- Physical measurements on the thirteen selected ordinary sides, the coarse
east side, and the west sides of the two adjacent fine cells. -/
def registeredRead (p : ℕ) (e : EdgeData) : EdgeData where
  ordinary i := splitMoments p (registeredBoundary p e (canonicalSide i).1 (canonicalSide i).2)
  coarse := splitMoments p (registeredBoundary p e 0 .east)
  halves := (splitMoments p (registeredBoundary p e 1 .west),
             splitMoments p (registeredBoundary p e 3 .west))


/-- The indexed result evaluates all thirty-two physical side moments from
the registered scalar tensor families, with the horizontal spill retained. -/
theorem registeredRead_eq {p : ℕ} (hp : 4 ≤ p) (e : EdgeData) :
    registeredRead p e = CoupledTrace.readCoupled p (physicalReverse p)
      (fun v => CoupledTrace.leftHorizontalSpill (midpointSpill p v)) e := by
  have extData (x y : EdgeData) (ho : x.ordinary=y.ordinary) (hc : x.coarse=y.coarse)
      (hf : x.halves=y.halves) : x=y := by cases x; cases y; congr
  apply extData
  · funext i; exact ordinary_registered_moments hp e i
  · exact coarse_registered_moments hp e
  · exact fine_registered_moments hp e

theorem registered_read_floor {p : ℕ} (hp : 4 ≤ p) (e : EdgeData) :
    edgeSq e ≤ 1584 * edgeSq (registeredRead p e) := by
  rw [registeredRead_eq hp]
  have h := CoupledTrace.edge_recovery_of_coupling hp (physicalReverse p) (physicalReverse_bound hp)
    (fun v => CoupledTrace.leftHorizontalSpill (midpointSpill p v)) (κ := 16) (by norm_num)
    (fun v => (CoupledTrace.leftHorizontalSpill_sq _).le.trans (midpointSpill_bound hp v)) e
  norm_num at h
  exact h

/-- On the actual registered side, a unit coherent input at degree four
produces a positive ordinary moment even with all ordinary coefficients zero. -/
theorem horizontal_midpoint_witness :
    let e : EdgeData := ⟨fun _ => 0, (1,0), 0⟩
    ((registeredRead 4 e).ordinary 11).1 = 891/7072 ∧
    ((readTop 4 (physicalReverse 4) e).ordinary 11).1 = 0 := by
  dsimp only
  constructor
  · rw [registeredRead_eq (by decide)]
    change ((0 : Pair) + CoupledTrace.leftHorizontalSpill (midpointSpill 4 (1,0)) 11).1 = _
    simpa [CoupledTrace.leftHorizontalSpill] using midpointSpill_four
  · rfl

/-- Exactly the registered bubble indices on each square. -/
abbrev BubbleIndex (p : ℕ) := Fin 5 × { ij : Fin (p+2) × Fin (p+2) //
    2 ≤ ij.1.val ∧ 2 ≤ ij.2.val ∧ p-2 ≤ max ij.1.val ij.2.val }

def bubbleBoundary (p : ℕ) (c : BubbleIndex p → ℝ) (k : Fin 5) (s : Side) :
    DegreeEdgeTraceRepair.Halves :=
  DegreeEdgeTraceRepair.restrict (∑ i : BubbleIndex p,
    if i.1=k then c i • tensorTrace s (edgeMode i.2.val.1.val) (edgeMode i.2.val.2.val) else 0)

theorem bubbleBoundary_zero (p : ℕ) (c : BubbleIndex p → ℝ) (k : Fin 5) (s : Side) :
    bubbleBoundary p c k s = 0 := by
  have h (i : BubbleIndex p) := bubbleTensor_trace s i.2.property.1 i.2.property.2.1
  simp [bubbleBoundary,h]


/-- Offset in the registered affine coordinate `2t-k` for each coarse quarter. -/
def offset (upper : Bool) : ℝ := if upper then 1 else 0

def halfPolynomial (upper : Bool) (q : ℝ[X]) : ℝ[X] :=
  if upper then upperHalf q else lowerHalf q

def quarterNormal (p : ℕ) : ℝ[X] := (C 2*X-1)^(3*p)
def quarterTangent (upper : Bool) (q : ℝ[X]) : ℝ[X] := q.comp (C 2*X-C (offset upper))

/-- Actual oriented rectangle integral of a quarter gradient against a
whole-coarse-square curl. -/
def quarterWork (p : ℕ) (upper : Bool) (q normal tangent : ℝ[X]) : ℝ :=
  let a := quarterNormal p
  let b := quarterTangent upper q
  let k := offset upper
  pairOn (1/2) 1 a.derivative normal * pairOn (k/2) ((k+1)/2) b tangent.derivative -
    pairOn (1/2) 1 a normal.derivative * pairOn (k/2) ((k+1)/2) b.derivative tangent

private theorem halfPolynomial_eval (upper : Bool) (q : ℝ[X]) (x : ℝ) :
    (halfPolynomial upper q).eval x = q.eval (offset upper/2 + (1/2)*x) := by
  cases upper <;> simp [halfPolynomial,offset,lowerHalf,upperHalf,eval_comp]
  congr 1; ring

theorem quarter_pairOn (upper : Bool) (q t : ℝ[X]) :
    let k := offset upper
    pairOn (k/2) ((k+1)/2) (quarterTangent upper q) t =
      (1/2) * coarsePair q (halfPolynomial upper t) := by
  let k := offset upper
  let f (x : ℝ) := (quarterTangent upper q).eval x * t.eval x
  have cv := intervalIntegral.smul_integral_comp_add_mul (a := (0:ℝ)) (b := 1) f (1/2) (k/2)
  simp only [smul_eq_mul,mul_zero,add_zero,mul_one] at cv
  change (∫ x in k/2..(k+1)/2, f x) = _
  rw [show (k+1)/2=k/2+1/2 by ring,←cv]
  congr 1
  change (∫ x in (0:ℝ)..1,f (k/2 + (1/2)*x)) =
    ∫ x in (0:ℝ)..1,q.eval x * (halfPolynomial upper t).eval x
  apply intervalIntegral.integral_congr
  intro x _
  simp only [f,quarterTangent,eval_comp,eval_sub,eval_mul,eval_C,eval_X,halfPolynomial_eval]
  rw [show 2*(k/2+1/2*x)-offset upper=x by dsimp [k]; ring]

/-- Only the outer east trace contributes for a quarter tensor. The formula
keeps its complete affine restriction and the physical half-side Jacobian.
A global measuring stream vanishing at its east end has zero quarter work. -/
theorem quarter_work {p : ℕ} (hp : 4 ≤ p) (upper : Bool) (v : Pair) (normal tangent : ℝ[X]) :
    quarterWork p upper (coherentTrace p v) normal tangent =
      normal.eval 1 * ((1/2) * coarsePair (coherentTrace p v)
        (halfPolynomial upper tangent.derivative)) := by
  let k := offset upper
  let a := quarterNormal p
  let b := quarterTangent upper (coherentTrace p v)
  obtain ⟨q0,q1⟩ := coherent_zero_one hp v
  have ax : a.eval (1/2)=0 := by
    norm_num [a,quarterNormal,eval_pow,eval_sub,eval_mul,eval_C,eval_X,show 3*p≠0 by omega]
  have ay : a.eval 1=1 := by norm_num [a,quarterNormal]
  have b0 : b.eval (k/2)=0 := by
    simp only [b,quarterTangent,eval_comp,eval_sub,eval_mul,eval_C,eval_X]
    rw [show 2*(k/2)-offset upper=0 by dsimp [k]; ring,q0]
  have b1 : b.eval ((k+1)/2)=0 := by
    simp only [b,quarterTangent,eval_comp,eval_sub,eval_mul,eval_C,eval_X]
    rw [show 2*((k+1)/2)-offset upper=1 by dsimp [k]; ring,q1]
  have hn := pair_by_parts (1/2) 1 a normal
  have ht := pair_by_parts (k/2) ((k+1)/2) b tangent
  simp only [ax,ay,one_mul,zero_mul,sub_zero] at hn
  simp only [b0,b1,zero_mul,sub_zero] at ht
  have hq := quarter_pairOn upper (coherentTrace p v) tangent.derivative
  change pairOn (k/2) ((k+1)/2) b tangent.derivative = _ at hq
  change pairOn (1/2) 1 a.derivative normal * pairOn (k/2) ((k+1)/2) b tangent.derivative -
    pairOn (1/2) 1 a normal.derivative * pairOn (k/2) ((k+1)/2) b.derivative tangent = _
  rw [← hq,← hn,show pairOn (k/2) ((k+1)/2) b.derivative tangent =
    -pairOn (k/2) ((k+1)/2) b tangent.derivative by linarith only [ht]]
  ring


end
end Navier.RegisteredSchur.RegisteredTrace

/-- info: 'Navier.RegisteredSchur.RegisteredTrace.registered_read_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.RegisteredTrace.registered_read_floor

/-- info: 'Navier.RegisteredSchur.RegisteredTrace.registered_curl_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.RegisteredTrace.registered_curl_norm

/-- info: 'Navier.RegisteredSchur.RegisteredTrace.quarter_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.RegisteredTrace.quarter_work

/-- info: 'Navier.RegisteredSchur.RegisteredTrace.horizontal_midpoint_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.RegisteredTrace.horizontal_midpoint_witness
