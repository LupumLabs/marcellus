import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessExpansion
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalSpectralMass

/-! Degree-bounded normal power profiles for a single coarse trace. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.NativeShellTraceLift

noncomputable section

open Polynomial RangeCertificate PhysicalRTk PhysicalRTk.Analytic
open SelectedBand.WitnessFields
open RectangularSweep (Cell)
open RectangularSweep.Reflection (Glued edges)

private def traceTerms (coarse near far trace : ℚ[X]) : Cell → List ScalarTerm :=
  ![[(coarse,trace)], [(near,tracePull (some 0) trace)], [(far,tracePull (some 0) trace)],
    [(far,tracePull (some 1) trace)], [(near,tracePull (some 1) trace)]]

/-- The coarse polynomial remains intact. The two incident fine cells use restrictions of
the same tangential factor with identical normal profiles. -/
def coarseTerms (exponent : ℕ) (trace : ℚ[X]) : Cell → List ScalarTerm :=
  traceTerms (X^exponent) ((1-X)^exponent) 0 trace

theorem inherited_and_midpoint (exponent : ℕ) (trace : ℚ[X]) :
    sidePoly .east (coarseTerms exponent trace 0) = trace ∧
    sidePoly .west (coarseTerms exponent trace 1) = tracePull (some 0) trace ∧
    sidePoly .west (coarseTerms exponent trace 4) = tracePull (some 1) trace ∧
    sidePoly .north (coarseTerms exponent trace 1) =
      trace.eval (1/2) • (1-X)^exponent ∧
    sidePoly .south (coarseTerms exponent trace 4) = trace.eval (1/2) • (1-X)^exponent := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · change sidePoly .east [(X^exponent,trace)] = _
    simp [sidePoly,sideTerm]
  · change sidePoly .west [((1-X)^exponent,tracePull (some 0) trace)] = _
    simp [sidePoly,sideTerm]
  · change sidePoly .west [((1-X)^exponent,tracePull (some 1) trace)] = _
    simp [sidePoly,sideTerm]
  · change sidePoly .north [((1-X)^exponent,tracePull (some 0) trace)] = _
    norm_num [sidePoly,sideTerm,tracePull,eval_comp]
  · change sidePoly .south [((1-X)^exponent,tracePull (some 1) trace)] = _
    norm_num [sidePoly,sideTerm,tracePull,eval_comp]

private theorem reflected_degree : (1-X : ℚ[X]).natDegree ≤ 1 :=
  (natDegree_sub_le (1 : ℚ[X]) X).trans (by simp)

theorem midpoint_degree (exponent : ℕ) (trace : ℚ[X]) :
    (sidePoly .north (coarseTerms exponent trace 1)).natDegree ≤ exponent := by
  rw [(inherited_and_midpoint exponent trace).2.2.2.1]
  exact (natDegree_smul_le ..).trans (by simpa using natDegree_pow_le_of_le exponent reflected_degree)

private theorem realEval_rat (trace : ℚ[X]) (t : ℚ) : realEval trace (t : ℝ) = ((trace.eval t : ℚ) : ℝ) :=
  eval_map_apply (f := algebraMap ℚ ℝ) t

private theorem trace_value (coarse near far trace : ℚ[X]) (c : Cell) (z : ℂ) :
    (termsState (traceTerms coarse near far trace) c).val z =
      (![fun x y => realEval coarse x*realEval trace y,
        fun x y => realEval near x*realEval trace (y/2),
        fun x y => realEval far x*realEval trace (y/2),
        fun x y => realEval far x*realEval trace ((1+y)/2),
        fun x y => realEval near x*realEval trace ((1+y)/2)] : Cell → ℝ → ℝ → ℝ)
        c (locX c z) (locY c z) := by
  rw [termsState_value]
  fin_cases c <;> simp [traceTerms, termsValue, tracePull_eval]

private structure Endpoints (coarse near far : ℚ[X]) : Prop where
  west : coarse.eval 0 = 0
  coarseEast : coarse.eval 1 = 1
  nearWest : near.eval 0 = 1
  seam : near.eval 1 = far.eval 0
  east : far.eval 1 = 0

private theorem trace_glued {coarse near far trace : ℚ[X]} (h : Endpoints coarse near far)
    (h₀ : trace.eval 0 = 0) (h₁ : trace.eval 1 = 0) :
    termsState (traceTerms coarse near far trace) ∈ Glued := by
  let u := termsState (traceTerms coarse near far trace)
  have htrace₀ : realEval trace 0 = 0 := by simpa [h₀] using realEval_rat trace 0
  have htrace₁ : realEval trace 1 = 0 := by simpa [h₁] using realEval_rat trace 1
  have hwest : realEval coarse 0 = 0 := by simpa [h.west] using realEval_rat coarse 0
  have hcoarse : realEval coarse 1 = 1 := by simpa [h.coarseEast] using realEval_rat coarse 1
  have hnear : realEval near 0 = 1 := by simpa [h.nearWest] using realEval_rat near 0
  have hseam : realEval near 1 = realEval far 0 := by
    simpa using (realEval_rat near 1).trans ((congrArg ((↑) : ℚ → ℝ) h.seam).trans (realEval_rat far 0).symm)
  have heast : realEval far 1 = 0 := by simpa [h.east] using realEval_rat far 1
  intro t _ edge
  let v (c : Cell) (x y : ℝ) := (u c).val ⟨x,y⟩
  have hvalues : edges t edge u =
      (![v 0 0 t, v 0 t 0, v 0 t 1, v 1 (1+t/2) 0, v 2 (3/2+t/2) 0,
        v 2 2 (t/2), v 3 2 (1/2+t/2), v 3 (3/2+t/2) 1, v 4 (1+t/2) 1,
        v 0 1 (t/2)-v 1 1 (t/2), v 0 1 (1/2+t/2)-v 4 1 (1/2+t/2),
        v 1 (3/2) (t/2)-v 2 (3/2) (t/2), v 2 (3/2+t/2) (1/2)-v 3 (3/2+t/2) (1/2),
        v 3 (3/2) (1/2+t/2)-v 4 (3/2) (1/2+t/2), v 1 (1+t/2) (1/2)-v 4 (1+t/2) (1/2)] :
        Fin 15 → ℝ) edge := by
    fin_cases edge <;> rfl
  change edges t edge u = 0
  rw [hvalues]
  fin_cases edge <;> simp [v, u, trace_value, locX, locY, RectangularSweep.Reflection.square] <;>
    ring_nf <;> simp [htrace₀,htrace₁,hwest,hcoarse,hnear,hseam,heast] <;> ring

private theorem tracePull_degree (j : ℕ) (trace : ℚ[X]) :
    (tracePull (some j) trace).natDegree ≤ trace.natDegree := by
  apply natDegree_comp_le.trans
  have h : (C (1/2 : ℚ)*X + C ((j : ℚ)/2)).natDegree ≤ 1 := by
    simpa only [natDegree_add_C] using (natDegree_C_mul_le (1/2 : ℚ) X).trans natDegree_X_le
  exact (Nat.mul_le_mul_left _ h).trans (by simp)

private theorem trace_bounded {k : ℕ} {coarse near far trace : ℚ[X]}
    (hc : coarse.natDegree < k+2) (hn : near.natDegree < k+2) (hf : far.natDegree < k+2)
    (htrace : trace.natDegree < k+2) (c : Cell) : TermsBounded k (traceTerms coarse near far trace c) := by
  have hp (j : ℕ) : (tracePull (some j) trace).natDegree < k+2 := (tracePull_degree j trace).trans_lt htrace
  fin_cases c <;> simp [traceTerms, TermsBounded, hc, hn, hf, hp, htrace]

private theorem trace_native {k : ℕ} {coarse near far trace : ℚ[X]}
    (hc : coarse.natDegree < k+2) (hn : near.natDegree < k+2) (hf : far.natDegree < k+2)
    (htrace : trace.natDegree < k+2) (h : Endpoints coarse near far)
    (h₀ : trace.eval 0 = 0) (h₁ : trace.eval 1 = 0) :
    field (rotCoeff k (traceTerms coarse near far trace)) ∈ nativeSpace k := by
  refine ⟨⟨_,rfl⟩, ?_⟩
  rw [field_rotCoeff k _ (trace_bounded hc hn hf htrace)]
  exact RectangularSweep.WeakSpace.gluedCurlClosure_le_weakKernel
    ((Glued.map RectangularSweep.Reflection.field).le_topologicalClosure
      ⟨_, trace_glued h h₀ h₁, rfl⟩)

/-- A single admissible coarse trace with either of the degree-bounded power profiles
rotates to an actual native field in the original five-cell trial space. -/
theorem coarse_native {k exponent : ℕ} (hexp : 0 < exponent) (hcap : exponent < k+2)
    {trace : ℚ[X]} (htrace : trace.natDegree < k+2) (h₀ : trace.eval 0 = 0) (h₁ : trace.eval 1 = 0) :
    field (rotCoeff k (coarseTerms exponent trace)) ∈ nativeSpace k := by
  refine trace_native (by simpa using hcap) ?_ (by simp) htrace ?_ h₀ h₁
  · exact (natDegree_pow_le_of_le exponent reflected_degree).trans_lt (by simpa using hcap)
  · constructor <;> simp [hexp.ne']

/-- The endpoint-zero top trace `L_(k+1) - L_(k-1)` for `k ≥ 1`. -/
def terminalTrace (k : ℕ) : ℚ[X] := (2 : ℚ) • bubblePolynomial (k-1)

theorem terminalTrace_formula {k : ℕ} (hk : 0 < k) :
    terminalTrace k = packetPolynomial (k+1)-packetPolynomial (k-1) := by
  norm_num [terminalTrace,bubblePolynomial,smul_smul,show k-1+2 = k+1 by omega]

theorem terminalTrace_derivative {k : ℕ} (hk : 0 < k) :
    (terminalTrace k).derivative = C (2*(2*(k : ℚ)+1)) * packetPolynomial k := by
  have h := packet_derivative_difference (k-1)
  rw [show k-1+2 = k+1 by omega, show k-1+1 = k by omega] at h
  rw [terminalTrace_formula hk,derivative_sub,h,add_sub_cancel_left]
  congr 2
  rw [Nat.cast_sub (by omega : 1 ≤ k)]
  push_cast
  ring

/-- Exponent `k` gives the coarse degree-reduction lift. -/
theorem terminal_native {k exponent : ℕ} (hk : 0 < k) (hexp : 0 < exponent) (hcap : exponent ≤ k+1) :
    field (rotCoeff k (coarseTerms exponent (terminalTrace k))) ∈ nativeSpace k := by
  apply coarse_native hexp (by omega)
  · unfold terminalTrace
    exact (natDegree_smul_le ..).trans_lt (bubblePolynomial_degree k ⟨k-1,by omega⟩)
  · simp [terminalTrace]
  · simp [terminalTrace]

/-- The native Riesz test uses the restriction of `(2-x)^(k+1)` on the entire
right block, including the two rightmost cells. -/
def nativeRieszTestTerms (k : ℕ) : Cell → List ScalarTerm :=
  traceTerms (X^(k+1)) ((1-(1/2 : ℚ) • X)^(k+1))
    (((1/2 : ℚ) • (1-X))^(k+1)) (terminalTrace k)

private theorem nativeRieszTest_degrees {k : ℕ} (hk : 0 < k) :
    (X^(k+1) : ℚ[X]).natDegree < k+2 ∧
    ((1-(1/2 : ℚ) • X)^(k+1) : ℚ[X]).natDegree < k+2 ∧
    (((1/2 : ℚ) • (1-X))^(k+1) : ℚ[X]).natDegree < k+2 ∧
    (terminalTrace k).natDegree < k+2 := by
  have hn : (1-(1/2 : ℚ) • X : ℚ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le ..).trans (max_le (by simp) ((natDegree_smul_le ..).trans natDegree_X_le))
  have hf : (((1/2 : ℚ) • (1-X)) : ℚ[X]).natDegree ≤ 1 :=
    (natDegree_smul_le ..).trans reflected_degree
  refine ⟨by simp, (natDegree_pow_le_of_le (k+1) hn).trans_lt (by simp),
    (natDegree_pow_le_of_le (k+1) hf).trans_lt (by simp), ?_⟩
  exact (natDegree_smul_le ..).trans_lt (bubblePolynomial_degree k ⟨k-1,by omega⟩)

theorem nativeRieszTest_bounded {k : ℕ} (hk : 0 < k) (c : Cell) :
    TermsBounded k (nativeRieszTestTerms k c) := by
  obtain ⟨hc,hn,hf,ht⟩ := nativeRieszTest_degrees hk
  exact trace_bounded hc hn hf ht c

theorem nativeRieszTest_mem {k : ℕ} (hk : 0 < k) :
    field (rotCoeff k (nativeRieszTestTerms k)) ∈ nativeSpace k := by
  obtain ⟨hc,hn,hf,ht⟩ := nativeRieszTest_degrees hk
  refine trace_native hc hn hf ht ?_ (by simp [terminalTrace]) (by simp [terminalTrace])
  constructor <;> norm_num [eval_pow, smul_eq_mul]

open DirectionalSpectralMass (coarseTopRiesz coarseTopSlot coarseTopRiesz_pair)

/-- The conforming power test has unit top scalar trace on the intact coarse cell.
Its load is in the physical Riesz normalization. -/
theorem nativeRieszTest_pair {k : ℕ} (hk : 0 < k) :
    inner ℝ (coarseTopRiesz k) (field (rotCoeff k (nativeRieszTestTerms k))) =
      2*Real.sqrt (2*(k:ℝ)+1) := by
  let P : ℚ[X] := X^(k+1)
  let m : ℚ := 2*(2*(k:ℚ)+1)
  have hrow (i : Fin (k+2)) : rotCoeff k (nativeRieszTestTerms k) (coarseTopSlot k i) =
      residualCoordinate i P * m := by
    have hscale : five.hy (rk (0 : Cell)) = 1 := rfl
    have hderiv : residualCoordinate k (terminalTrace k).derivative = m := by
      rw [terminalTrace_derivative hk, ← smul_eq_C_mul, map_smul, residualCoordinate_mode,
        if_pos rfl,smul_eq_mul,mul_one]
    simp [rotCoeff,nativeRieszTestTerms,traceTerms,coarseTopSlot,localRotCoeff,hscale,hderiv,P]
  have hsum : (∑ i : Fin (k+2), residualCoordinate i P) = 1 := by
    have hs := congrArg (Polynomial.eval 1) (coordinate_synthesis (k+2) P (by simp [P]))
    simpa only [P, eval_finsetSum, eval_smul, packetPolynomial_eval_one, smul_eq_mul,
      mul_one, eval_pow, eval_X, one_pow] using hs
  have hsum' : (∑ i : Fin (k+2), (residualCoordinate i P : ℝ)) = 1 := by exact_mod_cast hsum
  rw [field, coarseTopRiesz_pair, ← Finset.sum_div]
  simp_rw [hrow, Rat.cast_mul]
  rw [← Finset.sum_mul, hsum', one_mul]
  dsimp [m]
  push_cast
  have h : 0 < (2*(k:ℝ)+1) := by positivity
  apply (div_eq_iff (Real.sqrt_pos.mpr h).ne').mpr
  nlinarith only [Real.sq_sqrt h.le]

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.NativeShellTraceLift
