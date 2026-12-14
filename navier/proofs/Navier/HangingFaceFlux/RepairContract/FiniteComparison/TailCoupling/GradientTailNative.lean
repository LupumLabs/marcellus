import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.GradientTailGeometry
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessExpansion
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.CompactKernel

/-! Reading exact polynomial divergence and normal trace data from the native row kernel. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.GradientTailNative

noncomputable section
open Polynomial Matrix Finset RangeCertificate RectangularSweep PhysicalRTk PhysicalRTk.Analytic
open RectangularSweep.RT0Weak (weakKernel)
open SelectedBand.WitnessFields
open GradientTailGeometry
open RectangularSweep.Reflection (square)

private theorem alg_rat (q : ℚ) : (algebraMap ℚ ℝ) q = (q : ℝ) := rfl

private theorem row_zero {k : ℕ} (x : Slot k → ℝ) (hx : evaluate k x ∈ weakKernel)
    (r : PhysicalRTk.Row) (hr : r ∈ nativeRows five k) :
    ∑ s, x s * (rowValue five k r ((legendreToPadded k).col s) : ℝ) = 0 := by
  obtain ⟨j,hj⟩ := List.get_of_mem hr
  let i := (rawRowIndex k).symm j
  have h := congrFun ((compactNativeMatrix_exact k x).2 hx) i
  have hr' : rawNativeRow k i = r := by
    change (nativeRows five k).get ((rawRowIndex k) ((rawRowIndex k).symm j)) = r
    rw [Equiv.apply_symm_apply]; exact hj
  simpa only [mulVec,dotProduct,Matrix.map_apply,compactNativeMatrix_entry,hr',Rat.coe_castHom,
    Pi.zero_apply,mul_comm] using h

private theorem native_edge_mem {k : ℕ} (f : Fin 15) (m : Fin (k+1)) :
    (packetEdge f).row m ∈ nativeRows five k := by
  have hm : m.val ≤ k := by omega
  fin_cases f <;> simp [packetEdge, NativeEdge.row, nativeRows,divRows,vtraceRows,htraceRows,
    normalRows, five, hm]

/-- All fifteen vector edge residual polynomials, including the two hanging halves, vanish
identically for the genuine weak kernel. Coefficients are allowed to be arbitrary real numbers. -/
theorem edge_polynomial_zero {k : ℕ} (x : Slot k → ℝ) (hx : evaluate k x ∈ weakKernel) (f : Fin 15) :
    ∑ s, x s • (((packetEdge f).polynomial s).map (algebraMap ℚ ℝ)) = 0 := by
  ext m
  simp only [finsetSum_coeff,coeff_smul,smul_eq_mul,coeff_map,coeff_zero,alg_rat]
  by_cases hm : m < k+1
  · have h := row_zero x hx ((packetEdge f).row m) (native_edge_mem f ⟨m,hm⟩)
    simpa only [NativeEdge.column (packetEdge f) _ (⟨m,hm⟩ : Fin (k+1))] using h
  · refine Finset.sum_eq_zero fun s _ => ?_
    rw [coeff_eq_zero_of_natDegree_lt (((packetEdge f).polynomial_degree s).trans_le (by omega)),
      Rat.cast_zero, mul_zero]

private theorem leg_cast (j : ℕ) : (packetPolynomial j).map (algebraMap ℚ ℝ) = leg j := by
  simp [leg,DegreeEdgeTraceRepair.mode,packetPolynomial,smul_eq_C_mul]

private theorem rk_inj : Function.Injective rk := by
  intro c d h
  fin_cases c <;> fin_cases d <;> first | rfl | contradiction

private theorem eval_cast (P : ℚ[X]) (t : ℚ) :
    (((P.eval t):ℚ):ℝ) = (P.map (algebraMap ℚ ℝ)).eval (t:ℝ) := by
  simpa using (eval_map_apply (p := P) (algebraMap ℚ ℝ) t).symm

/-- On a fixed physical cell the evaluated axial trial coordinates agree with the
complete local normal polynomial used in the compact matrix. -/
private theorem normal_synthesis {k : ℕ} (x : Slot k → ℝ) (c : Cell) (t : ℚ) :
    ∑ s, x s • ((((tensorX s (rk c) 0).eval t) • tensorY s 0).map (algebraMap ℚ ℝ)) =
      tracePoly (axialX x c) (t:ℝ) := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
  · rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_prod_type,tensorX,tensorY,componentNumber,degrees,true_and,
      if_true,reduceCtorEq,ite_false,eval_zero,Polynomial.map_zero,smul_zero,
      Finset.sum_const_zero,add_zero,smul_eq_C_mul,Polynomial.map_mul,map_C,alg_rat,eval_cast,leg_cast,
      tracePoly,axialX,eval_finsetSum,eval_mul,eval_C]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp [map_mul, mul_assoc]
  · intro d _ hd
    have h : rk c ≠ rk d := fun hh => hd (rk_inj hh).symm
    apply Finset.sum_eq_zero
    intro b _
    simp [tensorX,h]
  · simp

private def idx (c : Cell) : Fin 5 := ⟨rk c,rk_lt c⟩

private def pullR : Option ℕ → ℝ[X] →ₗ[ℝ] ℝ[X]
  | none => LinearMap.id
  | some j => {
    toFun := fun q => q.comp (C (1/2)*X+C ((j:ℝ)/2))
    map_add' := fun _ _ => add_comp
    map_smul' := fun _ _ => smul_comp _ _ _ }

private theorem pull_cast (h : Option ℕ) (v : ℚ) (P : ℚ[X]) :
    (v • tracePull h P).map (algebraMap ℚ ℝ) = pullR h ((v • P).map (algebraMap ℚ ℝ)) := by
  cases h <;> simp [pullR, tracePull, smul_eq_C_mul, mul_comp, C_comp, map_comp]

private theorem pull_lower (P : ℝ[X]) : pullR (some 0) P = (DegreeEdgeTraceRepair.restrict P).1 := by
  simp [pullR,DegreeEdgeTraceRepair.restrict,lowerHalf]

private theorem pull_upper (P : ℝ[X]) : pullR (some 1) P = (DegreeEdgeTraceRepair.restrict P).2 := by
  change P.comp _ = P.comp _
  congr 1
  norm_num
  ring

/-- Recover the exact real normal trace polynomials on the three exterior and four interior
vertical segments of the intact patch. -/
theorem normal_of_weak {k : ℕ} (x : Slot k → ℝ) (hx : evaluate k x ∈ weakKernel) :
    VerticalGluing (axialX x) := by
  have west (c : Cell) (f : Fin 15) (he : packetEdge f = .normal (idx c) .west) :
      tracePoly (axialX x c) 0 = 0 := by
    have h := edge_polynomial_zero x hx f
    rw [he] at h
    simpa only [NativeEdge.polynomial,idx,normal_synthesis x c 0,Rat.cast_zero] using h
  have east (c : Cell) (f : Fin 15) (he : packetEdge f = .normal (idx c) .east) :
      tracePoly (axialX x c) 1 = 0 := by
    have h := edge_polynomial_zero x hx f
    rw [he] at h
    simpa only [NativeEdge.polynomial,idx,normal_synthesis x c 1,Rat.cast_one] using h
  have vert (l r : Cell) (h : Option ℕ) (f : Fin 15) (hne : idx l ≠ idx r)
      (he : packetEdge f = .vertical (idx l) (idx r) h hne) :
      pullR h (tracePoly (axialX x l) 1) = tracePoly (axialX x r) 0 := by
    have e := edge_polynomial_zero x hx f
    rw [he] at e
    simp only [NativeEdge.polynomial,idx,Polynomial.map_sub,smul_sub,Finset.sum_sub_distrib,
      pull_cast,← map_smul,← map_sum,normal_synthesis,Rat.cast_zero,Rat.cast_one] at e
    exact sub_eq_zero.mp e
  refine ⟨west 0 0 rfl,east 2 5 rfl,east 3 8 rfl,vert 1 2 none 9 (by decide) rfl,
    vert 4 3 none 10 (by decide) rfl,?_,?_⟩
  · exact (vert 0 1 (some 0) 13 (by decide) rfl).symm.trans (pull_lower _)
  · exact (vert 0 4 (some 1) 14 (by decide) rfl).symm.trans (pull_upper _)

/-- Axial monomial polynomial at vertical index b of the reference-coordinate
divergence of one physical tensor column. -/
private def divP {k : ℕ} (r : Fin 5) (b : ℕ) (s : Slot k) : ℚ[X] :=
  C ((tensorY s 0).coeff b) * (tensorX s r 0).derivative +
    C ((tensorY s 1).derivative.coeff b) * tensorX s r 1

private theorem divP_degree {k : ℕ} (r : Fin 5) (b : ℕ) (s : Slot k) :
    (divP r b s).natDegree < k+1 := by
  have hx := tensorX_degree s r 0
  have hd := natDegree_derivative_le (tensorX s r 0)
  have hy := tensorX_tangential_degree s r
  apply Nat.lt_succ_of_le
  apply (natDegree_add_le ..).trans
  apply max_le
  · exact (natDegree_C_mul_le ..).trans (by omega)
  · exact (natDegree_C_mul_le ..).trans (by omega)

private theorem divP_late {k : ℕ} (r : Fin 5) (b : ℕ) (hb : k+1 ≤ b) (s : Slot k) :
    divP r b s = 0 := by
  have h₀ := tensorY_tangential_degree s
  have h₁ := tensorY_degree s 1
  have h₂ := natDegree_derivative_le (tensorY s 1)
  simp [divP, coeff_eq_zero_of_natDegree_lt (show (tensorY s 0).natDegree < b by omega),
    coeff_eq_zero_of_natDegree_lt (show (tensorY s 1).derivative.natDegree < b by omega)]

/-- Every axial polynomial slice of the real five-cell divergence vanishes for a
weak-kernel field, with both physical derivative scales inherited from the compact rows. -/
private theorem divergence_slice_zero {k : ℕ} (x : Slot k → ℝ) (hx : evaluate k x ∈ weakKernel)
    (c : Cell) (b : ℕ) : ∑ s, x s • ((divP (idx c) b s).map (algebraMap ℚ ℝ)) = 0 := by
  by_cases hb : b < k+1
  · ext a
    simp only [finsetSum_coeff,coeff_smul,smul_eq_mul,coeff_map,coeff_zero,alg_rat]
    by_cases ha : a < k+1
    · have sides : five.hx (rk c) = five.hy (rk c) := by
        apply Rat.cast_injective (α := ℝ)
        rw [← side_hx,← side_hy]
      have nonzero : five.hx (rk c) ≠ 0 := by
        intro h
        have e := side_hx c
        rw [h,Rat.cast_zero] at e
        exact (square c).side_pos.ne' e
      have col (s : Slot k) : (divP (idx c) b s).coeff a =
          five.hx (rk c)*rowValue five k (.div (rk c) a b) ((legendreToPadded k).col s) := by
        have v := div_column s (idx c) (⟨a,ha⟩ : Fin (k+1)) (⟨b,hb⟩ : Fin (k+1))
        dsimp only [idx] at v
        rw [v]
        simp only [divP,coeff_add,coeff_C_mul,idx]
        rw [← sides]
        field_simp [nonzero]
      simp only [col,Rat.cast_mul]
      calc
        _ = (five.hx (rk c):ℝ) * ∑ s, x s *
            (rowValue five k (.div (rk c) a b) ((legendreToPadded k).col s):ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [row_zero x hx _ (div_mem_nativeRows _ _ _ (rk_lt c) ha hb),mul_zero]
    · refine Finset.sum_eq_zero fun s _ => ?_
      rw [coeff_eq_zero_of_natDegree_lt ((divP_degree (idx c) b s).trans_le (by omega)),
        Rat.cast_zero,mul_zero]
  · simp [divP_late _ _ (by omega : k+1 ≤ b)]

private theorem div_synthesis {k : ℕ} (x : Slot k → ℝ) (c : Cell) (u : ℝ) (b : ℕ) :
    (tracePoly (fun j => (axialX x c j).derivative) u +
      (tracePoly (axialY x c) u).derivative).coeff b =
      (∑ s, x s • ((divP (idx c) b s).map (algebraMap ℚ ℝ))).eval u := by
  classical
  have pm j : (algebraMap ℚ ℝ) ((packetPolynomial j).coeff b) = (leg j).coeff b := by
    rw [← leg_cast,coeff_map]
  have pd j : (algebraMap ℚ ℝ) ((packetPolynomial j).derivative.coeff b) = (leg j).derivative.coeff b := by
    rw [← leg_cast,derivative_map,coeff_map]
  rw [eval_finsetSum,Fintype.sum_prod_type,Finset.sum_eq_single c]
  · rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_prod_type,divP,idx,tensorX,tensorY,componentNumber,degrees,
      true_and,if_true,reduceCtorEq,ite_false,coeff_zero,derivative_zero,Polynomial.C_0,
      mul_zero,add_zero,zero_add,Polynomial.map_mul,map_C,eval_mul,eval_C,pm,pd,
      ← derivative_map,leg_cast,tracePoly,axialX,axialY,coeff_add,finsetSum_coeff,
      derivative_sum,derivative_smul,coeff_smul,eval_finsetSum,eval_smul,smul_eq_mul,Finset.sum_mul]
    apply congrArg₂ (·+·)
    all_goals
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · intro d _ hd
    have h : rk c ≠ rk d := fun e => hd (rk_inj e).symm
    exact Finset.sum_eq_zero fun j _ => by simp [divP,idx,tensorX,h]
  · simp

theorem divergence_of_weak {k : ℕ} (x : Slot k → ℝ) (hx : evaluate k x ∈ weakKernel) :
    DivergenceFree x := by
  intro c u
  ext b
  rw [div_synthesis x c u b,divergence_slice_zero x hx c b,eval_zero,coeff_zero]

/-- The actual projected Riesz vector has the registered signed pairing at every order.
No spectral, scalar reconstruction or numerical premise is required. -/
theorem native_pair (k : ℕ) :
    let n := (nativeSpace k).starProjection (DirectionalSpectralMass.coarseTopRiesz k)
    inner ℝ ((SelectedBand.FiveCell.trial k)ᗮ.starProjection (DirectionalSpectralMass.centeredCutoff n))
        (Complex.I • n) =
      ((k:ℝ)+1)*(1-(1/4:ℝ)^(k+1))/(16*(4*((k:ℝ)+1)^2-1))*‖n‖^4 := by
  let n := (nativeSpace k).starProjection (DirectionalSpectralMass.coarseTopRiesz k)
  have hn : n ∈ nativeSpace k := (nativeSpace k).starProjection_apply_mem _
  obtain ⟨x,hr⟩ := hn.1
  have hw : evaluate k x ∈ weakKernel := hr ▸ hn.2
  exact native_normal_pair_energy x hr (divergence_of_weak x hw) (normal_of_weak x hw)

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.GradientTailNative
