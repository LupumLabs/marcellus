import Mathlib.Algebra.Polynomial.Sequence
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.FiveCell
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.CoordinateEdge
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.Metric

/-! The exact exterior row of multiplication by the physical coordinate window on the
intact five-cell Raviart–Thomas trial space. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WeightedPatch

noncomputable section
open MeasureTheory Polynomial PhysicalRTk RangeCertificate RectangularSweep FiveCell
open RectangularSweep.Reflection (square)

local instance (k : ℕ) : FiniteDimensional ℝ (trial k) := LinearMap.finiteDimensional_range _
local instance (k : ℕ) : FiniteDimensional ℝ (nativeQuotient k) := Submodule.finiteDimensional_inf_left _ _

private def width (c : Cell) : ℚ := if c = 0 then 1 else 1/2
private def bottom (c : Cell) : ℚ := if c.val < 3 then 0 else 1/2

private theorem coords (c : Cell) : (width c : ℝ) = (square c).side ∧
    (bottom c : ℝ) = (square c).bottom := by
  fin_cases c <;> norm_num [width, bottom, square]

private def cap {k : ℕ} : Component k → ℕ
  | .inl _ => k
  | .inr _ => k+1

private theorem degree_cap {k : ℕ} (d : Component k) : (degrees d).2 ≤ cap d ∧ k ≤ cap d := by
  rcases d with ⟨a,b⟩ | ⟨a,b⟩ <;> simp only [degrees,cap] <;> have := b.isLt <;> omega

/-- Raise just the vertical index into the next full trial order. -/
def bump {k : ℕ} (s : Slot k) : Slot (k+1) :=
  (s.1, match s.2 with
    | .inl (a,b) => .inl (a.castSucc,b.succ)
    | .inr (a,b) => .inr (a.castSucc,b.succ))

private theorem bump_injective (k : ℕ) : Function.Injective (@bump k) := by
  rintro ⟨c,⟨a,b⟩|⟨a,b⟩⟩ ⟨d,⟨e,f⟩|⟨e,f⟩⟩ <;> simp [bump]

private theorem bump_data {k : ℕ} (s : Slot k) :
    degrees (bump s).2 = ((degrees s.2).1,(degrees s.2).2+1) ∧
    componentAxis (bump s).2 = componentAxis s.2 := by
  rcases s with ⟨c,⟨a,b⟩|⟨a,b⟩⟩ <;> exact ⟨rfl,rfl⟩

/-- Signed edge coefficient for the registered reflected Legendre convention. -/
def coeff {k : ℕ} (s : Slot k) : ℚ :=
  if (degrees s.2).2 = cap s.2 then CoordinateEdge.edge (-width s.1) (degrees s.2).2 else 0

private def remainder {k : ℕ} (s : Slot k) : ℚ[X] :=
  CoordinateEdge.window (bottom s.1+width s.1) (-width s.1) * legendre (degrees s.2).2 -
    C (coeff s)*legendre ((degrees s.2).2+1)

private theorem remainder_cap {k : ℕ} (s : Slot k) : (remainder s).natDegree ≤ cap s.2 := by
  unfold remainder coeff
  split
  next h => exact (CoordinateEdge.remainder_degree _ _ _).trans h.le
  next h =>
    simp only [C_0, zero_mul, sub_zero]
    have hw : (CoordinateEdge.window (bottom s.1+width s.1) (-width s.1)).natDegree ≤ 1 := by
      unfold CoordinateEdge.window
      apply (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact (natDegree_C_mul_le _ _).trans (by simp)
    exact natDegree_mul_le.trans ((add_le_add hw (natDegree_legendre _).le).trans
      (by have := (degree_cap s.2).1; omega))

private def seq : Polynomial.Sequence ℝ where
  elems' n := (legendre n).map (algebraMap ℚ ℝ)
  degree_eq' n := by
    rw [degree_map_eq_of_injective (algebraMap ℚ ℝ).injective, degree_eq_natDegree, natDegree_legendre]
    intro h
    have hm := shiftedLegendre_norm n
    rw [h,zero_mul] at hm
    simp [Navier.Semantics.FreeSurfacePolynomial.moment] at hm
    linarith [Nat.cast_nonneg (α := ℚ) n]

private def fn {k : ℕ} (c : Cell) (d : Component k) (p : ℝ[X]) (z : ℂ) : ℂ :=
  (mode (degrees d).1 ((z.re-(square c).left)/(square c).side) *
    p.eval (1-(z.im-(square c).bottom)/(square c).side)) • componentAxis d

private theorem fn_mem {k : ℕ} (c : Cell) (d : Component k) (p : ℝ[X]) :
    MemLp (fn c d p) 2 (volume.restrict (square c).cell) := by
  have hc : Continuous (fn c d p) := by
    unfold fn mode
    apply Continuous.smul _ continuous_const
    exact Continuous.mul (Polynomial.continuous _ |>.comp (by fun_prop)) (p.continuous.comp (by fun_prop))
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
    ((square c).integrable_cell (hc.norm.pow 2).continuousOn)

private def fibre {k : ℕ} (s : Slot k) (p : ℝ[X]) : PatchField :=
  WithLp.toLp 2 fun c => if c = s.1 then (fn_mem c s.2 p).toLp _ else 0

private theorem fibre_on {k : ℕ} (s : Slot k) (p : ℝ[X]) :
    ⇑(fibre s p s.1) =ᵐ[volume.restrict (square s.1).cell] fn s.1 s.2 p := by
  simpa [fibre] using (fn_mem s.1 s.2 p).coeFn_toLp

private theorem fibre_off {k : ℕ} (s : Slot k) (c : Cell) (h : c ≠ s.1) (p : ℝ[X]) :
    fibre s p c = 0 := by simp [fibre,h]

private def fibreLinear {k : ℕ} (s : Slot k) : ℝ[X] →ₗ[ℝ] PatchField where
  toFun := fibre s
  map_add' p q := by
    apply PiLp.ext
    intro c
    rw [PiLp.add_apply]
    by_cases hc : c = s.1
    · subst c
      apply Lp.ext
      filter_upwards [fibre_on s (p+q),fibre_on s p,fibre_on s q,
        Lp.coeFn_add (fibre s p s.1) (fibre s q s.1)] with z hpq hp hq hh
      rw [hpq,hh,Pi.add_apply,hp,hq]
      simp [fn,mul_add,add_smul]
    · simp [fibre_off s c hc]
  map_smul' r p := by
    apply PiLp.ext
    intro c
    rw [PiLp.smul_apply]
    by_cases hc : c = s.1
    · subst c
      apply Lp.ext
      filter_upwards [fibre_on s (r•p),fibre_on s p,Lp.coeFn_smul r (fibre s p s.1)] with z hrp hp hh
      simp only [RingHom.id_apply]
      rw [hrp,hh,Pi.smul_apply,hp]
      simp [fn,eval_smul,mul_left_comm,mul_assoc]
    · simp [fibre_off s c hc]

private theorem basis_mem {k : ℕ} (s : Slot k) : basisField s ∈ trial k := by
  refine ⟨Pi.single s 1,?_⟩
  rw [evaluate,Fintype.linearCombination_apply_single,one_smul]

private theorem fibre_basis {k : ℕ} (s t : Slot k) {n : ℕ} (hc : t.1 = s.1)
    (hd : degrees t.2 = ((degrees s.2).1,n)) (ha : componentAxis t.2 = componentAxis s.2) :
    fibre s (seq n) = basisField t := by
  apply PiLp.ext
  intro c
  by_cases h : c = s.1
  · subst c
    apply Lp.ext
    have ht := basisField_on_cell t
    rw [hc] at ht
    filter_upwards [fibre_on s (seq n),ht] with z hp hq
    rw [hp,hq]
    simp [fn,cellMode,hd,ha,seq,mode]
  · rw [fibre_off _ _ h,basisField_off_cell _ (hc ▸ h)]

private theorem fibre_mem {k : ℕ} (s : Slot k) (p : ℝ[X]) (hp : p.natDegree ≤ cap s.2) :
    fibre s p ∈ trial k := by
  change p ∈ (trial k).comap (fibreLinear s)
  apply (show degreeLE ℝ (cap s.2) ≤ (trial k).comap (fibreLinear s) from ?_)
    (mem_degreeLE.mpr (degree_le_of_natDegree_le hp))
  rw [← seq.span_degreeLE (fun i _ => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (seq.ne_zero i)))]
  apply Submodule.span_le.mpr
  rintro _ ⟨n,hn,rfl⟩
  change fibre s (seq n) ∈ trial k
  rcases s with ⟨c,⟨a,b⟩|⟨a,b⟩⟩
  · let t : Slot k := (c,.inl (a,⟨n,by change n ≤ k at hn; omega⟩))
    rw [fibre_basis (c,.inl (a,b)) t (n := n) rfl rfl rfl]
    exact basis_mem _
  · let t : Slot k := (c,.inr (a,⟨n,by change n ≤ k+1 at hn; omega⟩))
    rw [fibre_basis (c,.inr (a,b)) t (n := n) rfl rfl rfl]
    exact basis_mem _

private theorem window_eval (c : Cell) (z : ℂ) :
    ((CoordinateEdge.window (bottom c+width c) (-width c)).map (algebraMap ℚ ℝ)).eval
      (1-(z.im-(square c).bottom)/(square c).side) = (1+z.im)/2 := by
  simp [CoordinateEdge.window, (coords c).1,(coords c).2]
  field_simp [(square c).side_pos.ne']
  ring

/-- The crop of one physical slot leaves exactly its signed raised terminal row. -/
theorem column_remainder {k : ℕ} (s : Slot k) :
    cutoff (basisField s) - (coeff s : ℝ) • basisField (bump s) ∈ trial k := by
  have heq : cutoff (basisField s) - (coeff s : ℝ) • basisField (bump s) =
      fibre s ((remainder s).map (algebraMap ℚ ℝ)) := by
    apply PiLp.ext
    intro c
    rw [PiLp.sub_apply,PiLp.smul_apply]
    apply Lp.ext
    by_cases hc : c = s.1
    · subst c
      have hb := basisField_on_cell (bump s)
      change ⇑(basisField (bump s) s.1) =ᵐ[_] cellMode s.1 (bump s).2 at hb
      filter_upwards [cutoff_ae (basisField s) s.1,basisField_on_cell s,hb,
        fibre_on s ((remainder s).map (algebraMap ℚ ℝ)),
        Lp.coeFn_smul (coeff s : ℝ) (basisField (bump s) s.1),
        Lp.coeFn_sub (cutoff (basisField s) s.1) ((coeff s : ℝ) • basisField (bump s) s.1)]
        with z hq hs hb hf hmul hsub
      rw [hsub,Pi.sub_apply,hmul,Pi.smul_apply,hq,hs,hb,hf]
      simp only [remainder,Polynomial.map_sub,Polynomial.map_mul,map_C,eval_sub,eval_mul,eval_C,
        fn,cellMode,(bump_data s).1,(bump_data s).2,mode,window_eval,smul_smul, ←sub_smul]
      rw [show (algebraMap ℚ ℝ) (coeff s) = (coeff s : ℝ) by rfl]
      congr 1
      ring
    · have hb : c ≠ (bump s).1 := hc
      rw [fibre_off _ _ hc,basisField_off_cell _ hb,smul_zero,sub_zero]
      filter_upwards [cutoff_ae (basisField s) c,Lp.coeFn_zero (E := ℂ) (p := 2)
        (μ := volume.restrict (square c).cell)] with z hq hz
      rw [hq,basisField_off_cell _ hc,hz,Pi.zero_apply,smul_zero]
  rw [heq]
  exact fibre_mem _ _ (natDegree_map_le.trans (remainder_cap s))

private theorem mass_ratio {k : ℕ} (s : Slot k) (hk : 320 ≤ k) :
    (coeff s : ℝ)^2*(slotMass (bump s) : ℝ) ≤ (103041/6594608 : ℝ)*(slotMass s : ℝ) := by
  have hm : (0 : ℝ) ≤ (slotMass s : ℝ) := by exact_mod_cast (slotMass_pos s).le
  by_cases ht : (degrees s.2).2 = cap s.2
  · have hn : 320 ≤ (degrees s.2).2 := ht ▸ hk.trans (degree_cap s.2).2
    have hw : (width s.1 : ℝ) ∈ Set.Icc 0 1 := by
      by_cases hc : s.1 = 0 <;> norm_num [width,hc]
    apply le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (CoordinateEdge.weight_le_320 hw hn) hm)
    simp only [coeff,if_pos ht,CoordinateEdge.edge,CoordinateEdge.weight,slotMass,(bump_data s).1]
    rw [show (bump s).1 = s.1 by rfl]
    push_cast
    field_simp
    ring
  · simp only [coeff,if_neg ht,Rat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
    positivity

private theorem gram_sum {ι : Type*} [Fintype ι] {k : ℕ} (f : ι → Slot k)
    (hf : Function.Injective f) (x : ι → ℝ) :
    ‖∑ i, x i • basisField (f i)‖^2 = ∑ i, (x i)^2*(slotMass (f i) : ℝ) := by
  classical
  simp only [← real_inner_self_eq_norm_sq, sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,basisField_gram,hf.eq_iff]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_ite,pow_two,mul_assoc]

/-- In the physical broken L² metric, the exterior cutoff mass is at most the largest
normalized terminal Legendre edge weight on the five original cells. -/
theorem cutoff_leakage {k : ℕ} (hk : 320 ≤ k) {u : PatchField} (hu : u ∈ trial k) :
    ‖(trial k)ᗮ.starProjection (cutoff u)‖^2 ≤ (103041/6594608 : ℝ)*‖u‖^2 := by
  classical
  rcases hu with ⟨x,rfl⟩
  let v := ∑ s, (x s*(coeff s : ℝ)) • basisField (bump s)
  have rem : cutoff (evaluate k x)-v ∈ trial k := by
    simp only [v,evaluate,Fintype.linearCombination_apply,map_sum,map_smul,← Finset.sum_sub_distrib]
    apply (trial k).sum_mem
    intro s _
    simpa only [smul_sub,smul_smul] using (trial k).smul_mem (x s) (column_remainder s)
  have hp := (trial k).starProjection_orthogonal_apply_eq_zero rem
  rw [map_sub,sub_eq_zero] at hp
  rw [hp]
  calc
    _ ≤ ‖v‖^2 := pow_le_pow_left₀ (norm_nonneg _) ((trial k)ᗮ.norm_starProjection_apply_le _) 2
    _ = ∑ s, (x s*(coeff s : ℝ))^2*(slotMass (bump s) : ℝ) := gram_sum bump (bump_injective k) _
    _ ≤ ∑ s, (103041/6594608 : ℝ)*((x s)^2*(slotMass s : ℝ)) := by
      apply Finset.sum_le_sum
      intro s _
      have h := mul_le_mul_of_nonneg_left (mass_ratio s hk) (sq_nonneg (x s))
      linarith only [show (x s*(coeff s : ℝ))^2*(slotMass (bump s) : ℝ) =
        (x s)^2*((coeff s : ℝ)^2*(slotMass (bump s) : ℝ)) by ring, h,
        show (103041/6594608 : ℝ)*((x s)^2*(slotMass s : ℝ)) =
          (x s)^2*((103041/6594608 : ℝ)*(slotMass s : ℝ)) by ring]
    _ = _ := by
      rw [← Finset.mul_sum,evaluate,Fintype.linearCombination_apply]
      congr 1
      exact (gram_sum id Function.injective_id x).symm


/-- Coordinate multiplication raises the actual trial order by at most one. -/
theorem cutoff_shift {k : ℕ} {u : PatchField} (hu : u ∈ trial k) : cutoff u ∈ trial (k+1) := by
  have col (s : Slot k) : cutoff (basisField s) ∈ trial (k+1) := by
    have h := trial_mono (Nat.le_succ k) (column_remainder s)
    simpa only [sub_add_cancel] using (trial (k+1)).add_mem h
      ((trial (k+1)).smul_mem (coeff s : ℝ) (basis_mem (bump s)))
  obtain ⟨x,rfl⟩ := hu
  simp only [evaluate,Fintype.linearCombination_apply,map_sum,map_smul]
  exact (trial (k+1)).sum_mem fun s _ => (trial (k+1)).smul_mem _ (col s)

/-- The leakage estimate charges only the measured inner degree band. -/
theorem cutoff_leakage_guard {u : PatchField} (hu : u ∈ trial 320) :
    ‖(trial 320)ᗮ.starProjection (cutoff u)‖^2 ≤
      (103041/6594608 : ℝ)*‖DegreeEdgeTransport.band (trial 319) (trial 320) u‖^2 := by
  have hI := (trial 319).starProjection_apply_mem u
  have hV := trial_mono (show 319 ≤ 320 by decide) hI
  have hc := (trial 320).starProjection_orthogonal_apply_eq_zero (cutoff_shift hI)
  have h := cutoff_leakage (le_refl 320) ((trial 320).sub_mem hu hV)
  rw [map_sub,map_sub,hc,sub_zero] at h
  change _ ≤ _*‖(trial 320).starProjection u - (trial 319).starProjection u‖^2
  simpa only [(trial 320).starProjection_eq_self_iff.mpr hu] using h

/-- The scalar real window is symmetric in the same broken L² metric. -/
theorem cutoff_symmetric : cutoff.toLinearMap.IsSymmetric := by
  intro u v
  change inner ℝ (cutoff u) v = inner ℝ u (cutoff v)
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cutoff_ae u i,cutoff_ae v i] with z hu hv
  rw [hu,hv,real_inner_smul_left,real_inner_smul_right]

/-- The same coefficient controls return into the trial space from its orthogonal complement. -/
theorem cutoff_return {k : ℕ} (hk : 320 ≤ k) {v : PatchField} (hv : v ∈ (trial k)ᗮ) :
    ‖(trial k).starProjection (cutoff v)‖^2 ≤ (103041/6594608 : ℝ)*‖v‖^2 := by
  let w := (trial k).starProjection (cutoff v)
  have hw : w ∈ trial k := (trial k).starProjection_apply_mem _
  have eq : inner ℝ ((trial k)ᗮ.starProjection (cutoff w)) v = ‖w‖^2 := by
    rw [(trial k)ᗮ.inner_starProjection_left_eq_right, (trial k)ᗮ.starProjection_eq_self_iff.mpr hv,
      show inner ℝ (cutoff w) v = inner ℝ w (cutoff v) from cutoff_symmetric w v,
      ← (trial k).starProjection_eq_self_iff.mpr hw, (trial k).inner_starProjection_left_eq_right]
    change inner ℝ w w = _
    rw [real_inner_self_eq_norm_sq]
    simp [(trial k).starProjection_eq_self_iff.mpr hw]
  have hc := real_inner_le_norm ((trial k)ᗮ.starProjection (cutoff w)) v
  rw [eq] at hc
  have h2 := pow_le_pow_left₀ (sq_nonneg _) hc 2
  rw [mul_pow] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_right (cutoff_leakage hk hw) (sq_nonneg _))
  change ‖w‖^2 ≤ _
  by_cases hz : w = 0
  · rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  · have hp : 0 < ‖w‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [h3,show (103041/6594608 : ℝ)*‖w‖^2*‖v‖^2 =
      ‖w‖^2*((103041/6594608 : ℝ)*‖v‖^2) by ring,
      show (‖w‖^2)^2 = ‖w‖^2*‖w‖^2 by ring]

/-- The entire selected degree-320 spectral space obeys the returned outer-band estimate. -/
theorem selected_return_bound {u : nativeQuotient 320} (hu : u ∈ selected) (hn : ‖u‖ = 1) :
    let v := DegreeEdgeTransport.band (trial 320) (trial 321)
      (RectangularSweep.RT0Weak.weakKernelᗮ.starProjection (u : PatchField))
    ‖(trial 320).starProjection (cutoff v)‖^2 ≤
      (103041/6594608 : ℝ)*(17704599/100000000) := by
  intro v
  let y := RectangularSweep.RT0Weak.weakKernelᗮ.starProjection (u : PatchField)
  have nest := DFunLike.congr_fun
    (Submodule.starProjection_comp_starProjection_of_le (trial_mono (show 320 ≤ 321 by decide))) y
  have hv : v ∈ (trial 320)ᗮ := by
    change (trial 321).starProjection y - (trial 320).starProjection y ∈ (trial 320)ᗮ
    rw [← nest]
    exact (trial 320).sub_starProjection_mem_orthogonal _
  exact (cutoff_return (le_refl 320) hv).trans (mul_le_mul_of_nonneg_left
    (intervals hu hn).2.1.2 (by norm_num))


/-- Returning to the actual native quotient only decreases the outer-band contribution. -/
theorem selected_quotient_return_bound {u : nativeQuotient 320} (hu : u ∈ selected) (hn : ‖u‖ = 1) :
    let v := DegreeEdgeTransport.band (trial 320) (trial 321)
      (RectangularSweep.RT0Weak.weakKernelᗮ.starProjection (u : PatchField))
    ‖(nativeQuotient 320).starProjection (cutoff v)‖^2 ≤
      (103041/6594608 : ℝ)*(17704599/100000000) := by
  intro v
  have nest := DFunLike.congr_fun
    (Submodule.starProjection_comp_starProjection_of_le (show nativeQuotient 320 ≤ trial 320 from inf_le_left))
    (cutoff v)
  have h := (nativeQuotient 320).norm_starProjection_apply_le ((trial 320).starProjection (cutoff v))
  change (nativeQuotient 320).starProjection ((trial 320).starProjection (cutoff v)) = _ at nest
  rw [nest] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (selected_return_bound hu hn)

private def liftSlot {k : ℕ} (s : Slot k) : Slot (k+1) :=
  (s.1, match s.2 with
    | .inl (a,b) => .inl (a.castSucc,b.castSucc)
    | .inr (a,b) => .inr (a.castSucc,b.castSucc))

private theorem lift_basis {k : ℕ} (s : Slot k) : basisField (liftSlot s) = basisField s := by
  rcases s with ⟨c,⟨a,b⟩|⟨a,b⟩⟩ <;> rfl

private theorem lift_ne_terminal {k : ℕ} (t s : Slot k) (hs : (degrees s.2).2 = cap s.2) :
    liftSlot t ≠ bump s := by
  intro h
  have hc := congrArg Prod.snd h
  have hy := congrArg (fun i : Slot (k+1) => (degrees i.2).2) h
  rcases s with ⟨c,⟨a,b⟩|⟨a,b⟩⟩ <;> rcases t with ⟨d,⟨e,f⟩|⟨e,f⟩⟩
  · change f.val = b.val+1 at hy
    change b.val = k at hs
    have := f.isLt
    omega
  · contradiction
  · contradiction
  · change f.val = b.val+1 at hy
    change b.val = k+1 at hs
    have := f.isLt
    omega

/-- The complete exterior component of an individual physical trial slot. -/
theorem column_projection {k : ℕ} (s : Slot k) :
    (trial k)ᗮ.starProjection (cutoff (basisField s)) = (coeff s : ℝ) • basisField (bump s) := by
  have hz := (trial k).starProjection_orthogonal_apply_eq_zero (column_remainder s)
  rw [map_sub,sub_eq_zero] at hz
  rw [hz]
  apply (trial k)ᗮ.starProjection_eq_self_iff.mpr
  by_cases ht : (degrees s.2).2 = cap s.2
  · apply (trial k)ᗮ.smul_mem
    rintro y ⟨x,rfl⟩
    simp only [evaluate,Fintype.linearCombination_apply,sum_inner,real_inner_smul_left]
    apply Finset.sum_eq_zero
    intro t _
    rw [← lift_basis t,basisField_gram,if_neg (lift_ne_terminal t s ht),mul_zero]
  · simp [coeff,ht]

/-- The universal degree-320 coefficient is attained by a nonzero field on the intact coarse cell. -/
theorem cutoff_leakage_attained :
    ∃ u : PatchField, u ∈ trial 320 ∧ u ≠ 0 ∧
      ‖(trial 320)ᗮ.starProjection (cutoff u)‖^2 = (103041/6594608 : ℝ)*‖u‖^2 := by
  let s : Slot 320 := (0,.inl (0,Fin.last 320))
  have normcol {k : ℕ} (t : Slot k) : ‖basisField t‖^2 = (slotMass t : ℝ) := by
    rw [← real_inner_self_eq_norm_sq,basisField_gram,if_pos rfl]
  refine ⟨basisField s,basis_mem s,?_,?_⟩
  · intro hz
    have hm := normcol s
    rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hm
    exact (ne_of_gt (by exact_mod_cast slotMass_pos s : (0 : ℝ) < (slotMass s : ℝ))) hm.symm
  · rw [column_projection,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,normcol,normcol]
    norm_num [slotMass,coeff,cap,s,bump,width,CoordinateEdge.edge,degrees,Fin.last]


end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WeightedPatch
