import Navier.Semantics.FreeSurfaceTriadGreen

/-! The concrete C1 graph-of-derivative closure used in this work theorem.
Velocity, its nine actual partial derivatives and the actual bounded top trace
are completed together in physical Lebesgue L2. This file does not identify
that closure with an independently defined distributional periodic H1 space.
No Hilbert dual completeness under the strain seminorm is asserted. -/
namespace Navier.Semantics.FreeSurfaceTriadTestClosure
open Set MeasureTheory FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen
open scoped BigOperators ENNReal RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

abbrev SlabL2 := Lp ℝ 2 slabMeasure
abbrev TopL2 := Lp ℝ 2 horizontalMeasure
abbrev VectorL2 := PiLp 2 (fun _ : Fin 3 => SlabL2)
abbrev TensorL2 := PiLp 2 (fun _ : Fin 3 × Fin 3 => SlabL2)
abbrev TopVectorL2 := PiLp 2 (fun _ : Fin 3 => TopL2)

theorem continuous_memLp {f : Point → ℝ} (hf : Continuous f) : MemLp f 2 slabMeasure := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
  exact continuous_integrable (hf.norm.pow 2)

theorem top_continuous_memLp {f : (ℝ×ℝ) → ℝ} (hf : Continuous f) :
    MemLp f 2 horizontalMeasure := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
  exact horizontal_continuous_integrable (hf.norm.pow 2)

def slabL2 (f : Point → ℝ) (hf : Continuous f) : SlabL2 := (continuous_memLp hf).toLp f
def topL2 (f : (ℝ×ℝ) → ℝ) (hf : Continuous f) : TopL2 := (top_continuous_memLp hf).toLp f

theorem slabL2_inner (f g : Point → ℝ) (hf : Continuous f) (hg : Continuous g) :
    inner ℝ (slabL2 f hf) (slabL2 g hg)=∫ p,f p*g p ∂slabMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(continuous_memLp hf).coeFn_toLp,(continuous_memLp hg).coeFn_toLp] with p h₁ h₂
  change inner ℝ ((continuous_memLp hf).toLp f p) ((continuous_memLp hg).toLp g p)=_
  rw [h₁,h₂]
  simp [mul_comm]

theorem slabL2_norm_sq (f : Point → ℝ) (hf : Continuous f) :
    ‖slabL2 f hf‖^2=∫ p,f p^2 ∂slabMeasure := by
  rw [←real_inner_self_eq_norm_sq,slabL2_inner]
  simp only [pow_two]

theorem topL2_norm_sq (f : (ℝ×ℝ) → ℝ) (hf : Continuous f) :
    ‖topL2 f hf‖^2=∫ p,f p^2 ∂horizontalMeasure := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(top_continuous_memLp hf).coeFn_toLp] with p hp
  change inner ℝ ((top_continuous_memLp hf).toLp f p) ((top_continuous_memLp hf).toLp f p)=_
  rw [hp]
  simp [pow_two]

/-- Ambient realization, with no independent freedom to choose a derivative or
trace after membership in `C1DerivativeTraceClosure` has been proved. -/
abbrev Jet := VectorL2 × TensorL2 × TopVectorL2

def Jet.velocity (j : Jet) : VectorL2 := j.1
def Jet.derivative (j : Jet) : TensorL2 := j.2.1
def Jet.top (j : Jet) : TopVectorL2 := j.2.2

def c1Jet (w : C1Field) : Jet :=
  (WithLp.toLp 2 (fun i => slabL2 (w.component i).value (w.component i).continuous_value),
   WithLp.toLp 2 (fun ij => slabL2 (w.derivative ij.1 ij.2) (w.derivative_continuous ij.1 ij.2)),
   WithLp.toLp 2 (fun i => topL2 (fun p => (w.component i).value (p,1))
    ((w.component i).continuous_value.comp (by fun_prop))))

/-- Closure of all actual periodic, bottom-zero C1 velocity/derivative/top-trace
triples. This is an infinite-dimensional realization, not the three-mode trial
space. Its identification with conventional distributional H1 is separate. -/
def C1DerivativeTraceClosure : Set Jet := closure (Set.range c1Jet)

def strainL2 (D : TensorL2) : TensorL2 :=
  WithLp.toLp 2 (fun ij => (1/2:ℝ) • (D ij+D (ij.2,ij.1)))

theorem strainL2_continuous : Continuous strainL2 := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro ij
  exact continuous_const.smul ((PiLp.continuous_apply 2 _ ij).add
    (PiLp.continuous_apply 2 _ (ij.2,ij.1)))

def vectorL2 (f : Fin 3 → Point → ℝ) (hf : ∀ i,Continuous (f i)) : VectorL2 :=
  WithLp.toLp 2 (fun i => slabL2 (f i) (hf i))

def tensorL2 (f : Fin 3 → Fin 3 → Point → ℝ)
    (hf : ∀ i j,Continuous (f i j)) : TensorL2 :=
  WithLp.toLp 2 (fun ij => slabL2 (f ij.1 ij.2) (hf ij.1 ij.2))

def accelerationL2 (a b : Coeff) : VectorL2 :=
  vectorL2 (fun i p => acceleration a b p.1.1 p.1.2 p.2 i) (acceleration_continuous a b)

def viscousL2 (a : Coeff) : TensorL2 := tensorL2
  (fun i j p => velocityGradient a p.1.1 p.1.2 p.2 i j+velocityGradient a p.1.1 p.1.2 p.2 j i)
  (fun i j => (velocityGradient_continuous a i j).add (velocityGradient_continuous a j i))

def completeTensorL2 (a b : Coeff) : TensorL2 :=
  tensorL2 (fun i j p => completeTensor a b p.1.1 p.1.2 p.2 i j) (completeTensor_continuous a b)

/-- Independently defined physical acceleration and viscous actions on the
velocity and derivative coordinates. No reconstructed stress occurs here. -/
def physicalWork (a b : Coeff) (j : Jet) : ℝ := period^(-2:ℤ)*
  (inner ℝ (accelerationL2 a b) j.velocity+inner ℝ (viscousL2 a) (strainL2 j.derivative))

def stressWork (a b : Coeff) (j : Jet) : ℝ :=
  period^(-2:ℤ)*inner ℝ (completeTensorL2 a b) (strainL2 j.derivative)

theorem physicalWork_continuous (a b : Coeff) : Continuous (physicalWork a b) := by
  unfold physicalWork Jet.velocity Jet.derivative
  exact continuous_const.mul ((continuous_const.inner continuous_fst).add
    (continuous_const.inner (strainL2_continuous.comp continuous_snd.fst)))

theorem stressWork_continuous (a b : Coeff) : Continuous (stressWork a b) := by
  unfold stressWork Jet.derivative
  exact continuous_const.mul (continuous_const.inner (strainL2_continuous.comp continuous_snd.fst))

theorem slabL2_add (f g : Point → ℝ) (hf : Continuous f) (hg : Continuous g) :
    slabL2 (fun p => f p+g p) (hf.add hg)=slabL2 f hf+slabL2 g hg := rfl

theorem slabL2_smul (f : Point → ℝ) (hf : Continuous f) (c : ℝ) :
    slabL2 (fun p => c*f p) (continuous_const.mul hf)=c • slabL2 f hf := rfl

theorem strain_c1Jet (w : C1Field) (i j : Fin 3) :
    strainL2 (c1Jet w).derivative (i,j)=
      slabL2 (fun p => strain (fun k l => w.derivative k l p) i j)
        (((w.derivative_continuous i j).add (w.derivative_continuous j i)).div_const 2) := by
  dsimp [strainL2,c1Jet,Jet.derivative]
  rw [←slabL2_add,←slabL2_smul]
  congr 1
  funext p
  dsimp [strain]
  ring

theorem vectorL2_inner (f g : Fin 3 → Point → ℝ) (hf : ∀ i,Continuous (f i))
    (hg : ∀ i,Continuous (g i)) :
    inner ℝ (vectorL2 f hf) (vectorL2 g hg)=∑ i,∫ p,f i p*g i p ∂slabMeasure := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl (fun i _ => slabL2_inner (f i) (g i) (hf i) (hg i))

theorem tensorL2_inner (f g : Fin 3 → Fin 3 → Point → ℝ) (hf : ∀ i j,Continuous (f i j))
    (hg : ∀ i j,Continuous (g i j)) :
    inner ℝ (tensorL2 f hf) (tensorL2 g hg)=∑ i,∑ j,∫ p,f i j p*g i j p ∂slabMeasure := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl (fun j _ => slabL2_inner (f i j) (g i j) (hf i j) (hg i j))

theorem c1_strain_tensor (w : C1Field) : strainL2 (c1Jet w).derivative=
    tensorL2 (fun i j p => strain (fun k l => w.derivative k l p) i j)
      (fun i j => ((w.derivative_continuous i j).add (w.derivative_continuous j i)).div_const 2) := by
  apply WithLp.equiv 2 (Fin 3 × Fin 3 → SlabL2) |>.injective
  funext ij
  exact strain_c1Jet w ij.1 ij.2

theorem tensor_action_c1 (f : Fin 3 → Fin 3 → Point → ℝ) (hf : ∀ i j,Continuous (f i j))
    (w : C1Field) :
    period^(-2:ℤ)*inner ℝ (tensorL2 f hf) (strainL2 (c1Jet w).derivative)=
      slabIntegral (fun p => ∑ i,∑ j,f i j p*strain (fun k l => w.derivative k l p) i j) := by
  rw [c1_strain_tensor,tensorL2_inner]
  unfold slabIntegral
  rw [integral_finsetSum (f:=fun i p => ∑ j,f i j p*strain (fun k l => w.derivative k l p) i j)
    _ (fun i _ => continuous_integrable (continuous_finsetSum _ (fun j _ =>
    (hf i j).mul (((w.derivative_continuous i j).add (w.derivative_continuous j i)).div_const 2))))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (integral_finsetSum (f:=fun j p => f i j p*strain (fun k l => w.derivative k l p) i j)
    _ (fun j _ => continuous_integrable
    ((hf i j).mul (((w.derivative_continuous i j).add (w.derivative_continuous j i)).div_const 2)))).symm

theorem acceleration_action_c1 (a b : Coeff) (w : C1Field) :
    period^(-2:ℤ)*inner ℝ (accelerationL2 a b) (c1Jet w).velocity=
      slabIntegral (fun p => ∑ i,acceleration a b p.1.1 p.1.2 p.2 i*(w.component i).value p) := by
  change period^(-2:ℤ)*inner ℝ (accelerationL2 a b)
    (vectorL2 (fun i => (w.component i).value) (fun i => (w.component i).continuous_value))=_
  rw [accelerationL2,vectorL2_inner]
  unfold slabIntegral
  rw [integral_finsetSum (f:=fun i p => acceleration a b p.1.1 p.1.2 p.2 i*(w.component i).value p)
    _ (fun i _ => continuous_integrable
    ((acceleration_continuous a b i).mul (w.component i).continuous_value))]

theorem physicalWork_c1 (a b : Coeff) (w : C1Field) :
    physicalWork a b (c1Jet w)=physicalWorkC1 a b w := by
  unfold physicalWork physicalWorkC1
  rw [mul_add,acceleration_action_c1]
  congr 1
  exact tensor_action_c1 _ _ w

theorem stressWork_c1 (a b : Coeff) (w : C1Field) :
    stressWork a b (c1Jet w)=slabIntegral (fun p => ∑ i,∑ j,
      completeTensor a b p.1.1 p.1.2 p.2 i j*strain (fun k l => w.derivative k l p) i j) :=
  tensor_action_c1 _ _ w

theorem physical_green_closure (a b : Coeff) {j : Jet} (hj : j∈C1DerivativeTraceClosure) :
    physicalWork a b j=stressWork a b j := by
  apply closure_minimal (s:=Set.range c1Jet) _
    (isClosed_eq (physicalWork_continuous a b) (stressWork_continuous a b)) hj
  rintro _ ⟨w,rfl⟩
  change physicalWork a b (c1Jet w)=stressWork a b (c1Jet w)
  rw [physicalWork_c1,stressWork_c1]
  exact physical_green a b w

/-- Fixed-time squared complete-work bound on the concrete C1
graph-of-derivative/top-trace closure. No Korn or Riesz assertion is used. -/
theorem complete_work_bound {j : Jet} (hj : j∈C1DerivativeTraceClosure) (a b : Coeff) :
    (physicalWork a b j)^2 ≤
      (period^(-2:ℤ)/2*‖completeTensorL2 a b‖^2)*
        (2*period^(-2:ℤ)*‖strainL2 j.derivative‖^2) := by
  rw [physical_green_closure a b hj,stressWork]
  have h := norm_inner_le_norm (𝕜:=ℝ) (completeTensorL2 a b) (strainL2 j.derivative)
  have hn := sq_le_sq₀ (norm_nonneg (inner ℝ (completeTensorL2 a b) (strainL2 j.derivative)))
    (mul_nonneg (norm_nonneg (completeTensorL2 a b)) (norm_nonneg (strainL2 j.derivative))) |>.2 h
  have hs : (inner ℝ (completeTensorL2 a b) (strainL2 j.derivative))^2 ≤
      ‖completeTensorL2 a b‖^2*‖strainL2 j.derivative‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs,mul_pow] using hn
  have scale := mul_le_mul_of_nonneg_left hs (sq_nonneg (period^(-2:ℤ)))
  nlinarith only [scale]

def Solenoidal (j : Jet) : Prop := ∑ i,j.derivative (i,i)=0

/-- Concrete compatible test space used here: the solenoidal part of the C1
graph-of-derivative/top-trace closure. Distributional H1 identification is not
part of this definition or the all-test theorem. -/
def CompatibleTestSpace : Set Jet := {j | j∈C1DerivativeTraceClosure ∧ Solenoidal j}

theorem compatible_work_bound {j : Jet} (hj : j∈CompatibleTestSpace) (a b : Coeff) :
    (physicalWork a b j)^2 ≤
      (period^(-2:ℤ)/2*‖completeTensorL2 a b‖^2)*
        (2*period^(-2:ℤ)*‖strainL2 j.derivative‖^2) := complete_work_bound hj.1 a b

theorem c1Jet_mem_closure (w : C1Field) : c1Jet w∈C1DerivativeTraceClosure :=
  subset_closure (Set.mem_range_self w)

theorem c1_trace_norm_bound (w : C1Field) (i : Fin 3) :
    ‖(c1Jet w).top i‖^2 ≤ ‖(c1Jet w).velocity i‖^2+‖(c1Jet w).derivative (i,2)‖^2 := by
  have h := w.top_trace_bound i
  unfold horizontalIntegral slabIntegral at h
  rw [integral_add (continuous_integrable ((w.component i).continuous_value.pow 2))
    (continuous_integrable ((w.component i).continuous_dr.pow 2)),mul_add] at h
  have hc : 0 < period^(-2:ℤ) := zpow_pos period_pos _
  have unscaled := (mul_le_mul_iff_right₀ hc).mp (show period^(-2:ℤ)*
    (∫ p,(w.component i).value (p,1)^2 ∂horizontalMeasure) ≤ period^(-2:ℤ)*
      ((∫ p,(w.component i).value p^2 ∂slabMeasure)+
        ∫ p,(w.component i).dr p^2 ∂slabMeasure) from by simpa only [mul_add] using h)
  change ‖topL2 (fun p => (w.component i).value (p,1))
      ((w.component i).continuous_value.comp (by fun_prop))‖^2 ≤
    ‖slabL2 (w.component i).value (w.component i).continuous_value‖^2+
      ‖slabL2 (w.component i).dr (w.component i).continuous_dr‖^2
  rw [topL2_norm_sq,slabL2_norm_sq,slabL2_norm_sq]
  exact unscaled

theorem closure_trace_norm_bound {j : Jet} (hj : j∈C1DerivativeTraceClosure) (i : Fin 3) :
    ‖j.top i‖^2 ≤ ‖j.velocity i‖^2+‖j.derivative (i,2)‖^2 := by
  change j∈{k : Jet | ‖k.top i‖^2 ≤ ‖k.velocity i‖^2+‖k.derivative (i,2)‖^2}
  apply closure_minimal (s:=Set.range c1Jet) _ (isClosed_le
    (((PiLp.continuous_apply 2 _ i).comp continuous_snd.snd).norm.pow 2)
    ((((PiLp.continuous_apply 2 _ i).comp continuous_fst).norm.pow 2).add
      (((PiLp.continuous_apply 2 _ (i,2)).comp continuous_snd.fst).norm.pow 2))) hj
  rintro _ ⟨w,rfl⟩
  exact c1_trace_norm_bound w i

theorem c1Jet_solenoidal (w : C1Field) (hw : ∀ p,∑ i,w.derivative i i p=0) :
    Solenoidal (c1Jet w) := by
  unfold Solenoidal
  apply Lp.ext
  have h0 := (continuous_memLp (w.derivative_continuous 0 0)).coeFn_toLp
  have h1 := (continuous_memLp (w.derivative_continuous 1 1)).coeFn_toLp
  have h2 := (continuous_memLp (w.derivative_continuous 2 2)).coeFn_toLp
  filter_upwards [h0,h1,h2,Lp.coeFn_zero ℝ 2 slabMeasure,
    Lp.coeFn_finsetSum Finset.univ (fun i : Fin 3 => (c1Jet w).derivative (i,i))]
      with p h0 h1 h2 hz hs
  rw [hs,hz]
  simpa [Fin.sum_univ_succ,c1Jet,Jet.derivative,slabL2,h0,h1,h2] using hw p

theorem c1Jet_mem_compatible (w : C1Field) (hw : ∀ p,∑ i,w.derivative i i p=0) :
    c1Jet w∈CompatibleTestSpace := ⟨c1Jet_mem_closure w,c1Jet_solenoidal w hw⟩

end
end Navier.Semantics.FreeSurfaceTriadTestClosure
