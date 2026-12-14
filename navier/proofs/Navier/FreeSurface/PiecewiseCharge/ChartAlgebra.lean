import Navier.FreeSurface.PiecewiseCharge.MomentBridge
import Navier.FreeSurface.PiecewiseCharge.ChartMoments

/-! Literal rational denotation of the unchanged native clearing chart.
Integer divisions in table multipliers occur before the cast to rationals.
The source lane proves emitted integer operations and loops denote this graph.
-/

namespace Navier.FreeSurface.PiecewiseCharge.ChartAlgebra

open Finset Polynomial
open TensorMoments

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

def row3 {E : Type*} (a b c : E) (i : Fin 3) : E :=
  match i.val with | 0 => a | 1 => b | _ => c
def row4 {E : Type*} (a b c d : E) (i : Fin 4) : E :=
  match i.val with | 0 => a | 1 => b | 2 => c | _ => d
def row6 {E : Type*} (a b c d e f : E) (i : Fin 6) : E :=
  match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f
def row7 {E : Type*} (a b c d e f g : E) (i : Fin 7) : E :=
  match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => g
def row14 {E : Type*} (a b c d e f g h i j k l m n : E) (r : Fin 14) : E :=
  match r.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g
  | 7 => h | 8 => i | 9 => j | 10 => k | 11 => l | 12 => m | _ => n

structure Chart where
  P : ℚ
  a : Fin 7 → ℚ

def Chart.Valid (c : Chart) : Prop := 0<c.P ∧ ∀ i,0<c.a i

def ofNumerators (F : ℕ) (a : Fin 7 → ℚ) : Chart := ⟨2^F,a⟩

theorem ofNumerators_valid (F : ℕ) (a : Fin 7 → ℚ) (ha : ∀ i,0<a i) :
    (ofNumerators F a).Valid := ⟨pow_pos (by norm_num) _,ha⟩

def n (m : Fin 3) : ℕ := row3 1 4 5 m

theorem n_wave (m : Fin 3) : (n m : ℚ)=(waveX m : ℚ)^2+(waveY m : ℚ)^2 := by
  fin_cases m <;> norm_num [n,row3,waveX,waveY,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem n_pos (m : Fin 3) : 0<n m := by
  fin_cases m <;> norm_num [n,row3]

def Chart.parameters (c : Chart) : Fin 6 → ℚ :=
  row6 (c.a 0/c.P) (c.a 1/c.P) (c.a 2/c.P) (c.a 3/c.P) (c.a 4/c.P) (c.a 5/c.P)
def Chart.physical (c : Chart) (m : Fin 3) : RationalScales := parameterScales c.parameters m
def Chart.duration (c : Chart) : ℚ := c.a 6/c.P
def Chart.k0 (c : Chart) : ℚ := c.a 5/c.P
def Chart.L (c : Chart) (m : Fin 3) : ℚ := c.k0/((c.physical m).q2*(c.physical m).h)

theorem physical_explicit (c : Chart) (m : Fin 3) :
    c.physical m=⟨c.a 0/c.P,c.a 1/c.P,c.a 2/c.P,(c.a 5/c.P)^2*(n m : ℚ),
      (c.a 1/c.P)*(c.a 3/c.P)+(c.a 4/c.P)*((c.a 5/c.P)^2*(n m : ℚ))⟩ := by
  rw [n_wave]
  rfl

theorem Chart.physical_positive (c : Chart) (hc : c.Valid) (m : Fin 3) :
    (c.physical m).Positive :=
  parameterScales_positive c.parameters (by
    intro i
    fin_cases i <;> exact div_pos (hc.2 _) hc.1) m

theorem Chart.duration_pos (c : Chart) (hc : c.Valid) : 0<c.duration := div_pos (hc.2 6) hc.1

def monomial (c : Chart) (powers : Fin 7 → ℕ) (p multiplier : ℕ) : ℚ :=
  (c.a 0^powers 0*c.a 1^powers 1*c.a 2^powers 2*c.a 3^powers 3*
    c.a 4^powers 4*c.a 5^powers 5*c.a 6^powers 6)*c.P^p*(multiplier : ℚ)

theorem monomial_product (c : Chart) (powers : Fin 7 → ℕ) (p multiplier : ℕ) :
    monomial c powers p multiplier=(∏ i,c.a i^powers i)*c.P^p*(multiplier : ℚ) := by
  simp only [Fin.prod_univ_succ]
  change (c.a 0^powers 0*c.a 1^powers 1*c.a 2^powers 2*c.a 3^powers 3*
    c.a 4^powers 4*c.a 5^powers 5*c.a 6^powers 6)*c.P^p*(multiplier : ℚ)=
      (c.a 0^powers 0*(c.a 1^powers 1*(c.a 2^powers 2*(c.a 3^powers 3*
        (c.a 4^powers 4*(c.a 5^powers 5*(c.a 6^powers 6*1)))))))*c.P^p*(multiplier : ℚ)
  ring

def A (c : Chart) : ℚ := monomial c (row7 3 0 0 0 0 2 1) 6 20
def Wden (c : Chart) : ℚ := monomial c (row7 1 0 1 0 0 4 0) 4 1600
def Eden (c : Chart) : ℚ := monomial c (row7 1 0 0 0 0 2 0) 4 40
def Rnum (c : Chart) (m : Fin 3) : ℚ :=
  monomial c (row7 0 1 0 1 0 0 0) 1 1+monomial c (row7 0 0 0 0 1 2 0) 0 (n m)

def factorPowers : Fin 14 → Fin 7 → ℕ :=
  row14 (row7 3 0 0 0 0 2 1) (row7 3 0 0 0 0 2 1) (row7 2 1 0 0 0 0 0)
    (row7 2 0 1 0 0 2 1) (row7 4 1 0 0 0 2 0) (row7 4 0 0 0 0 3 1)
    (row7 5 0 0 0 0 4 1) (row7 2 0 0 0 0 1 1) (row7 0 0 1 0 0 0 1)
    (row7 2 0 1 0 0 2 1) (row7 3 0 0 0 0 3 1) (row7 2 0 1 0 0 4 1)
    (row7 4 1 0 0 0 4 0) (row7 4 0 1 0 0 6 1)
def factorPower : Fin 14 → ℕ := row14 6 3 9 6 5 4 2 8 10 6 5 4 3 0
def factorMultiplier (m : Fin 3) : Fin 14 → ℕ :=
  row14 20 20 (20/n m) 80 20 20 (20*n m) (20/n m) (20/n m) 20 20 (20*n m) (20*n m) (20*n m*n m)
def factor (c : Chart) (m : Fin 3) (i : Fin 14) : ℚ :=
  monomial c (factorPowers i) (factorPower i) (factorMultiplier m i)*
    (if i=1 then Rnum c m else 1)

def weightPowers : Fin 4 → Fin 7 → ℕ :=
  row4 (row7 2 0 0 0 0 4 0) (row7 4 0 0 0 0 6 0) (row7 2 0 0 0 0 2 0) (row7 0 0 0 0 0 0 0)
def weightPower : Fin 4 → ℕ := row4 4 0 6 10
def weightMultiplier (m : Fin 3) : Fin 4 → ℕ := row4 400 (1600*n m) (1600/n m) (1600/(n m*n m))
def weight (c : Chart) (m : Fin 3) (i : Fin 4) : ℚ :=
  monomial c (weightPowers i) (weightPower i) (weightMultiplier m i)

def energyPowers : Fin 4 → Fin 7 → ℕ :=
  row4 (row7 2 1 0 0 0 2 0) (row7 0 1 0 0 0 0 0) (row7 2 1 0 0 0 4 0) (row7 1 0 0 0 0 2 0)
def energyPower : Fin 4 → ℕ := row4 2 6 0 1
def energyMultiplier (m : Fin 3) : Fin 4 → ℕ := row4 20 (20/n m) (20*n m) 20
def energyWeight (c : Chart) (m : Fin 3) (i : Fin 4) : ℚ :=
  monomial c (energyPowers i) (energyPower i) (energyMultiplier m i)*
    (if i=3 then Rnum c m else 1)

theorem monomial_pos (c : Chart) (hc : c.Valid) (powers : Fin 7 → ℕ) (p multiplier : ℕ)
    (hm : 0<multiplier) : 0<monomial c powers p multiplier := by
  rw [monomial_product]
  exact mul_pos (mul_pos (prod_pos (fun i _ => pow_pos (hc.2 i) _)) (pow_pos hc.1 _)) (by exact_mod_cast hm)

theorem A_pos (c : Chart) (hc : c.Valid) : 0<A c := monomial_pos c hc _ _ _ (by decide)
theorem Wden_pos (c : Chart) (hc : c.Valid) : 0<Wden c := monomial_pos c hc _ _ _ (by decide)
theorem Eden_pos (c : Chart) (hc : c.Valid) : 0<Eden c := monomial_pos c hc _ _ _ (by decide)

theorem Rnum_explicit (c : Chart) (m : Fin 3) :
    Rnum c m=c.a 1*c.a 3*c.P+c.a 4*(c.a 5)^2*(n m : ℚ) := by
  norm_num [Rnum,monomial,row7,Fin.val_ofNat,Fin.val_natCast]

theorem restoring_ratio (c : Chart) (hc : c.Valid) (m : Fin 3) :
    Rnum c m/c.P^3=(c.physical m).R := by
  rw [Rnum_explicit,physical_explicit]
  dsimp only
  field_simp [ne_of_gt hc.1]

def factorMeaning (c : Chart) (m : Fin 3) : Fin 14 → ℚ :=
  let p := c.physical m
  row14 1 p.R (p.rho*p.h/(p.Q*c.duration)) (4*p.mu/p.h) (p.rho*p.h/c.duration)
    (p.Q*c.L m) p.Q (c.L m) (p.mu/(p.h*p.Q)) (p.mu/p.h) c.k0
    ((p.mu/p.h)*p.q2) (p.q2*p.rho*p.h/c.duration) (p.q2*(p.mu/p.h)*p.Q)

theorem factor_ratio (c : Chart) (hc : c.Valid) (m : Fin 3) (i : Fin 14) :
    factor c m i/A c=factorMeaning c m i := by
  have hP := ne_of_gt hc.1
  have hH := ne_of_gt (hc.2 0)
  have hK := ne_of_gt (hc.2 5)
  have hD := ne_of_gt (hc.2 6)
  simp only [factorMeaning,Chart.L,physical_explicit]
  fin_cases m <;> fin_cases i <;>
    norm_num [factor,factorPowers,factorPower,factorMultiplier,factorMeaning,
      A,Rnum,monomial,Chart.duration,Chart.k0,RationalScales.Q,n,row3,row7,row14,
      Fin.val_ofNat,Fin.val_natCast,Fin.ext_iff,hP,hH,hK,hD] <;>
    field_simp [hP,hH,hK,hD] <;> ring

def weightMeaning (c : Chart) (m : Fin 3) : Fin 4 → ℚ :=
  let p := c.physical m
  row4 (p.h/(4*p.mu)) ((p.h/p.mu)*p.Q) (p.h/(p.mu*p.q2)) (p.h/(p.mu*p.q2*p.Q))

theorem weight_ratio (c : Chart) (hc : c.Valid) (m : Fin 3) (i : Fin 4) :
    weight c m i/Wden c=weightMeaning c m i := by
  have hP := ne_of_gt hc.1
  have hH := ne_of_gt (hc.2 0)
  have hK := ne_of_gt (hc.2 5)
  have hMu := ne_of_gt (hc.2 2)
  simp only [weightMeaning,physical_explicit]
  fin_cases m <;> fin_cases i <;>
    norm_num [weight,weightPowers,weightPower,weightMultiplier,weightMeaning,
      Wden,monomial,RationalScales.Q,n,row3,row4,row7,
      Fin.val_ofNat,Fin.val_natCast,Fin.ext_iff,hP,hH,hK,hMu] <;>
    field_simp [hP,hH,hK,hMu] <;> ring

def energyMeaning (c : Chart) (m : Fin 3) : Fin 4 → ℚ :=
  let p := c.physical m
  row4 (p.rho*p.h/2) (p.rho*p.h/(2*p.Q)) (p.rho*p.h*p.q2/2) (p.R/2)

theorem energy_weight_ratio (c : Chart) (hc : c.Valid) (m : Fin 3) (i : Fin 4) :
    energyWeight c m i/Eden c=energyMeaning c m i := by
  have hP := ne_of_gt hc.1
  have hH := ne_of_gt (hc.2 0)
  have hK := ne_of_gt (hc.2 5)
  simp only [energyMeaning,physical_explicit]
  fin_cases m <;> fin_cases i <;>
    norm_num [energyWeight,energyPowers,energyPower,energyMultiplier,energyMeaning,
      Eden,Rnum,monomial,RationalScales.Q,n,row3,row4,row7,
      Fin.val_ofNat,Fin.val_natCast,Fin.ext_iff,hP,hH,hK] <;>
    field_simp [hP,hH,hK] <;> ring

theorem kinematic_normalizer (c : Chart) (hc : c.Valid) (m : Fin 3)
    (C Wraw etaThetaRaw : ℚ) (hC : C≠0) :
    c.duration*(c.physical m).R*((Wraw*c.a 6-etaThetaRaw*c.P)/(C*c.a 6))^2=
      Rnum c m*(Wraw*c.a 6-etaThetaRaw*c.P)^2/(C^2*c.a 6*c.P^4) := by
  rw [← restoring_ratio c hc m]
  simp only [Chart.duration]
  field_simp [hC,ne_of_gt hc.1,ne_of_gt (hc.2 6)]

theorem normalized_combination {E : Type*} [AddCommGroup E] [Module ℚ E]
    (c : Chart) (hc : c.Valid) (m : Fin 3) (u : Fin 14 → E) :
    (A c)⁻¹ • (∑ i,factor c m i • u i)=∑ i,factorMeaning c m i • u i := by
  rw [smul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_smul,mul_comm,← div_eq_mul_inv,factor_ratio c hc m i]

theorem normalized_scaled_combination {E : Type*} [AddCommGroup E] [Module ℚ E]
    (c : Chart) (hc : c.Valid) (m : Fin 3) (C : ℚ) (hC : C≠0) (u : Fin 14 → E) :
    (C*A c)⁻¹ • (∑ i,factor c m i • (C • u i))=∑ i,factorMeaning c m i • u i := by
  rw [smul_sum]
  apply sum_congr rfl
  intro i _
  simp only [smul_smul]
  have h : (C*A c)⁻¹*(factor c m i*C)=factor c m i/A c := by
    field_simp [hC,ne_of_gt (A_pos c hc)]
  rw [h,factor_ratio c hc m i]

def alphaNumerator {E : Type*} [AddCommGroup E] [Module ℚ E]
    (c : Chart) (m : Fin 3) (u : Fin 8 → E) : E :=
  factor c m 0 • u 0-factor c m 1 • u 1-factor c m 2 • u 2-
    factor c m 3 • u 3-factor c m 4 • u 4-factor c m 5 • u 5+
    factor c m 0 • u 6-factor c m 6 • u 7

def betaNumerator {E : Type*} [AddCommGroup E] [Module ℚ E]
    (c : Chart) (m : Fin 3) (u : Fin 4 → E) : E :=
  factor c m 7 • u 0-factor c m 8 • u 1-factor c m 9 • u 2+factor c m 0 • u 3

def transverseANumerator {E : Type*} [AddCommGroup E] [Module ℚ E]
    (c : Chart) (m : Fin 3) (u : Fin 3 → E) : E :=
  factor c m 10 • u 0-factor c m 11 • u 1+factor c m 0 • u 2

def transverseBNumerator {E : Type*} [AddCommGroup E] [Module ℚ E]
    (c : Chart) (m : Fin 3) (u : Fin 3 → E) : E :=
  -factor c m 12 • u 0-factor c m 13 • u 1+factor c m 0 • u 2

private theorem inv_factor (c : Chart) (hc : c.Valid) (m : Fin 3) (i : Fin 14) :
    (A c)⁻¹*factor c m i=factorMeaning c m i := by
  rw [mul_comm,← div_eq_mul_inv,factor_ratio c hc m i]

theorem alpha_normalized {E : Type*} [AddCommGroup E] [Module ℚ E]
    (c : Chart) (hc : c.Valid) (m : Fin 3) (u : Fin 8 → E) :
    let p := c.physical m
    (A c)⁻¹ • alphaNumerator c m u=
      u 0-p.R • u 1-(p.rho*p.h/(p.Q*c.duration)) • u 2-
        (4*p.mu/p.h) • u 3-(p.rho*p.h/c.duration) • u 4-
        (p.Q*c.L m) • u 5+u 6-p.Q • u 7 := by
  simp only [alphaNumerator,smul_sub,smul_add,smul_smul,inv_factor c hc m]
  change (1 : ℚ) • u 0-_-_-_-_-_+(1 : ℚ) • u 6-_= _
  norm_num [factorMeaning,row14,Fin.val_ofNat,Fin.val_natCast]

theorem beta_normalized {E : Type*} [AddCommGroup E] [Module ℚ E]
    (c : Chart) (hc : c.Valid) (m : Fin 3) (u : Fin 4 → E) :
    let p := c.physical m
    (A c)⁻¹ • betaNumerator c m u=
      c.L m • u 0-(p.mu/(p.h*p.Q)) • u 1-(p.mu/p.h) • u 2+u 3 := by
  simp only [betaNumerator,smul_sub,smul_add,smul_smul,inv_factor c hc m]
  change _-_-_+(1 : ℚ) • u 3=_
  norm_num [factorMeaning,row14,Fin.val_ofNat,Fin.val_natCast]

theorem transverseA_normalized {E : Type*} [AddCommGroup E] [Module ℚ E]
    (c : Chart) (hc : c.Valid) (m : Fin 3) (u : Fin 3 → E) :
    let p := c.physical m
    (A c)⁻¹ • transverseANumerator c m u=
      c.k0 • u 0-((p.mu/p.h)*p.q2) • u 1+u 2 := by
  simp only [transverseANumerator,smul_sub,smul_add,smul_smul,inv_factor c hc m]
  change _-_+(1 : ℚ) • u 2=_
  norm_num [factorMeaning,row14,Fin.val_ofNat,Fin.val_natCast]

theorem transverseB_normalized {E : Type*} [AddCommGroup E] [Module ℚ E]
    (c : Chart) (hc : c.Valid) (m : Fin 3) (u : Fin 3 → E) :
    let p := c.physical m
    (A c)⁻¹ • transverseBNumerator c m u=
      -(p.q2*p.rho*p.h/c.duration) • u 0-(p.q2*(p.mu/p.h)*p.Q) • u 1+u 2 := by
  simp only [transverseBNumerator,smul_sub,smul_add,smul_smul,mul_neg,
    inv_factor c hc m]
  change -_ • u 0-_+(1 : ℚ) • u 2=_
  norm_num [factorMeaning,row14,Fin.val_ofNat,Fin.val_natCast]

theorem constants_smul (r a : ℚ) : r • constants a=constants (r*a) := by
  funext e
  simp only [constants,Pi.smul_apply,Polynomial.smul_eq_C_mul,← map_mul]

theorem constants_sub (a b : ℚ) : constants (a-b)=constants a-constants b := by
  funext e
  simp only [constants,Pi.sub_apply,map_sub]

theorem physical_Q_ne (c : Chart) (hc : c.Valid) (m : Fin 3) : (c.physical m).Q≠0 := by
  have hp := c.physical_positive hc m
  exact ne_of_gt (mul_pos hp.2.2.2.1 (sq_pos_of_pos hp.1))

theorem alpha_block (c : Chart) (hc : c.Valid) (m : Fin 3) (b : BlockData)
    (physical : b.physical=c.physical m) (duration : b.duration=c.duration)
    (i : Fin 3) (Lraw : ℚ) (longitudinal : affinePowers b.S i=c.L m*Lraw) :
    (A c)⁻¹ • alphaNumerator c m ![
      constants (affinePowers b.N i),constants (scalarPowers b.eta i),b.duration • b.Vt i,
      b.V i,b.duration • tailPieces (b.Wt i),Lraw • tailPieces (constants 1),
      derivativePieces (b.Z i),tailPieces (b.Z i)]=b.alpha i := by
  rw [alpha_normalized c hc m]
  change constants (affinePowers b.N i)-(c.physical m).R • constants (scalarPowers b.eta i)-
    ((c.physical m).rho*(c.physical m).h/((c.physical m).Q*c.duration)) • (b.duration • b.Vt i)-
    (4*(c.physical m).mu/(c.physical m).h) • b.V i-
    ((c.physical m).rho*(c.physical m).h/c.duration) • (b.duration • tailPieces (b.Wt i))-
    ((c.physical m).Q*c.L m) • (Lraw • tailPieces (constants 1))+
    derivativePieces (b.Z i)-(c.physical m).Q • tailPieces (b.Z i)=_
  rw [← physical,← duration]
  have hD : b.duration≠0 := by rw [duration]; exact ne_of_gt (c.duration_pos hc)
  have hQ : b.physical.Q≠0 := by rw [physical]; exact physical_Q_ne c hc m
  have f2 : b.physical.rho*b.physical.h/(b.physical.Q*b.duration)*b.duration=
      b.physical.rho*b.physical.h/b.physical.Q := by field_simp [hD,hQ]
  have f4 : b.physical.rho*b.physical.h/b.duration*b.duration=b.physical.rho*b.physical.h :=
    div_mul_cancel₀ _ hD
  have f5 : (b.physical.Q*c.L m)*Lraw=b.physical.Q*affinePowers b.S i := by
    rw [longitudinal]
    ring
  simp only [smul_smul,f2,f4,f5,constants_smul]
  rw [← constants_sub]
  rfl

theorem beta_block (c : Chart) (hc : c.Valid) (m : Fin 3) (b : BlockData)
    (physical : b.physical=c.physical m) (i : Fin 3) (Lraw : ℚ)
    (longitudinal : affinePowers b.S i=c.L m*Lraw) :
    (A c)⁻¹ • betaNumerator c m ![constants Lraw,derivativePieces (b.V i),b.W i,b.Z i]=b.beta i := by
  rw [beta_normalized c hc m]
  change c.L m • constants Lraw-((c.physical m).mu/((c.physical m).h*(c.physical m).Q)) •
    derivativePieces (b.V i)-((c.physical m).mu/(c.physical m).h) • b.W i+b.Z i=_
  rw [← physical,constants_smul,← longitudinal]
  have hQ : b.physical.Q≠0 := by rw [physical]; exact physical_Q_ne c hc m
  have hh : b.physical.h≠0 := by rw [physical]; exact ne_of_gt (c.physical_positive hc m).1
  have f : b.physical.mu/(b.physical.h*b.physical.Q)*b.physical.Q=b.physical.mu/b.physical.h := by
    field_simp [hQ,hh]
  simp only [BlockData.beta,smul_add,smul_smul,f]
  module

theorem transverseA_block (c : Chart) (hc : c.Valid) (m : Fin 3) (b : BlockData)
    (physical : b.physical=c.physical m) (i : Fin 3) (Traw : ℚ)
    (transverse : affinePowers b.gt i=c.k0*Traw) :
    (A c)⁻¹ • transverseANumerator c m ![constants Traw,derivativePieces (b.rotation i),b.ZB i]=
      b.fluxA i := by
  rw [transverseA_normalized c hc m]
  change c.k0 • constants Traw-(((c.physical m).mu/(c.physical m).h)*(c.physical m).q2) •
    derivativePieces (b.rotation i)+b.ZB i=_
  rw [← physical,constants_smul,← transverse]
  rfl

theorem transverseB_block (c : Chart) (hc : c.Valid) (m : Fin 3) (b : BlockData)
    (physical : b.physical=c.physical m) (duration : b.duration=c.duration) (i : Fin 3) :
    (A c)⁻¹ • transverseBNumerator c m ![b.duration • b.Bt i,b.rotation i,derivativePieces (b.ZB i)]=
      b.fluxB i := by
  rw [transverseB_normalized c hc m]
  change -((c.physical m).q2*(c.physical m).rho*(c.physical m).h/c.duration) •
    (b.duration • b.Bt i)-((c.physical m).q2*((c.physical m).mu/(c.physical m).h)*(c.physical m).Q) •
      b.rotation i+derivativePieces (b.ZB i)=_
  rw [← physical,← duration]
  have hD : b.duration≠0 := by rw [duration]; exact ne_of_gt (c.duration_pos hc)
  have f : -(b.physical.q2*b.physical.rho*b.physical.h/b.duration)*b.duration=
      -(b.physical.q2*b.physical.rho*b.physical.h) := by field_simp [hD]
  simp only [smul_smul,f,BlockData.fluxB,smul_add]
  module

def common (c : Chart) : ℚ := 2*c.P*(2520^2*93)*2^91
def iDenominator (c : Chart) (C N : ℚ) : ℚ := C^2*(A c)^2*N*Wden c*c.P
def kDenominator (c : Chart) (C : ℚ) : ℚ := C^2*c.a 6*c.P^4*540
def eDenominator (c : Chart) (C N : ℚ) : ℚ := C^2*N*Eden c

theorem common_pos (c : Chart) (hc : c.Valid) : 0<common c := by
  unfold common
  positivity [hc.1]

theorem iDenominator_pos (c : Chart) (hc : c.Valid) (C N : ℚ) (hC : 0<C) (hN : 0<N) :
    0 < iDenominator c C N :=
  mul_pos (mul_pos (mul_pos (mul_pos (sq_pos_of_pos hC) (sq_pos_of_pos (A_pos c hc))) hN)
    (Wden_pos c hc)) hc.1

theorem kDenominator_pos (c : Chart) (hc : c.Valid) (C : ℚ) (hC : 0<C) :
    0<kDenominator c C :=
  mul_pos (mul_pos (mul_pos (sq_pos_of_pos hC) (hc.2 6)) (pow_pos hc.1 4)) (by norm_num)

theorem eDenominator_pos (c : Chart) (hc : c.Valid) (C N : ℚ) (hC : 0<C) (hN : 0<N) :
    0<eDenominator c C N := mul_pos (mul_pos (sq_pos_of_pos hC) hN) (Eden_pos c hc)

def momentumRatio (c : Chart) (C N : ℚ) (m : Fin 3) (raw : Fin 4 → ℚ) : ℚ :=
  c.a 6*(∑ i,weight c m i*raw i)/iDenominator c C N

def kinematicRatio (c : Chart) (C : ℚ) (m : Fin 3) (raw : ℚ) : ℚ :=
  Rnum c m*raw/kDenominator c C

def energyRatio (c : Chart) (C N : ℚ) (m : Fin 3) (raw : Fin 4 → ℚ) : ℚ :=
  (∑ i,energyWeight c m i*raw i)/eDenominator c C N

theorem momentum_normalizer (c : Chart) (hc : c.Valid) (C N : ℚ) (m : Fin 3)
    (raw : Fin 4 → ℚ) :
    momentumRatio c C N m raw=c.duration*
      ∑ i,weightMeaning c m i*(raw i/(C^2*(A c)^2*N)) := by
  simp only [momentumRatio,iDenominator,mul_sum,sum_div]
  apply sum_congr rfl
  intro i _
  rw [← weight_ratio c hc m i]
  simp only [Chart.duration,div_eq_mul_inv,mul_inv_rev]
  ring

theorem kinematic_moment_normalizer (c : Chart) (hc : c.Valid) (C : ℚ) (hC : C≠0)
    (m : Fin 3) (raw : ℚ) :
    kinematicRatio c C m raw=c.duration*(c.physical m).R*
      (raw/(C^2*(c.a 6)^2*540)) := by
  rw [kinematicRatio,← restoring_ratio c hc m]
  simp only [kDenominator,Chart.duration]
  field_simp [hC,ne_of_gt hc.1,ne_of_gt (hc.2 6)]

theorem energy_normalizer (c : Chart) (hc : c.Valid) (C N : ℚ) (m : Fin 3)
    (raw : Fin 4 → ℚ) :
    energyRatio c C N m raw=∑ i,energyMeaning c m i*(raw i/(C^2*N)) := by
  simp only [energyRatio,eDenominator,sum_div]
  apply sum_congr rfl
  intro i _
  rw [← energy_weight_ratio c hc m i]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def blockMoments (b : BlockData) : Fin 4 → ℚ :=
  row4 (timeProductMoment b.alpha b.alpha) (timeProductMoment b.beta b.beta)
    (timeProductMoment b.fluxA b.fluxA) (timeProductMoment b.fluxB b.fluxB)

def endpointMoments (v B : Primal) (eta : ℚ) : Fin 4 → ℚ :=
  let V := primalLocal v
  let W := forwardPieces V
  row4 (productMoment W W) (productMoment V V)
    (productMoment (primalLocal B) (primalLocal B)) (eta^2)

/-- The caller here is the source proof of the actual normalized moments,
not a runtime supplied charge or inequality. -/
theorem momentum_block (c : Chart) (hc : c.Valid) (C N : ℚ) (m : Fin 3)
    (b : BlockData) (physical : b.physical=c.physical m) (duration : b.duration=c.duration)
    (raw : Fin 4 → ℚ)
    (moments : ∀ i,raw i/(C^2*(A c)^2*N)=blockMoments b i) :
    momentumRatio c C N m raw=b.I := by
  rw [momentum_normalizer c hc C N m raw]
  simp only [moments,weightMeaning]
  rw [← physical,← duration]
  simp only [Fin.sum_univ_succ]
  change b.duration*(b.physical.h/(4*b.physical.mu)*timeProductMoment b.alpha b.alpha+
    ((b.physical.h/b.physical.mu)*b.physical.Q*timeProductMoment b.beta b.beta+
      (b.physical.h/(b.physical.mu*b.physical.q2)*timeProductMoment b.fluxA b.fluxA+
        (b.physical.h/(b.physical.mu*b.physical.q2*b.physical.Q)*timeProductMoment b.fluxB b.fluxB+0))))=_
  unfold BlockData.I
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem kinematic_block (c : Chart) (hc : c.Valid) (C : ℚ) (hC : C≠0) (m : Fin 3)
    (b : BlockData) (physical : b.physical=c.physical m) (duration : b.duration=c.duration)
    (raw : ℚ) (moment : raw/(C^2*(c.a 6)^2*540)=scalarTimeMoment b.kappa) :
    kinematicRatio c C m raw=b.K := by
  rw [kinematic_moment_normalizer c hc C hC m raw,moment,← physical,← duration]
  rfl

theorem energy_block (c : Chart) (hc : c.Valid) (C N : ℚ) (m : Fin 3)
    (v B : Primal) (eta : ℚ) (raw : Fin 4 → ℚ)
    (moments : ∀ i,raw i/(C^2*N)=endpointMoments v B eta i) :
    energyRatio c C N m raw=PiecewiseCharge.endpointEnergy (c.physical m) v B eta := by
  rw [energy_normalizer c hc C N m raw]
  simp only [moments,Fin.sum_univ_succ]
  change (c.physical m).rho*(c.physical m).h/2*productMoment (forwardPieces (primalLocal v)) (forwardPieces (primalLocal v))+
    ((c.physical m).rho*(c.physical m).h/(2*(c.physical m).Q)*productMoment (primalLocal v) (primalLocal v)+
      ((c.physical m).rho*(c.physical m).h*(c.physical m).q2/2*productMoment (primalLocal B) (primalLocal B)+
        ((c.physical m).R/2*eta^2+0)))=_
  unfold PiecewiseCharge.endpointEnergy
  ring

def momentumCellRatio (c : Chart) (C N : ℚ) (raw : Fin 3 → Fin 2 → Fin 4 → ℚ) : ℚ :=
  c.a 6*(∑ m,∑ p,∑ i,weight c m i*raw m p i)/iDenominator c C N

def kinematicCellRatio (c : Chart) (C : ℚ) (raw : Fin 3 → Fin 2 → ℚ) : ℚ :=
  (∑ m,∑ p,Rnum c m*raw m p)/kDenominator c C

def energyCellRatio (c : Chart) (C N : ℚ) (raw : Fin 3 → Fin 2 → Fin 4 → ℚ) : ℚ :=
  (∑ m,∑ p,∑ i,energyWeight c m i*raw m p i)/eDenominator c C N

theorem momentum_cell_sum (c : Chart) (C N : ℚ) (raw : Fin 3 → Fin 2 → Fin 4 → ℚ) :
    momentumCellRatio c C N raw=∑ m,∑ p,momentumRatio c C N m (raw m p) := by
  simp only [momentumCellRatio,momentumRatio,mul_sum,sum_div]

theorem kinematic_cell_sum (c : Chart) (C : ℚ) (raw : Fin 3 → Fin 2 → ℚ) :
    kinematicCellRatio c C raw=∑ m,∑ p,kinematicRatio c C m (raw m p) := by
  simp only [kinematicCellRatio,kinematicRatio,sum_div]

theorem energy_cell_sum (c : Chart) (C N : ℚ) (raw : Fin 3 → Fin 2 → Fin 4 → ℚ) :
    energyCellRatio c C N raw=∑ m,∑ p,energyRatio c C N m (raw m p) := by
  simp only [energyCellRatio,energyRatio,sum_div]

theorem momentum_cell (chart : Chart) (hc : chart.Valid) (C N : ℚ) (c : CellData)
    (parameters : c.parameters=chart.parameters) (duration : c.duration=chart.duration)
    (raw : Fin 3 → Fin 2 → Fin 4 → ℚ)
    (moments : ∀ m p i,raw m p i/(C^2*(A chart)^2*N)=blockMoments (c.block m p) i) :
    momentumCellRatio chart C N raw=c.I := by
  rw [momentum_cell_sum]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro p _
  apply momentum_block chart hc C N m (c.block m p) _ duration _ (moments m p)
  change parameterScales c.parameters m=chart.physical m
  rw [parameters]
  rfl

theorem kinematic_cell (chart : Chart) (hc : chart.Valid) (C : ℚ) (hC : C≠0) (c : CellData)
    (parameters : c.parameters=chart.parameters) (duration : c.duration=chart.duration)
    (raw : Fin 3 → Fin 2 → ℚ)
    (moments : ∀ m p,raw m p/(C^2*(chart.a 6)^2*540)=scalarTimeMoment (c.block m p).kappa) :
    kinematicCellRatio chart C raw=c.K := by
  rw [kinematic_cell_sum]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro p _
  apply kinematic_block chart hc C hC m (c.block m p) _ duration _ (moments m p)
  change parameterScales c.parameters m=chart.physical m
  rw [parameters]
  rfl

theorem energy_cell (chart : Chart) (hc : chart.Valid) (C N : ℚ) (c : CellData)
    (parameters : c.parameters=chart.parameters)
    (raw : Fin 3 → Fin 2 → Fin 4 → ℚ)
    (moments : ∀ m p i,raw m p i/(C^2*N)=endpointMoments
      ((c.states 2).poloidal m p) ((c.states 2).transverse m p) ((c.states 2).height m p) i) :
    energyCellRatio chart C N raw=c.endpointEnergy := by
  rw [energy_cell_sum]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro p _
  rw [energy_block chart hc C N m _ _ _ _ (moments m p),parameters]
  rfl

end
end Navier.FreeSurface.PiecewiseCharge.ChartAlgebra
