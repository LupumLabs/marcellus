import Navier.Analysis.ShearColumnEnsembleError
import Mathlib.Tactic.Positivity

/-!
# Integer replay of the two constant-direction moment slabs

The three degree-19 polynomials use units of 10⁻¹⁶ in normalized
time. Their coefficients are proposals. Bound the full residual
by the sum of the larger absolute coefficient at the two time
endpoints. The second slab starts at the exact first polynomial
endpoint, so the two squared errors add without a jump charge.
-/

namespace Navier.Shear.Nonlinear.Column.Ensemble.Replay

open Finset

set_option autoImplicit false

abbrev Row := List ℤ

def unit : ℤ := 10^16
def den : ℤ := 21125
def clock : ℤ := 200000000000

def coeff (p : Row) (n : ℕ) := p.getD n 0

def slope (p : Row) (n : ℕ) : ℤ := (n+1:ℕ) * coeff p (n+1)

def rhs (p q v : Row) (a b c d : ℤ) (n : ℕ) : ℤ :=
  a * coeff p n + b * coeff q n + c * coeff v n + if n = 0 then d * unit else 0

def cost (p : Row) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  let z := slope p n * den * clock
  max |z - 64829497290 * f n| |z - 64829497291 * f n|

def total (p : Row) (f : ℕ → ℤ) : ℤ :=
  ((List.range 20).map (cost p f)).sum

noncomputable section

def eval (f : ℕ → ℤ) (x : ℝ) := ∑ n ∈ range 20, (f n:ℝ)*x^n
def curve (p : Row) (x : ℝ) := eval (coeff p) x / unit

private theorem deriv (p : Row) (endpt : coeff p 20 = 0) (x : ℝ) :
    HasDerivAt (curve p) (eval (slope p) x / unit) x := by
  have h (n : ℕ) : HasDerivAt (fun y : ℝ => (coeff p n:ℝ)*y^n)
      ((coeff p n:ℝ)*(n*x^(n-1))) x := by
    simpa using ((hasDerivAt_id' x).pow n).const_mul (coeff p n:ℝ)
  apply HasDerivAt.div_const
  refine (HasDerivAt.fun_sum (u := range 20) (fun n _ => h n)).congr_deriv ?_
  unfold eval
  rw [show 20 = 19 + 1 by rfl,sum_range_succ',sum_range_succ (fun n => (slope p n:ℝ)*x^n)]
  simp [slope,endpt, mul_assoc, mul_comm]

private theorem value (p q v : Row) (a b c d : ℤ) (x : ℝ) :
    eval (rhs p q v a b c d) x / unit =
      a * curve p x + b * curve q x + c * curve v x + d := by
  simp only [eval,curve,rhs,Int.cast_add,Int.cast_mul,Int.cast_ite,Int.cast_zero,
    add_mul,ite_mul,zero_mul,sum_add_distrib,mul_assoc,← mul_sum]
  simp [unit]
  ring

private theorem at_zero (p : Row) : curve p 0 = (coeff p 0:ℝ)/unit := by
  simp [curve,eval,zero_pow_eq]

def endpoint (p : Row) : ℤ := ((List.range 20).map (coeff p)).sum

private theorem at_one (p : Row) : curve p 1 = (endpoint p:ℝ)/unit := by
  simp only [curve,eval,endpoint,one_pow,mul_one]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Int.cast_sum]

private theorem each {h : ℝ} (lo : 0.32414748645 ≤ h) (hi : h ≤ 0.324147486455)
    (p : Row) (f : ℕ → ℤ) (i : ℕ) :
    |(slope p i:ℝ)*den*clock - h*clock*(f i)| ≤ (cost p f i:ℝ) := by
  have l : |(slope p i:ℝ)*den*clock - 64829497290*(f i)| ≤ (cost p f i:ℝ) := by
    exact_mod_cast (le_max_left _ _ : |slope p i*den*clock - 64829497290*f i| ≤ cost p f i)
  have u : |(slope p i:ℝ)*den*clock - 64829497291*(f i)| ≤ (cost p f i:ℝ) := by
    exact_mod_cast (le_max_right _ _ : |slope p i*den*clock - 64829497291*f i| ≤ cost p f i)
  rw [abs_le] at l u ⊢
  unfold clock at *
  push_cast at *
  rcases le_total 0 (f i:ℝ) with a|a
  · constructor <;> linarith only [l,u, mul_le_mul_of_nonneg_right lo a,
      mul_le_mul_of_nonneg_right hi a]
  constructor <;> linarith only [l,u, mul_le_mul_of_nonpos_right lo a,
    mul_le_mul_of_nonpos_right hi a]

def allowance : ℤ := 8450000000000000000000

private theorem residual {h x : ℝ} (lo : 0.32414748645 ≤ h) (hi : h ≤ 0.324147486455)
    (hx : x ∈ Set.Ioo 0 1) {p : Row} {f : ℕ → ℤ} (budget : total p f ≤ allowance) :
    |eval (slope p) x / unit - h * (eval f x / unit / den)| ≤ 0.0000000002 := by
  have cap : ∑ i ∈ range 20, (cost p f i:ℝ) ≤ (allowance:ℝ) := by
    unfold total at budget
    rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range] at budget
    exact_mod_cast budget
  let w := fun i => ((slope p i:ℝ)*den*clock - h*clock*(f i))*x^i
  have test : |∑ i ∈ range 20, w i| ≤ (allowance:ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans cap)
    intro i _
    unfold w
    rw [abs_mul,abs_of_pos (pow_pos hx.1 i)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1.le hx.2.le)).trans
      (each lo hi p f i)
  have eq : ∑ i ∈ range 20, w i =
      eval (slope p) x * den * clock - h*clock*eval f x := by
    simp only [w,eval,sum_mul,mul_sum,← sum_sub_distrib,sub_mul,mul_assoc]
    apply sum_congr rfl
    intros
    ring
  rw [eq,abs_le] at test
  rw [abs_le]
  norm_num [unit,clock,den,allowance] at test ⊢
  constructor <;> linarith only [test]

private def firstS : Row := [
  69300000000000000, -4845755578244527, -38618666475743081, 9959414294759820,
  3056263127182630, -1208275751241007, -574086719237, 42704618185194,
  -3936451611218, -557824367356, 106453586276, 355688269,
  -1220812439, 66289531, 6458669, -788792,
  -3425, 4461, -167, -13]

private def firstR : Row := [
  1900000000000000, -468767134254385, 16570298113745373, -5991938546673320,
  -638590300862750, 503690538491653, -26985558165818, -15283285383897,
  2157729335747, 136073241042, -45643163820, 1234747250,
  437961832, -36777850, -1627560, 340852,
  -5725, -1613, 94, 3]

private def firstV : Row := [
  1700000000000000, 73162350970637025, -16116441277764664, -14346309496313727,
  4688872380976196, 366799257978983, -277344394769798, 16384662473293,
  5845342472461, -820409899328, -35666922801, 13493221928,
  -432654000, -103891919, 9040680, 288235,
  -69368, 1452, 277, -17]

private def secondS : Row := [
  37680721532623588, -27212583591283610, 8198361024834440, 4834014534260965,
  -2437393935023378, 131030011118485, 108181160349076, -21496683896524,
  -271372142104, 516169179298, -50077465483, -2759362107,
  859871693, -41757340, -4483133, 640608,
  -12351, -3044, 246, 1]

private def secondR : Row := [
  11834673620947108, 38257402726791350, -17451595251207604, -3855193608495611,
  3352373018770121, -398685298556881, -110602389939820, 32226164973133,
  -1088328728686, -596798441951, 83151438013, 746117976,
  -1087422047, 81317729, 3501047, -876285,
  34670, 3051, -364, 6]

private def secondV : Row := [
  49199314334804908, -10820165310119625, -24508050660496640, 11686841269000096,
  192706434769295, -987719124997662, 164834283104546, 13052861981431,
  -6509322611199, 476263130549, 66535595916, -13459836701,
  377229076, 108974462, -11648681, -14322,
  79637, -4903, -132, 31]

/-- The direction is (c,d)/65. The common denominator for the
right hand sides is 5·65². -/
structure Piece where
  c : ℤ
  d : ℤ
  p : Row
  q : Row
  v : Row

def first : Piece := ⟨-60,25,firstS,firstR,firstV⟩
def second : Piece := ⟨-39,52,secondS,secondR,secondV⟩

namespace Piece

variable (a : Piece)

def fp := rhs a.p a.q a.v (-den) 0 (1170*a.c) (6*den)
def fq := rhs a.p a.q a.v 0 (-2*den) (1170*a.d) 0
def fv := rhs a.p a.q a.v (-1170*a.c) (-1170*a.d) (-5*(a.c^2+2*a.d^2)) 0

def charge (i : Fin 3) : ℤ :=
  match i with
  | 0 => total a.p a.fp
  | 1 => total a.q a.fq
  | 2 => total a.v a.fv

def Valid := ∀ i, a.charge i ≤ allowance

private theorem propagate {s r A : ℝ → ℝ} {l u : ℝ}
    (path : Slab s r A (18/5) (a.c/65) (a.d/65) l u)
    (lo : 0.32414748645 ≤ u-l) (hi : u-l ≤ 0.324147486455)
    (zero : coeff a.p 20 = 0 ∧ coeff a.q 20 = 0 ∧ coeff a.v 20 = 0)
    (ok : a.Valid) :
    (s u - (endpoint a.p:ℝ)/unit)^2 + (r u - (endpoint a.q:ℝ)/unit)^2 +
      (A u - (endpoint a.v:ℝ)/unit)^2 ≤
    (s l - (coeff a.p 0:ℝ)/unit)^2 + (r l - (coeff a.q 0:ℝ)/unit)^2 +
      (A l - (coeff a.v 0:ℝ)/unit)^2 + 6*0.0000000002^2 := by
  rw [← at_one,← at_one,← at_one,← at_zero,← at_zero,← at_zero]
  apply path.error (by linarith only [lo])
  · exact ⟨fun x _ => (deriv _ zero.1 x).continuousAt.continuousWithinAt,
      fun x _ => (deriv _ zero.2.1 x).continuousAt.continuousWithinAt,
      fun x _ => (deriv _ zero.2.2 x).continuousAt.continuousWithinAt⟩
  intro x hx
  refine ⟨_,_,_,(deriv _ zero.1 x).congr_deriv ?_, (deriv _ zero.2.1 x).congr_deriv ?_,
    (deriv _ zero.2.2 x).congr_deriv ?_,
    residual lo hi hx (p := a.p) (f := a.fp) (ok 0),
    residual lo hi hx (p := a.q) (f := a.fq) (ok 1),
    residual lo hi hx (p := a.v) (f := a.fv) (ok 2)⟩
  all_goals
    simp only [fp,fq,fv,value]
    unfold den
    push_cast
    ring

end Piece

theorem budgets : first.Valid ∧ second.Valid := by
  unfold Piece.Valid
  decide +kernel

theorem endpoints (valid : first.Valid ∧ second.Valid) {T : ℝ} {s r A : ℝ → ℝ} (time : T ∈ Set.Icc 0.64829497290 0.64829497291)
    (left : Slab s r A (18/5) (-12/13) (5/13) 0 (T/2))
    (right : Slab s r A (18/5) (-3/5) (4/5) (T/2) T)
    (hs : s 0 = 6.93) (hr : r 0 = 0.19) (ha : A 0 = 0.17) :
    1.7431988743 < r T - 1.4227008 ∧ r T - 1.4227008 < 1.7431988758 ∧
      11.91 < (r (T/2)^2 + (A (T/2)*(4/5))^2) - (r (T/2)^2 + (A (T/2)*(5/13))^2) := by
  have h := first.propagate (s := s) (r := r) (A := A) (l := 0) (u := T/2)
    (by norm_num [first] at ⊢ left; exact left) (by linarith [time.1]) (by linarith [time.2])
    (by decide) valid.1
  have g := second.propagate (s := s) (r := r) (A := A) (l := T/2) (u := T)
    (by norm_num [second] at ⊢ right; exact right) (by linarith [time.1]) (by linarith [time.2])
    (by decide) valid.2
  have data :
      coeff first.p 0 = 69300000000000000 ∧ coeff first.q 0 = 1900000000000000 ∧
      coeff first.v 0 = 1700000000000000 ∧ endpoint first.p = coeff second.p 0 ∧
      endpoint first.q = coeff second.q 0 ∧ endpoint first.v = coeff second.v 0 ∧
      coeff second.v 0 = 49199314334804908 ∧ endpoint second.q = 31658996750224955 := by
    decide +kernel
  obtain ⟨p,q,v,j,k,l,m,n⟩ := data
  rw [p,q,v,j,k,l,m,hs,hr,ha] at h
  rw [m,n] at g
  have endR : (r T - 3.1658996750224955)^2 ≤ 12*0.0000000002^2 := by
    norm_num [unit] at h g
    linarith only [h,g, sq_nonneg (s T - (endpoint second.p:ℝ)/10000000000000000),
      sq_nonneg (A T - (endpoint second.v:ℝ)/10000000000000000)]
  have midA : (A (T/2)-4.9199314334804908)^2 ≤ 6*0.0000000002^2 := by
    norm_num [unit] at h
    linarith only [h, sq_nonneg (s (T/2) - (coeff second.p 0:ℝ)/10000000000000000),
      sq_nonneg (r (T/2) - (coeff second.q 0:ℝ)/10000000000000000)]
  have e : |r T - 3.1658996750224955| ≤ 0.0000000007 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num),sq_abs]
    linarith only [endR]
  have w : 4.9199 ≤ A (T/2) := by
    linarith only [midA,sq_nonneg (A (T/2) - 4.9199)]
  refine ⟨by linarith only [(abs_le.mp e).1],by linarith only [(abs_le.mp e).2],?_⟩
  linarith only [mul_self_le_mul_self (by norm_num) w]

end
end Navier.Shear.Nonlinear.Column.Ensemble.Replay

/-- info: 'Navier.Shear.Nonlinear.Column.Ensemble.Replay.budgets' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Ensemble.Replay.budgets

/-- info: 'Navier.Shear.Nonlinear.Column.Ensemble.Replay.endpoints' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Ensemble.Replay.endpoints
