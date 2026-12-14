import Navier.RegisteredSchur.RectangularField
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.TraceCoordinates

/-!
# Registered velocity columns and the eliminated space

The source orders its twenty strips by cell, component family, and polynomial
degree. A velocity column on a square of side `h` has factor `h` in the
normalized two-dimensional L² chart. A scalar gradient already has the
inverse-side derivative factor canceled by the same chart normalization.
-/

namespace Navier.RegisteredSchur.RegisteredVelocity

open Polynomial TraceSchur RegisteredTrace RectangularField
open Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling
open Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair
  (coarsePair)
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false
set_option warningAsError true
noncomputable section

abbrev Slot (p : ℕ) := Fin 5 × Fin 4 × Fin p
abbrev Coeff (p : ℕ) := Slot p → ℝ

def side (c : Fin 5) : ℝ := if c=0 then 1 else 1/2

/-- The component flag and two Legendre degrees of source strips a,b,c,d. -/
def signature (p : ℕ) (k : Fin 4) (j : Fin p) : Bool × (ℕ × ℕ) :=
  ![(true,p,j.val),(true,j.val,p-1),(false,j.val,p),(false,p-1,j.val)] k

def component (horizontal : Bool) (f : ScalarField) : Field :=
  if horizontal then WithLp.toLp 2 (f,0) else WithLp.toLp 2 (0,f)

/-- The four terminal modes per cell, in the common physical Hilbert space. -/
def slotField (p : ℕ) (i : Slot p) : PatchField :=
  let t := signature p i.2.1 i.2.2
  onCell i.1 (side i.1 • component t.1 (tensor unitSquare (mode t.2.1) (mode t.2.2)))

def synthesis (p : ℕ) : Coeff p →ₗ[ℝ] PatchField :=
  Fintype.linearCombination ℝ (slotField p)

private def coord (p : ℕ) (c : Fin 5) (s : Fin 4) (k : ℕ) : Coeff p →ₗ[ℝ] ℝ :=
  if h : k<p then LinearMap.proj (c,s,⟨k,h⟩) else 0

/-- The two chains use `j = a+2`, with `a` running from zero to `p-3`.
The last row is the shared corner. -/
abbrev LocalRow (p : ℕ) := (Fin (p-2) × Bool) ⊕ Unit

def localRow (p : ℕ) (c : Fin 5) : LocalRow p → (Coeff p →ₗ[ℝ] ℝ)
  | .inl (a,swap) =>
    let hi := if swap then (2 : Fin 4) else 0
    let lo := if swap then (1 : Fin 4) else 3
    (1/(2*(p:ℝ)+1)) • coord p c hi (a.val+1) -
      (1/(2*(a.val:ℝ)+5)) • coord p c lo (a.val+2) +
      (1/(2*(a.val:ℝ)+1)) • coord p c lo a.val
  | .inr () =>
    (1/(2*(p:ℝ)+1)) • (coord p c 0 (p-1) - coord p c 2 (p-1)) -
    (1/(2*(p:ℝ)-3)) • (coord p c 1 (p-2) - coord p c 3 (p-2))

def localRows (p : ℕ) : Coeff p →ₗ[ℝ] (Fin 5 → LocalRow p → ℝ) :=
  LinearMap.pi fun c => LinearMap.pi (localRow p c)

/-- The four quotient rows of each intact cell in the named order. -/
def quotientRow (p : ℕ) (c : Fin 5) : Fin 4 → (Coeff p →ₗ[ℝ] ℝ) :=
  ![coord p c 1 0,coord p c 3 0,
    coord p c 1 1 - (3/(2*(p:ℝ)+1)) • coord p c 2 0,
    coord p c 3 1 - (3/(2*(p:ℝ)+1)) • coord p c 0 0]

def quotientRows (p : ℕ) : Coeff p →ₗ[ℝ] ConstrainedShell.LocalQuotients ℝ :=
  LinearMap.pi fun c => LinearMap.pi (quotientRow p c)

def zeroKernel (p : ℕ) : Submodule ℝ (Coeff p) :=
  (localRows p).ker ⊓ (quotientRows p).ker

/-- The physical eliminated velocity directions are the synthesis of the five
local simultaneous kernels of the recurrence/corner matrix and quotient map. -/
def eliminated (p : ℕ) : Submodule ℝ PatchField :=
  ((synthesis p).comp (zeroKernel p).subtype).range

instance eliminated_finite (p : ℕ) : FiniteDimensional ℝ (eliminated p) := by
  unfold eliminated
  infer_instance

theorem mem_eliminated_iff (p : ℕ) (u : PatchField) : u ∈ eliminated p ↔
    ∃ x : Coeff p, localRows p x=0 ∧ quotientRows p x=0 ∧ synthesis p x=u := by
  constructor
  · rintro ⟨⟨x,hl,hq⟩,hx⟩
    exact ⟨x,hl,hq,hx⟩
  · rintro ⟨x,hl,hq,hx⟩
    exact ⟨⟨x,hl,hq⟩,hx⟩

private theorem component_inner (a b : Bool) (f g : ScalarField) :
    ⟪component a f,component b g⟫ = if a=b then ⟪f,g⟫ else 0 := by
  cases a <;> cases b <;> simp [component,WithLp.prod_inner_apply]

private theorem modeTensor_inner (i j k l : ℕ) :
    ⟪tensor unitSquare (mode i) (mode j),tensor unitSquare (mode k) (mode l)⟫ =
      if i=k ∧ j=l then 1/((2*(i:ℝ)+1)*(2*(j:ℝ)+1)) else 0 := by
  rw [inner_tensor,Rectangle.inter_self,tensorPair]
  simp only [axisPair_eq_pairOn unitSquare_ordered.1,axisPair_eq_pairOn unitSquare_ordered.2]
  change coarsePair (mode i) (mode k) * coarsePair (mode j) (mode l) = _
  rw [mode_gram,mode_gram]
  split_ifs <;> simp_all [one_div,mul_comm]

private theorem signature_injective (p : ℕ) : Function.Injective
    (fun i : Fin 4 × Fin p => signature p i.1 i.2) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ h
  have hi := i.isLt
  have hj := j.isLt
  fin_cases s <;> fin_cases t <;> simp [signature] at h ⊢ <;> omega

/-- The positive diagonal of the exact physical velocity mass. -/
def slotMass (p : ℕ) (i : Slot p) : ℝ :=
  let t := signature p i.2.1 i.2.2
  (side i.1)^2 / ((2*(t.2.1:ℝ)+1)*(2*(t.2.2:ℝ)+1))

theorem slotMass_pos (p : ℕ) (i : Slot p) : 0 < slotMass p i := by
  have h : 0 < side i.1 := by unfold side; split <;> norm_num
  unfold slotMass
  positivity

theorem slot_gram (p : ℕ) (i j : Slot p) :
    ⟪slotField p i,slotField p j⟫ = if i=j then slotMass p i else 0 := by
  let u := signature p i.2.1 i.2.2
  let v := signature p j.2.1 j.2.2
  have huniq : i=j ↔ i.1=j.1 ∧ u.1=v.1 ∧ u.2.1=v.2.1 ∧ u.2.2=v.2.2 := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl,rfl,rfl⟩
    · rintro ⟨hc,ha,hx,hy⟩
      exact Prod.ext hc (signature_injective p (Prod.ext ha (Prod.ext hx hy)))
  rw [slotField,slotField,inner_onCell,real_inner_smul_left,real_inner_smul_right,
    component_inner,modeTensor_inner]
  simp only [huniq]
  change (if i.1=j.1 then side i.1 * (side j.1 *
    (if u.1=v.1 then (if u.2.1=v.2.1 ∧ u.2.2=v.2.2 then _ else 0) else 0)) else 0) = _
  split_ifs <;> simp_all [slotMass,u,div_eq_mul_inv,pow_two,mul_assoc]

/-- Pairing a registered velocity column against a scalar gradient on any
subrectangle contained in the same cell gives the source's one-side factor.
The supported coarse quarter tensors enter this formula through their actual integration limits. -/
theorem gradient_slot (p : ℕ) (i : Slot p) (c : Fin 5) (R : Rectangle)
    (hR : R.Within unitSquare) (a b : ℝ[X]) :
    let t := signature p i.2.1 i.2.2
    ⟪onCell c (gradient R a b),slotField p i⟫ =
      if c=i.1 then side i.1 *
        (if t.1 then tensorPair R a.derivative b (mode t.2.1) (mode t.2.2)
         else tensorPair R a b.derivative (mode t.2.1) (mode t.2.2)) else 0 := by
  dsimp only
  rw [slotField,inner_onCell,real_inner_smul_right]
  split_ifs with hc axis <;> simp_all [gradient,component,WithLp.prod_inner_apply,inner_tensor,
    Rectangle.inter_eq_left hR]

/-- Reading one physical Legendre moment returns its mass times its coefficient. -/
theorem read_synthesis (p : ℕ) (x : Coeff p) (i : Slot p) :
    ⟪slotField p i,synthesis p x⟫=slotMass p i * x i := by
  simp [synthesis,Fintype.linearCombination_apply,inner_sum,real_inner_smul_right,slot_gram,
    mul_ite,mul_comm]

theorem synthesis_injective (p : ℕ) : Function.Injective (synthesis p) := by
  intro x y h
  funext i
  exact mul_left_cancel₀ (slotMass_pos p i).ne'
    ((read_synthesis p x i).symm.trans ((congrArg (fun v => ⟪slotField p i,v⟫) h).trans
      (read_synthesis p y i)))

theorem synthesis_norm_sq (p : ℕ) (x : Coeff p) :
    ‖synthesis p x‖^2 = ∑ i, slotMass p i*(x i)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; rw [synthesis,Fintype.linearCombination_apply]
  simp only [sum_inner,real_inner_smul_left,read_synthesis]
  apply Finset.sum_congr rfl
  intro i _; ring

private def traceCoord (c : Fin 5) (s : Fin 4) : ConstrainedShell.LocalQuotients ℝ →ₗ[ℝ] ℝ :=
  (LinearMap.proj s : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).comp (LinearMap.proj c)

private def seed (c : Fin 5) (d : Bool) (j : ℕ) : ConstrainedShell.LocalQuotients ℝ →ₗ[ℝ] ℝ :=
  if j=0 then traceCoord c (if d then 1 else 0)
  else if j=1 then traceCoord c (if d then 3 else 2) else 0

/-- The sparse local right inverse used in the exact assembly. Only the
a-strip carries the corner value; the terminal c value is zero. -/
private def highStrip (p : ℕ) (c : Fin 5) (a : Bool) (j : ℕ) :
    ConstrainedShell.LocalQuotients ℝ →ₗ[ℝ] ℝ :=
  if j=0 then 0 else if j=p-1 then
    if a then ((2*(p:ℝ)+1)/(2*p-3)) • (seed c false (p-2) - seed c true (p-2)) else 0
  else (2*(p:ℝ)+1) •
    ((1/(2*(j:ℝ)+3)) • seed c a (j+1) - (1/(2*(j:ℝ)-1)) • seed c a (j-1))

private def liftAt (p : ℕ) (c : Fin 5) (j : ℕ) :
    Fin 4 → (ConstrainedShell.LocalQuotients ℝ →ₗ[ℝ] ℝ) :=
  ![highStrip p c true j,seed c false j,highStrip p c false j,seed c true j]

def localLift (p : ℕ) : ConstrainedShell.LocalQuotients ℝ →ₗ[ℝ] Coeff p :=
  LinearMap.pi fun i => liftAt p i.1 i.2.2.val i.2.1

private theorem coord_lift (p : ℕ) (c : Fin 5) (s : Fin 4) (j : ℕ) (hj : j<p)
    (z : ConstrainedShell.LocalQuotients ℝ) :
    coord p c s j (localLift p z) = liftAt p c j s z := by simp [coord,hj,localLift]

theorem localRows_localLift {p : ℕ} (hp : 2 ≤ p) (z : ConstrainedShell.LocalQuotients ℝ) :
    localRows p (localLift p z) = 0 := by
  funext c row
  cases row with
  | inl a =>
    obtain ⟨a,t⟩ := a
    have ha := a.isLt
    have h₁ : a.val+1 ≠ p-1 := by omega
    cases t <;> simp (disch := omega) [localRows,localRow,coord_lift,liftAt,highStrip,h₁]
    all_goals
      rw [show 2*((a.val:ℝ)+1)+3=2*(a.val:ℝ)+5 by ring,
        show 2*((a.val:ℝ)+1)-1=2*(a.val:ℝ)+1 by ring]
      field_simp
      ring
  | inr t =>
    cases t
    have h₀ : p-1≠0 := by omega
    simp (disch := omega) [localRows,localRow,coord_lift,liftAt,highStrip,h₀]
    field_simp
    ring

theorem quotientRows_localLift {p : ℕ} (hp : 2 ≤ p) (z : ConstrainedShell.LocalQuotients ℝ) :
    quotientRows p (localLift p z)=z := by
  funext c s
  fin_cases s <;> simp (disch := omega) [quotientRows,quotientRow,coord_lift,liftAt,seed,highStrip,traceCoord]

/-- Registered coefficient lift `Rloc Z` of all fifteen named coordinates. -/
def rawCoefficients (p : ℕ) : (Fin 15 → ℝ) →ₗ[ℝ] Coeff p :=
  (localLift p).comp (ConstrainedShell.liftTrace ((1/2:ℝ)^p))

/-- The exact source lift in the same physical velocity space as the
eliminated directions. -/
def rawRetained (p : ℕ) : (Fin 15 → ℝ) →ₗ[ℝ] PatchField :=
  (synthesis p).comp (rawCoefficients p)

theorem raw_coordinates {p : ℕ} (hp : 2 ≤ p) (z : Fin 15 → ℝ) :
    localRows p (rawCoefficients p z)=0 ∧
    ConstrainedShell.traceLoads ((1/2:ℝ)^p) (quotientRows p (rawCoefficients p z))=0 ∧
    ConstrainedShell.freeTrace (quotientRows p (rawCoefficients p z))=z := by
  simp only [rawCoefficients,LinearMap.comp_apply,localRows_localLift hp,quotientRows_localLift hp,
    ConstrainedShell.traceLoads_liftTrace,ConstrainedShell.freeTrace_liftTrace,and_self]


/-- The physical fiber above a named trace is exactly a translate of the
eliminated subspace, with all native recurrence rows imposed. -/
theorem named_fiber {p : ℕ} (hp : 2 ≤ p) (u : PatchField) (z : Fin 15 → ℝ) :
    (∃ x : Coeff p, localRows p x=0 ∧
      ConstrainedShell.traceLoads ((1/2:ℝ)^p) (quotientRows p x)=0 ∧
      ConstrainedShell.freeTrace (quotientRows p x)=z ∧ synthesis p x=u) ↔
      u - rawRetained p z ∈ eliminated p := by
  let t := ConstrainedShell.liftTrace ((1/2:ℝ)^p) z
  have lt₀ : localRows p (rawCoefficients p z)=0 := (raw_coordinates hp z).1
  have qt : quotientRows p (rawCoefficients p z)=t := quotientRows_localLift hp _
  rw [mem_eliminated_iff]
  constructor
  · rintro ⟨x,lx,tx,fx,hx⟩
    have qx : t=quotientRows p x := by
      simpa only [fx,t] using ConstrainedShell.liftTrace_freeTrace _ (quotientRows p x) tx
    exact ⟨x-rawCoefficients p z,by rw [map_sub,lx,lt₀,sub_self],
      by rw [map_sub,qt,qx,sub_self],by rw [map_sub,hx]; rfl⟩
  · rintro ⟨y,ly,qy,hy⟩
    refine ⟨y+rawCoefficients p z,by rw [map_add,ly,lt₀,add_zero],?_,?_,?_⟩
    · rw [map_add,qy,zero_add,qt]; exact ConstrainedShell.traceLoads_liftTrace _ z
    · rw [map_add,qy,zero_add,qt]; exact ConstrainedShell.freeTrace_liftTrace _ z
    · rw [map_add,hy]; exact sub_add_cancel _ _

theorem rawRetained_mem_eliminated_iff {p : ℕ} (hp : 2 ≤ p) (z : Fin 15 → ℝ) :
    rawRetained p z ∈ eliminated p ↔ z=0 := by
  constructor
  · intro h
    obtain ⟨x,_,qx,hx⟩ := (mem_eliminated_iff p _).mp h
    have eqcoef : x=rawCoefficients p z := synthesis_injective p hx
    have hf := (raw_coordinates hp z).2.2
    rw [← eqcoef,qx,map_zero] at hf
    exact hf.symm
  · rintro rfl
    rw [map_zero]
    exact (eliminated p).zero_mem

end
end Navier.RegisteredSchur.RegisteredVelocity

/-- info: 'Navier.RegisteredSchur.RegisteredVelocity.slot_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.RegisteredVelocity.slot_gram

/-- info: 'Navier.RegisteredSchur.RegisteredVelocity.gradient_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.RegisteredVelocity.gradient_slot

/-- info: 'Navier.RegisteredSchur.RegisteredVelocity.named_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.RegisteredVelocity.named_fiber
