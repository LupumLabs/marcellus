import Max.Whitney.WhitneyJumpKernelTransport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # What a change of swept-interface kernel can actually carry

The square uses fixed vertices 0=(0,0), 1=(1,0), 2=(1,1), 3=(0,1) and center 4.
The first four coordinates below are positively cyclic directed boundary integrals,
followed by the four corner-to-center integrals. The mass and instrument are also
checked by integration of the physical polynomial fields for the sign control.
-/

namespace Max.WhitneyJumpKernelTransport.Square
set_option autoImplicit false

structure Boundary where
  edge01 : ℚ
  edge12 : ℚ
  edge23 : ℚ
  edge30 : ℚ
  deriving DecidableEq

structure Field where
  boundary : Boundary
  spoke0 : ℚ
  spoke1 : ℚ
  spoke2 : ℚ
  spoke3 : ℚ
  deriving DecidableEq

def plus (u : Boundary) (v : ℚ) : Field :=
  ⟨u,v/2,(-u.edge01+u.edge12)/2,-v/2,(-u.edge23+u.edge30)/2⟩

def minus (u : Boundary) (w : ℚ) : Field :=
  ⟨u,(u.edge01-u.edge30)/2,w/2,(-u.edge12+u.edge23)/2,-w/2⟩

abbrev Point := ℚ × ℚ

structure LocalField where
  bx : ℚ
  by_ : ℚ
  spin : ℚ

/-- Oriented integral of (bx,by)+spin*(-y,x) on the segment from a to b. -/
def edge (f : LocalField) (a b : Point) : ℚ :=
  f.bx*(b.1-a.1)+f.by_*(b.2-a.2)+f.spin*(a.1*b.2-a.2*b.1)

/-- Physical pullback of the local one-form to a segment, including orientation. -/
theorem edge_integral (f : LocalField) (a b : Point) :
    (∫ t in (0:ℝ)..1,
      ((f.bx : ℝ) - f.spin*((a.2 : ℝ) + t*((b.2 : ℝ)-a.2))) * ((b.1 : ℝ)-a.1) +
      ((f.by_ : ℝ) + f.spin*((a.1 : ℝ) + t*((b.1 : ℝ)-a.1))) * ((b.2 : ℝ)-a.2)) =
      (edge f a b : ℝ) := by
  calc _ = ∫ _ in (0:ℝ)..1, (edge f a b : ℝ) := by
            apply intervalIntegral.integral_congr
            intro t _
            simp [edge]
            ring
       _ = _ := by simp

def zero : Point := (0,0)
def one : Point := (1,0)
def two : Point := (1,1)
def three : Point := (0,1)
def center : Point := (1/2,1/2)

def plusLower (u : Boundary) (v : ℚ) : LocalField :=
  ⟨u.edge01,v-u.edge01,u.edge12+u.edge01-v⟩
def plusUpper (u : Boundary) (v : ℚ) : LocalField :=
  ⟨v+u.edge30,-u.edge30,u.edge23+v+u.edge30⟩
def minusLower (u : Boundary) (w : ℚ) : LocalField :=
  ⟨u.edge01,-u.edge30,w+u.edge01+u.edge30⟩
def minusUpper (u : Boundary) (w : ℚ) : LocalField :=
  ⟨u.edge12-w,w-u.edge23,u.edge12+u.edge23-w⟩

/-- True coarse edge integrals and the full fine-center prolongation for diagonal 02. -/
theorem plus_geometry (u : Boundary) (v : ℚ) :
    let l := plusLower u v
    let h := plusUpper u v
    let p := plus u v
    edge l zero one=u.edge01 ∧ edge l one two=u.edge12 ∧
    edge h two three=u.edge23 ∧ edge h three zero=u.edge30 ∧
    edge l zero two=v ∧ edge h zero two=v ∧
    edge l zero center=p.spoke0 ∧ edge l one center=p.spoke1 ∧
    edge h two center=p.spoke2 ∧ edge h three center=p.spoke3 := by
  dsimp [plusLower,plusUpper,plus,edge,zero,one,two,three,center]
  repeat' apply And.intro
  all_goals ring

/-- The same check for diagonal 13, oriented from corner 1 to corner 3. -/
theorem minus_geometry (u : Boundary) (w : ℚ) :
    let l := minusLower u w
    let h := minusUpper u w
    let p := minus u w
    edge l zero one=u.edge01 ∧ edge h one two=u.edge12 ∧
    edge h two three=u.edge23 ∧ edge l three zero=u.edge30 ∧
    edge l one three=w ∧ edge h one three=w ∧
    edge l zero center=p.spoke0 ∧ edge h one center=p.spoke1 ∧
    edge h two center=p.spoke2 ∧ edge l three center=p.spoke3 := by
  dsimp [minusLower,minusUpper,minus,edge,zero,one,two,three,center]
  repeat' apply And.intro
  all_goals ring

/-- A zero-charge handoff with committed boundary data has either one physical
choice of both diagonal integrals, or none. Both five-dimensional kernels are full. -/
theorem zero_charge_fiber (u : Boundary) (v w : ℚ) :
    plus u v = minus u w ↔ u.edge01-u.edge12+u.edge23-u.edge30=0 ∧
      v=u.edge01-u.edge30 ∧ w=u.edge12-u.edge01 := by
  constructor
  · intro he
    have a := congrArg Field.spoke0 he
    have b := congrArg Field.spoke1 he
    have c := congrArg Field.spoke2 he
    dsimp [plus,minus] at a b c
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨hu,rfl,rfl⟩
    simp [plus,minus]
    repeat' apply And.intro
    all_goals linarith

/-- The surviving pair consists exactly of single global physical polynomials,
even though either coarse space separately permits a jump on its diagonal. -/
theorem common_is_global (u : Boundary) (v w : ℚ) :
    plus u v=minus u w ↔ plusLower u v=plusUpper u v ∧
      plusUpper u v=minusLower u w ∧ minusLower u w=minusUpper u w := by
  rw [zero_charge_fiber]
  cases u
  simp only [plusLower,plusUpper,minusLower,minusUpper,LocalField.mk.injEq]
  constructor
  · rintro ⟨h₀,rfl,rfl⟩
    repeat' apply And.intro
    all_goals first | trivial | rfl | linarith
  · rintro ⟨⟨h₀,h₁,h₂⟩,⟨h₃,h₄,h₅⟩,⟨h₆,h₇,h₈⟩⟩
    exact ⟨by linarith,by linarith,by linarith⟩

theorem any_handoff_iff (u : Boundary) :
    (∃ v w, plus u v = minus u w) ↔ u.edge01-u.edge12+u.edge23-u.edge30=0 := by
  refine ⟨fun ⟨v,w,h⟩ => ((zero_charge_fiber u v w).mp h).1,fun h => ?_⟩
  exact ⟨_,_,(zero_charge_fiber _ _ _).mpr ⟨h,rfl,rfl⟩⟩

/-- Common annihilator of the two center coarse spaces, in the cyclic chart. -/
def annihilator (f : Field) : ℚ := -f.boundary.edge01+f.boundary.edge12-f.boundary.edge23+
  f.boundary.edge30+2*f.spoke0-2*f.spoke1+2*f.spoke2-2*f.spoke3

theorem annihilator_both (u : Boundary) (v : ℚ) :
    annihilator (plus u v)=0 ∧ annihilator (minus u v)=0 := by
  constructor <;> dsimp [annihilator,plus,minus] <;> ring

/-- Lexicographic replay order 01,03,04,12,14,23,24,34. -/
def lex (f : Field) : Fin 8 → ℚ :=
  ![f.boundary.edge01,-f.boundary.edge30,f.spoke0,f.boundary.edge12,
    f.spoke1,f.boundary.edge23,f.spoke2,f.spoke3]

def read (f : Field) : ℚ :=
  let e := lex f
  e 0/12 + e 2/12 - e 4/4 - e 5/12 - e 6/4 + e 7/12

theorem read_cyclic (f : Field) :
    read f = f.boundary.edge01/12 + f.spoke0/12 - f.spoke1/4 -
      f.boundary.edge23/12 - f.spoke2/4 + f.spoke3/12 := rfl

def massSq (f : Field) : ℚ :=
  let u := f.boundary
  (u.edge01^2+u.edge12^2+u.edge23^2+u.edge30^2)/6 +
  2*(f.spoke0^2+f.spoke1^2+f.spoke2^2+f.spoke3^2)/3 +
  (f.spoke0*f.spoke1+f.spoke1*f.spoke2+f.spoke2*f.spoke3+f.spoke3*f.spoke0)/3

def addField (x y : Field) : Field :=
  ⟨⟨x.boundary.edge01+y.boundary.edge01, x.boundary.edge12+y.boundary.edge12,
    x.boundary.edge23+y.boundary.edge23, x.boundary.edge30+y.boundary.edge30⟩,
   x.spoke0+y.spoke0, x.spoke1+y.spoke1, x.spoke2+y.spoke2, x.spoke3+y.spoke3⟩

theorem sum_exact (f : Field) :
    (∃ a b v w, addField (plus a v) (minus b w)=f) ↔ annihilator f=0 := by
  constructor
  · rintro ⟨a,b,v,w,rfl⟩
    dsimp [annihilator,addField,plus,minus]
    ring
  · rcases f with ⟨⟨a,b,c,d⟩,x,y,z,t⟩
    intro h
    dsimp [annihilator] at h
    refine ⟨⟨0,2*(y+t),0,0⟩,⟨a,b-2*(y+t),c,d⟩,2*x-a+d,-2*t,?_⟩
    simp [plus,minus,addField]
    repeat' apply And.intro
    all_goals linarith

/-- The eighth center field is orthogonal to the full sum of both kernels. -/
def extra : Field := ⟨⟨1,-1,1,-1⟩,-1,1,-1,1⟩

theorem extra_dual (f : Field) :
    (massSq (addField extra f)-massSq extra-massSq f)/2= -annihilator f/6 := by
  dsimp [massSq,extra,addField,annihilator]
  ring

theorem extra_initial : massSq extra=2 ∧ read extra=0 ∧ annihilator extra= -12 := by
  rw [read_cyclic]
  norm_num [massSq,extra,annihilator]

def zeroBoundary : Boundary := ⟨0,0,0,0⟩

theorem fixed_read_and_energy (v : ℚ) :
    read (plus zeroBoundary v)=v/6 ∧ read (minus zeroBoundary v)=-v/6 ∧
    massSq (plus zeroBoundary v)=v^2/3 ∧ massSq (minus zeroBoundary v)=v^2/3 := by
  simp only [read_cyclic, plus, minus, massSq, zeroBoundary]
  repeat' apply And.intro
  all_goals ring

/-- Equal committed boundary, energy and squared instrument. Exchanging the old
and new unforced kernel coordinates reverses the actual fixed signed reading. -/
theorem false_handoff :
    let f := plus zeroBoundary 1
    let g := minus zeroBoundary 1
    f.boundary=g.boundary ∧ massSq f=1/3 ∧ massSq g=1/3 ∧
    read f=1/6 ∧ read g= -1/6 ∧ (read f)^2=(read g)^2 ∧
    (∀ v w, plus zeroBoundary v=minus zeroBoundary w ↔ v=0 ∧ w=0) := by
  dsimp only
  obtain ⟨hf,hg,ef,eg⟩ := fixed_read_and_energy 1
  refine ⟨rfl,by simpa using ef,by simpa using eg,hf,hg,by rw [hf,hg]; norm_num,?_⟩
  intro v w
  simp [zero_charge_fiber,zeroBoundary]

private theorem integral_quadratic (A B C lo hi : ℝ) :
    (∫ y in lo..hi, A+B*y+C*y^2) =
    A*(hi-lo)+B*(hi^2-lo^2)/2+C*(hi^3-lo^3)/3 := by
  rw [intervalIntegral.integral_add,intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,integral_id,integral_pow]
    simp only [smul_eq_mul,Nat.cast_ofNat]
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

private theorem integral_cubic (A B C D : ℝ) :
    (∫ x in (0:ℝ)..1, A+B*x+C*x^2+D*x^3)=A+B/2+C/3+D/4 := by
  rw [intervalIntegral.integral_add]
  · rw [integral_quadratic,intervalIntegral.integral_const_mul,integral_pow]
    norm_num
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- Exact Cartesian area moments on the two triangles separated by y=cut(x).
Each triple denotes the constant, linear and quadratic coefficients in y. -/
private noncomputable def splitIntegral (cut : ℝ → ℝ) (l u : ℝ → ℝ × ℝ × ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1,
    (∫ y in (0:ℝ)..cut x, (l x).1+(l x).2.1*y+(l x).2.2*y^2) +
    (∫ y in cut x..1, (u x).1+(u x).2.1*y+(u x).2.2*y^2)

private def readCoeffs (f : LocalField) (x : ℝ) : ℝ × ℝ × ℝ :=
  (x*f.bx,-x*f.spin,0)
private def energyCoeffs (f : LocalField) (x : ℝ) : ℝ × ℝ × ℝ :=
  ((f.bx : ℝ)^2+(f.by_+f.spin*x)^2,-2*(f.bx : ℝ)*f.spin,(f.spin : ℝ)^2)

theorem moment_integrands (f : LocalField) (x y : ℝ) :
    let vx := (f.bx : ℝ)-f.spin*y
    let vy := (f.by_ : ℝ)+f.spin*x
    let r := readCoeffs f x
    let e := energyCoeffs f x
    r.1+r.2.1*y+r.2.2*y^2 = x*vx ∧ e.1+e.2.1*y+e.2.2*y^2 = vx^2+vy^2 := by
  dsimp [readCoeffs,energyCoeffs]
  constructor <;> ring

/-- The center read and mass for the static adversarial pair agree with direct
area integration of the actual coarse Whitney fields on the unit square. -/
theorem integrated_control :
    let lp := plusLower zeroBoundary 1
    let up := plusUpper zeroBoundary 1
    let lm := minusLower zeroBoundary 1
    let um := minusUpper zeroBoundary 1
    splitIntegral id (readCoeffs lp) (readCoeffs up)=1/6 ∧
    splitIntegral (fun x => 1-x) (readCoeffs lm) (readCoeffs um)= -1/6 ∧
    splitIntegral id (energyCoeffs lp) (energyCoeffs up)=1/3 ∧
    splitIntegral (fun x => 1-x) (energyCoeffs lm) (energyCoeffs um)=1/3 := by
  dsimp only
  simp only [splitIntegral,integral_quadratic,readCoeffs,energyCoeffs,plusLower,
    plusUpper,minusLower,minusUpper,zeroBoundary,id_eq]
  norm_num
  constructor
  · calc _ = ∫ x in (0:ℝ)..1, 0+(1/2)*x+(-1)*x^2+1*x^3 := by
           apply intervalIntegral.integral_congr; intro x _; ring
         _ = _ := by rw [integral_cubic]; norm_num
  · constructor
    · calc _ = ∫ x in (0:ℝ)..1, 0+(-1/2)*x+1*x^2+(-1)*x^3 := by
             apply intervalIntegral.integral_congr; intro x _; ring
           _ = _ := by rw [integral_cubic]; norm_num
    · constructor <;> calc
        _ = ∫ _ in (0:ℝ)..1, (1/3 : ℝ) := by apply intervalIntegral.integral_congr; intro x _; ring
        _ = _ := by simp

namespace Excursion
open Matrix
abbrev Mat := Matrix (Fin 8) (Fin 8) ℚ
abbrev Vec := Fin 8 → ℚ

/- The two full mass matrices and directed cross mass for O → (3/5,3/5) → O.
The lexicographic coordinate order is fixed in both directions. The return
cross mass is the transpose. These constants are finite overlay inputs.
The analytical triangle clipping and moment assembly are outside this declaration. -/
def centerGram : Mat := !![
    1/6, 0, 0, 0, 0, 0, 0, 0;
    0, 1/6, 0, 0, 0, 0, 0, 0;
    0, 0, 2/3, 0, 1/6, 0, 0, 1/6;
    0, 0, 0, 1/6, 0, 0, 0, 0;
    0, 0, 1/6, 0, 2/3, 0, 1/6, 0;
    0, 0, 0, 0, 0, 1/6, 0, 0;
    0, 0, 0, 0, 1/6, 0, 2/3, 1/6;
    0, 0, 1/6, 0, 0, 0, 1/6, 2/3]

def movedGram : Mat := !![
    17/90, 0, -1/90, 0, -2/45, 0, 0, 0;
    0, 17/90, -1/90, 0, 0, 0, 0, -2/45;
    -1/90, -1/90, 8/15, 0, 11/90, 0, 0, 11/90;
    0, 0, 0, 19/120, -7/120, 0, -1/40, 0;
    -2/45, 0, 11/90, -7/120, 49/72, 0, 9/40, 0;
    0, 0, 0, 0, 0, 19/120, 1/40, 7/120;
    0, 0, 0, -1/40, 9/40, 1/40, 53/60, 9/40;
    0, -2/45, 11/90, 0, 0, 7/120, 9/40, 49/72]

def overlap : Mat := !![
    1/6, 0, -1/36, 1/75, -2/25, 0, -13/900, 0;
    0, 1/6, -1/36, 0, 0, -1/75, -13/900, -2/25;
    0, 0, 5/9, 1/75, 3/25, -1/75, -19/225, 3/25;
    0, 0, 0, 11/75, -7/150, 0, -1/50, 0;
    0, 0, 5/36, 1/30, 19/30, 0, 31/180, 0;
    0, 0, 0, 0, 0, 11/75, 1/50, 7/150;
    0, 0, 0, 1/50, 9/50, -1/50, 53/75, 9/50;
    0, 0, 5/36, 0, 0, -1/30, 31/180, 19/30]

private def centerInverse : Mat := !![
    6, 0, 0, 0, 0, 0, 0, 0;
    0, 6, 0, 0, 0, 0, 0, 0;
    0, 0, 7/4, 0, -1/2, 0, 1/4, -1/2;
    0, 0, 0, 6, 0, 0, 0, 0;
    0, 0, -1/2, 0, 7/4, 0, -1/2, 1/4;
    0, 0, 0, 0, 0, 6, 0, 0;
    0, 0, 1/4, 0, -1/2, 0, 7/4, -1/2;
    0, 0, -1/2, 0, 1/4, 0, -1/2, 7/4]

private def movedInverse : Mat := !![
    17915919/3325184, 28175/3325184, 573/39680, 428775/3325184, 6570057/16625920, 15641/3325184, -2091/19840, 538697/16625920;
    28175/3325184, 17915919/3325184, 573/39680, -15641/3325184, 538697/16625920, -428775/3325184, -2091/19840, 6570057/16625920;
    573/39680, 573/39680, 413973/198400, -5307/39680, -91317/198400, 5307/39680, 22509/99200, -91317/198400;
    428775/3325184, -15641/3325184, -5307/39680, 21731199/3325184, 9667377/16625920, -34175/3325184, 669/19840, 223537/16625920;
    6570057/16625920, 538697/16625920, -91317/198400, 9667377/16625920, 149179167/83129600, -223537/16625920, -50061/99200, 21012767/83129600;
    15641/3325184, -428775/3325184, 5307/39680, -34175/3325184, -223537/16625920, 21731199/3325184, -669/19840, -9667377/16625920;
    -2091/19840, -2091/19840, 22509/99200, 669/19840, -50061/99200, -669/19840, 68997/49600, -50061/99200;
    538697/16625920, 6570057/16625920, -91317/198400, 223537/16625920, 21012767/83129600, -9667377/16625920, -50061/99200, 149179167/83129600]

def incident : Vec := ![1, 1, -1, -1, 1, 1, -1, 1]

private def atMove : Vec := ![1513/1984, 1513/1984, -8351/9920, -1839/1984, 8447/9920, 1839/1984, -4583/4960, 8447/9920]

private def returned : Vec := ![1513/1984, 1513/1984, -4769/5952, -1513/1984, 2327/2976, 1513/1984, -4769/5952, 2327/2976]

def instrument : Vec := ![1/12, 0, 1/12, 0, -1/4, -1/12, -1/4, 1/12]

private theorem same_solve (M W : Mat) (u v : Vec) (left : W*M=1)
    (eq : M *ᵥ u = M *ᵥ v) : u=v := by
  have e := congrArg (fun z => W *ᵥ z) eq
  simpa only [mulVec_mulVec,left,one_mulVec] using e

/-- The incoming archived eighth direction is the physical cyclic extra field. -/
theorem incident_eq_extra : incident = lex extra := by decide +kernel

/-- Every solution of the two full Galerkin systems gives this nonzero read.
The strictly positive loss keeps the example compatible with the excursion bound. -/
theorem hidden_becomes_visible (y z : Fin 8 → ℚ)
    (move : movedGram *ᵥ y = overlap *ᵥ lex extra)
    (back : centerGram *ᵥ z = overlap.transpose *ᵥ y) :
    dotProduct instrument (lex extra)=0 ∧ dotProduct instrument z=115/35712 ∧
    (dotProduct (lex extra) (centerGram *ᵥ lex extra) -
      dotProduct z (centerGram *ᵥ z))/2=13753363/35426304 := by
  rw [← incident_eq_extra] at move ⊢
  have hy : y=atMove := same_solve movedGram movedInverse _ _ (by decide +kernel)
    (move.trans (by decide +kernel))
  subst y
  have hz : z=returned := same_solve centerGram centerInverse _ _ (by decide +kernel)
    (back.trans (by decide +kernel))
  subst z
  decide +kernel

/-- The two witnesses exist and their mass equations are replayable. -/
theorem hidden_solve_exists : ∃ y z : Fin 8 → ℚ,
    movedGram *ᵥ y = overlap *ᵥ lex extra ∧ centerGram *ᵥ z = overlap.transpose *ᵥ y := by
  refine ⟨atMove,returned,?_⟩
  rw [← incident_eq_extra]
  decide +kernel

def positiveProjector : Mat := !![
  2/3, 0, -1/6, 1/3, -2/3, 0, -1/6, 0;
  0, 2/3, -1/6, 0, 0, -1/3, -1/6, -2/3;
  0, 0, 1/2, 0, 0, 0, -1/2, 0;
  1/3, 0, 1/6, 2/3, 2/3, 0, 1/6, 0;
  -1/6, 0, 1/6, 1/6, 2/3, 0, 1/6, 0;
  0, -1/3, -1/6, 0, 0, 2/3, -1/6, -2/3;
  0, 0, -1/2, 0, 0, 0, 1/2, 0;
  0, -1/6, 1/6, 0, 0, -1/6, 1/6, 2/3]

def negativeProjector : Mat := !![
  2/3, -1/3, 2/3, 0, 1/6, 0, 0, 1/6;
  -1/3, 2/3, 2/3, 0, 1/6, 0, 0, 1/6;
  1/6, 1/6, 2/3, 0, 1/6, 0, 0, 1/6;
  0, 0, 0, 2/3, -1/6, 1/3, -2/3, -1/6;
  0, 0, 0, 0, 1/2, 0, 0, -1/2;
  0, 0, 0, 1/3, 1/6, 2/3, 2/3, 1/6;
  0, 0, 0, -1/6, 1/6, 1/6, 2/3, 1/6;
  0, 0, 0, 0, -1/2, 0, 0, 1/2]

def globalProjector : Mat := !![
  5/12, -1/4, 1/3, 1/4, -1/3, 1/12, -1/3, 1/3;
  -1/4, 5/12, 1/3, -1/12, 1/3, -1/4, -1/3, -1/3;
  1/12, 1/12, 1/3, 1/12, 0, -1/12, -1/3, 0;
  1/4, -1/12, 1/3, 5/12, 1/3, 1/4, -1/3, -1/3;
  -1/12, 1/12, 0, 1/12, 1/3, 1/12, 0, -1/3;
  1/12, -1/4, -1/3, 1/4, 1/3, 5/12, 1/3, -1/3;
  -1/12, -1/12, -1/3, -1/12, 0, 1/12, 1/3, 0;
  1/12, -1/12, 0, -1/12, -1/3, -1/12, 0, 1/3]

private def plusCols : Matrix (Fin 8) (Fin 5) ℚ := !![
  1,0,0,0,0; 0,0,0,-1,0; 0,0,0,0,1/2; 0,1,0,0,0;
  -1/2,1/2,0,0,0; 0,0,1,0,0; 0,0,0,0,-1/2; 0,0,-1/2,1/2,0]

private def minusCols : Matrix (Fin 8) (Fin 5) ℚ := !![
  1,0,0,0,0; 0,0,0,-1,0; 1/2,0,0,-1/2,0; 0,1,0,0,0;
  0,0,0,0,1/2; 0,0,1,0,0; 0,-1/2,1/2,0,0; 0,0,0,0,-1/2]

private def pick (i : Fin 8) : Matrix (Fin 5) (Fin 8) ℚ :=
  Matrix.of ![Pi.single 0 1,Pi.single 3 1,Pi.single 5 1,Pi.single 1 (-1),Pi.single i 2]

private def coarseEdge (i : Fin 5) : Boundary :=
  ⟨if i=0 then 1 else 0, if i=1 then 1 else 0, if i=2 then 1 else 0, if i=3 then 1 else 0⟩

/-- Each prolongation column is the correctly registered vector of physically
computed fine edge integrals of that coarse Whitney basis function. -/
theorem named_column_integrals : ∀ j : Fin 5,
    (fun i => plusCols i j)=lex (plus (coarseEdge j) (if j=4 then 1 else 0)) ∧
    (fun i => minusCols i j)=lex (minus (coarseEdge j) (if j=4 then 1 else 0)) := by
  decide +kernel

/-- Exact idempotence, mass self-adjointness, and constructive inclusions in both
directions between each range and its physically defined coarse prolongation. -/
theorem center_projectors :
    positiveProjector*positiveProjector=positiveProjector ∧
    negativeProjector*negativeProjector=negativeProjector ∧
    positiveProjector.transpose*centerGram=centerGram*positiveProjector ∧
    negativeProjector.transpose*centerGram=centerGram*negativeProjector ∧
    positiveProjector*plusCols=plusCols ∧ plusCols*pick 2*positiveProjector=positiveProjector ∧
    negativeProjector*minusCols=minusCols ∧ minusCols*pick 4*negativeProjector=negativeProjector ∧
    positiveProjector*negativeProjector=globalProjector ∧
    negativeProjector*positiveProjector=globalProjector := by decide +kernel

private def perpMass (P : Mat) : Mat := (1-P).transpose*centerGram*(1-P)

def extraRow : Vec := ![-1,-1,2,1,-2,-1,2,-2]

/-- Exact eight-coordinate gap slack. The excess over the squared distance to
the common global space is a single square of the eighth-direction functional. -/
theorem angle_slack :
    perpMass positiveProjector + perpMass negativeProjector =
      perpMass globalProjector + (1/72 : ℚ) • Matrix.vecMulVec extraRow extraRow := by
  decide +kernel

end Excursion

end Max.WhitneyJumpKernelTransport.Square

namespace Max.WhitneyJumpKernelTransport.Window
set_option autoImplicit false

abbrev X := ℚ × ℚ
def first (x : X) : X := (x.1,0)
def diagonal (x : X) : X := ((x.1+x.2)/2,(x.1+x.2)/2)
def energy (x : X) := x.1^2+x.2^2
def oldCharge (x : X) := x.2^2
def newCharge (x : X) := (x.1-x.2)^2/2

/-- These are genuine Euclidean orthogonal projections. Both displayed tests
are exact losses against their respective target, before pullback. -/
theorem projection_laws (x y : X) :
    first (first x)=first x ∧ diagonal (diagonal x)=diagonal x ∧
    (first x).1*y.1+(first x).2*y.2 = x.1*(first y).1+x.2*(first y).2 ∧
    (diagonal x).1*y.1+(diagonal x).2*y.2 = x.1*(diagonal y).1+x.2*(diagonal y).2 ∧
    energy x-energy (first x)=oldCharge x ∧ energy x-energy (diagonal x)=newCharge x := by
  refine ⟨rfl,Prod.ext ?_ ?_,?_,?_,?_,?_⟩ <;>
    dsimp [first,diagonal,energy,oldCharge,newCharge] <;> ring

/-- The raw rows have trivial common kernel. The uncharged diagonal transfer
rotates their incoming states, so the actual charged window misses a whole line. -/
theorem pulled_window (x : X) :
    (oldCharge x+newCharge x=0 ↔ x=(0,0)) ∧
    oldCharge x+newCharge (diagonal (first x))=x.2^2 := by
  constructor
  · constructor
    · intro h
      have a : x.2=0 := by dsimp [oldCharge,newCharge] at h; nlinarith [sq_nonneg (x.1-x.2)]
      have b : x.1=0 := by dsimp [oldCharge,newCharge] at h; rw [a] at h; nlinarith
      exact Prod.ext b a
    · rintro rfl; norm_num [oldCharge,newCharge]
  · dsimp [oldCharge,newCharge,diagonal,first]; ring

theorem intervening_loss :
    let x : X := (1,0)
    let y := diagonal (diagonal (first x))
    oldCharge x+newCharge (diagonal (first x))=0 ∧ energy x-energy y=1/2 ∧
      y.2-x.2=1/2 := by norm_num [oldCharge,newCharge,diagonal,first,energy]

end Max.WhitneyJumpKernelTransport.Window
