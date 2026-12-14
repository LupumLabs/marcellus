import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Max.Remeshing.RemeshingProjectionCycle

/-! # Order information in passive two-mode scattering

A complex coordinate represents two *real* power-wave channels in a fixed oriented
frame. Its squared modulus is the stored or transported energy. A source injects an
incident wave, a meter observes the signed outgoing projection on a nominated axis,
and a matched termination absorbs the outgoing squared modulus.

Each reflector and the coupler are reciprocal and lossless. Reversing the
reflectors conjugates the planar rotation. Their ordered composition can give
unequal cross-channel returns. The drive axis can change while state persists.
-/

namespace Max.ReciprocalProbeOrder

open Complex (normSq)
open scoped BigOperators ComplexConjugate
set_option autoImplicit false

/-- Euclidean pairing of the two real wave components. -/
def dot (x y : ℂ) : ℝ := x.re*y.re + x.im*y.im

/-- Oriented area in the fixed real channel frame. -/
def area (x y : ℂ) : ℝ := x.re*y.im - x.im*y.re

/-- A real-linear plane reflection when `p` has unit squared modulus. -/
def reflect (p x : ℂ) : ℂ := p * conj x

theorem reflection_reciprocal (p x y : ℂ) : dot (reflect p x) y = dot x (reflect p y) := by
  simp [dot,reflect,Complex.mul_re,Complex.mul_im]
  ring

theorem reflection_lossless {p : ℂ} (unit : normSq p=1) (x : ℂ) :
    normSq (reflect p x)=normSq x := by simp [reflect,Complex.normSq_mul,unit]

theorem reversed_reflections (p x : ℂ) :
    reflect p (reflect 1 x)=p*x ∧ reflect 1 (reflect p x)=conj p*x := by simp [reflect]

/-- `turn` is the ordered product of two unit reflections. A symmetric coupler
mixes the rotated state and the incident wave into retained and outgoing waves. -/
structure Stage where
  turn : ℂ
  retain : ℝ
  couple : ℝ
  unit_turn : normSq turn = 1
  lossless : retain^2 + couple^2 = 1

namespace Stage

/-- Reverse the two internal reflectors at this tick, then apply its declared coupler. -/
def reverse (s : Stage) : Stage where
  turn := conj s.turn
  retain := s.retain
  couple := s.couple
  unit_turn := (Complex.normSq_conj _).trans s.unit_turn
  lossless := s.lossless

def gain (s : Stage) : ℂ := (s.retain : ℂ)*s.turn

def next (s : Stage) (x u : ℂ) : ℂ := (s.retain : ℂ)*(s.turn*x)+(s.couple : ℂ)*u

def outgoing (s : Stage) (x u : ℂ) : ℂ := (s.couple : ℂ)*(s.turn*x)-(s.retain : ℂ)*u

theorem coupler_reciprocal (r t : ℝ) (x u y v : ℂ) :
    dot ((r : ℂ)*x+(t : ℂ)*u) y + dot ((t : ℂ)*x-(r : ℂ)*u) v =
    dot x ((r : ℂ)*y+(t : ℂ)*v) + dot u ((t : ℂ)*y-(r : ℂ)*v) := by
  simp [dot,Complex.mul_re,Complex.mul_im]
  ring

/-- Conservation at both real wave ports, for every state and every incident wave. -/
theorem ledger (s : Stage) (x u : ℂ) :
    normSq (s.next x u)+normSq (s.outgoing x u)=normSq x+normSq u := by
  have split (y : ℂ) :
      normSq ((s.retain : ℂ)*y+(s.couple : ℂ)*u)+
      normSq ((s.couple : ℂ)*y-(s.retain : ℂ)*u) =
      (s.retain^2+s.couple^2)*(normSq y+normSq u) := by
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  rw [next,outgoing,split,s.lossless,one_mul,Complex.normSq_mul,s.unit_turn,one_mul]

/-- At zero incidence the outgoing wave gives the heat dumped into the matched load. -/
theorem idle_heat (s : Stage) (x : ℂ) :
    normSq (s.outgoing x 0)=s.couple^2*normSq x := by
  simp [outgoing,Complex.normSq_mul,s.unit_turn,Complex.normSq_ofReal,pow_two]

end Stage

/-- The internal state after the first `n` ticks, starting at rest. -/
def state (s : ℕ → Stage) (u : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => (s n).next (state s u n) (u n)

def returned (s : ℕ → Stage) (u : ℕ → ℂ) (n : ℕ) : ℂ :=
  (s n).outgoing (state s u n) (u n)

theorem prefix_ledger (s : ℕ → Stage) (u : ℕ → ℂ) (n : ℕ) :
    normSq (state s u n) + ∑ t ∈ Finset.range n, normSq (returned s u t) =
      ∑ t ∈ Finset.range n, normSq (u t) := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    have step := (s n).ledger (state s u n) (u n)
    simp only [Finset.sum_range_succ,state,returned] at *
    linarith

private theorem state_scale (s : ℕ → Stage) (u : ℕ → ℂ) (b : ℂ) (n : ℕ) :
    state s (fun t => b*u t) n = b*state s u n := by
  induction n with
  | zero => simp [state]
  | succ n ih => rw [state,state,ih]; unfold Stage.next; ring

private theorem returned_scale (s : ℕ → Stage) (u : ℕ → ℂ) (b : ℂ) (n : ℕ) :
    returned s (fun t => b*u t) n=b*returned s u n := by
  simp only [returned,state_scale,Stage.outgoing]
  ring

private theorem state_reverse (s : ℕ → Stage) (u : ℕ → ℂ) (n : ℕ) :
    state (fun t => (s t).reverse) (fun t => conj (u t)) n = conj (state s u n) := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    rw [state,state,ih]
    simp [Stage.next,Stage.reverse]

private theorem returned_reverse (s : ℕ → Stage) (u : ℕ → ℂ) (n : ℕ) :
    returned (fun t => (s t).reverse) (fun t => conj (u t)) n = conj (returned s u n) := by
  unfold returned
  rw [state_reverse]
  simp [Stage.outgoing,Stage.reverse]

theorem axis_pair (b w : ℂ) : dot b (b*w) = normSq b*w.re := by
  simp [dot,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

/-- The signed collocated return, outgoing energy and stored energy at one tick. -/
def meter (b : ℂ) (s : ℕ → Stage) (u : ℕ → ℂ) (n : ℕ) : ℝ × ℝ × ℝ :=
  (dot b (returned s u n), normSq (returned s u n), normSq (state s u n))

/-- Even the complete three-channel time trace on *each* separately chosen axis is
unchanged by reversing every internal pair. The scalar input history and the stage
parameters may vary at every tick. -/
theorem collocated_indistinguishable (s : ℕ → Stage) (b : ℂ) (a : ℕ → ℝ) (n : ℕ) :
    meter b s (fun t => b*(a t : ℂ)) n =
      meter b (fun t => (s t).reverse) (fun t => b*(a t : ℂ)) n := by
  let u (t : ℕ) : ℂ := a t
  have fixed : (fun t => conj (u t)) = u := by funext t; simp [u]
  have x := state_reverse s u n
  have y := returned_reverse s u n
  rw [fixed] at x y
  change meter b s (fun t => b*u t) n = meter b _ (fun t => b*u t) n
  simp only [meter,returned_scale,state_scale,x,y,axis_pair,Complex.conj_re,
    Complex.normSq_mul,Complex.normSq_conj]

section OrderedPulses

variable {ι : Type*} [Fintype ι]

/-- The gain includes the injection factor and the entire suffix after this pulse. -/
def superpose (k u : ι → ℂ) : ℂ := ∑ i, k i*u i

private theorem dot_sum_left (z : ι → ℂ) (w : ℂ) :
    dot (∑ i, z i) w = ∑ i, dot (z i) w := by
  simp only [dot,Complex.re_sum,Complex.im_sum,Finset.sum_mul,Finset.sum_add_distrib]

private theorem dot_sum_right (z : ℂ) (w : ι → ℂ) :
    dot z (∑ i, w i) = ∑ i, dot z (w i) := by
  simp only [dot,Complex.re_sum,Complex.im_sum,Finset.mul_sum,Finset.sum_add_distrib]

private theorem energy_sum (k u : ι → ℂ) :
    normSq (superpose k u)=∑ i, ∑ j, dot (k i*u i) (k j*u j) := by
  change dot (∑ i, k i*u i) (∑ j, k j*u j) = _
  rw [dot_sum_left]
  simp only [dot_sum_right]

theorem pair_gap (k l u v : ℂ) :
    dot (k*u) (l*v)-dot (conj k*u) (conj l*v) = -2*area k l*area u v := by
  simp [dot,area,Complex.mul_re,Complex.mul_im]
  ring

/-- Exact energy difference for one specified incident history. The sum runs over
ordered pairs, so each distinct unordered pair contributes twice. -/
theorem energy_gap (k u : ι → ℂ) :
    normSq (superpose k u)-normSq (superpose (fun i => conj (k i)) u) =
      -2 * ∑ i, ∑ j, area (k i) (k j)*area (u i) (u j) := by
  simp only [energy_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [pair_gap]
  ring

/-- A pair of independently enabled pulses isolates one cross term. -/
theorem two_pulse_gap (k l u v : ℂ) :
    normSq (k*u+l*v)-normSq (conj k*u+conj l*v) = -4*area k l*area u v := by
  simp [Complex.normSq_apply,area,Complex.mul_re,Complex.mul_im]
  ring

private theorem area_scale (a b : ℝ) (x y : ℂ) :
    area ((a : ℂ)*x) ((b : ℂ)*y) = (a*b)*area x y := by
  simp [area,Complex.mul_re,Complex.mul_im]
  ring

/-- Unit pulses on the two nominated slots. Coinciding slots receive their sum. -/
noncomputable def pairWeights (i j : ι) (k : ι) : ℝ := by
  classical
  exact (if k=i then 1 else 0)+(if k=j then 1 else 0)

private theorem isolate_two (k b : ι → ℂ) (i j : ι) :
    superpose k (fun t => (pairWeights i j t : ℂ)*b t) = k i*b i+k j*b j := by
  classical
  have expand (t : ι) : k t*((pairWeights i j t : ℂ)*b t) =
      (if t=i then k t*b t else 0)+(if t=j then k t*b t else 0) := by
    by_cases hi : t=i
    · subst i
      by_cases hj : t=j
      · subst j
        simp [pairWeights]
        ring
      · simp [pairWeights,hj]
    · by_cases hj : t=j
      · subst j
        simp [pairWeights,hi]
      · simp [pairWeights,hi,hj]
  simp [superpose,expand,Finset.sum_add_distrib]

/-- With independently selectable real pulse amplitudes, indistinguishability is
equivalent to a pairwise condition on the declared drives and their transported phases.
This quantifier allows each candidate pair to be excited in isolation. -/
theorem all_amplitudes_iff (k b : ι → ℂ) :
    (∀ a : ι → ℝ, normSq (superpose k (fun i => (a i : ℂ)*b i)) =
      normSq (superpose (fun i => conj (k i)) (fun i => (a i : ℂ)*b i))) ↔
      ∀ i j, area (k i) (k j) * area (b i) (b j) = 0 := by
  constructor
  · intro same i j
    have pair := same (pairWeights i j)
    rw [isolate_two,isolate_two] at pair
    have gap := two_pulse_gap (k i) (k j) (b i) (b j)
    rw [pair,sub_self] at gap
    linarith
  · intro quiet a
    apply sub_eq_zero.mp
    rw [energy_gap]
    have vanish (i j : ι) : area (k i) (k j)*area ((a i : ℂ)*b i) ((a j : ℂ)*b j)=0 := by
      rw [area_scale, mul_left_comm,quiet,mul_zero]
    simp only [vanish,Finset.sum_const_zero,mul_zero]

end OrderedPulses

/-- A chronological suffix gain for every incident pulse in an actual stage sequence. -/
def transfer (s : ℕ → Stage) : (n : ℕ) → Fin n → ℂ
  | 0 => Fin.elim0
  | n+1 => Fin.lastCases ((s n).couple : ℂ) (fun i => (s n).gain*transfer s n i)

theorem state_superposition (s : ℕ → Stage) (u : ℕ → ℂ) (n : ℕ) :
    state s u n = superpose (transfer s n) (fun i => u i) := by
  induction n with
  | zero => simp [state,superpose]
  | succ n ih =>
    rw [state]
    unfold superpose
    rw [Fin.sum_univ_castSucc]
    simp only [transfer,Fin.lastCases_castSucc,Fin.lastCases_last,Fin.val_castSucc,Fin.val_last]
    simp_rw [mul_assoc (s n).gain]
    rw [← Finset.mul_sum]
    change (s n).next (state s u n) (u n) =
      (s n).gain*superpose (transfer s n) (fun i => u i)+(s n).couple*u n
    rw [← ih]
    unfold Stage.next Stage.gain
    ring

theorem transfer_reverse (s : ℕ → Stage) (n : ℕ) (i : Fin n) :
    transfer (fun t => (s t).reverse) n i = conj (transfer s n i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [transfer,Stage.reverse]
    · simp only [transfer,Fin.lastCases_castSucc,ih,map_mul]
      simp [Stage.gain,Stage.reverse]

/-- A bounded experiment may set each real amplitude on its own assigned axis.
The sequence is silent after its declared horizon. -/
noncomputable def drive {n : ℕ} (b : Fin n → ℂ) (a : Fin n → ℝ) (t : ℕ) : ℂ :=
  if h : t<n then (a ⟨t,h⟩ : ℂ)*b ⟨t,h⟩ else 0

theorem scheduled_energy_iff (s : ℕ → Stage) (n : ℕ) (b : Fin n → ℂ) :
    (∀ a : Fin n → ℝ, normSq (state s (drive b a) n) =
      normSq (state (fun t => (s t).reverse) (drive b a) n)) ↔
      ∀ i j, area (transfer s n i) (transfer s n j) * area (b i) (b j) = 0 := by
  have rev : transfer (fun t => (s t).reverse) n = fun i => conj (transfer s n i) :=
    funext (transfer_reverse s n)
  simp only [state_superposition,rev,drive,Fin.isLt,↓reduceDIte,Fin.eta]
  exact all_amplitudes_iff _ _

/-- At the first silent tick the standing state is read through the actual
coupling to the matched load. -/
theorem final_heat (s : ℕ → Stage) (n : ℕ) (b : Fin n → ℂ) (a : Fin n → ℝ) :
    normSq (returned s (drive b a) n)=(s n).couple^2*normSq (state s (drive b a) n) := by
  rw [returned,show drive b a n=0 by simp [drive],Stage.idle_heat]

/-- This is the exact condition for equality of terminal *heat* for all allowed
amplitudes. A shut terminal coupler makes all such heat readings zero. -/
theorem scheduled_heat_iff (s : ℕ → Stage) (n : ℕ) (b : Fin n → ℂ) :
    (∀ a : Fin n → ℝ, normSq (returned s (drive b a) n) =
      normSq (returned (fun t => (s t).reverse) (drive b a) n)) ↔
      (s n).couple=0 ∨ ∀ i j, area (transfer s n i) (transfer s n j)*area (b i) (b j)=0 := by
  simp only [final_heat,show (s n).reverse.couple=(s n).couple from rfl]
  by_cases shut : (s n).couple=0
  · simp [shut]
  · rw [or_iff_right shut,← scheduled_energy_iff]
    simp only [mul_right_inj' (pow_ne_zero 2 shut)]

/-- Planar collinearity is transitive through a nonzero middle vector. -/
theorem area_trans {x y z : ℂ} (nonzero : y ≠ 0) (xy : area x y=0) (yz : area y z=0) :
    area x z=0 := by
  have identity : normSq y*area x z = dot x y*area y z + area x y*dot y z := by
    simp [Complex.normSq_apply,area,dot]
    ring
  rw [xy,yz,mul_zero,zero_mul,add_zero] at identity
  exact (mul_eq_zero.mp identity).resolve_left (mt Complex.normSq_eq_zero.mp nonzero)

private theorem area_flip {x y : ℂ} (h : area x y=0) : area y x=0 := by
  unfold area at *
  linarith

/-- The meaningful slots couple a nonzero transition gain to a nonzero physical input axis. -/
def Active {ι : Type*} (k b : ι → ℂ) (i : ι) : Prop := k i ≠ 0 ∧ b i ≠ 0

/-- In two real dimensions the pairwise criterion has exactly two global geometries.
All active gain phases lie on one real line, or all active drive axes do. The
quantifiers also cover empty and singleton active sets. -/
theorem active_line_dichotomy {ι : Type*} (k b : ι → ℂ) :
    (∀ i j, area (k i) (k j)*area (b i) (b j)=0) ↔
      (∀ i j, Active k b i → Active k b j → area (k i) (k j)=0) ∨
      (∀ i j, Active k b i → Active k b j → area (b i) (b j)=0) := by
  classical
  constructor
  · intro quiet
    by_cases common : ∀ i j, Active k b i → Active k b j → area (k i) (k j)=0
    · exact Or.inl common
    push Not at common
    obtain ⟨i,j,hi,hj,apart⟩ := common
    have bij := (mul_eq_zero.mp (quiet i j)).resolve_left apart
    have aligns (t : ι) (live : Active k b t) : area (b i) (b t)=0 := by
      by_cases kit : area (k i) (k t)=0
      · have kn : area (k t) (k j) ≠ 0 := fun ktj => apart (area_trans live.1 kit ktj)
        have btj := (mul_eq_zero.mp (quiet t j)).resolve_left kn
        exact area_trans hj.2 bij (area_flip btj)
      · exact (mul_eq_zero.mp (quiet i t)).resolve_left kit
    exact Or.inr (fun a c ha hc => area_trans hi.2 (area_flip (aligns a ha)) (aligns c hc))
  · intro geometry i j
    by_cases ki : k i=0
    · simp [ki,area]
    by_cases kj : k j=0
    · simp [kj,area]
    by_cases bi : b i=0
    · simp [bi,area]
    by_cases bj : b j=0
    · simp [bj,area]
    rcases geometry with sameGain | sameAxis
    · rw [sameGain i j ⟨ki,bi⟩ ⟨kj,bj⟩,zero_mul]
    · rw [sameAxis i j ⟨ki,bi⟩ ⟨kj,bj⟩,mul_zero]

/-- A finite pair-selected experiment gives its signed terminal heat separation
directly, including the final coupling factor and both axis orientations. -/
theorem pair_heat_contrast (s : ℕ → Stage) (n : ℕ) (b : Fin n → ℂ) (i j : Fin n) :
    let u := drive b (pairWeights i j)
    normSq (returned s u n) - normSq (returned (fun t => (s t).reverse) u n) =
      -4*(s n).couple^2*area (transfer s n i) (transfer s n j)*area (b i) (b j) := by
  dsimp only
  rw [final_heat,final_heat]
  change (s n).couple^2*_-(s n).couple^2*_ = _
  rw [← mul_sub, state_superposition,state_superposition]
  have rev : transfer (fun t => (s t).reverse) n = fun t => conj (transfer s n t) :=
    funext (transfer_reverse s n)
  simp only [rev,drive,Fin.isLt,↓reduceDIte,Fin.eta,isolate_two,two_pulse_gap]
  ring

/-- For a fixed schedule and fixed input axes, unit pulses on just two distinct
slots give a finite complete test for order equality of all terminal heat probes. -/
theorem two_slot_tests_complete (s : ℕ → Stage) (n : ℕ) (b : Fin n → ℂ) :
    (∀ i j : Fin n, i ≠ j →
      normSq (returned s (drive b (pairWeights i j)) n) =
        normSq (returned (fun t => (s t).reverse) (drive b (pairWeights i j)) n)) ↔
    ∀ a : Fin n → ℝ, normSq (returned s (drive b a) n) =
      normSq (returned (fun t => (s t).reverse) (drive b a) n) := by
  constructor
  · intro tests
    apply (scheduled_heat_iff s n b).mpr
    by_cases shut : (s n).couple=0
    · exact Or.inl shut
    right
    intro i j
    by_cases eq : i=j
    · subst j
      unfold area
      ring
    have gap := pair_heat_contrast s n b i j
    dsimp only at gap
    rw [tests i j eq,sub_self] at gap
    have prod : (-4*(s n).couple^2)*(area (transfer s n i) (transfer s n j)*area (b i) (b j))=0 := by
      simpa only [mul_assoc] using gap.symm
    exact (mul_eq_zero.mp prod).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ shut))
  · intro all i j _
    exact all (pairWeights i j)

noncomputable section Controls

/-- The real through/return couplings are 3/5, 4/5, a rational orthogonal splitter. -/
def fixture (z : ℂ) (h : normSq z=1) : Stage :=
  ⟨z,3/5,4/5,h,by norm_num⟩

def turnStage : Stage :=
  fixture ⟨3/5,4/5⟩ (by norm_num [Complex.normSq_apply])

/-- Interchanging incident and measured channels gives different signed returns. -/
theorem asymmetric_cross_returns :
    let s := fun _ : ℕ => turnStage
    dot Complex.I (returned s (fun t => if t = 0 then 1 else 0) 1) = 64/125 ∧
    dot 1 (returned s (fun t => if t = 0 then Complex.I else 0) 1) = -64/125 := by
  norm_num [state,returned,Stage.next,Stage.outgoing,turnStage,fixture,dot,
    Complex.mul_re,Complex.mul_im]

def twoAxes : ℕ → ℂ
  | 0 => ⟨5/4,0⟩
  | 1 => ⟨0,5/4⟩
  | _ => 0

/-- Opposite orders of the same reciprocal reflectors and the same splitter.
At the first silent tick one exact load heat equals 32/125 and the other exceeds it. -/
theorem switched_heat_control :
    let f := fun _ : ℕ => turnStage
    let r := fun _ : ℕ => turnStage.reverse
    normSq (state f twoAxes 2)=58/25 ∧ normSq (state r twoAxes 2)=2/5 ∧
    normSq (returned f twoAxes 2)=928/625 ∧ normSq (returned r twoAxes 2)=32/125 ∧
      normSq (returned r twoAxes 2) < normSq (returned f twoAxes 2) := by
  norm_num [state,returned,Stage.next,Stage.outgoing,Stage.reverse,turnStage,fixture,twoAxes,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im]

private def quarter : Stage := fixture Complex.I (by simp)
private def straight : Stage := fixture 1 (by simp)

private def delayed : ℕ → Stage
  | 1 => quarter
  | _ => straight

private def axis3 : Fin 3 → ℂ := ![1,1,Complex.I]

private def threeInputs : ℕ → ℂ
  | 0 | 1 => ⟨5/4,0⟩
  | 2 => ⟨0,5/4⟩
  | _ => 0

private theorem three_gains :
    transfer delayed 3 0 = ⟨0,36/125⟩ ∧ transfer delayed 3 1 = ⟨12/25,0⟩ ∧
    transfer delayed 3 2 = ⟨4/5,0⟩ := by
  change (straight.gain * (quarter.gain * (straight.couple : ℂ))) = _ ∧
    (straight.gain * (quarter.couple : ℂ)) = _ ∧ (straight.couple : ℂ) = _
  refine ⟨?_,?_,?_⟩ <;> apply Complex.ext <;>
    norm_num [Stage.gain,straight,quarter,fixture,Complex.mul_re,Complex.mul_im]

/-- All three pulses are nonzero. Both adjacent pairs pass the area test, yet
the earlier and later pulses alone give an energy-visible orientation and a
different physical load heat on the complete run. -/
theorem adjacent_pairs_insufficient :
    (∀ i : Fin 2, area (transfer delayed 3 i.castSucc) (transfer delayed 3 i.succ)*
      area (axis3 i.castSucc) (axis3 i.succ) = 0) ∧
    area (transfer delayed 3 0) (transfer delayed 3 2)*area (axis3 0) (axis3 2) = -144/625 ∧
    normSq (returned delayed threeInputs 3) -
      normSq (returned (fun t => (delayed t).reverse) threeInputs 3) = 576/625 := by
  obtain ⟨g0,g1,g2⟩ := three_gains
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i
    · change area (transfer delayed 3 0) (transfer delayed 3 1)*area (axis3 0) (axis3 1)=0
      rw [g0,g1]
      norm_num [area,axis3]
    · change area (transfer delayed 3 1) (transfer delayed 3 2)*area (axis3 1) (axis3 2)=0
      rw [g1,g2]
      norm_num [area,axis3]
  · rw [g0,g2]
    norm_num [area,axis3,Matrix.cons_val_two]
  · norm_num [state,returned,Stage.next,Stage.outgoing,Stage.reverse,delayed,straight,quarter,
      fixture,threeInputs,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]

private def cancelSchedule : ℕ → Stage
  | 1 | 2 => quarter
  | _ => straight

private def cancelDrive : ℕ → ℂ
  | 0 => ⟨5/4,0⟩
  | 1 => ⟨0,5/4⟩
  | 2 => ⟨9/20,0⟩
  | _ => 0

/-- Three nonzero pulses separate the prefix energies, then cancel the complete
energy contrast. The final signed returns are opposite even though both terminal
heat measurements agree exactly. -/
theorem cancellation_at_terminal :
    let f := cancelSchedule
    let r := fun t => (cancelSchedule t).reverse
    normSq (state f cancelDrive 2)=64/25 ∧ normSq (state r cancelDrive 2)=4/25 ∧
    dot 1 (returned f cancelDrive 3)= -12/25 ∧ dot 1 (returned r cancelDrive 3)=12/25 ∧
      normSq (returned f cancelDrive 3)=144/625 ∧ normSq (returned r cancelDrive 3)=144/625 := by
  norm_num [state,returned,Stage.next,Stage.outgoing,Stage.reverse,cancelSchedule,straight,quarter,
    fixture,cancelDrive,dot,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]

/-- Calibration may include all time samples, all scalar source histories and every
separately chosen collocated axis. -/
abbrev Calibration := ℂ → (ℕ → ℝ) → ℕ → ℝ × ℝ × ℝ

def calibration (s : ℕ → Stage) : Calibration :=
  fun b a n => meter b s (fun t => b*(a t : ℂ)) n

theorem calibration_reverse (s : ℕ → Stage) :
    calibration s = calibration (fun t => (s t).reverse) :=
  funext fun b => funext fun a => funext fun n => collocated_indistinguishable s b a n

/-- A sound partial judge receiving this entire calibration must refuse the strict
two-axis heat query at 32/125. The opposite orders realize equality and strict excess. -/
theorem equality_forces_refusal (judge : Calibration → Option Bool)
    (above : ∀ s, judge (calibration s)=some true → 32/125 < normSq (returned s twoAxes 2))
    (atMost : ∀ s, judge (calibration s)=some false → normSq (returned s twoAxes 2) ≤ 32/125) :
    judge (calibration (fun _ : ℕ => turnStage)) = none := by
  let f := fun _ : ℕ => turnStage
  let r := fun _ : ℕ => turnStage.reverse
  have same : calibration f=calibration r := calibration_reverse f
  obtain ⟨_,_,fh,rh,_⟩ := switched_heat_control
  change judge (calibration f)=none
  cases h : judge (calibration f) with
  | none => rfl
  | some answer =>
    cases answer with
    | false =>
      have bound := atMost f h
      change normSq (returned (fun _ : ℕ => turnStage) twoAxes 2) ≤ 32/125 at bound
      rw [fh] at bound
      norm_num at bound
    | true =>
      rw [same] at h
      have bound := above r h
      change 32/125 < normSq (returned (fun _ : ℕ => turnStage.reverse) twoAxes 2) at bound
      rw [rh] at bound
      exact (lt_irrefl _ bound).elim

end Controls

section ProjectionBoundary

open RemeshingProjectionCycle (Projection)
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For two actual orthogonal remesh projections, one frozen collocated signed row
is still invariant under reversing the order. -/
theorem projector_collocated (P Q : Projection H) (x : H) :
    ⟪Q (P x),x⟫_ℝ = ⟪P (Q x),x⟫_ℝ := by
  calc
    ⟪Q (P x),x⟫_ℝ = ⟪P x,Q x⟫_ℝ := Q.symmetric _ _
    _ = ⟪Q x,P x⟫_ℝ := real_inner_comm _ _
    _ = ⟪P (Q x),x⟫_ℝ := (P.symmetric _ _).symm

/-- The energy test for actual orthogonal projections is stronger. Even one-sided
dominance on the entire first source space forces equality of the operators in
both orders, in every real inner-product space. -/
theorem projector_dominance_iff (P Q : Projection H) :
    (∀ x, P x=x → ‖Q (P x)‖^2 ≤ ‖P (Q x)‖^2) ↔ ∀ x, Q (P x)=P (Q x) := by
  constructor
  · intro dominant
    have invariant (x : H) : P (Q (P x))=Q (P x) := by
      have le := dominant (P x) (P.idempotent x)
      rw [P.idempotent] at le
      have z : ‖Q (P x)-P (Q (P x))‖^2=0 := by
        nlinarith [P.pythagoras (Q (P x)),sq_nonneg ‖Q (P x)-P (Q (P x))‖]
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp z))).symm
    intro x
    symm
    apply ext_inner_right ℝ
    intro y
    calc
      ⟪P (Q x),y⟫_ℝ = ⟪Q x,P y⟫_ℝ := P.symmetric _ _
      _ = ⟪x,Q (P y)⟫_ℝ := Q.symmetric _ _
      _ = ⟪x,P (Q (P y))⟫_ℝ := by rw [invariant]
      _ = ⟪P x,Q (P y)⟫_ℝ := (P.symmetric _ _).symm
      _ = ⟪Q (P x),P y⟫_ℝ := (Q.symmetric _ _).symm
      _ = ⟪P (Q (P x)),y⟫_ℝ := (P.symmetric _ _).symm
      _ = ⟪Q (P x),y⟫_ℝ := by rw [invariant]
  · intro commute x _
    exact (congrArg (fun z : H => ‖z‖^2) (commute x)).le

/-- Opposite energy witnesses exist on the two respective source spaces. A binding
to a physical acquisition must establish reachability of the desired source states. -/
theorem projector_opposite_witnesses (P Q : Projection H) (noncommuting : ∃ z, Q (P z) ≠ P (Q z)) :
    (∃ x, P x=x ∧ ‖P (Q x)‖^2 < ‖Q (P x)‖^2) ∧
    (∃ y, Q y=y ∧ ‖Q (P y)‖^2 < ‖P (Q y)‖^2) := by
  classical
  obtain ⟨z,ne⟩ := noncommuting
  have pos : ¬ ∀ x, P x=x → ‖Q (P x)‖^2 ≤ ‖P (Q x)‖^2 :=
    fun h => ne ((projector_dominance_iff P Q).mp h z)
  have neg : ¬ ∀ y, Q y=y → ‖P (Q y)‖^2 ≤ ‖Q (P y)‖^2 :=
    fun h => ne ((projector_dominance_iff Q P).mp h z).symm
  push Not at pos neg
  exact ⟨pos,neg⟩

end ProjectionBoundary

end Max.ReciprocalProbeOrder
