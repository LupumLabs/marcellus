import Std

set_option autoImplicit false

/-!
A signed knob catches or reinforces one ringing component at a common future
assay. A pair represents its integer-scaled quadratures in the assay frame.
Each of four equal-duration pulse templates translates one signed quadrature.
The observation is available before the selected pulse is committed. Its error
bound includes transporting an earlier finalized read to the assay. Model
energies are squared quadrature magnitudes in a specified PCM window.
-/

namespace Helena.RingTouch

structure Pair where
  i : Int
  q : Int
  deriving DecidableEq, Repr

inductive Direction | posI | negI | posQ | negQ deriving DecidableEq, Repr
open Direction

def score (x : Pair) : Direction → Int
  | posI => x.i | negI => -x.i | posQ => x.q | negQ => -x.q

private def better (v : Pair) (a b : Direction) : Direction :=
  if score v b ≤ score v a then a else b

private theorem left_le (v : Pair) (a b : Direction) :
    score v a ≤ score v (better v a b) := by unfold better; split <;> omega

private theorem right_le (v : Pair) (a b : Direction) :
    score v b ≤ score v (better v a b) := by unfold better; split <;> omega

def choose (v : Pair) : Direction :=
  better v (better v posI negI) (better v posQ negQ)

theorem choose_max (v : Pair) (d : Direction) : score v d ≤ score v (choose v) := by
  have i := left_le v (better v posI negI) (better v posQ negQ)
  have q := right_le v (better v posI negI) (better v posQ negQ)
  cases d with
  | posI => exact Int.le_trans (left_le v posI negI) i
  | negI => exact Int.le_trans (right_le v posI negI) i
  | posQ => exact Int.le_trans (left_le v posQ negQ) q
  | negQ => exact Int.le_trans (right_le v posQ negQ) q

def ReadBound (x seen : Pair) (e : Int) : Prop :=
  ∀ d, score x d - e ≤ score seen d ∧ score seen d ≤ score x d + e

def HasPeak (x : Pair) (r : Int) : Prop := ∃ d, r ≤ score x d

theorem alignment (x seen : Pair) (r e : Int) (peak : HasPeak x r)
    (read : ReadBound x seen e) : r - 2*e ≤ score x (choose seen) := by
  obtain ⟨d, hd⟩ := peak
  have selected := choose_max seen d
  have lower := (read d).1
  have upper := (read (choose seen)).2
  omega

def move (x : Pair) (d : Direction) (k : Int) : Pair :=
  match d with
  | posI => ⟨x.i+k, x.q⟩ | negI => ⟨x.i-k, x.q⟩
  | posQ => ⟨x.i, x.q+k⟩ | negQ => ⟨x.i, x.q-k⟩

def energy (x : Pair) : Int := x.i*x.i + x.q*x.q
def level (x seen : Pair) (k : Int) : Int := energy (move x (choose seen) k)

theorem energy_change (x : Pair) (d : Direction) (k : Int) :
    energy (move x d k) - energy x = 2*k*score x d + k*k := by
  cases d <;> simp [move, energy, score] <;> grind

theorem level_gap (x seen : Pair) (a b : Int) :
    level x seen b - level x seen a = (b-a)*(2*score x (choose seen)+a+b) := by
  unfold level
  have ha := energy_change x (choose seen) a
  have hb := energy_change x (choose seen) b
  grind

/-- Every stronger setting gives strictly more energy, across both signs and zero. -/
theorem ordered_knob (x seen : Pair) (r e K a b : Int) (peak : HasPeak x r)
    (read : ReadBound x seen e) (room : K ≤ r-2*e)
    (low : -K ≤ a) (order : a < b) :
    level x seen a < level x seen b := by
  have p := alignment x seen r e peak read
  have product := Int.mul_pos (show 0 < b-a by omega)
    (show 0 < 2*score x (choose seen)+a+b by omega)
  have eqn := level_gap x seen a b
  omega

/-- A uniform per-setting model error can reduce an adjacent energy gap twice. -/
theorem measured_step (x seen : Pair) (r e K η a : Int) (actual : Int → Int)
    (peak : HasPeak x r) (read : ReadBound x seen e)
    (bound : ∀ k, -K ≤ k → k ≤ K →
      level x seen k - η ≤ actual k ∧ actual k ≤ level x seen k + η)
    (margin : 2*η < 2*(r-2*e-K)+1) (lo : -K ≤ a) (hi : a+1 ≤ K) :
    actual a < actual (a+1) := by
  have p := alignment x seen r e peak read
  have first := (bound a lo (by omega)).2
  have next := (bound (a+1) (by omega) hi).1
  have gap := level_gap x seen a (a+1)
  have one : a+1-a = 1 := by omega
  rw [one, Int.one_mul] at gap
  omega

def add (x y : Pair) : Pair := ⟨x.i+y.i, x.q+y.q⟩
def zero : Pair := ⟨0,0⟩
def net : List Pair → Pair | [] => zero | h :: t => add h (net t)
def play (x : Pair) : List Pair → Pair | [] => x | h :: t => play (add x h) t

theorem play_net (x : Pair) (w : List Pair) : play x w = add x (net w) := by
  induction w generalizing x with
  | nil => simp [play, net, add, zero]
  | cons h t ih => simp [play, net, ih, add, Int.add_assoc]

def phase (d : Direction) (r : Int) : Pair := move zero d r

private theorem shifted (w : Pair) (d : Direction) (r : Int) :
    energy (add (phase d r) w) - energy (phase d r) = energy w + 2*r*score w d := by
  cases d <;> simp [add, phase, move, zero, energy, score] <;> grind

private theorem square_le (v m : Int) (lo : -m ≤ v) (hi : v ≤ m) : v*v ≤ m*m := by
  have nn := Int.mul_nonneg (show 0 ≤ m-v by omega) (show 0 ≤ m+v by omega)
  have factor : (m-v)*(m+v) = m*m-v*v := by grind
  omega

/-- Fixed open-loop words of any length reduce to a single translation.
The comparator even permits net displacement up to r in each quadrature. The
opposed cardinal phases have identical initial energy and the same public cut. -/
theorem blind_phases (w : List Pair) (r : Int) (radius : 0 ≤ r)
    (budget : ∀ d, score (net w) d ≤ r) :
    ∃ d, energy (play (phase d (-r)) w) ≤ energy (phase d (-r)) ∧
      energy (phase d r) ≤ energy (play (phase d r) w) := by
  let v := net w
  let d := choose v
  let m := score v d
  have iLo : -v.i ≤ m := choose_max v negI
  have iHi : v.i ≤ m := choose_max v posI
  have qLo : -v.q ≤ m := choose_max v negQ
  have qHi : v.q ≤ m := choose_max v posQ
  have m0 : 0 ≤ m := by omega
  have cap : m ≤ r := budget d
  have si := square_le v.i m (by omega) iHi
  have sq := square_le v.q m (by omega) qHi
  have second := Int.mul_le_mul_of_nonneg_right cap m0
  have rm := Int.mul_nonneg radius m0
  have vi := Int.sq_nonneg v.i
  have vq := Int.sq_nonneg v.q
  have en0 : 0 ≤ energy v := by simp [energy, Int.pow_succ] at *; omega
  have enCap : energy v ≤ 2*r*m := by unfold energy; grind
  refine ⟨d, ?_, ?_⟩
  · rw [play_net]
    have opposite := shifted v d (-r)
    change energy (add (phase d (-r)) v) ≤ energy (phase d (-r))
    change energy (add (phase d (-r)) v) - energy (phase d (-r)) = energy v+2*(-r)*m at opposite
    grind
  · rw [play_net]
    have same := shifted v d r
    change energy (phase d r) ≤ energy (add (phase d r) v)
    change energy (add (phase d r) v) - energy (phase d r) = energy v+2*r*m at same
    grind

namespace Examples

/-- At every hidden cardinal phase a three-unit touch spans 25 to 121 through 64. -/
theorem four_releases (d : Direction) :
    let x := phase d 8
    [level x x (-3), level x x 0, level x x 3] = [25,64,121] := by
  cases d <;> decide

theorem stale_phase :
    [level ⟨0,8⟩ ⟨8,0⟩ (-3), level ⟨0,8⟩ ⟨8,0⟩ 3] = [73,73] ∧
    [level ⟨-8,0⟩ ⟨8,0⟩ (-3), level ⟨-8,0⟩ ⟨8,0⟩ 3] = [121,25] := by decide

/-- The two states have the same I coordinate. A shared single pulse cannot catch both. -/
theorem i_only (d : Direction) :
    64 ≤ energy (move ⟨0,8⟩ d 3) ∨ 64 ≤ energy (move ⟨0,-8⟩ d 3) := by
  cases d <;> decide

/-- Both measurement errors are two. The chosen projection loses four. -/
theorem sharp_read_loss :
    ReadBound ⟨6,10⟩ ⟨8,8⟩ 2 ∧
    score ⟨6,10⟩ (choose ⟨8,8⟩) = 6 ∧ score ⟨6,10⟩ posQ = 10 := by
  exact ⟨by intro d; cases d <;> decide, by decide, by decide⟩

end Examples
end Helena.RingTouch

/-- info: 'Helena.RingTouch.choose_max' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.RingTouch.choose_max

/-- info: 'Helena.RingTouch.alignment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.RingTouch.alignment

/-- info: 'Helena.RingTouch.energy_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Helena.RingTouch.energy_change

/-- info: 'Helena.RingTouch.level_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Helena.RingTouch.level_gap

/-- info: 'Helena.RingTouch.ordered_knob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Helena.RingTouch.ordered_knob

/-- info: 'Helena.RingTouch.measured_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Helena.RingTouch.measured_step

/-- info: 'Helena.RingTouch.play_net' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Helena.RingTouch.play_net

/-- info: 'Helena.RingTouch.blind_phases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Helena.RingTouch.blind_phases

/-- info: 'Helena.RingTouch.Examples.four_releases' does not depend on any axioms -/
#guard_msgs in
#print axioms Helena.RingTouch.Examples.four_releases

/-- info: 'Helena.RingTouch.Examples.stale_phase' does not depend on any axioms -/
#guard_msgs in
#print axioms Helena.RingTouch.Examples.stale_phase

/-- info: 'Helena.RingTouch.Examples.i_only' does not depend on any axioms -/
#guard_msgs in
#print axioms Helena.RingTouch.Examples.i_only

/-- info: 'Helena.RingTouch.Examples.sharp_read_loss' does not depend on any axioms -/
#guard_msgs in
#print axioms Helena.RingTouch.Examples.sharp_read_loss
