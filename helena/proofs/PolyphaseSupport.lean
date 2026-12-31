import Std

set_option autoImplicit false

/-!
# Projected-frame support of the two-stage cached fixture

The five temporal stages are stem, doubling, residual, doubling, residual.
Each may inspect its three legal input taps and its absolute output index.
The head is pointwise. A live PCM frame uses an external source at that frame
and two actual adjacent amplitudes. Integer clocks use floor division and allow
both streams to specify the same startup padding where required. Equality can
be instantiated on bit patterns. Relating these pure operations to the cached
backend, its fixed configuration and its finalized delivery frontier is separate.
-/

namespace Helena.PolyphaseSupport

abbrev Tap := Fin 3
abbrev Layer (A B : Type) := Int → (Tap → A) → B

structure Decoder (P A B C D E F : Type) where
  stem : Layer P A
  up1 : Layer A B
  res1 : Layer B C
  up2 : Layer C D
  res2 : Layer D E
  head : Int → E → F

variable {P A B C D E F S O : Type}

private def sameRate (op : Layer A B) (x : Int → A) (t : Int) :=
  op t (fun i => x (t - (i.val : Int)))

private def doubleRate (op : Layer A B) (x : Int → A) (t : Int) :=
  op t (fun i => x (t / 2 - (i.val : Int)))

def amp (d : Decoder P A B C D E F) (x : Int → P) (t : Int) : F :=
  d.head t (sameRate d.res2 (doubleRate d.up2 (sameRate d.res1
    (doubleRate d.up1 (sameRate d.stem x)))) t)

/-- Trace a dependency backwards from the second residual to the stem. -/
def projectedAt (t : Int) (r₂ u₂ r₁ u₁ s : Tap) : Int :=
  (((t - r₂.val) / 2 - u₂.val - r₁.val) / 2 - u₁.val) - s.val

def oldest (t : Int) := (t - 2) / 4 - 6
def newest (t : Int) := t / 4

theorem path_bounds (t : Int) (r₂ u₂ r₁ u₁ s : Tap) :
    oldest t ≤ projectedAt t r₂ u₂ r₁ u₁ s ∧ projectedAt t r₂ u₂ r₁ u₁ s ≤ newest t := by
  have bound (i : Tap) : 0 ≤ (i.val : Int) ∧ (i.val : Int) ≤ 2 := by
    have := i.isLt
    omega
  have res2Bounds := bound r₂
  have up2Bounds := bound u₂
  have res1Bounds := bound r₁
  have up1Bounds := bound u₁
  have stemBounds := bound s
  unfold projectedAt oldest newest
  omega

theorem extreme_paths (t : Int) :
    projectedAt t 2 2 2 2 2 = oldest t ∧ projectedAt t 0 0 0 0 0 = newest t := by
  change (((t-2)/2-2-2)/2-2-2 = (t-2)/4-6) ∧ (((t-0)/2-0-0)/2-0-0 = t/4)
  omega

private theorem residues : ∀ (r : Fin 4) (k : Fin 8), oldest r.val ≤ -(k.val : Int) →
    ∃ a b c d e : Tap, projectedAt r.val a b c d e = -(k.val : Int) := by decide +kernel

/-- Every integer in the interval occurs along at least one legal tap path. -/
theorem support_exact (t j : Int) : (∃ a b c d e : Tap, projectedAt t a b c d e = j) ↔
    oldest t ≤ j ∧ j ≤ newest t := by
  constructor
  · rintro ⟨a,b,c,d,e,rfl⟩
    exact path_bounds t a b c d e
  · rintro ⟨lo,hi⟩
    let r : Fin 4 := ⟨(t%4).toNat,by omega⟩
    let k : Fin 8 := ⟨(t/4-j).toNat,by unfold oldest at lo; omega⟩
    have hr : (r.val : Int) = t%4 := by dsimp [r]; omega
    have hk : (k.val : Int) = t/4-j := by dsimp [k]; unfold newest at hi; omega
    obtain ⟨a,b,c,d,e,atPhase⟩ := residues r k (by rw [hr,hk]; unfold oldest at *; omega)
    refine ⟨a,b,c,d,e,?_⟩
    rw [hr,hk] at atPhase
    unfold projectedAt at *
    omega

theorem amp_congr (d : Decoder P A B C D E F) (x y : Int → P) (t : Int)
    (same : ∀ j, oldest t ≤ j → j ≤ newest t → x j = y j) : amp d x t = amp d y t := by
  unfold amp sameRate doubleRate
  apply congrArg (d.head t)
  apply congrArg (d.res2 t)
  funext r₂
  apply congrArg (d.up2 _)
  funext u₂
  apply congrArg (d.res1 _)
  funext r₁
  apply congrArg (d.up1 _)
  funext u₁
  apply congrArg (d.stem _)
  funext s
  exact same _ (path_bounds t r₂ u₂ r₁ u₁ s).1 (path_bounds t r₂ u₂ r₁ u₁ s).2

def pcm (d : Decoder P A B C D E F) (mix : Int → S → F → F → O)
    (x : Int → P) (source : Int → S) (n : Int) : O :=
  mix n (source n) (amp d x (n/2)) (amp d x (n/2+1))

/-- Only a finite common interval is needed for this one finalized live sample. -/
theorem pcm_congr (d : Decoder P A B C D E F) (mix : Int → S → F → F → O)
    (x y : Int → P) (left right : Int → S) (n : Int) (src : left n = right n)
    (same : ∀ j, oldest (n/2) ≤ j → j ≤ newest (n/2+1) → x j = y j) :
    pcm d mix x left n = pcm d mix y right n := by
  have current := amp_congr d x y (n/2) (fun j lo hi => same j lo (by unfold newest at *; omega))
  have next := amp_congr d x y (n/2+1) (fun j lo hi => same j (by unfold oldest at *; omega) hi)
  simp only [pcm,src,current,next]

theorem clean_iff (J n : Int) : J ≤ oldest (n/2) ↔ 8*J+52 ≤ n := by
  unfold oldest
  omega

theorem live_suffix (d : Decoder P A B C D E F) (mix : Int → S → F → F → O)
    (x y : Int → P) (left right : Int → S) (J n : Int) (src : left n = right n)
    (suffix : ∀ j, J ≤ j → x j = y j) (cut : 8*J+52 ≤ n) :
    pcm d mix x left n = pcm d mix y right n := by
  exact pcm_congr d mix x y left right n src (fun j lo _ => suffix j (Int.le_trans ((clean_iff J n).2 cut) lo))

private def far : Layer Int Int := fun _ taps => taps 2
private def farDecoder : Decoder Int Int Int Int Int Int Int := ⟨far,far,far,far,far,fun _ a => a⟩
private def impulse (J j : Int) : Int := if j = J-1 then 1 else 0

/-- Linear interpolation at hop two, scaled by two to keep exact integers. -/
private def blend (n source a b : Int) := source * (if n % 2 = 0 then 2*a else a+b)

private theorem far_reads (x : Int → Int) (t : Int) : amp farDecoder x t = x (oldest t) := by
  exact congrArg x (extreme_paths t).1

/-- The histories differ only at J-1. A unit source still exposes the difference
on the last half-hop. This proves optimality from tap support alone. With fixed
startup padding, take J-1 to be an editable input frame, as in the J=3 example. -/
theorem sharp (J : Int) :
    (∀ j, J ≤ j → impulse J j = 0) ∧
    pcm farDecoder blend (impulse J) (fun _ => 1) (8*J+51) = 1 ∧
    pcm farDecoder blend (fun _ => 0) (fun _ => 1) (8*J+51) = 0 := by
  have now : oldest ((8*J+51)/2) = J-1 := by unfold oldest; omega
  have next : oldest ((8*J+51)/2+1) = J := by unfold oldest; omega
  have odd : (8*J+51)%2 ≠ 0 := by omega
  have distinct : J ≠ J-1 := by omega
  exact ⟨fun j h => if_neg (by omega), by simp [pcm,far_reads,now,next,blend,odd,impulse,distinct],
    by simp [pcm,far_reads,blend,odd]⟩

private def laterProbe (j : Int) : Int := if j = 10 then 3 else 0

/-- The frame-10 probe remains audible on both trajectories after erasure. -/
theorem shared_probe :
    pcm farDecoder blend (fun j => impulse 3 j + laterProbe j) (fun _ => 1) 132 = 6 ∧
    pcm farDecoder blend laterProbe (fun _ => 1) 132 = 6 := by decide +kernel

/-- info: [2, 2, 2, 1, 0, 0] -/
#guard_msgs in
#eval ([72,73,74,75,76,77] : List Int).map (pcm farDecoder blend (impulse 3) (fun _ => 1))

/-- info: [(2, 3), (3, 3)] -/
#guard_msgs in
#eval ([75,76] : List Int).map (fun n => (oldest (n/2),oldest (n/2+1)))

/-- info: 'Helena.PolyphaseSupport.support_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms support_exact

/-- info: 'Helena.PolyphaseSupport.pcm_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pcm_congr

/-- info: 'Helena.PolyphaseSupport.live_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms live_suffix

/-- info: 'Helena.PolyphaseSupport.sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sharp

end Helena.PolyphaseSupport
