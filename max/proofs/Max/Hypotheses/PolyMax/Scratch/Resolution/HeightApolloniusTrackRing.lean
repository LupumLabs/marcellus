import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrack

/-! # Finite sums and polynomial spatial expressions in a secant row -/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackRing

open HeightApolloniusTrack HeightApolloniusSpace HeightApolloniusCost
open HeightApolloniusRadii Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {I J : Type*} {p : I → Space} {x : J → Space} {y : Space}
  {M : J → ℝ} {a b : ℕ} {f g : Space → ℝ}

def Plain (p : I → Space) (x : J → Space) (y : Space) (a : ℕ) (f : Space → ℝ) :=
  Track p x y (fun _ => 1) a f

theorem sum {A : Type*} (w : Cost p x a M) (s : Finset A) {F : A → Space → ℝ}
    (h : ∀ i ∈ s, Track p x y M a (F i)) : Track p x y M a (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Track.const (y := y) w 0
  | @insert i s out ih =>
    simp only [sum_insert out]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem scalar (c : ℝ) (h : Track p x y M a f) :
    Track p x y M a (fun t => c*f t) := by
  have step := (Track.const (fixed (d := 0) 1) c).mul h
  simpa only [Nat.zero_add,one_mul] using step

theorem append (h : Track p x y M a f) (k : Plain p x y b g) :
    Track p x y M (a+b) (fun t => f t*g t) := by
  simpa only [mul_one] using h.mul k

theorem mul (h : Plain p x y a f) (k : Plain p x y b g) :
    Plain p x y (a+b) (fun t => f t*g t) := append h k

theorem const (c : ℝ) : Plain p x y a (fun _ => c) :=
  Track.const (fixed 1) c

theorem translated (u : Space) (i : Fin 3) :
    Plain p x y 1 (fun t => (t-u) i) := by
  refine ⟨fixed _,?_,fun _ => EuclideanSpace.proj i,?_,?_,?_⟩
  · simpa only [one_mul] using HeightApolloniusRadii.translated (p := p) (x := x) i u
  · intro z
    change x z i - y i = (x z i - u i) - (y i - u i)
    ring
  · intro z _
    exact
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.sub_const (u i) (x := y)
  · intro v
    exact fixed _

theorem inner (u v : Space) :
    Plain p x y 2 (fun t => ⟪t-u,t-v⟫) := by
  have h := sum (y := y) (fixed (p := p) (x := x) (d := 2) 1) univ
    (F := fun i t => (t-u) i * (t-v) i) (fun i _ => mul (translated u i) (translated v i))
  simpa [Plain,PiLp.inner_apply,mul_comm] using h

theorem squared (u : Space) :
    Plain p x y 2 (fun t => dist t u ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq,dist_eq_norm] using
    inner (p := p) (x := x) (y := y) u u

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackRing
