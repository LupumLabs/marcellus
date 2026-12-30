import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRays

/-! # Assigning actual bias endpoints to the original rows

The target height is common to every retained row. Once a choice of
reached position has been made for each row, every subsequent subset
pays the same sharp factor two, without any further choice of lifts.
Only transversality to the chosen line is used.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointAssignment

open Electrostatics Level RayChart RayCount RayEnd RayDirection RayZero RaySurface RayAngle
open RayAtlas RayPartition RayIntegral RayReached RayFoldDirections Set MeasureTheory

set_option autoImplicit false
noncomputable section

open scoped ENNReal Classical

variable {n m k J : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {c : Space} {R : ℝ} {E : Finset (Fin m)} {f : Fin m → Space} {a : Plane}

structure Match (s : Sample p q 0 z) (c : Space) (R : ℝ)
    (E : Finset (Fin m)) (f : Fin m → Space) : Prop where
  pos : 0 < R
  hit : ∀ i ∈ E, ∃ t ∈ Ioo (0:unitInterval) 1,
    Reaches (starts (path c R) (sample c R s) i) t (f i)

variable {s : Sample p q 0 z}

theorem Match.actual (h : Match s c R E f) (i) (hi : i ∈ E) :
    Accessible c s (f i) := by
  obtain ⟨t,ht,e⟩ := h.hit i hi
  exact ⟨R,h.pos,i,t,ht,e⟩

theorem Match.restrict (h : Match s c R E f) {V : Finset (Fin m)} (sub : V ⊆ E) :
    Match s c R V f := ⟨h.pos,fun i hi => h.hit i (sub hi)⟩

theorem Match.capacity (h : Match s c R E f) (live : c ≠ 0) (ok : Good p q c) :
    E.card ≤ 2 * (E.image f).card := by
  rw [mul_comm]
  by_contra! bad
  have cover (i) (hi : i ∈ E) : f i ∈ E.image f := Finset.mem_image_of_mem f hi
  obtain ⟨x,hx,large⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to cover bad
  let T := E.filter fun i => f i = x
  let g (i : T) := starts (path c R) (sample c R s) i
  have inj : Function.Injective g := by
    intro i j eq
    exact Subtype.ext (s.inj (congrArg point eq))
  have hit (i : T) : ∃ t, Reaches (g i) t x := by
    obtain ⟨inE,eq⟩ := Finset.mem_filter.mp i.property
    obtain ⟨t,_,e⟩ := h.hit i inE
    exact ⟨t,eq ▸ e⟩
  have atX : Accessible c s x := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact h.actual i hi
  have bound := RayCapacity.two (line live h.pos) (ok x (on_ray atX)) g inj
    (fun _ => rfl) hit
  rw [Fintype.card_coe] at bound
  exact large.not_ge bound

theorem initial (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (hc : c ≠ 0) :
    ∃ R, ∃ E : Finset (Fin m), ∃ f, m ≤ n + E.card ∧ Match s c R E f := by
  obtain ⟨R,⟨w,ex,_⟩,pos⟩ := ((RayHigh.eventual hp hq hc).and
    (Filter.eventually_gt_atTop 0)).exists
  have e : LevelPeak.Exact p q (path c R 1) w := by rwa [final]
  have good : LevelGeneric.Good p q (path c R 1) := by
    intro y off val
    obtain ⟨i,rfl⟩ := e.all y off val
    exact e.reg i
  let v := path c R
  let s' := sample c R s
  let D := events v s'
  have hit (i) (hi : i ∈ D) : ∃ x, ∃ t ∈ Ioo (0:unitInterval) 1,
      Reaches (starts v s' i) t x := by
    obtain ⟨t,x,h⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨x,t,RayTerminal.inside (line hc pos).cont rfl good h,h⟩
  choose! f all using hit
  exact ⟨R,D,f,RayZero.count hp hq (line hc pos).cont (live hc pos) s' e,pos,all⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointAssignment
