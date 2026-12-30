import Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyDirections
import Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyFlat

/-! # Early incidence rectangles with exact angular separation

Every fold has the same original start as the corresponding entry
of its row. Different rows never agree in projective direction from
any choice of observers and columns, including the start column.
Strict inequalities and finite injectivity are imposed after the
whole array of starts, times and positions has been transported.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyRows

open Electrostatics Challenge Set Filter Topology StableTip JourneyDirections CancelSplit

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)
open JourneyTransfer

variable {n : ℕ} {A : P n} {R F : Type*}
  {x : R → Space} {y : R × F → Tip} {i : F → Fin n} {τ : ℝ}

def view (x : R → Space) (y : R × F → Tip) (r : R) (a : Option F) :=
  a.elim (x r) fun j => (y (r,j)).2.1

def column (i : F → Fin n) (e : R × F) := i e.2

def link (r : R) (e : R × F) := r = e.1

structure Distinct (p : Fin n → Space) (x : R → Space) (y : R × F → Tip) : Prop where
  starts : Function.Injective x
  folds : Function.Injective (fun e => (y e).2.1)
  times : ∀ j, Function.Injective (fun r => (y (r,j)).1)
  early : ∀ e, ((y e).1 : ℝ) < 1/2
  apart : Separate p (view x y)

theorem keep_injective {T X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Finite T] {a : X} {f : X → T → Y} (h : Function.Injective (f a))
    (c : ∀ i, ContinuousAt (fun b => f b i) a) :
    ∀ᶠ b in 𝓝 a, Function.Injective (f b) := by
  have same (i j) : ∀ᶠ b in 𝓝 a, f b i = f b j → i = j := by
    by_cases eq : i = j
    · exact Eventually.of_forall fun _ _ => eq
    exact (((c i).ne_iff_eventually_ne (c j)).mp (h.ne eq)).mono fun _ ne e => (ne e).elim
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (same i)] with b hb
  exact fun i j => hb i j

variable [Finite R] [Finite F]

theorem stable (a : Distinct A.1 x y) :
    ∀ᶠ b : P n × (R → Space) × (R × F → Tip) in 𝓝 (A,x,y),
      Distinct b.1.1 b.2.1 b.2.2 := by
  let T := P n × (R → Space) × (R × F → Tip)
  have sel := keep_injective (f := fun b : T => b.2.1) (a := (A,x,y)) a.starts
    (fun _ => by fun_prop)
  have ends := keep_injective (f := fun b : T => fun e => (b.2.2 e).2.1) (a := (A,x,y))
    a.folds (fun _ => by fun_prop)
  have ct (j) := keep_injective (f := fun b : T => fun r => (b.2.2 (r,j)).1)
    (a := (A,x,y)) (a.times j) (fun _ => by fun_prop)
  have tm (e) : Continuous (fun b : T => ((b.2.2 e).1 : ℝ)) := by fun_prop
  have before : ∀ᶠ b : T in 𝓝 (A,x,y), ∀ e, ((b.2.2 e).1 : ℝ) < 1/2 :=
    eventually_all.mpr fun e => (tm e).continuousAt.eventually (gt_mem_nhds (a.early e))
  have sep := JourneyDirections.stable (q := fun b : T => b.1.1)
    (f := fun b : T => view b.2.1 b.2.2) (a := (A,x,y)) a.apart (fun _ => by fun_prop)
    (by rintro _ (_|k) <;> simp only [view,Option.elim_none,Option.elim_some] <;> fun_prop)
  filter_upwards [sel,ends,eventually_all.mpr ct,before,sep] with b s f t h p
  exact ⟨s,f,t,h,p⟩

theorem copy (h : StableTable.Table A x (column i) y link) (a : Distinct A.1 x y)
    (hn : 3 ≤ n) {j : Fin n} (spare : ∀ f, i f ≠ j) (pos : 0 < τ) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ B in atTop, ∀ D,
      ∃ (C : P (n+1)) (u : R → Space) (v : R × F → Tip),
      Copy τ B K D C u (column (fun f => (i f).succ)) v link ∧ Distinct C.1 u v := by
  have used : ∀ e : R × F, ∃ r, link r e := fun e => ⟨e.1,rfl⟩
  filter_upwards [JourneyTransfer.one h used hn (fun e => spare e.2) pos] with K now
  filter_upwards [now] with B get
  intro D
  obtain ⟨s,take⟩ := (get D).exists
  have dist : Distinct (add A j s).1 x y := {a with apart := duplicate_site a.apart j}
  exact (take (fun C u v => Distinct C.1 u v) (stable (A := add A j s) dist)).exists

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyRows
