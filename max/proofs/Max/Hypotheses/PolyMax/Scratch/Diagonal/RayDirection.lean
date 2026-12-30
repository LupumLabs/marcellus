import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDrop

/-! # Fixed-direction comparison from actual regular equilibria

Follow a finite sample along the positive target ray, up to a high
regular level with exactly n inverse images. Only singularities reached by
the selected components on this ray are charged. If the ray is transverse
there, at least (m−n)/2 distinct critical positions are necessary.
The direction can be chosen after the finite sample.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDirection

open Electrostatics Level LevelPeak RayChart RayEnd RayCount RayTransverse RayCapacity
open RayDrop Filter Topology
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {c x : Space} {R : ℝ}

def path (c : Space) (R : ℝ) (s : unitInterval) := ((s:ℝ) * R) • c

theorem initial (c : Space) (R : ℝ) : path c R 0 = 0 := by simp [path]

theorem final (c : Space) (R : ℝ) : path c R 1 = R • c := by simp [path]

theorem line (hc : c ≠ 0) (pos : 0 < R) : Line (path c R) c := by
  refine ⟨hc,by unfold path; fun_prop,?_,fun s => ⟨_,rfl⟩⟩
  intro s t eq
  exact Subtype.ext (mul_right_cancel₀ pos.ne' ((smul_left_injective ℝ hc) eq))

theorem live (hc : c ≠ 0) (pos : 0 < R) (t : unitInterval) (ht : 0 < t) :
    path c R t ≠ 0 := smul_ne_zero (mul_pos (show (0:ℝ) < t from ht) pos).ne' hc

/-- Unrestricted critical positions on the open positive ray. -/
def Critical (p : Fin n → Space) (q : Fin n → ℝ) (c x : Space) :=
  Discriminant.critical p q x ∧ ∃ r : ℝ, 0 < r ∧ field p q x = r • c

def Good (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) :=
  ∀ x, Critical p q c x → Transverse p q c x

def sample (c : Space) (R : ℝ) (s : Sample p q 0 z) : Sample p q (path c R 0) z :=
  initial c R ▸ s

/-- A selected branch actually approaches x at an interior time on some truncation. -/
def Accessible (c : Space) (s : Sample p q 0 z) (x : Space) :=
  ∃ R : ℝ, 0 < R ∧ ∃ j t, t ∈ Set.Ioo (0:unitInterval) 1 ∧
    Reaches (starts (path c R) (sample c R s) j) t x

theorem on_ray {s : Sample p q 0 z} (a : Accessible c s x) : Critical p q c x := by
  obtain ⟨R,pos,j,t,ht,hit⟩ := a
  exact ⟨hit.1,_,mul_pos (show (0:ℝ) < t from ht.1) pos,hit.2.1⟩

theorem count (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (hc : c ≠ 0) (ok : ∀ x, Accessible c s x → Transverse p q c x) :
    ∃ P : Finset Space, m ≤ n + 2 * P.card ∧ ∀ x ∈ P, Accessible c s x := by
  obtain ⟨R,⟨w,exact,_⟩,pos⟩ := ((RayHigh.eventual hp hq hc).and (eventually_gt_atTop 0)).exists
  have endpt : Exact p q (path c R 1) w := by rwa [final]
  have good : LevelGeneric.Good p q (path c R 1) := by
    intro y off val
    obtain ⟨i,rfl⟩ := endpt.all y off val
    exact endpt.reg i
  have h := line hc pos
  have hit (j t y) (e : Reaches (starts (path c R) (sample c R s) j) t y) :
      Accessible c s y :=
    ⟨R,pos,j,t,RayTerminal.inside h.cont rfl good e,e⟩
  obtain ⟨P,le,reached⟩ := clean hp hq h (live hc pos) (sample c R s) endpt
    (fun j t y e => ok y (hit j t y e))
  refine ⟨P,le,?_⟩
  intro y hy
  obtain ⟨_,j,t,e⟩ := reached y hy
  exact hit j t y e

theorem full (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (hc : c ≠ 0) (ok : Good p q c) :
    ∃ P : Finset Space, m ≤ n + 2 * P.card ∧ ∀ x ∈ P, Critical p q c x := by
  obtain ⟨P,le,h⟩ := count hp hq s hc (fun x e => ok x (on_ray e))
  exact ⟨P,le,fun x hx => on_ray (h x hx)⟩

theorem actual (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (inj : Function.Injective z) (roots : ∀ j, Nondegenerate p q (z j))
    (hc : c ≠ 0) (ok : Good p q c) :
    ∃ P : Finset Space, m ≤ n + 2 * P.card ∧
      ∀ x ∈ P, (∀ i, x ≠ p i) ∧ (fderiv ℝ (field p q) x).det = 0 ∧
        ∃ r : ℝ, 0 < r ∧ field p q x = r • c := by
  obtain ⟨P,le,h⟩ := full hp hq ⟨inj,fun j => zero_iff.mpr (roots j)⟩ hc ok
  exact ⟨P,le,fun x hx => ⟨(h x hx).1.1,(h x hx).1.2,(h x hx).2⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDirection
