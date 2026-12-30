import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeKelvinDisk
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeLevel

/-! # One-near S2 as an exterior count with variable central strength

Invert at the unique near pole k. The two original negative labels and k are
on a circle, all other labels in the closed disk. At a maximum the positive
level C becomes the negative strength −C at k, and the new level is −q k.
The count below ranges over all C simultaneously. Bounding the count for each
fixed inverted potential separately would leave this quantifier unresolved.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeKelvin

open Challenge EuclideanGeometry Ridge RidgeFar RidgeKelvinMap RidgeKelvinDisk
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l k : Fin n}
  {v e X : Space} {b : ℝ}

/-- Pair the physical level with the inverted point. -/
def entry (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (X : Space) : ℝ × Space :=
  (potential q p X, inversion (p k) 1 X)

/-- Exterior maxima with the prescribed common negative level. The first
component is the magnitude of the varying negative charge at the pole. -/
def graph (p : Fin n → Space) (q : Fin n → ℝ) (i k : Fin n) (v e : Space) (b : ℝ) :
    Set (ℝ × Space) :=
  {w | 0 < w.1 ∧
    radius (p k) (p i) e < dist w.2 (center (p k) (p i) e) ∧
    Maximum (sites p k) (load p q k w.1) v b w.2 ∧
    potential (load p q k w.1) (sites p k) w.2 = -q k}

theorem entry_injective (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) :
    Function.Injective (entry p q k) :=
  fun _ _ eq => inversion_injective _ one_ne_zero (congrArg Prod.snd eq)

/-- The level and point together give an exact correspondence. -/
theorem graph_image (s : Single p q i l k v e b) :
    entry p q k '' {X ∈ side p i e | Maximum p q v b X} = graph p q i k v e b := by
  ext w
  constructor
  · rintro ⟨X, ⟨up, h⟩, rfl⟩
    have away := (mem_iff.mp h.1).1
    exact ⟨RidgeLevel.positive s.unit s.level (fun j hi hl => (s.pos j hi hl).le) h,
      (outside s.near (away k)).mpr up, forward s.inj (s.level k) h rfl⟩
  rintro ⟨_, out, h, eq⟩
  let X := inversion (p k) 1 w.2
  have inv : inversion (p k) 1 X = w.2 := inversion_inversion _ one_ne_zero _
  have original : Maximum p q v b X ∧ potential q p X = w.1 := by
    rw [maximum_iff s.inj (s.level k), inv]
    exact ⟨h, eq⟩
  have up := (outside s.near ((mem_iff.mp original.1.1).1 k)).mp (by rwa [inv])
  exact ⟨X, ⟨up, original.1⟩, Prod.ext original.2 inv⟩

/-- An exterior point determines its varying central strength uniquely. -/
theorem single_level (s : Single p q i l k v e b) :
    Set.InjOn Prod.snd (graph p q i k v e b) := by
  rw [← graph_image s]
  rintro _ ⟨X, _, rfl⟩ _ ⟨Y, _, rfl⟩ eq
  exact congrArg (entry p q k) (inversion_injective (p k) one_ne_zero eq)

/-- Exact count of actual maxima, with no finiteness or equal-level assumption. -/
theorem graph_card (s : Single p q i l k v e b) :
    (graph p q i k v e b).encard = {X ∈ side p i e | Maximum p q v b X}.encard := by
  rw [← graph_image s]
  exact (entry_injective p q k).encard_image _

/-- Open equivalent formulation of the one-near problem. -/
def ExteriorBound : Prop :=
  ∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l k : Fin n}
    {v e : Space} {b : ℝ}, Single p q i l k v e b → (graph p q i k v e b).encard ≤ 2

theorem exterior_iff : ExteriorBound ↔ OneNear := by
  constructor
  · intro test n p q i l k v e b s
    rw [← graph_card s]
    exact test s
  intro test n p q i l k v e b s
  rw [graph_card s]
  exact test s

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeKelvin
