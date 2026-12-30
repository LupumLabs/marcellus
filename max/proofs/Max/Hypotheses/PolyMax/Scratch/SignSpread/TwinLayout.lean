import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinShape
import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinJet

/-! # Separated copies of a three-source cluster

The centers are consecutive nonpositive integers. The auxiliary charge
at 2 and the unit charges at 3,4,… give the negative background whose
absolute value fixes each cluster's scale. A small increase of the
auxiliary charge is visible at different reversal times in each row.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinLayout

open ReplaySites TwinJet TwinShape

set_option autoImplicit false
noncomputable section

variable {m k : ℕ}

def center (g : Fin m) : ℝ := -(g.val:ℝ)
def label (j : Fin k) : ℝ := 3 + (j.val:ℝ)

def mass (k : ℕ) (g : Fin m) : ℝ :=
  1/(2-center g)^2 + ∑ j : Fin k, 1/(label j-center g)^2

def level (g : Fin m) (j : Fin k) (ε : ℝ) :=
  ε/2 * ((label j-center g)/(2-center g))^2

theorem nonpos (g : Fin m) : center g ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg _)

theorem right (j : Fin k) : 2 < label j := by
  unfold label
  linarith [Nat.cast_nonneg (α := ℝ) j.val]

theorem space {g h : Fin m} (lt : g < h) : center h + 1 ≤ center g := by
  have a : (g.val:ℝ) + 1 ≤ (h.val:ℝ) := by exact_mod_cast (show g.val+1 ≤ h.val from lt)
  unfold center
  linarith

theorem centers : Function.Injective (center (m := m)) := by
  intro g h eq
  simpa [center,Fin.ext_iff] using eq

theorem labels : Function.Injective (label (k := k)) := by
  intro i j eq
  simpa [label,Fin.ext_iff] using eq

theorem pos (k : ℕ) (g : Fin m) : 0 < mass k g := by
  have a : 0 < 2-center g := by linarith [nonpos g]
  unfold mass
  positivity

theorem level_pos (g : Fin m) (j : Fin k) {ε : ℝ} (he : 0 < ε) :
    0 < level g j ε := by
  have a : 0 < label j-center g := by linarith [right j,nonpos g]
  have b : 0 < 2-center g := by linarith [nonpos g]
  unfold level
  positivity

theorem levels (j : Fin k) {ε : ℝ} (he : 0 < ε) :
    Function.Injective (fun g : Fin m => level g j ε) := by
  intro g h eq
  have a (i : Fin m) : 0 < 2-center i := by linarith [nonpos i]
  have b (i : Fin m) : 0 < (label j-center i)/(2-center i) :=
    div_pos (by linarith [right j,nonpos i]) (a i)
  have d := (sq_eq_sq₀ (b g).le (b h).le).mp
    (mul_left_cancel₀ (by positivity : ε / 2 ≠ 0) eq)
  rw [div_eq_div_iff (a g).ne' (a h).ne'] at d
  apply centers
  apply mul_left_cancel₀ (sub_pos.mpr (right j)).ne'
  nlinarith

def location (g : Fin m) (δ u : ℝ) := center g + δ*u

def Near (g : Fin m) (s : ℝ) := center g - 1/4 < s ∧ s < center g + 1/4

theorem separate {g h : Fin m} {s : ℝ} (a : Near g s) (b : Near h s) : g = h := by
  rcases lt_trichotomy g h with lt|eq|gt
  · linarith [space lt,a.1,b.2]
  · exact eq
  linarith [space gt,b.1,a.2]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinLayout
