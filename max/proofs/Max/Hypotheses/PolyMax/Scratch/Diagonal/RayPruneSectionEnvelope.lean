import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionRoster

/-! # The first successful depth covers every later comparison

Both limiting radii move inward as depth increases. This permits a
single inventory of labels across all depths, chosen once for each
comparison budget. Each original start enters that inventory at most
once, even when many label pairs and witnesses cover it.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionEnvelope

open Electrostatics Level RayPruneSectionInterval RayPruneSectionWide
open RayPruneSectionRoster Set
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n m M N d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {i l : Fin n} {j : Fin m}

def pick (s : Sample p q 0 z) (d : ℕ) (k : Fin n × Fin n) :=
  if h : ∃ M, Cheap s k.1 k.2 M d then Nat.find h else 0

def labels (s : Sample p q 0 z) (d : ℕ) := group s (pick s d) d

theorem selected {s : Sample p q 0 z} (h : Cheap s i l M d) :
    pick s d (i,l) ≤ M ∧ Cheap s i l (pick s d (i,l)) d := by
  have live : ∃ M, Cheap s i l M d := ⟨M,h⟩
  simp only [pick,dif_pos live]
  exact ⟨Nat.find_min' live h,Nat.find_spec live⟩

theorem nested (le : N ≤ M) (p : Fin n → Space) (q : Fin n → ℝ) (i l : Fin n) :
    Icc (left p q i l M) (right p i l M) ⊆ Icc (left p q i l N) (right p i l N) := by
  have grow : depth N ≤ depth M :=
    pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (Nat.add_le_add_right le _)
  have first_nn : 0 ≤ first p i l := by
    rw [first]
    split
    · exact Finset.le_inf' _ _ (fun _ _ => dist_nonneg)
    exact le_rfl
  exact Icc_subset_Icc
    (max_le_max le_rfl (mul_le_mul_of_nonneg_right grow (RayLengths.nonneg ..)))
    (div_le_div_of_nonneg_left first_nn (pos N) grow)

theorem member (s : Sample p q 0 z) (pos : dist (z j) (p i) ∈
    Icc (left p q i l M) (right p i l M)) (cheap : Cheap s i l M d) :
    j ∈ labels s d := by
  obtain ⟨small,ok⟩ := selected cheap
  exact paid s (pick s d) (nested small p q i l pos) ok

theorem total (s : Sample p q 0 z) (d : ℕ) :
    (labels s d).card ≤ n^2 * (4*(6*d+2)) :=
  RayPruneSectionRoster.all s _ d

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionEnvelope
