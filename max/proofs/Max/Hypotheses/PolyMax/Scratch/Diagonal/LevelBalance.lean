import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelBias

/-! # Signed counts of complete nonzero fibers

At any nonzero target the total index of the cleared field is zero. Each
active site contributes its charge sign, so the signed inverse-image count is
exactly minus the sum of the charge signs. This needs no net charge, dipole,
general-position or level-regularity assumption beyond the given exact list.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelBalance

open Electrostatics Level LevelPeak LevelBias Index Finset
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}
  {z : Fin m → Space}

def volume (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin m → Space) (j : Fin m) :=
  (fderiv ℝ (field p q) (z j)).det

theorem balance (hc : c ≠ 0) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Exact p q c z) :
    (∑ j, orientation (volume p q z j)) + (∑ i, orientation (q i)) = 0 := by
  classical
  let S := univ.image z
  let P := univ.image p
  have hit (x : Space) : x ∈ S ↔ ∃ j, z j = x := by simp [S]
  have poles (x : Space) : x ∈ P ↔ x ∈ Set.range p := by simp [P,Set.mem_range]
  have dis : Disjoint S P := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨j,rfl⟩ := (hit x).mp hx
    obtain ⟨i,eq⟩ := (poles _).mp hy
    exact (s.reg j).off i eq.symm
  have all (x) : x ∈ S ∪ P ↔ H p q c x = 0 := by
    rw [mem_union,hit,poles,zeros,or_comm]
    apply or_congr_right
    refine ⟨?_,fun h => s.all x h.1 h.2⟩
    rintro ⟨j,rfl⟩
    exact ⟨(s.reg j).off,(s.reg j).value⟩
  have reg (x) (hx : x ∈ S ∪ P) : Function.Bijective (fderiv ℝ (H p q c) x) := by
    rcases mem_union.mp hx with h | h
    · obtain ⟨j,rfl⟩ := (hit x).mp h
      exact (physical (s.reg j)).1
    obtain ⟨i,rfl⟩ := (poles _).mp h
    exact (site hp hq c i).1
  obtain ⟨R,pos,out⟩ := exterior p q hc
  rw [← signed_count_halfspace (smooth p q c) (neg_ne_zero.mpr hc) pos out _ all reg,
    sum_union dis]
  unfold S P
  rw [sum_image s.inj.injOn,sum_image hp.injOn]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun j _ => (physical (s.reg j)).2.symm)
    (sum_congr rfl fun i _ => (site hp hq c i).2.symm)

def pos {k : ℕ} (a : Fin k → ℝ) := (univ.filter fun i => 0 < a i).card
def neg {k : ℕ} (a : Fin k → ℝ) := (univ.filter fun i => a i < 0).card

theorem split {k : ℕ} {a : Fin k → ℝ} (nz : ∀ i, a i ≠ 0) :
    pos a + neg a = k := by
  have flip : (univ.filter fun i => a i < 0) = univ.filter fun i => ¬0 < a i := by
    apply filter_congr
    intro i _
    exact ⟨fun h => h.not_gt,fun h => lt_of_le_of_ne (not_lt.mp h) (nz i)⟩
  rw [pos,neg,flip,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

theorem signed {k : ℕ} (a : Fin k → ℝ) :
    ∑ i, orientation (a i) = (pos a : ℝ) - neg a := by
  simp only [orientation,pos,neg,sum_sub_distrib,sum_boole]

theorem counts (hc : c ≠ 0) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Exact p q c z) :
    m+n = 2 * (pos (volume p q z) + pos q) ∧
    m+n = 2 * (neg (volume p q z) + neg q) := by
  have eq := balance hc hp hq s
  rw [signed,signed] at eq
  have same : pos (volume p q z) + pos q = neg (volume p q z) + neg q := by
    apply Nat.cast_injective (R := ℝ)
    push_cast
    linarith
  have hz := split (a := volume p q z) (fun j => (det_ne_iff_bijective _).mpr (s.reg j).bij)
  have hq' := split hq
  omega

theorem parity (hn : 0 < n) (hc : c ≠ 0) : LevelRecord.maximum c n % 2 = n % 2 := by
  obtain ⟨a,b,y,ha,hb,s⟩ := LevelPeak.realize hn hc
  have := (counts hc ha hb s).1
  omega

theorem minority (hc : c ≠ 0) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Exact p q c z) :
    m ≤ 2 * min (pos (volume p q z)) (neg (volume p q z)) + n := by
  have count := counts hc hp hq s
  have sites := split hq
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelBalance
