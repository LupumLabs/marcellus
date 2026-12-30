import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusSpread

/-! # Cover by nearest sites and nested near sets

For a fixed centre, each of the n landmark distances gives at most
one short family. Away from every landmark, the near-label sets are
nested. Their cardinalities therefore code at most n+1 splits. This
is the step which eliminates any dependence on the number of occupied
distance scales.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusCover

open HeightAnnulusCases HeightAnnulusSplit HeightAnnulusBands HeightAnnulusSpread
open Electrostatics SplitScale LiftProject Finset

set_option autoImplicit false
noncomputable section

variable {n L K : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c x y : Space}
  {S : Finset Space}

def edge (p : Fin n → Space) (c : Space) (L : ℕ) (i : Fin n) (x : Space) : Prop :=
  tol L * dist x c ≤ dist c (p i) ∧ tol L * dist c (p i) ≤ dist x c

def group (p : Fin n → Space) (c x : Space) :=
  univ.filter fun i => dist c (p i) ≤ dist x c

def code (p : Fin n → Space) (c x : Space) : Fin (n+1) :=
  ⟨(group p c x).card,Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin _))⟩

theorem nested (p : Fin n → Space) (c : Space) (le : dist x c ≤ dist y c) :
    group p c x ⊆ group p c y :=
  fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.trans le⟩

theorem same (h : code p c x = code p c y) : group p c x = group p c y := by
  have eq : (group p c x).card = (group p c y).card := congrArg Fin.val h
  rcases le_total (dist x c) (dist y c) with a|b
  · exact eq_of_subset_of_card_le (nested p c a) eq.ge
  exact (eq_of_subset_of_card_le (nested p c b) eq.le).symm

theorem separated (pos : 0 < dist x c) (away : ¬ ∃ i, edge p c L i x) :
    Split (group p c x) p c x (tol L) := by
  have sm : 8*tol L ≤ 1 := by linarith only [positive L,tiny L]
  have le (r : ℝ) (hr : 0 ≤ r) : tol L*r ≤ r :=
    mul_le_of_le_one_left hr (by linarith)
  refine ⟨pos,positive L,sm,?_,?_⟩
  · intro i hi
    have a : dist c (p i) ≤ dist x c := (mem_filter.mp hi).2
    exact le_of_not_ge fun bad => away ⟨i,bad,(le _ dist_nonneg).trans a⟩
  intro i hi
  have a : dist x c ≤ dist c (p i) := le_of_not_ge fun bad =>
    hi (mem_filter.mpr ⟨mem_univ _,bad⟩)
  exact le_of_not_ge fun bad => away ⟨i,(le _ pos.le).trans a,bad⟩

variable [NeZero n]

def Test (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ) (x : Space) : Prop :=
  ∀ c : Space, gap p x = dist x c → ∀ A, Split A p c x (tol L) →
    Balance L (mass A q / dist x c^3) (farSlope A p q c) ‖linear A p q c‖
      ‖force A p q c‖ (dist x c)

theorem edges (boxes : Boxes p L K S) (rad : ∀ x ∈ S, gap p x = dist x c)
    (pos : ∀ x ∈ S, 0 < dist x c) (hit : ∀ x ∈ S, ∃ i, edge p c L i x) :
    S.card ≤ n * short L K := by
  rw [← Fintype.card_fin n]
  apply cover _ hit
  intro i T sub h
  apply bands (boxes.mono sub) (fun x hx => rad x (sub hx)) (fun x hx => pos x (sub hx))
  intro x hx y hy
  exact ratio ((mul_le_mul_of_nonneg_left (h x hx).1 (positive L).le).trans (h y hy).2)

theorem groups (boxes : Boxes p L K S) (rad : ∀ x ∈ S, gap p x = dist x c)
    (roots : ∀ x ∈ S, Equilibrium p q x) (test : ∀ x ∈ S, Test p q L x)
    (low : ∀ x ∈ S, 1 ≤ (2:ℝ)^K * |relative p q x|)
    (away : ∀ x ∈ S, ¬ ∃ i, edge p c L i x) :
    S.card ≤ (n+1) * (4 * short L K) := by
  rw [← Fintype.card_fin (n+1)]
  apply cover (fun i x => code p c x = i) (fun x _ => ⟨_,rfl⟩)
  intro i T sub h
  rcases T.eq_empty_or_nonempty with eq|⟨a,ha⟩
  · simp [eq]
  have sp (x) (hx : x ∈ T) : Split (group p c a) p c x (tol L) := by
    rw [same ((h a ha).trans (h x hx).symm)]
    apply separated _ (away x (sub hx))
    rw [← rad x (sub hx)]
    exact gap_pos (roots x (sub hx)).1
  exact fixed (fun x hx => roots x (sub hx)) (fun x hx => low x (sub hx)) (boxes.mono sub)
    (fun x hx => rad x (sub hx)) sp (fun x hx => test x (sub hx) c (rad x (sub hx)) _ (sp x hx))

def cost (n L K : ℕ) := 9*n^2*short L K

theorem count (boxes : Boxes p L K S) (roots : ∀ x ∈ S, Equilibrium p q x)
    (test : ∀ x ∈ S, Test p q L x) (low : ∀ x ∈ S, 1 ≤ (2:ℝ)^K * |relative p q x|) :
    S.card ≤ cost n L K := by
  classical
  have choose (x) (_ : x ∈ S) : ∃ i, gap p x = dist x (p i) := by
    obtain ⟨i,_,h⟩ := exists_mem_eq_inf' univ_nonempty fun i => dist x (p i)
    exact ⟨i,h⟩
  have each (i : Fin n) (T) (sub : T ⊆ S) (rad : ∀ x ∈ T, gap p x = dist x (p i)) :
      T.card ≤ n * short L K + (n+1) * (4 * short L K) := by
    let P := fun x => ∃ j, edge p (p i) L j x
    let U := T.filter P
    let V := T.filter fun x => ¬ P x
    have u : U ⊆ T := filter_subset ..
    have v : V ⊆ T := filter_subset ..
    rw [← card_filter_add_card_filter_not (s := T) P]
    refine Nat.add_le_add (edges (boxes.mono (u.trans sub)) (fun x hx => rad x (u hx))
      (fun x hx => dist_pos.mpr ((roots x (sub (u hx))).1 i)) (fun _ h => (mem_filter.mp h).2)) ?_
    exact groups (boxes.mono (v.trans sub)) (fun x hx => rad x (v hx))
      (fun x hx => roots x (sub (v hx))) (fun x hx => test x (sub (v hx)))
      (fun x hx => low x (sub (v hx))) (fun _ h => (mem_filter.mp h).2)
  apply (cover _ choose each).trans
  rw [Fintype.card_fin,cost]
  have nz := NeZero.pos n
  have le : n+1 ≤ 2*n := by omega
  apply (Nat.mul_le_mul_left n (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)).trans
  exact le_of_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusCover
