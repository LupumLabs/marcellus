import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPanel
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusMarkers

/-! # Simultaneous labels at selected static observations

Group any chosen columns by the marker assigned in each. The cost
is one factor max(1,b) per column, independent of the number of
deterministic menus or pairs of rational choices tested afterward.
The hypotheses on a test are imposed at every position of its own
domain, including the marker. The marker need not be a member of
the resulting cluster.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCluster

open SignSpread.ArcColumn SignSpread.DeleteWitness HeightApolloniusBlocks
open HeightApolloniusPanel HeightApolloniusAlternatives HeightApolloniusMarkers
open HeightApolloniusSigns

set_option autoImplicit false
noncomputable section

variable {n b N : ℕ} {A : Table n} {V U W : Finset Space} {J : Finset (Option (Fin n))}
  {D : Option (Fin n) → Set Space} {j : Option (Fin n)}

def Cluster (A : Table n) (D : Option (Fin n) → Set Space) (b : ℕ)
    (J : Finset (Option (Fin n))) (W : Finset Space) :=
  ∀ j ∈ J, ∃ z ∈ D j, ∀ x ∈ W, United (D j) b (read A j x) z

theorem one (p : Panel A D b V) (sub : U ⊆ V) (hj : j ∈ cols A)
    (many : N * max 1 b < U.card) :
    ∃ W ⊆ U, N < W.card ∧ ∃ z ∈ D j, ∀ x ∈ W, United (D j) b (read A j x) z := by
  classical
  obtain ⟨R,inc,cap,link⟩ := p j hj
  let T := fun z => U.filter fun x => United (D j) b (read A j x) z
  have cover : U ⊆ R.biUnion T := by
    intro x hx
    obtain ⟨z,hz,u⟩ := link x (sub hx)
    exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_filter.mpr ⟨hx,u⟩⟩
  have high : ∃ z ∈ R, N < (T z).card := by
    by_contra! low
    apply many.not_ge
    calc
      _ ≤ (R.biUnion T).card := Finset.card_le_card cover
      _ ≤ ∑ z ∈ R, (T z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ R, N := Finset.sum_le_sum low
      _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_left N cap
  obtain ⟨z,hz,big⟩ := high
  exact ⟨T z,Finset.filter_subset _ _,big,z,inc hz,fun _ h => (Finset.mem_filter.mp h).2⟩

theorem group (p : Panel A D b V) (sub : U ⊆ V) (js : J ⊆ cols A)
    (many : N * (max 1 b)^J.card < U.card) :
    ∃ W ⊆ U, N < W.card ∧ Cluster A D b J W := by
  classical
  induction J using Finset.induction_on generalizing N with
  | empty => exact ⟨U,Finset.Subset.refl _,by simpa using many,by simp [Cluster]⟩
  | @insert j J hj ih =>
    rw [Finset.card_insert_of_notMem hj,pow_succ',← mul_assoc] at many
    obtain ⟨Y,sy,cy,all⟩ := ih ((Finset.subset_insert ..).trans js) many
    obtain ⟨Z,sz,cz,win⟩ := one p (sy.trans sub) (js (Finset.mem_insert_self ..)) cy
    refine ⟨Z,sz.trans sy,cz,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | kJ
    · exact win
    obtain ⟨z,hz,u⟩ := all k kJ
    exact ⟨z,hz,fun _ h => u _ (sz h)⟩

theorem uniform {ι : Type*} (h : Cluster A D b J W) (sub : W ⊆ A.T) (hj : j ∈ J)
    (dom : layer A j ⊆ D j) (g : Space → ι) (c : Codes (D j) b g) :
    ∃ a, ∀ x ∈ W, g (read A j x) = a := by
  obtain ⟨z,hz,u⟩ := h _ hj
  exact ⟨g z,fun x hx => same (u x hx) (dom ⟨x,sub hx,rfl⟩) hz c⟩

theorem sign {r : ℕ} (h : Cluster A D (4*r) J W) (sub : W ⊆ A.T) (hj : j ∈ J)
    (dom : layer A j ⊆ D j) (f g : Space → ℝ) (a : Choice (D j) r f)
    (c : Choice (D j) r g) (eq : ∀ y ∈ D j, f y ^ 2 = g y ^ 2) (live : ∀ y ∈ D j, f y ≠ 0) :
    (∀ x ∈ W, g (read A j x) = f (read A j x)) ∨
      (∀ x ∈ W, g (read A j x) = -f (read A j x)) := by
  obtain ⟨z,hz,u⟩ := h _ hj
  have cross (x) (hx : x ∈ W) :=
    linked (u x hx) (dom ⟨x,sub hx,rfl⟩) hz f g a c eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (eq z hz).symm with yes | no
  · left
    intro x hx
    exact mul_right_cancel₀ (live z hz) (by rw [← cross x hx,yes])
  right
  intro x hx
  exact mul_right_cancel₀ (live z hz) (by rw [← cross x hx,no,neg_mul,mul_neg])

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCluster
