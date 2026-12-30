import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiffSlope
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeArcs

/-! # A depth-two criterion on a compact part of a ridge

In a positive time scale, suppose the test for a negative charge slope
has positive second derivative. Then its positive set consists of at most
two intervals, each touching an endpoint. At any fixed positive strength
there are at most two physical maxima on the given part of the ridge.
The criterion needs no assumption on either endpoint being a maximum.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeQuasi

open Set Ridge RidgeBranch RidgeArcs RidgeDiffSlope
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {g j k Q : ℝ → ℝ} {l r u : ℝ}

/-- A strictly increasing scaled first derivative excludes an interior
positive island of the slope test. -/
theorem endpoint (test : ∀ t ∈ Icc l u, Motion g j k Q t) (pos : ∀ t ∈ Icc l u, 0 < k t)
    (hr : r ∈ Icc l u) (hg : 0 < g r) :
    (∀ t ∈ Icc l r, 0 < g t) ∨ ∀ t ∈ Icc r u, 0 < g t := by
  have inc : StrictMonoOn j (Icc l u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    · intro t ht
      obtain ⟨_, _, _, hj⟩ := (test t ht).speed
      exact hj.continuousAt.continuousWithinAt
    intro t ht
    have hs := interior_subset ht
    obtain ⟨_, hc, _, hj⟩ := (test t hs).speed
    rw [hj.deriv]
    exact mul_pos hc (pos _ hs)
  have hcont : ContinuousOn g (Icc l u) := by
    intro t ht
    obtain ⟨_, _, hd, _⟩ := (test t ht).speed
    exact hd.continuousAt.continuousWithinAt
  rcases le_total (j r) 0 with hn | hp
  · left
    have sub : Icc l r ⊆ Icc l u := Icc_subset_Icc_right hr.2
    have dec : StrictAntiOn g (Icc l r) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc ..) (hcont.mono sub)
      intro t ht
      have hs := sub (interior_subset ht)
      obtain ⟨_, hc, hd, _⟩ := (test t hs).speed
      rw [hd.deriv]
      rw [interior_Icc] at ht
      exact mul_neg_of_pos_of_neg hc ((inc hs hr ht.2).trans_le hn)
    exact fun _ ht => hg.trans_le (dec.antitoneOn ht (right_mem_Icc.mpr hr.1) ht.2)
  right
  have sub : Icc r u ⊆ Icc l u := Icc_subset_Icc_left hr.1
  have grow : StrictMonoOn g (Icc r u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (hcont.mono sub)
    intro t ht
    have hs := sub (interior_subset ht)
    obtain ⟨_, hc, hd, _⟩ := (test t hs).speed
    rw [hd.deriv]
    rw [interior_Icc] at ht
    exact mul_pos hc (hp.trans_lt (inc hr hs ht.1))
  exact fun _ ht => hg.trans_le (grow.monotoneOn (left_mem_Icc.mpr hr.2) ht ht.1)

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {v : Space}
  {b a : ℝ} {U T : Set Space} {γ : ℝ → Space} {I : Set ℝ} {x y z : Space}

/-- Every peak on the tested part belongs to an endpoint's full maximum arc. -/
theorem split (h : Branch p q i v b γ I) (sub : Icc l u ⊆ I)
    (inside : ∀ t ∈ Icc l u, γ t ∈ U) (high : ∀ t ∈ Icc l u, 0 < charge p q i (γ t))
    (test : ∀ t ∈ Icc l u, Motion g j k (strength p q i γ) t)
    (pos : ∀ t ∈ Icc l u, 0 < k t) (hz : z ∈ γ '' Icc l u) (peak : z ∈ peaks p q i v b U) :
    z ∈ connectedComponentIn (peaks p q i v b U) (γ l) ∨
      z ∈ connectedComponentIn (peaks p q i v b U) (γ u) := by
  obtain ⟨t, ht, rfl⟩ := hz
  have cont : ContinuousOn γ (Icc l u) :=
    fun t ht => (h.smooth t (sub ht)).continuousAt.continuousWithinAt
  have eq (s) (hs : s ∈ Icc l u) : γ s ∈ peaks p q i v b U ↔ 0 < g s := by
    rw [← (test s hs).sign]
    exact ⟨fun hx => ((maximum_iff h (sub hs)).mp hx.2.2).2,
      fun hn => ⟨inside _ hs, high _ hs, (maximum_iff h (sub hs)).mpr ⟨rfl, hn⟩⟩⟩
  rcases endpoint test pos ht ((eq t ht).mp peak) with left | right
  · left
    have part : Icc l t ⊆ Icc l u := Icc_subset_Icc_right ht.2
    have conn := isPreconnected_Icc.image γ (cont.mono part)
    apply conn.subset_connectedComponentIn (mem_image_of_mem _ (left_mem_Icc.mpr ht.1)) _
      (mem_image_of_mem _ (right_mem_Icc.mpr ht.1))
    rintro _ ⟨s, hs, rfl⟩
    exact (eq s (part hs)).mpr (left s hs)
  right
  have part : Icc t u ⊆ Icc l u := Icc_subset_Icc_left ht.1
  have conn := isPreconnected_Icc.image γ (cont.mono part)
  apply conn.subset_connectedComponentIn (mem_image_of_mem _ (right_mem_Icc.mpr ht.2)) _
    (mem_image_of_mem _ (left_mem_Icc.mpr ht.2))
  rintro _ ⟨s, hs, rfl⟩
  exact (eq s (part hs)).mpr (right s hs)

/-- A portion covered by two whole maximum components has charge depth at most two. -/
theorem depth_two (unit : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (ho : IsOpen U)
    (ha : 0 < a)
    (cover : ∀ z ∈ T, z ∈ peaks p q i v b U →
      z ∈ connectedComponentIn (peaks p q i v b U) x ∨
      z ∈ connectedComponentIn (peaks p q i v b U) y) :
    (T ∩ maximaAt p q i v b a U).encard ≤ 2 := by
  let M := maximaAt p q i v b a U
  let A (t : Space) := M ∩ connectedComponentIn (peaks p q i v b U) t
  have small (t) : (A t).encard ≤ 1 := by
    apply encard_le_one_iff_subsingleton.mpr
    intro z hz w hw
    obtain ⟨pz, az⟩ := (mem_maximaAt ha).mp hz.1
    have arc : connectedComponentIn (peaks p q i v b U) t ∈ arcs (peaks p q i v b U) :=
      ⟨z, pz, (connectedComponentIn_eq hz.2).symm⟩
    exact charge_injective unit level ho arc hz.2 hw.2
      (az.trans ((mem_maximaAt ha).mp hw.1).2.symm)
  have sub : T ∩ M ⊆ A x ∪ A y := by
    rintro z ⟨ht, hm⟩
    exact (cover z ht ((mem_maximaAt ha).mp hm).1).imp (And.intro hm) (And.intro hm)
  exact (encard_mono sub).trans ((encard_union_le _ _).trans
    ((add_le_add (small x) (small y)).trans_eq (by norm_num)))

/-- Conditional depth bound at every positive charge under the scaled curvature test. -/
theorem branch_bound (unit : ‖v‖ = 1) (ho : IsOpen U) (h : Branch p q i v b γ I)
    (sub : Icc l u ⊆ I) (inside : ∀ t ∈ Icc l u, γ t ∈ U)
    (high : ∀ t ∈ Icc l u, 0 < charge p q i (γ t))
    (test : ∀ t ∈ Icc l u, Motion g j k (strength p q i γ) t)
    (pos : ∀ t ∈ Icc l u, 0 < k t) (ha : 0 < a) :
    (γ '' Icc l u ∩ maximaAt p q i v b a U).encard ≤ 2 :=
  depth_two unit h.level ho ha (fun _ => split h sub inside high test pos)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeQuasi
