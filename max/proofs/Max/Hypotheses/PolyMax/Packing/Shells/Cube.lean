import Max.Hypotheses.PolyMax.Packing.Shells.Harnack

/-! # Boundary maxima on cubes

Choose a maximizer with largest first coordinate. At an interior point
the Harnack comparison propagates a zero deficit to a small ball, which
would let us increase that coordinate.
-/

namespace Max.Hypotheses.PolyMax.Packing.Shells

open Electrostatics Incidence Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x y : Space} {s t w : ℝ}

def cube (x : Space) (s : ℝ) : Set Space := {y | ∀ i, |y i - x i| ≤ s}

theorem center (x : Space) (hs : 0 ≤ s) : x ∈ cube x s := by
  intro i
  simpa

theorem mono (le : s ≤ t) : cube x s ⊆ cube x t :=
  fun _ hy i => (hy i).trans le

theorem in_cube (d : dist x y ≤ s) : y ∈ cube x s := by
  rw [dist_comm] at d
  intro i
  exact (Real.dist_eq _ _).symm.trans_le ((PiLp.dist_apply_le y x i).trans d)

theorem enlarge (hy : y ∈ cube x s) {z : Space} (d : dist y z ≤ w) : z ∈ cube x (s+w) :=
  fun i => (abs_sub_le (z i) (y i) (x i)).trans ((add_le_add (in_cube d i) (hy i)).trans_eq
    (add_comm _ _))

theorem cube_radius (hy : y ∈ cube x s) : dist x y ≤ 2*s := by
  have hs := (abs_nonneg _).trans (hy 0)
  rw [dist_comm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*s),
    EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin 3, s^2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hy i) _
    _ ≤ _ := by simp; nlinarith [sq_nonneg s]

private theorem compact_cube (x : Space) (s : ℝ) : IsCompact (cube x s) := by
  refine (isCompact_closedBall x (2*s)).of_isClosed_subset ?_ (fun _ hy =>
    mem_closedBall.mpr (by rw [dist_comm]; exact cube_radius hy))
  rw [show cube x s = ⋂ i, {y : Space | |y i - x i| ≤ s} by ext; simp [cube]]
  exact isClosed_iInter fun i => isClosed_le
    (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).sub continuous_const).abs)
    continuous_const

theorem cube_away (far : ∀ i, 2*s < dist x (p i)) (hy : y ∈ cube x s) :
    ∀ i, y ≠ p i := Energy.Mean.away_of_dist far (cube_radius hy)

def peak (p : Fin n → Space) (q : Fin n → ℝ) (v x : Space) (s : ℝ) :=
  sSup (component p q v '' cube x s)

theorem maximum (q : Fin n → ℝ) (v : Space) (hs : 0 < s)
    (far : ∀ i, 2*s < dist x (p i)) :
    (∀ y ∈ cube x s, component p q v y ≤ peak p q v x s) ∧
      ∃ y, Boundary x s y ∧ component p q v y = peak p q v x s := by
  have comp := compact_cube x s
  have cont : ContinuousOn (component p q v) (cube x s) := fun y hy =>
    ((analyticAt_field (cube_away far hy) q).continuousAt.inner continuousAt_const).continuousWithinAt
  obtain ⟨a, ha, high⟩ := comp.exists_isMaxOn ⟨x, center x hs.le⟩ cont
  have value : peak p q v x s = component p q v a := by
    refine le_antisymm (csSup_le ⟨_, a, ha, rfl⟩ ?_)
      (le_csSup (comp.image_of_continuousOn cont).bddAbove ⟨a, ha, rfl⟩)
    rintro _ ⟨b, hb, rfl⟩
    exact high hb
  rw [value]
  refine ⟨fun _ hy => high hy, ?_⟩
  let S := {y ∈ cube x s | component p q v a ≤ component p q v y}
  have closed : IsClosed S := comp.isClosed.isClosed_le continuousOn_const cont
  have compact := comp.of_isClosed_subset closed (show S ⊆ cube x s from fun _ h => h.1)
  obtain ⟨y, hy, right⟩ := compact.exists_isMaxOn ⟨a, ha, le_rfl⟩
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).continuousOn
  have eq := le_antisymm (high hy.1) hy.2
  refine ⟨y, ⟨hy.1, ?_⟩, eq⟩
  by_contra interior
  obtain ⟨j, _, best⟩ := Finset.univ.exists_max_image (fun i => |y i - x i|) Finset.univ_nonempty
  let δ := s - |y j - x j|
  have hp : 0 < δ := sub_pos.mpr (lt_of_le_of_ne (hy.1 j) (fun e => interior ⟨j, e⟩))
  have small (z) (hz : dist y z ≤ δ) : z ∈ cube x s := by
    have init : y ∈ cube x |y j - x j| := fun i => best i (Finset.mem_univ i)
    simpa [δ] using enlarge init hz
  have clear (i) : δ < dist y (p i) := lt_of_not_ge fun h => cube_away far (small _ h) i rfl
  let z : Space := y + EuclideanSpace.single 0 (δ/2)
  have d : dist y z = δ/2 := by
    rw [dist_comm, dist_eq_norm]
    simp [z, EuclideanSpace.single, Real.norm_of_nonneg hp.le]
  have cmp := harnack hp clear (M := component p q v a) (v := v) (q := q)
    (fun b hb => high (small b hb)) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (show dist y z ≤ (1-1/2)*δ by linarith)
  have hz : z ∈ S := ⟨small z (by linarith), by rw [eq] at cmp; linarith⟩
  have endpt : z 0 ≤ y 0 := right hz
  simp [z] at endpt
  linarith

theorem peak_mono (q : Fin n → ℝ) (v : Space) (hs : 0 < s)
    (ht : s ≤ t) (far : ∀ i, 2*t < dist x (p i)) :
    peak p q v x s ≤ peak p q v x t := by
  obtain ⟨y, h, e⟩ := (maximum q v hs (fun i => by linarith [far i])).2
  rw [← e]
  exact (maximum q v (hs.trans_le ht) far).1 y (mono ht h.1)

end
end Max.Hypotheses.PolyMax.Packing.Shells
