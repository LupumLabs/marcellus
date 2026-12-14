import Navier.HangingFaceFluxSource.RT0Mesh.Link
import Navier.HangingFaceFlux.Quadtree.Charts

/-! Certified meshes from their side claims. A certified input's cells tile the unit square
without repetition, are 2:1 balanced across edges, and its claims are their side adjacency.

The proof covers every finest-grid point: across each side the claimed cells cover the strip
beyond it, or the side lies on the boundary, so the points covered by some leaf are closed under
unit steps and include the corner of the first leaf. The leaf areas sum to the number of points,
so each point lies in exactly one leaf. Uniqueness of the covering leaf then makes the claimed
cells exactly the cells meeting each side. -/

open Aeneas Aeneas.Std Result WP

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Navier.HangingFaceFluxSource.RT0Mesh

open NavierRt0RepairSource
open Navier.HangingFaceFlux.Quadtree (Tiles Balanced Contains tiles_nodup x0_add_w_le y0_add_w_le
  tiles_unique)
open Navier.HangingFaceFlux.Quadtree.Cell (x0 y0 w child across SideAdj Adj)

/-! ## One-dimensional blocks -/

theorem perp_child {j v y : ℕ} (h1 : j * (2 * v) ≤ y) (h2 : y < j * (2 * v) + 2 * v) :
    ∃ b : Fin 2, (2 * j + b) * v ≤ y ∧ y < (2 * j + b) * v + v := by
  have e0 : (2 * j + ((0 : Fin 2) : ℕ)) * v = 2 * (j * v) := by simp; ring
  have e1 : (2 * j + ((1 : Fin 2) : ℕ)) * v = 2 * (j * v) + v := by simp; ring
  have e2 : j * (2 * v) = 2 * (j * v) := by ring
  rw [e2] at h1 h2
  by_cases hb : y < 2 * (j * v) + v
  · exact ⟨0, by rw [e0]; omega, by rw [e0]; omega⟩
  · exact ⟨1, by rw [e1]; omega, by rw [e1]; omega⟩

/-- Widths of the cells a claim names, relative to the leaf's width `W`. -/
theorem width_same {D : ℕ} {K B : QCell} (hl : B.l = K.l) : B.w D = K.w D := by
  simp only [w, hl]

theorem width_parent {D : ℕ} {K : QCell} {B : QCell} (hl : B.l = K.l) (h0 : 0 < B.l)
    (hD : K.l ≤ D) : (⟨B.l - 1, B.i / 2, B.j / 2⟩ : QCell).w D = 2 * K.w D := by
  simp only [w]
  rw [show D - (B.l - 1) = D - K.l + 1 by omega, pow_succ]; ring

theorem width_child {D : ℕ} {K B : QCell} (hl : B.l = K.l) (a b : Fin 2) :
    (B.child a b).w D = 2 ^ (D - (K.l + 1)) := by
  simp only [w, child, hl]

/-! ## The strip across each side -/

/-- The east side of a leaf: an exterior claim lies on the boundary; otherwise the claimed cells
cover the column just east of the side along its length, and each meets it. -/
theorem east_strip {input : Input} (hc : Certified input) {k : ℕ} (hk : k < input.len.val)
    {K : QCell} (hK : cellOf (leafAt input k).cell = K) :
    (claimOf (leafAt input k).sides .East = .Exterior →
        K.x0 input.depth.val + K.w input.depth.val = 2 ^ input.depth.val) ∧
      (∀ y, K.y0 input.depth.val ≤ y → y < K.y0 input.depth.val + K.w input.depth.val →
        K.x0 input.depth.val + K.w input.depth.val < 2 ^ input.depth.val →
        ∃ M ∈ claimedCells input k .East,
          Contains input.depth.val M (K.x0 input.depth.val + K.w input.depth.val) y) ∧
      ∀ M ∈ claimedCells input k .East, ∃ y, K.y0 input.depth.val ≤ y ∧
        y < K.y0 input.depth.val + K.w input.depth.val ∧
        Contains input.depth.val M (K.x0 input.depth.val + K.w input.depth.val) y := by
  have hr := hc.range k hk
  rw [hK] at hr
  have hv := hc.claims k hk .East
  unfold SideValid at hv
  rw [hK] at hv
  generalize hD : input.depth.val = D at hr ⊢
  obtain ⟨hKD, hKi, hKj⟩ := hr
  have hW := K.w_pos D
  unfold claimedCells
  revert hv
  generalize claimOf (leafAt input k).sides .East = c
  intro hv
  rcases c with _ | m | m | ⟨f, g⟩ <;> simp only [ClaimHolds, LeafHas] at hv
  · -- Exterior
    have hi : K.i + 1 = 2 ^ K.l := by
      simp only [across, toSide] at hv
      split_ifs at hv with h1
      omega
    have hx : K.x0 D + K.w D = 2 ^ D := by
      unfold x0 w
      calc K.i * 2 ^ (D - K.l) + 2 ^ (D - K.l) = (K.i + 1) * 2 ^ (D - K.l) := by ring
        _ = 2 ^ K.l * 2 ^ (D - K.l) := by rw [hi]
        _ = 2 ^ D := by rw [← pow_add]; congr 1; omega
    exact ⟨fun _ => hx, fun y _ _ hlt => absurd hx (by omega), fun M hM => by simp at hM⟩
  · -- Equal
    obtain ⟨B, hB, -, hcm⟩ := hv
    have hs := Navier.HangingFaceFlux.Quadtree.Cell.across_spec hB
    simp only [toSide] at hs
    obtain ⟨hl, -, -, -, -, hi, hj⟩ := hs
    have hw := width_same (D := D) hl
    have e : (K.i + 1) * K.w D = K.i * K.w D + K.w D := by ring
    have hc' : ∀ y, K.y0 D ≤ y → y < K.y0 D + K.w D → Contains D B (K.x0 D + K.w D) y := by
      intro y h1 h2
      simp only [Contains, x0, y0, hw, hi, hj] at h1 h2 ⊢
      exact ⟨by omega, by omega, h1, h2⟩
    refine ⟨(fun h => nomatch h), fun y h1 h2 _ => ⟨_, by simp [hcm], hcm ▸ hc' y h1 h2⟩,
      fun M hM => ?_⟩
    simp only [List.mem_singleton] at hM
    exact ⟨K.y0 D, le_refl _, by omega, hM ▸ hcm ▸ hc' _ (le_refl _) (by omega)⟩
  · -- Coarser
    obtain ⟨B, hB, h0, -, hcm⟩ := hv
    have hs := Navier.HangingFaceFlux.Quadtree.Cell.across_spec hB
    simp only [toSide] at hs
    obtain ⟨hl, -, -, -, -, hi, hj⟩ := hs
    have hw := width_parent (D := D) hl h0 hKD
    have bi := half_block B.i (K.w D)
    have bj := half_block B.j (K.w D)
    rw [hi] at bi
    rw [hj] at bj
    have e : (K.i + 1) * K.w D = K.i * K.w D + K.w D := by ring
    have hc' : ∀ y, K.y0 D ≤ y → y < K.y0 D + K.w D →
        Contains D ⟨B.l - 1, B.i / 2, B.j / 2⟩ (K.x0 D + K.w D) y := by
      intro y h1 h2
      simp only [Contains, x0, y0] at h1 h2 ⊢
      rw [hw, hi, hj]
      exact ⟨by omega, by omega, by omega, by omega⟩
    refine ⟨(fun h => nomatch h), fun y h1 h2 _ => ⟨_, by simp [hcm], hcm ▸ hc' y h1 h2⟩,
      fun M hM => ?_⟩
    simp only [List.mem_singleton] at hM
    exact ⟨K.y0 D, le_refl _, by omega, hM ▸ hcm ▸ hc' _ (le_refl _) (by omega)⟩
  · -- Finer
    obtain ⟨B, hB, ⟨hf, hcf⟩, ⟨hg, hcg⟩⟩ := hv
    have hs := Navier.HangingFaceFlux.Quadtree.Cell.across_spec hB
    simp only [toSide] at hs
    obtain ⟨hl, -, -, -, -, hi, hj⟩ := hs
    have hfD : K.l + 1 ≤ D := by
      have := (hc.range _ hf).1
      rw [hcf, hD] at this
      simpa [child, hl] using this
    have hK2 : K.w D = 2 * 2 ^ (D - (K.l + 1)) := width_succ hfD
    generalize hv : 2 ^ (D - (K.l + 1)) = v at hK2
    have hv0 : 0 < v := hv ▸ Nat.two_pow_pos _
    have hc' : ∀ (b : Fin 2) y, (2 * K.j + b) * v ≤ y → y < (2 * K.j + b) * v + v →
        Contains D (B.child 0 b) (K.x0 D + K.w D) y := by
      intro b y h1 h2
      simp only [Contains, x0, y0, width_child (D := D) hl]
      rw [hv]
      simp only [child, Fin.val_zero, add_zero, hi, hj]
      have e : 2 * (K.i + 1) * v = K.i * K.w D + K.w D := by rw [hK2]; ring
      exact ⟨by omega, by omega, h1, h2⟩
    have hfc : cellOf (leafAt input f.val).cell = B.child 0 0 := hcf
    have hgc : cellOf (leafAt input g.val).cell = B.child 0 1 := hcg
    have e2 : K.y0 D = K.j * (2 * v) := by simp only [y0, hK2]
    refine ⟨(fun h => nomatch h), fun y h1 h2 _ => ?_, fun M hM => ?_⟩
    · obtain ⟨b, hb1, hb2⟩ := perp_child (j := K.j) (v := v) (y := y) (by omega) (by omega)
      rcases Navier.HangingFaceFlux.Quadtree.Cell.fin_two_val b with hb | hb
      · obtain rfl : b = 0 := Fin.ext hb
        exact ⟨_, by simp [hfc], hfc ▸ hc' 0 y hb1 hb2⟩
      · obtain rfl : b = 1 := Fin.ext hb
        exact ⟨_, by simp [hgc], hgc ▸ hc' 1 y hb1 hb2⟩
    · have e3 : (2 * K.j + ((0 : Fin 2) : ℕ)) * v = K.j * (2 * v) := by simp; ring
      have e4 : (2 * K.j + ((1 : Fin 2) : ℕ)) * v = K.j * (2 * v) + v := by simp; ring
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl
      · exact ⟨K.y0 D, le_refl _, by omega, hfc ▸ hc' 0 _ (by omega) (by omega)⟩
      · exact ⟨K.y0 D + v, by omega, by omega, hgc ▸ hc' 1 _ (by omega) (by omega)⟩

/-- The west side of a leaf, as `east_strip` with the column just west of the side. -/
theorem west_strip {input : Input} (hc : Certified input) {k : ℕ} (hk : k < input.len.val)
    {K : QCell} (hK : cellOf (leafAt input k).cell = K) :
    (claimOf (leafAt input k).sides .West = .Exterior → K.x0 input.depth.val = 0) ∧
      (∀ y, K.y0 input.depth.val ≤ y → y < K.y0 input.depth.val + K.w input.depth.val →
        0 < K.x0 input.depth.val →
        ∃ M ∈ claimedCells input k .West, Contains input.depth.val M (K.x0 input.depth.val - 1) y) ∧
      ∀ M ∈ claimedCells input k .West, 0 < K.x0 input.depth.val ∧ ∃ y, K.y0 input.depth.val ≤ y ∧
        y < K.y0 input.depth.val + K.w input.depth.val ∧
        Contains input.depth.val M (K.x0 input.depth.val - 1) y := by
  have hr := hc.range k hk
  rw [hK] at hr
  have hv := hc.claims k hk .West
  unfold SideValid at hv
  rw [hK] at hv
  generalize hD : input.depth.val = D at hr ⊢
  obtain ⟨hKD, hKi, hKj⟩ := hr
  have hW := K.w_pos D
  unfold claimedCells
  revert hv
  generalize claimOf (leafAt input k).sides .West = c
  intro hv
  rcases c with _ | m | m | ⟨f, g⟩ <;> simp only [ClaimHolds, LeafHas] at hv
  · -- Exterior
    have hi : K.i = 0 := by
      simp only [across, toSide] at hv
      split_ifs at hv with h1
      omega
    have hx : K.x0 D = 0 := by simp [x0, hi]
    exact ⟨fun _ => hx, fun y _ _ hlt => absurd hx (by omega), fun M hM => by simp at hM⟩
  · -- Equal
    obtain ⟨B, hB, -, hcm⟩ := hv
    have hs := Navier.HangingFaceFlux.Quadtree.Cell.across_spec hB
    simp only [toSide] at hs
    obtain ⟨hl, -, -, -, -, hi, hj⟩ := hs
    have hpos : 0 < K.x0 D := by simp only [x0]; rw [← hi]; exact Nat.mul_pos (by omega) hW
    have hw := width_same (D := D) hl
    have e : K.i * K.w D = B.i * K.w D + K.w D := by rw [← hi]; ring
    have hc' : ∀ y, K.y0 D ≤ y → y < K.y0 D + K.w D → Contains D B (K.x0 D - 1) y := by
      intro y h1 h2
      simp only [Contains, x0, y0, hw, hj] at h1 h2 ⊢
      exact ⟨by omega, by omega, h1, h2⟩
    refine ⟨(fun h => nomatch h), fun y h1 h2 _ => ⟨_, by simp [hcm], hcm ▸ hc' y h1 h2⟩,
      fun M hM => ?_⟩
    simp only [List.mem_singleton] at hM
    exact ⟨hpos, K.y0 D, le_refl _, by omega, hM ▸ hcm ▸ hc' _ (le_refl _) (by omega)⟩
  · -- Coarser
    obtain ⟨B, hB, h0, -, hcm⟩ := hv
    have hs := Navier.HangingFaceFlux.Quadtree.Cell.across_spec hB
    simp only [toSide] at hs
    obtain ⟨hl, -, -, -, -, hi, hj⟩ := hs
    have hpos : 0 < K.x0 D := by simp only [x0]; rw [← hi]; exact Nat.mul_pos (by omega) hW
    have hw := width_parent (D := D) hl h0 hKD
    have bi := half_block B.i (K.w D)
    have bj := half_block B.j (K.w D)
    rw [hj] at bj
    have e : K.i * K.w D = B.i * K.w D + K.w D := by rw [← hi]; ring
    have hc' : ∀ y, K.y0 D ≤ y → y < K.y0 D + K.w D →
        Contains D ⟨B.l - 1, B.i / 2, B.j / 2⟩ (K.x0 D - 1) y := by
      intro y h1 h2
      simp only [Contains, x0, y0] at h1 h2 ⊢
      rw [hw, hj]
      exact ⟨by omega, by omega, by omega, by omega⟩
    refine ⟨(fun h => nomatch h), fun y h1 h2 _ => ⟨_, by simp [hcm], hcm ▸ hc' y h1 h2⟩,
      fun M hM => ?_⟩
    simp only [List.mem_singleton] at hM
    exact ⟨hpos, K.y0 D, le_refl _, by omega, hM ▸ hcm ▸ hc' _ (le_refl _) (by omega)⟩
  · -- Finer
    obtain ⟨B, hB, ⟨hf, hcf⟩, ⟨hg, hcg⟩⟩ := hv
    have hs := Navier.HangingFaceFlux.Quadtree.Cell.across_spec hB
    simp only [toSide] at hs
    obtain ⟨hl, -, -, -, -, hi, hj⟩ := hs
    have hpos : 0 < K.x0 D := by simp only [x0]; rw [← hi]; exact Nat.mul_pos (by omega) hW
    have hfD : K.l + 1 ≤ D := by
      have := (hc.range _ hf).1
      rw [hcf, hD] at this
      simpa [child, hl] using this
    have hK2 : K.w D = 2 * 2 ^ (D - (K.l + 1)) := width_succ hfD
    generalize hv : 2 ^ (D - (K.l + 1)) = v at hK2
    have hv0 : 0 < v := hv ▸ Nat.two_pow_pos _
    have hc' : ∀ (b : Fin 2) y, (2 * K.j + b) * v ≤ y → y < (2 * K.j + b) * v + v →
        Contains D (B.child 1 b) (K.x0 D - 1) y := by
      intro b y h1 h2
      simp only [Contains, x0, y0, width_child (D := D) hl]
      rw [hv]
      simp only [child, Fin.val_one, hj]
      have e : (2 * B.i + 1) * v + v = K.i * K.w D := by rw [← hi, hK2]; ring
      exact ⟨by omega, by omega, h1, h2⟩
    have hfc : cellOf (leafAt input f.val).cell = B.child 1 0 := hcf
    have hgc : cellOf (leafAt input g.val).cell = B.child 1 1 := hcg
    have e2 : K.y0 D = K.j * (2 * v) := by simp only [y0, hK2]
    refine ⟨(fun h => nomatch h), fun y h1 h2 _ => ?_, fun M hM => ?_⟩
    · obtain ⟨b, hb1, hb2⟩ := perp_child (j := K.j) (v := v) (y := y) (by omega) (by omega)
      rcases Navier.HangingFaceFlux.Quadtree.Cell.fin_two_val b with hb | hb
      · obtain rfl : b = 0 := Fin.ext hb
        exact ⟨_, by simp [hfc], hfc ▸ hc' 0 y hb1 hb2⟩
      · obtain rfl : b = 1 := Fin.ext hb
        exact ⟨_, by simp [hgc], hgc ▸ hc' 1 y hb1 hb2⟩
    · have e3 : (2 * K.j + ((0 : Fin 2) : ℕ)) * v = K.j * (2 * v) := by simp; ring
      have e4 : (2 * K.j + ((1 : Fin 2) : ℕ)) * v = K.j * (2 * v) + v := by simp; ring
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl
      · exact ⟨hpos, K.y0 D, le_refl _, by omega, hfc ▸ hc' 0 _ (by omega) (by omega)⟩
      · exact ⟨hpos, K.y0 D + v, by omega, by omega, hgc ▸ hc' 1 _ (by omega) (by omega)⟩

/-- The north side of a leaf, as `east_strip` with the row just north of the side. -/
theorem north_strip {input : Input} (hc : Certified input) {k : ℕ} (hk : k < input.len.val)
    {K : QCell} (hK : cellOf (leafAt input k).cell = K) :
    (claimOf (leafAt input k).sides .North = .Exterior →
        K.y0 input.depth.val + K.w input.depth.val = 2 ^ input.depth.val) ∧
      (∀ x, K.x0 input.depth.val ≤ x → x < K.x0 input.depth.val + K.w input.depth.val →
        K.y0 input.depth.val + K.w input.depth.val < 2 ^ input.depth.val →
        ∃ M ∈ claimedCells input k .North,
          Contains input.depth.val M x (K.y0 input.depth.val + K.w input.depth.val)) ∧
      ∀ M ∈ claimedCells input k .North, ∃ x, K.x0 input.depth.val ≤ x ∧
        x < K.x0 input.depth.val + K.w input.depth.val ∧
        Contains input.depth.val M x (K.y0 input.depth.val + K.w input.depth.val) := by
  have hr := hc.range k hk
  rw [hK] at hr
  have hv := hc.claims k hk .North
  unfold SideValid at hv
  rw [hK] at hv
  generalize hD : input.depth.val = D at hr ⊢
  obtain ⟨hKD, hKi, hKj⟩ := hr
  have hW := K.w_pos D
  unfold claimedCells
  revert hv
  generalize claimOf (leafAt input k).sides .North = c
  intro hv
  rcases c with _ | m | m | ⟨f, g⟩ <;> simp only [ClaimHolds, LeafHas] at hv
  · -- Exterior
    have hj : K.j + 1 = 2 ^ K.l := by
      simp only [across, toSide] at hv
      split_ifs at hv with h1
      omega
    have hy : K.y0 D + K.w D = 2 ^ D := by
      unfold y0 w
      calc K.j * 2 ^ (D - K.l) + 2 ^ (D - K.l) = (K.j + 1) * 2 ^ (D - K.l) := by ring
        _ = 2 ^ K.l * 2 ^ (D - K.l) := by rw [hj]
        _ = 2 ^ D := by rw [← pow_add]; congr 1; omega
    exact ⟨fun _ => hy, fun x _ _ hlt => absurd hy (by omega), fun M hM => by simp at hM⟩
  · -- Equal
    obtain ⟨B, hB, -, hcm⟩ := hv
    have hs := Navier.HangingFaceFlux.Quadtree.Cell.across_spec hB
    simp only [toSide] at hs
    obtain ⟨hl, -, -, -, -, hi, hj⟩ := hs
    have hw := width_same (D := D) hl
    have e : (K.j + 1) * K.w D = K.j * K.w D + K.w D := by ring
    have hc' : ∀ x, K.x0 D ≤ x → x < K.x0 D + K.w D → Contains D B x (K.y0 D + K.w D) := by
      intro x h1 h2
      simp only [Contains, x0, y0, hw, hi, hj] at h1 h2 ⊢
      exact ⟨h1, h2, by omega, by omega⟩
    refine ⟨(fun h => nomatch h), fun x h1 h2 _ => ⟨_, by simp [hcm], hcm ▸ hc' x h1 h2⟩,
      fun M hM => ?_⟩
    simp only [List.mem_singleton] at hM
    exact ⟨K.x0 D, le_refl _, by omega, hM ▸ hcm ▸ hc' _ (le_refl _) (by omega)⟩
  · -- Coarser
    obtain ⟨B, hB, h0, -, hcm⟩ := hv
    have hs := Navier.HangingFaceFlux.Quadtree.Cell.across_spec hB
    simp only [toSide] at hs
    obtain ⟨hl, -, -, -, -, hi, hj⟩ := hs
    have hw := width_parent (D := D) hl h0 hKD
    have bi := half_block B.i (K.w D)
    have bj := half_block B.j (K.w D)
    rw [hi] at bi
    rw [hj] at bj
    have e : (K.j + 1) * K.w D = K.j * K.w D + K.w D := by ring
    have hc' : ∀ x, K.x0 D ≤ x → x < K.x0 D + K.w D →
        Contains D ⟨B.l - 1, B.i / 2, B.j / 2⟩ x (K.y0 D + K.w D) := by
      intro x h1 h2
      simp only [Contains, x0, y0] at h1 h2 ⊢
      rw [hw, hi, hj]
      exact ⟨by omega, by omega, by omega, by omega⟩
    refine ⟨(fun h => nomatch h), fun x h1 h2 _ => ⟨_, by simp [hcm], hcm ▸ hc' x h1 h2⟩,
      fun M hM => ?_⟩
    simp only [List.mem_singleton] at hM
    exact ⟨K.x0 D, le_refl _, by omega, hM ▸ hcm ▸ hc' _ (le_refl _) (by omega)⟩
  · -- Finer
    obtain ⟨B, hB, ⟨hf, hcf⟩, ⟨hg, hcg⟩⟩ := hv
    have hs := Navier.HangingFaceFlux.Quadtree.Cell.across_spec hB
    simp only [toSide] at hs
    obtain ⟨hl, -, -, -, -, hi, hj⟩ := hs
    have hfD : K.l + 1 ≤ D := by
      have := (hc.range _ hf).1
      rw [hcf, hD] at this
      simpa [child, hl] using this
    have hK2 : K.w D = 2 * 2 ^ (D - (K.l + 1)) := width_succ hfD
    generalize hv : 2 ^ (D - (K.l + 1)) = v at hK2
    have hv0 : 0 < v := hv ▸ Nat.two_pow_pos _
    have hc' : ∀ (a : Fin 2) x, (2 * K.i + a) * v ≤ x → x < (2 * K.i + a) * v + v →
        Contains D (B.child a 0) x (K.y0 D + K.w D) := by
      intro a x h1 h2
      simp only [Contains, x0, y0, width_child (D := D) hl]
      rw [hv]
      simp only [child, Fin.val_zero, add_zero, hi, hj]
      have e : 2 * (K.j + 1) * v = K.j * K.w D + K.w D := by rw [hK2]; ring
      exact ⟨h1, h2, by omega, by omega⟩
    have hfc : cellOf (leafAt input f.val).cell = B.child 0 0 := hcf
    have hgc : cellOf (leafAt input g.val).cell = B.child 1 0 := hcg
    have e2 : K.x0 D = K.i * (2 * v) := by simp only [x0, hK2]
    refine ⟨(fun h => nomatch h), fun x h1 h2 _ => ?_, fun M hM => ?_⟩
    · obtain ⟨a, ha1, ha2⟩ := perp_child (j := K.i) (v := v) (y := x) (by omega) (by omega)
      rcases Navier.HangingFaceFlux.Quadtree.Cell.fin_two_val a with ha | ha
      · obtain rfl : a = 0 := Fin.ext ha
        exact ⟨_, by simp [hfc], hfc ▸ hc' 0 x ha1 ha2⟩
      · obtain rfl : a = 1 := Fin.ext ha
        exact ⟨_, by simp [hgc], hgc ▸ hc' 1 x ha1 ha2⟩
    · have e3 : (2 * K.i + ((0 : Fin 2) : ℕ)) * v = K.i * (2 * v) := by simp; ring
      have e4 : (2 * K.i + ((1 : Fin 2) : ℕ)) * v = K.i * (2 * v) + v := by simp; ring
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl
      · exact ⟨K.x0 D, le_refl _, by omega, hfc ▸ hc' 0 _ (by omega) (by omega)⟩
      · exact ⟨K.x0 D + v, by omega, by omega, hgc ▸ hc' 1 _ (by omega) (by omega)⟩

/-- The south side of a leaf, as `east_strip` with the row just south of the side. -/
theorem south_strip {input : Input} (hc : Certified input) {k : ℕ} (hk : k < input.len.val)
    {K : QCell} (hK : cellOf (leafAt input k).cell = K) :
    (claimOf (leafAt input k).sides .South = .Exterior → K.y0 input.depth.val = 0) ∧
      (∀ x, K.x0 input.depth.val ≤ x → x < K.x0 input.depth.val + K.w input.depth.val →
        0 < K.y0 input.depth.val →
        ∃ M ∈ claimedCells input k .South, Contains input.depth.val M x (K.y0 input.depth.val - 1)) ∧
      ∀ M ∈ claimedCells input k .South, 0 < K.y0 input.depth.val ∧ ∃ x, K.x0 input.depth.val ≤ x ∧
        x < K.x0 input.depth.val + K.w input.depth.val ∧
        Contains input.depth.val M x (K.y0 input.depth.val - 1) := by
  have hr := hc.range k hk
  rw [hK] at hr
  have hv := hc.claims k hk .South
  unfold SideValid at hv
  rw [hK] at hv
  generalize hD : input.depth.val = D at hr ⊢
  obtain ⟨hKD, hKi, hKj⟩ := hr
  have hW := K.w_pos D
  unfold claimedCells
  revert hv
  generalize claimOf (leafAt input k).sides .South = c
  intro hv
  rcases c with _ | m | m | ⟨f, g⟩ <;> simp only [ClaimHolds, LeafHas] at hv
  · -- Exterior
    have hj : K.j = 0 := by
      simp only [across, toSide] at hv
      split_ifs at hv with h1
      omega
    have hy : K.y0 D = 0 := by simp [y0, hj]
    exact ⟨fun _ => hy, fun x _ _ hlt => absurd hy (by omega), fun M hM => by simp at hM⟩
  · -- Equal
    obtain ⟨B, hB, -, hcm⟩ := hv
    have hs := Navier.HangingFaceFlux.Quadtree.Cell.across_spec hB
    simp only [toSide] at hs
    obtain ⟨hl, -, -, -, -, hi, hj⟩ := hs
    have hpos : 0 < K.y0 D := by simp only [y0]; rw [← hj]; exact Nat.mul_pos (by omega) hW
    have hw := width_same (D := D) hl
    have e : K.j * K.w D = B.j * K.w D + K.w D := by rw [← hj]; ring
    have hc' : ∀ x, K.x0 D ≤ x → x < K.x0 D + K.w D → Contains D B x (K.y0 D - 1) := by
      intro x h1 h2
      simp only [Contains, x0, y0, hw, hi] at h1 h2 ⊢
      exact ⟨h1, h2, by omega, by omega⟩
    refine ⟨(fun h => nomatch h), fun x h1 h2 _ => ⟨_, by simp [hcm], hcm ▸ hc' x h1 h2⟩,
      fun M hM => ?_⟩
    simp only [List.mem_singleton] at hM
    exact ⟨hpos, K.x0 D, le_refl _, by omega, hM ▸ hcm ▸ hc' _ (le_refl _) (by omega)⟩
  · -- Coarser
    obtain ⟨B, hB, h0, -, hcm⟩ := hv
    have hs := Navier.HangingFaceFlux.Quadtree.Cell.across_spec hB
    simp only [toSide] at hs
    obtain ⟨hl, -, -, -, -, hi, hj⟩ := hs
    have hpos : 0 < K.y0 D := by simp only [y0]; rw [← hj]; exact Nat.mul_pos (by omega) hW
    have hw := width_parent (D := D) hl h0 hKD
    have bi := half_block B.i (K.w D)
    have bj := half_block B.j (K.w D)
    rw [hi] at bi
    have e : K.j * K.w D = B.j * K.w D + K.w D := by rw [← hj]; ring
    have hc' : ∀ x, K.x0 D ≤ x → x < K.x0 D + K.w D →
        Contains D ⟨B.l - 1, B.i / 2, B.j / 2⟩ x (K.y0 D - 1) := by
      intro x h1 h2
      simp only [Contains, x0, y0] at h1 h2 ⊢
      rw [hw, hi]
      exact ⟨by omega, by omega, by omega, by omega⟩
    refine ⟨(fun h => nomatch h), fun x h1 h2 _ => ⟨_, by simp [hcm], hcm ▸ hc' x h1 h2⟩,
      fun M hM => ?_⟩
    simp only [List.mem_singleton] at hM
    exact ⟨hpos, K.x0 D, le_refl _, by omega, hM ▸ hcm ▸ hc' _ (le_refl _) (by omega)⟩
  · -- Finer
    obtain ⟨B, hB, ⟨hf, hcf⟩, ⟨hg, hcg⟩⟩ := hv
    have hs := Navier.HangingFaceFlux.Quadtree.Cell.across_spec hB
    simp only [toSide] at hs
    obtain ⟨hl, -, -, -, -, hi, hj⟩ := hs
    have hpos : 0 < K.y0 D := by simp only [y0]; rw [← hj]; exact Nat.mul_pos (by omega) hW
    have hfD : K.l + 1 ≤ D := by
      have := (hc.range _ hf).1
      rw [hcf, hD] at this
      simpa [child, hl] using this
    have hK2 : K.w D = 2 * 2 ^ (D - (K.l + 1)) := width_succ hfD
    generalize hv : 2 ^ (D - (K.l + 1)) = v at hK2
    have hv0 : 0 < v := hv ▸ Nat.two_pow_pos _
    have hc' : ∀ (a : Fin 2) x, (2 * K.i + a) * v ≤ x → x < (2 * K.i + a) * v + v →
        Contains D (B.child a 1) x (K.y0 D - 1) := by
      intro a x h1 h2
      simp only [Contains, x0, y0, width_child (D := D) hl]
      rw [hv]
      simp only [child, Fin.val_one, hi]
      have e : (2 * B.j + 1) * v + v = K.j * K.w D := by rw [← hj, hK2]; ring
      exact ⟨h1, h2, by omega, by omega⟩
    have hfc : cellOf (leafAt input f.val).cell = B.child 0 1 := hcf
    have hgc : cellOf (leafAt input g.val).cell = B.child 1 1 := hcg
    have e2 : K.x0 D = K.i * (2 * v) := by simp only [x0, hK2]
    refine ⟨(fun h => nomatch h), fun x h1 h2 _ => ?_, fun M hM => ?_⟩
    · obtain ⟨a, ha1, ha2⟩ := perp_child (j := K.i) (v := v) (y := x) (by omega) (by omega)
      rcases Navier.HangingFaceFlux.Quadtree.Cell.fin_two_val a with ha | ha
      · obtain rfl : a = 0 := Fin.ext ha
        exact ⟨_, by simp [hfc], hfc ▸ hc' 0 x ha1 ha2⟩
      · obtain rfl : a = 1 := Fin.ext ha
        exact ⟨_, by simp [hgc], hgc ▸ hc' 1 x ha1 ha2⟩
    · have e3 : (2 * K.i + ((0 : Fin 2) : ℕ)) * v = K.i * (2 * v) := by simp; ring
      have e4 : (2 * K.i + ((1 : Fin 2) : ℕ)) * v = K.i * (2 * v) + v := by simp; ring
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl
      · exact ⟨hpos, K.x0 D, le_refl _, by omega, hfc ▸ hc' 0 _ (by omega) (by omega)⟩
      · exact ⟨hpos, K.x0 D + v, by omega, by omega, hgc ▸ hc' 1 _ (by omega) (by omega)⟩

/-! ## Coverage -/

/-- Some leaf below the length contains the finest-grid point. -/
def Covered (input : Input) (x y : ℕ) : Prop :=
  ∃ M ∈ cells input, Contains input.depth.val M x y

theorem claimed_mem {input : Input} (hc : Certified input) {k : ℕ} (hk : k < input.len.val)
    {s : Side} {M : QCell} (hM : M ∈ claimedCells input k s) : M ∈ cells input := by
  rcases claimed_cases (hc.claims k hk s) hM with ⟨m, -, hm, rfl, -⟩ | ⟨m, -, hm, rfl, -⟩ |
      ⟨f, g, -, -, ⟨hf, rfl⟩ | ⟨hg, rfl⟩⟩ <;> exact cell_mem (by assumption)

theorem covered_east {input : Input} (hc : Certified input) {x y : ℕ} (h : Covered input x y)
    (hx : x + 1 < 2 ^ input.depth.val) : Covered input (x + 1) y := by
  obtain ⟨M, hM, hMc⟩ := h
  obtain ⟨k, hk, hK⟩ := leaf_of_mem hM
  unfold Contains at hMc
  by_cases hin : x + 1 < M.x0 input.depth.val + M.w input.depth.val
  · exact ⟨M, hM, by unfold Contains; omega⟩
  · obtain ⟨-, hb, -⟩ := east_strip hc hk hK
    obtain ⟨M', hM', hc'⟩ := hb y hMc.2.2.1 hMc.2.2.2 (by omega)
    refine ⟨M', claimed_mem hc hk hM', ?_⟩
    rwa [show x + 1 = M.x0 input.depth.val + M.w input.depth.val by omega]

theorem covered_west {input : Input} (hc : Certified input) {x y : ℕ}
    (h : Covered input (x + 1) y) : Covered input x y := by
  obtain ⟨M, hM, hMc⟩ := h
  obtain ⟨k, hk, hK⟩ := leaf_of_mem hM
  unfold Contains at hMc
  by_cases hin : M.x0 input.depth.val ≤ x
  · exact ⟨M, hM, by unfold Contains; omega⟩
  · obtain ⟨-, hb, -⟩ := west_strip hc hk hK
    obtain ⟨M', hM', hc'⟩ := hb y hMc.2.2.1 hMc.2.2.2 (by omega)
    refine ⟨M', claimed_mem hc hk hM', ?_⟩
    rwa [show x = M.x0 input.depth.val - 1 by omega]

theorem covered_north {input : Input} (hc : Certified input) {x y : ℕ} (h : Covered input x y)
    (hy : y + 1 < 2 ^ input.depth.val) : Covered input x (y + 1) := by
  obtain ⟨M, hM, hMc⟩ := h
  obtain ⟨k, hk, hK⟩ := leaf_of_mem hM
  unfold Contains at hMc
  by_cases hin : y + 1 < M.y0 input.depth.val + M.w input.depth.val
  · exact ⟨M, hM, by unfold Contains; omega⟩
  · obtain ⟨-, hb, -⟩ := north_strip hc hk hK
    obtain ⟨M', hM', hc'⟩ := hb x hMc.1 hMc.2.1 (by omega)
    refine ⟨M', claimed_mem hc hk hM', ?_⟩
    rwa [show y + 1 = M.y0 input.depth.val + M.w input.depth.val by omega]

theorem covered_south {input : Input} (hc : Certified input) {x y : ℕ}
    (h : Covered input x (y + 1)) : Covered input x y := by
  obtain ⟨M, hM, hMc⟩ := h
  obtain ⟨k, hk, hK⟩ := leaf_of_mem hM
  unfold Contains at hMc
  by_cases hin : M.y0 input.depth.val ≤ y
  · exact ⟨M, hM, by unfold Contains; omega⟩
  · obtain ⟨-, hb, -⟩ := south_strip hc hk hK
    obtain ⟨M', hM', hc'⟩ := hb x hMc.1 hMc.2.1 (by omega)
    refine ⟨M', claimed_mem hc hk hM', ?_⟩
    rwa [show y = M.y0 input.depth.val - 1 by omega]

/-- A predicate closed under unit steps within `[0, N)` that holds at one point holds on all of
`[0, N)`. -/
theorem spread {N : ℕ} {P : ℕ → Prop} (up : ∀ x, P x → x + 1 < N → P (x + 1))
    (down : ∀ x, P (x + 1) → P x) {a : ℕ} (ha : P a) : ∀ x < N, P x := by
  have hdown : ∀ d, P (a - d) := by
    intro d
    induction d with
    | zero => simpa using ha
    | succ d ih =>
      rcases Nat.lt_or_ge d a with h | h
      · rw [show a - d = a - (d + 1) + 1 by omega] at ih
        exact down _ ih
      · rw [show a - (d + 1) = a - d by omega]
        exact ih
  have hup : ∀ d, a + d < N → P (a + d) := by
    intro d
    induction d with
    | zero => intro _; simpa using ha
    | succ d ih => intro h; exact up _ (ih (by omega)) (by omega)
  intro x hx
  rcases le_or_gt a x with h | h
  · have := hup (x - a) (by omega)
    rwa [Nat.add_sub_cancel' h] at this
  · have := hdown (a - x)
    rwa [Nat.sub_sub_self h.le] at this

/-- A certified input has a leaf. -/
theorem len_pos {input : Input} (hc : Certified input) : 0 < input.len.val := by
  by_contra h
  have h0 : input.len.val = 0 := by omega
  have := hc.area
  simp [areaOf, h0] at this

/-- Every finest-grid point of the unit square is covered. -/
theorem covered_all {input : Input} (hc : Certified input) :
    ∀ x < 2 ^ input.depth.val, ∀ y < 2 ^ input.depth.val, Covered input x y := by
  have h0 := len_pos hc
  have hr := hc.range 0 h0
  have hm := cell_mem (input := input) h0
  generalize cellOf (leafAt input 0).cell = K at hr hm
  obtain ⟨hKD, hKi, hKj⟩ := hr
  have hx := x0_add_w_le (D := input.depth.val) hKD hKi
  have hy := y0_add_w_le (D := input.depth.val) hKD hKj
  have hW := K.w_pos input.depth.val
  have start : Covered input (K.x0 input.depth.val) (K.y0 input.depth.val) :=
    ⟨K, hm, by unfold Contains; omega⟩
  have row : ∀ x < 2 ^ input.depth.val, Covered input x (K.y0 input.depth.val) :=
    spread (fun x h hx => covered_east hc h hx) (fun x h => covered_west hc h) start
  intro x hx' y hy'
  exact spread (P := fun y => Covered input x y) (fun y h hy => covered_north hc h hy)
    (fun y h => covered_south hc h) (row x hx') y hy'

/-! ## Counting -/

theorem filter_length_range (n : ℕ) (f : ℕ → QCell) (p : QCell → Prop) [DecidablePred p] :
    (((List.range n).map f).filter fun c => decide (p c)).length =
      ∑ k ∈ Finset.range n, if p (f k) then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.filter_append, List.length_append, ih,
      Finset.sum_range_succ]
    by_cases h : p (f n) <;> simp [h]

theorem boole_and (A B : Prop) [Decidable A] [Decidable B] :
    (if A ∧ B then 1 else 0 : ℕ) = (if A then 1 else 0) * (if B then 1 else 0) := by
  by_cases a : A <;> by_cases b : B <;> simp [a, b]

theorem card_interval {N a w : ℕ} (h : a + w ≤ N) :
    ((Finset.range N).filter fun x => a ≤ x ∧ x < a + w).card = w := by
  have : (Finset.range N).filter (fun x => a ≤ x ∧ x < a + w) = Finset.Ico a (a + w) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico]
  omega

/-- A cell in range contains `4^(D − l)` finest-grid points. -/
theorem cell_points {D : ℕ} {c : QCell} (hr : InRange D c) :
    ∑ x ∈ Finset.range (2 ^ D), ∑ y ∈ Finset.range (2 ^ D),
      (if Contains D c x y then 1 else 0) = 4 ^ (D - c.l) := by
  have hx := x0_add_w_le hr.1 hr.2.1
  have hy := y0_add_w_le hr.1 hr.2.2
  have split : ∀ x y, (if Contains D c x y then 1 else 0 : ℕ) =
      (if c.x0 D ≤ x ∧ x < c.x0 D + c.w D then 1 else 0) *
        (if c.y0 D ≤ y ∧ y < c.y0 D + c.w D then 1 else 0) := by
    intro x y
    have e : Contains D c x y ↔ (c.x0 D ≤ x ∧ x < c.x0 D + c.w D) ∧
        (c.y0 D ≤ y ∧ y < c.y0 D + c.w D) := by
      unfold Contains; tauto
    by_cases h : Contains D c x y
    · have := e.1 h
      rw [if_pos h, if_pos this.1, if_pos this.2]
    · rw [if_neg h]
      by_cases h1 : c.x0 D ≤ x ∧ x < c.x0 D + c.w D
      · rw [if_pos h1, if_neg (fun h2 => h (e.2 ⟨h1, h2⟩))]
      · rw [if_neg h1, zero_mul]
  simp only [split, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole, Nat.cast_id,
    card_interval hx, card_interval hy]
  unfold w
  rw [← mul_pow]
  norm_num

/-- The points of the unit square counted with the number of leaves containing them. -/
theorem count_total {input : Input} (hc : Certified input) :
    ∑ p ∈ Finset.range (2 ^ input.depth.val) ×ˢ Finset.range (2 ^ input.depth.val),
      ((cells input).filter fun c => decide (Contains input.depth.val c p.1 p.2)).length =
      4 ^ input.depth.val := by
  have hcount : ∀ x y, ((cells input).filter fun c => decide (Contains input.depth.val c x y)).length =
      ∑ k ∈ Finset.range input.len.val,
        if Contains input.depth.val (cellOf (leafAt input k).cell) x y then 1 else 0 := by
    intro x y
    unfold cells
    exact filter_length_range _ _ _
  rw [Finset.sum_product]
  calc _ = ∑ x ∈ Finset.range (2 ^ input.depth.val), ∑ y ∈ Finset.range (2 ^ input.depth.val),
        ∑ k ∈ Finset.range input.len.val,
          (if Contains input.depth.val (cellOf (leafAt input k).cell) x y then 1 else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hcount x y
    _ = ∑ x ∈ Finset.range (2 ^ input.depth.val), ∑ k ∈ Finset.range input.len.val,
        ∑ y ∈ Finset.range (2 ^ input.depth.val),
          (if Contains input.depth.val (cellOf (leafAt input k).cell) x y then 1 else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ k ∈ Finset.range input.len.val, ∑ x ∈ Finset.range (2 ^ input.depth.val),
        ∑ y ∈ Finset.range (2 ^ input.depth.val),
          (if Contains input.depth.val (cellOf (leafAt input k).cell) x y then 1 else 0) :=
        Finset.sum_comm
    _ = areaOf input :=
        Finset.sum_congr rfl fun k hk => cell_points (hc.range k (Finset.mem_range.mp hk))
    _ = 4 ^ input.depth.val := hc.area

/-- A certified input tiles the unit square. -/
theorem certified_tiles {input : Input} (hc : Certified input) :
    Tiles input.depth.val (cells input) := by
  refine ⟨fun c hc' => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := leaf_of_mem hc'
    exact hc.range k hk
  · have hge : ∀ p ∈ Finset.range (2 ^ input.depth.val) ×ˢ Finset.range (2 ^ input.depth.val),
        1 ≤ ((cells input).filter fun c => decide (Contains input.depth.val c p.1 p.2)).length := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨M, hM, hMc⟩ := covered_all hc p.1 hp.1 p.2 hp.2
      exact List.length_pos_of_mem (List.mem_filter.2 ⟨hM, by simpa using hMc⟩)
    have hsum : ∑ p ∈ Finset.range (2 ^ input.depth.val) ×ˢ Finset.range (2 ^ input.depth.val),
        (1 : ℕ) = ∑ p ∈ Finset.range (2 ^ input.depth.val) ×ˢ Finset.range (2 ^ input.depth.val),
          ((cells input).filter fun c => decide (Contains input.depth.val c p.1 p.2)).length := by
      rw [count_total hc, Finset.sum_const, Finset.card_product, Finset.card_range, smul_eq_mul,
        mul_one, ← mul_pow]
      norm_num
    have := (Finset.sum_eq_sum_iff_of_le hge).1 hsum
    exact (this (x, y) (by simp [hx, hy])).symm

/-! ## Side adjacency -/

/-- On a tiling, the cell containing the point just across a side, and not the point inside,
lies across the side. -/
theorem certified_claims_geometric {input : Input} (hc : Certified input) :
    ClaimsGeometric input := by
  have ht := certified_tiles hc
  intro k hk s M hM
  have hKm := cell_mem (input := input) hk
  have hKr := hc.range k hk
  obtain ⟨j, hj, hMj⟩ := leaf_of_mem hM
  have hMr := hc.range j hj
  rw [hMj] at hMr
  have sw := west_strip hc hk rfl
  have se := east_strip hc hk rfl
  have ss := south_strip hc hk rfl
  have sn := north_strip hc hk rfl
  have hclm : ∀ t, ∀ M' ∈ claimedCells input k t, M' ∈ cells input :=
    fun t M' h => claimed_mem hc hk h
  clear hMj
  generalize cellOf (leafAt input k).cell = K at *
  generalize input.depth.val = D at *
  obtain ⟨hKD, hKi, hKj⟩ := hKr
  obtain ⟨hMD, hMi, hMj'⟩ := hMr
  have hKx := x0_add_w_le (D := D) hKD hKi
  have hKy := y0_add_w_le (D := D) hKD hKj
  have hMx := x0_add_w_le (D := D) hMD hMi
  have hMy := y0_add_w_le (D := D) hMD hMj'
  have hKw := K.w_pos D
  have hMw := M.w_pos D
  rcases s with _ | _ | _ | _ <;> simp only [toSide, SideAdj]
  · -- West
    obtain ⟨-, hb, hcl⟩ := sw
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨M', hM', hc'⟩ := hb (max (K.y0 D) (M.y0 D)) (le_max_left _ _) (by omega) (by omega)
      have : M = M' := tiles_unique ht hM (hclm _ _ hM') (x := K.x0 D - 1)
        (y := max (K.y0 D) (M.y0 D)) (by omega) (by omega) (by unfold Contains; omega) hc'
      rw [this]; exact hM'
    · intro hcm
      obtain ⟨hpos, y, hy1, hy2, hcont⟩ := hcl M hcm
      unfold Contains at hcont
      refine ⟨?_, by omega, by omega⟩
      by_contra hne
      have : M = K := tiles_unique ht hM hKm (x := K.x0 D) (y := y) (by omega) (by omega)
        (by unfold Contains; omega) (by unfold Contains; omega)
      rw [this] at hcont
      omega
  · -- East
    obtain ⟨-, hb, hcl⟩ := se
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨M', hM', hc'⟩ := hb (max (K.y0 D) (M.y0 D)) (le_max_left _ _) (by omega) (by omega)
      have : M = M' := tiles_unique ht hM (hclm _ _ hM') (x := K.x0 D + K.w D)
        (y := max (K.y0 D) (M.y0 D)) (by omega) (by omega) (by unfold Contains; omega) hc'
      rw [this]; exact hM'
    · intro hcm
      obtain ⟨y, hy1, hy2, hcont⟩ := hcl M hcm
      unfold Contains at hcont
      refine ⟨?_, by omega, by omega⟩
      by_contra hne
      have : M = K := tiles_unique ht hM hKm (x := K.x0 D + K.w D - 1) (y := y) (by omega)
        (by omega) (by unfold Contains; omega) (by unfold Contains; omega)
      rw [this] at hcont
      omega
  · -- South
    obtain ⟨-, hb, hcl⟩ := ss
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨M', hM', hc'⟩ := hb (max (K.x0 D) (M.x0 D)) (le_max_left _ _) (by omega) (by omega)
      have : M = M' := tiles_unique ht hM (hclm _ _ hM') (x := max (K.x0 D) (M.x0 D))
        (y := K.y0 D - 1) (by omega) (by omega) (by unfold Contains; omega) hc'
      rw [this]; exact hM'
    · intro hcm
      obtain ⟨hpos, x, hx1, hx2, hcont⟩ := hcl M hcm
      unfold Contains at hcont
      refine ⟨?_, by omega, by omega⟩
      by_contra hne
      have : M = K := tiles_unique ht hM hKm (x := x) (y := K.y0 D) (by omega) (by omega)
        (by unfold Contains; omega) (by unfold Contains; omega)
      rw [this] at hcont
      omega
  · -- North
    obtain ⟨-, hb, hcl⟩ := sn
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨M', hM', hc'⟩ := hb (max (K.x0 D) (M.x0 D)) (le_max_left _ _) (by omega) (by omega)
      have : M = M' := tiles_unique ht hM (hclm _ _ hM') (x := max (K.x0 D) (M.x0 D))
        (y := K.y0 D + K.w D) (by omega) (by omega) (by unfold Contains; omega) hc'
      rw [this]; exact hM'
    · intro hcm
      obtain ⟨x, hx1, hx2, hcont⟩ := hcl M hcm
      unfold Contains at hcont
      refine ⟨?_, by omega, by omega⟩
      by_contra hne
      have : M = K := tiles_unique ht hM hKm (x := x) (y := K.y0 D + K.w D - 1) (by omega)
        (by omega) (by unfold Contains; omega) (by unfold Contains; omega)
      rw [this] at hcont
      omega

/-- A certified input is 2:1 balanced across edges. -/
theorem certified_balanced {input : Input} (hc : Certified input) :
    Balanced input.depth.val (cells input) := by
  have hg := certified_claims_geometric hc
  intro K hK M hM hadj
  obtain ⟨k, hk, rfl⟩ := leaf_of_mem hK
  have side : ∀ s, SideAdj input.depth.val (cellOf (leafAt input k).cell) (toSide s) M →
      (cellOf (leafAt input k).cell).l ≤ M.l + 1 := by
    intro s ha
    have hcl := (hg k hk s M hM).1 ha
    rcases claimed_cases (hc.claims k hk s) hcl with ⟨-, -, -, -, h⟩ | ⟨-, -, -, -, h⟩ |
        ⟨-, -, -, h, -⟩ <;> omega
  rcases hadj with h | h | h | h
  · exact side .West h
  · exact side .East h
  · exact side .South h
  · exact side .North h

/-- A certified input: its cells tile the unit square without repetition, are 2:1 balanced, and
its claims are their side adjacency. -/
theorem certified_geometry {input : Input} (hc : Certified input) :
    Tiles input.depth.val (cells input) ∧ Balanced input.depth.val (cells input) ∧
      (cells input).Nodup ∧ ClaimsGeometric input :=
  ⟨certified_tiles hc, certified_balanced hc, tiles_nodup (certified_tiles hc),
    certified_claims_geometric hc⟩

/-- `accepted_gap_bound` with the geometry discharged by certification. -/
theorem accepted_gap_bound_of_certified {input : Input} {r : Request}
    {cert : rt0_mesh.CertifiedRt0Gap}
    (hm : rt0_mesh.certify_rt0_quadtree input = ok (.Ok ⟨input⟩))
    (hv : rt0_mesh.verify_rt0_gap ⟨input⟩ r = ok (.Ok cert)) {S : ℚ} (hS : S ≠ 0)
    {v : Navier.HangingFaceFlux.Quadtree.Field}
    (hvs : Navier.HangingFaceFlux.Quadtree.Strong input.depth.val (cells input) v)
    (hdata : Navier.HangingFaceFlux.Quadtree.SameData input.depth.val (cells input)
      (candidateField input r S) v) :
    ((cert.energy_numerator.val : ℚ) - cert.gap_numerator.val) / denominator input S ≤
      Navier.HangingFaceFlux.Quadtree.energy (cells input) v (targetField input r S) := by
  obtain ⟨-, -, hnd, hg⟩ := certified_geometry (certified_of_certify hm).2
  exact accepted_gap_bound hm hv hg hnd hS hvs hdata

end Navier.HangingFaceFluxSource.RT0Mesh
