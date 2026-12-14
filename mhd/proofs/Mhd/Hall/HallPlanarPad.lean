import Mhd.Hall.HallPlanarRows

/-!
# Extension of the axial pair to arbitrary cube sizes

Repeated copies of the last zero row and column enlarge the tile. A shift
can disagree with the tile shift only when it stays on the repeated index.
The verified zero strips make both readings agree even there.
-/

namespace Mhd.HallPlanarPair

open NativeHallGuide

variable {n : ℕ}

def clip (i : Fin n) : Fin 13 := ⟨min i.val 12, by omega⟩

def pad (n : ℕ) (f : Tile) : Plane n := fun i j ↦ f (clip i) (clip j)

private theorem clip_step (hn : 13 ≤ n) (i : Fin n) :
    clip (finRotate n i) = finRotate 13 (clip i) ∨
      clip i = 12 ∧ clip (finRotate n i) = 12 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have h13 (j : Fin 13) : (finRotate 13 j).val = if j.val = 12 then 0 else j.val + 1 := by
    rw [coe_finRotate]
    simp only [Fin.ext_iff, Fin.val_last]
  have hm : (finRotate (m+1) i).val = if i.val = m then 0 else i.val + 1 := by
    rw [coe_finRotate]
    simp only [Fin.ext_iff, Fin.val_last]
  simp only [Fin.ext_iff, h13, clip, hm, show (12 : Fin 13).val = 12 from rfl]
  split_ifs <;> omega

private theorem next_read (hn : 13 ≤ n) (i : Fin n) (f : Fin 13 → ℤ)
    (h₀ : f 0 = 0) (h₁ : f 12 = 0) :
    f (clip (finRotate n i)) = f (finRotate 13 (clip i)) := by
  rcases clip_step hn i with h | ⟨h, h'⟩
  · rw [h]
  · rw [h', h, show finRotate 13 12 = 0 from rfl, h₀, h₁]

private theorem prev_read (hn : 13 ≤ n) (i : Fin n) (f : Fin 13 → ℤ)
    (h₀ : f 11 = 0) (h₁ : f 12 = 0) :
    f (clip ((finRotate n).symm i)) = f ((finRotate 13).symm (clip i)) := by
  have h := clip_step hn ((finRotate n).symm i)
  rw [Equiv.apply_symm_apply] at h
  rcases h with h | ⟨h,h'⟩
  · rw [h, Equiv.symm_apply_apply]
  · rw [h', h, show (finRotate 13).symm 12 = 11 from rfl, h₀, h₁]

private theorem shift_x (hn : 13 ≤ n) {f : Tile} (hf : Padded f) (i j : Fin n) :
    pad n f (finRotate n i) j = f (finRotate 13 (clip i)) (clip j) ∧
    pad n f ((finRotate n).symm i) j = f ((finRotate 13).symm (clip i)) (clip j) := by
  obtain ⟨_,_,_,a,b,c⟩ := hf (clip j)
  exact ⟨next_read hn i (fun k ↦ f k (clip j)) a c,
    prev_read hn i (fun k ↦ f k (clip j)) b c⟩

private theorem shift_y (hn : 13 ≤ n) {f : Tile} (hf : Padded f) (i j : Fin n) :
    pad n f i (finRotate n j) = f (clip i) (finRotate 13 (clip j)) ∧
    pad n f i ((finRotate n).symm j) = f (clip i) ((finRotate 13).symm (clip j)) := by
  obtain ⟨a,b,c,_⟩ := hf (clip i)
  exact ⟨next_read hn j (f (clip i)) a c, prev_read hn j (f (clip i)) b c⟩

private theorem pad_dx (hn : 13 ≤ n) {f : Tile} (hf : Padded f) :
    dx (pad n f) = pad n (dx f) := by
  funext i j
  exact congrArg₂ (· - ·) (shift_x hn hf i j).1 (shift_x hn hf i j).2

private theorem pad_dy (hn : 13 ≤ n) {f : Tile} (hf : Padded f) :
    dy (pad n f) = pad n (dy f) := by
  funext i j
  exact congrArg₂ (· - ·) (shift_y hn hf i j).1 (shift_y hn hf i j).2

private theorem pad_sx (hn : 13 ≤ n) {f : Tile} (hf : Padded f) :
    sx (pad n f) = pad n (sx f) := by
  funext i j
  unfold sx
  rw [(shift_x hn hf i j).1, (shift_x hn hf i j).2]
  rfl

private theorem pad_sy (hn : 13 ≤ n) {f : Tile} (hf : Padded f) :
    sy (pad n f) = pad n (sy f) := by
  funext i j
  unfold sy
  rw [(shift_y hn hf i j).1, (shift_y hn hf i j).2]
  rfl

theorem pad_stencil (hn : 13 ≤ n) (s : Bool) :
    stencil (pad n (stageRows s)) = pad n (stencil (stageRows s)) := by
  have hm (f g : Tile) : pad n f * pad n g = pad n (f * g) := rfl
  rw [stencil, pad_dy hn (stage_padded s), pad_dx hn (stage_padded s),
    pad_sy hn (stage_padded s), pad_sx hn (sy_padded s), hm, hm,
    pad_dx hn (flux_padded s).1, pad_dy hn (flux_padded s).2]
  rfl

theorem pad_curl (hn : 13 ≤ n) (s : Bool) (d : ℝ) (hd : 0 < d) (a : ℝ) :
    axial (pad n (stageRows s)) a 0 ∈ LinearMap.range (curl (grid n d hd)) := by
  apply axial_mem_range d hd _ a (pad n edgeX) (pad n (edgeY s))
  intro i j
  rw [(shift_x hn (edges_padded.2 s) i j).1, (shift_y hn edges_padded.1 i j).1]
  exact stageRows_curl s (clip i) (clip j)

theorem pad_ne (hn : 13 ≤ n) :
    pad n (stageRows true) ≠ pad n (stageRows false) := by
  let i : Fin n := ⟨4, by omega⟩
  intro h
  exact stageRows_ne (congrFun (congrFun h i) i)

private theorem clip_sum (hn : 13 ≤ n) (f : Fin 13 → ℤ) (h : f 12 = 0) :
    (∑ i : Fin n, f (clip i)) = ∑ i, f i := by
  symm
  apply Fintype.sum_of_injective (Fin.castLE hn) (Fin.castLE_injective hn)
  · intro i hi
    have hi' : ¬ i.val < 13 := fun hlt ↦ hi ⟨⟨i.val, hlt⟩, rfl⟩
    have hc : clip i = 12 := Fin.ext (min_eq_right (by omega))
    rw [hc, h]
  · intro i
    have hc : clip (Fin.castLE hn i) = i := Fin.ext (min_eq_left (by
      change i.val ≤ 12
      omega))
    rw [hc]

theorem pad_start_sq (hn : 13 ≤ n) :
    (∑ i, ∑ j, pad n startRows i j ^ 2) = 9621014907830514 := by
  unfold pad
  have h (i : Fin 13) : (∑ j : Fin n, startRows i (clip j) ^ 2) =
      ∑ j, startRows i j ^ 2 := by
    apply clip_sum hn (fun j ↦ startRows i j ^ 2)
    rw [(start_padded i).2.2.1]
    norm_num
  simp only [h]
  rw [← start_sq]
  apply clip_sum hn (fun i ↦ ∑ j, startRows i j ^ 2)
  exact Finset.sum_eq_zero fun j _ ↦ by rw [(start_padded j).2.2.2.2.2]; norm_num

end Mhd.HallPlanarPair
