import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryCode

/-! # Repetition blocks beyond the test degree

Use k disjoint blocks of r+1 labels, followed by m+1 spare labels.
The code is fixed before the geometry or the requested precision.
Every nonzero word has support strictly larger than r.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRepeat

open HeightApolloniusBinary HeightApolloniusBinaryCode Finset

set_option autoImplicit false
noncomputable section

abbrev count (k r m : ℕ) := k*(r+1)+(m+1)

variable {k r m : ℕ}

def paste (k r m : ℕ) : Bits k →ₗ[ZMod 2] Bits (count k r m) where
  toFun w := Fin.addCases (m := k*(r+1)) (n := m+1)
    (fun i => w (finProdFinEquiv.symm i).1) (fun _ => 0)
  map_add' w x := by
    funext i
    refine Fin.addCases (m := k*(r+1)) (n := m+1) ?_ ?_ i <;> intro j <;> simp
  map_smul' c w := by
    funext i
    refine Fin.addCases (m := k*(r+1)) (n := m+1) ?_ ?_ i <;> intro j <;> simp

def index (m : ℕ) (i : Fin k) (j : Fin (r+1)) : Fin (count k r m) :=
  Fin.castAdd (m+1) (finProdFinEquiv (i,j))

theorem project (m : ℕ) (w : Bits k) (i : Fin k) (j : Fin (r+1)) :
    paste k r m w (index m i j) = w i := by
  simp only [paste,LinearMap.coe_mk,AddHom.coe_mk,index,Fin.addCases_left,Equiv.symm_apply_apply]

theorem injective (k r m : ℕ) : Function.Injective (paste k r m) := by
  intro w v e
  funext i
  have h := congrFun e (index m i (0 : Fin (r+1)))
  rwa [project,project] at h

def code (k r m : ℕ) := LinearMap.range (paste k r m)

theorem dimension (k r m : ℕ) : dim (code k r m) = k := by
  rw [dim,code,LinearMap.finrank_range_of_inj (injective ..)]
  simp [Bits]

variable {w : Bits (count k r m)}

theorem left (wc : w ∈ code k r m) {i} (hi : i ∈ support w) : i.val < k*(r+1) := by
  obtain ⟨u,rfl⟩ := wc
  revert hi
  refine Fin.addCases (m := k*(r+1)) (n := m+1) ?_ ?_ i
  · exact fun j _ => j.isLt
  · intro j
    simp [support,paste]

theorem upper (wc : w ∈ code k r m) : (support w).card ≤ k*(r+1) := by
  have sub : support w ⊆ univ.image (Fin.castAdd (m+1) (n := k*(r+1))) := by
    intro i hi
    exact mem_image.mpr ⟨⟨i.val,left wc hi⟩,mem_univ _,rfl⟩
  simpa using (card_le_card sub).trans card_image_le

theorem lower (wc : w ∈ code k r m) (nz : w ≠ 0) : r < (support w).card := by
  obtain ⟨u,rfl⟩ := wc
  have ne : u ≠ 0 := fun e => nz (by rw [e,map_zero])
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  let f : Fin (r+1) → Fin (count k r m) := index m i
  have sub : univ.image f ⊆ support (paste k r m u) := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,by rw [show f j = index m i j from rfl,project]; exact hi⟩
  have inj : Function.Injective f := by
    intro a b h
    exact (Prod.mk.inj (finProdFinEquiv.injective (Fin.castAdd_injective _ _ h))).2
  simpa [card_image_of_injective _ inj] using card_le_card sub

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRepeat
