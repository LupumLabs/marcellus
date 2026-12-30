import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryLine

/-! # An explicit packet of prescribed positive equilibria

There are f sites near −1 and m+1 near zero. The prescribed roots
are all consecutive midpoints, including the long middle interval
when f>0. We retain all m roots in the second group. The charges
are obtained from the library's positive realization theorem.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryPacked

open HeightApolloniusBinaryLine Electrostatics Axial Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {f m : ℕ} {h : ℝ}

def site (f m : ℕ) (h : ℝ) (i : Fin (f+(m+1))) :=
  (if i.val < f then -1 else 0) + h * i.val

def middle (f m : ℕ) (h : ℝ) (i : Fin (f+m)) :=
  (site f m h i.castSucc + site f m h i.succ)/2

def row (f m : ℕ) (h : ℝ) (i : Fin m) := line (middle f m h (i.natAdd f))

def sample (f m : ℕ) (h : ℝ) := univ.image (row f m h)

theorem sorted (hp : 0 < h) : StrictMono (site f m h) := by
  intro i j ij
  have le : (if i.val < f then (-1:ℝ) else 0) ≤ if j.val < f then -1 else 0 := by
    split_ifs <;> norm_num
    omega
  exact add_lt_add_of_le_of_lt le
    (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (Fin.lt_def.mp ij)) hp)

theorem between (hp : 0 < h) (i : Fin (f+m)) :
    site f m h i.castSucc < middle f m h i ∧ middle f m h i < site f m h i.succ := by
  have lt := sorted (f := f) (m := m) hp (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  unfold middle
  constructor <;> linarith

theorem ordered (hp : 0 < h) : StrictMono (middle f m h) := by
  intro i j ij
  have le : i.succ ≤ j.castSucc := (Fin.lt_def.mp ij : i.val + 1 ≤ j.val)
  have z := (sorted (f := f) (m := m) hp).monotone le
  exact (between hp i).2.trans_le (z.trans (between hp j).1.le)

theorem labels (hp : 0 < h) : Function.Injective (row f m h) := by
  intro i j e
  exact Fin.natAdd_injective _ _ ((ordered (f := f) (m := m) hp).injective (inj e))

theorem size (hp : 0 < h) : (sample f m h).card = m := by
  rw [sample,card_image_of_injective _ (labels hp),card_univ,Fintype.card_fin]

theorem physical (hp : 0 < h) (f m : ℕ) :
    Function.Injective (line ∘ site f m h) ∧
    ∃ q : Fin (f+(m+1)) → ℝ, (∀ i, 0 < q i) ∧
      (∀ y, Equilibrium (line ∘ site f m h) q y ↔ ∃ i, line (middle f m h i) = y) ∧
      (∀ y, Equilibrium (line ∘ site f m h) q y → Nondegenerate (line ∘ site f m h) q y) ∧
      ∀ y ∈ sample f m h, Nondegenerate (line ∘ site f m h) q y := by
  obtain ⟨q,pos,roots,reg⟩ := Cauchy.positive_realization
    (p := line ∘ site f m h) (o := 0) (u := e) (x := middle f m h)
    (fun _ => rfl) nz (sorted hp) (between hp)
  refine ⟨inj.comp (sorted hp).injective,q,pos,roots,reg,?_⟩
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact reg _ ((roots _).mpr ⟨i.natAdd f,rfl⟩)

theorem axis : ↑(sample f m h) ⊆ Set.range line := by
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact ⟨middle f m h (i.natAdd f),rfl⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryPacked
