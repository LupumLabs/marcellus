import Max.Hypotheses.PolyMax.Sheet.Relative.Graph
import Max.Hypotheses.PolyMax.Bidegree.Level

/-! # Two presentations of the signed distance ratios

For a reference label the coordinate is the signed product of
its distance and the anchor distance. Its square is quadratic
in the enlarged first block. Test labels keep the original ratio.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Monic

open Bidegree (level left_mem right_mem constant)

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

abbrev Ref (j : Fin n) (E : Finset (Fin n)) := {i : Relative.Ratio j // i.val ∉ E}
abbrev Test (j : Fin n) (E : Finset (Fin n)) := {i : Relative.Ratio j // i.val ∈ E}
abbrev X (j : Fin n) (E : Finset (Fin n)) := Relative.Spatial ⊕ Ref j E
abbrev Point (j : Fin n) (E : Finset (Fin n)) := Bidegree.Point (X j E) (Test j E)
abbrev block (j : Fin n) (E : Finset (Fin n)) := level (X j E) (Test j E)

variable {j : Fin n} {E : Finset (Fin n)} {p : Fin n → Space} {t : ℝ}

def encode (p : Fin n → Space) (j : Fin n) (E : Finset (Fin n)) (t : ℝ)
    (z : Relative.Point j) : Point j E :=
  (Sum.elim z.1 (fun i => Relative.D p j t z i.val.val * z.2 i.val),fun i => z.2 i.val)

def lift (p : Fin n → Space) (j : Fin n) (E : Finset (Fin n)) (t : ℝ)
    (s : Signs n) (x : Space) : Point j E :=
  encode p j E t (Relative.lift p j t s x)

def D (p : Fin n → Space) (j : Fin n) (E : Finset (Fin n)) (t : ℝ) (z : Point j E)
    (i : Fin n) : ℝ :=
  z.1 (.inl none) + ‖p i‖ ^ 2 + t ^ 2 -
    2 * ∑ k, z.1 (.inl (some k)) * p i k

def w (p : Fin n → Space) (j : Fin n) (E : Finset (Fin n)) (t : ℝ) (z : Point j E)
    (i : Fin n) : ℝ :=
  if a : i = j then D p j E t z j
  else if b : i ∉ E then z.1 (.inr ⟨⟨i,a⟩,b⟩) else 0

def v (j : Fin n) (E : Finset (Fin n)) (z : Point j E) (i : Fin n) : ℝ :=
  if a : i = j then 0 else if b : i ∈ E then z.2 ⟨⟨i,a⟩,b⟩ else 0

@[simp] theorem D_encode (z : Relative.Point j) (i : Fin n) :
    D p j E t (encode p j E t z) i = Relative.D p j t z i := rfl

@[simp] theorem D_lift (p : Fin n → Space) (j : Fin n) (E : Finset (Fin n)) (t : ℝ)
    (s : Signs n) (x : Space) (i : Fin n) :
    D p j E t (lift p j E t s x) i = Soft.square p t x i :=
  Relative.D_lift p j t s x i

theorem w_lift {i : Fin n} (hi : i ∉ E) (p : Fin n → Space) (j : Fin n)
    (t : ℝ) (s : Signs n) (x : Space) :
    w p j E t (lift p j E t s x) i =
      Soft.square p t x i * Relative.v j (Relative.lift p j t s x) i := by
  by_cases a : i = j
  · subst i
    simp [w,Relative.v]
  simp [w,hi,a,lift,encode,Relative.v]

theorem v_lift {i : Fin n} (hj : j ∉ E) (hi : i ∈ E) (p : Fin n → Space)
    (t : ℝ) (s : Signs n) (x : Space) :
    v j E (lift p j E t s x) i = Relative.v j (Relative.lift p j t s x) i := by
  have a : i ≠ j := fun e => hj (e ▸ hi)
  simp [v,hi,a,lift,encode,Relative.v]

theorem square_row (i : Fin n) : (fun z => D p j E t z i) ∈ block j E (1,0) := by
  let U := block j E (1,0)
  refine U.sub_mem (U.add_mem (U.add_mem (left_mem (α := X j E) (.inl none)) (constant _ _))
    (constant _ _)) ?_
  apply U.smul_mem (2 : ℝ)
  let f (k : Fin 3) (z : Point j E) := z.1 (.inl (some k)) * p i k
  have h (k : Fin 3) : f k ∈ U := by
    have eq : f k = p i k • Bidegree.left (.inl (some k)) := by
      ext z
      exact mul_comm _ _
    rw [eq]
    exact U.smul_mem _ (left_mem _)
  change (fun z => ∑ k, f k z) ∈ U
  simpa only [← Finset.sum_apply] using U.sum_mem (t := Finset.univ) fun k _ => h k

theorem w_mem (i : Fin n) : (fun z => w p j E t z i) ∈ block j E (1,0) := by
  by_cases a : i = j
  · simp only [w,dif_pos a]
    exact square_row j
  by_cases b : i ∉ E
  · simp only [w,dif_neg a,dif_pos b]
    exact left_mem (α := X j E) (.inr ⟨⟨i,a⟩,b⟩)
  simp only [w,dif_neg a,dif_neg b]
  exact constant _ _

theorem v_mem (i : Fin n) : (fun z => v j E z i) ∈ block j E (0,1) := by
  by_cases a : i = j
  · simp only [v,dif_pos a]
    exact constant _ _
  by_cases b : i ∈ E
  · simp only [v,dif_neg a,dif_pos b]
    exact right_mem (β := Test j E) ⟨⟨i,a⟩,b⟩
  simp only [v,dif_neg a,dif_neg b]
  exact constant _ _

end
end Max.Hypotheses.PolyMax.Sheet.Monic
