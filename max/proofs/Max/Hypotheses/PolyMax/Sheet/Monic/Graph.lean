import Max.Hypotheses.PolyMax.Sheet.Monic.System
import Max.Hypotheses.PolyMax.Sheet.Proper.Graph

/-! # Equivalence of the real lifts

Use the same permutation for variables and equations. Only the
squared-distance factors on the norm graph must be invertible. -/

namespace Max.Hypotheses.PolyMax.Sheet.Monic

open Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {E : Finset (Fin n)} {p : Fin n → Space}
  {q : Fin n → ℝ} {t : ℝ}

abbrev Index (j : Fin n) := Relative.Spatial ⊕ Relative.Ratio j

def order (j : Fin n) (E : Finset (Fin n)) : Index j ≃ (X j E ⊕ Test j E) where
  toFun
    | .inl k => .inl (.inl k)
    | .inr i => if h : i.val ∈ E then .inr ⟨i,h⟩ else .inl (.inr ⟨i,h⟩)
  invFun
    | .inl (.inl k) => .inl k
    | .inl (.inr i) => .inr i.val
    | .inr i => .inr i.val
  left_inv := by
    rintro (k|i)
    · rfl
    by_cases h : i.val ∈ E <;> simp [h]
  right_inv := by
    rintro ((k|i)|i)
    · rfl
    · simp [i.property]
    simp [i.property]

def pivot (p : Fin n → Space) (E : Finset (Fin n)) (t : ℝ) (z : Relative.Point j)
    (i : Relative.Ratio j) : ℝ :=
  if i.val ∈ E then 1 else Relative.D p j t z i.val

def scale (p : Fin n → Space) (E : Finset (Fin n)) (t : ℝ) (z : Relative.Point j) :
    Index j → ℝ
  | .inl none => 1
  | .inl (some _) => product p t (encode p j E t z) ^ 3
  | .inr i => pivot p E t z i

theorem numerator_encode (z : Relative.Point j) (i : Fin n) :
    numerator p t (encode p j E t z) i =
      product p t (encode p j E t z) * Relative.v j z i := by
  by_cases a : i = j
  · simp [numerator,Relative.v,a]
  by_cases b : i ∈ E
  · simp [numerator,Relative.v,a,b,encode]
  let h : Ref j E := ⟨⟨i,a⟩,b⟩
  simp only [numerator,Relative.v,dif_neg a,dif_neg b,product]
  rw [← mul_prod_erase _ (fun l : Ref j E => D p j E t (encode p j E t z) l.val.val)
    (mem_univ h)]
  change Relative.D p j t z i * z.2 ⟨i,a⟩ * _ = Relative.D p j t z i * _ * _
  rw [mul_right_comm]

/-- Row factors hold identically, so their derivatives drop out at a root. -/
theorem system_encode (p : Fin n → Space) (q : Fin n → ℝ) (E : Finset (Fin n)) (t : ℝ)
    (z : Relative.Point j) (i : Index j) :
    system p q j E t (encode p j E t z) (order j E i) =
      scale p E t z i * Relative.system p q j t z i := by
  rcases i with (_|k)|i
  · exact (one_mul _).symm
  · simp only [system,order,Equiv.coe_fn_mk,Sum.elim_inl,Option.elim,scale,
      numerator_encode,D_encode,Relative.system_force,mul_sub (product _ _ _ ^ 3),mul_sum]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      change _ * _ * (z.1 (some k) - p i k) = _
      ring
    ring
  by_cases hi : i.val ∈ E
  · simp only [system,order,Equiv.coe_fn_mk,dif_pos hi,Sum.elim_inr,D_encode,
      scale,pivot,if_pos hi,one_mul]
    rfl
  simp only [system,order,Equiv.coe_fn_mk,dif_neg hi,Sum.elim_inl,Sum.elim_inr,D_encode,
    scale,pivot,if_neg hi,Relative.system_ratio]
  change (Relative.D p j t z i.val * z.2 i)^2 - _ = _
  ring

theorem pivot_pos {z : Relative.Point j} (d : ∀ i, 0 < Relative.D p j t z i)
    (i : Relative.Ratio j) : 0 < pivot p E t z i := by
  unfold pivot
  split
  · exact one_pos
  exact d _

theorem product_pos {z : Relative.Point j} (d : ∀ i, 0 < Relative.D p j t z i) :
    0 < product p t (encode p j E t z) :=
  prod_pos fun i _ => d i.val.val

theorem scale_pos {z : Relative.Point j} (d : ∀ i, 0 < Relative.D p j t z i)
    (i : Index j) : 0 < scale p E t z i := by
  rcases i with (_|_)|i
  · exact one_pos
  · exact pow_pos (product_pos d) _
  exact pivot_pos d _

theorem distances (ht : 0 < t) {z : Relative.Point j} (hz : Relative.system p q j t z = 0) :
    ∀ i, 0 < Relative.D p j t z i := by
  obtain ⟨s,x,_,rfl⟩ := Proper.graph p q j ht z hz
  intro i
  rw [Relative.D_lift]
  exact Soft.square_pos p ht.ne' _ _

private def decode (p : Fin n → Space) (t : ℝ) (z : Point j E) : Relative.Point j :=
  (fun i => z.1 (.inl i),fun i =>
    if h : i.val ∈ E then z.2 ⟨i,h⟩ else z.1 (.inr ⟨i,h⟩) / D p j E t z i.val)

private theorem decode_encode {z : Relative.Point j} (d : ∀ i, 0 < Relative.D p j t z i) :
    decode p t (encode p j E t z) = z := by
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases hi : i.val ∈ E
  · simp [decode,hi,encode]
  simp only [decode,dif_neg hi,D_encode]
  exact mul_div_cancel_left₀ _ (d _).ne'

theorem injective {J : Type*} {z : J → Relative.Point j} (ht : 0 < t)
    (inj : Function.Injective z) (root : ∀ i, Relative.system p q j t (z i) = 0) :
    Function.Injective (fun i => encode p j E t (z i)) := by
  intro i k eq
  apply inj
  have a := congrArg (decode p t) eq
  rwa [decode_encode (distances ht (root i)),decode_encode (distances ht (root k))] at a

theorem roots {J : Type*} {z : J → Relative.Point j} (ht : 0 < t)
    (all : ∀ u, Relative.system p q j t u = 0 ↔ u ∈ Set.range z) (y : Point j E) :
    system p q j E t y = 0 ↔ y ∈ Set.range (fun i => encode p j E t (z i)) := by
  constructor
  · intro hy
    let u := decode p t y
    let x : Space := WithLp.toLp 2 fun k => u.1 (some k)
    have norm : u.1 none = ∑ k, u.1 (some k)^2 := sub_eq_zero.mp (congrFun hy (.inl (.inl none)))
    have first : u.1 = (Relative.lift p j t (fun _ => true) x).1 := by
      funext k
      cases k with
      | some => rfl
      | none =>
        change u.1 none = ‖x‖^2
        simpa [EuclideanSpace.norm_sq_eq,x]
    have d (i) : 0 < Relative.D p j t u i := by
      have h := Soft.square_pos p ht.ne' x i
      rw [← Relative.D_lift p j t (fun _ => true) x i] at h
      unfold Relative.D at *
      rwa [first]
    have eq : encode p j E t u = y := by
      refine Prod.ext (funext ?_) (funext ?_)
      · rintro (k|i)
        · rfl
        change Relative.D p j t u i.val.val * u.2 i.val = _
        have h : u.2 i.val = y.1 (.inr i) / Relative.D p j t u i.val.val := by
          change (decode p t y).2 i.val = y.1 (.inr i) / D p j E t y i.val.val
          simp [decode,i.property]
        rw [h,mul_div_cancel₀ _ (d _).ne']
      intro i
      change (decode p t y).2 i.val = _
      simp [decode,i.property]
    have zero : Relative.system p q j t u = 0 := by
      ext i
      have hi := system_encode p q E t u i
      rw [eq,hy,Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_left (scale_pos d i).ne'
    obtain ⟨i,hi⟩ := (all u).mp zero
    exact ⟨i,(congrArg (encode p j E t) hi).trans eq⟩
  rintro ⟨i,rfl⟩
  ext k
  obtain ⟨l,rfl⟩ := (order j E).surjective k
  rw [system_encode,(all _).mpr (Set.mem_range_self i),Pi.zero_apply,mul_zero,Pi.zero_apply]

end
end Max.Hypotheses.PolyMax.Sheet.Monic
