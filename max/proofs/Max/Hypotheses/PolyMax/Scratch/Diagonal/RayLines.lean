import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRadial

/-! # Polynomial area bound for each radial source

Two sheets of the unit sphere suffice for each orthogonal projection.
Above every point of a sheet, all contributing physical positions lie on
a single line through the site. The line count is uniform in the direction,
including when several poles lie on the same line.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayLines

open NormedSpace RaySurface RayAtlas RayRadial RayIntegral RayPartition
open Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {S : Set Space}
  {x y : Space} {k : Fin 3} {a : Plane}

def cost (n : ℕ) := n^3 + 6*(n^9 + n^6) + 2*n^4

theorem cycle (x : Space) (k : Fin 3) :
    ‖x‖^2 = x k ^ 2 + x (k+1)^2 + x (k+2)^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  fin_cases k <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,
    zero_add,show (1:Fin 3)+1=2 by decide,show (1:Fin 3)+2=0 by decide,
    show (2:Fin 3)+1=0 by decide,show (2:Fin 3)+2=1 by decide] <;> ring

theorem face (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (eq : drop k x = drop k y)
    (sign : 0 ≤ x k ↔ 0 ≤ y k) : x = y := by
  have first : x (k+1) = y (k+1) := congrArg Prod.fst eq
  have second : x (k+2) = y (k+2) := congrArg Prod.snd eq
  have val := cycle x k
  rw [hx,first,second,← hy,cycle y k] at val
  have same : x k = y k := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show x k ^ 2 = y k ^ 2 by linarith) with e|e
    · exact e
    by_cases nonneg : 0 ≤ x k
    · linarith [sign.mp nonneg]
    linarith [not_le.mp nonneg,not_le.mp (sign.not.mp nonneg)]
  ext j
  rcases (show ∀ i k : Fin 3, i = k ∨ i = k+1 ∨ i = k+2 by decide) j k with rfl|rfl|rfl
  · exact same
  · exact first
  exact second

theorem ray (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (i : Fin n) (crit : ∀ x ∈ S, Discriminant.critical p q x)
    (same : ∀ x ∈ S, ∀ y ∈ S, unit (p i) x = unit (p i) y) :
    S.encard ≤ cost n := by
  rcases S.eq_empty_or_nonempty with eq|⟨b,hb⟩
  · simp [eq]
  let u := unit (p i) b
  let Z := {t : ℝ | Discriminant.critical p q (p i + t • u)}
  obtain ⟨fin,bd⟩ := Discriminant.site_line hp hq i u
  have le : Z.encard ≤ cost n := by
    rw [← fin.cast_ncard_eq]
    exact Nat.cast_le.mpr bd
  have sub : S ⊆ (fun r => p i + r • u) '' Z := by
    intro x hx
    have eq : p i + dist x (p i) • u = x := by
      unfold u
      rw [same b hb x hx,unit,dist_eq_norm,norm_smul_normalize,add_sub_cancel]
    exact ⟨_,show Discriminant.critical p q _ by rw [eq]; exact crit x hx,eq⟩
  exact (encard_mono sub).trans ((encard_image_le _ _).trans le)

theorem fibers (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n)
    (crit : ∀ x ∈ S, Discriminant.critical p q x) (k : Fin 3) (a : Plane) :
    number S (view (p i) k) a ≤ 2 * cost n := by
  let T := S ∩ view (p i) k ⁻¹' {a}
  let F := {x | 0 ≤ unit (p i) x k}
  have half (U) (sub : U ⊆ T) (sign : ∀ x ∈ U, ∀ y ∈ U, x ∈ F ↔ y ∈ F) :
      U.encard ≤ cost n := by
    apply ray hp hq i (fun x hx => crit x (sub hx).1)
    intro x hx y hy
    have eq (z) (hz : z ∈ U) : drop k (unit (p i) z) = a := (sub hz).2
    exact face (length ((crit x (sub hx).1).1 i)) (length ((crit y (sub hy).1).1 i))
      ((eq x hx).trans (eq y hy).symm) (sign x hx y hy)
  have left := half (T ∩ F) inter_subset_left (fun _ hx _ hy => iff_of_true hx.2 hy.2)
  have right := half (T \ F) sdiff_subset (fun _ hx _ hy => iff_of_false hx.2 hy.2)
  have le : T.encard ≤ 2 * (cost n : ℕ∞) := by
    rw [two_mul,← sdiff_union_inter T F]
    exact (encard_union_le _ _).trans (add_le_add right left)
  simpa [number,T] using ENat.toENNReal_mono le

def box : Set Plane := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1

theorem image (i : Fin n) (crit : ∀ x ∈ S, Discriminant.critical p q x) (k : Fin 3) :
    MapsTo (view (p i) k) S box := fun x hx =>
  ⟨abs_le.mp (component ((crit x hx).1 i) _),abs_le.mp (component ((crit x hx).1 i) _)⟩

theorem radial (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n)
    (crit : ∀ x ∈ S, Discriminant.critical p q x) (A : Atlas S) (k : Fin 3) :
    area A (view (p i) k) 1 ≤ 8 * cost n := by
  have diff (x) (hx : x ∈ S) := regular ((crit x hx).1 i) k
  rw [← formula A diff measurable_one]
  let f := fun _ : Plane => (2 : ℝ≥0∞) * cost n
  apply le_trans (b := ∫⁻ a, box.indicator f a)
  · apply lintegral_mono
    intro a
    simp only [Pi.one_apply,mul_one]
    by_cases inside : a ∈ box
    · rw [indicator_of_mem inside]
      exact fibers hp hq i crit k a
    have empty : S ∩ view (p i) k ⁻¹' {a} = ∅ := eq_empty_of_forall_notMem fun x h =>
      inside ((show view (p i) k x = a from h.2) ▸ image i crit k h.1)
    simp [number,empty]
  unfold box f
  rw [lintegral_indicator_const (measurableSet_Icc.prod measurableSet_Icc),
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc]
  norm_num
  exact le_of_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayLines
