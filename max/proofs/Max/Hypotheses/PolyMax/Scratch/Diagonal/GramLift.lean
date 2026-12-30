import Max.Hypotheses.PolyMax.Scratch.Diagonal.GramSpan

/-! # Physical interpolation of a signed Gram matrix

Choose physical anchors spanning all physical rows that avoid the
signed test points' forbidden pairs. Continue those row relations
in the column variable to every test point. Then continue membership
in the resulting finite row space, using the union of anchors and
test points as columns. This yields one common coefficient matrix on
both legs. Independent replacements would preserve rank alone.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.GramLift

open Finset Signs Submodule
set_option autoImplicit false
noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  {p : I → Space} {R : Point I → Point I → Prop} {K : Point I → Point I → ℝ}
  {z : J → Point I} {d k : ℕ}

structure Data (p : I → Space) (R : Point I → Point I → Prop)
    (K : Point I → Point I → ℝ) : Prop where
  symmetric : ∀ x y, K x y = K y x
  swap : ∀ x y, R x y → R y x
  guard : ∀ y, Fractions.Guard p (fun x => R x y)
  formula : ∀ y, Fractions.On p (fun x => R x y) (fun x => K x y)

def Safe (p : I → Space) (R : Point I → Point I → Prop) (z : J → Point I) :=
  {x : Roots.Domain p // ∀ i, R (physical x) (z i)}

def pt (x : Safe p R z) := physical x.val

omit [Fintype I] [Fintype J] in
theorem inter {P Q : Point I → Prop} (g : Fractions.Guard p P)
    (f : Fractions.Guard p Q) : Fractions.Guard p (fun x => P x ∧ Q x) := by
  obtain ⟨A,a,h⟩ := g
  obtain ⟨B,b,l⟩ := f
  exact ⟨_,Signs.mul a b,fun x => by simp [h,l]⟩

theorem column (data : Data p R K) (valid : ∀ i j, R (z i) (z j))
    (u : Safe p R z) (b : Fin d → Safe p R z) (c : Fin d → ℝ)
    (rows : ∀ v : Safe p R z, K (pt u) (pt v) = ∑ i, c i * K (pt (b i)) (pt v))
    (j : J) :
    K (pt u) (z j) = ∑ i, c i * K (pt (b i)) (z j) := by
  let P (x : Point I) := (∀ i, R x (z i)) ∧ R x (pt u) ∧ ∀ i, R x (pt (b i))
  have g : Fractions.Guard p P := inter
    (Fractions.all (L := fun i x => R x (z i)) (fun _ => data.guard _))
    (inter (data.guard _) (Fractions.all (L := fun i x => R x (pt (b i)))
      (fun _ => data.guard _)))
  have f : Fractions.On p P (fun x => K x (pt u) - ∑ i, c i * K x (pt (b i))) :=
    Fractions.sub (Fractions.restrict (data.formula _) (fun _ h => h.2.1))
      (Fractions.sum univ fun i _ => Fractions.mul (Fractions.const _)
        (Fractions.restrict (data.formula _) (fun _ h => h.2.2 i)))
  have h : P (z j) := ⟨valid j,data.swap _ _ (u.property j),
    fun i => data.swap _ _ ((b i).property j)⟩
  rw [data.symmetric (pt u)]
  simp_rw [data.symmetric (pt (b _)) (z j)]
  apply sub_eq_zero.mp
  by_contra ne
  obtain ⟨x,hx,nz⟩ := Fractions.descend g f h ne
  apply nz
  rw [data.symmetric (physical x) (pt u)]
  simp_rw [data.symmetric (physical x) (pt (b _))]
  exact sub_eq_zero.mpr (rows ⟨x,hx.1⟩)

def tests (b : Fin d → Safe p R z) := Sum.elim (pt ∘ b) z

theorem interpolate (data : Data p R K) (valid : ∀ i j, R (z i) (z j))
    (b : Fin d → Safe p R z)
    (rows : ∀ u : Safe p R z, ∃ c : Fin d → ℝ, ∀ v : Safe p R z,
      K (pt u) (pt v) = ∑ i, c i * K (pt (b i)) (pt v))
    (j : J) :
    ∃ c : Fin d → ℝ, ∀ l, K (z j) (tests b l) = ∑ i, c i * K (pt (b i)) (tests b l) := by
  let Y := tests b
  let F (x : Point I) (l : Fin d ⊕ J) := K x (Y l)
  let W := span ℝ (Set.range fun i => F (pt (b i)))
  let P (x : Point I) := ∀ l, R x (Y l)
  have guard : Fractions.Guard p P :=
    Fractions.all (L := fun l x => R x (Y l)) (fun _ => data.guard _)
  have frac (l) : Fractions.On p P (fun x => F x l) :=
    Fractions.restrict (data.formula _) (fun _ h => h l)
  have safe : P (z j) := by
    rintro (i|i)
    · exact data.swap _ _ ((b i).property j)
    exact valid j i
  have mem (x : Roots.Domain p) (hx : P (physical x)) : F (physical x) ∈ W := by
    let u : Safe p R z := ⟨x,fun i => hx (.inr i)⟩
    obtain ⟨c,hc⟩ := rows u
    refine (mem_span_range_iff_exists_fun ℝ).mpr ⟨c,?_⟩
    funext l
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    cases l with
    | inl i => exact (hc (b i)).symm
    | inr i => exact (column data valid u b c hc i).symm
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℝ).mp
    (GramSpan.extend guard frac W mem safe)
  exact ⟨c,fun l => by simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    using (congrFun hc l).symm⟩

theorem gram (data : Data p R K) (valid : ∀ i j, R (z i) (z j))
    (fit : Separation.Fits k (fun x y : Roots.Domain p => K (physical x) (physical y))) :
    ∃ d ≤ k, ∃ w : Fin d → Roots.Domain p, Function.Injective w ∧
      ∃ A : J → Fin d → ℝ, ∀ i j,
        K (z i) (z j) = ∑ a, ∑ b, A i a * A j b * K (physical (w a)) (physical (w b)) := by
  let h (x : Safe p R z) := x.val
  obtain ⟨d,le,b,inj,rows⟩ := GramSpan.anchors (Separation.precomp fit h h)
  choose A hA using interpolate data valid b rows
  refine ⟨d,le,h ∘ b,Subtype.val_injective.comp inj,A,fun i j => ?_⟩
  have first : K (z i) (z j) = ∑ a, A i a * K (pt (b a)) (z j) := hA i (.inr j)
  rw [first]
  refine sum_congr rfl fun a _ => ?_
  have second : K (z j) (pt (b a)) = ∑ l, A j l * K (pt (b l)) (pt (b a)) :=
    hA j (.inl a)
  rw [data.symmetric,second,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [data.symmetric (pt (b l)),← mul_assoc]
  rfl

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.GramLift
