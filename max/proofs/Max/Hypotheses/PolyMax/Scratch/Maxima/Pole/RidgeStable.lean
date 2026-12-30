import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableTransfer
import Max.Hypotheses.PolyMax.Offplane.Twin.Form

/-! # Rational reductions for S2, one near source, S1 and M

All four bounds are open in general. Their rational versions below are
equivalent to the real ones. Only the input must be rational. Each maximum
remains an actual real equilibrium with negative definite planar Hessian.

In particular a strict-side budget violation can be sought with the marks
at (1,0,0) and (-1,0,0), all other labels strictly above or below the axis,
and no nonempty balanced subset of strengths. The number of labels and
precisely the set of near positive labels can be prescribed as in the
original violation. This conclusion does not require regularity of any
unselected equilibrium or a nonzero original total charge.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStable

open Ridge RidgeFar RidgeBoxPlane RidgeStableSample RidgeStableTransfer
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l k : Fin n}
  {v e : Space} {b : ℝ}

/-- The two strict-side counts and the global count never decrease in this
sample. The selected side retains exactly its sources. -/
theorem counts (h : System p q i l v e b) :
    ∃ r : Sample n, Ready r i l ∧ {j | 0 < r.q j} = {j | 0 < q j} ∧
      near r.p r.q i up = near p q i e ∧
      (high p q i v e b).encard ≤ (high r.p r.q i normal up 0).encard ∧
      (high p q i v (-e) b).encard ≤ (high r.p r.q i normal (-up) 0).encard ∧
      {x | Maximum p q v b x}.encard ≤ {x | Maximum r.p r.q normal 0 x}.encard := by
  obtain ⟨r,hr,labels,eq,Y,inj,hy⟩ := resample h
  refine ⟨r,hr,labels,eq,?_,?_,?_⟩
  · let F : high p q i v e b → high r.p r.q i normal up 0 :=
      fun x => ⟨Y ⟨x.val,x.property.1⟩, (hy _).1, (hy _).2.1 x.property.2⟩
    exact ENat.card_le_card_of_injective (f := F) fun _ _ he =>
      Subtype.ext (Subtype.mk.inj (inj (congrArg Subtype.val he)))
  · let F : high p q i v (-e) b → high r.p r.q i normal (-up) 0 :=
      fun x => ⟨Y ⟨x.val,x.property.1⟩, (hy _).1, (hy _).2.2 x.property.2⟩
    exact ENat.card_le_card_of_injective (f := F) fun _ _ he =>
      Subtype.ext (Subtype.mk.inj (inj (congrArg Subtype.val he)))
  · let F : {x | Maximum p q v b x} → {x | Maximum r.p r.q normal 0 x} :=
      fun x => ⟨Y x, (hy x).1⟩
    exact ENat.card_le_card_of_injective (f := F) fun _ _ he => inj (congrArg Subtype.val he)

/-- Exact rational input for an S2 violation, preserving all near labels. -/
theorem violation (h : System p q i l v e b)
    (bad : (near p q i e).encard + 1 < (high p q i v e b).encard) :
    ∃ r : Sample n, Ready r i l ∧ near r.p r.q i up = near p q i e ∧
      (near r.p r.q i up).encard + 1 < (high r.p r.q i normal up 0).encard := by
  obtain ⟨r,hr,_,eq,more,_⟩ := counts h
  exact ⟨r,hr,eq,by rw [eq]; exact bad.trans_le more⟩

/-- Open S2 test with all data rational and no positive axial sites. -/
def RationalS2 : Prop :=
  ∀ {n : ℕ} {r : Sample n} {i l : Fin n}, Ready r i l →
    (high r.p r.q i normal up 0).encard ≤ (near r.p r.q i up).encard + 1

/-- It suffices to settle S2 on rational input in the standard orientation. -/
theorem s2_iff :
    (∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l : Fin n}
       {v e : Space} {b : ℝ}, System p q i l v e b →
       (high p q i v e b).encard ≤ (near p q i e).encard + 1) ↔ RationalS2 := by
  constructor
  · exact fun h _ _ _ _ hr => h (standard hr)
  intro h n p q i l v e b s
  obtain ⟨r,hr,_,eq,more,_⟩ := counts s
  exact more.trans (by rw [← eq]; exact h hr)

/-- Open one-near test over rational input, retaining the near label. -/
def RationalOneNear : Prop :=
  ∀ {n : ℕ} {r : Sample n} {i l k : Fin n}, Ready r i l →
    near r.p r.q i up = {k} → (high r.p r.q i normal up 0).encard ≤ 2

private theorem high_eq :
    high p q i v e b = {x ∈ side p i e | Maximum p q v b x} := by
  ext x
  exact and_comm

private theorem single (s : System p q i l v e b) (h : near p q i e = {k}) :
    Single p q i l k v e b := by
  have hk : 0 < q k ∧ p k ∈ side p i e := show k ∈ near p q i e by simp [h]
  have ki : k ≠ i := fun eq => s.left.not_ge (eq ▸ hk.1.le)
  have kl : k ≠ l := fun eq => s.right.not_ge (eq ▸ hk.1.le)
  refine ⟨s.toFrame,s.inj,s.left,s.right,ki,kl,s.pos,hk.2,?_⟩
  intro j ji jl jk
  apply le_of_not_gt
  intro above
  have mem : j ∈ near p q i e := ⟨s.pos j ji jl, above⟩
  exact jk (by simpa [h] using mem)

/-- The exact pole target is unchanged by restriction to rational inputs. -/
theorem one_iff : OneNear ↔ RationalOneNear := by
  constructor
  · intro h n r i l k ready eq
    rw [high_eq]
    exact h (single (standard ready) eq)
  intro h n p q i l k v e b s
  obtain ⟨r,hr,_,eq,more,_⟩ :=
    counts (show System p q i l v e b from ⟨s.toFrame,s.inj,s.left,s.right,s.pos⟩)
  rw [← high_eq]
  exact more.trans (h hr (eq.trans (sources s)))

/-- Open S1 test on rational input. The two chosen strict sides are opposite. -/
def RationalS1 : Prop :=
  ∀ {n : ℕ} {r : Sample n} {i l : Fin n}, Ready r i l →
    (high r.p r.q i normal up 0).Nonempty → (high r.p r.q i normal (-up) 0).Nonempty → False

/-- A pair of opposite maxima would persist in the same rational sample. -/
theorem s1_iff :
    (∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l : Fin n}
       {v e : Space} {b : ℝ}, System p q i l v e b →
       (high p q i v e b).Nonempty → (high p q i v (-e) b).Nonempty → False) ↔
      RationalS1 := by
  constructor
  · exact fun h _ _ _ _ hr => h (standard hr)
  intro h n p q i l v e b s hx hy
  obtain ⟨r,hr,_,_,upper,lower,_⟩ := counts s
  exact h hr (Set.encard_pos.mp ((Set.encard_pos.mpr hx).trans_le upper))
    (Set.encard_pos.mp ((Set.encard_pos.mpr hy).trans_le lower))

/-- Open global count over rational input. -/
def RationalM : Prop :=
  ∀ {n : ℕ} {r : Sample n} {i l : Fin n}, Ready r i l →
    {x | Maximum r.p r.q normal 0 x}.encard ≤ {j | 0 < r.q j}.encard

/-- No frame is needed in the real global count. -/
theorem m_iff :
    (∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l : Fin n} {v : Space} {b : ℝ},
      Function.Injective p → i ≠ l → q i < 0 → q l < 0 →
      (∀ j, j ≠ i → j ≠ l → 0 < q j) → ‖v‖ = 1 → (∀ j, ⟪v, p j⟫ = b) →
      {x | Maximum p q v b x}.encard ≤ {j | 0 < q j}.encard) ↔ RationalM := by
  constructor
  · intro h n r i l ready
    have s := standard ready
    exact h s.inj (fun eq => s.distinct (congrArg r.p eq)) s.left s.right s.pos s.unit s.level
  intro h n p q i l v b inj il left right pos unit level
  obtain ⟨e,he,tangent,perp⟩ := Offplane.Twin.exists_perp v (p l - p i)
  have s : System p q i l v e b :=
    ⟨⟨unit,level,inj.ne il,tangent,(real_inner_comm _ _).trans perp,he⟩,inj,left,right,pos⟩
  obtain ⟨r,hr,labels,_,_,_,more⟩ := counts s
  exact more.trans (by rw [← labels]; exact h hr)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStable
