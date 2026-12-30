import Max.Hypotheses.PolyMax.Bidegree.Truncated.Sharp.Force

/-! # The truncated reduction with any number of spatial quadratics -/

namespace Max.Hypotheses.PolyMax.Bidegree.Truncated.Sharp

open Set

set_option autoImplicit false
noncomputable section

/-- One norm quadratic, t additional quadratics, three force rows of
degree (a,3), then m binary rows of degree (1,2). -/
def cut (t a w m h : ℕ) : ℕ :=
  2^(t+1) * ∑ k ∈ Finset.range 4, Nat.choose 3 k * a^(3-k) * 3^k * upper w m k h

private theorem cut_eq (t a w m h : ℕ) :
    cut t a w m h = 2^(t+1) * force a w m h 3 0 := by
  simp only [cut, Finset.sum_range_succ, Finset.sum_range_zero, force]
  norm_num [Nat.choose]
  ring

variable {α β ι : Type} [Fintype α] [Fintype β]
    {x h a w : ℕ}

private theorem spatial_model (u : ℝ) :
    model (α := α) (β := β) u (2,0) = (xrow u).power 2 := by
  simp [model, Row.power_zero, Row.times, Row.unit]
  rfl

private theorem Frame.quadratics [Fintype ι] {u : ι → ℝ} (p : Frame α β u)
    (inj : Function.Injective u) (enough : Fintype.card α ≤ Fintype.card ι)
    (q f v : Finset ι) (pa : 0 < a)
    (sx : Fintype.card α = p.a.card + q.card + f.card) (empty : p.b = ∅)
    (sy : Fintype.card β = v.card)
    (lo : v.card + a*f.card + q.card ≤ x) (top : x ≤ v.card + w)
    (room : 2*f.card ≤ h)
    (fresh : ∀ i ∈ q, p.free i)
    (other : ∀ i ∈ f, p.free i ∧ i ∉ q)
    (last : ∀ i ∈ v, p.free i ∧ i ∉ q ∧ i ∉ f)
    (squares : ∀ i ∈ q, model (u i) (2,0) ∈ p.rows)
    (forces : ∀ i ∈ f, model (u i) (a,3) ∈ p.rows)
    (rows : ∀ i ∈ v, model (u i) (1,2) ∈ p.rows) :
    ReducesAt p.rows (x,h) (2^q.card * force a w v.card h f.card 0) := by
  classical
  induction q using Finset.induction_on generalizing p x with
  | empty =>
    simp only [Finset.card_empty, Nat.add_zero, pow_zero, one_mul] at *
    have res := p.reduce_force (w := w) inj enough f v pa
      (by simpa [empty]) sy lo (by simpa [empty]) room le_rfl
      (fun i hi => (other i hi).1) (fun i hi => ⟨(last i hi).1,(last i hi).2.2⟩) forces rows
    simpa [empty] using res
  | @insert i q hi ih =>
    have sel := p.cards (fresh i (Finset.mem_insert_self _ _))
    have prod := squares i (Finset.mem_insert_self _ _)
    rw [spatial_model] at prod
    rw [Finset.card_insert_of_notMem hi] at sx lo ⊢
    rw [pow_succ',mul_assoc]
    apply ReducesAt.copies (a := xrow (u i)) (n := 1) (e := (x-1,h)) prod
    · simp [xrow,Prod.mk_add_mk]
      omega
    rintro ⟨y,b⟩ ⟨lx,lh⟩ ⟨ux,uh⟩
    change x-1 ≤ y at lx
    change y ≤ x at ux
    change h ≤ b at lh
    change b ≤ h at uh
    obtain rfl := le_antisymm lh uh
    refine ih (p.spatialStep i) (by omega) empty (by omega) (by omega) ?_ ?_ ?_ ?_
      (fun j hj => mem_insert_of_mem _ (forces j hj))
      (fun j hj => mem_insert_of_mem _ (rows j hj))
    · intro j hj
      exact (p.fresh (i := i) (fresh j (Finset.mem_insert_of_mem hj)) (fun e => hi (e ▸ hj))).1
    · intro j hj
      have ne : j ≠ i ∧ j ∉ q := by simpa using (other j hj).2
      exact ⟨(p.fresh (other j hj).1 ne.1).1, ne.2⟩
    · intro j hj
      have ne : j ≠ i ∧ j ∉ q := by simpa using (last j hj).2.1
      exact ⟨(p.fresh (last j hj).1 ne.1).1, ne.2,(last j hj).2.2⟩
    exact fun j hj => mem_insert_of_mem _ (squares j (Finset.mem_insert_of_mem hj))

/-- The total available spatial degree can exceed the number of binary
rows by w. The upper bound charges w only on the boundary of the ratio
degree budget. -/
theorem reduces {Q F : Type} [Fintype Q] [Fintype F] {t : ℕ}
    (hq : Fintype.card Q = t+1) (hf : Fintype.card F = 3) (ha : Fintype.card α = t+4)
    {u : (Q ⊕ F) ⊕ β → ℝ} (inj : Function.Injective u)
    (d : (Q ⊕ F) ⊕ β → Degree)
    (d0 : ∀ i, d (.inl (.inl i)) = (2,0)) (d1 : ∀ i, d (.inl (.inr i)) = (a,3))
    (d2 : ∀ i, d (.inr i) = (1,2)) (pa : 0 < a)
    (low : Fintype.card β + 3*a + (t+1) ≤ x) (top : x ≤ Fintype.card β + w) (hy : 6 ≤ h) :
    ReducesAt (range (fun i => model (α := α) (β := β) (u i) (d i)))
      (x,h) (cut t a w (Fintype.card β) h) := by
  classical
  let S := range (fun i => model (α := α) (β := β) (u i) (d i))
  let p : Frame α β u := ⟨S,∅,∅,by simp,by simp⟩
  let q := Finset.univ.image (fun i : Q => (Sum.inl (Sum.inl i) : (Q ⊕ F) ⊕ β))
  let f := Finset.univ.image (fun i : F => (Sum.inl (Sum.inr i) : (Q ⊕ F) ⊕ β))
  let v := Finset.univ.image (Sum.inr : β → (Q ⊕ F) ⊕ β)
  have qc : q.card = t+1 := by
    unfold q
    rw [Finset.card_image_of_injective _ (by intro i j eq; simpa using eq),Finset.card_univ,hq]
  have fc : f.card = 3 := by
    unfold f
    rw [Finset.card_image_of_injective _ (by intro i j eq; simpa using eq),Finset.card_univ,hf]
  have vc : v.card = Fintype.card β :=
    (Finset.card_image_of_injective _ Sum.inr_injective).trans Finset.card_univ
  have enough : Fintype.card α ≤ Fintype.card ((Q ⊕ F) ⊕ β) := by simp [ha,hq,hf]
  rw [cut_eq,← qc,← vc,← fc]
  refine p.quadratics inj enough q f v pa (by simp [p,qc,fc,ha]) rfl vc.symm
    (by simpa [vc,fc,qc,mul_comm] using low) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · simp [p,Frame.free]
  · rintro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    simp [p,q,Frame.free]
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    simp [p,q,f,Frame.free]
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨.inl (.inl j),by simp only [d0]⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨.inl (.inr j),by simp only [d1]⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact ⟨.inr j,by simp only [d2]⟩

end
end Max.Hypotheses.PolyMax.Bidegree.Truncated.Sharp
