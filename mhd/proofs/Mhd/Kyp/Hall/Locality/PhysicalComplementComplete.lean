import Mhd.Kyp.Hall.Locality.PhysicalAdjointComplement

/-!
# All four cancelling columns have unique complements

For k permitted coefficients, interpolate the desired ratios on n-k
nodes. The remaining at most k entries are forced by Lagrange tests.
This includes both absent and saturated columns.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
noncomputable section

open Polynomial Sampled Finset Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments.Exchange

variable {m R j k : ℕ} {H : Fin (m/2) → Columns}

private theorem distinct : Function.Injective (gap (m := m)) := by
  intro i j h
  apply node_injective m
  unfold gap at h
  linarith only [h]

private theorem weight_ne (i : Fin (m/2)) : topWeight m i / 4 ≠ 0 := by
  have hi := i.isLt
  have hn : m/2-1+1 = m/2 := by omega
  exact div_ne_zero (full_rule_ne_zero (fun t => (node_lt_one t).ne)
    (by rw [Fintype.card_fin]; exact hn) (topWeight_moments hn) i) (by norm_num)

/-- A difference supported on at most as many nodes as available tests vanishes. -/
theorem Annihilates.ext {a b : Fin (m/2) → ℝ}
    (ha : Annihilates m R j a) (hb : Annihilates m R j b)
    {s : Finset (Fin (m/2))} (hs : ∀ d, d < s.card → 2*d+j ≤ R)
    (he : ∀ i ∉ s, a i = b i) : a = b := by
  funext i
  by_cases hi : i ∈ s
  · let f := Lagrange.basis s (gap (m := m)) i
    have hd : 2*f.natDegree+j ≤ R := by
      apply hs
      rw [Lagrange.natDegree_basis distinct.injOn hi]
      have := card_pos.mpr ⟨i,hi⟩
      omega
    have hz : ∑ t, (a t-b t) * (4*gap (m := m) t * f.eval (gap (m := m) t)) = 0 := by
      simp only [sub_mul,sum_sub_distrib,ha f hd,hb f hd,sub_self]
    rw [sum_eq_single_of_mem i (mem_univ _),Lagrange.eval_basis_self distinct.injOn hi,
      mul_one] at hz
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
        (mul_pos (by norm_num) (gap_pos i)).ne')
    intro t _ hti
    by_cases ht : t ∈ s
    · rw [Lagrange.eval_basis_of_ne hti.symm ht,mul_zero,mul_zero]
    rw [he t ht,sub_self,zero_mul]
  exact he i hi

private theorem interpolate (k : ℕ) (z : Fin (m/2) → ℝ) :
    ∃ q : ℝ[X], (q = 0 ∨ q.natDegree+k+1 ≤ m/2) ∧
      ∃ s : Finset (Fin (m/2)), s.card ≤ k ∧
        ∀ i ∉ s, topWeight m i / 4 * q.eval (gap (m := m) i) = z i := by
  obtain ⟨s,hs⟩ := powersetCard_nonempty.mpr
    (show m/2-k ≤ (univ : Finset (Fin (m/2))).card by simp)
  have hc := (mem_powersetCard.mp hs).2
  let r i := z i / (topWeight m i / 4)
  let q := Lagrange.interpolate s (gap (m := m)) r
  refine ⟨q,?_,sᶜ,by rw [card_compl,Fintype.card_fin]; omega,fun i hi => ?_⟩
  · by_cases hz : q = 0
    · exact Or.inl hz
    have hd := (natDegree_lt_iff_degree_lt hz).mpr
      (Lagrange.degree_interpolate_lt r distinct.injOn)
    exact Or.inr (by omega)
  have hi' : i ∈ s := by simpa using hi
  rw [Lagrange.eval_interpolate_at_node _ distinct.injOn hi']
  exact mul_div_cancel₀ _ (weight_ne i)

theorem Moments.complement (hh : Moments m R H) : ∃ h : Complement m R, h.atNode = H := by
  obtain ⟨u,hu,su,cu,eu⟩ := interpolate ((R+1)/2) (fun i => (H i).u)
  obtain ⟨p,hp,sp,cp,ep⟩ := interpolate (R/2+1) (fun i => (H i).p)
  obtain ⟨w,hw,sw,cw,ew⟩ := interpolate (R/2+1) (fun i => (H i).w)
  obtain ⟨v,hv,sv,cv,ev⟩ := interpolate ((R+1)/2) (fun i => (H i).v)
  let h : Complement m R := ⟨u,p,w,v,hu,hp,hw,hv⟩
  have au := h.moments.u.ext hh.u (s := su) (by intros; omega) eu
  have ap := h.moments.p.ext hh.p (s := sp) (by intros; omega) ep
  have aw := h.moments.w.ext hh.w (s := sw) (by intros; omega) ew
  have av := h.moments.v.ext hh.v (s := sv) (by intros; omega) ev
  refine ⟨h,funext fun i => ?_⟩
  have ext (x y : Columns) (hu : x.u = y.u) (hp : x.p = y.p) (hw : x.w = y.w)
      (hv : x.v = y.v) : x = y := by
    cases x; cases y
    simp only [Columns.mk.injEq]
    exact ⟨hu,hp,hw,hv⟩
  exact ext _ _ (congrFun au i) (congrFun ap i) (congrFun aw i) (congrFun av i)

private theorem unique {p q : ℝ[X]} (hp : p = 0 ∨ p.natDegree+k+1 ≤ m/2)
    (hq : q = 0 ∨ q.natDegree+k+1 ≤ m/2)
    (he : ∀ i, topWeight m i / 4 * p.eval (gap (m := m) i) =
      topWeight m i / 4 * q.eval (gap (m := m) i)) : p = q := by
  have deg (f : ℝ[X]) (h : f = 0 ∨ f.natDegree+k+1 ≤ m/2) :
      f.degree < ↑(univ : Finset (Fin (m/2))).card := by
    rcases h with rfl|h
    · simp
    rw [card_univ,Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show f.natDegree < m/2 by omega))
  exact eq_of_degrees_lt_of_eval_index_eq _ distinct.injOn (deg p hp) (deg q hq)
    fun i _ => mul_left_cancel₀ (weight_ne i) (he i)

theorem Complement.atNode_injective :
    Function.Injective (Complement.atNode (m := m) (R := R)) := by
  intro h g he
  have hu := unique h.hu g.hu (fun i => congrArg Columns.u (congrFun he i))
  have hp := unique h.hp g.hp (fun i => congrArg Columns.p (congrFun he i))
  have hw := unique h.hw g.hw (fun i => congrArg Columns.w (congrFun he i))
  have hv := unique h.hv g.hv (fun i => congrArg Columns.v (congrFun he i))
  cases h; cases g
  simp only [Complement.mk.injEq]
  exact ⟨hu,hp,hw,hv⟩

theorem moments_iff_complement :
    Moments m R H ↔ ∃! h : Complement m R, h.atNode = H := by
  constructor
  · intro hh
    obtain ⟨h,he⟩ := hh.complement
    exact ⟨h,he,fun g hg => Complement.atNode_injective (hg.trans he.symm)⟩
  rintro ⟨h,rfl,_⟩
  exact h.moments

/-- Read the two free coordinates directly off the displayed blocks. -/
theorem displayed_inverse {y : ℝ} (hy : 0 < y) (z : Multiplier) :
    displayed y (z.adjoint y) (y*z.U.b) (y*z.V.c) = z := by
  obtain ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩ := z
  change Multiplier.mk
    ⟨y*((a+b+e-y*f)+(-b-e)+y*f)/y,y*b/y,(y*f-y*b+y*(b+c-f))/y⟩
    ⟨y*((d-a-y*e)+(a+b+e-y*f)+(1-y)*(-b-e)+y*f-y*b)/y,
      (-y*(-b-e)-y*b)/y,y*f/y⟩ = _
  simp only [Multiplier.mk.injEq,Block.mk.injEq]
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> field_simp <;> ring

theorem scaled_psd_of_displayed {y b f : ℝ} {a : Columns} (hy : 0 < y)
    (h : (displayed y a b f).PSD) : (scaled y a b f).PSD := by
  have block (P : Block) (hp : (Block.mk (P.a/y) (P.b/y) (P.c/y)).PSD) : P.PSD := by
    simp only [Block.PSD,div_pow,div_mul_div_comm,← sq,div_le_div_iff_of_pos_right
      (sq_pos_of_pos hy),le_div_iff₀ hy,zero_mul] at hp
    exact hp
  exact ⟨block _ h.1,block _ h.2⟩

theorem moments_columns_iff_tuple {Z : Fin (m/2) → Multiplier} :
    Moments m R (columns m Z) ↔ ∃ h : Complement m R, ∃ b f, h.tuple b f = Z := by
  constructor
  · intro hh
    obtain ⟨h,he⟩ := hh.complement
    refine ⟨h,fun i => gap (m := m) i * (Z i).U.b,fun i => gap (m := m) i * (Z i).V.c,?_⟩
    funext i
    rw [Complement.tuple,he]
    exact displayed_inverse (gap_pos i) (Z i)
  rintro ⟨h,b,f,rfl⟩
  rw [Complement.tuple_columns]
  exact h.moments

theorem Complement.tuple_inj {h g : Complement m R} {b f c d : Fin (m/2) → ℝ} :
    h.tuple b f = g.tuple c d ↔ h = g ∧ b = c ∧ f = d := by
  constructor
  · intro he
    refine ⟨atNode_injective ?_,funext fun i => ?_,funext fun i => ?_⟩
    · rw [← h.tuple_columns b f,he,g.tuple_columns]
    · apply (div_left_inj' (gap_pos i).ne').mp
      exact congrArg (fun z => z.U.b) (congrFun he i)
    apply (div_left_inj' (gap_pos i).ne').mp
    exact congrArg (fun z => z.V.c) (congrFun he i)
  rintro ⟨rfl,rfl,rfl⟩
  rfl

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
