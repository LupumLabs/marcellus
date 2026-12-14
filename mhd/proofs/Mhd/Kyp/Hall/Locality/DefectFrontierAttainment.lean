import Mhd.Kyp.Hall.Locality.DefectFrontier
import Mhd.Kyp.Hall.Locality.SharpRate
import Mhd.Kyp.Hall.Locality.LocalOpen

/-!
# Attainment without preservation

Observe the exchange at contrasts zero and one and both charged outputs.
The exchange at every other contrast follows by affine interpolation. Take the image of the storage family under this
linear observation map. The automatic live window bounds the scalar by
polarization. The performance inequality itself bounds the two outputs
on every bounded parameter box, including their off-live components.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.DefectFrontier
noncomputable section

open Matrix Mhd.HallCycle Filter Topology

variable {m R : ℕ} {p : Prop}

private def family (p : Prop) (m R : ℕ) : Submodule ℝ (Storage m) where
  carrier := {B | Local p R B}
  zero_mem' := by simpa using (local_one (m := m) (p := p) (R := R)).scale 0
  add_mem' := fun ha hb => Local.add ha hb
  smul_mem' := by intro t a ha; exact Local.scale ha t

private abbrev Probe (m : ℕ) := Option (Fin (2*m) ⊕ Fin (2*m))
private abbrev Data (m : ℕ) := {x : State m // Live x} → Probe m → ℝ

variable [NeZero (2*m)] {c l : ℝ} {B : Storage m}

private def observe (p : Prop) (m R : ℕ) [NeZero (2*m)] (c : ℝ) :
    family p m R →ₗ[ℝ] Data m where
  toFun A x
    | none => gain c A.val x.val
    | some (.inl i) => (A.val *ᵥ x.val) (2,i)
    | some (.inr i) => (A.val *ᵥ x.val) (3,i)
  map_add' A D := by
    funext x k
    rcases k with _|⟨i|i⟩ <;> simp [gain,add_mulVec,add_dotProduct]
  map_smul' t A := by
    funext x k
    rcases k with _|⟨i|i⟩ <;> simp [gain,smul_mulVec,smul_dotProduct]

def budget (c : ℝ) (x : State m) := x ⬝ᵥ x + G c x ⬝ᵥ G c x

theorem exchange_bound (d : ℝ) (hs : LiveSymm B) (hw : Weak c l B) {x : State m} (hx : Live x) :
    |gain d B x| ≤ budget d x := by
  have b (u : State m) (hu : Live u) :
      0 ≤ u ⬝ᵥ (B *ᵥ u) ∧ u ⬝ᵥ (B *ᵥ u) ≤ 2*(u ⬝ᵥ u) := by
    by_cases hn : u = 0
    · simp [hn]
    have h := Window.physical hw hs u hu hn
    exact ⟨le_trans (by have := Window.positive hn; positivity) h.1.le,h.2.le⟩
  have hy := Window.generator_live d x
  have a := b (x + G d x) ((liveSpace m).add_mem hx hy)
  have u := b (x - G d x) ((liveSpace m).sub_mem hx hy)
  simp only [mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,
    hs x _ hx hy,dotProduct_comm (G d x) (B *ᵥ x),dotProduct_comm (G d x) x,
    generator_orthogonal] at a u
  unfold gain budget
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,u.1,u.2]

theorem gain_affine (c : ℝ) (B : Storage m) (x : State m) :
    gain c B x = (1-c)*gain 0 B x + c*gain 1 B x := by
  have h : G c x = (1-c) • G 0 x + c • G 1 x := by
    funext ⟨k,i⟩
    fin_cases k <;> simp [G,Matrix.cons_val,H,C,coefficient]
    all_goals (try split_ifs) <;> ring
  rw [gain,h,dotProduct_add,dotProduct_smul,dotProduct_smul]
  rfl

private def bound (c M : ℝ) (x : {x : State m // Live x}) : Probe m → ℝ
  | none => budget c x.val
  | some (.inl i) => |supply x.val| + 4*M*(budget 0 x.val + budget 1 x.val) + 1 + |6/5*x.val (2,i)|
  | some (.inr i) => |supply x.val| + 4*M*(budget 0 x.val + budget 1 x.val) + 1 + |6/5*x.val (3,i)|

private theorem observed_bound (d : ℝ) {A : family p m R} (hw : Weak c l A.val)
    {M : ℝ} (hl : |l*(1-c)| ≤ M) (hr : |l*c| ≤ M) :
    observe p m R d A ∈ Set.Icc (-bound d M) (bound d M) := by
  have hs : Local p R A.val := A.property
  have e (x : {x : State m // Live x}) (k : Probe m) :
      |observe p m R d A x k| ≤ bound d M x k := by
    have e' (u t : ℝ) (ht : |t| ≤ M) : t * gain u A.val x.val ≤ M * budget u x.val := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul ht (exchange_bound u hs.symm hw x.property) (abs_nonneg _)
        ((abs_nonneg _).trans ht)
    have ha : l * gain c A.val x.val ≤ M * (budget 0 x.val + budget 1 x.val) := by
      rw [gain_affine]
      linarith only [e' 0 _ hl,e' 1 _ hr]
    have h := weak_quad hs.symm hw x.property
    rw [residual_quad c l hs.symm x.property] at h
    have h₁ (i : Fin (2*m)) :
        ((offset A.val *ᵥ x.val) (2,i))^2 + ((offset A.val *ᵥ x.val) (3,i))^2 ≤
          charge (offset A.val) x.val :=
      Finset.single_le_sum (f := fun j => ((offset A.val *ᵥ x.val) (2,j))^2 +
        ((offset A.val *ᵥ x.val) (3,j))^2) (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.mem_univ i)
    have h₂ (i : Index m) (hi : ((offset A.val *ᵥ x.val) i)^2 ≤ charge (offset A.val) x.val) :
        |(A.val *ᵥ x.val) i| ≤ |supply x.val| + 4*M*(budget 0 x.val + budget 1 x.val) + 1 + |6/5*x.val i| := by
      have hd : (offset A.val *ᵥ x.val) i = (A.val *ᵥ x.val) i - 6/5*x.val i := by
        rw [offset,add_mulVec,smul_mulVec,one_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        ring
      rw [abs_le]
      constructor <;> linarith only [h,hi,ha,hd,le_abs_self (supply x.val),
        le_abs_self (6/5*x.val i),neg_le_abs (6/5*x.val i),
        charge_nonneg (offset A.val) x.val,sq_nonneg ((offset A.val *ᵥ x.val) i + 1/2),
        sq_nonneg ((offset A.val *ᵥ x.val) i - 1/2)]
    rcases k with _|⟨i|i⟩
    · exact exchange_bound d hs.symm hw x.property
    · exact h₂ (2,i) ((le_add_of_nonneg_right (sq_nonneg _)).trans (h₁ i))
    exact h₂ (3,i) ((le_add_of_nonneg_left (sq_nonneg _)).trans (h₁ i))
  exact ⟨fun x k => (abs_le.mp (e x k)).1,fun x k => (abs_le.mp (e x k)).2⟩

/-- Closedness holds jointly in the contrast and rate. No control of
the uncharged leakage out of the live subspace is needed. -/
theorem closed_joint (p : Prop) (R : ℕ) :
    IsClosed {z : ℝ × ℝ | ∃ B : Storage m, Local p R B ∧ Weak z.1 z.2 B} := by
  apply isClosed_of_closure_subset
  rintro ⟨c,l⟩ hl
  let M := |l*(1-c)| + |l*c| + 1
  let O := (observe p m R 0).prod (observe p m R 1)
  let box (d : ℝ) := Set.Icc (-bound (m := m) d M) (bound d M)
  let K := (box 0 ×ˢ box 1) ∩ (O.range : Set (Data m × Data m))
  have hc : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right O.range.closed_of_finiteDimensional
  by_contra hn
  have bad : ∀ᶠ z in 𝓝 (c,l), ∀ f ∈ K, ∀ D : family p m R, O D = f → ¬Weak z.1 z.2 D.val := by
    apply hc.eventually_forall_of_forall_eventually
    intro f hf
    obtain ⟨A,rfl⟩ := LinearMap.mem_range.mp hf.2
    have h : ¬Weak c l A.val := fun h => hn ⟨A.val,A.property,h⟩
    unfold Weak at h
    push Not at h
    obtain ⟨x,hx,hneg⟩ := h
    let P (z : (ℝ × ℝ) × Data m × Data m) :=
      let y := z.2.1 ⟨x,hx⟩
      let w := z.2.2 ⟨x,hx⟩
      supply x + 4*z.1.2*((1-z.1.1)*y none + z.1.1*w none) - 15/4 *
        ∑ i : Fin (2*m), ((y (some (.inl i)) - 6/5*x (2,i))^2 +
                         (y (some (.inr i)) - 6/5*x (3,i))^2)
    have ht : Continuous P := by unfold P; fun_prop
    have eq (z : ℝ × ℝ) (D : family p m R) : performance z.1 z.2 D.val x = P (z,O D) := by
      rw [performance,← gain,gain_affine]
      rfl
    have hP : P ((c,l),O A) < 0 := by rw [← eq]; exact hneg
    filter_upwards [ht.continuousAt.eventually (gt_mem_nhds hP)] with z hz
    rintro D hD hw
    have he : performance z.1.1 z.1.2 D.val x < 0 := by rw [eq z.1 D,hD]; exact hz
    exact he.not_ge (hw x hx)
  have left : ∀ᶠ z in 𝓝 (c,l), |z.2*(1-z.1)| < M :=
    (show Continuous (fun z : ℝ × ℝ => |z.2*(1-z.1)|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (show |l*(1-c)| < M by unfold M; linarith [abs_nonneg (l*c)]))
  have right : ∀ᶠ z in 𝓝 (c,l), |z.2*z.1| < M :=
    (show Continuous (fun z : ℝ × ℝ => |z.2*z.1|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (show |l*c| < M by unfold M; linarith [abs_nonneg (l*(1-c))]))
  obtain ⟨z,⟨B,hB,hw⟩,hL,ha,hb⟩ := ((mem_closure_iff_frequently.mp hl).and_eventually
    (bad.and (left.and right))).exists
  let D : family p m R := ⟨B,hB⟩
  exact hL _ ⟨⟨observed_bound 0 (A := D) hw ha.le hb.le,observed_bound 1 (A := D) hw ha.le hb.le⟩,
    LinearMap.mem_range_self O D⟩ D rfl hw

theorem closed (p : Prop) (R : ℕ) (c : ℝ) :
    IsClosed {l | ∃ B : Storage m, Local p R B ∧ Weak c l B} :=
  (closed_joint (m := m) p R).preimage (show Continuous (fun l : ℝ => (c,l)) by fun_prop)

/-- At p = False the storage need only be symmetric on live inputs.
At p = True weak feasibility also gives admissibility. -/
def weakSet (p : Prop) (m R : ℕ) [NeZero (2*m)] (c : ℝ) :=
  {l : ℝ | 0 < l ∧ ∃ B : Storage m, Local p R B ∧ Weak c l B}

def strictSet (p : Prop) (m R : ℕ) [NeZero (2*m)] (c : ℝ) :=
  {l : ℝ | 0 < l ∧ ∃ B : Storage m, Local p R B ∧ Strict c l B}

theorem attained (hm : 3 ≤ m) (hn : (weakSet p m R c).Nonempty) :
    sInf (weakSet p m R c) ∈ weakSet p m R c := by
  have pos : 0 < sInf (weakSet p m R c) := by
    apply lt_of_lt_of_le (show 0 < Real.sqrt (147/32) * (m:ℝ)^2 / Real.pi^2 by positivity)
    apply le_csInf hn
    rintro l ⟨hl,B,hb,hw⟩
    exact (rate_floor hm ⟨hl,inferInstance,c,B,hb.symm,hw⟩).le
  have h := csInf_mem_closure hn ⟨0,fun _ hl => hl.1.le⟩
  exact ⟨pos,closure_minimal (fun _ hl => hl.2) (closed (m := m) p R c) h⟩

/-- At any fixed real contrast, the same alternatives hold separately for
both storage classes. Each nonempty weak rate set is a closed upper ray,
and its interior is exactly the strict rate set. The two classes need
not be assumed to have the same endpoint. -/
theorem intervals (hm : 3 ≤ m) (hn : (weakSet p m R c).Nonempty) :
    weakSet p m R c = Set.Ici (sInf (weakSet p m R c)) ∧
    strictSet p m R c = Set.Ioi (sInf (weakSet p m R c)) := by
  have ha := attained hm hn
  have above (l : ℝ) (h : sInf (weakSet p m R c) < l) : l ∈ strictSet p m R c := by
    obtain ⟨hp,B,hb,hw⟩ := ha
    exact ⟨hp.trans h,recover hm hb hw hp h⟩
  have low (l : ℝ) (h : l ∈ weakSet p m R c) : sInf (weakSet p m R c) ≤ l :=
    csInf_le ⟨0,fun _ hr => hr.1.le⟩ h
  constructor
  · ext l
    refine ⟨low l,fun h => ?_⟩
    rcases (show sInf (weakSet p m R c) ≤ l from h).eq_or_lt with rfl|h
    · exact ha
    obtain ⟨hl,B,hb,ht⟩ := above l h
    exact ⟨hl,B,hb,ht.weak⟩
  ext l
  refine ⟨?_,above l⟩
  rintro ⟨hl,B,hb,ht⟩
  obtain ⟨L,hL,hp,h⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ L in 𝓝[<] l, L ∈ Set.Iio l).and
      (((lt_mem_nhds hl).and ht.open_rate).filter_mono nhdsWithin_le_nhds)).exists
  exact (low L ⟨hp,B,hb,h.weak⟩).trans_lt hL

end
end Mhd.Kyp.Hall.Model.Cycle.DefectFrontier
