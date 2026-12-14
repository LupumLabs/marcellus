import Mhd.Kyp.Hall.Locality.DefectFrontierAttainment

/-!
# The minimum local rate as the defect varies

At fixed radius the feasible contrasts form an open set. Its minimum
positive rate varies continuously there. At every excluded contrast,
all nearby feasible rates escape every finite budget. Each assertion
applies to the preserving and unrestricted live-symmetric classes separately.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.DefectFrontier
noncomputable section

open Matrix Mhd.HallCycle Filter Topology

variable {m R : ℕ} [NeZero (2*m)] {p : Prop} {c l : ℝ} {B : Storage m}

/-- A single strict storage survives joint changes in contrast and rate. -/
theorem robust (h : Strict c l B) : ∀ᶠ z in 𝓝 (c,l), Strict z.1 z.2 B := by
  have hc : Continuous fun z : (ℝ × ℝ) × State m => performance z.1.1 z.1.2 B z.2 := by
    have hf (z : (ℝ × ℝ) × State m) :
        (B *ᵥ z.2) ⬝ᵥ G z.1.1 z.2 =
          (1-z.1.1)*gain 0 B z.2 + z.1.1*gain 1 B z.2 := gain_affine _ _ _
    simp only [performance,hf]
    have h₀ : Continuous (gain 0 B) := by unfold gain; simp only [← act]; fun_prop
    have h₁ : Continuous (gain 1 B) := by unfold gain; simp only [← act]; fun_prop
    unfold supply
    fun_prop
  have good : ∀ᶠ z in 𝓝 (c,l), ∀ x ∈ unitLive m, 0 < performance z.1 z.2 B x := by
    apply (compact_unit m).eventually_forall_of_forall_eventually
    intro x hx
    exact hc.continuousAt.eventually (lt_mem_nhds (h x hx.2 (nonzero hx)))
  filter_upwards [good] with z hz
  intro x hx hn
  have hy : ‖x‖⁻¹ • x ∈ unitLive m := ⟨by simp [norm_smul,hn],(liveSpace m).smul_mem _ hx⟩
  have hp := hz _ hy
  rw [scale_performance] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

theorem open_joint (p : Prop) (R : ℕ) :
    IsOpen {z : ℝ × ℝ | ∃ B : Storage m, Local p R B ∧ Strict z.1 z.2 B} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨c,l⟩ ⟨B,hb,h⟩
  exact (robust h).mono fun _ hz => ⟨B,hb,hz⟩

private theorem stable_upper (h : l ∈ strictSet p m R c) :
    ∀ᶠ d in 𝓝 c, l ∈ strictSet p m R d := by
  obtain ⟨hl,B,hb,h⟩ := h
  have ht : Tendsto (fun d => (d,l)) (𝓝 c) (𝓝 (c,l)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact (ht.eventually (robust h)).mono fun _ hd => ⟨hl,B,hb,hd⟩

private theorem stable_lower (h : l ∉ weakSet p m R c) :
    ∀ᶠ d in 𝓝 c, l ∉ weakSet p m R d := by
  by_cases hl : 0 < l
  · have hc := (closed_joint (m := m) p R).preimage
      (show Continuous (fun d : ℝ => (d,l)) by fun_prop)
    have e := hc.isOpen_compl.mem_nhds (x := c) (fun hn => h ⟨hl,hn⟩)
    exact (eventually_mem_set.mpr e).mono fun _ hn hd => hn hd.2
  exact Eventually.of_forall fun _ hd => hl hd.1

theorem nearby (hm : 3 ≤ m) (hn : (weakSet p m R c).Nonempty) :
    ∀ᶠ d in 𝓝 c, (weakSet p m R d).Nonempty := by
  obtain ⟨l,hl,B,hb,hw⟩ := hn
  obtain ⟨D,hd,h⟩ := recover hm hb hw hl (show l < l+1 by linarith)
  have ht : l+1 ∈ strictSet p m R c := ⟨by linarith,D,hd,h⟩
  filter_upwards [stable_upper ht] with d hu
  obtain ⟨hp,A,ha,hs⟩ := hu
  exact ⟨_,hp,A,ha,hs.weak⟩

theorem open_domain (hm : 3 ≤ m) (p : Prop) (R : ℕ) :
    IsOpen {c | (weakSet p m R c).Nonempty} :=
  isOpen_iff_mem_nhds.mpr (fun _ h => nearby hm h)

/-- Continuity at every finite minimum, without a uniqueness or spectral
gap hypothesis on the optimal matrix. -/
theorem continuous_minimum (hm : 3 ≤ m) (hn : (weakSet p m R c).Nonempty) :
    ContinuousAt (fun d => sInf (weakSet p m R d)) c := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hx : a ∉ weakSet p m R c := by
      intro h
      have hh := (intervals hm hn).1.subset h
      exact ha.not_ge hh
    filter_upwards [stable_lower hx,nearby hm hn] with d hd hne
    exact lt_of_not_ge fun h => hd ((intervals hm hne).1.symm.subset h)
  intro b hb
  have hx : b ∈ strictSet p m R c := (intervals hm hn).2.symm.subset hb
  filter_upwards [stable_upper hx,nearby hm hn] with d hd hne
  exact (intervals hm hne).2.subset hd

/-- Even a sequence with independently chosen matrices cannot approach
an infeasible contrast at bounded rates. -/
theorem escape (hm : 3 ≤ m) (hn : ¬(weakSet p m R c).Nonempty) (M : ℝ) :
    ∀ᶠ d in 𝓝 c, ∀ l ∈ weakSet p m R d, M < l := by
  have hx : M ∉ weakSet p m R c := fun h => hn ⟨M,h⟩
  filter_upwards [stable_lower hx] with d hd
  intro l hl
  have h := (intervals hm (show (weakSet p m R d).Nonempty from ⟨l,hl⟩)).1
  exact lt_of_not_ge fun e => hd (h.symm.subset (le_trans (h.subset hl) e))

theorem diverges (hm : 3 ≤ m) (hn : ¬(weakSet p m R c).Nonempty) :
    Tendsto (fun d => sInf (weakSet p m R d))
      (𝓝[{d | (weakSet p m R d).Nonempty}] c) atTop := by
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [(escape hm hn M).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with d hd hne
  exact (hd _ (attained hm hne)).le

end
end Mhd.Kyp.Hall.Model.Cycle.DefectFrontier
