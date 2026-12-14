import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate.FaceFree

/-! # The canonical Lipschitz costate of a slab (L12)

Contacts are interior times on a non-axis face. At a contact the velocity is tangent and both
rates are positive (`Geometry`), so the costate must equal `M` near it. On each component of the
complement of the contact set (a face-free gap of the reduced polygon) the face-free step I3
gives a primitive of `f`; the largest admissible constant (`level`) is taken. The glued function
is Lipschitz by `lipschitz_glue_len`, and extends to the closed slab.

The density on a non-axis face is the normal component of `M' - f` at its contacts; the local
normal residual (L9) and the normal cone at a contact (`normalCone_single`) show that the sum of
the densities times the normals is `M' - f` there. No measure compactness is used.
-/

open Set MeasureTheory Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate

open PotentialLower (Coord dot)

noncomputable section

/-- Interior times of contact with a non-axis face. -/
def contact {p : ℕ} (n : Fin p → Coord) (c : Fin p → ℝ) (h : ℝ) (r : ℝ → Coord) : Set ℝ :=
  {t | t ∈ Ioo 0 h ∧ ∃ j, ¬ Axis (n j) ∧ dot (n j) (r t) = c j}

open Classical in
/-- The canonical face density: at an interior contact with the non-axis face `j`, the normal
component `n j · (M' - f) / |n j|²`; zero otherwise, in particular on every axis face. -/
def density {p : ℕ} (n : Fin p → Coord) (c : Fin p → ℝ) (h : ℝ) (r M f : ℝ → Coord)
    (j : Fin p) (t : ℝ) : ℝ :=
  if t ∈ Ioo 0 h ∧ ¬ Axis (n j) ∧ dot (n j) (r t) = c j then
    dot (n j) (deriv M t - f t) / dot (n j) (n j) else 0

/-- Premises of the construction, bundled for the internal lemmas; the headline theorem
`canonical_costate` lists them one by one. -/
structure Premises {p : ℕ} (n : Fin p → Coord) (c : Fin p → ℝ) (h B F Mmax : ℝ)
    (r v M f : ℝ → Coord) : Prop where
  pos : 0 < h
  slater : ∃ x₀, ∀ j, ¬ Axis (n j) → dot (n j) x₀ < c j
  simple : ∀ j k, j ≠ k → ¬ Axis (n j) → ¬ Axis (n k) →
    (n j).1 * (n k).2 = (n j).2 * (n k).1 → dot (n j) (n k) < 0
  r_cont : ContinuousOn r (Icc 0 h)
  r_deriv : ∀ t ∈ Ioo 0 h, HasDerivAt r (v t) t
  r_mem : ∀ t ∈ Icc 0 h, r t ∈ polygon n c
  v_cont : ContinuousOn v (Icc 0 h)
  v_cone : ∀ t ∈ Icc 0 h, 0 ≤ (v t).1 ∧ 0 ≤ (v t).2
  v_ne : ∀ t ∈ Ioo 0 h, v t ≠ 0
  M_lip : ∀ s ∈ Icc 0 h, ∀ t ∈ Icc 0 h, len (M t - M s) ≤ B * |t - s|
  M_bound : ∀ t ∈ Icc 0 h, |(M t).1| ≤ Mmax ∧ |(M t).2| ≤ Mmax
  f_cont : ContinuousOn f (Icc 0 h)
  f_bound : ∀ t ∈ Icc 0 h, len (f t) ≤ F
  F_le : F ≤ B
  transfer : ∀ I ⊆ Ioo 0 h, IsOpen I → I.OrdConnected →
    (∀ t ∈ I, ∀ j, ¬ Axis (n j) → dot (n j) (r t) < c j) → ∀ t₀ ∈ I,
      Transfer I (fun t => (M t).1 - (primitive f t₀ t).1) (fun t => (v t).1) ∧
      Transfer I (fun t => (M t).2 - (primitive f t₀ t).2) (fun t => (v t).2)
  residual : ∀ U ⊆ Ioo 0 h, IsOpen U → ∀ γ > 0, (∀ t ∈ U, γ ≤ (v t).1 ∧ γ ≤ (v t).2) →
    ∀ᵐ t, t ∈ U → deriv M t - f t ∈ normalCone (polygon n c) (r t)
  faceFree : FaceFreeCostate

theorem cone_self (M v : Coord) : Cone M v M := by
  simp [Cone]

theorem cone_eq_of_pos {M v P : Coord} (hc : Cone M v P) (h1 : 0 < v.1) (h2 : 0 < v.2) :
    P = M := by
  obtain ⟨-, -, e1, e2⟩ := hc
  have a := (mul_eq_zero.1 e1).resolve_left h1.ne'
  have b := (mul_eq_zero.1 e2).resolve_left h2.ne'
  exact Prod.ext (by linarith) (by linarith)

theorem lipschitzOnWith_of_len {g : ℝ → Coord} {S : Set ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ s ∈ S, ∀ t ∈ S, len (g t - g s) ≤ B * |t - s|) : LipschitzOnWith B.toNNReal g S :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [Real.coe_toNNReal _ hB, Real.dist_eq]
    exact (dist_le_len _ _).trans (hg y hy x hx)

/-- The length of a derivative is at most a Lipschitz constant on a neighbourhood. -/
theorem len_deriv_le {g : ℝ → Coord} {S : Set ℝ} {B t : ℝ} (hS : S ∈ 𝓝 t) (hB : 0 ≤ B)
    (hg : ∀ s ∈ S, ∀ u ∈ S, len (g u - g s) ≤ B * |u - s|) (hd : DifferentiableAt ℝ g t) :
    len (deriv g t) ≤ B := by
  refine len_le_of_dot hB fun e => ?_
  have hderiv : HasDerivAt (fun s => dot e (g s)) (dot e (deriv g t)) t :=
    hasDerivAt_dot hd.hasDerivAt e
  have hlip : LipschitzOnWith (len e * B).toNNReal (fun s => dot e (g s)) S := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ (mul_nonneg (len_nonneg e) hB), Real.dist_eq, Real.dist_eq,
      ← dot_sub_right, mul_assoc]
    exact (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left (hg y hy x hx) (len_nonneg e))
  have := norm_deriv_le_of_lipschitzOn hS hlip
  rw [hderiv.deriv, Real.norm_eq_abs, Real.coe_toNNReal _ (mul_nonneg (len_nonneg e) hB)] at this
  exact (le_abs_self _).trans this

namespace Premises

variable {p : ℕ} {n : Fin p → Coord} {c : Fin p → ℝ} {h B F Mmax : ℝ} {r v M f : ℝ → Coord}

theorem B_nonneg (H : Premises n c h B F Mmax r v M f) : 0 ≤ B := by
  have := (len_nonneg _).trans (H.M_lip 0 ⟨le_rfl, H.pos.le⟩ h ⟨H.pos.le, le_rfl⟩)
  rw [sub_zero, abs_of_pos H.pos] at this
  exact (mul_nonneg_iff_of_pos_right H.pos).1 this

theorem F_nonneg (H : Premises n c h B F Mmax r v M f) : 0 ≤ F :=
  (len_nonneg _).trans (H.f_bound 0 ⟨le_rfl, H.pos.le⟩)

theorem M_cont (H : Premises n c h B F Mmax r v M f) : ContinuousOn M (Icc 0 h) :=
  (lipschitzOnWith_of_len H.B_nonneg H.M_lip).continuousOn

/-- The primitive based at `0`. -/
abbrev Φ (f : ℝ → Coord) : ℝ → Coord := primitive f 0

theorem Φ_sub (H : Premises n c h B F Mmax r v M f) {s t : ℝ} (hs : s ∈ Icc 0 h)
    (ht : t ∈ Icc 0 h) : Φ f t - Φ f s = primitive f s t :=
  primitive_sub ordConnected_Icc H.f_cont ⟨le_rfl, H.pos.le⟩ hs ht

theorem len_Φ (H : Premises n c h B F Mmax r v M f) {s t : ℝ} (hs : s ∈ Icc 0 h)
    (ht : t ∈ Icc 0 h) : len (Φ f t - Φ f s) ≤ F * |t - s| := by
  rw [H.Φ_sub hs ht]
  exact len_primitive_le ordConnected_Icc H.f_cont H.f_bound hs ht

/-- Closed-slab contact times with a non-axis face. -/
def closedContact (n : Fin p → Coord) (c : Fin p → ℝ) (h : ℝ) (r : ℝ → Coord) : Set ℝ :=
  {t | t ∈ Icc 0 h ∧ ∃ j, ¬ Axis (n j) ∧ dot (n j) (r t) = c j}

theorem isClosed_closedContact (H : Premises n c h B F Mmax r v M f) :
    IsClosed (closedContact n c h r) := by
  have e : closedContact n c h r =
      ⋃ j, {t | t ∈ Icc 0 h ∧ ¬ Axis (n j) ∧ dot (n j) (r t) = c j} := by
    ext t; simp only [closedContact, mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨ht, j, hj, hc⟩; exact ⟨j, ht, hj, hc⟩
    · rintro ⟨j, ht, hj, hc⟩; exact ⟨ht, j, hj, hc⟩
  rw [e]
  refine isClosed_iUnion_of_finite fun j => ?_
  by_cases hj : Axis (n j)
  · simp [hj]
  · have e' : {t | t ∈ Icc 0 h ∧ ¬ Axis (n j) ∧ dot (n j) (r t) = c j} =
        Icc 0 h ∩ (fun t => dot (n j) (r t)) ⁻¹' {c j} := by
      ext t; simp [hj]
    rw [e']
    have hcont : ContinuousOn (fun t => dot (n j) (r t)) (Icc 0 h) := by
      simp only [dot]
      exact (continuousOn_const.mul H.r_cont.fst).add (continuousOn_const.mul H.r_cont.snd)
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton

/-- The face-free part of the open slab. -/
def gaps (n : Fin p → Coord) (c : Fin p → ℝ) (h : ℝ) (r : ℝ → Coord) : Set ℝ :=
  Ioo 0 h \ closedContact n c h r

theorem isOpen_gaps (H : Premises n c h B F Mmax r v M f) : IsOpen (gaps n c h r) :=
  isOpen_Ioo.sdiff H.isClosed_closedContact

theorem mem_contact_iff {t : ℝ} (ht : t ∈ Ioo 0 h) :
    t ∈ contact n c h r ↔ t ∈ closedContact n c h r :=
  ⟨fun hc => ⟨Ioo_subset_Icc_self ht, hc.2⟩, fun hc => ⟨ht, hc.2⟩⟩

theorem not_mem_gaps {t : ℝ} (ht : t ∈ Ioo 0 h) :
    t ∉ gaps n c h r ↔ t ∈ contact n c h r := by
  rw [mem_contact_iff ht]; simp [gaps, ht]

theorem face_free (H : Premises n c h B F Mmax r v M f) {t : ℝ} (ht : t ∈ gaps n c h r) :
    ∀ j, ¬ Axis (n j) → dot (n j) (r t) < c j := by
  intro j hj
  refine lt_of_le_of_ne (H.r_mem t (Ioo_subset_Icc_self ht.1) j) fun he => ht.2 ?_
  exact ⟨Ioo_subset_Icc_self ht.1, j, hj, he⟩

/-- At an interior time every active normal is tangent to the velocity. -/
theorem tangent (H : Premises n c h B F Mmax r v M f) {t : ℝ} (ht : t ∈ Ioo 0 h) {k : Fin p}
    (hk : dot (n k) (r t) = c k) : dot (n k) (v t) = 0 :=
  tangent_of_isLocalMax (H.r_deriv t ht)
    (isLocalMax_of_contact ht (fun s hs => H.r_mem s hs k) hk)

theorem rates_pos (H : Premises n c h B F Mmax r v M f) {t : ℝ} (ht : t ∈ contact n c h r) :
    0 < (v t).1 ∧ 0 < (v t).2 := by
  obtain ⟨ht, j, hj, hc⟩ := ht
  obtain ⟨-, h1, h2⟩ := rates_pos_of_contact hj (H.v_cone t (Ioo_subset_Icc_self ht))
    (H.v_ne t ht) (H.tangent ht hc)
  exact ⟨h1, h2⟩

theorem eventually_rates_pos (H : Premises n c h B F Mmax r v M f) {t : ℝ}
    (ht : t ∈ contact n c h r) : ∀ᶠ s in 𝓝 t, 0 < (v s).1 ∧ 0 < (v s).2 := by
  have hcont : ContinuousAt v t := H.v_cont.continuousAt (Icc_mem_nhds ht.1.1 ht.1.2)
  obtain ⟨h1, h2⟩ := H.rates_pos ht
  exact (continuousAt_const.eventually_lt hcont.fst h1).and
    (continuousAt_const.eventually_lt hcont.snd h2)

/-- The gap through `t`: its connected component in the face-free part. -/
def gap (n : Fin p → Coord) (c : Fin p → ℝ) (h : ℝ) (r : ℝ → Coord) (t : ℝ) : Set ℝ :=
  connectedComponentIn (gaps n c h r) t

theorem gap_sub {t : ℝ} : gap n c h r t ⊆ gaps n c h r := connectedComponentIn_subset _ _

theorem gap_sub_Ioo {t : ℝ} : gap n c h r t ⊆ Ioo 0 h := fun _ hs => (gap_sub hs).1

theorem gap_sub_Icc {t : ℝ} : gap n c h r t ⊆ Icc 0 h := fun _ hs =>
  Ioo_subset_Icc_self (gap_sub_Ioo hs)

theorem isOpen_gap (H : Premises n c h B F Mmax r v M f) {t : ℝ} :
    IsOpen (gap n c h r t) := H.isOpen_gaps.connectedComponentIn

theorem ordConnected_gap {t : ℝ} : (gap n c h r t).OrdConnected :=
  isPreconnected_iff_ordConnected.1 isPreconnected_connectedComponentIn

theorem gap_eq {t s : ℝ} (hs : s ∈ gap n c h r t) : gap n c h r s = gap n c h r t :=
  (connectedComponentIn_eq hs).symm

theorem mem_gap_of_Icc {s t : ℝ} (hst : s ≤ t) (hsub : Icc s t ⊆ gaps n c h r) :
    t ∈ gap n c h r s :=
  isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.2 hst) hsub (right_mem_Icc.2 hst)

/-- The cone condition holds on each gap with the largest constant. -/
theorem cone_gap (H : Premises n c h B F Mmax r v M f) {t : ℝ} (ht : t ∈ gaps n c h r) :
    ∀ s ∈ gap n c h r t, Cone (M s) (v s) (Φ f s + level M (Φ f) (gap n c h r t)) := by
  set I := gap n c h r t
  have htI : t ∈ I := mem_connectedComponentIn ht
  have hIb : Bornology.IsBounded I := (Metric.isBounded_Ioo 0 h).subset gap_sub_Ioo
  have hfree : ∀ s ∈ I, ∀ j, ¬ Axis (n j) → dot (n j) (r s) < c j :=
    fun s hs => H.face_free (gap_sub hs)
  obtain ⟨T₁, T₂⟩ := H.transfer I gap_sub_Ioo H.isOpen_gap ordConnected_gap hfree t htI
  have hMb : Bornology.IsBounded (M '' I) :=
    (isCompact_Icc.image_of_continuousOn H.M_cont).isBounded.subset (image_mono gap_sub_Icc)
  have hfb : Bornology.IsBounded (f '' I) :=
    (isCompact_Icc.image_of_continuousOn H.f_cont).isBounded.subset (image_mono gap_sub_Icc)
  obtain ⟨k, hk⟩ := H.faceFree I M f v t H.isOpen_gap ordConnected_gap hIb htI
    (H.M_cont.mono gap_sub_Icc) (H.f_cont.mono gap_sub_Icc) (H.v_cont.mono gap_sub_Icc)
    hMb hfb (fun s hs => H.v_cone s (gap_sub_Icc hs)) T₁ T₂
  have hκ : ∀ s ∈ I, Cone (M s) (v s) (Φ f s + (k - Φ f t)) := by
    intro s hs
    have e : primitive f t s + k = Φ f s + (k - Φ f t) := by
      rw [← H.Φ_sub (gap_sub_Icc htI) (gap_sub_Icc hs)]; abel
    rw [← e]; exact hk s hs
  exact (cone_level ⟨t, htI⟩ hκ fun s hs => H.v_cone s (gap_sub_Icc hs)).1

open Classical in
/-- The glued costate on the open slab: the gap primitive with the largest constant on gaps,
`M` at contacts. -/
def raw (n : Fin p → Coord) (c : Fin p → ℝ) (h : ℝ) (r M f : ℝ → Coord) (t : ℝ) : Coord :=
  if t ∈ gaps n c h r then Φ f t + level M (Φ f) (gap n c h r t) else M t

theorem raw_gap {t : ℝ} (_ht : t ∈ gaps n c h r) {s : ℝ} (hs : s ∈ gap n c h r t) :
    raw n c h r M f s = Φ f s + level M (Φ f) (gap n c h r t) := by
  rw [raw, if_pos (gap_sub hs), gap_eq hs]

theorem raw_contact {t : ℝ} (ht : t ∈ Ioo 0 h) (hc : t ∈ contact n c h r) :
    raw n c h r M f t = M t := by
  rw [raw, if_neg ((not_mem_gaps ht).2 hc)]

theorem raw_cone (H : Premises n c h B F Mmax r v M f) {t : ℝ} (ht : t ∈ Ioo 0 h) :
    Cone (M t) (v t) (raw n c h r M f t) := by
  by_cases hg : t ∈ gaps n c h r
  · rw [raw_gap hg (mem_connectedComponentIn hg)]
    exact H.cone_gap hg t (mem_connectedComponentIn hg)
  · rw [raw_contact ht ((not_mem_gaps ht).1 hg)]; exact cone_self _ _

/-- Near a contact, on the gap side, the glued costate equals `M`. -/
theorem raw_eq_M_of_pos (H : Premises n c h B F Mmax r v M f) {u : ℝ} (hu : u ∈ Ioo 0 h)
    (h1 : 0 < (v u).1) (h2 : 0 < (v u).2) : raw n c h r M f u = M u :=
  cone_eq_of_pos (H.raw_cone hu) h1 h2

theorem gap_bound (H : Premises n c h B F Mmax r v M f) {s t : ℝ} (hs : s ∈ Ioo 0 h)
    (ht : t ∈ Ioo 0 h) (hst : s ≤ t) (hfree : ∀ u ∈ Ioo s t, u ∉ closedContact n c h r) :
    len (raw n c h r M f t - raw n c h r M f s) ≤ B * (t - s) := by
  have hsI := Ioo_subset_Icc_self hs
  have htI := Ioo_subset_Icc_self ht
  have inner : ∀ u ∈ Ioo s t, u ∈ gaps n c h r := fun u hu =>
    ⟨⟨hs.1.trans hu.1, hu.2.trans ht.2⟩, hfree u hu⟩
  -- On one gap the difference is that of the primitive.
  have same : ∀ a b, a ∈ Ioo 0 h → b ∈ Ioo 0 h → a ≤ b → Icc a b ⊆ gaps n c h r →
      len (raw n c h r M f b - raw n c h r M f a) ≤ F * (b - a) := by
    intro a b ha hb hab hsub
    have haG : a ∈ gaps n c h r := hsub (left_mem_Icc.2 hab)
    rw [raw_gap haG (mem_connectedComponentIn haG), raw_gap haG (mem_gap_of_Icc hab hsub),
      add_sub_add_right_eq_sub]
    have := H.len_Φ (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb)
    rwa [abs_of_nonneg (sub_nonneg.2 hab)] at this
  by_cases hsc : s ∈ closedContact n c h r <;> by_cases htc : t ∈ closedContact n c h r
  · rw [raw_contact hs ((mem_contact_iff hs).2 hsc), raw_contact ht ((mem_contact_iff ht).2 htc)]
    have := H.M_lip s hsI t htI
    rwa [abs_of_nonneg (sub_nonneg.2 hst)] at this
  · -- Left end at a contact: pass through a nearby time with both rates positive.
    have hlt : s < t := lt_of_le_of_ne hst (by rintro rfl; exact htc hsc)
    obtain ⟨u, hpos, hu⟩ := (((H.eventually_rates_pos ((mem_contact_iff hs).2 hsc)).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hlt)).exists
    have huI : u ∈ Ioo 0 h := ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
    have hsub : Icc u t ⊆ gaps n c h r := by
      intro w hw
      rcases eq_or_lt_of_le hw.2 with rfl | hwt
      · exact ⟨ht, htc⟩
      · exact inner w ⟨hu.1.trans_le hw.1, hwt⟩
    have e1 := same u t huI ht hu.2.le hsub
    have e2 := H.M_lip s hsI u (Ioo_subset_Icc_self huI)
    rw [abs_of_nonneg (sub_nonneg.2 hu.1.le)] at e2
    rw [H.raw_eq_M_of_pos huI hpos.1 hpos.2] at e1
    rw [raw_contact hs ((mem_contact_iff hs).2 hsc)]
    calc len (raw n c h r M f t - M s)
        = len ((raw n c h r M f t - M u) + (M u - M s)) := by congr 1; abel
      _ ≤ len (raw n c h r M f t - M u) + len (M u - M s) := len_add_le _ _
      _ ≤ F * (t - u) + B * (u - s) := add_le_add e1 e2
      _ ≤ B * (t - u) + B * (u - s) := by
          have := mul_le_mul_of_nonneg_right H.F_le (sub_nonneg.2 hu.2.le); linarith
      _ = B * (t - s) := by ring
  · -- Right end at a contact.
    have hlt : s < t := lt_of_le_of_ne hst (by rintro rfl; exact hsc htc)
    obtain ⟨u, hpos, hu⟩ := (((H.eventually_rates_pos ((mem_contact_iff ht).2 htc)).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hlt)).exists
    have huI : u ∈ Ioo 0 h := ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
    have hsub : Icc s u ⊆ gaps n c h r := by
      intro w hw
      rcases eq_or_lt_of_le hw.1 with rfl | hsw
      · exact ⟨hs, hsc⟩
      · exact inner w ⟨hsw, hw.2.trans_lt hu.2⟩
    have e1 := same s u hs huI hu.1.le hsub
    have e2 := H.M_lip u (Ioo_subset_Icc_self huI) t htI
    rw [abs_of_nonneg (sub_nonneg.2 hu.2.le)] at e2
    rw [H.raw_eq_M_of_pos huI hpos.1 hpos.2] at e1
    rw [raw_contact ht ((mem_contact_iff ht).2 htc)]
    calc len (M t - raw n c h r M f s)
        = len ((M t - M u) + (M u - raw n c h r M f s)) := by congr 1; abel
      _ ≤ len (M t - M u) + len (M u - raw n c h r M f s) := len_add_le _ _
      _ ≤ B * (t - u) + F * (u - s) := add_le_add e2 e1
      _ ≤ B * (t - u) + B * (u - s) := by
          have := mul_le_mul_of_nonneg_right H.F_le (sub_nonneg.2 hu.1.le); linarith
      _ = B * (t - s) := by ring
  · have hsub : Icc s t ⊆ gaps n c h r := by
      intro w hw
      rcases eq_or_lt_of_le hw.1 with rfl | hsw
      · exact ⟨hs, hsc⟩
      rcases eq_or_lt_of_le hw.2 with rfl | hwt
      · exact ⟨ht, htc⟩
      exact inner w ⟨hsw, hwt⟩
    exact (same s t hs ht hst hsub).trans (mul_le_mul_of_nonneg_right H.F_le (by linarith))

theorem raw_lip (H : Premises n c h B F Mmax r v M f) :
    ∀ s ∈ Ioo 0 h, ∀ t ∈ Ioo 0 h,
      len (raw n c h r M f t - raw n c h r M f s) ≤ B * |t - s| := by
  intro s hs t ht
  have hsub : Icc (min s t) (max s t) ⊆ Ioo 0 h := fun w hw =>
    ⟨lt_of_lt_of_le (lt_min hs.1 ht.1) hw.1, lt_of_le_of_lt hw.2 (max_lt hs.2 ht.2)⟩
  refine lipschitz_glue_len H.isClosed_closedContact H.B_nonneg
    (fun a ha b hb => H.M_lip a (Ioo_subset_Icc_self (hsub ha)) b (Ioo_subset_Icc_self (hsub hb)))
    (fun w hw => raw_contact (hsub hw.2) ((mem_contact_iff (hsub hw.2)).2 hw.1))
    (fun a b ha hab hb hfree => H.gap_bound (hsub ⟨ha, hab.trans hb⟩)
      (hsub ⟨ha.trans hab, hb⟩) hab hfree) s ⟨min_le_left _ _, le_max_left _ _⟩ t
    ⟨min_le_right _ _, le_max_right _ _⟩

theorem raw_bound (H : Premises n c h B F Mmax r v M f) {t : ℝ} (ht : t ∈ Ioo 0 h) :
    |(raw n c h r M f t).1| ≤ Mmax + h * F ∧ |(raw n c h r M f t).2| ≤ Mmax + h * F := by
  have hhF : 0 ≤ h * F := mul_nonneg H.pos.le H.F_nonneg
  by_cases hg : t ∈ gaps n c h r
  · rw [raw_gap hg (mem_connectedComponentIn hg)]
    set I := gap n c h r t
    have htI : t ∈ I := mem_connectedComponentIn hg
    have near : ∀ s ∈ I, |(Φ f t).1 - (Φ f s).1| ≤ h * F ∧ |(Φ f t).2 - (Φ f s).2| ≤ h * F := by
      intro s hs
      have hsI := gap_sub_Ioo hs
      have hl := H.len_Φ (Ioo_subset_Icc_self hsI) (Ioo_subset_Icc_self ht)
      have hd : |t - s| ≤ h :=
        abs_sub_le_iff.2 ⟨by linarith [ht.2, hsI.1], by linarith [hsI.2, ht.1]⟩
      have hb : F * |t - s| ≤ h * F := by nlinarith [H.F_nonneg]
      exact ⟨(abs_fst_le_len _).trans (hl.trans hb), (abs_snd_le_len _).trans (hl.trans hb)⟩
    have hMt1 := abs_le.1 (H.M_bound t (Ioo_subset_Icc_self ht)).1
    have hMt2 := abs_le.1 (H.M_bound t (Ioo_subset_Icc_self ht)).2
    constructor
    · have lo : ∀ s ∈ I, -Mmax - h * F - (Φ f t).1 ≤ (M s).1 - (Φ f s).1 := by
        intro s hs
        have a := abs_le.1 (H.M_bound s (gap_sub_Icc hs)).1
        have b := abs_le.1 (near s hs).1
        linarith [a.1, b.1, b.2]
      have hbdd : BddBelow ((fun s => (M s).1 - (Φ f s).1) '' I) :=
        ⟨_, by rintro _ ⟨s, hs, rfl⟩; exact lo s hs⟩
      have up : (level M (Φ f) I).1 ≤ (M t).1 - (Φ f t).1 := csInf_le hbdd ⟨t, htI, rfl⟩
      have dn : -Mmax - h * F - (Φ f t).1 ≤ (level M (Φ f) I).1 :=
        le_csInf ⟨_, t, htI, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact lo s hs)
      simp only [Prod.fst_add]
      rw [abs_le]
      constructor <;> linarith [hMt1.2]
    · have lo : ∀ s ∈ I, -Mmax - h * F - (Φ f t).2 ≤ (M s).2 - (Φ f s).2 := by
        intro s hs
        have a := abs_le.1 (H.M_bound s (gap_sub_Icc hs)).2
        have b := abs_le.1 (near s hs).2
        linarith [a.1, b.1, b.2]
      have hbdd : BddBelow ((fun s => (M s).2 - (Φ f s).2) '' I) :=
        ⟨_, by rintro _ ⟨s, hs, rfl⟩; exact lo s hs⟩
      have up : (level M (Φ f) I).2 ≤ (M t).2 - (Φ f t).2 := csInf_le hbdd ⟨t, htI, rfl⟩
      have dn : -Mmax - h * F - (Φ f t).2 ≤ (level M (Φ f) I).2 :=
        le_csInf ⟨_, t, htI, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact lo s hs)
      simp only [Prod.snd_add]
      rw [abs_le]
      constructor <;> linarith [hMt2.2]
  · rw [raw_contact ht ((not_mem_gaps ht).1 hg)]
    have := H.M_bound t (Ioo_subset_Icc_self ht)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem raw_hasDerivAt_gap (H : Premises n c h B F Mmax r v M f) {t : ℝ}
    (hg : t ∈ gaps n c h r) : HasDerivAt (raw n c h r M f) (f t) t := by
  have htI : t ∈ Ioo 0 h := hg.1
  have hprim : HasDerivAt (primitive f t) (f t) t :=
    primitive_hasDerivAt isOpen_Ioo ordConnected_Ioo (H.f_cont.mono Ioo_subset_Icc_self) htI htI
  have heq : (fun s => primitive f t s + (Φ f t + level M (Φ f) (gap n c h r t))) =ᶠ[𝓝 t]
      raw n c h r M f := by
    filter_upwards [H.isOpen_gap.mem_nhds (mem_connectedComponentIn hg)] with s hs
    rw [raw_gap hg hs, ← H.Φ_sub (Ioo_subset_Icc_self htI) (gap_sub_Icc hs)]
    abel
  exact (hprim.add_const _).congr_of_eventuallyEq heq.symm

theorem density_axis {j : Fin p} (hj : Axis (n j)) (t : ℝ) : density n c h r M f j t = 0 := by
  simp [density, hj]

theorem density_support {j : Fin p} {t : ℝ} (hρ : density n c h r M f j t ≠ 0) :
    t ∈ Ioo 0 h ∧ ¬ Axis (n j) ∧ dot (n j) (r t) = c j := by
  by_contra hc
  exact hρ (by simp only [density, if_neg hc])

theorem density_off {t : ℝ} (ht : t ∉ contact n c h r) (j : Fin p) :
    density n c h r M f j t = 0 := by
  by_contra hρ
  obtain ⟨h1, h2, h3⟩ := density_support hρ
  exact ht ⟨h1, j, h2, h3⟩

/-- At a contact where the residual lies in the normal cone, it is a nonnegative multiple of
the single active face normal, and the densities pick out exactly that face. -/
theorem contact_structure (H : Premises n c h B F Mmax r v M f) {t : ℝ}
    (ht : t ∈ contact n c h r)
    (hres : deriv M t - f t ∈ normalCone (polygon n c) (r t)) :
    deriv M t - f t = ∑ j, density n c h r M f j t • n j ∧
      ∀ j, 0 ≤ density n c h r M f j t ∧
        density n c h r M f j t * len (n j) = (if density n c h r M f j t = 0 then 0
          else len (deriv M t - f t)) := by
  obtain ⟨htI, j₀, hj₀, hact⟩ := ht
  obtain ⟨x₀, hx₀⟩ := H.slater
  obtain ⟨μ, hμ, hres'⟩ := normalCone_single H.slater (H.r_mem t (Ioo_subset_Icc_self htI))
    (H.v_ne t htI) hj₀ hact (fun k hk => H.tangent htI hk) hres
  have hb0 : n j₀ ≠ 0 := by rintro h0; exact hj₀ (Or.inl (by rw [h0]; rfl))
  have hbb : 0 < dot (n j₀) (n j₀) := by rw [← len_sq]; exact pow_pos (len_pos hb0) 2
  have hρ₀ : density n c h r M f j₀ t = μ := by
    rw [density, if_pos ⟨htI, hj₀, hact⟩, hres', dot_smul_right, mul_div_assoc,
      div_self hbb.ne', mul_one]
  have hother : ∀ j, j ≠ j₀ → density n c h r M f j t = 0 := by
    intro j hj
    by_contra hρ
    obtain ⟨-, hjax, hjc⟩ := density_support hρ
    have hdet : (n j).1 * (n j₀).2 = (n j).2 * (n j₀).1 :=
      det_eq_zero_of_tangent (H.tangent htI hjc) (H.tangent htI hact) (H.v_ne t htI)
    have := dot_pos_of_parallel hx₀ hjax hj₀ hjc hact hdet
    exact absurd (H.simple j j₀ hj hjax hj₀ hdet) (not_lt.2 this.le)
  refine ⟨?_, fun j => ?_⟩
  · rw [Finset.sum_eq_single j₀ (fun j _ hj => by rw [hother j hj, zero_smul])
      (fun h' => absurd (Finset.mem_univ _) h'), hρ₀, hres']
  · by_cases hj : j = j₀
    · subst hj
      rw [hρ₀]
      refine ⟨hμ, ?_⟩
      split_ifs with h0
      · rw [h0, zero_mul]
      · rw [hres', len_smul, abs_of_nonneg hμ]
    · rw [hother j hj]; simp

/-- The residual sets: rates above `1/(m+1)` on the open slab. -/
def rateSet (h : ℝ) (v : ℝ → Coord) (m : ℕ) : Set ℝ :=
  {t | t ∈ Ioo 0 h ∧ 1 / ((m : ℝ) + 1) < (v t).1 ∧ 1 / ((m : ℝ) + 1) < (v t).2}

theorem isOpen_rateSet (H : Premises n c h B F Mmax r v M f) (m : ℕ) :
    IsOpen (rateSet h v m) := by
  have hc : ContinuousOn v (Ioo 0 h) := H.v_cont.mono Ioo_subset_Icc_self
  have := hc.isOpen_inter_preimage isOpen_Ioo
    ((isOpen_Ioi (a := 1 / ((m : ℝ) + 1))).prod (isOpen_Ioi (a := 1 / ((m : ℝ) + 1))))
  convert this using 1
  ext t
  simp only [rateSet, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_prod, mem_Ioi]

theorem ae_residual (H : Premises n c h B F Mmax r v M f) :
    ∀ᵐ t, t ∈ contact n c h r → deriv M t - f t ∈ normalCone (polygon n c) (r t) := by
  have hall : ∀ m : ℕ, ∀ᵐ t, t ∈ rateSet h v m →
      deriv M t - f t ∈ normalCone (polygon n c) (r t) := fun m =>
    H.residual _ (fun t ht => ht.1) (H.isOpen_rateSet m) (1 / ((m : ℝ) + 1)) (by positivity)
      fun t ht => ⟨ht.2.1.le, ht.2.2.le⟩
  filter_upwards [ae_all_iff.2 hall] with t hm hc
  obtain ⟨h1, h2⟩ := H.rates_pos hc
  obtain ⟨m, hm'⟩ := exists_nat_one_div_lt (lt_min h1 h2)
  exact hm m ⟨hc.1, hm'.trans_le (min_le_left _ _), hm'.trans_le (min_le_right _ _)⟩

theorem ae_differentiableAt_M (H : Premises n c h B F Mmax r v M f) :
    ∀ᵐ t, t ∈ Ioo 0 h → DifferentiableAt ℝ M t := by
  filter_upwards [(lipschitzOnWith_of_len H.B_nonneg H.M_lip).ae_differentiableWithinAt_of_mem_real]
    with t ht ht'
  exact (ht (Ioo_subset_Icc_self ht')).differentiableAt (Icc_mem_nhds ht'.1 ht'.2)

theorem ae_density_bound (H : Premises n c h B F Mmax r v M f) (j : Fin p) :
    ∀ᵐ t, 0 ≤ density n c h r M f j t ∧ density n c h r M f j t * len (n j) ≤ B + F := by
  filter_upwards [H.ae_differentiableAt_M, H.ae_residual] with t hdM hres
  by_cases hc : t ∈ contact n c h r
  · obtain ⟨hρ0, hρlen⟩ := (H.contact_structure hc (hres hc)).2 j
    refine ⟨hρ0, ?_⟩
    rw [hρlen]
    split_ifs
    · linarith [H.F_nonneg, H.B_nonneg]
    · have hd := len_deriv_le (Icc_mem_nhds hc.1.1 hc.1.2) H.B_nonneg H.M_lip (hdM hc.1)
      have hf := H.f_bound t (Ioo_subset_Icc_self hc.1)
      linarith [len_sub_le (deriv M t) (f t)]
  · rw [density_off hc]
    exact ⟨le_rfl, by linarith [H.F_nonneg, H.B_nonneg]⟩

/-- Each canonical density is integrable on the slab: it is measurable and bounded. -/
theorem density_integrable (H : Premises n c h B F Mmax r v M f) (j : Fin p) :
    IntervalIntegrable (density n c h r M f j) volume 0 h := by
  by_cases hj : Axis (n j)
  · have : density n c h r M f j = fun _ => 0 := funext fun t => density_axis hj t
    rw [this]; exact intervalIntegrable_const
  have hn0 : n j ≠ 0 := by rintro h0; exact hj (Or.inl (by rw [h0]; rfl))
  have hlen := len_pos hn0
  set A : Set ℝ := Ioo 0 h ∩ (Icc 0 h ∩ (fun t => dot (n j) (r t)) ⁻¹' {c j}) with hA
  have hAm : MeasurableSet A := by
    refine measurableSet_Ioo.inter (IsClosed.measurableSet ?_)
    have hcont : ContinuousOn (fun t => dot (n j) (r t)) (Icc 0 h) := by
      simp only [dot]
      exact (continuousOn_const.mul H.r_cont.fst).add (continuousOn_const.mul H.r_cont.snd)
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  set g : ℝ → ℝ := fun t => dot (n j) (deriv M t - f t) / dot (n j) (n j) with hg
  have heq : density n c h r M f j = A.indicator g := by
    funext t
    by_cases ht : t ∈ A
    · rw [Set.indicator_of_mem ht, density, if_pos ⟨ht.1, hj, ht.2.2⟩]
    · rw [Set.indicator_of_notMem ht, density, if_neg]
      rintro ⟨h1, -, h3⟩
      exact ht ⟨h1, Ioo_subset_Icc_self h1, h3⟩
  have hgm : AEStronglyMeasurable g (volume.restrict A) := by
    have hcont : Continuous fun x : Coord => dot (n j) x / dot (n j) (n j) := by
      simp only [dot]; fun_prop
    have hd : AEStronglyMeasurable (deriv M) (volume.restrict (Icc 0 h)) :=
      (measurable_deriv M).aestronglyMeasurable
    have hf : AEStronglyMeasurable f (volume.restrict (Icc 0 h)) :=
      H.f_cont.aestronglyMeasurable measurableSet_Icc
    exact (hcont.comp_aestronglyMeasurable (hd.sub hf)).mono_measure
      (Measure.restrict_mono (fun t ht => ht.2.1) le_rfl)
  have hmeas : AEStronglyMeasurable (density n c h r M f j) volume := by
    rw [heq]; exact (aestronglyMeasurable_indicator_iff hAm).2 hgm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le H.pos.le]
  refine Measure.integrableOn_of_bounded (M := (B + F) / len (n j)) measure_Ioc_lt_top.ne hmeas
    (ae_restrict_of_ae ((H.ae_density_bound j).mono fun t ht => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg ht.1, le_div_iff₀ hlen]
  exact ht.2

theorem no_contact_of_frozen (H : Premises n c h B F Mmax r v M f)
    (hfr : (∀ t ∈ Ioo 0 h, (v t).1 = 0) ∨ ∀ t ∈ Ioo 0 h, (v t).2 = 0) :
    ∀ t, t ∉ contact n c h r := fun t hc => by
  obtain ⟨h1, h2⟩ := H.rates_pos hc
  rcases hfr with hfr | hfr
  · rw [hfr t hc.1] at h1; exact lt_irrefl _ h1
  · rw [hfr t hc.1] at h2; exact lt_irrefl _ h2

/-- Without contacts the open slab is one gap. -/
theorem raw_of_no_contact (hno : ∀ t, t ∉ contact n c h r) :
    ∀ t ∈ Ioo 0 h, raw n c h r M f t = Φ f t + level M (Φ f) (Ioo 0 h) := by
  have hg : gaps n c h r = Ioo 0 h := by
    ext t
    exact ⟨fun ht => ht.1, fun ht => ⟨ht, fun hc => hno t ((mem_contact_iff ht).2 hc)⟩⟩
  intro t ht
  have htg : t ∈ gaps n c h r := hg ▸ ht
  have hgap : gap n c h r t = Ioo 0 h := by
    show connectedComponentIn (gaps n c h r) t = Ioo 0 h
    rw [hg]; exact isPreconnected_Ioo.connectedComponentIn ht
  rw [raw_gap htg (mem_connectedComponentIn htg), hgap]

end Premises

open Premises in
/-- **Canonical Lipschitz costate (L12).** For a slab path in a polygon whose non-axis faces have
a common strict point and are listed once, with continuous forward velocity nonzero inside the
slab, momentum `M` that is `B`-Lipschitz with coordinates bounded by `Mmax`, continuous force
`f` of length at most `F ≤ B`, the transfer inequality on face-free intervals, the local normal
residual (L9) and the face-free step I3, there is a costate `P`, `B`-Lipschitz on the closed
slab, with derivative `f + Σ ρ j n j` almost everywhere for the canonical densities
`ρ = density`, the cone condition on the closed slab, coordinates bounded by `Mmax + h F`, and
in each coordinate a time where `P` touches `M`; the densities vanish off contacts of their face
and on axis faces, are nonnegative with `ρ j |n j| ≤ B + F` almost everywhere, and are
integrable on the slab. -/
theorem canonical_costate {p : ℕ} (n : Fin p → Coord) (c : Fin p → ℝ) {h B F Mmax : ℝ}
    (r v M f : ℝ → Coord) (hh : 0 < h)
    (hslater : ∃ x₀, ∀ j, ¬ Axis (n j) → dot (n j) x₀ < c j)
    (hsimple : ∀ j k, j ≠ k → ¬ Axis (n j) → ¬ Axis (n k) →
      (n j).1 * (n k).2 = (n j).2 * (n k).1 → dot (n j) (n k) < 0)
    (hr_cont : ContinuousOn r (Icc 0 h)) (hr_deriv : ∀ t ∈ Ioo 0 h, HasDerivAt r (v t) t)
    (hr_mem : ∀ t ∈ Icc 0 h, r t ∈ polygon n c)
    (hv_cont : ContinuousOn v (Icc 0 h)) (hv_cone : ∀ t ∈ Icc 0 h, 0 ≤ (v t).1 ∧ 0 ≤ (v t).2)
    (hv_ne : ∀ t ∈ Ioo 0 h, v t ≠ 0)
    (hM_lip : ∀ s ∈ Icc 0 h, ∀ t ∈ Icc 0 h, len (M t - M s) ≤ B * |t - s|)
    (hM_bound : ∀ t ∈ Icc 0 h, |(M t).1| ≤ Mmax ∧ |(M t).2| ≤ Mmax)
    (hf_cont : ContinuousOn f (Icc 0 h)) (hf_bound : ∀ t ∈ Icc 0 h, len (f t) ≤ F)
    (hFB : F ≤ B)
    (htransfer : ∀ I ⊆ Ioo 0 h, IsOpen I → I.OrdConnected →
      (∀ t ∈ I, ∀ j, ¬ Axis (n j) → dot (n j) (r t) < c j) → ∀ t₀ ∈ I,
        Transfer I (fun t => (M t).1 - (primitive f t₀ t).1) (fun t => (v t).1) ∧
        Transfer I (fun t => (M t).2 - (primitive f t₀ t).2) (fun t => (v t).2))
    (hresidual : ∀ U ⊆ Ioo 0 h, IsOpen U → ∀ γ > 0, (∀ t ∈ U, γ ≤ (v t).1 ∧ γ ≤ (v t).2) →
      ∀ᵐ t, t ∈ U → deriv M t - f t ∈ normalCone (polygon n c) (r t))
    (hI3 : FaceFreeCostate) :
    ∃ P : ℝ → Coord,
      (∀ s ∈ Icc 0 h, ∀ t ∈ Icc 0 h, len (P t - P s) ≤ B * |t - s|) ∧
      (∀ᵐ t, t ∈ Ioo 0 h → HasDerivAt P (f t + ∑ j, density n c h r M f j t • n j) t) ∧
      (∀ t ∈ Icc 0 h, Cone (M t) (v t) (P t)) ∧
      (∀ t ∈ Icc 0 h, |(P t).1| ≤ Mmax + h * F ∧ |(P t).2| ≤ Mmax + h * F) ∧
      (∀ j t, density n c h r M f j t ≠ 0 → t ∈ Ioo 0 h ∧ dot (n j) (r t) = c j) ∧
      (∀ j, Axis (n j) → ∀ t, density n c h r M f j t = 0) ∧
      (∀ j, ∀ᵐ t, 0 ≤ density n c h r M f j t ∧
        density n c h r M f j t * len (n j) ≤ B + F) ∧
      (∀ j, IntervalIntegrable (density n c h r M f j) volume 0 h) ∧
      (∃ s ∈ Icc 0 h, (P s).1 = (M s).1) ∧ (∃ s ∈ Icc 0 h, (P s).2 = (M s).2) := by
  have H : Premises n c h B F Mmax r v M f := ⟨hh, hslater, hsimple, hr_cont, hr_deriv, hr_mem,
    hv_cont, hv_cone, hv_ne, hM_lip, hM_bound, hf_cont, hf_bound, hFB, htransfer, hresidual, hI3⟩
  set Q := raw n c h r M f with hQ
  have hB := H.B_nonneg
  -- Extend the coordinates from the open slab.
  have lip1 : LipschitzOnWith B.toNNReal (fun t => (Q t).1) (Ioo 0 h) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.coe_toNNReal _ hB, Real.dist_eq, Real.dist_eq]
      exact (abs_fst_le_len (Q x - Q y)).trans (H.raw_lip y hy x hx)
  have lip2 : LipschitzOnWith B.toNNReal (fun t => (Q t).2) (Ioo 0 h) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.coe_toNNReal _ hB, Real.dist_eq, Real.dist_eq]
      exact (abs_snd_le_len (Q x - Q y)).trans (H.raw_lip y hy x hx)
  obtain ⟨g₁, hg₁, e₁⟩ := lip1.extend_real
  obtain ⟨g₂, hg₂, e₂⟩ := lip2.extend_real
  set P : ℝ → Coord := fun t => (g₁ t, g₂ t) with hP
  have hPQ : ∀ t ∈ Ioo 0 h, P t = Q t := fun t ht => Prod.ext (e₁ ht).symm (e₂ ht).symm
  have hPc : Continuous P := hg₁.continuous.prodMk hg₂.continuous
  have hPQev : ∀ t ∈ Ioo 0 h, P =ᶠ[𝓝 t] Q := fun t ht =>
    eventually_of_mem (isOpen_Ioo.mem_nhds ht) hPQ
  have hMc := H.M_cont
  have Φc : ContinuousOn (Φ f) (Icc 0 h) :=
    (lipschitzOnWith_of_len H.F_nonneg fun s hs t ht => H.len_Φ hs ht).continuousOn
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_, H.ae_density_bound, H.density_integrable, ?_, ?_⟩
  · -- Lipschitz on the closed slab.
    intro s hs t ht
    refine len_le_of_dot (mul_nonneg hB (abs_nonneg _)) fun e => ?_
    have hcont : ContinuousOn (fun u => dot e (P u)) (Icc 0 h) := by
      simp only [dot]; fun_prop
    have key := lipschitz_of_Ioo hh hcont (C := len e * B) (fun a ha b hb => by
      rw [← dot_sub_right, hPQ a ha, hPQ b hb, mul_assoc]
      exact (abs_dot_le _ _).trans
        (mul_le_mul_of_nonneg_left (H.raw_lip a ha b hb) (len_nonneg e))) s hs t ht
    rw [← dot_sub_right, mul_assoc] at key
    exact (le_abs_self _).trans key
  · -- The derivative almost everywhere.
    have hdiff : ∀ᵐ t, DifferentiableAt ℝ P t := by
      filter_upwards [hg₁.ae_differentiableAt_real, hg₂.ae_differentiableAt_real] with t h1 h2
      exact h1.prodMk h2
    have hcoin : ∀ᵐ t, t ∈ contact n c h r → DifferentiableAt ℝ P t →
        DifferentiableAt ℝ M t → deriv P t = deriv M t :=
      deriv_eq_of_eqOn fun t ht => (hPQ t ht.1).trans (raw_contact ht.1 ht)
    filter_upwards [hdiff, hcoin, H.ae_differentiableAt_M, H.ae_residual] with t hd hco hdM hres ht
    by_cases hg : t ∈ gaps n c h r
    · have hz : ∑ j, density n c h r M f j t • n j = 0 :=
        Finset.sum_eq_zero fun j _ => by
          rw [density_off (fun hc => (not_mem_gaps ht).2 hc hg), zero_smul]
      rw [hz, add_zero]
      exact (H.raw_hasDerivAt_gap hg).congr_of_eventuallyEq (hPQev t ht)
    · have hc := (not_mem_gaps ht).1 hg
      have hstruct := (H.contact_structure hc (hres hc)).1
      have e : f t + ∑ j, density n c h r M f j t • n j = deriv P t := by
        rw [← hstruct, hco hc hd (hdM ht)]; abel
      rw [e]; exact hd.hasDerivAt
  · -- The cone condition on the closed slab.
    intro t ht
    have hc1 : ContinuousOn (fun u => (P u).1 - (M u).1) (Icc 0 h) :=
      hPc.fst.continuousOn.sub hMc.fst
    have hc2 : ContinuousOn (fun u => (P u).2 - (M u).2) (Icc 0 h) :=
      hPc.snd.continuousOn.sub hMc.snd
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := nonpos_of_Ioo hh hc1 (fun u hu => by
        rw [hPQ u hu]; linarith [(H.raw_cone hu).1]) t ht
      linarith
    · have := nonpos_of_Ioo hh hc2 (fun u hu => by
        rw [hPQ u hu]; linarith [(H.raw_cone hu).2.1]) t ht
      linarith
    · exact eq_zero_of_Ioo hh (H.v_cont.fst.mul hc1) (fun u hu => by
        show (v u).1 * ((P u).1 - (M u).1) = 0
        rw [hPQ u hu]; exact (H.raw_cone hu).2.2.1) t ht
    · exact eq_zero_of_Ioo hh (H.v_cont.snd.mul hc2) (fun u hu => by
        show (v u).2 * ((P u).2 - (M u).2) = 0
        rw [hPQ u hu]; exact (H.raw_cone hu).2.2.2) t ht
  · -- The coordinate bound on the closed slab.
    intro t ht
    constructor
    · have := nonpos_of_Ioo hh (g := fun u => |(P u).1| - (Mmax + h * F))
        (hPc.fst.abs.sub continuous_const).continuousOn (fun u hu => by
          show |(P u).1| - (Mmax + h * F) ≤ 0
          rw [hPQ u hu]; linarith [(H.raw_bound hu).1]) t ht
      linarith
    · have := nonpos_of_Ioo hh (g := fun u => |(P u).2| - (Mmax + h * F))
        (hPc.snd.abs.sub continuous_const).continuousOn (fun u hu => by
          show |(P u).2| - (Mmax + h * F) ≤ 0
          rw [hPQ u hu]; linarith [(H.raw_bound hu).2]) t ht
      linarith
  · intro j t hρ
    obtain ⟨h1, -, h3⟩ := density_support hρ
    exact ⟨h1, h3⟩
  · exact fun j hj t => density_axis hj t
  · -- The largest constant in the first coordinate: `P₁` touches `M₁`.
    by_cases hmv : ∃ t ∈ Ioo 0 h, 0 < (v t).1
    · obtain ⟨t, ht, hpos⟩ := hmv
      refine ⟨t, Ioo_subset_Icc_self ht, ?_⟩
      rw [hPQ t ht]
      have := (H.raw_cone ht).2.2.1
      linarith [(mul_eq_zero.1 this).resolve_left hpos.ne']
    · push Not at hmv
      have hfr : ∀ t ∈ Ioo 0 h, (v t).1 = 0 := fun t ht =>
        le_antisymm (hmv t ht) (H.v_cone t (Ioo_subset_Icc_self ht)).1
      have hraw := raw_of_no_contact (M := M) (f := f) (H.no_contact_of_frozen (Or.inl hfr))
      set H₁ : ℝ → ℝ := fun t => (M t).1 - (Φ f t).1 with hH₁
      have H₁c : ContinuousOn H₁ (Icc 0 h) := hMc.fst.sub Φc.fst
      obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hh.le) H₁c
      set ℓ := (level M (Φ f) (Ioo 0 h)).1 with hℓ
      have hbdd : BddBelow (H₁ '' Ioo 0 h) :=
        ⟨H₁ s, by rintro _ ⟨t, ht, rfl⟩; exact hmin (Ioo_subset_Icc_self ht)⟩
      have hℓ1 : H₁ s ≤ ℓ := le_csInf ((nonempty_Ioo.2 hh).image _)
        (by rintro _ ⟨t, ht, rfl⟩; exact hmin (Ioo_subset_Icc_self ht))
      have hℓ2 : ℓ ≤ H₁ s := by
        have := nonpos_of_Ioo hh (g := fun t => ℓ - H₁ t) (continuousOn_const.sub H₁c)
          (fun t ht => sub_nonpos.2 (csInf_le hbdd ⟨t, ht, rfl⟩)) s hs
        linarith
      have hzero := eq_zero_of_Ioo hh (g := fun t => (P t).1 - (M t).1 - (ℓ - H₁ t))
        ((hPc.fst.continuousOn.sub hMc.fst).sub (continuousOn_const.sub H₁c)) (fun t ht => by
          show (P t).1 - (M t).1 - (ℓ - H₁ t) = 0
          rw [hPQ t ht, hQ, hraw t ht, hℓ, hH₁]
          simp only [Prod.fst_add]; ring) s hs
      refine ⟨s, hs, ?_⟩
      linarith
  · -- The same in the second coordinate.
    by_cases hmv : ∃ t ∈ Ioo 0 h, 0 < (v t).2
    · obtain ⟨t, ht, hpos⟩ := hmv
      refine ⟨t, Ioo_subset_Icc_self ht, ?_⟩
      rw [hPQ t ht]
      have := (H.raw_cone ht).2.2.2
      linarith [(mul_eq_zero.1 this).resolve_left hpos.ne']
    · push Not at hmv
      have hfr : ∀ t ∈ Ioo 0 h, (v t).2 = 0 := fun t ht =>
        le_antisymm (hmv t ht) (H.v_cone t (Ioo_subset_Icc_self ht)).2
      have hraw := raw_of_no_contact (M := M) (f := f) (H.no_contact_of_frozen (Or.inr hfr))
      set H₂ : ℝ → ℝ := fun t => (M t).2 - (Φ f t).2 with hH₂
      have H₂c : ContinuousOn H₂ (Icc 0 h) := hMc.snd.sub Φc.snd
      obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hh.le) H₂c
      set ℓ := (level M (Φ f) (Ioo 0 h)).2 with hℓ
      have hbdd : BddBelow (H₂ '' Ioo 0 h) :=
        ⟨H₂ s, by rintro _ ⟨t, ht, rfl⟩; exact hmin (Ioo_subset_Icc_self ht)⟩
      have hℓ1 : H₂ s ≤ ℓ := le_csInf ((nonempty_Ioo.2 hh).image _)
        (by rintro _ ⟨t, ht, rfl⟩; exact hmin (Ioo_subset_Icc_self ht))
      have hℓ2 : ℓ ≤ H₂ s := by
        have := nonpos_of_Ioo hh (g := fun t => ℓ - H₂ t) (continuousOn_const.sub H₂c)
          (fun t ht => sub_nonpos.2 (csInf_le hbdd ⟨t, ht, rfl⟩)) s hs
        linarith
      have hzero := eq_zero_of_Ioo hh (g := fun t => (P t).2 - (M t).2 - (ℓ - H₂ t))
        ((hPc.snd.continuousOn.sub hMc.snd).sub (continuousOn_const.sub H₂c)) (fun t ht => by
          show (P t).2 - (M t).2 - (ℓ - H₂ t) = 0
          rw [hPQ t ht, hQ, hraw t ht, hℓ, hH₂]
          simp only [Prod.snd_add]; ring) s hs
      refine ⟨s, hs, ?_⟩
      linarith

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate
