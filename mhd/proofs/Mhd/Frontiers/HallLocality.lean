import Mhd.Frontiers.HallSixLayerCommon
import Mhd.Frontiers.HallContrastClassification

/-!
# Nearest-neighbor Hall storage on the six-cycle

The symmetry domain matters. On live inputs locality alone fixes the two
same-parity entries in the compressed designs. Symmetry on all inputs
also fixes the other two entries, without any assumption of shift invariance.
-/

namespace Mhd.HallSixLayer

open Matrix RankOneKypRecoveryBounds
open HallContrast (Design Common ratio left right normalize)

noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four val_five

/-- At a site where all three input layers vanish, the output vanishes.
For a feasible map, linearity on live inputs makes this a locality test. -/
def LiveNearest (A : State → State) : Prop :=
  ∀ q, OnLive q → ∀ i : Fin 6,
    (∀ n, q n (i-1) = 0 ∧ q n i = 0 ∧ q n (i+1) = 0) → ∀ m, A q m i = 0

/-- The full-space impulse condition, in the convention of RangeTwo. -/
def RangeOne (A : State → State) : Prop :=
  ∀ i j : Fin 6, 1 < distance i j → ∀ (x : Vec) (m : Fin 4),
    A (fun n => impulse j (x n)) m i = 0

/-- Bilinear symmetry on all inputs. This forces linearity on the full space. -/
def AmbientSymm (A : State → State) : Prop :=
  ∀ q p, pair q (A p) = pair (A q) p

namespace Locality

private def channel (n : Fin 4) (f : LayerVec) : State := fun m => if m = n then f else 0
private def single (n : Fin 4) : Vec := fun m => if m = n then 1 else 0

private theorem channel_live (n : Fin 4) {f : LayerVec} (hf : Live f) :
    OnLive (channel n f) := by
  intro i
  by_cases h : i = n
  · simpa [channel, h] using hf
  · simp [channel, h, Live]

private theorem channel_pair (n : Fin 4) (f : LayerVec) (q : State) :
    pair (channel n f) q = dotProduct f (q n) := by
  unfold pair
  rw [Finset.sum_eq_single n]
  · simp [channel]
  · intro i _ hi
    simp [channel, hi]
  · simp

private theorem pair_channel (n : Fin 4) (f : LayerVec) (q : State) :
    pair q (channel n f) = dotProduct (q n) f := by
  unfold pair
  rw [Finset.sum_eq_single n]
  · simp [channel]
  · intro i _ hi
    simp [channel, hi]
  · simp

/- The odd magnetic basis vectors u and v have squared norms 6 and 2.
Their velocity partners are τw and τz. Comparing unnormalized bilinear
forms therefore introduces a factor of three. -/
private def u : LayerVec := ![0,1,0,1,0,-2]
private def v : LayerVec := ![0,1,0,-1,0,0]
private def w : LayerVec := ![-3,0,0,0,3,0]
private def z : LayerVec := ![-1,0,2,0,-1,0]
private def a₀ := Real.sqrt 6 / 6
private def b₀ := Real.sqrt 2 / 2
private def τ := ω⁻¹ / 2
private def shape (n : Fin 4) (f : LayerVec) : LayerVec :=
  if n = 0 ∨ n = 2 then f else -T f

private theorem shape_u (n : Fin 4) :
    shape n u = if n = 0 ∨ n = 2 then u else τ • w := by
  unfold shape
  split
  · rfl
  · funext i
    fin_cases i <;> norm_num [u, T, C, τ, w] <;> ring

private theorem shape_v (n : Fin 4) :
    shape n v = if n = 0 ∨ n = 2 then v else τ • z := by
  unfold shape
  split
  · rfl
  · funext i
    fin_cases i <;> norm_num [v, T, C, τ, z] <;> ring

private theorem embed_single (k n : Fin 4) (d : ℝ) (f : LayerVec)
    (hf : synth (single k) = d • f) :
    embed k (single n) = d • channel n (shape n f) := by
  have h (i : Fin 4) :
      (fun j : Fin 4 => (if j = k then single n else 0) i) =
      if i = n then single k else 0 := by
    funext j
    by_cases he : i = n <;> by_cases hj : j = k <;> simp [single, he, hj]
  have hs : synth 0 = 0 := by funext i; fin_cases i <;> simp [synth]
  have ht : T 0 = 0 := by simpa using T_smul 0 (0 : LayerVec)
  unfold embed fromModes
  rw [h, h, h, h]
  funext i
  fin_cases n <;> fin_cases i <;>
    simp [channel, shape, hf, hs, ht, T_smul]

private theorem synth_zero : synth (single 0) = a₀ • u := by
  change ![-2*a₀*single 0 1, a₀*single 0 0 + b₀*single 0 2,
    a₀*single 0 1 + b₀*single 0 3, a₀*single 0 0 - b₀*single 0 2,
    a₀*single 0 1 - b₀*single 0 3, -2*a₀*single 0 0] = _
  funext i
  fin_cases i <;> norm_num [single, u, Fin.ext_iff]; ring

private theorem synth_two : synth (single 2) = b₀ • v := by
  change ![-2*a₀*single 2 1, a₀*single 2 0 + b₀*single 2 2,
    a₀*single 2 1 + b₀*single 2 3, a₀*single 2 0 - b₀*single 2 2,
    a₀*single 2 1 - b₀*single 2 3, -2*a₀*single 2 0] = _
  funext i
  fin_cases i <;> norm_num [single, v, Fin.ext_iff]

variable {s : Bool} {c l : ℝ} {A : State → State}

private theorem smul_image (ha : Feasible s c l A) (t : ℝ) {q : State} (hq : OnLive q) :
    A (t • q) = t • A q := by
  simpa using ha.linear t 0 hq hq

private theorem entry (ha : Feasible s c l A) {k : Fin 4} {B : Mat4}
    (hb : ∀ x, compress A k x = B.mulVec x)
    (m n : Fin 4) {d : ℝ} {f : LayerVec} (hf : synth (single k) = d • f) (hl : Live f) :
    B m n = d^2 * dotProduct (shape m f) (A (channel n (shape n f)) m) := by
  have h : OnLive (channel n (shape n f)) := by
    apply channel_live
    unfold shape
    split
    · exact hl
    · exact (live_T _).neg
  have he : B m n = pair (embed k (single m)) (A (embed k (single n))) := by
    rw [embed_pair, ← compress, hb]
    simp [single, mulVec, dotProduct]
  rw [he, embed_single k m d f hf, embed_single k n d f hf, smul_image ha d h]
  rw [← channel_pair]
  simp [pair, smul_dotProduct, dotProduct_smul, Finset.mul_sum, sq,
    mul_assoc]

private theorem mix_zero (ha : Feasible s c l A) (hn : LiveNearest A) (m n : Fin 4)
    {f g : LayerVec} (hf : Live f) (hg : Live g) (b : ℝ) (i : Fin 6)
    (hz : ∀ j, j = i-1 ∨ j = i ∨ j = i+1 → f j + b*g j = 0) :
    A (channel n f) m i + b*A (channel n g) m i = 0 := by
  have hf' := channel_live n hf
  have hg' := channel_live n hg
  have hq : OnLive (channel n f + b • channel n g) := fun x => (hf' x).add ((hg' x).smul _)
  have hh := hn _ hq i (by
    intro x
    by_cases he : x = n
    · simpa [channel, he] using
        And.intro (hz _ (.inl rfl)) (And.intro (hz _ (.inr (.inl rfl))) (hz _ (.inr (.inr rfl))))
    · simp [channel, he]) m
  have he : A (channel n f + b • channel n g) = A (channel n f) + b • A (channel n g) := by
    simpa using ha.linear 1 b hf' hg'
  rw [he] at hh
  exact hh

private theorem uv_equal (ha : Feasible s c l A) (hn : LiveNearest A) (m n : Fin 4) :
    dotProduct u (A (channel n u) m) = 3 * dotProduct v (A (channel n v) m) := by
  have hu : Live u := by norm_num [u, Live]
  have hv : Live v := by norm_num [v, Live]
  have h := mix_zero ha hn m n hu hv
  have he := (ha.image _ (channel_live n hu) m).2
  have h₁ := h (-1) 1 (by
    intro j
    fin_cases j <;> norm_num [u, v, Fin.ext_iff, Fin.val_add, Fin.val_sub])
  have h₃ := h 1 3 (by
    intro j
    fin_cases j <;> norm_num [u, v, Fin.ext_iff, Fin.val_add, Fin.val_sub])
  simp [dotProduct, Fin.sum_univ_succ, u, v]
  unfold u at he h₁ h₃
  unfold v at h₁ h₃
  linarith only [he, h₁, h₃]

private theorem wz_equal (ha : Feasible s c l A) (hn : LiveNearest A) (m n : Fin 4) :
    dotProduct w (A (channel n w) m) = 3 * dotProduct z (A (channel n z) m) := by
  have hw : Live w := by norm_num [w, Live]
  have hz : Live z := by norm_num [z, Live]
  have h := mix_zero ha hn m n hw hz
  have he := (ha.image _ (channel_live n hz) m).1
  have h₀ := h (-3) 0 (by
    intro j
    fin_cases j <;> norm_num [w, z, Fin.ext_iff, Fin.val_add, Fin.val_sub])
  have h₄ := h 3 4 (by
    intro j
    fin_cases j <;> norm_num [w, z, Fin.ext_iff, Fin.val_add, Fin.val_sub])
  simp [dotProduct, Fin.sum_univ_succ, w, z]
  unfold w at h₀ h₄
  unfold z at he h₀ h₄
  linarith only [he, h₀, h₄]

private theorem channel_smul (ha : Feasible s c l A) (n : Fin 4) {f : LayerVec}
    (hf : Live f) (t : ℝ) :
    A (channel n (t • f)) = t • A (channel n f) := by
  rw [← smul_image ha t (channel_live n hf)]
  congr 1
  funext i
  by_cases h : i = n <;> simp [channel, h]

private theorem compare_entry (ha : Feasible s c l A) {B D : Mat4}
    (hb : ∀ x, compress A 0 x = B.mulVec x) (hd : ∀ x, compress A 2 x = D.mulVec x)
    (m n : Fin 4)
    (he : dotProduct (shape m u) (A (channel n (shape n u)) m) =
      3 * dotProduct (shape m v) (A (channel n (shape n v)) m)) :
    B m n = D m n := by
  rw [entry ha hb m n synth_zero (by norm_num [Live, u]),
    entry ha hd m n synth_two (by norm_num [Live, v]), he, ← mul_assoc]
  congr 1
  unfold a₀ b₀
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem impulse_pair (m : Fin 4) (i : Fin 6) (q : State) :
    pair (channel m (impulse i 1)) q = q m i := by
  rw [channel_pair]
  simp [impulse, dotProduct]

private theorem impulse_far (hn : RangeOne A) (m n : Fin 4) {i j : Fin 6}
    (h : 1 < distance j i) : A (channel m (impulse i 1)) n j = 0 := by
  have he : channel m (impulse i 1) = fun k => impulse i (single m k) := by
    funext k r
    by_cases hkm : k = m <;> simp [impulse, channel, single, hkm]
  rw [he]
  exact hn _ _ h _ _

theorem liveNearest_of_ambient (hs : AmbientSymm A) (hn : RangeOne A) : LiveNearest A := by
  intro q _ i h m
  rw [← impulse_pair m i (A q), hs]
  apply Finset.sum_eq_zero
  intro n _
  unfold dotProduct
  apply Finset.sum_eq_zero
  intro j _
  have hcase : ∀ i j : Fin 6, 1 < distance j i ∨ j = i-1 ∨ j = i ∨ j = i+1 := by decide
  rcases hcase i j with ht | rfl | rfl | rfl
  · rw [impulse_far hn m n ht, zero_mul]
  · rw [(h n).1, mul_zero]
  · rw [(h n).2.1, mul_zero]
  · rw [(h n).2.2, mul_zero]

/-- The mixed comparison needs both a row-sum identity (hr) and a
column-sum identity (hc). Symmetry on live data alone gives only hc. -/
private theorem mixed_equal (ha : Feasible s c l A) (hs : AmbientSymm A) (hn : RangeOne A)
    (m n : Fin 4) :
    dotProduct u (A (channel n w) m) = 3 * dotProduct v (A (channel n z) m) := by
  let k : LayerVec := ![1,0,1,0,1,0]
  have hr : dotProduct v (A (channel n k) m) = 0 := by
    rw [← channel_pair, hs, pair_channel]
    exact (live_iff_perp _).mp (ha.image _ (channel_live m (f := v)
      (by norm_num [Live, v])) n) k ((kernel_iff _).mpr ⟨1,0,rfl⟩)
  have hc := (ha.image _ (channel_live n (f := w) (by norm_num [Live, w])) m).2
  have he (i : Fin 6) (f : LayerVec) :
      A (channel n f) m i = dotProduct (A (channel m (impulse i 1)) n) f := by
    rw [← impulse_pair m i (A (channel n f)), hs, pair_channel]
  have h₁ := impulse_far hn m n (i := 1) (j := 4) (by decide)
  have h₃ := impulse_far hn m n (i := 3) (j := 0) (by decide)
  have h₅ := impulse_far hn m n (i := 5) (j := 2) (by decide)
  simp [dotProduct, Fin.sum_univ_succ, u, v] at hr ⊢
  simp only [he] at hr hc ⊢
  simp [dotProduct, Fin.sum_univ_succ, w, z, k, h₁, h₃, h₅] at hr hc ⊢
  linarith only [hr, hc]

/-- The two reduced residual tests at a single multiplier. -/
def Pass (s : Bool) (p : Design) (r ε : ℝ) : Prop :=
  if s then (left p r ε).Strict ∧ (right p r ε).Strict
  else (left p r ε).Weak ∧ (right p r ε).Weak

private theorem matrix_of_mode (ha : Feasible s c l A) (hl : 0 < l) (k : Fin 4) :
    ∃ B : Mat4, (∀ x, compress A k x = B.mulVec x) ∧
      Pass s (normalize B l) (multiplier c k) (l^2)⁻¹ := by
  have hh := ha.compress k
  obtain ⟨B,hB,he⟩ := hh.matrix
  have hsym : B.IsSymm := Matrix.IsSymm.ext (fun i j => hB j i)
  refine ⟨B, he, ?_⟩
  rw [funext he] at hh
  have h := ((feasible4_iff hsym _ _ _).mp hh).2.2
  cases s
  · exact HallContrast.weak_blocks hsym hl.ne' h
  · exact HallContrast.strict_blocks hsym hl.ne' h

/-- Every genuinely local live map has matching Z and L. If the extension
is also local and symmetric then the designs agree in all four entries. -/
theorem necessary (ha : Feasible s c l A) (hl : 0 < l) (hn : LiveNearest A) :
    ∃ p q : Design, Pass s p 1 (l^2)⁻¹ ∧ Pass s q (ratio c) (l^2)⁻¹ ∧
      p.Z = q.Z ∧ p.L = q.L ∧ (AmbientSymm A → RangeOne A → p = q) := by
  obtain ⟨B,hb,hp⟩ := matrix_of_mode ha hl 0
  obtain ⟨D,hd,hq⟩ := matrix_of_mode ha hl 2
  have hw : Live w := by norm_num [Live, w]
  have hz : Live z := by norm_num [Live, z]
  have h₁ : B 0 2 = D 0 2 := by
    apply compare_entry ha hb hd
    simpa [shape_u, shape_v] using uv_equal ha hn 0 2
  have h₂ : B 1 3 = D 1 3 := by
    apply compare_entry ha hb hd
    norm_num [shape_u, shape_v, Fin.ext_iff, channel_smul ha _ hw, channel_smul ha _ hz,
      smul_dotProduct, dotProduct_smul, wz_equal ha hn]
    ring
  refine ⟨_, _, hp, hq, ?_, ?_, ?_⟩
  · simp [HallContrast.normalize, h₁]
  · simp [HallContrast.normalize, h₁, h₂]
  intro hs hr
  have hv (m n : Fin 4) (hm : m = 0 ∨ m = 2) (hn' : ¬(n = 0 ∨ n = 2)) : B m n = D m n := by
    apply compare_entry ha hb hd
    simp only [shape_u, shape_v, if_pos hm, if_neg hn', channel_smul ha _ hw,
      channel_smul ha _ hz, Pi.smul_apply, dotProduct_smul, smul_eq_mul, mixed_equal ha hs hr]
    ring
  simp [HallContrast.normalize, h₁, h₂, hv 0 1 (by decide) (by decide),
    hv 2 3 (by decide) (by decide)]

theorem common_of_ambient (ha : Feasible s c l A) (hl : 0 < l)
    (hs : AmbientSymm A) (hr : RangeOne A) : Common s c l := by
  obtain ⟨p,q,hp,hq,_,_,he⟩ := necessary ha hl (liveNearest_of_ambient hs hr)
  rw [← he hs hr] at hq
  cases s
  · exact HallContrast.sufficient_weak hl ⟨hp.1,hp.2,hq⟩
  · exact HallContrast.sufficient_strict hl ⟨hp.1,hp.2,hq⟩

theorem nearest_symmetric (x y z w : ℝ) : AmbientSymm (nearest x y z w) := by
  intro q p
  simp [pair, nearest, Fin.sum_univ_four, dotProduct_add, add_dotProduct,
    smul_dotProduct, dotProduct_smul, T_skew]
  ring

private theorem realize_common (p : Design) (hl : 0 < l)
    (hp : Pass s p 1 (l^2)⁻¹) (hq : Pass s p (ratio c) (l^2)⁻¹) :
    Feasible s c l (commonStencil p l) := by
  have hw : HallContrast.Weak p c (l^2)⁻¹ := by
    cases s
    · exact ⟨hp.1,hp.2,hq⟩
    · exact HallContrast.Strict.weak ⟨hp.1,hp.2,hq⟩
  obtain ⟨hlo,hhi⟩ := HallContrast.sparse_bounds hl.ne'
    (hw.uniform_small (inv_nonneg.mpr (sq_nonneg l)))
  have hf (r : ℝ) (h : Pass s p r (l^2)⁻¹) :
      Feasible4 s r l (HallContrast.sparse p l).mulVec := by
    refine (feasible4_iff (HallContrast.sparse_symm p l) _ _ _).mpr ⟨hlo,hhi,?_⟩
    cases s
    · exact HallContrast.sparse_posSemidef hl.ne' h.1 h.2
    · exact HallContrast.sparse_posDef hl.ne' h.1 h.2
  exact ((common_iff s c l _).mpr ⟨hf _ hp, hf _ hq⟩).congr
    (fun _ hx => commonStencil_pullback p l hx)

/-- Ambient-symmetric nearest-neighbor operators admit precisely the common
modal contrasts and rates. The coefficients may depend on the site. -/
theorem ambient_iff (s : Bool) (c l : ℝ) :
    (0 < l ∧ ∃ A, AmbientSymm A ∧ RangeOne A ∧ Feasible s c l A) ↔ Common s c l := by
  constructor
  · rintro ⟨hl,A,hs,hr,ha⟩
    exact common_of_ambient ha hl hs hr
  · intro h
    have hl := h.1
    obtain ⟨p,hp,hq⟩ : ∃ p, Pass s p 1 (l^2)⁻¹ ∧ Pass s p (ratio c) (l^2)⁻¹ := by
      cases s
      · obtain ⟨p,hp⟩ := HallContrast.necessary h
        exact ⟨p,⟨hp.1,hp.2.1⟩,hp.2.2⟩
      · obtain ⟨p,hp⟩ := HallContrast.necessary_strict h
        exact ⟨p,⟨hp.1,hp.2.1⟩,hp.2.2⟩
    exact ⟨hl, commonStencil p l, nearest_symmetric _ _ _ _, nearest_range _ _ _ _,
      realize_common p hl hp hq⟩

theorem finite_ambient_iff {c : ℝ} (hc : 0 ≤ c) (s : Bool) :
    (∃ l, 0 < l ∧ ∃ A, AmbientSymm A ∧ RangeOne A ∧ Feasible s c l A) ↔
      c < HallContrast.critical := by
  simp_rw [ambient_iff]
  cases s
  · exact HallContrast.finite_weak_iff hc
  · exact HallContrast.finite_strict_iff hc

end Locality
end
end Mhd.HallSixLayer
