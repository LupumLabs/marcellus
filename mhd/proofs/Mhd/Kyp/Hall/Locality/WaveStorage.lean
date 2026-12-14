import Mhd.Kyp.Hall.Locality.WaveTransform
import Mhd.Kyp.Hall.Locality.Construction

/-!
# Exact block reduction for strict homogeneous storage

Assemble independent real blocks at a common rate. Conversely, compress
any physical storage to a single frequency. Off-frequency output can only
increase the penalty on this test, even for non-translation-invariant storage.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Matrix Real Mhd.HallCycle

variable {m : ℕ} [NeZero (2*m)] {l : ℝ}

namespace Waves

variable (w : Waves m)

private def storage (U : Fin (2*m) → Matrix (Fin 4) (Fin 4) ℝ) : Storage m :=
  LinearMap.toMatrix' (w.assemble.comp ((LinearMap.pi fun i =>
    (U i).toLin'.comp (LinearMap.proj i)).comp w.analyze))

private theorem action (U : Fin (2*m) → Matrix (Fin 4) (Fin 4) ℝ) (x : State m) (i) :
    w.mode (w.storage U *ᵥ x) i = U i *ᵥ w.mode x i := by
  rw [storage,← toLin'_apply,toLin'_toMatrix']
  exact congrFun (w.mode_synth (fun j => U j *ᵥ w.mode x j)) i

private theorem sum_pos (hm : 3 ≤ m) {x : State m} (hx : Live x) (hn : x ≠ 0)
    (F : Fin (2*m) → (Fin 4 → ℝ) → ℝ) (hz : ∀ i, F i 0 = 0)
    (hp : ∀ i, w.s i ≠ 0 → ∀ v, v ≠ 0 → 0 < F i v) :
    0 < ∑ i, F i (w.mode x i) := by
  have pos (i) (hi : w.mode x i ≠ 0) :=
    hp i (fun h => hi ((w.live_iff hm x).mp hx i h)) _ hi
  apply Finset.sum_pos'
  · intro i _
    by_cases e : w.mode x i = 0
    · rw [e,hz]
    exact (pos i e).le
  have ex : w.mode x ≠ 0 := by
    intro e
    apply hn
    rw [← w.synth_mode x,e]
    exact map_zero w.assemble
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ex
  exact ⟨i,Finset.mem_univ i,pos i hi⟩

private theorem admissible (hm : 3 ≤ m) {B : Storage m}
    {U : Fin (2*m) → Matrix (Fin 4) (Fin 4) ℝ}
    (act : ∀ x : State m, ∀ i, w.mode (B *ᵥ x) i = U i *ᵥ w.mode x i)
    (symm : ∀ i, w.s i ≠ 0 → (U i).IsSymm)
    (bounds : ∀ i, w.s i ≠ 0 → ∀ x : Fin 4 → ℝ, x ≠ 0 →
      (1/2:ℝ)*(x ⬝ᵥ x) < x ⬝ᵥ (U i *ᵥ x) ∧ x ⬝ᵥ (U i *ᵥ x) < 2*(x ⬝ᵥ x)) :
    Admissible B := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    apply (w.live_iff hm _).mpr
    intro i hi
    rw [act,(w.live_iff hm _).mp hx i hi,mulVec_zero]
  · intro x y hx _
    rw [w.parseval,w.parseval (B *ᵥ x)]
    apply Finset.sum_congr rfl
    intro i _
    rw [act,act]
    by_cases hi : w.s i = 0
    · rw [(w.live_iff hm _).mp hx i hi,mulVec_zero,zero_dotProduct,zero_dotProduct]
    rw [dotProduct_mulVec,← mulVec_transpose,(symm i hi).eq]
  · intro x hx hn
    have lo := w.sum_pos hm hx hn
      (fun i v => v ⬝ᵥ (U i *ᵥ v) - 1/2*(v ⬝ᵥ v)) (by simp)
      (fun i hi v hv => sub_pos.mpr (bounds i hi v hv).1)
    have hi := w.sum_pos hm hx hn
      (fun i v => 2*(v ⬝ᵥ v) - v ⬝ᵥ (U i *ᵥ v)) (by simp)
      (fun i hi v hv => sub_pos.mpr (bounds i hi v hv).2)
    rw [w.parseval,w.parseval x (B *ᵥ x)]
    simp only [act,Finset.sum_sub_distrib,← Finset.mul_sum,sub_pos] at lo hi ⊢
    exact ⟨lo,hi⟩

/-- Verify a specified matrix without changing its spatial support. -/
theorem of_action (hm : 3 ≤ m) {B : Storage m} {U : Fin (2*m) → Matrix (Fin 4) (Fin 4) ℝ}
    (act : ∀ x : State m, ∀ i, w.mode (B *ᵥ x) i = U i *ᵥ w.mode x i)
    (trial : ∀ i, w.s i ≠ 0 → ModeTrial (w.s i) l (U i)) :
    Admissible B ∧ Strict 0 l B := by
  refine ⟨w.admissible hm act (fun i hi => (trial i hi).symmetric)
    (fun i hi => (trial i hi).bounds),?_⟩
  intro x hx hn
  rw [w.performance_sum]
  simp only [act]
  exact w.sum_pos hm hx hn (fun i v => modePerformance (w.s i) l (U i) v)
    (by simp [modePerformance]) (fun i hi => (trial i hi).strict)

/-- Weak performance for a specified spatial realization. -/
theorem of_action_weak (hm : 3 ≤ m) {B : Storage m}
    {U : Fin (2*m) → Matrix (Fin 4) (Fin 4) ℝ}
    (act : ∀ x : State m, ∀ i, w.mode (B *ᵥ x) i = U i *ᵥ w.mode x i)
    (symm : ∀ i, w.s i ≠ 0 → (U i).IsSymm)
    (bounds : ∀ i, w.s i ≠ 0 → ∀ x : Fin 4 → ℝ, x ≠ 0 →
      (1/2:ℝ)*(x ⬝ᵥ x) < x ⬝ᵥ (U i *ᵥ x) ∧ x ⬝ᵥ (U i *ᵥ x) < 2*(x ⬝ᵥ x))
    (weak : ∀ i, w.s i ≠ 0 → ∀ x, 0 ≤ modePerformance (w.s i) l (U i) x) :
    Admissible B ∧ Weak 0 l B := by
  refine ⟨w.admissible hm act symm bounds,?_⟩
  intro x hx
  rw [w.performance_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [act]
  by_cases hi : w.s i = 0
  · rw [(w.live_iff hm _).mp hx i hi]
    simp [residual,modeG]
  exact weak i hi _

/-- Weak performance still permits a strict storage window on live inputs. -/
theorem lift_weak (hm : 3 ≤ m) (h : ∀ i, w.s i ≠ 0 →
    ∃ U : Matrix (Fin 4) (Fin 4) ℝ, U.IsSymm ∧
      (∀ x : Fin 4 → ℝ, x ≠ 0 → (1/2:ℝ)*(x ⬝ᵥ x) < x ⬝ᵥ (U *ᵥ x) ∧
        x ⬝ᵥ (U *ᵥ x) < 2*(x ⬝ᵥ x)) ∧ ∀ x, 0 ≤ modePerformance (w.s i) l U x) :
    ∃ B : Storage m, Admissible B ∧ Weak 0 l B := by
  choose! U symm bounds weak using h
  exact ⟨w.storage U,w.of_action_weak hm (w.action U) symm bounds weak⟩

theorem lift (hm : 3 ≤ m) (h : ∀ i, w.s i ≠ 0 → ∃ U, ModeTrial (w.s i) l U) :
    ∃ B : Storage m, Admissible B ∧ Strict 0 l B := by
  choose! U trial using h
  exact ⟨w.storage U,w.of_action hm (w.action U) trial⟩

def embed (i : Fin (2*m)) : (Fin 4 → ℝ) →ₗ[ℝ] State m :=
  w.assemble.comp (LinearMap.single ℝ (fun _ => Fin 4 → ℝ) i)

private theorem coeff_embed (i) (v : Fin 4 → ℝ) (j) :
    w.mode (w.embed i v) j = if j = i then v else 0 := by
  change w.mode (w.synth (Pi.single i v)) j = _
  rw [mode_synth,Pi.single_apply]

private theorem embed_dot (i) (v : Fin 4 → ℝ) (y : State m) :
    w.embed i v ⬝ᵥ y = v ⬝ᵥ w.mode y i := by
  rw [w.parseval]
  rw [Finset.sum_eq_single i]
  · simp [w.coeff_embed]
  · intro j _ hj; simp [w.coeff_embed,hj]
  · simp

/-- Compression to one wave. The unused output coordinates only incur
penalty, so the modal residual dominates the physical test. -/
theorem compression (hm : 3 ≤ m) {B : Storage m} (hs : LiveSymm B)
    (i) (hi : w.s i ≠ 0) (l : ℝ) :
    ∃ U : Matrix (Fin 4) (Fin 4) ℝ, U.IsSymm ∧
      (∀ v, U *ᵥ v = w.mode (B *ᵥ w.embed i v) i) ∧
      (∀ v, Live (w.embed i v)) ∧
      ∀ v, performance 0 l B (w.embed i v) ≤ modePerformance (w.s i) l U v := by
  let U := LinearMap.toMatrix' (((LinearMap.proj i).comp w.analyze).comp
    (B.toLin'.comp (w.embed i)))
  have act (v) : U *ᵥ v = w.mode (B *ᵥ w.embed i v) i := by
    unfold U
    rw [← toLin'_apply,toLin'_toMatrix']
    rfl
  have live (v) : Live (w.embed i v) := by
    apply (w.live_iff hm _).mpr
    intro j hj
    rw [w.coeff_embed,if_neg (show j ≠ i by rintro rfl; contradiction)]
  refine ⟨U,?_,act,live,?_⟩
  · apply Matrix.IsSymm.ext
    intro j k
    have h := hs _ _ (live (Pi.single j 1)) (live (Pi.single k 1))
    rw [dotProduct_comm _ (w.embed _ _),w.embed_dot,w.embed_dot,← act,← act,
      single_dotProduct,single_dotProduct,mulVec_single_one,mulVec_single_one,one_mul,one_mul] at h
    exact h.symm
  intro v
  rw [w.performance_sum]
  let F := fun j => residual (w.s j) l (w.mode (w.embed i v) j)
    (w.mode (B *ᵥ w.embed i v) j)
  have rest (j) (_ : j ∈ Finset.univ) (hj : j ≠ i) : F j ≤ 0 := by
    unfold F
    rw [w.coeff_embed,if_neg hj]
    simp [residual,modeG]
    positivity
  change ∑ j, F j ≤ _
  rw [← Finset.add_sum_erase _ F (Finset.mem_univ i)]
  have hn : ∑ j ∈ Finset.univ.erase i, F j ≤ 0 := by
    exact Finset.sum_nonpos fun j hj => rest j (Finset.mem_univ j) (Finset.mem_erase.mp hj).1
  apply le_trans (add_le_of_nonpos_right hn)
  unfold F
  rw [w.coeff_embed,if_pos rfl,modePerformance,act]
  exact le_rfl

theorem compress (hm : 3 ≤ m) {B : Storage m} (hb : Admissible B) (hp : Strict 0 l B)
    (i) (hi : w.s i ≠ 0) : ∃ U, ModeTrial (w.s i) l U := by
  obtain ⟨U,hs,act,live,hp'⟩ := w.compression hm hb.symmetric i hi l
  have inj (v) (hv : v ≠ 0) : w.embed i v ≠ 0 := by
    intro e
    have h := w.coeff_embed i v i
    rw [e,if_pos rfl] at h
    exact hv (h.symm.trans (congrFun (map_zero w.analyze) i))
  refine ⟨U,hs,?_,fun v hv => (hp _ (live v) (inj v hv)).trans_le (hp' v)⟩
  · intro v hv
    have h := hb.bounds _ (live v) (inj v hv)
    rwa [w.embed_dot,w.coeff_embed,if_pos rfl,w.embed_dot,← act] at h

/-- The physical matrix may mix frequencies and need only be symmetric on
live inputs. Its existence is equivalent to independent real block tests. -/
theorem strict_iff (hm : 3 ≤ m) :
    (∃ B : Storage m, Admissible B ∧ Strict 0 l B) ↔
      ∀ i, w.s i ≠ 0 → ∃ U, ModeTrial (w.s i) l U := by
  exact ⟨fun ⟨_,hb,hp⟩ => w.compress hm hb hp,w.lift hm⟩

end Waves

theorem homogeneous_of_modes (hm : 3 ≤ m)
    (h : ∀ s : ℝ, sin (π/m) ≤ s → s ≤ 1 → ∃ U, ModeTrial s l U) :
    ∃ B : Storage m, Admissible B ∧ Strict 0 l B := by
  obtain ⟨w⟩ := waves_nonempty m
  exact w.lift hm fun i hi => h _ (w.range hm i hi).1 (w.range hm i hi).2

end
end Mhd.Kyp.Hall.Model.Cycle
