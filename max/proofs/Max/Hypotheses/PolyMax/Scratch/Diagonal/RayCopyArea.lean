import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyPath
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldBuy

/-! # One fixed unpaid region for all prescribed scales

Use the full compact square of directions to choose the inputs. On its
interior, integrate distinct reached positions with full angular
multiplicities. Subtracting the signed and unsigned weights costs only
their polynomial price, once for the whole common region.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyArea

open Level LevelPeak RaySurface RayAtlas RayAngle RayPanels RayPartition RayReached RayIntegral
open RayCopyCover RayFoldLoss RayClusterLoss RayBudget Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m r L : ℕ} {p : Fin (n+1) → Space} {q : Fin (n+1) → ℝ} {w : Fin r → Space}

def directions := dir '' (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)

def common (p : Fin (n+1) → Space) (q : Fin (n+1) → ℝ) (L : ℕ) :=
  {x | ∀ k ≤ L, ∀ b C, x ∉ paid p q k b C}

theorem compact : IsCompact directions :=
  (isCompact_Icc.prod isCompact_Icc).image (by unfold dir; fun_prop)

theorem live : ∀ d ∈ directions, d ≠ 0 := by
  rintro _ ⟨a,_,rfl⟩
  exact RayAngle.live a

theorem closed (p : Fin (n+1) → Space) (q : Fin (n+1) → ℝ) (L : ℕ) :
    IsClosed (common p q L) := by
  simp only [common,setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ =>
      ((RayFoldZone.isOpen ..).union (RayClusterZone.isOpen ..)).isClosed_compl

theorem raw (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Loaded m L p q directions) (e : Exact p q 0 w) (A : Atlas (ends e.toSample)) :
    (m : ℝ≥0∞) ≤ n + 2 * RaySpatial.mass p q A (common p q L) := by
  obtain ⟨B⟩ := exists_atlas hp hq 0
  let S := ends e.toSample ∩ common p q L
  have b : (∫⁻ a, (m : ℝ≥0∞) * window a) ≤
      ∫⁻ a, (n : ℝ≥0∞) * window a + 2 * (number S (bearing p q) a * window a) := by
    apply lintegral_mono_ae
    filter_upwards [generic B] with a good
    by_cases ha : a ∈ square
    · have mem : dir a ∈ directions :=
        ⟨a,⟨Ioo_subset_Icc_self ha.1,Ioo_subset_Icc_self ha.2⟩,rfl⟩
      obtain ⟨P,le,hit⟩ := RayCopyPath.positions hp hq h e mem (RayAngle.live _) good
      have sub : (P : Set Space) ⊆ S ∩ bearing p q ⁻¹' {a} := by
        intro x hx
        obtain ⟨pos,out⟩ := hit _ hx
        obtain ⟨atX,bear⟩ := (RayReached.fiber e.toSample).mpr pos
        exact ⟨⟨atX,out⟩,bear⟩
      have low : (P.card : ℝ≥0∞) ≤ number S (bearing p q) a := by
        simpa [number] using ENat.toENNReal_mono (encard_mono sub)
      have enough : (m : ℝ≥0∞) ≤ n + 2 * number S (bearing p q) a :=
        le_trans (by exact_mod_cast le) (add_le_add le_rfl (mul_le_mul_right low 2))
      simpa only [add_mul,mul_assoc] using mul_le_mul_left enough (window a)
    simp [window,ha]
  rw [lintegral_add_left (measurable_const.mul RayBudget.measurable),
    lintegral_const_mul _ RayBudget.measurable,lintegral_const_mul _ RayBudget.measurable,
    lintegral_const_mul' 2 _ (by simp),unit,mul_one,mul_one] at b
  rwa [RaySpatial.apply A (RayReached.sub e.toSample) (closed ..).measurableSet]

theorem weighted (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (net : (∑ i, q i) ≠ 0)
    (h : Loaded m L p q directions) (e : Exact p q 0 w) (A : Atlas (ends e.toSample)) :
    (m : ℝ≥0∞) ≤ n + 2 * (RayFoldBuy.base (n+1) +
      ∫⁻ x in common p q L, 1 - best p q x ∂RaySpatial.mass p q A) := by
  let μ := RaySpatial.mass p q A
  have eq : μ (common p q L) =
      (∫⁻ x in common p q L, best p q x ∂μ) +
      (∫⁻ x in common p q L, 1 - best p q x ∂μ) := by
    rw [← lintegral_add_left (RayClusterLoss.measurable ..)]
    simp_rw [add_tsub_cancel_of_le (RayClusterLoss.upper p q _)]
    rw [setLIntegral_const,one_mul]
  apply (raw hp hq h e A).trans
  rw [eq,RayFoldBuy.base,Nat.cast_add]
  exact add_le_add le_rfl (mul_le_mul_right (add_le_add
    (setLIntegral_le_lintegral _ _ |>.trans
      (estimate hp hq net (RayReached.sub e.toSample) A)) le_rfl) 2)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyArea
