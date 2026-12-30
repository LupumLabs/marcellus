import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetTensor
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveVector

/-! # A convergent vector expansion on the whole real chart

The initial test is at the larger radius 192r. The actual chart
samples c+r·u with ‖u‖ ≤ 6. The interval of convergence is therefore
common to the sample, including its boundary and the centre.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetExpansion

open MvPolynomial Electrostatics BranchJetTensor BranchJetFrame SplitScale
open BranchFlatMoment HeightAdaptiveDecay
open BranchFormMass (size)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c : Space} {r M η : ℝ}

def ratio (p : Fin n → Space) (c : Space) (r : ℝ) := 2*n*(192*r)/gap p c

/-- Only the first n scalar axial orders at c enter the measured size M. -/
structure Controls (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (r M : ℝ) : Prop where
  off : ∀ i, c ≠ p i
  pos : 0 < r
  nonneg : 0 ≤ M
  room : 8*n*(192*r) ≤ gap p c
  initial : Initial p q c (192*r) M

theorem Controls.far (h : Controls p q c r M) : 8*(192*r) ≤ gap p c := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
  have := h.pos
  exact le_trans (by gcongr; linarith) h.room

theorem Controls.small (h : Controls p q c r M) :
    0 ≤ ratio p c r ∧ ratio p c r ≤ 1/2 := by
  have := h.pos
  have gp := gap_pos h.off
  rw [ratio,div_le_iff₀ gp]
  exact ⟨by positivity,by linarith only [h.room,gp]⟩

omit [NeZero n] in
theorem jet_form (p : Fin n → Space) (q : Fin n → ℝ) (c : Space)
    (r : ℝ) (k : ℕ) (i : Fin 3) : (jet p q c r k i).IsHomogeneous k :=
  homogeneous _ _

theorem Controls.size (h : Controls p q c r M) (k : ℕ) (i : Fin 3) :
    size (jet p q c r k i) ≤ 32^k *
      ((1/192:ℝ)^k * (8*((k:ℝ)+1)*ratio p c r^(k+1-n)*M)) := by
  have w := h.small.1
  have tp := h.pos
  have mp := h.nonneg
  apply BranchJetSphere.size_le (jet_form _ _ _ _ _ _) (by positivity)
  intro u unit
  have room : 2*n*(192*r) ≤ gap p c := by linarith only [h.room,gap_pos h.off]
  have bd := HeightAdaptiveVector.adapted h.off (by positivity) mp h.initial room k unit
  have eq : eval u (jet p q c r k i) =
      (1/192:ℝ)^k * HeightAdaptiveVector.vector p q c (192*r) k u i := by
    rw [physical h.off,HeightAdaptiveVector.vector,PiLp.smul_apply,PiLp.smul_apply,
      smul_eq_mul,smul_eq_mul,← mul_assoc,← mul_div_assoc,← mul_pow]
    ring_nf
  rw [eq,abs_mul,abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans bd

theorem series (h : Controls p q c r M) {u : Space} (short : ‖u‖ ≤ 6) (j : Fin 3) :
    HasSum (fun k => eval u (jet p q c r k j)) (field p q (c + r • u) j) := by
  obtain ⟨e,unit,eq⟩ : ∃ e : Space, ‖e‖ = 1 ∧ u = ‖u‖ • e := by
    by_cases z : u = 0
    · exact ⟨EuclideanSpace.single 0 1,by simp,by simp [z]⟩
    exact ⟨NormedSpace.normalize u,NormedSpace.norm_normalize z,
      (NormedSpace.norm_smul_normalize u).symm⟩
  have rp := h.pos
  have close : |‖u‖/192| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith
  have main := HeightAdaptiveVector.series h.off (by positivity) h.far q unit close
  have physical_eq : (‖u‖/192 * (192*r)) • e = r • u := by
    rw [show ‖u‖/192*(192*r) = r*‖u‖ by ring,mul_smul,← eq]
  rw [physical_eq] at main
  apply ((EuclideanSpace.proj (𝕜 := ℝ) j).hasSum main).congr_fun
  intro k
  have lin : (fun i => u i) = ‖u‖ • (fun i => e i) :=
    congrArg (fun w : Space => w.ofLp) eq
  change eval (fun i => u i) (jet p q c r k j) =
    ((‖u‖/192)^k • HeightAdaptiveVector.vector p q c (192*r) k e) j
  rw [lin,BranchFormShear.scale (jet_form _ _ _ _ _ _),physical h.off,
    HeightAdaptiveVector.vector,smul_smul,PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,
    smul_eq_mul,← mul_assoc,← mul_div_assoc,← mul_div_assoc,← mul_pow,← mul_pow]
  ring_nf

variable {ι : Type} [Fintype ι] {w : ι → Space}

theorem chart (h : Controls p q c r M) (F : Frame) (lo : 0 ≤ η) (hi : η ≤ 1)
    (box : UnitBox w) (i : ι) (j : Fin 3) :
    HasSum (fun k => eval (tilt F η (w i)) (jet p q c r k j))
      (field p q (c + (3*r) • sample F η (w i)) j) := by
  let u : Space := WithLp.toLp 2 (tilt F η (w i))
  have short : ‖u‖ ≤ 6 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [EuclideanSpace.norm_sq_eq]
    have cm (l) : ‖u l‖ ≤ 3 := by
      rw [Real.norm_eq_abs]
      exact (movement F lo hi w l).point box i
    apply (Finset.sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _) (cm l) 2).trans
    norm_num
  have eq : (3*r) • sample F η (w i) = r • u := by
    ext j
    change (3*r) * (tilt F η (w i) j / 3) = r * tilt F η (w i) j
    ring
  rw [eq]
  exact series h short j

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetExpansion
