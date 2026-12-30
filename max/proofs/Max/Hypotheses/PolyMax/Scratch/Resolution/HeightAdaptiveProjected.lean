import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveConfluent
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetExpansion

/-! # A projected polynomial with an independent normalization

An arbitrary real linear combination of the signed field is expanded
at one common centre. Bounds on the first 2n orders of this same
combination are measured at 192r. Each real homogeneous coefficient
at r then has absolute coefficient sum at most
(1/6)^k · √(8n) · M · w^(k+1−2n), with w = 4n·192r/gap.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveProjected

open MvPolynomial Electrostatics BranchJetTensor BranchFormShear SplitScale Finset
open HeightAdaptiveConfluent
open BranchFormMass (size)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c b : Space} {r M : ℝ}

def row (p : Fin n → Space) (q : Fin n → ℝ) (c b : Space) (r : ℝ) (k : ℕ) : Form :=
  ∑ j, C (b j) * jet p q c r k j

def speed [NeZero n] (p : Fin n → Space) (c : Space) (r : ℝ) := 4*n*(192*r)/gap p c

structure Bound [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ) (c b : Space)
    (r M : ℝ) : Prop where
  off : ∀ i, c ≠ p i
  pos : 0 < r
  nonneg : 0 ≤ M
  room : 8*n*(192*r) ≤ gap p c
  initial : Initial p q c b (192*r) M

theorem hom (p : Fin n → Space) (q : Fin n → ℝ) (c b : Space) (r : ℝ) (k : ℕ) :
    (row p q c b r k).IsHomogeneous k :=
  by
  apply IsHomogeneous.sum
  exact fun _ _ => (BranchJetTensor.homogeneous _ _).C_mul _

theorem value (off : ∀ i, c ≠ p i) (q : Fin n → ℝ) (b : Space) (r : ℝ) (k : ℕ)
    (u : Space) :
    eval u (row p q c b r k) = ⟪b,HeightAdaptiveVector.vector p q c r k u⟫ := by
  simp only [row,map_sum,map_mul,eval_C,physical off,PiLp.inner_apply,
    Real.inner_apply,HeightAdaptiveVector.vector,mul_comm]

theorem scale (off : ∀ i, c ≠ p i) (q : Fin n → ℝ) (b : Space) (r : ℝ) (k : ℕ)
    (u : Space) :
    eval u (row p q c b r k) =
      (1/192:ℝ)^k * ⟪b,HeightAdaptiveVector.vector p q c (192*r) k u⟫ := by
  rw [value off,HeightAdaptiveVector.vector,HeightAdaptiveVector.vector,
    real_inner_smul_right,real_inner_smul_right,← mul_assoc,← mul_div_assoc,← mul_pow]
  ring_nf

variable [NeZero n]

theorem slow (h : Bound p q c b r M) : 0 ≤ speed p c r ∧ speed p c r ≤ 1/2 := by
  have := h.pos
  have gp := gap_pos h.off
  rw [speed,div_le_iff₀ gp]
  exact ⟨by positivity,by linarith only [h.room]⟩

theorem cost (h : Bound p q c b r M) (k : ℕ) : size (row p q c b r k) ≤
    (1/6:ℝ)^k * (Real.sqrt (8*n)*M*speed p c r^(k+1-2*n)) := by
  have sp := (slow h).1
  have mp := h.nonneg
  have rp := h.pos
  have room : 4*n*(192*r) ≤ gap p c := by linarith only [h.room,gap_pos h.off]
  have estimate (u : Space) (one : ‖u‖ = 1) : |eval u (row p q c b r k)| ≤
      (1/192:ℝ)^k * (Real.sqrt (8*n)*M*speed p c r^(k+1-2*n)) := by
    rw [scale h.off,abs_mul,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (adapted h.off (by positivity) mp h.initial room k one)
      (by positivity)
  refine (BranchJetSphere.size_le (hom ..) (by positivity) estimate).trans_eq ?_
  rw [← mul_assoc,← mul_pow]
  norm_num

theorem converges (h : Bound p q c b r M) {u : Space} (short : ‖u‖ ≤ 6) :
    HasSum (fun k => eval u (row p q c b r k)) ⟪b,field p q (c + r • u)⟫ := by
  obtain ⟨e,unit,eq⟩ : ∃ e : Space, ‖e‖ = 1 ∧ u = ‖u‖ • e := by
    by_cases z : u = 0
    · exact ⟨EuclideanSpace.single 0 1,by simp,by simp [z]⟩
    exact ⟨NormedSpace.normalize u,NormedSpace.norm_normalize z,
      (NormedSpace.norm_smul_normalize u).symm⟩
  have rp := h.pos
  have close : |‖u‖/192| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith
  have min : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have far : 8*(192*r) ≤ gap p c := by
    exact (mul_le_mul_of_nonneg_right (show (8:ℝ) ≤ 8*n by linarith)
      (by positivity)).trans h.room
  have main := HeightAdaptiveVector.series h.off (by positivity) far q unit close
  have pos : (‖u‖/192 * (192*r)) • e = r • u := by
    rw [show ‖u‖/192*(192*r) = r*‖u‖ by ring,mul_smul,← eq]
  rw [pos] at main
  apply ((innerSL ℝ b).hasSum main).congr_fun
  intro k
  have lin : (fun i => u i) = ‖u‖ • (fun i => e i) :=
    congrArg (fun w : Space => w.ofLp) eq
  change eval (fun i => u i) (row p q c b r k) =
    ⟪b,(‖u‖/192)^k • HeightAdaptiveVector.vector p q c (192*r) k e⟫
  rw [lin,BranchFormShear.scale (hom ..),scale h.off,real_inner_smul_right,
    ← mul_assoc,← mul_pow]
  ring_nf

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveProjected
