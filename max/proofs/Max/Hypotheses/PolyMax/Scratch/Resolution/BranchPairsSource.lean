import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsPacket
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsTarget

/-! # Real source amplitudes with an exact two-scale factorization

At parameter s=0 only the top packet survives. For s≠0 the j-th
packet receives the small multiplier s^(m−j). At argument s·v the
combined response has a common factor s^m, with residual tending
to the desired polynomial evaluated at v.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsSource

open BranchPairsMoments BranchPairsTaylor BranchPairsPacket BranchJetShellMoment
open Filter Topology Finset
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable {m : ℕ}

def source (s : ℝ) (i : Idx m) :=
  ∑ j : Idx m, (BranchPairsTarget.target m).coeff j * s^(m-j.val) * row j i

def value (m : ℕ) (s u : ℝ) := ∑ i : Idx m, source s i * atom (node i) u

theorem initial (i : Idx m) : source 0 i = row m i := by
  rw [source,sum_eq_single_of_mem (Fin.last m) (mem_univ _)]
  · simp [BranchPairsTarget.top]
  intro j _ ne
  have lt : j.val < m := by
    have h := j.isLt
    have nz : j.val ≠ m := fun eq => ne (Fin.ext eq)
    omega
  rw [zero_pow (Nat.sub_ne_zero_of_lt lt),mul_zero,zero_mul]

theorem active (i : Idx m) : source 0 i ≠ 0 := by
  rw [initial,row]
  exact div_ne_zero (top _) (live _)

theorem total (mp : 0<m) : ∑ i : Idx m, source 0 i = 0 := by
  simp only [initial,row,← sum_div,BranchPairsMoments.zero mp,zero_div]

theorem unsplit (m : ℕ) : value m 0 = packet m m := by
  funext u
  simp only [value,initial,packet]

theorem decompose (m : ℕ) (s u : ℝ) :
    value m s u =
      ∑ j : Idx m, (BranchPairsTarget.target m).coeff j * s^(m-j.val) * packet m j u := by
  unfold value source packet
  simp only [sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem extract (m : ℕ) :
    ∃ G : ℝ × ℝ → ℝ,
      (∀ v : ℝ, ContDiffAt ℝ ω G (v,0) ∧ G (v,0) = (BranchPairsTarget.target m).eval v) ∧
      ∀ᶠ u in 𝓝 (0:ℝ), ∀ s v : ℝ, u = s*v → value m s u = s^m * G (v,u) := by
  obtain ⟨g,ok,hg⟩ := joint m
  let G := fun x : ℝ × ℝ => ∑ j : Idx m,
    (BranchPairsTarget.target m).coeff j * x.1^(j:ℕ) * g j x.2
  refine ⟨G,fun v => ⟨?_,?_⟩,?_⟩
  · apply ContDiffAt.sum
    intro j _
    exact (contDiffAt_const.mul (contDiffAt_fst.pow _)).mul
      ((ok j).1.comp (f := Prod.snd) (v,0) contDiffAt_snd)
  · simpa [G,fun j => (ok j).2] using BranchPairsTarget.series m v
  filter_upwards [hg] with u hu s v eq
  rw [decompose]
  unfold G
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  have pow : s^(m-j.val)*s^j.val = s^m := by
    rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)]
  rw [hu]
  nth_rw 1 [eq]
  rw [mul_pow]
  linear_combination (BranchPairsTarget.target m).coeff j * v^(j:ℕ)*g j u * pow

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsSource
