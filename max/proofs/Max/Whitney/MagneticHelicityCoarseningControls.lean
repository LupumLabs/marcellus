import Max.Whitney.MagneticHelicityCoarsening

/-! # A periodic shear with two discarded magnetic-helicity modes

Three unit z intervals form one closed loop. The first coarse interval splits into four
quarters. Node 0 closes each periodic array, and the other two coarse segments keep their
values and lengths. Magnetic energy is measured by the integral of |curl A|².
-/

namespace Max.MagneticHelicityCoarsening.Controls

open Shear Matrix
open scoped BigOperators

set_option autoImplicit false

def coarseNext := finRotate 3
def fineNext := finRotate 6

/-- The retained nodes in fine coordinates, in positive z order. -/
def retain : Samples 6 →ₗ[ℚ] Samples 3 :=
  LinearMap.pi fun i => LinearMap.proj ((![0,4,5] : Fin 3 → Fin 6) i)

/-- The first coarse segment receives the sum of its four signed, integrated child curls. -/
def aggregate : Samples 6 →ₗ[ℚ] Samples 3 :=
  let atNode (i : Fin 6) : Samples 6 →ₗ[ℚ] Point := LinearMap.proj i
  LinearMap.pi ![atNode 0 + atNode 1 + atNode 2 + atNode 3, atNode 4, atNode 5]

theorem curl_commutes (A : Samples 6) : curl coarseNext (retain A) = aggregate (curl fineNext A) := by
  funext i
  fin_cases i
  · change flux (A 0) (A 4) =
      flux (A 0) (A 1) + flux (A 1) (A 2) + flux (A 2) (A 3) + flux (A 3) (A 4)
    ext <;> simp [flux]
  · rfl
  · rfl

private def sample (p q : Point) (z dx dy : ℚ) : Point :=
  (p.1+z*(q.1-p.1)+dx, p.2+z*(q.2-p.2)+dy)

/-- The two details have quarter-cell values (0,1,0,-1,0) in x and (0,0,1,-1,0) in y. -/
def refined (p q r : Point) (s t : ℚ) : Samples 6 :=
  ![p, sample p q (1/4) s 0, sample p q (1/2) 0 t, sample p q (3/4) (-s) (-t), q, r]

def xDetail : Samples 6 := ![(0,0),(1,0),(0,0),(-1,0),(0,0),(0,0)]
def yDetail : Samples 6 := ![(0,0),(0,0),(0,1),(0,-1),(0,0),(0,0)]

theorem retain_refined (p q r : Point) (s t : ℚ) : retain (refined p q r s t) = ![p,q,r] := by
  funext i
  fin_cases i <;> rfl

theorem refined_decomposition (p q r : Point) (s t : ℚ) :
    refined p q r s t = refined p q r 0 0 + s • xDetail + t • yDetail := by
  funext i
  fin_cases i <;> apply Prod.ext <;>
    norm_num [refined, sample, xDetail, yDetail, Matrix.cons_val]

private theorem coarse_segments (A : Samples 3) :
    form coarseNext A A = segment (A 0) (A 1) + (segment (A 1) (A 2) + segment (A 2) (A 0)) := by
  rw [form_eq_segments]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private theorem fine_segments (A : Samples 6) :
    form fineNext A A = segment (A 0) (A 1) + (segment (A 1) (A 2) + (segment (A 2) (A 3) +
      (segment (A 3) (A 4) + (segment (A 4) (A 5) + segment (A 5) (A 0))))) := by
  rw [form_eq_segments]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

/-- Squared magnetic field integrated over positive segment widths at unit transverse area. -/
def energy {n : ℕ} (next : Equiv.Perm (Fin n)) (width : Fin n → {h : ℚ // 0 < h})
    (A : Samples n) : ℚ :=
  ∑ i, ((curl next A i).1^2 + (curl next A i).2^2) / (width i).val

def fineWidth : Fin 6 → {h : ℚ // 0 < h} :=
  let quarter : {h : ℚ // 0 < h} := ⟨1/4, by norm_num⟩
  let unit : {h : ℚ // 0 < h} := ⟨1, by norm_num⟩
  ![quarter, quarter, quarter, quarter, unit, unit]

private def segmentEnergy (p q : Point) (h : ℚ) : ℚ := ((flux p q).1^2+(flux p q).2^2)/h

private theorem energy_segments {n : ℕ} (next : Equiv.Perm (Fin n)) (width : Fin n → {h : ℚ // 0 < h})
    (A : Samples n) :
    energy next width A = ∑ i, segmentEnergy (A i) (A (next i)) (width i).val := rfl

/-- Fine helicity minus coarse helicity on the registered coarsening, for arbitrary retained samples. -/
theorem helicity_balance (p q r : Point) (s t : ℚ) :
    let A := refined p q r s t
    form fineNext A A = form coarseNext (retain A) (retain A) - 2*s*t := by
  dsimp only
  rw [fine_segments, coarse_segments]
  change segment p (sample p q (1/4) s 0) + (segment (sample p q (1/4) s 0) (sample p q (1/2) 0 t) +
    (segment (sample p q (1/2) 0 t) (sample p q (3/4) (-s) (-t)) +
    (segment (sample p q (3/4) (-s) (-t)) q + (segment q r + segment r p)))) =
      segment p q + (segment q r + segment r p) - 2*s*t
  simp [Shear.segment, sample]
  ring

theorem energy_balance (p q r : Point) (s t : ℚ) :
    let A := refined p q r s t
    energy fineNext fineWidth A = energy coarseNext (fun _ => ⟨1, by norm_num⟩) (retain A) + 16*s^2 + 24*t^2 := by
  simp only [energy_segments, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change segmentEnergy p (sample p q (1/4) s 0) (1/4) +
    (segmentEnergy (sample p q (1/4) s 0) (sample p q (1/2) 0 t) (1/4) +
    (segmentEnergy (sample p q (1/2) 0 t) (sample p q (3/4) (-s) (-t)) (1/4) +
    (segmentEnergy (sample p q (3/4) (-s) (-t)) q (1/4) + (segmentEnergy q r 1 + segmentEnergy r p 1)))) =
      segmentEnergy p q 1 + (segmentEnergy q r 1 + segmentEnergy r p 1) + 16*s^2 + 24*t^2
  simp [segmentEnergy, flux, sample]
  ring

theorem individual_details (p q r : Point) :
    (∀ s, let A := refined p q r s 0; form fineNext A A = form coarseNext (retain A) (retain A)) ∧
    (∀ t, let A := refined p q r 0 t; form fineNext A A = form coarseNext (retain A) (retain A)) := by
  constructor <;> intro a <;> simp [helicity_balance]

/-- The original finite probe accepts either detail alone and rejects their common span. -/
theorem detail_receipts :
    check (form fineNext) (form coarseNext) retain ![xDetail] = true ∧
    check (form fineNext) (form coarseNext) retain ![yDetail] = true ∧
    check (form fineNext) (form coarseNext) retain ![xDetail,yDetail] = false := by
  decide +kernel

private def liftDetail (detail : Samples 6) : ℚ →ₗ[ℚ] Samples 6 := LinearMap.id.smulRight detail

/-- A source mode can lift into an unchecked mixture even when both local checks pass.
The same coarsening accepts a composition whose image is the checked detail. -/
theorem composed_detail_checks :
    let first := liftDetail (xDetail + yDetail)
    let source := (form fineNext).comp first first
    let matched := liftDetail xDetail
    let matchedSource := (form fineNext).comp matched matched
    check source (form fineNext) first ![1] = true ∧
      check (form fineNext) (form coarseNext) retain ![xDetail] = true ∧
      check source (form coarseNext) (retain.comp first) ![1] = false ∧
      check matchedSource (form coarseNext) (retain.comp matched) ![1] = true := by
  decide +kernel

/-- With both details at unit amplitude, these are the two complete closed readings. -/
theorem periodic_control :
    let A := refined (1,0) (0,1) (0,0) 1 1
    form coarseNext (retain A) (retain A) = -1 ∧ form fineNext A A = -3 := by
  dsimp only
  rw [helicity_balance, retain_refined, coarse_segments]
  norm_num [Shear.segment, Matrix.cons_val_two]

/-- Even an arbitrary rational-scalar decoder cannot reconstruct the hidden product from
one fixed rational linear scalar read of the two amplitudes. -/
theorem no_single_linear_read (a b : ℚ) (decode : ℚ → ℚ) :
    ¬ ∀ s t : ℚ, decode (a*s+b*t) = -2*s*t := by
  intro h
  have h0 : decode 0 = 0 := by simpa using h 0 0
  have hk := h b (-a)
  rw [show a*b+b*(-a) = 0 by ring, h0] at hk
  have hab : a*b = 0 := by nlinarith only [hk]
  rcases mul_eq_zero.mp hab with ha | hb
  · subst a
    have h1 := h 0 1
    have h2 := h 1 1
    simp at h1 h2
    linarith
  · subst b
    have h1 := h 1 0
    have h2 := h 1 1
    simp at h1 h2
    linarith

/-- The decoder knows the whole retained field and one fixed rational linear read of the
original six samples. For every choice of retained samples there is an unresolved detail. -/
theorem no_single_sample_read (p q r : Point) (read : Samples 6 →ₗ[ℚ] ℚ) (decode : Samples 3 → ℚ → ℚ) :
    ¬ ∀ s t, let A := refined p q r s t; decode (retain A) (read A) = form fineNext A A := by
  intro all
  let C : Samples 3 := ![p,q,r]
  let base := refined p q r 0 0
  apply no_single_linear_read (read xDetail) (read yDetail)
    (fun z => decode C (read base+z) - form coarseNext C C)
  intro s t
  have data := all s t
  dsimp only at data
  rw [helicity_balance, retain_refined] at data
  have value : read (refined p q r s t) = read base + (read xDetail*s + read yDetail*t) := by
    rw [refined_decomposition]
    simp only [map_add, map_smul, smul_eq_mul, base]
    ring
  rw [value] at data
  change decode C (read base+(read xDetail*s+read yDetail*t)) - form coarseNext C C = _
  change decode C (read base+(read xDetail*s+read yDetail*t)) = form coarseNext C C - 2*s*t at data
  linarith only [data]

end Max.MagneticHelicityCoarsening.Controls
