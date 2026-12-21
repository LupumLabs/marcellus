//! Compact deterministic 3D Fourier spectral observables for Hall-CT fields.

use std::{cmp::Ordering, collections::BinaryHeap};

use rustfft::{FftPlanner, num_complex::Complex64};

use super::{
    HallCtBudget, HallCtError, HallCtStage, HallCtState,
    arith::{ScaledPairErr, ScaledVal, StackExactSum},
    check_finite, try_vec_filled,
};

/// Summary of one canonical real Fourier mode of the face-density field `B`.
///
/// Conjugate wavevector pairs `{+k, -k}` on the periodic grid are folded into
/// one canonical representative so real waves appear once with their combined
/// Parseval power.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct HallCtMode {
    /// Canonical signed integer wavevector `[kx, ky, kz]`.
    pub wavevector: [i32; 3],
    /// Squared integer wavenumber `kx^2 + ky^2 + kz^2`.
    pub wavenumber_sq: u64,
    /// Physical RMS magnetic field amplitude contributed by this mode in T.
    pub amplitude: f64,
    /// Phase angle in `[-pi, pi]` of the dominant vector component at `wavevector`.
    pub phase_rad: f64,
    /// Fraction of total non-DC Parseval fluctuation power in `[0.0, 1.0]`.
    pub energy_fraction: f64,
}

/// Compact spectral summary of a [`HallCtState`]'s magnetic field density.
#[derive(Clone, Debug, PartialEq)]
pub struct HallCtSpectrum {
    /// Grid extents `[nx, ny, nz]`.
    pub extents: [usize; 3],
    /// Mean-square physical magnetic field of the DC (`k = 0`) mode in T^2.
    pub dc_power: f64,
    /// Total mean-square physical magnetic field across all non-DC modes in T^2.
    pub total_fluctuation_power: f64,
    /// Isotropic shell-binned power spectrum in T^2 indexed by rounded `|k|`.
    /// Shell `0` stores the DC power.
    pub shell_power: Vec<f64>,
    /// Dominant non-DC canonical modes ordered by descending power.
    pub dominant_modes: Vec<HallCtMode>,
}

#[derive(Clone, Copy, Debug)]
struct RawMode {
    wavevector: [i32; 3],
    wavenumber_sq: u64,
    power: f64,
    phase_rad: f64,
}

impl RawMode {
    /// Canonical descending ranking: higher power first, then lexicographically smaller wavevector.
    fn cmp_best(&self, other: &Self) -> Ordering {
        other
            .power
            .total_cmp(&self.power)
            .then_with(|| self.wavevector.cmp(&other.wavevector))
    }
}

/// Wrapper whose `Ord` places the worst retained mode at the top of a max-`BinaryHeap`.
#[derive(Clone, Copy, Debug)]
struct WorstFirst(RawMode);

impl PartialEq for WorstFirst {
    fn eq(&self, other: &Self) -> bool {
        self.0.cmp_best(&other.0) == Ordering::Equal
    }
}

impl Eq for WorstFirst {}

impl PartialOrd for WorstFirst {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for WorstFirst {
    fn cmp(&self, other: &Self) -> Ordering {
        // Larger in `Ord` means worse in `cmp_best`, so `peek()` returns the eviction target.
        self.0.cmp_best(&other.0)
    }
}

fn signed_wavevector(idx: [usize; 3], extents: [usize; 3]) -> [i32; 3] {
    std::array::from_fn(|a| {
        let j = idx[a];
        let n = extents[a];
        if j <= n / 2 {
            j as i32
        } else {
            -((n - j) as i32)
        }
    })
}

fn conj_index(idx: [usize; 3], extents: [usize; 3]) -> [usize; 3] {
    std::array::from_fn(|a| if idx[a] == 0 { 0 } else { extents[a] - idx[a] })
}

fn is_canonical_positive(k: [i32; 3]) -> bool {
    k > [0, 0, 0]
}

fn cmp_nonneg_scaled(a: ScaledVal, b: ScaledVal) -> Ordering {
    let am = a.m.abs();
    let bm = b.m.abs();
    match (am == 0.0, bm == 0.0) {
        (true, true) => Ordering::Equal,
        (true, false) => Ordering::Less,
        (false, true) => Ordering::Greater,
        (false, false) => a.e.cmp(&b.e).then_with(|| am.total_cmp(&bm)),
    }
}

fn eval_mode(
    coeffs: [Complex64; 3],
    axis_scale: [Option<ScaledPairErr>; 3],
) -> (ScaledPairErr, f64) {
    let mut axis_power = [ScaledPairErr::ZERO; 3];
    let mut best_axis = 0usize;
    let mut best_mag = ScaledVal::ZERO;

    for a in 0..3 {
        let Some(scale) = axis_scale[a] else {
            continue;
        };
        let c = coeffs[a];
        if c.re == 0.0 && c.im == 0.0 {
            continue;
        }
        let re = ScaledPairErr::from_f64(c.re).mul_exact(scale);
        let im = ScaledPairErr::from_f64(c.im).mul_exact(scale);
        let p = ScaledPairErr::sum_slice(&[re.mul_exact(re), im.mul_exact(im)]);
        axis_power[a] = p;
        if cmp_nonneg_scaled(p.hi, best_mag) == Ordering::Greater {
            best_mag = p.hi;
            best_axis = a;
        }
    }

    let phase = if best_mag.m == 0.0 {
        0.0
    } else {
        let angle = coeffs[best_axis].arg();
        if angle == 0.0 { 0.0 } else { angle }
    };
    (ScaledPairErr::sum_slice(&axis_power), phase)
}

fn poll_cancel(budget: &Option<&mut HallCtBudget>) -> Result<(), HallCtError> {
    if let Some(b) = budget.as_deref() {
        b.check_cancellation()?;
    }
    Ok(())
}

pub(super) fn compute_spectrum(
    state: &HallCtState,
    max_modes: usize,
    mut budget: Option<&mut HallCtBudget>,
) -> Result<HallCtSpectrum, HallCtError> {
    let model = state.model();
    let extents = model.extents();
    let [nx, ny, nz] = extents;
    let sites = model.site_count();
    let spacing = model.spacing();
    let n_u64 = u64::try_from(sites).map_err(|_| HallCtError::SiteCountOverflow)?;
    let n_exact = ScaledPairErr::from_f64(n_u64 as f64);

    // Exact transverse face areas A_a = h_j * h_k, avoiding rounded cell volume and reciprocal overflow.
    let area: [ScaledPairErr; 3] = std::array::from_fn(|a| {
        let (j, k) = ((a + 1) % 3, (a + 2) % 3);
        ScaledPairErr::from_f64(spacing[j]).mul_exact(ScaledPairErr::from_f64(spacing[k]))
    });

    // Pass 1: exact mean flux per axis and DC density power.
    if let Some(b) = budget.as_deref_mut() {
        b.charge(n_u64)?;
    }
    let mut sums: [StackExactSum; 3] = std::array::from_fn(|_| StackExactSum::new());
    for (site, row) in state.flux().iter().enumerate() {
        if site != 0 && site.is_multiple_of(1024) {
            poll_cancel(&budget)?;
        }
        for (sum, &val) in sums.iter_mut().zip(row) {
            sum.add(val);
        }
    }
    poll_cancel(&budget)?;

    let mut mean_flux = [ScaledPairErr::ZERO; 3];
    let mut dc_terms = [ScaledPairErr::ZERO; 3];
    for a in 0..3 {
        let (terms, len) = sums[a].exact_terms();
        let total = ScaledPairErr::sum_exact_vals(&terms[..len], ScaledVal::ZERO);
        let mean = total.div_exact(n_exact);
        mean_flux[a] = mean;
        let dc_b = mean.div_exact(area[a]);
        dc_terms[a] = dc_b.mul_exact(dc_b);
    }
    let dc_power = ScaledPairErr::sum_slice(&dc_terms).to_f64_checked(HallCtStage::Operator)?;

    // Pass 2: find per-axis peak exponent of centered fluctuations so FFT inputs stay in [-2, 2].
    if let Some(b) = budget.as_deref_mut() {
        b.charge(n_u64)?;
    }
    let mut max_exp: [Option<i32>; 3] = [None; 3];
    for (site, row) in state.flux().iter().enumerate() {
        if site != 0 && site.is_multiple_of(1024) {
            poll_cancel(&budget)?;
        }
        for a in 0..3 {
            let delta =
                ScaledPairErr::sum_slice(&[ScaledPairErr::from_f64(row[a]), mean_flux[a].neg()]);
            if delta.hi.m != 0.0 {
                max_exp[a] = Some(max_exp[a].map_or(delta.hi.e, |e| e.max(delta.hi.e)));
            }
        }
    }
    poll_cancel(&budget)?;

    let max_k = [nx / 2, ny / 2, nz / 2];
    let max_r_sq = (max_k[0] as u64) * (max_k[0] as u64)
        + (max_k[1] as u64) * (max_k[1] as u64)
        + (max_k[2] as u64) * (max_k[2] as u64);
    let max_shell = (max_r_sq as f64).sqrt().round() as usize;
    let mut shell_power = try_vec_filled(max_shell + 1, 0.0)?;
    shell_power[0] = dc_power;

    // Fast path: purely uniform field has zero fluctuation power and no active non-DC modes.
    if max_exp.iter().all(Option::is_none) {
        return Ok(HallCtSpectrum {
            extents,
            dc_power,
            total_fluctuation_power: 0.0,
            shell_power,
            dominant_modes: Vec::new(),
        });
    }

    // Pass 3: populate exponent-rescaled centered fluctuations into the FFT buffer.
    if let Some(b) = budget.as_deref_mut() {
        b.charge(n_u64)?;
    }
    let mut spectrum = try_vec_filled(sites, [Complex64::ZERO; 3])?;
    for (site, (dst, row)) in spectrum.iter_mut().zip(state.flux()).enumerate() {
        if site != 0 && site.is_multiple_of(1024) {
            poll_cancel(&budget)?;
        }
        for a in 0..3 {
            let Some(e_max) = max_exp[a] else {
                continue;
            };
            let delta =
                ScaledPairErr::sum_slice(&[ScaledPairErr::from_f64(row[a]), mean_flux[a].neg()]);
            let scaled = delta
                .mul_scaled(ScaledVal::new(1.0, -e_max))
                .to_f64_checked(HallCtStage::Operator)?;
            dst[a] = Complex64::new(scaled, 0.0);
        }
    }

    let axis_scale: [Option<ScaledPairErr>; 3] = std::array::from_fn(|a| {
        max_exp[a].map(|e_max| {
            ScaledPairErr::from_f64(1.0)
                .mul_scaled(ScaledVal::new(1.0, e_max))
                .div_exact(area[a].mul_exact(n_exact))
        })
    });

    // Separable 3D forward FFT over active fluctuation axes only.
    let mut planner = FftPlanner::<f64>::new();
    let plans = [
        planner.plan_fft_forward(nx),
        planner.plan_fft_forward(ny),
        planner.plan_fft_forward(nz),
    ];
    let scratch_len = plans
        .iter()
        .map(|p| p.get_inplace_scratch_len())
        .max()
        .unwrap_or(0);
    let mut line = try_vec_filled(nx.max(ny).max(nz), Complex64::ZERO)?;
    let mut scratch = try_vec_filled(scratch_len, Complex64::ZERO)?;

    let mut stride = 1usize;
    for (axis_idx, &n) in extents.iter().enumerate() {
        if n > 1 {
            let fft = &plans[axis_idx];
            let levels = u64::from((n - 1).ilog2() + 1);
            let axis_cost = n_u64
                .checked_mul(levels)
                .ok_or(HallCtError::SiteCountOverflow)?;
            for a in 0..3 {
                if axis_scale[a].is_none() {
                    continue;
                }
                if let Some(b) = budget.as_deref_mut() {
                    b.charge(axis_cost)?;
                }
                for (slab_idx, slab) in spectrum.chunks_exact_mut(n * stride).enumerate() {
                    if slab_idx != 0 && slab_idx.is_multiple_of(256) {
                        poll_cancel(&budget)?;
                    }
                    for offset in 0..stride {
                        for i in 0..n {
                            line[i] = slab[offset + i * stride][a];
                        }
                        fft.process_with_scratch(&mut line[..n], &mut scratch);
                        for i in 0..n {
                            let c = line[i];
                            check_finite(c.re, HallCtStage::Operator)?;
                            check_finite(c.im, HallCtStage::Operator)?;
                            slab[offset + i * stride][a] = c;
                        }
                    }
                }
            }
        }
        stride *= n;
    }

    // Pass 4: conjugate-folded power reduction and bounded top-k ranking.
    let k_cap = max_modes.min(sites.saturating_sub(1));
    let rank_factor = if k_cap <= 1 {
        1u64
    } else {
        1u64.saturating_add(u64::from(k_cap.ilog2() + 1))
    };
    let scan_cost = n_u64
        .checked_mul(rank_factor)
        .ok_or(HallCtError::SiteCountOverflow)?;
    if let Some(b) = budget.as_deref_mut() {
        b.charge(scan_cost)?;
    }

    let mut heap_backing = Vec::new();
    heap_backing
        .try_reserve_exact(k_cap)
        .map_err(|_| HallCtError::Allocation)?;
    let mut top_modes = BinaryHeap::from(heap_backing);

    let mut total_fluctuation_power = 0.0_f64;
    let plane = nx * ny;
    let site_of = |[x, y, z]: [usize; 3]| x + nx * y + plane * z;
    let mut visited = 0usize;

    for z in 0..nz {
        for y in 0..ny {
            for x in 0..nx {
                visited += 1;
                if visited.is_multiple_of(1024) {
                    poll_cancel(&budget)?;
                }
                let idx = [x, y, z];
                if idx == [0, 0, 0] {
                    continue;
                }
                let conj = conj_index(idx, extents);
                if idx > conj {
                    continue;
                }
                let site = site_of(idx);
                let (p_here, phase_here) = eval_mode(spectrum[site], axis_scale);
                let (pair_power_scaled, rep_idx, phase_rad) = if idx == conj {
                    (p_here, idx, phase_here)
                } else {
                    let conj_site = site_of(conj);
                    let (p_conj, phase_conj) = eval_mode(spectrum[conj_site], axis_scale);
                    let pair_p = ScaledPairErr::sum_slice(&[p_here, p_conj]);
                    let k_here = signed_wavevector(idx, extents);
                    if is_canonical_positive(k_here) {
                        (pair_p, idx, phase_here)
                    } else {
                        (pair_p, conj, phase_conj)
                    }
                };

                let power = pair_power_scaled
                    .to_f64_checked(HallCtStage::Operator)?
                    .max(0.0);
                total_fluctuation_power =
                    check_finite(total_fluctuation_power + power, HallCtStage::Operator)?;

                let wavevector = signed_wavevector(rep_idx, extents);
                let wavenumber_sq = (i64::from(wavevector[0]).unsigned_abs()).pow(2)
                    + (i64::from(wavevector[1]).unsigned_abs()).pow(2)
                    + (i64::from(wavevector[2]).unsigned_abs()).pow(2);
                let shell = (wavenumber_sq as f64).sqrt().round() as usize;
                shell_power[shell] =
                    check_finite(shell_power[shell] + power, HallCtStage::Operator)?;

                if k_cap > 0 {
                    let candidate = RawMode {
                        wavevector,
                        wavenumber_sq,
                        power,
                        phase_rad,
                    };
                    if top_modes.len() < k_cap {
                        top_modes.push(WorstFirst(candidate));
                    } else if let Some(mut worst) = top_modes.peek_mut()
                        && candidate.cmp_best(&worst.0) == Ordering::Less
                    {
                        *worst = WorstFirst(candidate);
                    }
                }
            }
        }
    }

    poll_cancel(&budget)?;

    // `WorstFirst` orders best < worst, so `into_sorted_vec` yields canonical best-first order in place.
    let ranked = top_modes.into_sorted_vec();
    poll_cancel(&budget)?;

    let mut dominant_modes = Vec::new();
    dominant_modes
        .try_reserve_exact(ranked.len())
        .map_err(|_| HallCtError::Allocation)?;
    for (idx, WorstFirst(mode)) in ranked.into_iter().enumerate() {
        if idx != 0 && idx.is_multiple_of(1024) {
            poll_cancel(&budget)?;
        }
        let energy_fraction = if total_fluctuation_power > 0.0 {
            (mode.power / total_fluctuation_power).clamp(0.0, 1.0)
        } else {
            0.0
        };
        dominant_modes.push(HallCtMode {
            wavevector: mode.wavevector,
            wavenumber_sq: mode.wavenumber_sq,
            amplitude: mode.power.sqrt(),
            phase_rad: mode.phase_rad,
            energy_fraction,
        });
    }
    poll_cancel(&budget)?;

    Ok(HallCtSpectrum {
        extents,
        dc_power,
        total_fluctuation_power,
        shell_power,
        dominant_modes,
    })
}

/// Deterministic comparison helper used for ordering modes in tests and diagnostics.
#[cfg(test)]
pub(super) fn compare_modes(a: &HallCtMode, b: &HallCtMode) -> Ordering {
    b.amplitude
        .total_cmp(&a.amplitude)
        .then_with(|| a.wavevector.cmp(&b.wavevector))
}
