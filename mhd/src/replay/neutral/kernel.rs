//! Pure safe `core`-only Tier-1 verification kernels for total-flux-neutral
//! orientation-split Constrained-Transport (CT) blind-mode damping and global
//! rank-1 orientation projectors (`Q_a^glob`).
//!
//! Designed as a `core`-only source module for Charon/Aeneas extraction (no
//! `std` items, zero heap allocation, zero scratch buffers since all stencils
//! evaluate on the fly in `O(1)` stack memory, explicit `while` loops, zero
//! closures, zero floats, and zero 128-bit integer divisions); exposed in this
//! package through the `mhd` crate.
//!
//! ## Grid layout and neutrality semantics
//!
//! All fields use the repository-standard x-fastest periodic indexing
//! `site = x + nx * (y + ny * z)` on a 3D periodic torus `[nx, ny, nz]` with
//! positive integer cell lengths `[hx, hy, hz]` (`1 <= h_k <= 255`), matching
//! `crate::hall_ct`.
//!
//! Neutrality is defined with respect to the total face flux `B^+`:
//! `sum_q P_a(B^+)[q] * E_a[q] == 0`. For states with nonzero mean guide flux
//! `g = mean(B)`, fluctuation helicity changes by `+2 * (tau_num / tau_den) * <E_a, g>`
//! and anchored conservation adds the opposite guide-history contribution
//! `-2 * (tau_num / tau_den) * <E_a, g>`.
//!
//! All energy summaries use the unnormalized integer Hodge norm squared
//! `||B||_W^2 = sum_q (hx^2 B_x[q]^2 + hy^2 B_y[q]^2 + hz^2 B_z[q]^2)`; divide
//! by `2 * V = 2 * hx * hy * hz` to compare with `HallCtDiagnostics::magnetic_energy`.

#![allow(clippy::question_mark, clippy::manual_abs_diff)]

/// Maximum supported grid site count (`2^20`).
pub const MAX_SITES: usize = 1 << 20;

/// Strict upper cap (`2^42`) on signed integer magnetic flux and EMF components.
pub const FIELD_CAP: i64 = 1_i64 << 42;

/// Strict upper cap (`2^32`) on positive rational timestep and damping numerators/denominators.
pub const SCALE_CAP: u64 = 1_u64 << 32;

/// Unsigned 256-bit integer stored as little-endian `[u64; 4]` limbs (`sum l_k * 2^(64 k)`).
pub type U256 = [u64; 4];

/// Signed 256-bit integer stored canonically as sign-magnitude (`neg == false` when `mag == 0`).
///
/// Private fields prevent constructing non-canonical negative zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct I256 {
    neg: bool,
    mag: U256,
}

impl I256 {
    /// Additive identity `0`.
    pub const ZERO: Self = Self {
        neg: false,
        mag: [0, 0, 0, 0],
    };

    /// Construct a canonical [`I256`] from a sign flag and unsigned magnitude (normalizing `-0` to `0`).
    pub const fn from_sign_mag(neg: bool, mag: U256) -> Self {
        if u256_is_zero(mag) {
            Self::ZERO
        } else {
            Self { neg, mag }
        }
    }

    /// Construct an exact [`I256`] from an `i128`.
    pub const fn from_i128(v: i128) -> Self {
        if v == 0 {
            Self::ZERO
        } else {
            Self {
                neg: v < 0,
                mag: u256_from_u128(v.unsigned_abs()),
            }
        }
    }

    /// Construct a nonnegative [`I256`] from a [`U256`].
    pub const fn from_u256(mag: U256) -> Self {
        Self { neg: false, mag }
    }

    /// Return `true` iff this value is strictly negative.
    pub const fn is_negative(self) -> bool {
        self.neg
    }

    /// Exact unsigned 256-bit magnitude `|self|`.
    pub const fn magnitude(self) -> U256 {
        self.mag
    }

    /// Return `true` iff this value equals zero.
    pub const fn is_zero(self) -> bool {
        u256_is_zero(self.mag)
    }

    /// Return `true` iff this value is `>= 0`.
    pub const fn is_nonneg(self) -> bool {
        !self.neg
    }

    /// Exact negation (preserving canonical `neg == false` for zero).
    pub const fn neg(self) -> Self {
        if self.is_zero() {
            Self::ZERO
        } else {
            Self {
                neg: !self.neg,
                mag: self.mag,
            }
        }
    }

    /// Exact checked addition in [`I256`].
    pub const fn checked_add(self, rhs: Self) -> Option<Self> {
        if self.neg == rhs.neg {
            let Some(sum) = u256_add(self.mag, rhs.mag) else {
                return None;
            };
            if u256_is_zero(sum) {
                Some(Self::ZERO)
            } else {
                Some(Self {
                    neg: self.neg,
                    mag: sum,
                })
            }
        } else if u256_le(rhs.mag, self.mag) {
            let diff = u256_sub_unchecked(self.mag, rhs.mag);
            if u256_is_zero(diff) {
                Some(Self::ZERO)
            } else {
                Some(Self {
                    neg: self.neg,
                    mag: diff,
                })
            }
        } else {
            let diff = u256_sub_unchecked(rhs.mag, self.mag);
            if u256_is_zero(diff) {
                Some(Self::ZERO)
            } else {
                Some(Self {
                    neg: rhs.neg,
                    mag: diff,
                })
            }
        }
    }

    /// Exact checked subtraction `self - rhs` in [`I256`].
    pub const fn checked_sub(self, rhs: Self) -> Option<Self> {
        self.checked_add(rhs.neg())
    }

    /// Exact checked multiplication `self * rhs` in [`I256`].
    pub const fn checked_mul(self, rhs: Self) -> Option<Self> {
        let Some(prod) = u256_mul(self.mag, rhs.mag) else {
            return None;
        };
        if u256_is_zero(prod) {
            Some(Self::ZERO)
        } else {
            Some(Self {
                neg: self.neg != rhs.neg,
                mag: prod,
            })
        }
    }
}

/// Return `true` iff `a == 0`.
pub const fn u256_is_zero(a: U256) -> bool {
    a[0] == 0 && a[1] == 0 && a[2] == 0 && a[3] == 0
}

/// Convert a `u128` into an exact [`U256`].
pub const fn u256_from_u128(v: u128) -> U256 {
    [v as u64, (v >> 64) as u64, 0, 0]
}

/// Compare `a <= b` in exact unsigned 256-bit arithmetic.
pub const fn u256_le(a: U256, b: U256) -> bool {
    if a[3] != b[3] {
        return a[3] < b[3];
    }
    if a[2] != b[2] {
        return a[2] < b[2];
    }
    if a[1] != b[1] {
        return a[1] < b[1];
    }
    a[0] <= b[0]
}

/// Checked addition `a + b` in [`U256`].
pub const fn u256_add(a: U256, b: U256) -> Option<U256> {
    let s0 = (a[0] as u128) + (b[0] as u128);
    let c0 = s0 >> 64;
    let s1 = (a[1] as u128) + (b[1] as u128) + c0;
    let c1 = s1 >> 64;
    let s2 = (a[2] as u128) + (b[2] as u128) + c1;
    let c2 = s2 >> 64;
    let s3 = (a[3] as u128) + (b[3] as u128) + c2;
    if (s3 >> 64) != 0 {
        None
    } else {
        Some([s0 as u64, s1 as u64, s2 as u64, s3 as u64])
    }
}

/// Exact subtraction `a - b` assuming `b <= a`.
const fn u256_sub_unchecked(a: U256, b: U256) -> U256 {
    let (d0, b0) = a[0].overflowing_sub(b[0]);
    let (t1, b1a) = a[1].overflowing_sub(b[1]);
    let (d1, b1b) = t1.overflowing_sub(if b0 { 1 } else { 0 });
    let borrow1 = b1a || b1b;
    let (t2, b2a) = a[2].overflowing_sub(b[2]);
    let (d2, b2b) = t2.overflowing_sub(if borrow1 { 1 } else { 0 });
    let borrow2 = b2a || b2b;
    let (t3, _) = a[3].overflowing_sub(b[3]);
    let (d3, _) = t3.overflowing_sub(if borrow2 { 1 } else { 0 });
    [d0, d1, d2, d3]
}

/// Checked multiplication `a * b` of a [`U256`] by a `u64`.
pub const fn u256_mul_u64(a: U256, b: u64) -> Option<U256> {
    let bu = b as u128;
    let p0 = (a[0] as u128) * bu;
    let c0 = p0 >> 64;
    let p1 = (a[1] as u128) * bu + c0;
    let c1 = p1 >> 64;
    let p2 = (a[2] as u128) * bu + c1;
    let c2 = p2 >> 64;
    let p3 = (a[3] as u128) * bu + c2;
    if (p3 >> 64) != 0 {
        None
    } else {
        Some([p0 as u64, p1 as u64, p2 as u64, p3 as u64])
    }
}

/// Checked multiplication `a * b` in [`U256`], returning `None` on overflow past `2^256 - 1`.
pub const fn u256_mul(a: U256, b: U256) -> Option<U256> {
    let mut acc: U256 = [0, 0, 0, 0];
    let mut k = 0_usize;
    while k < 4 {
        let bk = b[k];
        if bk != 0 {
            let Some(part) = u256_mul_u64(a, bk) else {
                return None;
            };
            // Shifting `part` left by `k` 64-bit limbs requires the top `k` limbs to be zero.
            let mut top = 4 - k;
            while top < 4 {
                if part[top] != 0 {
                    return None;
                }
                top += 1;
            }
            let shifted = match k {
                0 => part,
                1 => [0, part[0], part[1], part[2]],
                2 => [0, 0, part[0], part[1]],
                _ => [0, 0, 0, part[0]],
            };
            let Some(next) = u256_add(acc, shifted) else {
                return None;
            };
            acc = next;
        }
        k += 1;
    }
    Some(acc)
}

/// Periodic 3D grid geometry with x-fastest layout `site = x + nx * (y + ny * z)`
/// and positive integer cell lengths `[hx, hy, hz]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PeriodicGrid {
    /// Grid extents `[nx, ny, nz]`, each `>= 1` with `nx * ny * nz <= MAX_SITES`.
    pub extents: [usize; 3],
    /// Positive integer cell lengths `[hx, hy, hz]`, each in `1..=255`.
    pub spacing: [u8; 3],
}

impl PeriodicGrid {
    /// Validate geometry and return total site count `nx * ny * nz`, or `None` if invalid.
    pub const fn site_count(self) -> Option<usize> {
        let nx = self.extents[0];
        let ny = self.extents[1];
        let nz = self.extents[2];
        if nx == 0 || ny == 0 || nz == 0 {
            return None;
        }
        if self.spacing[0] == 0 || self.spacing[1] == 0 || self.spacing[2] == 0 {
            return None;
        }
        let Some(xy) = nx.checked_mul(ny) else {
            return None;
        };
        let Some(n) = xy.checked_mul(nz) else {
            return None;
        };
        if n > MAX_SITES {
            return None;
        }
        Some(n)
    }

    /// Compute x-fastest site index `x + nx * (y + ny * z)` if the grid is valid and coordinates are in bounds.
    pub const fn checked_index(self, x: usize, y: usize, z: usize) -> Option<usize> {
        if self.site_count().is_none() {
            return None;
        }
        if x >= self.extents[0] || y >= self.extents[1] || z >= self.extents[2] {
            return None;
        }
        Some(self.index_in_bounds(x, y, z))
    }

    /// Internal x-fastest site index for coordinates already validated against a valid grid.
    const fn index_in_bounds(self, x: usize, y: usize, z: usize) -> usize {
        x + self.extents[0] * (y + self.extents[1] * z)
    }

    /// Squared cell lengths `[hx^2, hy^2, hz^2]` for discrete Hodge face weights.
    const fn h2(self) -> [i128; 3] {
        let h0 = self.spacing[0] as i128;
        let h1 = self.spacing[1] as i128;
        let h2 = self.spacing[2] as i128;
        [h0 * h0, h1 * h1, h2 * h2]
    }
}

/// Positive rational scale `num / den` (`1 <= num, den <= SCALE_CAP`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RationalScale {
    /// Positive numerator (`1 <= num <= SCALE_CAP`).
    pub num: u64,
    /// Positive denominator (`1 <= den <= SCALE_CAP`).
    pub den: u64,
}

impl RationalScale {
    /// Return `true` iff both numerator and denominator are in `1..=SCALE_CAP`.
    pub const fn is_valid(self) -> bool {
        self.num > 0 && self.num <= SCALE_CAP && self.den > 0 && self.den <= SCALE_CAP
    }
}

/// Fail-closed rejection reason from a Tier-1 neutral CT replay kernel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NeutralReject {
    /// Invalid grid geometry, axis (`>= 3`), or field slice length.
    Shape,
    /// A field component or rational scale exceeded its static cap.
    Cap,
    /// Checked `i128` or `I256` arithmetic overflowed.
    Overflow,
    /// The initial magnetic flux had nonzero discrete cell divergence.
    NonZeroDivergence,
    /// The active orientation component `B_a` was not preserved identically (`B_a^+ != B_a^-`).
    AxisNotFrozen,
    /// The CT Faraday update `tau_den * (B^+ - B^-) + tau_num * C_a E_a == 0` failed.
    FaradayMismatch,
    /// The global neutrality inner product `sum_q P_a[q] * E_a[q]` was nonzero.
    NotNeutral,
    /// The orientation work `sum_q J_a(B^+)[q] * E_a[q]` was strictly negative.
    NegativeWork,
    /// The global rank-1 projector constitutive law failed at some edge.
    ProjectorLawMismatch,
    /// The discrete Hodge energy dissipation identity failed (defense-in-depth invariant check).
    EnergyIdentityMismatch,
}

/// Verified exact diagnostics returned by a Tier-1 neutral orientation stage check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NeutralStageSummary {
    /// Active edge orientation axis (`0`, `1`, or `2`).
    pub axis: u8,
    /// Exact nonnegative unnormalized Hodge norm-squared loss
    /// `||B^-||_W^2 - ||B^+||_W^2 >= 0` (`W = diag(hx^2, hy^2, hz^2)`; divide by
    /// `2 * hx * hy * hz` to compare with `HallCtDiagnostics::magnetic_energy`).
    pub energy_loss: U256,
    /// Exact unnormalized Hodge step displacement squared `||B^+ - B^-||_W^2`.
    pub delta_norm_sq: U256,
    /// Exact nonnegative stage work `sum_q J_a(B^+)[q] * E_a[q] >= 0`.
    pub work: U256,
    /// Exact squared norm `D = sum_q P_a(B^+)[q]^2` of the 8-point dual field `P_a`.
    pub dual_norm_sq: U256,
    /// Exact projection numerator `S = sum_q P_a(B^+)[q] * J_a(B^+)[q]`.
    pub dual_current_dot: I256,
}

/// Outcome of a Tier-1 neutral orientation stage verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NeutralOutcome {
    /// All stage invariants hold identically.
    Accepted(NeutralStageSummary),
    /// Verification failed closed with the given reason.
    Rejected(NeutralReject),
}

const fn wrap_inc(v: usize, len: usize) -> usize {
    if v + 1 == len { 0 } else { v + 1 }
}

const fn wrap_dec(v: usize, len: usize) -> usize {
    if v == 0 { len - 1 } else { v - 1 }
}

/// Compute the 8-point Whitney dual field `P_a(B)[x, y, z]` (`8 * (G^T F B)_a`),
/// averaging forward along axis `a` (`0, +1`) and backward along the two transverse axes (`0, -1`).
fn dual_field_at(
    grid: PeriodicGrid,
    flux: &[[i64; 3]],
    axis: usize,
    x: usize,
    y: usize,
    z: usize,
) -> i128 {
    let nx = grid.extents[0];
    let ny = grid.extents[1];
    let nz = grid.extents[2];
    let xs = [
        x,
        if axis == 0 {
            wrap_inc(x, nx)
        } else {
            wrap_dec(x, nx)
        },
    ];
    let ys = [
        y,
        if axis == 1 {
            wrap_inc(y, ny)
        } else {
            wrap_dec(y, ny)
        },
    ];
    let zs = [
        z,
        if axis == 2 {
            wrap_inc(z, nz)
        } else {
            wrap_dec(z, nz)
        },
    ];
    let mut sum = 0_i128;
    let mut ix = 0_usize;
    while ix < 2 {
        let mut iy = 0_usize;
        while iy < 2 {
            let mut iz = 0_usize;
            while iz < 2 {
                let s = grid.index_in_bounds(xs[ix], ys[iy], zs[iz]);
                sum += flux[s][axis] as i128;
                iz += 1;
            }
            iy += 1;
        }
        ix += 1;
    }
    sum
}

/// Compute the weighted adjoint curl `J_a(B)[x, y, z] = h_c^2 (B_c[q] - B_c[q - e_b]) - h_b^2 (B_b[q] - B_b[q - e_c])`.
fn weighted_curl_at(
    grid: PeriodicGrid,
    h2: [i128; 3],
    flux: &[[i64; 3]],
    axis: usize,
    x: usize,
    y: usize,
    z: usize,
) -> i128 {
    let nx = grid.extents[0];
    let ny = grid.extents[1];
    let nz = grid.extents[2];
    let b = (axis + 1) % 3;
    let c = (axis + 2) % 3;
    let q = grid.index_in_bounds(x, y, z);
    let qb = match b {
        0 => grid.index_in_bounds(wrap_dec(x, nx), y, z),
        1 => grid.index_in_bounds(x, wrap_dec(y, ny), z),
        _ => grid.index_in_bounds(x, y, wrap_dec(z, nz)),
    };
    let qc = match c {
        0 => grid.index_in_bounds(wrap_dec(x, nx), y, z),
        1 => grid.index_in_bounds(x, wrap_dec(y, ny), z),
        _ => grid.index_in_bounds(x, y, wrap_dec(z, nz)),
    };
    let dc = (flux[q][c] as i128) - (flux[qb][c] as i128);
    let db = (flux[q][b] as i128) - (flux[qc][b] as i128);
    h2[c] * dc - h2[b] * db
}

/// Compute the forward curl `(C_a E_a)[x, y, z]` of an `axis`-oriented edge EMF.
fn axis_emf_curl_at(
    grid: PeriodicGrid,
    emf_a: &[i64],
    axis: usize,
    x: usize,
    y: usize,
    z: usize,
) -> [i128; 3] {
    let nx = grid.extents[0];
    let ny = grid.extents[1];
    let nz = grid.extents[2];
    let b = (axis + 1) % 3;
    let c = (axis + 2) % 3;
    let q = grid.index_in_bounds(x, y, z);
    let qp_b = match b {
        0 => grid.index_in_bounds(wrap_inc(x, nx), y, z),
        1 => grid.index_in_bounds(x, wrap_inc(y, ny), z),
        _ => grid.index_in_bounds(x, y, wrap_inc(z, nz)),
    };
    let qp_c = match c {
        0 => grid.index_in_bounds(wrap_inc(x, nx), y, z),
        1 => grid.index_in_bounds(x, wrap_inc(y, ny), z),
        _ => grid.index_in_bounds(x, y, wrap_inc(z, nz)),
    };
    let eq = emf_a[q] as i128;
    let mut out = [0_i128; 3];
    out[b] = (emf_a[qp_c] as i128) - eq;
    out[c] = eq - (emf_a[qp_b] as i128);
    out
}

/// Verify a general total-flux-neutral orientation-split CT substep (without enforcing a
/// specific constitutive law for `emf_a`), checking:
/// 1. Valid geometry, field caps (`|val| < FIELD_CAP`), and positive rational timestep `tau`.
/// 2. Exact zero discrete cell divergence on `before` (`div B^- == 0`).
/// 3. Exact active-axis freeze (`B_a^+ == B_a^-`, hence `P_a(B^+) == P_a(B^-)` identically).
/// 4. Exact CT Faraday update `tau.den * (B^+ - B^-) + tau.num * C_a E_a == 0` (implying `div B^+ == 0`).
/// 5. Exact total-flux neutrality `sum_q P_a(B^+)[q] * E_a[q] == 0` in `I256` (for nonzero
///    guide flux, anchored helicity conservation also tracks the guide-history work term).
/// 6. Exact nonnegative work `sum_q J_a(B^+)[q] * E_a[q] >= 0` and exact Hodge energy identity
///    `tau.den * (||B^-||_W^2 - ||B^+||_W^2) == tau.den * ||B^+ - B^-||_W^2 + 2 * tau.num * work`.
pub fn verify_neutral_ct_stage(
    grid: PeriodicGrid,
    axis: u8,
    tau: RationalScale,
    before: &[[i64; 3]],
    after: &[[i64; 3]],
    emf_a: &[i64],
) -> NeutralOutcome {
    if axis >= 3 {
        return NeutralOutcome::Rejected(NeutralReject::Shape);
    }
    let Some(sites) = grid.site_count() else {
        return NeutralOutcome::Rejected(NeutralReject::Shape);
    };
    if before.len() != sites || after.len() != sites || emf_a.len() != sites {
        return NeutralOutcome::Rejected(NeutralReject::Shape);
    }
    if !tau.is_valid() {
        return NeutralOutcome::Rejected(NeutralReject::Cap);
    }
    let mut idx = 0_usize;
    while idx < sites {
        let bm = before[idx];
        let bp = after[idx];
        let e = emf_a[idx];
        if e <= -FIELD_CAP || e >= FIELD_CAP {
            return NeutralOutcome::Rejected(NeutralReject::Cap);
        }
        let mut comp = 0_usize;
        while comp < 3 {
            if bm[comp] <= -FIELD_CAP
                || bm[comp] >= FIELD_CAP
                || bp[comp] <= -FIELD_CAP
                || bp[comp] >= FIELD_CAP
            {
                return NeutralOutcome::Rejected(NeutralReject::Cap);
            }
            comp += 1;
        }
        idx += 1;
    }

    let ax = axis as usize;
    let nx = grid.extents[0];
    let ny = grid.extents[1];
    let nz = grid.extents[2];
    let h2 = grid.h2();
    let tau_num = tau.num as i128;
    let tau_den = tau.den as i128;

    let mut neutral_dot = I256::ZERO;
    let mut work_dot = I256::ZERO;
    let mut dual_norm_sq: U256 = [0, 0, 0, 0];
    let mut dual_current_dot = I256::ZERO;
    let mut energy_loss = I256::ZERO;
    let mut delta_norm_sq: U256 = [0, 0, 0, 0];

    let mut z = 0_usize;
    while z < nz {
        let mut y = 0_usize;
        while y < ny {
            let mut x = 0_usize;
            while x < nx {
                let q = grid.index_in_bounds(x, y, z);
                let bm = before[q];
                let bp = after[q];

                // 1. Exact zero discrete cell divergence on `before`.
                let qx = grid.index_in_bounds(wrap_inc(x, nx), y, z);
                let qy = grid.index_in_bounds(x, wrap_inc(y, ny), z);
                let qz = grid.index_in_bounds(x, y, wrap_inc(z, nz));
                let div_before = ((before[qx][0] as i128) - (bm[0] as i128))
                    + ((before[qy][1] as i128) - (bm[1] as i128))
                    + ((before[qz][2] as i128) - (bm[2] as i128));
                if div_before != 0 {
                    return NeutralOutcome::Rejected(NeutralReject::NonZeroDivergence);
                }

                // 2. Exact freeze of active axis component B_a^+ == B_a^-.
                if bp[ax] != bm[ax] {
                    return NeutralOutcome::Rejected(NeutralReject::AxisNotFrozen);
                }

                // 3. Exact CT Faraday update: tau_den * (B^+ - B^-) + tau_num * C_a E_a == 0.
                let curl_e = axis_emf_curl_at(grid, emf_a, ax, x, y, z);
                let mut comp = 0_usize;
                while comp < 3 {
                    let db = (bp[comp] as i128) - (bm[comp] as i128);
                    let Some(lhs) = tau_den.checked_mul(db) else {
                        return NeutralOutcome::Rejected(NeutralReject::Overflow);
                    };
                    let Some(rhs_term) = tau_num.checked_mul(curl_e[comp]) else {
                        return NeutralOutcome::Rejected(NeutralReject::Overflow);
                    };
                    let Some(res) = lhs.checked_add(rhs_term) else {
                        return NeutralOutcome::Rejected(NeutralReject::Overflow);
                    };
                    if res != 0 {
                        return NeutralOutcome::Rejected(NeutralReject::FaradayMismatch);
                    }

                    // Accumulate exact Hodge energy loss and displacement norm squared.
                    let bm_c = bm[comp] as i128;
                    let bp_c = bp[comp] as i128;
                    let w = h2[comp];
                    // (bm^2 - bp^2) = (bm - bp) * (bm + bp) avoids squaring overflow in i128.
                    let Some(diff_sq) = (bm_c - bp_c).checked_mul(bm_c + bp_c) else {
                        return NeutralOutcome::Rejected(NeutralReject::Overflow);
                    };
                    let Some(w_loss) = w.checked_mul(diff_sq) else {
                        return NeutralOutcome::Rejected(NeutralReject::Overflow);
                    };
                    let Some(next_loss) = energy_loss.checked_add(I256::from_i128(w_loss)) else {
                        return NeutralOutcome::Rejected(NeutralReject::Overflow);
                    };
                    energy_loss = next_loss;

                    let Some(db_sq) = db.checked_mul(db) else {
                        return NeutralOutcome::Rejected(NeutralReject::Overflow);
                    };
                    let Some(w_db_sq) = w.checked_mul(db_sq) else {
                        return NeutralOutcome::Rejected(NeutralReject::Overflow);
                    };
                    let Some(next_dn) = u256_add(delta_norm_sq, u256_from_u128(w_db_sq as u128))
                    else {
                        return NeutralOutcome::Rejected(NeutralReject::Overflow);
                    };
                    delta_norm_sq = next_dn;
                    comp += 1;
                }

                // 4. Dual field P_a(B^+), weighted adjoint current J_a(B^+), neutrality, and work.
                let p_q = dual_field_at(grid, after, ax, x, y, z);
                let j_q = weighted_curl_at(grid, h2, after, ax, x, y, z);
                let e_q = emf_a[q] as i128;

                let Some(pe) = p_q.checked_mul(e_q) else {
                    return NeutralOutcome::Rejected(NeutralReject::Overflow);
                };
                let Some(next_neutral) = neutral_dot.checked_add(I256::from_i128(pe)) else {
                    return NeutralOutcome::Rejected(NeutralReject::Overflow);
                };
                neutral_dot = next_neutral;

                let Some(je) = j_q.checked_mul(e_q) else {
                    return NeutralOutcome::Rejected(NeutralReject::Overflow);
                };
                let Some(next_work) = work_dot.checked_add(I256::from_i128(je)) else {
                    return NeutralOutcome::Rejected(NeutralReject::Overflow);
                };
                work_dot = next_work;

                let Some(p_sq) = p_q.checked_mul(p_q) else {
                    return NeutralOutcome::Rejected(NeutralReject::Overflow);
                };
                let Some(next_d) = u256_add(dual_norm_sq, u256_from_u128(p_sq as u128)) else {
                    return NeutralOutcome::Rejected(NeutralReject::Overflow);
                };
                dual_norm_sq = next_d;

                let Some(pj) = p_q.checked_mul(j_q) else {
                    return NeutralOutcome::Rejected(NeutralReject::Overflow);
                };
                let Some(next_s) = dual_current_dot.checked_add(I256::from_i128(pj)) else {
                    return NeutralOutcome::Rejected(NeutralReject::Overflow);
                };
                dual_current_dot = next_s;

                x += 1;
            }
            y += 1;
        }
        z += 1;
    }

    if !neutral_dot.is_zero() {
        return NeutralOutcome::Rejected(NeutralReject::NotNeutral);
    }
    if !work_dot.is_nonneg() {
        return NeutralOutcome::Rejected(NeutralReject::NegativeWork);
    }

    // 5. Verify exact Hodge energy dissipation identity in I256:
    //    tau_den * (||B^-||_W^2 - ||B^+||_W^2) == tau_den * ||B^+ - B^-||_W^2 + 2 * tau_num * work.
    let td = I256::from_i128(tau_den);
    let two_tn = I256::from_i128(2 * tau_num);
    let Some(lhs_e) = td.checked_mul(energy_loss) else {
        return NeutralOutcome::Rejected(NeutralReject::Overflow);
    };
    let Some(rhs_dn) = td.checked_mul(I256::from_u256(delta_norm_sq)) else {
        return NeutralOutcome::Rejected(NeutralReject::Overflow);
    };
    let Some(rhs_w) = two_tn.checked_mul(work_dot) else {
        return NeutralOutcome::Rejected(NeutralReject::Overflow);
    };
    let Some(rhs_e) = rhs_dn.checked_add(rhs_w) else {
        return NeutralOutcome::Rejected(NeutralReject::Overflow);
    };
    if lhs_e != rhs_e || !energy_loss.is_nonneg() {
        return NeutralOutcome::Rejected(NeutralReject::EnergyIdentityMismatch);
    }

    NeutralOutcome::Accepted(NeutralStageSummary {
        axis,
        energy_loss: energy_loss.magnitude(),
        delta_norm_sq,
        work: work_dot.magnitude(),
        dual_norm_sq,
        dual_current_dot,
    })
}

/// Verify an exact global rank-1 orientation-projected backward-Euler substep
/// `E_a = (alpha.num / alpha.den) * Q_a^glob(J_a(B^+))` with zero integer division.
///
/// Runs all checks of [`verify_neutral_ct_stage`] and additionally verifies the exact
/// division-free constitutive law at every edge `q` in `I256`:
/// - When `D = sum P_a^2 == 0`: `alpha.den * E_a[q] == alpha.num * J_a(B^+)[q]`.
/// - When `D > 0`: `alpha.den * D * E_a[q] == alpha.num * (D * J_a(B^+)[q] - S * P_a[q])`,
///   where `S = sum P_a * J_a(B^+)`.
#[allow(clippy::too_many_arguments)]
pub fn verify_global_projector_stage(
    grid: PeriodicGrid,
    axis: u8,
    tau: RationalScale,
    alpha: RationalScale,
    before: &[[i64; 3]],
    after: &[[i64; 3]],
    emf_a: &[i64],
) -> NeutralOutcome {
    if axis >= 3 {
        return NeutralOutcome::Rejected(NeutralReject::Shape);
    }
    let Some(sites) = grid.site_count() else {
        return NeutralOutcome::Rejected(NeutralReject::Shape);
    };
    if before.len() != sites || after.len() != sites || emf_a.len() != sites {
        return NeutralOutcome::Rejected(NeutralReject::Shape);
    }
    if !alpha.is_valid() {
        return NeutralOutcome::Rejected(NeutralReject::Cap);
    }
    let summary = match verify_neutral_ct_stage(grid, axis, tau, before, after, emf_a) {
        NeutralOutcome::Accepted(s) => s,
        NeutralOutcome::Rejected(reason) => return NeutralOutcome::Rejected(reason),
    };

    let ax = axis as usize;
    let nx = grid.extents[0];
    let ny = grid.extents[1];
    let nz = grid.extents[2];
    let h2 = grid.h2();
    let d_zero = u256_is_zero(summary.dual_norm_sq);
    let d_i256 = I256::from_u256(summary.dual_norm_sq);
    let s_i256 = summary.dual_current_dot;
    let a_num = I256::from_i128(alpha.num as i128);
    let a_den = I256::from_i128(alpha.den as i128);
    let lhs_scale = if d_zero {
        a_den
    } else {
        let Some(prod) = a_den.checked_mul(d_i256) else {
            return NeutralOutcome::Rejected(NeutralReject::Overflow);
        };
        prod
    };

    let mut z = 0_usize;
    while z < nz {
        let mut y = 0_usize;
        while y < ny {
            let mut x = 0_usize;
            while x < nx {
                let q = grid.index_in_bounds(x, y, z);
                let j_q = I256::from_i128(weighted_curl_at(grid, h2, after, ax, x, y, z));
                let e_q = I256::from_i128(emf_a[q] as i128);
                let Some(lhs) = lhs_scale.checked_mul(e_q) else {
                    return NeutralOutcome::Rejected(NeutralReject::Overflow);
                };
                let rhs_inner = if d_zero {
                    j_q
                } else {
                    let p_q = I256::from_i128(dual_field_at(grid, after, ax, x, y, z));
                    let Some(dj) = d_i256.checked_mul(j_q) else {
                        return NeutralOutcome::Rejected(NeutralReject::Overflow);
                    };
                    let Some(sp) = s_i256.checked_mul(p_q) else {
                        return NeutralOutcome::Rejected(NeutralReject::Overflow);
                    };
                    let Some(diff) = dj.checked_sub(sp) else {
                        return NeutralOutcome::Rejected(NeutralReject::Overflow);
                    };
                    diff
                };
                let Some(rhs) = a_num.checked_mul(rhs_inner) else {
                    return NeutralOutcome::Rejected(NeutralReject::Overflow);
                };
                if lhs != rhs {
                    return NeutralOutcome::Rejected(NeutralReject::ProjectorLawMismatch);
                }
                x += 1;
            }
            y += 1;
        }
        z += 1;
    }

    NeutralOutcome::Accepted(summary)
}
