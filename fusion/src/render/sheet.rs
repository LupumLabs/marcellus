use super::MAX_DIMENSION;
use crate::mhd::Sheet;
use affectio::Computation;
use alloc::vec::Vec;
use core::fmt;
use hce::{BudgetExceeded, WorkMeter, WorkUsage};

/// A full-screen triangle with `sheet_vertex` and `sheet_fragment`.
/// Bind group zero as documented on [`SheetDraw`]. Use an sRGB target.
pub const SHEET_WGSL: &str = concat!(
    include_str!("palette.wgsl"),
    "\n",
    include_str!("whitney_lic.wgsl"),
    "\n",
    include_str!("diverging_slice.wgsl"),
);

/// Maximum number of potential isolines in one draw.
pub const MAX_LEVELS: usize = 32;
/// Maximum total number of midpoint steps across both directions.
pub const MAX_LIC_STEPS: u8 = 28;

const SIDE: usize = 64;
const CELLS: usize = SIDE * SIDE;
const VERTICES: usize = (SIDE + 1) * (SIDE + 1);
const EDGES: usize = 2 * SIDE * (SIDE + 1);

/// Inputs refused before a draw can be published.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum SheetError {
    /// Each target dimension must be positive and at most [`MAX_DIMENSION`].
    Extent,
    /// The symmetric color limit must be positive, normal and cover every axial sample.
    Limit,
    /// Too many levels or more emphasized levels than contours.
    Levels,
    /// A contour value is non-finite or subnormal.
    Level(usize),
    /// The two convolution arms need equal, bounded lengths.
    Steps,
    /// A nonzero field value would be lost on conversion or flushed by the device.
    Range,
    /// Insufficient work for the complete draw.
    Budget(BudgetExceeded),
    /// Staging storage was unavailable.
    Allocation,
}

impl fmt::Display for SheetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Extent => f.write_str("invalid sheet viewport size"),
            Self::Limit => f.write_str("invalid axial field limit"),
            Self::Levels => f.write_str("invalid sheet contour count"),
            Self::Level(i) => write!(f, "invalid sheet contour at index {i}"),
            Self::Steps => f.write_str("invalid line integral convolution length"),
            Self::Range => f.write_str("sheet value outside portable shader range"),
            Self::Budget(e) => e.fmt(f),
            Self::Allocation => f.write_str("sheet staging allocation failed"),
        }
    }
}

impl core::error::Error for SheetError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Budget(error) => Some(error),
            _ => None,
        }
    }
}

/// Display parameters for a periodic reconnection sheet.
/// All overlays are off in [`SheetStyle::new`].
#[derive(Clone, Copy, Debug)]
pub struct SheetStyle<'a> {
    /// Symmetric color domain in T.
    pub limit: f32,
    /// Axial potential contours in Wb, painted in slice order.
    pub levels: &'a [f32],
    /// Paint this many trailing contours with heavier strokes.
    pub emphasized: u8,
    /// Total midpoint steps, even and at most [`MAX_LIC_STEPS`]. Zero disables LIC.
    pub lic_steps: u8,
    /// Mark zero crossings of the triangulated cell-center field.
    pub zero_contour: bool,
    /// Mark sixteenth intervals along the viewport boundary.
    pub ticks: bool,
    /// Mark the two reference sites of the symmetric double Harris experiment.
    pub harris_sites: bool,
}

/// One admitted view. The host binds four read-only storage buffers and
/// one uniform, then draws vertices 0..3 once. Encode words little-endian.
pub struct SheetDraw<'a> {
    extent: [u32; 2],
    axial: &'a [f32],
    potential: Vec<f32>,
    increments: Vec<f32>,
    levels: &'a [f32],
    uniform: [u32; 8],
}

impl SheetDraw<'_> {
    /// Width and height in pixels for this draw.
    pub fn extent(&self) -> [u32; 2] {
        self.extent
    }

    /// Storage bindings 0 through 3 contain cell Bz, periodic vertex
    /// potential, signed x then y edge increments and levels. Empty levels
    /// bind one unused word to satisfy the shader's minimum binding size.
    pub fn storage(&self) -> [&[f32]; 4] {
        [self.axial, &self.potential, &self.increments, self.levels]
    }

    /// The 32-byte `Plane` uniform at binding 4, as eight native words.
    pub fn uniform(&self) -> [u32; 8] {
        self.uniform
    }
}

impl<'a> SheetStyle<'a> {
    /// Plain axial field with the given positive color limit in T.
    pub const fn new(limit: f32) -> Self {
        Self {
            limit,
            levels: &[],
            emphasized: 0,
            lic_steps: 0,
            zero_contour: false,
            ticks: false,
            harris_sites: false,
        }
    }

    /// Plan one 64 × 64 periodic sheet at the given target extent.
    /// Running the plan charges staging plus a worst-case sample budget
    /// before reading field data or allocating either staging buffer.
    /// Each output pixel pays for one cell, four samples per enabled
    /// contour field, one read per level and four per midpoint step.
    /// The charge counts logical samples, independent of GPU helper lanes.
    /// Later data errors retain this reservation.
    pub fn draw(
        self,
        sheet: &'a Sheet,
        extent: [u32; 2],
    ) -> Computation<'a, (), WorkMeter, Result<SheetDraw<'a>, SheetError>> {
        Computation::defer(move |(), meter| self.prepare(sheet, extent, meter))
    }

    fn prepare(
        self,
        sheet: &'a Sheet,
        extent: [u32; 2],
        meter: &mut WorkMeter,
    ) -> Result<SheetDraw<'a>, SheetError> {
        if !extent.into_iter().all(|d| (1..=MAX_DIMENSION).contains(&d)) {
            return Err(SheetError::Extent);
        }
        if !self.limit.is_normal() || self.limit < 0. {
            return Err(SheetError::Limit);
        }
        if self.lic_steps > MAX_LIC_STEPS || !self.lic_steps.is_multiple_of(2) {
            return Err(SheetError::Steps);
        }
        if self.levels.len() > MAX_LEVELS || usize::from(self.emphasized) > self.levels.len() {
            return Err(SheetError::Levels);
        }
        let count = self.levels.len() as u64;
        let steps = u64::from(self.lic_steps);
        let contours = count != 0;
        let pixels = u64::from(extent[0]) * u64::from(extent[1]);
        // Two edge reads per direction sample, two samples per midpoint step.
        // A level set reuses the four vertex reads across all thresholds.
        let reads =
            1 + 4 * u64::from(self.zero_contour) + 4 * u64::from(contours) + count + 4 * steps;
        let actions = 1
            + u64::from(self.zero_contour)
            + u64::from(self.ticks)
            + u64::from(self.harris_sites)
            + count
            + 2 * steps;
        let staging = (CELLS + VERTICES + EDGES) as u64 + count;
        meter
            .charge(WorkUsage {
                read_words: staging + reads * pixels,
                actions: staging + actions * pixels,
                rounds: 2 + count + steps,
            })
            .map_err(SheetError::Budget)?;
        for (i, &level) in self.levels.iter().enumerate() {
            if !portable(level) {
                return Err(SheetError::Level(i));
            }
        }
        let axial = sheet.axial_field();
        for &value in axial {
            if !portable(value) {
                return Err(SheetError::Range);
            }
            if value.abs() > self.limit {
                return Err(SheetError::Limit);
            }
        }
        let mut potential = Vec::new();
        potential
            .try_reserve_exact(VERTICES)
            .map_err(|_| SheetError::Allocation)?;
        for y in 0..=SIDE {
            for x in 0..=SIDE {
                let value = sheet.potential()[x % SIDE + SIDE * (y % SIDE)];
                let sample = value as f32;
                if value != 0. && !sample.is_normal() {
                    return Err(SheetError::Range);
                }
                potential.push(sample);
            }
        }
        let mut increments = Vec::new();
        increments
            .try_reserve_exact(EDGES)
            .map_err(|_| SheetError::Allocation)?;
        increments.extend(sheet.planar_increments());
        let layers = u32::from(steps != 0)
            | u32::from(contours) << 1
            | u32::from(self.zero_contour) << 2
            | u32::from(self.ticks) << 3
            | u32::from(self.harris_sites) << 4;
        Ok(SheetDraw {
            extent,
            axial,
            potential,
            increments,
            levels: if contours { self.levels } else { &[0.] },
            uniform: [
                SIDE as u32,
                SIDE as u32,
                layers,
                count as u32,
                self.limit.to_bits(),
                u32::from(self.emphasized),
                u32::from(self.lic_steps),
                0,
            ],
        })
    }
}

fn portable(x: f32) -> bool {
    x == 0. || x.is_normal()
}
