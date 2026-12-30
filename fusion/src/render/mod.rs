//! Fixed host shaders and their bounded, device-independent inputs.
//!
//! The host owns the render target, resource uploads and submission. A
//! successful plan pays for one draw at the admitted extent and sample
//! ceiling for that pass.

mod camera;
mod ribbon;
mod sheet;
mod shell;
mod volume;

pub use camera::{DrawError, Orthographic};
pub use ribbon::{MAX_RIBBONS, RIBBON_WGSL, RibbonDraw, RibbonStyle};
pub use sheet::{MAX_LEVELS, MAX_LIC_STEPS, SHEET_WGSL, SheetDraw, SheetError, SheetStyle};
pub use shell::{SHELL_WGSL, ShellDraw, ShellStyle};
pub use volume::{
    Integration, MAX_RAY_WORK, MAX_VOLUME_PIXELS, OpticalPixel, OpticalRay, PacketView,
    VOLUME_WGSL, VolumeDraw, VolumeError, VolumeImage, VolumeStyle, WalkError,
};

/// Maximum width or height of a planned viewport, in physical pixels.
pub const MAX_DIMENSION: u32 = 8192;
