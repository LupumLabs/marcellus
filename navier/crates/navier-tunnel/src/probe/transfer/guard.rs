#[derive(Clone, Copy)]
pub(crate) struct GuardWindow {
    pub(crate) lower: u64,
    pub(crate) upper: u64,
    pub(crate) priority: u8,
}

// The caller supplies ordered words from outward nonnegative time windows.
// Priorities 0 through 3 are physical terminals with a defined exact tie rule.
pub(crate) fn check_guard_before(selected: GuardWindow, other: GuardWindow) -> bool {
    selected.upper < other.lower
        || (selected.lower == selected.upper
            && other.lower == other.upper
            && selected.upper == other.lower
            && selected.priority < 4
            && selected.priority < other.priority)
}
