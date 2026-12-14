/// Both directions are distinct one-bit shared-face masks from Domain.
pub(crate) fn admits_interior(stencil: u8, toward_start: u8, toward_finish: u8) -> bool {
    toward_start != toward_finish && stencil == (toward_start | toward_finish)
}
