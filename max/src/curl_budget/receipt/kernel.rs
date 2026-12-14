pub(super) enum ReceiptRhsClearing {
    Inexact,
    OutOfRange,
    Cleared(i32),
}

pub(super) fn clear_rhs(moment: i64, denominator: u32, scale: u32) -> ReceiptRhsClearing {
    let scaled = moment as i128 * scale as i128;
    let divisor = denominator as i128;
    if scaled % divisor != 0 {
        return ReceiptRhsClearing::Inexact;
    }
    let rhs = scaled / divisor;
    let word = rhs as i32;
    if word as i128 != rhs {
        return ReceiptRhsClearing::OutOfRange;
    }
    ReceiptRhsClearing::Cleared(word)
}
