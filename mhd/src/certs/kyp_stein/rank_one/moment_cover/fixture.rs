//! Test-only transcription of the pinned archive. A blank line separates nodes.

use super::{Axis, Node, Pencil::*, Region, Row, Test, verify_region};

const FIXTURE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/rank_one_moment_cover.txt"
));

enum Instruction {
    Split(Axis),
    Leaf(Vec<Row>),
}

fn row(line: &str) -> Row {
    let mut fields = line.split_ascii_whitespace();
    let weight = fields.next().unwrap().parse().unwrap();
    let tag = fields.next().unwrap();
    let component = |_| fields.next().unwrap().parse().unwrap();
    let test = match tag {
        "minus_g1" => Test::MinusG1,
        "g2" => Test::G2,
        "mixed_01" => Test::Mixed(std::array::from_fn(component)),
        _ => {
            let (kind, block) = tag.split_once('_').unwrap();
            let pencil = match block {
                "0" => Lower14,
                "1" => Lower23,
                "2" => Upper14,
                "3" => Upper23,
                _ => panic!("unknown pencil {block}"),
            };
            match kind {
                "self" => Test::Square(pencil, std::array::from_fn(component)),
                "Y" => Test::WithY(pencil, std::array::from_fn(component)),
                _ => panic!("unknown test {tag}"),
            }
        }
    };
    assert_eq!(fields.next(), None, "unexpected trailing data in {line}");
    Row { weight, test }
}

#[test]
fn pinned_outer_and_pilot() {
    let mut blocks = FIXTURE.trim_end().split("\n\n");
    for (region, leaves) in [
        (Region::Pilot, 14),
        (Region::Fast, 166),
        (Region::Low, 100),
        (Region::High, 68),
    ] {
        assert_eq!(blocks.next().unwrap(), format!("{region:?}"));
        let instructions: Vec<_> = blocks
            .by_ref()
            .take(2 * leaves - 1)
            .map(|block| match block {
                "Speed" => Instruction::Split(Axis::Speed),
                "Transverse" => Instruction::Split(Axis::Transverse),
                _ => Instruction::Leaf(block.lines().map(row).collect()),
            })
            .collect();
        assert_eq!(instructions.len(), 2 * leaves - 1);
        let nodes: Vec<_> = instructions
            .iter()
            .map(|instruction| match instruction {
                Instruction::Split(axis) => Node::Split(*axis),
                Instruction::Leaf(rows) => Node::Leaf(rows),
            })
            .collect();
        verify_region(region, &nodes).unwrap_or_else(|err| panic!("{region:?}: {err}"));
    }
    assert_eq!(blocks.next(), None);
}

pub(super) fn first_pilot() -> (super::Cell, Vec<Row>) {
    let mut blocks = FIXTURE.split("\n\n");
    assert_eq!(blocks.next(), Some("Pilot"));
    let mut cell = super::root(Region::Pilot);
    for axis in [
        Axis::Speed,
        Axis::Transverse,
        Axis::Transverse,
        Axis::Transverse,
    ] {
        assert_eq!(blocks.next().unwrap(), format!("{axis:?}"));
        cell = super::bisect(cell, axis).unwrap().0;
    }
    (cell, blocks.next().unwrap().lines().map(row).collect())
}
