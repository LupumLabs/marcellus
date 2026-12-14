//! The Lean record of the N4 chain against
//! `proofs/Navier/Stokes3Analytic/N4Record.lean`, whose module docstring
//! pins the block's SHA256.
use super::terminal_continuation::{chain, operands, rational, records};
use std::path::Path;

/// SHA256 of the block between `-- BEGIN N4 RECORD` and `-- END N4 RECORD`.
const N4_RECORD_SHA256: &str = "59d8b4362c6b68696409afa2572bb40a4a264dcf80a0c4dd0d9e2b00d252d3ef";
const N4_RECORD_FILE: &str = "proofs/Navier/Stokes3Analytic/N4Record.lean";

/// FIPS 180-4 SHA-256 as lowercase hex. Duplicates the reference slice's
/// `fixtures::reference::sha256`; merge once both are on `dev`.
fn sha256(bytes: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let mut message = bytes.to_vec();
    message.push(0x80);
    while message.len() % 64 != 56 {
        message.push(0);
    }
    message.extend_from_slice(&(bytes.len() as u64 * 8).to_be_bytes());
    for block in message.as_chunks::<64>().0 {
        let mut w = [0_u32; 64];
        for (i, word) in block.as_chunks::<4>().0.iter().enumerate() {
            w[i] = u32::from_be_bytes(*word);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add((e & f) ^ (!e & g))
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let t2 = s0.wrapping_add((a & b) ^ (a & c) ^ (b & c));
            [hh, g, f, e, d, c, b, a] = [g, f, e, d.wrapping_add(t1), c, b, a, t1.wrapping_add(t2)];
        }
        for (state, value) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *state = state.wrapping_add(value);
        }
    }
    h.iter().map(|word| format!("{word:08x}")).collect()
}

fn n4_region() -> (String, String) {
    let chain = chain(records(&operands()).unwrap()).unwrap();
    (
        chain.lean_record("n4").unwrap(),
        chain.lean_region("n4", &rational("1")).unwrap(),
    )
}

#[test]
fn sha256_matches_the_standard_vectors() {
    assert_eq!(
        sha256(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        sha256(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    assert_eq!(
        sha256(&[b'a'; 1000]),
        "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3"
    );
}

#[test]
fn n4_record_has_the_pinned_digest() {
    let (record, _) = n4_region();
    assert_eq!(record.matches('⟨').count(), 160);
    assert_eq!(sha256(record.as_bytes()), N4_RECORD_SHA256);
}

#[test]
fn n4_region_reproduces_the_lean_file() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(N4_RECORD_FILE);
    let file = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("{} is unreadable: {e}", path.display()));
    let (_, region) = n4_region();
    n4_region_reproduces_text(&region, &file);
}

fn n4_region_reproduces_text(region: &str, file: &str) {
    let generated: Vec<_> = file
        .lines()
        .skip_while(|line| *line != "-- BEGIN N4 RECORD")
        .collect();
    assert!(
        !generated.is_empty(),
        "{N4_RECORD_FILE} has no BEGIN marker"
    );
    let emitted: Vec<_> = region.lines().collect();
    let Some((generated, postlude)) = generated.split_at_checked(emitted.len()) else {
        panic!("{N4_RECORD_FILE} ends inside the region");
    };
    let differing = generated
        .iter()
        .zip(&emitted)
        .position(|(file, emitted)| file != emitted);
    assert_eq!(differing, None, "first differing line of the region");
    // The hand-written `n4_contract` follows the generated region.
    let [blank, contract, ..] = postlude else {
        panic!("{N4_RECORD_FILE} ends before the n4_contract postlude");
    };
    assert_eq!(*blank, "");
    assert!(contract.starts_with("/-- The N4 chain on"));
}

const SYNTHETIC_N4_REGION: &str = "-- BEGIN N4 RECORD\nrecord\n-- END N4 RECORD\n\nstatements\n";

#[test]
fn n4_region_reproduction_accepts_lf_and_crlf() {
    let file = format!(
        "-- Preamble mentions -- BEGIN N4 RECORD\n{SYNTHETIC_N4_REGION}\n\
         /-- The N4 chain on a synthetic fixture. -/\n"
    );
    n4_region_reproduces_text(SYNTHETIC_N4_REGION, &file);
    n4_region_reproduces_text(SYNTHETIC_N4_REGION, &file.replace('\n', "\r\n"));
}

#[test]
#[should_panic(expected = "ends before the n4_contract postlude")]
fn n4_region_reproduction_rejects_a_truncated_postlude() {
    n4_region_reproduces_text(SYNTHETIC_N4_REGION, &format!("{SYNTHETIC_N4_REGION}\n"));
}
