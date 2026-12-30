//! Buffers that lie on the stack. Those of the standard library take memory from the
//! allocator and end the process if there is none.

use std::io::{self, Read, Write};

/// In bytes, little enough for any stack.
pub(super) const SIZE: usize = 1 << 13;

/// Gathers bytes for a file. What it still holds is lost unless
/// [`finish`](Self::finish) succeeds. After an error the file is of no use.
pub(super) struct Buffered<W> {
    out: W,
    bytes: [u8; SIZE],
    held: usize,
}

impl<W: Write> Buffered<W> {
    pub(super) fn new(out: W) -> Self {
        Self {
            out,
            bytes: [0; SIZE],
            held: 0,
        }
    }

    /// Writes the rest and gives the file back.
    pub(super) fn finish(mut self) -> io::Result<W> {
        self.empty()?;
        Ok(self.out)
    }

    fn empty(&mut self) -> io::Result<()> {
        self.out.write_all(&self.bytes[..self.held])?;
        self.held = 0;
        Ok(())
    }
}

impl<W: Write> Write for Buffered<W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if self.held == SIZE {
            self.empty()?;
        }
        let free = &mut self.bytes[self.held..];
        let count = bytes.len().min(free.len());
        free[..count].copy_from_slice(&bytes[..count]);
        self.held += count;
        Ok(count)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.empty()?;
        self.out.flush()
    }
}

/// Reads a file ahead.
pub(super) struct Ahead<R> {
    source: R,
    bytes: [u8; SIZE],
    /// Of the bytes, the first that is not yet given out and the end of those read.
    next: usize,
    end: usize,
}

impl<R: Read> Ahead<R> {
    pub(super) fn new(source: R) -> Self {
        Self {
            source,
            bytes: [0; SIZE],
            next: 0,
            end: 0,
        }
    }
}

impl<R: Read> Read for Ahead<R> {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        if self.next == self.end {
            self.end = self.source.read(&mut self.bytes)?;
            self.next = 0;
        }
        let ready = &self.bytes[self.next..self.end];
        let count = out.len().min(ready.len());
        out[..count].copy_from_slice(&ready[..count]);
        self.next += count;
        Ok(count)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Takes or gives at most 1000 bytes at a time, after a call that is interrupted.
    struct Slow<T> {
        inner: T,
        calls: usize,
    }

    impl<T> Slow<T> {
        fn new(inner: T) -> Self {
            Self { inner, calls: 0 }
        }

        fn admit(&mut self, len: usize) -> io::Result<usize> {
            self.calls += 1;
            if self.calls % 2 == 1 {
                return Err(io::ErrorKind::Interrupted.into());
            }
            Ok(len.min(1000))
        }
    }

    impl Write for Slow<Vec<u8>> {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            let count = self.admit(bytes.len())?;
            self.inner.write(&bytes[..count])
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    impl Read for Slow<&[u8]> {
        fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
            let count = self.admit(out.len())?;
            self.inner.read(&mut out[..count])
        }
    }

    #[test]
    fn every_byte_goes_through_once_and_in_order() {
        for len in [0, 1, SIZE - 1, SIZE, SIZE + 1, 3 * SIZE + 7] {
            let bytes: Vec<u8> = (0..len).map(|k| (k % 251) as u8).collect();
            for piece in [1, 8, 1000, SIZE, 2 * SIZE + 1] {
                let mut out = Buffered::new(Slow::new(Vec::new()));
                let mut source = Ahead::new(Slow::new(&bytes[..]));
                let mut read = vec![0; len];
                for (from, to) in bytes.chunks(piece).zip(read.chunks_mut(piece)) {
                    out.write_all(from).unwrap();
                    source.read_exact(to).unwrap();
                }
                assert!(out.finish().unwrap().inner == bytes, "{len} {piece}");
                assert!(read == bytes, "{len} {piece}");
                let end = source.read_exact(&mut [0]).unwrap_err();
                assert_eq!(end.kind(), io::ErrorKind::UnexpectedEof);
            }
        }
    }
}
