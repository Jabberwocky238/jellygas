//! Executable memory.

/// Where machine code lies. All of it goes with the arena, so nothing may run it, or keep its address, after that.
#[derive(Default)]
pub struct Arena {
    chunks: Vec<Chunk>,
    /// What code takes of the last chunk.
    used: usize,
}

impl Arena {
    const CHUNK: usize = 1 << 20;
    const ALIGN: usize = 16;

    /// The address of a copy of `code` that can be called; `None` when the system gives no memory for it.
    pub fn place(&mut self, code: &[u8]) -> Option<*const u8> {
        let mut at = self.used.next_multiple_of(Self::ALIGN);
        if self.chunks.last().is_none_or(|c| at + code.len() > c.len()) {
            self.chunks.push(Chunk::new(code.len().max(1).next_multiple_of(Self::CHUNK))?);
            at = 0;
        }
        self.used = at + code.len();
        self.chunks.last_mut().map(|c| c.write(at, code))
    }
}

/// Memory that is written at one address and runs at another: no page is both.
#[cfg(target_os = "linux")]
struct Chunk {
    write: *mut u8,
    run: *mut u8,
    len: usize,
}

#[cfg(target_os = "linux")]
impl Chunk {
    fn new(len: usize) -> Option<Self> {
        unsafe {
            let fd = libc::memfd_create(c"jellygas".as_ptr(), libc::MFD_CLOEXEC);
            if fd < 0 {
                return None;
            }
            let ok = libc::off_t::try_from(len).is_ok_and(|n| libc::ftruncate(fd, n) == 0);
            let map = |prot| if ok { libc::mmap(core::ptr::null_mut(), len, prot, libc::MAP_SHARED, fd, 0) } else { libc::MAP_FAILED };
            let (write, run) = (map(libc::PROT_READ | libc::PROT_WRITE), map(libc::PROT_READ | libc::PROT_EXEC));
            libc::close(fd);
            // Dropped, it unmaps what was mapped
            let chunk = Self { write: write.cast(), run: run.cast(), len };
            (write != libc::MAP_FAILED && run != libc::MAP_FAILED).then_some(chunk)
        }
    }

    fn len(&self) -> usize {
        self.len
    }

    fn write(&mut self, at: usize, code: &[u8]) -> *const u8 {
        assert!(at + code.len() <= self.len, "code outside its chunk");
        unsafe {
            core::ptr::copy_nonoverlapping(code.as_ptr(), self.write.add(at), code.len());
            let run = self.run.add(at).cast_const();
            clear_cache::clear_cache(run, run.add(code.len()));
            run
        }
    }
}

#[cfg(target_os = "linux")]
impl Drop for Chunk {
    fn drop(&mut self) {
        for at in [self.write, self.run] {
            if at.cast() != libc::MAP_FAILED {
                unsafe { libc::munmap(at.cast(), self.len) };
            }
        }
    }
}

// Not shared: only `Arena::place` writes, through `&mut`
#[cfg(target_os = "linux")]
unsafe impl Send for Chunk {}

#[cfg(not(target_os = "linux"))]
struct Chunk(region::Allocation);

#[cfg(not(target_os = "linux"))]
impl Chunk {
    fn new(len: usize) -> Option<Self> {
        region::alloc(len, region::Protection::READ_WRITE_EXECUTE).ok().map(Self)
    }

    fn len(&self) -> usize {
        self.0.len()
    }

    fn write(&mut self, at: usize, code: &[u8]) -> *const u8 {
        assert!(at + code.len() <= self.len(), "code outside its chunk");
        // On Apple's processors a thread can either write such memory or run it
        #[cfg(all(target_vendor = "apple", target_arch = "aarch64"))]
        let writable = |yes: bool| unsafe { libc::pthread_jit_write_protect_np(libc::c_int::from(!yes)) };
        #[cfg(not(all(target_vendor = "apple", target_arch = "aarch64")))]
        let writable = |_: bool| {};
        unsafe {
            let to = self.0.as_mut_ptr::<u8>().add(at);
            writable(true);
            core::ptr::copy_nonoverlapping(code.as_ptr(), to, code.len());
            writable(false);
            clear_cache::clear_cache(to.cast_const(), to.add(code.len()).cast_const());
            to.cast_const()
        }
    }
}
