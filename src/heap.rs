//! The objects of the engine's bytecode.

use core::cell::{Cell, RefCell};

/// Objects, which are where they were made until all of them go: the words of each are its record and its fields. A reference is an address, or 0.
#[derive(Debug, Default)]
pub struct Heap {
    objects: RefCell<Vec<Box<[Cell<u64>]>>>,
}

impl Heap {
    /// [`make`](Self::make) for machine code.
    pub(crate) const MAKE: native_fn!(fn(&Self, u64, u64) -> u64) = Self::make_for_code;

    native_fn! {
        fn make_for_code(&self, record: u64, fields: u64) -> u64 {
            self.make(u32::try_from(record).expect("a record"), usize::try_from(fields).expect("a few fields"))
        }
    }

    /// How many there are.
    pub(crate) fn count(&self) -> usize {
        self.objects.borrow().len()
    }

    pub(crate) fn address(&self) -> usize {
        core::ptr::from_ref(self).expose_provenance()
    }

    /// Where the `i`-th field is in an object.
    pub(crate) fn offset(i: usize) -> Result<i32, String> {
        i32::try_from(8 * i + 8).map_err(|e| e.to_string())
    }

    /// A new object of so many fields, all 0.
    pub(crate) fn make(&self, record: u32, fields: usize) -> u64 {
        let object: Box<[Cell<u64>]> = core::iter::once(record.into()).chain(core::iter::repeat_n(0, fields)).map(Cell::new).collect();
        let address = object.as_ptr().expose_provenance() as u64;
        self.objects.borrow_mut().push(object);
        address
    }

    /// The field of an object of that record, which has it; `None` when the reference is to another or to nothing.
    #[inline]
    pub(crate) fn field(&self, object: u64, record: u32, i: u32) -> Option<&Cell<u64>> {
        (object != 0 && self.word(object, 0).get() == u64::from(record)).then(|| self.word(object, Self::offset(i as usize).expect("a field")))
    }

    /// The word at that offset of an object, which has it.
    #[expect(clippy::unused_self, reason = "the word is there as long as it is")]
    pub(crate) fn word(&self, object: u64, offset: i32) -> &Cell<u64> {
        let address = usize::try_from(object).expect("an address").wrapping_add_signed(offset as isize);
        // SAFETY: a reference is to one of `objects`, which stay as long as this does: sound bytecode makes none of anything else, and takes none
        unsafe { &*core::ptr::with_exposed_provenance(address) }
    }
}
