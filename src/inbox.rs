//! What other threads leave for the one the engine runs on. Without locks: nobody waits for anybody.

use core::ptr;
use core::sync::atomic::{AtomicPtr, Ordering};

struct Node<T> {
    item: T,
    next: *mut Self,
}

/// Any thread puts something in; whoever empties it gets all there is.
pub(crate) struct Inbox<T>(AtomicPtr<Node<T>>);

impl<T: Send> Inbox<T> {
    pub(crate) fn new() -> Self {
        Self(AtomicPtr::new(ptr::null_mut()))
    }

    pub(crate) fn put(&self, item: T) {
        let node = Box::into_raw(Box::new(Node { item, next: self.0.load(Ordering::Relaxed) }));
        // SAFETY: nobody else knows the node before it is in
        while let Err(now) = self.0.compare_exchange_weak(unsafe { (*node).next }, node, Ordering::Release, Ordering::Relaxed) {
            unsafe { (*node).next = now };
        }
    }

    /// What was put in, the last first.
    pub(crate) fn empty(&self) -> Vec<T> {
        let mut all = Vec::new();
        if self.0.load(Ordering::Relaxed).is_null() {
            return all;
        }
        let mut node = self.0.swap(ptr::null_mut(), Ordering::Acquire);
        while !node.is_null() {
            // SAFETY: made by `put`, and the swap took all of them
            let Node { item, next } = *unsafe { Box::from_raw(node) };
            all.push(item);
            node = next;
        }
        all
    }
}

impl<T> Drop for Inbox<T> {
    fn drop(&mut self) {
        let mut node = *self.0.get_mut();
        while !node.is_null() {
            // SAFETY: made by `put`; nobody else is there any more
            node = unsafe { Box::from_raw(node) }.next;
        }
    }
}
