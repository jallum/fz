//! Selective-receive park record.
//!
//! A `receive do … end` has two parts. The site is what the compiler knows:
//! the matcher and each clause's code. An arrival is what one visit holds: the
//! outer continuation, the captures and the pinned values, in one frame.

use crate::any_value::{
    AnyValue, AnyValueRef, ContinuationShape, Stored, ValueKind, closure_flags, closure_flags_halt_kind, closure_size,
    continuation_word_slot,
};
use crate::process::Process;
use crate::region::Region;
use crate::target::{call2, call4};
use crate::timer::TimerId;
use smallvec::SmallVec;
use std::ptr::{read, write};

/// The values a matcher hands back for the winning clause: its roots, each as
/// its word and kind. Inline up to eight, which covers every clause a program
/// is likely to write.
pub type Roots = SmallVec<[Stored; 8]>;

/// Matcher ABI.
///
/// Called from both fz-compiled code (sender's `fz_send`, receiver's
/// mailbox scan) and runtime code. It is a leaf in the scheduling sense: it
/// never parks and runs no `receive` of its own, so it always returns to its
/// caller. It is not allocation-free: a value it builds, such as a binary or a
/// tuple, lives on the process heap. Nothing checks either property
/// statically.
///
/// - `msg_word`, `msg_kind`: the candidate message as the pair a container
///   stores (`Stored`), so a number arrives as its word and kind.
/// - `pinned`: the receive's pinned values, where the arrival's frame holds
///   them as stored pairs, in order.
/// - `out`: pointer to a caller-supplied `[Stored; root_arity]`
///   scratch buffer the matcher fills with the winning clause's roots.
///   Untouched on a miss. Only the winning clause's own root count is
///   meaningful; wider scratch slots are ignored.
///
/// The process the match runs under is not a parameter: a matcher reads it
/// from the pinned register, as all compiled code does, so it is entered
/// through `target::call4`.
///
/// Return: `k = 0` on miss; `k > 0` is the 1-based clause index the
/// site's clauses index into via `clause = clauses[k-1]`.
pub type MatcherFn = extern "C" fn(msg_word: u64, msg_kind: u64, pinned: *const Stored, out: *mut Stored) -> u32;

/// Reads a clause's outcome arguments out of its roots.
///
/// - `roots`: the clause's `root_count` roots, in the order the matcher wrote them.
/// - `out`: pointer to a `[Stored; argument_count]` buffer the projector
///   fills, one slot per outcome argument, in argument order.
///
/// The roots are values in the heap of the process the projector runs under,
/// which it reads from the pinned register, so it is entered through
/// `target::call2`. A projector follows list heads, list tails, tuple
/// fields and struct fields and nothing else, so it allocates nothing.
///
/// Return: the 1-based index of the clause the projector belongs to.
pub type ProjectorFn = extern "C" fn(roots: *const Stored, out: *mut Stored) -> u32;

/// One clause of a receive site: the code its outcome closure runs, and how its
/// outcome arguments are read from the roots the matcher binds.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct ReceiveClause {
    pub code: usize,
    /// Reads the clause's arguments out of its roots. `None` when the
    /// arguments are the roots, one for one.
    pub projector: Option<ProjectorFn>,
    /// The number of roots the matcher writes for this clause.
    pub root_count: u32,
    /// The number of outcome arguments the clause body takes.
    pub argument_count: u32,
}

/// Everything about a `receive` that is fixed when the program is compiled.
/// Codegen emits one read-only record per receive, and its clauses follow it
/// in memory, in source order.
#[repr(C)]
#[derive(Debug)]
pub struct ReceiveSite {
    pub matcher: MatcherFn,
    /// The `after` body's code, or zero when the receive has no `after`.
    pub after_code: usize,
    pub clause_count: u32,
    /// The number of pinned values the matcher reads. The frame holds each as
    /// a stored pair, the last of its pairs, so an outcome closure leaves them
    /// behind.
    pub pinned_count: u32,
    /// Where the frame holds the first pinned value, in bytes from its start.
    pub pinned_offset: u32,
    /// The largest root count of any clause: the size of the buffer the
    /// matcher writes into.
    pub root_arity: u32,
}

impl ReceiveSite {
    /// # Safety
    ///
    /// `clause_count` clauses follow this record in memory.
    unsafe fn clauses(&self) -> &[ReceiveClause] {
        let first = unsafe { (self as *const Self).add(1) } as *const ReceiveClause;
        unsafe { std::slice::from_raw_parts(first, self.clause_count as usize) }
    }
}

/// One arrival at a receive site, held on the process's delivery state while
/// the process is `Blocked`. It is cleared the moment the receive is decided:
/// a matcher hit or the after-timer.
///
/// The frame is a closure that is never called. Its slots are the values this
/// arrival holds: the outer continuation, the captures and the pinned values,
/// laid out as a continuation lays out its slots, refs then stored pairs then
/// raw words. The pinned values are stored pairs, the last of them.
#[derive(Debug)]
pub struct ParkRecord {
    pub site: &'static ReceiveSite,
    pub frame: AnyValueRef,
    /// The `after` timeout as a duration in millis. `None` means no timer
    /// (`after :infinity` or no `after` clause at all).
    pub after_deadline_ms: Option<u64>,
    /// Timer wheel id, if a timer was scheduled. The scheduler clears
    /// this when the timer fires or when a matcher-hit cancels.
    pub after_timer_id: Option<TimerId>,
}

impl ParkRecord {
    fn frame_addr(&self) -> *const u8 {
        self.frame.closure_addr().expect("a receive frame is a closure ref")
    }

    /// The pinned values, where the frame holds them.
    fn pinned(&self) -> *const Stored {
        // SAFETY: the site's offset lies within the frame codegen built for it.
        unsafe { self.frame_addr().add(self.site.pinned_offset as usize) as *const Stored }
    }

    /// Try the site's matcher against `msg`. On a hit, returns the winning
    /// clause's index and its roots, which the matcher wrote into `roots`. On a
    /// miss, returns `None`.
    ///
    /// # Safety
    /// `process` is what the matcher may read as its process for the call:
    /// the live process running the match, or null for a matcher that reads
    /// no process.
    pub unsafe fn try_match<'a>(
        &self,
        process: *mut Process,
        msg: Stored,
        roots: &'a mut Roots,
    ) -> Option<(usize, &'a [Stored])> {
        roots.clear();
        roots.resize(self.site.root_arity as usize, Stored::of(AnyValue::null()));
        // SAFETY: a site's matcher is a function of `MatcherFn`'s four words, and it reads
        // nothing through the pinned register but the process this call installs.
        let k = unsafe {
            call4(
                self.site.matcher as *const u8,
                process,
                msg.word,
                msg.kind,
                self.pinned() as u64,
                roots.as_mut_ptr() as u64,
            )
        } as u32;
        if k == 0 {
            return None;
        }
        let clause_idx = (k - 1) as usize;
        // SAFETY: a site's clauses follow it in memory.
        let root_count = unsafe { self.site.clauses() }[clause_idx].root_count as usize;
        Some((clause_idx, &roots[..root_count]))
    }

    /// The frame the receiver resumes through when clause `clause_idx` wins:
    /// the clause's arguments, read out of `roots` in `task`'s heap, join the
    /// frame's stored pairs ahead of its own, and the pinned values stay
    /// behind. The parked frame is the newest of its region's frames, and its
    /// outcome takes its place.
    ///
    /// ```text
    /// frame   slots: [outer_cont, refs...] [pairs..., pinned...] [raws...]
    /// outcome slots: [outer_cont, refs...] [arg0, ..., pairs...] [raws...]
    /// ```
    pub fn outcome_closure(&self, task: &mut Process, clause_idx: usize, roots: &[Stored]) -> AnyValueRef {
        // SAFETY: a site's clauses follow it in memory.
        let clause = unsafe { self.site.clauses() }[clause_idx];
        let Some(project) = clause.projector else {
            return self.resume_closure(&mut task.region, clause.code, roots);
        };
        let mut arguments = Roots::from_elem(Stored::of(AnyValue::null()), clause.argument_count as usize);
        // SAFETY: a clause's projector is a function of `ProjectorFn`'s two words, and it reads
        // nothing through the pinned register but the process this call installs.
        unsafe {
            call2(
                project as *const u8,
                task,
                roots.as_ptr() as u64,
                arguments.as_mut_ptr() as u64,
            )
        };
        self.resume_closure(&mut task.region, clause.code, &arguments)
    }

    /// Does this receive have an `after` body?
    pub fn has_after(&self) -> bool {
        self.site.after_code != 0
    }

    /// The frame the receiver resumes through when the `after` fires, in the
    /// parked frame's place.
    pub fn after_closure(&self, region: &mut Region) -> AnyValueRef {
        assert!(self.has_after(), "this receive has no after body");
        self.resume_closure(region, self.site.after_code, &[])
    }

    fn resume_closure(&self, region: &mut Region, code: usize, arguments: &[Stored]) -> AnyValueRef {
        let frame = self.frame_addr() as *mut u8;
        // SAFETY: the parked frame is a live frame of the receiver's region.
        let size = unsafe { closure_size(frame) };
        assert!(
            region.is_newest(frame, size),
            "a parked receive's frame is the newest frame of its process's region"
        );
        region.release(frame);
        // SAFETY: the frame is a live continuation this record owns; its words are read before they are overwritten.
        let resume = unsafe { materialize_outcome_frame(region, frame, self.site.pinned_count as usize, arguments) };
        // SAFETY: `resume` is a new frame nothing else holds.
        unsafe { write(resume.add(8) as *mut u64, code as u64) };
        AnyValueRef::from_heap_object(ValueKind::CLOSURE, resume).expect("resume frame ref")
    }
}

/// Push onto `region` the frame a receive outcome or a raise resumes through,
/// made from `template`, a continuation whose first ref is the outer
/// continuation. `arguments` join its stored pairs ahead of the template's own,
/// and its last `pinned` pairs are left behind. Everything else is copied word
/// for word, so no kind is read.
///
/// The template may be the frame at the region's top, released by the caller.
/// A push never gives back the chunk `top` is in, so the template is whole when
/// the push returns. When the new frame lands on it, the words that move are
/// copied last-slot-first, the raws, then the pairs, then the arguments are
/// written, so no word is read after it is overwritten. Slot words are all that
/// is written; the caller writes the code.
///
/// # Safety
///
/// `template` must point at a live continuation whose first slot is the outer
/// continuation and which holds at least `pinned` stored pairs. It is either
/// outside the region or the frame at its top, which the caller has released.
pub unsafe fn materialize_outcome_frame(
    region: &mut Region,
    template: *mut u8,
    pinned: usize,
    arguments: &[Stored],
) -> *mut u8 {
    let from = unsafe { ContinuationShape::of(template as *const u8) };
    assert!(
        from.refs >= 1 && from.pairs >= pinned,
        "a receive outcome template holds the outer continuation and what it leaves behind"
    );
    let raws = from.words - from.raw_start();
    let kept_refs = from.refs;
    let kept_pairs = from.pairs - pinned;
    let pairs = kept_pairs + arguments.len();
    let to = ContinuationShape {
        words: kept_refs + 2 * pairs + raws,
        refs: kept_refs,
        pairs,
    };
    let halt_kind = closure_flags_halt_kind(unsafe { closure_flags(template as *const u8) });
    let code = unsafe { read(template.add(8) as *const u64) };
    let outcome = region.push(to.size());
    let copy = |from_word: usize, to_word: usize, words: usize| unsafe {
        std::ptr::copy(
            continuation_word_slot(template as *const u8, from_word),
            continuation_word_slot(outcome as *const u8, to_word),
            words,
        )
    };
    unsafe {
        copy(from.raw_start(), to.raw_start(), raws);
        copy(from.refs, kept_refs + 2 * arguments.len(), 2 * kept_pairs);
        copy(0, 0, kept_refs);
        for (i, argument) in arguments.iter().enumerate() {
            let at = continuation_word_slot(outcome as *const u8, kept_refs + 2 * i);
            write(at, argument.word);
            write(at.add(1), argument.kind);
        }
        write(outcome as *mut u64, to.header_word(halt_kind));
        write(outcome.add(8) as *mut u64, code);
    }
    outcome
}

#[cfg(test)]
#[path = "park_test.rs"]
pub(crate) mod park_test;
