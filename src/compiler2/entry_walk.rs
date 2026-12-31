//! A walk over a body's entries that answers an entry from the answers of the
//! entries it enters. The walk keeps the entries it is part-way through on a
//! stack of its own, so how far one entry's answer reaches -- a chain of ten
//! thousand calls, a chain of `if`s whose joins continue the body -- costs
//! heap, never the compiler's own stack.

/// One walk's view of an entry: how to start it, and how to go on once an
/// entry it entered has answered.
pub(crate) trait EntryWalk {
    /// What entering an entry takes.
    type Arg;
    type Answer;
    /// An entry part-way through its walk.
    type Visit;
    /// What ends the whole walk at once.
    type Stop;

    /// Starts `arg`: answered at once, or a visit to go on with.
    fn enter(&mut self, arg: Self::Arg) -> EnterResult<Self>;

    /// Goes on with `visit`, handed the answer of the entry it last entered
    /// (`None` the first time): it enters another entry, or answers.
    fn resume(&mut self, visit: Self::Visit, answered: Option<Self::Answer>) -> ResumeResult<Self>;
}

/// What [`EntryWalk::enter`] answers.
pub(crate) type EnterResult<W> =
    Result<Entered<<W as EntryWalk>::Visit, <W as EntryWalk>::Answer>, <W as EntryWalk>::Stop>;

/// What [`EntryWalk::resume`] answers.
pub(crate) type ResumeResult<W> =
    Result<Resumed<<W as EntryWalk>::Visit, <W as EntryWalk>::Arg, <W as EntryWalk>::Answer>, <W as EntryWalk>::Stop>;

pub(crate) enum Entered<V, A> {
    Answered(A),
    Walking(V),
}

pub(crate) enum Resumed<V, Arg, A> {
    /// `visit` waits for the answer of the entry `Arg` enters.
    Enter(V, Arg),
    Answered(A),
}

/// How many entries a walk answered by walking them: the entry it starts
/// from and every entry it walked to an answer below it, and none answered at
/// once (from the walk's memo). Every walk over a body's entries counts on
/// this one definition, so the counts of different walks of one body read
/// against each other.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct EntriesWalked(u64);

impl EntriesWalked {
    pub(crate) fn count(self) -> u64 {
        self.0
    }
}

/// What `arg` answers under `walker`, walking everything it reaches and
/// counting each entry it walks in `walked`.
pub(crate) fn walk_entries<W: EntryWalk>(
    walker: &mut W,
    arg: W::Arg,
    walked: &mut EntriesWalked,
) -> Result<W::Answer, W::Stop> {
    let mut visits = Vec::new();
    let mut entered = walker.enter(arg)?;
    loop {
        let (visit, answered) = match entered {
            Entered::Walking(visit) => (visit, None),
            Entered::Answered(answer) => match visits.pop() {
                Some(visit) => (visit, Some(answer)),
                None => return Ok(answer),
            },
        };
        entered = match walker.resume(visit, answered)? {
            Resumed::Enter(visit, arg) => {
                visits.push(visit);
                walker.enter(arg)?
            }
            Resumed::Answered(answer) => {
                walked.0 += 1;
                Entered::Answered(answer)
            }
        };
    }
}
