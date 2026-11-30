use super::*;

/// A name switches on exactly its counters, and `all` switches on every one.
#[test]
fn a_name_switches_on_its_counters() {
    assert_eq!(Counting::named("memory"), Ok(Counting::MEMORY));
    assert_eq!(Counting::named("all"), Ok(Counting::ALL));
    assert!(Counting::MEMORY.memory());
    assert!(!Counting::NONE.memory());
}

/// A name nobody counts is an error that lists the names there are.
#[test]
fn an_unknown_name_is_an_error_naming_the_known_ones() {
    let error = Counting::named("speed").unwrap_err();
    assert!(
        error.contains("`speed`") && error.contains("memory") && error.contains("all"),
        "{error}"
    );
}

/// What a built program carries is the set it was built with; a word naming a
/// counter nobody has is refused.
#[test]
fn a_built_programs_word_round_trips_and_refuses_unknown_bits() {
    for counting in [Counting::NONE, Counting::MEMORY, Counting::ALL] {
        assert_eq!(Counting::from_bits(counting.bits()), Ok(counting));
    }
    assert!(Counting::from_bits(1 << 8).is_err());
}

/// Names given together switch on the union of what each does.
#[test]
fn names_given_together_are_their_union() {
    assert_eq!(Counting::NONE.with(Counting::MEMORY), Counting::MEMORY);
    assert_eq!(Counting::MEMORY.with(Counting::MEMORY), Counting::MEMORY);
}

/// A set's names are the single names that switch it on, so a child process
/// given each of them counts what its parent counts.
#[test]
fn a_sets_names_rebuild_the_set() {
    for counting in [Counting::NONE, Counting::MEMORY, Counting::ALL] {
        let rebuilt = counting
            .names()
            .map(|name| Counting::named(name).unwrap())
            .fold(Counting::NONE, Counting::with);
        assert_eq!(rebuilt, counting);
    }
    assert_eq!(Counting::NONE.names().count(), 0);
}
