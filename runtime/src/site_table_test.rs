use super::*;
use crate::counting::Counting;
use crate::process::Node;
use crate::reuse_site::{Retention, ReuseSiteCount};

fn frame(bytes: u32, function: &str) -> Site {
    Site::Alloc(AllocSite {
        kind: HeapAllocKind::Continuation,
        bytes,
        function: function.to_owned(),
    })
}

fn reuse(kind: ReuseKind, function: &str) -> Site {
    Site::Reuse(ReuseSite {
        kind,
        function: function.to_owned(),
    })
}

/// A linked program carries its site table as bytes; what the runtime decodes
/// is what the compiler encoded, allocation and reuse sites alike.
#[test]
fn the_encoded_table_decodes_to_the_same_sites() {
    let sites = vec![
        frame(32, "Main.loop/2"),
        reuse(ReuseKind::Tuple, "Main.put/2"),
        frame(4096, ""),
        reuse(ReuseKind::List, "Main.reverse/2"),
    ];

    assert_eq!(decode_sites(&encode_sites(&sites)), Ok(sites));
}

/// A truncated table is an error the loader reports, never a partial table.
#[test]
fn a_truncated_table_is_refused() {
    let encoded = encode_sites(&[frame(32, "Main.loop/2")]);

    assert!(decode_sites(&encoded[..encoded.len() - 1]).is_err());
}

/// An allocation site owns one counter word and a reuse site two, so each
/// reads its own words wherever it stands in the table.
#[test]
fn each_site_reads_its_own_counter_words() {
    let mut counts = [3u64, 5, 7, 11, 0];
    let table = unsafe {
        SiteTable::new(
            vec![frame(32, "a"), reuse(ReuseKind::List, "b"), frame(48, "c")],
            counts.as_mut_ptr(),
        )
    };

    let allocations: Vec<_> = table
        .allocations()
        .map(|(site, n)| (site.function.as_str(), n))
        .collect();
    let reuses: Vec<_> = table
        .reuses()
        .map(|(site, stat)| (site.function.as_str(), stat))
        .collect();

    assert_eq!(allocations, [("a", 3), ("c", 11)]);
    assert_eq!(reuses, [("b", ReuseStat { hits: 5, misses: 7 })]);
}

/// A program's retention figure sums the reuse sites by kind, and a tuple
/// copy counts with the structs.
#[test]
fn the_struct_figure_includes_tuple_copies() {
    let node = Node::empty().with_counting(Counting::MEMORY);
    let mut counts = [4u64, 1, 0, 2, 3, 0];
    node.register_sites(unsafe {
        SiteTable::new(
            vec![
                reuse(ReuseKind::Struct, "Main.update/1"),
                reuse(ReuseKind::Tuple, "Main.put/2"),
                reuse(ReuseKind::List, "Main.map/2"),
            ],
            counts.as_mut_ptr(),
        )
    });

    assert_eq!(
        node.retention_stats(),
        Retention {
            list: ReuseStat { hits: 3, misses: 0 },
            struct_: ReuseStat { hits: 4, misses: 3 },
        }
    );
    assert_eq!(node.reuse_stats(ReuseKind::Tuple), ReuseStat { hits: 0, misses: 2 });
    assert_eq!(
        node.reuse_site_counts().first(),
        Some(&ReuseSiteCount {
            function: "Main.update/1".to_owned(),
            kind: ReuseKind::Struct,
            reused: ReuseStat { hits: 4, misses: 1 },
        })
    );
}

/// Intent: a program that does not count memory has counted nothing, so its
/// sites report nothing, however the words they sit on read.
#[test]
fn a_program_that_does_not_count_memory_reports_no_sites() {
    let node = Node::empty();
    let mut counts = [4u64, 1, 9];
    node.register_sites(unsafe {
        SiteTable::new(
            vec![reuse(ReuseKind::Struct, "Main.update/1"), frame(32, "Main.loop/2")],
            counts.as_mut_ptr(),
        )
    });

    assert!(node.alloc_site_counts().is_empty());
    assert!(node.reuse_site_counts().is_empty());
}

/// Intent: a table that owns its counters is counted into one outcome at a
/// time, each at its own site's own word.
#[test]
fn an_owning_table_counts_hits_and_misses_at_the_site_asked() {
    let node = Node::empty().with_counting(Counting::MEMORY);
    node.register_sites(SiteTable::owning(vec![
        reuse(ReuseKind::List, "a"),
        reuse(ReuseKind::Struct, "b"),
    ]));

    node.count_reuse(1, true);
    node.count_reuse(1, false);
    node.count_reuse(1, false);
    node.count_reuse(0, true);

    assert_eq!(node.reuse_stats(ReuseKind::List), ReuseStat { hits: 1, misses: 0 });
    assert_eq!(node.reuse_stats(ReuseKind::Struct), ReuseStat { hits: 1, misses: 2 });
}

/// Intent: counting at a node that does not count memory is a no-op, so the
/// interpreter's calls cost nothing there.
#[test]
fn counting_a_reuse_at_a_node_that_does_not_count_memory_does_nothing() {
    let node = Node::empty();
    node.count_reuse(0, true);
    assert!(node.reuse_site_counts().is_empty());
}
