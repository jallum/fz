# Any Values

## The Idea

Every fz value — integer, float, atom, pid, reference, list, map, tuple/struct,
closure, bitstring, binary view, resource — is handled at runtime boundaries as one opaque
word:

```text
AnyValueRef = one word that says "here is a value"
```

The word carries a 4-bit tag (what kind) and an address (where the payload is).
An int, float or reference has no ref: it is carried as the word it stores and
its kind, a `Stored` pair, and `AnyValueRef` refuses to name one. An atom ref
holds the atom id and a pid ref holds the pid in its address field, and
neither points at anything, as `[]` and `null` do. Atom and pid are the
immediate kinds; int, float and reference are the kinds without a ref. Heap
refs point at a heap object. A heap reference is not a separate idea — it is the
heap-object subset of `AnyValueRef`. The interpreter, REPL, JIT, and AOT paths all pass values through
this one shape, so spawn, receive, matching, and heap reads behave the same on
every path.

```text
Int ref      -> i64 payload word        Map ref      -> map object
Float ref    -> f64 payload word        List ref     -> cons cell
Pid ref      -> u64 process id          Struct ref   -> tuple/struct object
Reference ref -> u64 counter word
Atom ref     == the atom id itself
                                        Closure ref  -> closure object
                                        Bitstring/binary-view ref -> binary object
                                        Resource ref -> resource object
```

`AnyValueRef` (`runtime/src/any_value.rs`) is `#[repr(transparent)]` over a `u64`
and is opaque: callers do not pack, unpack, or dereference it by hand. The type
owns packing and projection; the word is laid out the same on every processor.

## The Pieces And What They Own

- **`AnyValueRef`**: the public word. Owns packing/unpacking and projection.
  `tag()` returns a `ValueKind` and refuses a word whose kind bits spell an
  integer, a float or a reference with `KindHasNoRef`; `from_raw_word` calls
  `tag()`, so no raw word becomes a ref to a number. `AnyValueRef::atom(id)` is
  the one constructor of an atom ref and `load_atom` reads the id back out of
  the address field; `AnyValueRef::pid(word)` is the one constructor of a pid
  ref (a pid is a `u32`; a wider word is `PidOutOfRange`) and `load_pid` reads
  it back from the address field. `list_addr`/`map_addr`/`struct_addr`/…
  project heap refs to a cleared address (each checks the tag and errors on
  mismatch).
- **`ValueKind`**: the tag, one byte. `is_heap()` (List..Resource) and
  `is_scalar()` (Int/Float/Atom/Pid/Reference) classify it; `is_immediate()`
  (Atom/Pid) and `has_no_ref()` (Int/Float/Reference) split the scalars by
  whether the ref word carries the value or no ref exists. `has_no_ref()`
  reads `KINDS_WITHOUT_A_REF`, a bit per kind, the same word generated code
  tests a kind against; `is_opaque_word()` is
  the pid and reference kinds, whose one word is meaningless as an integer: a
  pid is not `1`, and `self() == 1` is false. `debug::render_opaque_word`
  prints them as Elixir does: `#PID<0.N.S>` (the pid's slot and its
  generation, the 20 and 12 bits of `proc_table`) and `#Reference<0.0.A.B>` (the counter's high and low
  halves), in `inspect/1`, `dbg/1` and inside any container.
- **`AnyValue`**: the by-value enum a host caller decodes a ref into —
  `Null`, `EmptyList`, `Int(i64)`, `Opaque(ValueKind, u64)` (a pid or a
  reference and its word), `Float(u64)`, `Atom(u32)`, `HeapRef(AnyValueRef)`.
  An int, float or reference `AnyValue` has no ref; `ref_word()` panics on one,
  and the caller holds it as a `Stored` pair instead. An atom and a pid need
  nothing more: `ref_word()` answers `AnyValueRef::atom(id)` or
  `AnyValueRef::pid(word)`. The interpreter's
  temporary `FnRef` view materializes, before a public boundary, the node's one
  static closure for its function (`Node::static_closure`, keyed by denotation,
  arity and `FnId`) and returns its literal ref word; the object's raw storage
  address is not a ref.
- **Container object-local metadata**: each heap object stores payload words
  plus its own kind bytes (see Container Storage).
- **`Stored`** (`runtime/src/any_value.rs`): that same pair, the stored word
  and its kind, held outside a container. `Stored::of(value)` makes it and
  `Stored::value(context)` rebuilds the value. A runtime entry takes a key or
  value of any kind as its two words, so nothing boxes a number to pass it.
  A raised value is one: `fz_panic`, `fz_throw`, `fz_exit` and `fz_reraise`
  take it as two words, and `Process::raised` holds it as a `Stored`. A
  message is one from `fz_send` to its match: the `SendHook`, `gift_copy_one`,
  `GiftPayload::Message`, a `Mailbox` entry, a receive matcher's message
  parameter and its roots (`Roots`, `[Stored; root_arity]`), and a projector's
  outputs are all words and kinds. A number's gift measures zero and holds no
  block, so a sent number is never boxed.
- **The `fz_*` runtime ABI** (`runtime/src/ir_runtime.rs`): the C entry points
  generated code calls to read, build, and project values.

## The Public Ref ABI

Generated code handles values only through these entry points. A few examples:

```text
fz_type_of(ref)                      -> tag byte
fz_unbox_atom(ref)
fz_map_read(process, subject, key_word, key_kind, read_as) -> value word, value kind
fz_map_count(process, map) / fz_map_to_list(process, map) / fz_map_keys(process, map) / fz_map_values(process, map)
fz_map_delete(process, map, key_word, key_kind)     -> map ref
fz_list_head(list) / fz_list_tail(list)   -> value word, value kind: the interpreter's list reads and the compiled tail read of a terminated link; compiled patterns otherwise load the cell inline
fz_value_eq_ref / fz_value_eq_widening_ref(process, a_word, a_kind, b_word, b_kind) -> 0 or 1
fz_value_cmp_ref(process, a_word, a_kind, b_word, b_kind)  -> -1, 0 or 1 (two ints or two atoms: answered from the words, undecoded)
fz_inspect(process, word, kind) / fz_inspect_with(process, word, kind, options)  -> utf8 binary
fz_struct_store_ref(process, struct, slot_offset, kind_offset, value_word, value_kind)
fz_closure_set_capture_ref(process, closure, index, value_word, value_kind)
fz_closure_get_capture(closure, index)  -> value word, value kind: the interpreter's capture read
fz_binary_part(process, binary, from, size)
```

**Dynamic reads return refs into existing storage, not copies, or the stored
word and kind.** A struct or tuple field read as a pair is
`Heap::read_field_stored` (by field index) and a capture read as a pair is
`closure_capture_stored`; no ref is built for either. A list cell's head and
tail read as a pair are `list_head_stored` and `list_tail_stored`, and a map
value under a key is `Heap::map_view_read`, which answers the word and kind a
flat map, a trie node or a struct stores (a struct's `__struct__` module is the
atom its schema names). The runtime's own readers of containers, among them the
exception fields and the undefined-function module list in `failure.rs`, the
segment list in `construction_failure.rs`, `shallow_valid_ast` in
`quoted_ast.rs` and `fz_list_to_tuple` in `ir_runtime.rs`,
read through these and build no ref over a slot. `fz_list_length` reads no
head: it counts cells with `ListCons::proper_run`, which follows one link word
per cell and answers the count and what the last cell links to. The compiler's quoted-AST
reads in `src/compiler2/source.rs` use the same pair readers
(`list_head_stored`, `list_tail_stored`, `Heap::read_field_stored`,
`closure_capture_stored`, `map_entry_stored`, `map_entries_stored`); no ref
reader of a container slot remains.
`fz_tuple_elem` answers the stored pair, declared `:: stored_value` in
`lib/kernel.fz` and `lib/erlang.fz`, so `elem/2` and `:erlang.element/2` build
no box for a number field.
A struct read as a map
keeps one difference from a flat map: its keys and its `__struct__` module live in no slot,
and each is an atom, so each comes back as an atom ref. `:maps.to_list`, `keys` and
`values` (`lib/maps.fz`) are the externs `fz_map_to_list`, `fz_map_keys` and
`fz_map_values`, which list the map in one walk (`Heap::map_list`): each entry's
stored word and kind are copied into a new list cell, or into the two fields of
a new `{k, v}` tuple, so nothing is decoded or boxed. `:erts_internal.map_next/3`
(`lib/erts_internal.fz`) reads the map a batch at a time through the extern
`fz_map_next_batch` (`Heap::map_batch`): it starts at an entry index, finds it
by skipping whole trie children by their totals (`map_for_each_entry_from`),
and links up to 32 `{k, v, next}` tuples front to back, each holding the stored
word and kind of its key and value. The batch ends in the atom `none` or in the
continuation `[index | map]`, an improper list whose tail is the map in a
terminator cell. `:maps.iterator/1`, `next/1` and `fold/3` walk through it.
`Enumerable.Map`'s
`reduce` and `reduce_while` are `List.reduce` and `List.reduce_while` over
`Map.to_list`, as Elixir's are over `:maps.to_list`, and `member?` is the match
`%{^key => ^value}`.

**Compiled code reads a list cell with loads.** `native_codegen/list_cell.rs`
is the one home of the cell layout: the head word at `LIST_CONS_HEAD_OFFSET`,
the link word at `LIST_CONS_LINK_OFFSET`, and the writer, cons reuse, the share
barrier and every reader go through it. An integer or float head is the word at
+0; any other head is that word with the kind the link holds, answered in the
lane the head's type travels in by `struct_field::answer`, as a struct field is
(a ref carries no number, so a head read from one is the word and kind its bits spell). The
runtime's `fz_list_head` and `fz_list_tail` answer the same word and kind as a
`Stored` pair, for the interpreter, with no ref made for a number. A tail is
the link's address under the list kind when the type proves a proper list, of
any emptiness (`list_shape`); otherwise the link's terminator flag (bit 63) is
tested and only a terminated link calls `fz_list_tail` for the value the list
ends in. `emit_tail` joins the two paths as a word, and as a kind when the
destination's lane needs one, and answers the tail once through
`struct_field::answer`; a list proven proper gains no join. A list parameter of an executable is born with the
joined input type its callers prove, not the list lane type (`any_list`) its
layout publishes (`entry_value_tys`, used wherever an executable's inputs enter,
including a copy inlined into its caller), so a parameter proven proper is read
without the test. Only an input whose layout is a single lane is born with its
joined type. A tuple carried as its fields' lanes keeps each lane's own type,
even when it has one field, because its joined type describes the tuple, not
the field the lane carries. The
inline reads carry no kind check: the type, or the cons edge of the dispatch
plan that projects the head, is the authority. A head the dispatch
projects carries the element type of the plan's input list, so an integer head
is compared with an integer in one `icmp`; a head not proven an integer is
compared after an inline kind test, and only a head of another kind reaches
`fz_value_cmp_raw_const`.

`fz_binary_part` is `:erlang.binary_part/3` once the bounds are checked: it
slices `size` bytes from byte `from` through `Process::slice`, so a part over
`SHARED_BIN_THRESHOLD_BYTES` is a view on the source buffer.

The map externs declare `map`, so the heap's map entry points trust that their
argument is one: `Heap::expect_map_layout`, `Heap::map_view_read` and
`Heap::map_put_slot` read the flat, trie or struct layout without testing the
tag, and a debug build asserts it. The test that a value is a map is the
language's `is_map` guard in the `lib/map.fz` and `lib/maps.fz` wrappers, which
the compiler drops where the argument is proven. `Heap::map_layout` stays the
question "is this a map?" for `fz_map_size_of`, `named_schema`, the
interpreter's `is_map_value` and the failure renderer. `map_put_slot` takes a map; a map literal is built through a map
destination.

`left <> right` is the construction `<<left::binary, right::binary>>`: a leading unsized binary
is an append, and the append is `Heap::alloc_concatenation`, which returns the VALUE. Its right
side is a byte count and a fill that writes exactly that many bytes after `left`. When `left` is a
binary view that ends where its buffer's written bytes end and the buffer has spare
room for `right`, `right` is written into that room and the result is a new
view over the same buffer, longer than `left`; `left` is not copied and keeps
its own length. Otherwise a result at or below `SHARED_BIN_THRESHOLD_BYTES` (64)
is an inline `Bitstring`, and a larger one gets a new `SharedBin` with room for
as many bytes again, each side written once. A loop of `acc <> x` therefore
allocates a buffer per doubling, not one per step. `Heap::alloc_bitstring`
remains the storage choice for every other value the runtime builds; the one
other place that splits on the threshold is `Prim::ConstBitstring` lowering,
which emits a static `SharedBin` above it.

A construction whose first segment is an unsized `binary` of whole bytes, followed by segments
that add up to whole bytes, is an append to that binary: `construction::build` passes the
leading binary as `left` and a fill that writes the rest through a `BitSink` over the right
side's bytes, so `<<acc::binary, x::binary>>` and `<<acc::binary, byte>>` allocate what
`acc <> x` allocates. A leading `bits` or `bitstring` segment, a leading binary that does not
end on a byte boundary, and a rest that is not whole bytes are built whole. `build` resolves each
descriptor to a `Segment` once and sizes and fills from that list.

Compiled code appends a construction whose segments are all whole-byte integers and binaries
itself (`emit_append` in `native_codegen/construction.rs`). It reads the leading binary's length
and the rest's once, and a single bit test of the leading word says whether it is a view. A leading
inline binary whose total fits `SHARED_BIN_THRESHOLD_BYTES` is built inline like any other
construction. A leading view, or a larger total, calls `fz_bs_append_unfilled(process, leading,
right_len)`, which is the same append with nothing written: it extends the view in place or makes
the buffer with room, and answers the longer binary together with the address of the first byte
left for the rest (`construction::Appended`, two words returned in registers), which compiled code
writes without reading the result back.

A binary field whose source is a literal (`LoweredBitField::literal`, carried to `BitFieldIr::literal`)
of at most 16 bytes is written by immediate stores of 8, 4, 2 and 1 bytes, as an integer is: no
read of the binary and no `memcpy` (`aligned_segments`). The literal is taken from the expression
in `lower_bitfields`, so it survives however the value is passed on to the block that builds the
construction. The leading binary of an append stays a binary, because its form decides how the
append grows.

Constant fields are written out where the construction is lowered
(`src/compiler2/jobs/body/constant_fields.rs`). A field is constant when its value is a literal
(an integer, a float, a literal binary), its size is absent or a literal, and the runtime
accepts it. Its bytes come from `construction::encode_constants`, which resolves each field to the
same `Segment` a running construction writes, so there is one encoder. A construction whose fields
are all constant and add up to whole bytes is the literal binary they spell, the same code as
`"A"` for `<<65>>`; `"a" <> "b"` is `"ab"`. Otherwise each run of adjacent constants becomes one
literal binary field, written by the immediate stores above. A run is merged only where it starts
on a byte boundary and its bytes end on one: the offset before a field is the sum of the bits the
fields before it add beyond whole bytes, a field read at run time whose extent is not whole bytes
leaves the offset unknown for every field after it, a run that starts mid-byte begins at its first
field that starts on a boundary, and the last fields of a run that stop mid-byte stay as written.
A constant the runtime refuses (a surrogate in a `utf` field, a float of 8 bits) is not
constant: the construction runs and raises. Where a construction keeps a check, the check and the
report of a failure read every field as written, so a segment is numbered as the program numbers
it.

A construction is one `fz_bs_build(process, fields, count)` call over an array
of `FzBsField { spec, size, value }` descriptors (`runtime/src/construction.rs`).
`spec` is the segment's `fz_bs_field_spec`, the same word a match uses; `value`
is the raw word the segment already is (an integer's bits, an f64's bits for a
float, a code point) or the tagged word of the bitstring a binary or bits
segment names, so nothing is boxed. The runtime resolves each descriptor to a
`Segment`, adds the segments' bits up, allocates the result once through
`alloc_bitstring_with`, and writes each segment once into the destination
through a `BitSink`. A whole-byte segment at a byte boundary is a byte copy; a
segment that starts mid-byte writes bits into the destination. A `float` of 16
bits is IEEE half precision, rounded to nearest even and infinite past 65504.

Native code builds a construction in place, with no call to `fz_bs_build`, when every segment
is a whole number of bytes of a kind it writes: an `integer` of 8, 16, 32 or 64 bits in any
signedness and byte order, and a `binary` that is unsized or has a literal size in whole bytes
(`native_codegen/construction.rs`). It adds the fixed bytes to the length each unsized binary's
header word gives. A total of at most `SHARED_BIN_THRESHOLD_BYTES` is placed through
`place_inline_bitstring` (`native_codegen/place.rs`), which writes the header and zeroes the words
after the payload as `Heap::alloc_inline_bitstring` does, as one object size when the total is a
constant and one of five when it is not, each counted as a `Bitstring` site. A larger total calls
`fz_bs_alloc_unfilled(process, byte_len)`, which allocates the shared buffer and view
`alloc_bitstring_with` allocates and leaves the payload to the caller, who reads its address from the
view. The result is placed before any binary's address is read; placing only finds room, and a collection runs only at a reduction boundary, so a binary's
address does not move. Each integer is a store at its offset
(byte-swapped when its byte order is not the machine's) and each binary is one `memcpy`. A
`float`, `utf`, `bits`, a mid-byte segment or a size read at run time calls `fz_bs_build`.
`construction_test.rs` runs the instructions against `construction::build` over integers of each
width and order and binaries of every form and length class.

Before a construction writes anything, it tests every segment's contract
(`src/compiler2/jobs/body/construction_contract.rs`): an `integer` takes an
integer, a `float` a number, an unsized `binary` a binary (or a bitstring of
whole units), a sized one a bitstring at least `size * unit` bits long, `bits`
a bitstring, a `utf` segment a Unicode scalar value, and a named size a
non-negative integer (16, 32 or 64 for a `float`). The test is the guard of one
dispatch row, so a term the value's type already proves folds away and a
construction of proven values compiles to the build alone (fixture `01822`).
The miss calls `Kernel.__construction_failed__/1` with each segment's
`{type tag, value, size, unit}`. It raises `%ArgumentError{}` with the message
`fz_construction_failure_message` words (`runtime/src/construction_failure.rs`),
so the Raisable analysis sees an exact `ArgumentError`. The runtime picks the
segment the BEAM reports by the BEAM's three steps: sizes, unsized binaries
(but a leading one) and `utf8`/`utf32` code points of every segment first; then
the leading unsized binary or `bits`, which is an append; then float sizes,
values, `utf16` code points, lengths and units in segment order (fixture
`01840`). The write functions therefore panic on a value outside its segment's contract as a broken invariant, not as a user error.

`Heap::alloc_bitstring_with(byte_len, bit_len, fill)` is the allocator under
`alloc_bitstring`: it picks the storage and hands `fill` the destination bytes,
so a primitive that computes its payload writes it once, in place, with no
staging buffer. `fz_binary_copy` (`:binary.copy/2`) is its caller: `n`
repetitions land in one inline bitstring or one `SharedBin` of exactly
`n * byte_size` bytes.

Two questions still read the threshold, and they are different questions:
`Heap::slice` asks whether a VIEW is worth a stub, and native
codegen asks what to EMIT for a constant bitstring — a static `SharedBin`
symbol or a call to the inline allocator — which it must decide at compile time
with no heap to ask.

### A view names a window of a buffer through its heap's BinRef

A binary above the inline threshold is two kinds of heap object, as in OTP's
`BinView` and sub-binary split. A `BinRef` (`ValueKind::BINREF`, 16 bytes) is the
heap's one reference to a `SharedBin`: word 0 holds the `SharedBin` address and
word 8 the link of the sweep chain (`off_heap_head`, `off_heap_old_head`), with the
`StubSite` that made it in the link's low nibble. It is the only binary object
on those chains and holds the one atomic retain. A `BinView`
(`ValueKind::BINVIEW`, 24 bytes of fields in a 32-byte slot) is the value:

```text
offset  0  header: the window's length in bits, with the view's shared mark
           in BINARY_SHARED_MASK -- the word a small inline bitstring leads with
offset  8  bytes_ptr: the window's first byte
offset 16  tagged pointer to its heap's BinRef (the collector traces it)
```

Because both forms of a binary lead with the same header word, the length and the
shared mark of either are read from word 0 with no test of which form it is.

A view is a byte-aligned *window*: it may start and stop anywhere on a byte
boundary of the buffer, and the whole binary is the window at the buffer's
start spanning it. Its byte offset is derived (`bytes_ptr` less the buffer's
`bytes_ptr`). Many views of one buffer in one heap name one `BinRef`: a window
or an in-place append makes only a view; a fresh buffer makes a `BinRef` and a
view; a message copy makes the receiver its own `BinRef` and view per copied
view, retaining the buffer once. A `SharedBin` does not store a bit length: the
view's header is the only authority on its length. `BINREF_*` and `BINVIEW_*_OFFSET` in
`bits.rs` are the one statement of that layout; native codegen reads the
base with one load of `bytes_ptr` (inline bytes start at +8), and the length of a
binary it has proven one (`Prim::BinaryBitLen`, a cursor's source) with one load of
word 0, masked and shifted. `Prim::BitstringBitLen` first tests that the kind is
a bitstring or a view, and answers -1 otherwise.

`Bin::of_binary(word)` (`bits.rs`) is the one decoder of a binary's tagged word in
the runtime: it reads the length from word 0 and, from one tag bit, where the bytes
start (inline at +8, or the view's `bytes_ptr`), and only `debug_assert`s the kind.
A runtime function that reads a binary is handed a proven one -- its extern's
`binary`, `bitstring`, `binary_cursor` or `c_string` parameter, checked at the
call, or a match read the compiler emits after a kind test -- and decodes it
there. A function whose question is whether a value is a binary
(`fz_pinned_binary_segment_size`, the interpreter's
`read_bitstring`, the debug renderer, failure text) makes one `is_bitstring_like`
test and then calls `Bin::of_binary`. `fz_bitstring_byte_size_of` and
`fz_map_size_of` take the value as its word and kind, so they ask the kind
first and read no heap word for a number. A binary's ref word is its heap object word
(`AnyValueRef::from_heap_object` packs the kind and address, and `heap_object_word`
returns that word), so a ref-word argument is decoded as it arrives. Map keys, which
store a kind beside the word, decode through `Bin::of_stored`. `bit_len`, `ptr` and
`bytes` (whole bytes only) are `Bin`'s accessors; compiled code, a receive's
matcher included, reads a proven binary's length inline with `emit_proven_binary_bit_len`.

A match that takes a binary apart does not ask for a slice at all when the
rest stays inside the compiler's own code. Its demand is `Matched` (see
`pipeline.md`), and the rest travels as a cursor: `ShapeDescr::Cursor`, two
lanes -- the source binary (a traced `ValueRef`) and the bit position the rest
starts at (a raw integer the collector never traces). `<<_c, rest :: binary>>`
yields (source, position + 8) and builds nothing; reads and clause dispatch on
the rest start at the position, and `byte_size(rest)` is (bit length of source
- position) / 8, rounded up, through the `binary_cursor` extern parameter, also
without building anything: that wire type is two words, the binary's reference word and
a bit position, so a cursor passes (source, position) and a whole binary passes
(binary, 0). A use that needs the rest as a value -- storing it, sending it,
passing it to a consumer with no cursor to offer -- makes it whole at that
point with `fz_bs_slice_ref`, reading it as a `bits` field because a
cursor stands for a bitstring that may end between bytes. A rest that spans its whole source is the
source, so a binary that was only measured, a cursor at position 0, comes
back as itself and builds nothing. Past position 0, any byte-aligned binary field of a shared source, whether
`<<_c, rest :: binary>>` or `<<_ :: binary-size(n), field :: binary, _ :: binary>>`,
asks `Heap::slice` for a view: another view over the same bytes
at its own offset and length instead of a copy. `Heap::slice` is the one place a binary
field is decided: the whole source is the source itself, a byte-aligned window over
`SHARED_BIN_THRESHOLD_BYTES` is a view on the source's buffer (a source that large is
always a view), and anything else is a copy, so a short slice cannot pin a long buffer.
Native code places the copy itself when the window is whole bytes from a byte boundary, at most
`SHARED_BIN_THRESHOLD_BYTES` long and not the whole source: the `fz_bs_slice_ref` row
(`native_codegen/binary_slice.rs`) writes the header, copies the bytes and zeroes the padding as
`Heap::alloc_bitstring` does, with loads and stores for a length known when the code is emitted and
a copy loop over one of five object sizes for any other length; every other window calls
`fz_bs_slice_ref`, which asks `Heap::slice`.
A walk that only matches and measures allocates
no binary at all; one that makes each rest whole copies at most that short tail
per step, where a copy per step would cost n + (n-1) + … bytes.

`:binary.referenced_byte_size/1` reports the buffer a binary references.
`fz_binary_referenced_size` answers the whole `SharedBin`'s written `bytes_len`
(not its spare room) for a view whatever its offset and length, and the
binary's own size for an inline bitstring. `:binary.copy/1` makes a binary that
references only itself, which is how a program detaches a view from the large
buffer it keeps alive.

The buffer carries one invisible trailing NUL after its last byte. A window that
ends where the buffer ends (`BinView::ends_at_buffer_end`) has that NUL right
after it, so `fz_binary_as_cstring` hands it to C as it is. Any other window has
the parent's next byte there, and `fz_binary_as_cstring` copies it into a fresh
binary on the calling process's heap, which is terminated. That is the one place
a view pays for its NUL; `fz_binary_as_ptr` promises no NUL and never copies.

### Spare room belongs to one process

A `SharedBin` has a capacity and a written length (`bytes_len`). Its `room`
word holds the capacity, with a frozen flag in its top bit;
the spare room is the capacity less `bytes_len`, and zero once frozen. Buffers
that no concatenation allocated (`shared_bin_alloc`, the compiler-baked static
buffers, whose word is 0) have no room. `bytes_ptr` never moves for a live
buffer: a longer result than the room holds is a new buffer.

A heap-backed `SharedBin` is one allocation: the 48-byte header, then the
bytes, then the room, then the trailing NUL, with `bytes_ptr` pointing just past
the header. The block is allocated unwritten (`UNWRITTEN_BYTE`-filled in debug
builds) and the NUL is written at creation and after every in-place append, so
nothing beyond the NUL is read. `bytes_ptr` stays a field because a compiler-baked
static `SharedBin` keeps its bytes elsewhere in `.data`, and because a view's
offset is derived from it.

Only the process that owns a buffer appends to it. A view that ends where the
written bytes end is handed to C as a string with no copy because the byte after
it is a NUL; another process writing there would replace that NUL under a call
in progress. So every path that makes a buffer reachable from another process
closes its spare room first, on the sender's thread: `deep_copy_any_value`'s
view arm calls `shared_bin_freeze`, and every cross-process copy goes through it
(`gift_copy` for a message or a spawned closure's captured values, and
`sched::spawn_copying_closure` and `spawn_copying`, which the spawn paths in `aot_shim.rs`, `ir_interp/backend.rs` and `exec/runtime.rs` call). `shared_bin_freeze` writes only a buffer with spare
room; one with none, such as a compiler-baked static buffer every scheduler
thread sends views of, is only read, as OTP's `erts_pin_writable_binary`
touches only a binary that is still writable. An unfrozen buffer with spare
room has stubs on one heap only, so changing `bytes_len` has no concurrent
reader. A message copy makes one BinRef for each view it copies, as OTP's copy
makes one per copied sub-bitstring. The heap destructor frees `capacity + 1` bytes, frozen or
not.

Within one process a binary carries a shared mark (see "Shared Lists, Structs
And Binaries" below). A clear mark says the binary has one holder and, for a
view, that the view ends at its buffer's `bytes_len`: an in-place append marks
the view it grew from, and a window marks the view it was cut from. Nothing
reads the mark yet.

Copied bytes are counted. `HeapAllocStats::shared_bin` records off-heap binary
buffers, separately from `total` because they are not heap bytes and do not move
under Cheney. Without it, copying is invisible: a view costs the same whether
its bytes were freshly copied or shared, so the view counters alone cannot tell
the two apart.

**Typed writes** hand a known scalar straight into a container's compact
object-local layout, with no detour through a built scalar ref:

```text
fz_map_put(process, map, key_word, key_kind, value_word, value_kind)
fz_list_cons_stored(process, head_word, head_kind, tail_word, tail_kind)
```

Compiled code calls `fz_list_cons_stored` and `fz_list_cons_any` only for a
tail that may not be a list: for a list tail it writes the cell itself from
the same definition (`native_codegen/list_cell.rs`, a row of the recipe table;
see [externs](externs.md), "Inline recipes"), and the functions stay as the
definition the recipe's test compares against. An int, a float or an atom the
call site holds unboxed is handed to `fz_list_cons_stored` with a constant kind.

The `*_put_ref` / `Heap::alloc_list_cons_ref` paths are for already-dynamic
refs. A ref cannot name a number, so a number always travels the typed-write
path and the representation stays honest.

### Walkthrough: read a value out of a map

A map holds `:answer => 42`. The read hands back the value as the word and kind
the map stores it, so nothing is boxed and no ref is built:

```text
fz_map_read(process, map_ref, answer_atom_id, ATOM, GET) -> (42, INT)
```

If the map holds another map at `:child`, the same call answers that map's
stored word and the kind `MAP`:

```text
fz_map_read(process, parent_map_ref, child_atom_id, ATOM, GET) -> (child map word, MAP)
```

`fz_map_read` is the one runtime function that reads a single key of a map, a
struct or a resource. Its last argument, `read_as`
(`fz_runtime::ir_runtime::read_as`), says what a key the subject lacks and a
resource answer: `GET` (`Map.get/2`) answers `nil` for both, `FIELD`
(`value.field`) answers `nil` for a lacking key and a resource's payload for a
resource, and `MATCHER` (a map pattern, `Map.has_key?/2`, a struct-key test)
answers kind `NULL`, no value. The subject is tested by its tag. A struct is
read through its schema's `StructReading` and a flat map by a scan for the
key's word and kind. A trie is walked by the key's hash. A key that is not an
integer or an atom is found by the ordered search. Any other subject is a
defect in the caller and panics: typed code tests for a map first.

## Generated-Code Value Lanes

Generated code keeps a value in the narrowest representation the typer can
prove. The codegen-side enum is `CodegenValue`
(`src/compiler2/native_codegen/value.rs`); the ABI-side enum threaded through
call signatures is `ArgRepr` (`src/compiler2/native_codegen/repr.rs`). The
lanes:

```text
ValueRef  // one AnyValueRef word; the only `any`-shaped lane
RawInt    // proven i64
RawF64    // proven f64
RawAtom   // proven atom id
Stored    // a stored word and its kind: a value that may be a number beside another kind
Condition // raw i1 from a comparison/type-test whose result is only branched on
```

compiler2 picks each lane (`AbiValueRepr`) and codegen copies it with
`arg_repr_from_compiler2`: the empty type `none` -> `ValueRef` (it is a
subtype of every scalar but no value of it exists, so it never gets a raw
lane), float -> `RawF64`, integer -> `RawInt`, atom-subtype -> `RawAtom`, a type
that admits an integer or a float alongside another kind (`int | atom`,
`int | nil`, `float | int`, `any`) -> `Stored`, else `ValueRef`. Entry captures
and layout lanes choose through the same `AbiValueRepr::for_ty`. `CodegenValue`
adds `AnyRef` (an `any` ref value) and `Known { payload, kind }` (a
compile-time-constant scalar); both report `ArgRepr::ValueRef`. Every lane has
`abi_arity() == 1` except `Stored`, whose `abi_arity()` is 2: a call, a return, a
continuation, a block parameter, a frame slot or a closure capture carries its
stored word and its kind as two words, and nothing is allocated to join them. The
stored word is the payload a container holds: the integer, the float's bits, the
atom id, or a heap object's address field; the kind rebuilds the ref
(`kind << tag_shift | word`) for a heap kind.

No boundary crossing allocates for a number: an integer, a float or a
reference crosses as its word and kind, never as a ref. An atom's ref is made
inline: native code ors the id with the atom tag word (`atom_ref_word`), the
interpreter calls `AnyValueRef::atom`, and neither touches the heap.

A ref is made only where a lane that names its value meets an `any` boundary
that takes one word. `CodegenFn::coerce_binding_to` is the one seam for raw
lanes, and `value_as_any_ref` for refs:

```text
RawInt/RawF64 -> ValueRef : none; a number has no ref. `number_has_no_ref` stops the compile when a
                       live number is asked for one, and a proven-dead path traps (`after_a_refuted_proof`)
RawAtom  -> ValueRef : one `or` of the id with the atom tag
Condition-> ValueRef : select true/false atom
Stored   -> ValueRef : `stored_ref_of`: a kind that `packs_into_ref` is its word under its kind bits, inline;
                       an int, float or reference has no ref, so a known one stops the compile and a kind
                       known only at run time is one mask test, the call in a cold block going to
                       `fz_refuse_number_ref`, which aborts the process naming the kind and word
Stored   -> ValueRef, the value proven no number : `proven_object_ref`: its kind over its word
                       (`packed_ref_of_stored`), no test and no call. A `ValueRef` representation is that
                       proof: `AbiValueRepr::for_ty` gives it only to a type disjoint from int, float and
                       reference, so every argument, return, frame slot and goto edge whose target is
                       `ValueRef` takes this route (`push_binding_as_abi_arg`). A reader that needs the ref
                       of a proven heap object takes it too: a tuple field read that asks the header for
                       the arity, and a map's named-schema test. A number that arrives anyway (a type
                       narrowing that is wrong) is not caught here
Stored   -> address, the value proven a heap object : `proven_object_word`: the stored word as it stands,
                       which holds the address and the literal bit. No ref is built. A tuple field read
                       at a known arity and the header reads a type test makes under its kind guard
                       (`struct_field::schema_id`, `struct_field::is_named`) mask it to the address
RawInt/RawF64/RawAtom -> Stored : the word and a constant kind; no box
ValueRef -> Stored : the ref's payload and kind, read from the ref
ValueRef -> RawAtom : unbox the atom id via the ref API
ValueRef -> RawInt/RawF64 : none; a ref holds no number, so the path is a refuted proof and traps
RawAtom <-> RawInt/RawF64 : none; an atom is no number, so the path is a refuted proof and traps. A path
                       that returns an integer from a function whose result is typed an atom is one
matching lanes : pass through
```

So `send(pid, 42)`, where `send` takes `any`, passes 42 as its word and the
integer kind: two words, no ref. The interpreter refuses the same ask in
`as_ref_word`, which answers an error naming the kind. The same coercion rule
covers call arguments, continuation arguments, and typed closure capture slots.

## Tags And Platform Packing

`ValueKind` tags are semantic and platform-independent (`runtime/src/any_value.rs`):

```text
0  Null        4  Closure       8  BinRef        12 (unassigned)
1  List        5  Bitstring     9  Pid           13 Int
2  Map         6  BinView       10 Ref           14 Float
3  Struct      7  Resource      11 Destination   15 Atom
```

`11` is `Destination`, the kind of a slot that names a field still to be filled
(see "Open Fields"); it lives only in kind-byte slots, never in a ref word. `12` is
the one value of the kind field no kind owns: `ValueKind::new` accepts it (every
nibble is a kind) and a decode that would build a value from it refuses it. The empty list is `List` with a
null address (`AnyValueRef::empty_list`). Object storage also uses an
`EMPTY_LIST` tail sentinel (`0x8`, an address inside the OS-reserved unmapped
page 0, distinct from `nil`), but that sentinel is internal list-tail
plumbing, not the public tagged-pointer form of `[]`.

The *bits* that hold the tag are the same on every processor. The module `any_value::ref_word`
(`runtime/src/any_value/ref_word.rs`) owns the layout, as constants (`TAG_SHIFT`, `LITERAL_BIT`, `ADDRESS_MASK`,
`PAYLOAD_MASK`) and the door functions that read it (`kind_field`, `raw_address`, `payload`, `renamed`,
`is_literal`):

```text
bits  0..56   address            (mask 2^57 - 1)
bit   57      literal bit        (address + literal bit = payload, mask 2^58 - 1)
bits 58..61   kind
bits 62..63   zero in a ref word
```

Nothing sits above the kind in a ref word, so its kind is `word >> 58` with no
mask, in the runtime (`ref_word::kind_field`) and in generated code
(`native_codegen/clif.rs` `kind_field`, one `ushr`). The address and the payload
are each one run of ones. A list link keeps the same address, and its kind where a
ref word has it, and stacks the alias bit at 62 and the terminator flag at 63 above
the kind, so a link's kind read masks (`read_head`).
`runtime/src/target` and `src/compiler2/target` hold what differs per processor:
the process register, the call wrappers and the pointer a load goes through.

An atom ref is the tag word or'd with the id, on both archs. A pointer ref is
the same: compiled code tags an address by OR-ing the kind word over it, on
every target, because no address has a bit in the kind field. The heap lives
in one reserved range whose end the runtime asserts (debug builds) lies at or
below the end of the address field (`1 << 57`) and below the destination
selector (`1 << 48`, see "Open Fields") when it reserves or grows the range,
and program data lies in the image, far below it. The word OR-ed over is a bare
address, or a stored payload (address plus literal bit, which sits below the
kind field).

The code generator's `CodeTarget` (`src/compiler2/target`) emits what differs
per processor: `access_pointer`, the pointer a load or store goes through (the
word on arm64, the masked address on x86_64). `heap_ref_word_from_addr`
(`native_codegen/fn_ctx.rs`) tags an address, and `kind_field` and
`address_value` (`native_codegen/clif.rs`) read a ref word the same way on every
processor. Keeping codegen on the `ref_word` constants rather than a hardcoded mask
is what keeps compiler2 CLIF dumps aligned with the runtime packing model.

## The literal bit

A *literal* is an object the program carries in read-only data rather than on a
heap: a static struct (`.fz_static_struct_*`), a static map (`.fz_static_map_*`), a static closure, a halt
continuation, a short binary literal. Every reference to a literal has one bit
set in its address word, owned by `ref_word` (`LITERAL_BIT`,
`is_literal`, `raw_address`, `PAYLOAD_MASK`): bit 57 on every processor, just
below the kind field. arm64's Top Byte Ignore hides bits 63..56 on a load or
store, so a ref word that still carries its kind loads through, and so does one
that carries the literal bit at 57: generated code dereferences an arm64 ref
word as it is (`CodeTarget::access_pointer` answers the word). x86_64 faults on
a non-canonical address, so it clears everything above the address first. Every use of an address as a number, on both, drops the kind and the
literal bit (`address_value`, `heap_word_addr`, `raw_address`). The bit sits in
the *address* word, so the same position holds in the ref word, a struct field or
closure capture payload, a map key or value payload, a list head payload and a
list link's tail. `ValueKind`, kind bytes and the map key/value kind byte are
unchanged, and `AnyValueRef::tag()` ignores the bit because it lies below the
kind: the kind is the shift `word >> 58` in the runtime and in generated code.
A list link's bits are, from the low end: the address (0..56), the kind (58..61),
the alias bit (62) and the terminator flag (63); a link holds no literal bit. A ref word read as a number on arm64 is not caught by
a fault, so `access_pointer_audit.rs` and `tests/target_scan_test.rs` hold the
line: a pointer from `access_pointer` is only ever loaded or stored through.

The empty list never carries the bit: a literal is marked only on a non-null
address, and `[]` is the null address. So `AnyValueRef::empty_list().raw_word()`
is the one ref word that is `[]`. A stored pair holds `[]` as the word `0` under
the `List` kind. Native code asks `[]` and "is a cons" in
`native_codegen/list_question.rs`, which reads a kind only when the value's type
does not prove it a list. A ref whose type proves a list is `[]` when its
address field is null (one `and` and a branch on zero); a ref that may be any
kind is `[]` when its word is the empty word, and a cons when its kind is `List`
and its word is not; a stored pair under a proven list type is asked its word
alone.

A binary literal of `SHARED_BIN_THRESHOLD_BYTES` (64) or fewer is one read-only
object with a heap bitstring's layout (`bitstring_object_image`: header word,
bytes, a NUL, zero padding to 16). Native code emits one per distinct bytes and
bit length per module (`BitstringLiterals`, `.fz_bs_literal_*`); the interpreter
keeps one per node (`Node::static_bitstring`, through `binary_literal_value`).
Naming such a literal allocates nothing, a collection leaves it in place and a
message copy shares it. A longer literal is a static `SharedBin`, and naming it
allocates the view over it.

The bit is set only where a literal is named: `static_object_ref`, the entry
thunk, the child-literal payload words of a static struct (a relocation whose
addend is the bit), and an int or float field read from a literal struct
(`read_field_stored`; a heap child keeps the bit its stored payload word
carries, and an atom field is its id, which names no object and carries no
bit). Fresh heap allocations never set it. Anything that dereferences,
compares identity, hashes or keys on an address reads it through
`ref_word::raw_address` (`AnyValue::heap_addr`,
`AnyValueRef::addr`, `heap_word_addr`, `AnyValueRef::*_addr`), so a literal and its raw address agree; code that
re-packs an address must carry the bit (`AnyValueRef::literal`) or it names a
heap object that is not there.

The collector, deep copy and the debug formatter test this one bit: a tagged
reference is left in place (collector) or shared (deep copy), an untagged one is
a heap pointer in from-space or, for a minor collection, in an old block it
leaves as it is. The collector asks `FromSpace::moves`: untagged, and inside the
from-space. A major collection's from-space is every block, so that is the
literal bit alone; a minor collection's is the young blocks, read off the age
table: one byte per granule of the reserved heap range (`heap/arena.rs`), set
for a block allocation made and clear for every other block. A pooled span
keeps one capacity at one address for good, so its table bytes are all equal and
the first decides; a block made reads that byte and writes the span only when
the byte differs from the wanted mark. A released pooled block keeps its mark,
which is why no reader may ask the table about a freed address (the debug
classifier cannot tell a stale pointer into a free pooled block from a live
one). Exact and huge spans come from the splitting span list and write on make
and clear on release. The range and the table grow by hinted mmap at their
exact ends; an extension that lands elsewhere panics. No block's end is another
block's start: `span_len` gives every span 16 to 32 bytes of slack past its
block's capacity, which holds no object, and the next span begins after it.
A block's capacity, `block_end` and its in-use bytes do not count the slack.
The table byte has a second mark: `REGION` (bit 1) lies under every granule of a
continuation region's chunk, so a chunk never reads young. A one-window chunk is
a block of the pool's region class, in a batch marked once for good (free or in
use); an oversize chunk is an aligned exact span marked when it is made and
cleared when it is released. Chunks have no slack: a chunk's end may be a heap
block's first byte, which is why a frame edge names only a frame's first word.
An untagged pointer is a heap pointer or a pointer to a frame of a process's
continuation region (`runtime/src/region.rs`). A region frame never moves: a
chunk lies in the heap range and reads as a region chunk
(`Reservation::region_at`), except a process's first chunk, which lies in its
shell's allocation outside the range. The roots and the slots of a frame ask the
heap range (`FromSpace::in_heap`) and, in a major collection, the region mark
(`FromSpace::keeps_frame`) before the age table; a minor collection asks nothing
more, because a chunk is not young. The trace of data asks the age table alone
because no data object holds a frame, and the collection forwards the slots
of the region's live frames as roots (`Process::collect`). It is a third class beside the heap pointer and the
literal, and the literal bit is not reused for it.

A collection that has forwarded a frame's slots leaves them naming old objects
only, since a collection copies every young object it reaches into old blocks
(there is no aging), and the only writer of a pushed frame is the push itself
(compiled code and `materialize_outcome_frame` write a frame whole, and a body
frame, which is written in place, lives on the heap). So the walk marks the frame
(`WALKED`, bit 1 of its header word, in the nibble a heap object keeps for the
forwarding marker: no frame is ever forwarded, and every reader of a frame's
layout shifts the nibble away or reads the header's high half), and a minor
collection skips it. The walked frames are the region's oldest, because a pop
removes the newest frames and a push writes a whole new header; a minor walk
therefore goes from the newest chunk and stops after the first chunk that held a
walked frame (`Region::walk_frames`), and a major collection walks every frame.
`GcStats::root_frames` and `root_frames_passed_over` count them. Debug builds also record old
blocks and cross-check (`FromSpace::assert_classified`,
`HeapView::assert_classified`): an untagged pointer must lie in a young or old
block (`HeapView` also asks that it lie in the source heap's blocks) or in a
chunk of some region (the table's region mark, or a debug-only table of the spans
of the slabs' first chunks), a tagged one in neither,
and none may lie in to-space; and while a data object's edges are forwarded
(`Tracer::data_scan`) none may point at a region chunk, since no data object
holds a frame. Compiled code reads the same table through the heap's biased table
address after its own literal check, because a body frame can be a literal outside the
range (a body frame is always on the heap or a literal; a region frame is never written in place); `fz_frame_for_write` only copies.

One `Tracer` (from-space, heap, the heap's worklist of copied objects) is
the collection's context, and `Tracer::forward(word, kind)` is its one
forwarding primitive. The pair is a stored word (address and literal bit) and
its kind. A non-heap kind, a null address and an object `moves` rejects come
back unchanged; any other object is copied once, its forwarding marker written,
and the word returned with its address bits replaced, so a word that carries a
tag above its address keeps it. A trace method reads (word, kind) from a slot
and writes the returned word back; it never builds or decodes an `AnyValue`,
and a kind is never rewritten, since forwarding never changes one.
`forward_root` is the one root entry: every root forwards as its `AnyValueRef`
word. `forward` is
`#[inline(always)]` because the trace's speed depends on it inlining into each
trace loop, and the optimizer's choice there shifts with the codegen-unit
split.

A copy is sized by its kind, inline (`object_size_of_kind`): a constant for a
cell, a view, a `BinRef` and a resource, the schema for a struct, and the header
for a map, closure or bitstring. A trace that names the kind, a list's tail,
copies a constant size. An object of up to 64 bytes is copied as paired words;
only a larger one calls the library copy. The to-space bump is inline, and a
copy that outgrows its block takes the cold `Heap::overflow_to_space`.
`Heap::collect` carries no inlining attribute: it is a single instantiation of
about four thousand instructions with one caller, `Process::collect`, so the
optimizer keeps it a call and a quantum that does not collect pays nothing for
its frame.

## Container Storage

Containers *appear* to store `AnyValueRef`s when dynamic code reads them, but
that is a projection rule, not the physical layout. Each object holds payload
words plus its own packed kind metadata, and the ref API reconstructs a ref on
read:

```text
List cons (16 bytes): head payload word
                      link word = tail address + head kind (58..61), alias
                                  bit (62) and terminator flag (63);
                                  the low nibble is clear
Map:                  count, one packed key/value kind byte per entry,
                      then key payload words, then value payload words
                      -- UP TO 32 ENTRIES ARE SORTED BY KEY; more are a hash trie, see below
Closure (lambda):     ClosureDenotationId + header word, code pointer,
                      capture payload words, capture kind bytes
Continuation frame:   internal denotation + header word (word count, halt
                      kind, ref and pair counts), code pointer, ref words,
                      stored pairs (word, kind word), raw words; no kind bytes
```

A continuation frame (a closure whose denotation is `ClosureDenotationId::INTERNAL`)
holds each slot as the code that builds it holds the value. The collector
forwards the `refs` words as roots, forwards each of the `pairs` by its kind
word, and never reads the raw words; `ContinuationShape` and
`continuation_for_each_edge` in `runtime/src/any_value.rs` are the one
description of the layout, and `closure_size` sizes either kind of closure
from its header.

A list that ends in a value that is not a list (`[1 | 2]`) is an *improper*
list. `ListLink::tail()` answers a `ListTail`: `Proper(addr)` (0 is `[]`),
`Terminator(cell)` or `Hole`. The last cell's link carries the terminator flag
(bit 63, disjoint from the address, kind and alias bits) and names a
*terminator cell*: an ordinary 16-byte cons whose head holds the terminator as
a (payload, kind) pair and whose tail is `[]`. A terminator cell is therefore an
ordinary list cell to the collector (`ListCons::tail_cell_addr` is the one edge
it follows), to deep copy and to `share_spine`; a scalar terminator is stored in
the cell and boxed nowhere. The constructors are `ListLink::to_addr` (proper
only), `to_terminator` and `hole`; `ListTail::value` is the tail as a term and
refuses a hole. A set flag with a zero address is a hole, reserved for a
destination that fills its terminator after the cell is placed; every reader
refuses it. `Heap::alloc_list_cons_any(head, tail)` places the terminator cell
for a tail that is not a list, and a cell rebuilt in place takes a whole new
link, so a rewrite drops the flag. `length` of an improper list raises
`ArgumentError` (`fz_list_length` answers -1); comparison orders the terminators
as terms after equal elements, as Erlang does, and the hash folds the
terminator in.

Every heap object's header word keeps its low nibble clear, because the low nibble belongs to
the Cheney forwarding marker (see "GC: Roots, Edges, And Lifetime" below); a
region frame, which is never forwarded, uses bit 1 of it as the `WALKED` mark. Little-endian:

```text
Struct:    (schema_id << 40) | fields << 6 | named bit (bit 5) | shared mark (bit 4)
           schema_id: 24 bits; fields: 34 bits, always the struct's own count
Closure:   (denotation << 32) | (flags << 4) | (arity << 20)   arity < 4096
           (a continuation frame's arity field holds refs | pairs << 6)
Bitstring: bit_len << 4 | shared mark (BINARY_SHARED_MASK)
Map:       count << 4                                  (published)
           FLAG(bit 63) | filled << 33 | capacity << 4  (destination, 29-bit fields)
```

Accessors (`struct_shape`, `named_struct_schema`, `closure_denotation`,
`closure_arity`, `bitstring_bit_len`, `map_count`) and constructors
(`StructShape::header_word`,
`closure_header_word`, `bitstring_header_word`, `map_header_word`,
`map_destination_header_word`) in `runtime/src/any_value.rs` are the only code
that knows these layouts.

The closure header separates user arity from captured count and scheduler halt
kind. A user closure has exactly one slot per lexical capture, in the immutable
source binding order fixed before specialization. Each slot retains the whole
runtime value: raw scalar payload plus kind byte, or one composite/callable
reference. Demand, inlining, and wrapper ABI choices do not erase captured
information. Invocation projects those values into the selected execution ABI;
capture reads ask the slot's kind byte and carry no construction-set lookup.
Construction wrappers retain the source type annotation beside each capture
layout. Physical callable descriptors share function, arity, and layouts only;
specialization never replaces the wrapper's capture annotations.

`ClosureDenotationId` projects the World's `FunctionId` into the header.
The Node retains the same shared typed `FunctionDenotation` source origin for
ordering. Code pointers and wrappers own execution; source denotation plus the
one immutable environment owns runtime identity. GC and transport preserve
both. Scheduler-only closures use `INTERNAL`, which user rendering and
comparison reject.

### A named struct's module is its schema identity

A named struct's schema (`Schema::module`) is the only place its module lives:
the heap object stores its schema id and no module word, and the registry
keeps no second copy (`SchemaRegistry::named` maps a module to its id). Three
reads of that identity exist:

- `p.__struct__` answers the atom `Elixir.<Name>`, the same atom an alias
  spells in value position, so `p.__struct__ == Pt` holds. Where the types
  name the one struct `p` is, the backend step is that constant and nothing
  is read. Otherwise it lowers to `Prim::StructModule`, which calls
  `fz_map_read` with the `__struct__` key, so a struct and a map carrying that
  key answer alike. It is a read of the
  identity, not a stored field; `ProjectionKind::StructField` in patterns never
  names it.
- `Heap::named_schema` answers the struct schema of the module a map names.
  A value in the struct layout names its own schema. A map in the entries
  layout names the atom under its `__struct__` key: `NamedSchema::Schema` where
  a struct is registered for that module, `NamedSchema::Undeclared` where none
  is, and `NamedSchema::None` where the key is absent or holds no atom.
- The inspect renderer's `struct_value` prints by identity: a Range as its
  literal (`1..10`, `1..10//2`), a named struct as `%Name{field: value}` in
  schema order (a nested module as `%Outer.Inner{...}`), a tuple as `{a, b}`.
  A struct's fields are keyword entries: each name is spelled by the same
  keyword-key rule as a map's or a list's (`"foo bar": 1`), and each field
  spends one from the `limit:` budget (`%Pt{x: 1, ...}`). The `__exception__`
  field is not printed and spends nothing.

### A run-time type test reads the module in either layout

A `RuntimeTypePredicate` carries two answers about maps. `maps` admits the
maps that name no module. `named_structs` is the set of modules a map may
name. The test for every map (`RuntimeTypePredicate::map_kind`) sets `maps`
and admits every module.

`Types::runtime_type_predicate` derives both from what the type says the map
holds under `__struct__` (`MapSig::field_at`): the field that names the key, or
else what the type gives every atom key. A key that may be absent, or that may
hold a value that is not an atom, admits the maps that name no module; the
atoms it may hold are the modules. So `%{}`, `%{binary => integer}` and
`%{atom => integer}` admit no struct, `%{optional(:__struct__) => Range}`
admits a `Range` and a map that names none, and an open map admits both
(fixtures `02410` and `02411`).

A struct's header word also holds its field count, written once at birth from
its `StructShape` (`StructShape::header_word`) and copied verbatim. Bits 6 to
39 (`STRUCT_HEADER_COUNT_SHIFT`, `STRUCT_HEADER_COUNT_BITS`) hold it. A named
struct's schema id sits above it in bits 40 to 63
(`STRUCT_HEADER_SCHEMA_SHIFT`; every id is below `STRUCT_SCHEMA_ID_LIMIT`); a
tuple has no schema, and its schema field is zero. Named schema ids start at
`FIRST_NAMED_SCHEMA_ID` (1), so no named struct's schema field is a tuple's:
the registry numbers schemas from 1, `StructShape::header_word` refuses a
named schema 0, and `SchemaRegistry::get(0)` panics. `StructShape::of_header`
reads the word back as `Tuple(arity)` or `Named { schema, fields }`. The count says where everything in the
object lies (`struct_layout_of_header` is `SlotLayout::of` of it), so the
collector, the send measurement and the copy size and walk a struct from the
word they already hold and never ask the schema registry. A tuple's count is
its arity. 34 bits count more fields than any struct that can be allocated, and
more than BEAM's tuple limit of 16,777,215, so the count always fits and no
reader has a fallback; `StructShape::header_word` refuses a count or a schema
id that does not fit its field. A named struct read as a map answers one entry more
than its fields, its `__struct__` key: `struct_map_key_count(header)` adds it
where the named bit is set (`named_struct_key_count` is the same rule for a
field count the compiler holds).

A value of kind `STRUCT` is asked by its header. Its named bit (bit 5 of the
header word, `STRUCT_HEADER_NAMED_MASK`) says its schema is a named struct's, so
"any named struct" is one test of the word, and "a tuple" is its absence. The
bit is written by every constructor (`StructShape::header_word` sets it for
`Named` and clears it for `Tuple`, and `SchemaRegistry::struct_header` answers
a registered schema's word) and never changes, so a copy or a collection keeps
it. "A tuple of arity n" is one masked compare of the word
(`header & TUPLE_TEST_MASK == tuple_test_word(n)`: named bit clear, count n),
and "a named struct of schema s" is the schema field alone
(`header >> STRUCT_HEADER_SCHEMA_SHIFT == s`, a shift and a compare with an
immediate), since s is never a tuple's 0. No tuple arity is registered anywhere, so a
program carries no table of arities and a test may ask any arity. A value of kind `MAP` is asked by `Heap::named_schema`: it passes the `maps` axis where it names no
module and the `named_structs` axis where the module it names is admitted, so
a struct grown by a put of a new key still passes its struct's test. The
interpreter reads through `RuntimeValueReader::map_module`; native code calls
`fz_map_named_schema_ref` under a `MAP` kind guard and compares the word
against the admitted schema ids. Where a test admits every map or no map the
kind alone answers and nothing is read.

The emitter (`native_codegen/runtime_test.rs`) asks the axes that cost one kind
comparison first and reads further only where they have not admitted the
value, so `is_map` of a map decides on its kind: `emit_runtime_type_branch`
jumps to the caller's admit block from the first axis that admits, and a map is
admitted by the MAP comparison (`value_is_tag` compares the kind word as read,
with no byte cut out of it). A caller that needs a value takes
`emit_runtime_type_flag`, the same branch with its outcomes joined. A named struct is admitted by the
STRUCT comparison and the named bit, and no schema id is read or compared. The interpreter reads the same header
(`struct_read` in `runtime_type_predicate.rs` answers its `StructShape`).

A tuple is a `STRUCT` with no schema, so it is no map:
`Heap::map_layout` answers `None` for it, and the interpreter's `is_map_value`
and `fz_map_size_of` ask `map_layout`.

### A field of a known struct is a slot

`Types::sole_struct` answers the struct every value of a type is, when there
is exactly one: the type admits only maps, and each of its clauses names the
same struct. Two field typings of one struct, or a struct with some values
subtracted, still name it.

An update that replaces `__struct__` types its result as the record holding
the new value under that key (`Descr::refine_map_field`), so the result names
the new module, or none where the value is not one atom, and its fields are
found by name.

`compiler2::key_read::key_read` is the one place a read of one literal atom
key is decided from the base's type. It answers `KeyRead::Slot` for a known
struct's declared field (`slot` is the field's position in its `defstruct`),
`KeyRead::Module` for `__struct__`, `KeyRead::Scan` for an atom key of a base
whose type is a plain map (`Types::plain_map`: no `__struct__` atom key), and
`KeyRead::Runtime` for every other base (a map that may be a struct, a
resource, a union of two structs, `any`) and for a key the schema lacks:
`sole_struct` knows a struct by the module it names, and a map naming the
module may have grown the key (only a struct the program builds is closed,
`set-theoretic-types.md`), and a `%Pt{}` pattern admits a map that lost a
field. `Scan` does not say the key is held:
a read that finds `b` absent answers nil, and the field read `m.b` is a `%{b: v}`
key match whose miss raises `KeyError`. Every single-literal-key read
site asks it:

- `BackendLowerer::field_read` (the `value` field of a resource) and `index_read` (`base[:key]`)
  lower a slot to `BackendStep::StructSlot { base, module, slot, field }`, the
  module to a constant, and the rest to `FieldAccess` / `MapIndex`, which find
  the key by name at run time. The step is part of the backend program, so the
  interpreter, the JIT and the native build all read by slot. Native lowering
  of `FieldAccess` asks it once more and lowers a `Scan` to `Prim::MapField`,
  the inline key scan (`WordKeyFind`) that ends in the value's word and kind
  with nil for an absent key; the interpreter reads by name and answers the
  same.
- Native dispatch lowering (`jobs/native.rs`) asks it for the `MapValue` and
  `StructField` projections of a map or struct pattern and for the
  `MapKeyPresent` question. `Map.get`, `Map.fetch!` and `Map.has_key?` reach
  it as ordinary `case` patterns whose pinned key is a variable of exactly one
  atom type. A slot projection is `Prim::StructSlot`; the presence question is
  `Prim::StructKeyHeld`, which is true in the struct layout and otherwise asks
  the runtime; `__struct__` is a constant. The interpreter executes the
  dispatch plan itself and finds these keys at run time.

The type says which struct a value is, not how it is laid out, so the step
asks at run time. A value in the struct's own layout is read by slot. A value
in the entries layout is read by name, as `FieldAccess` reads it. The
interpreter asks `Heap::has_struct_layout_of`. Native code asks
`CodegenFn::has_struct_layout`: the reference's kind is `STRUCT` and the
object's first word is the struct's header word, both tested inline before
one branch. The read by name is the cold block.

The interpreter reads the slot with `Heap::read_field_stored`, which
answers the word and kind the struct stores (`interp_struct_field` decodes the
pair with `interp_value_from_stored`, so no ref is built for a number). Native code lowers the step to
`Prim::StructSlot`, and a tuple's `Prim::TupleField`, and a receive's dispatch
reads a tuple's fields, all through `struct_field::read`, which answers the lane the field's type travels in
(`Types::value_lane`, the rule `AbiValueRepr::for_ty` is derived from). A field
is its word at `SlotLayout::slot_offset(i)` and, when the lane needs it, its kind
byte at `SlotLayout::of(n).kind_offset(i)`:

- float, integer, atom: the word, one load;
- list: the word under the list kind;
- a type that admits a number or a reference beside another kind (`Stored`):
  the word and the kind byte, with no ref built;
- no number and no reference (`Word`): the word under its kind byte, as for a
  binary, a tuple, a map, a function or a pid; the empty type, which has no
  value, rides here too.

A closure capture is read by the same rule. The boundary shim that unpacks a
lambda reads each capture in the repr the capture's type travels in
(`CodegenFn::closure_capture_as_binding`): a raw lane is one load, `Stored` is
the word and kind byte, and `ValueRef` is the word under its kind byte, which
needs no slot because `AbiValueRepr::for_ty` gives a type that admits a number
the `Stored` repr. `Prim::ClosureCapture` answers in the lane of its
destination's type (`CodegenFn::closure_capture_in_lane`, through
`struct_field::answer`), and a receive dispatch reads the capture as the pair.
The runtime's `fz_closure_get_capture` answers the same word and kind.

A list cell's head is read by the same rule. `Prim::ListHead` lowers to
`list_cell::read_head` in the lane of the destination's type
(`struct_field::lane_of`), and `read_head` answers through the same
`struct_field::answer`: the head is the cell's first word (an `F64` in the float
lane) and, when the lane needs a kind, the kind in the tag bits of the cell's
link word. The reference lane's slot is the cell itself, so a `Stored` head is
two loads and the kind extraction, with no boxed test and no select. A receive
dispatch's head read has no destination and reads the reference lane.

A value the runtime returns as a stored word and kind answers through the same
`struct_field::answer`: a map read (`Prim::StructField`, `Prim::StructModule`,
`Prim::MapGet`, `Prim::MapField`) from `fz_map_read`, a terminated list tail
(`Prim::ListTail`) from `fz_list_tail`, and a declared extern's `stored_value`
result. Each is `fz_runtime::any_value::Stored`, built with
`Stored::of` from the word a container stores (`AnyValue::raw`), so the lane's
rules apply unchanged. Such a value has no slot, so `answer` is given none, and
the reference lane carries the word and kind as they came.

A tuple whose arity the type does not name reads it from the header's count
field with one bit-field extract, decoded once per object per block, and the
field is then read in place after it. A named struct in the entries layout
keeps the read by name. A dispatch that passes a tuple-arity test holds the subject, on that
edge, as a new variable of the tuple type the test proved (`Prim::Proven`, which is the same
value in the same form and emits nothing), so the field reads that follow name the arity and
load at fixed offsets. `elem/2` computes its read through the same
`struct_field::load_stored` with a run-time index. For example, `p.y` on a
`%Point{x: integer, y: integer}` in the struct layout is the layout test, a
mask and a load.

### A struct or tuple is one allocation, stored in place

`SlotLayout::of(fields)` is the layout of every struct and tuple: the header
word, one 8-byte slot per field, then one kind byte per field, padded to a
whole word. The runtime, the collector, static literals and compiled code all
place a field by it.

Compiled code builds one in `build_struct`. When every field is a constant
the object is read-only program data. Otherwise `CodegenFn::alloc_struct`
places the object with `emit_place` (the one inline bump) and writes its header
word itself, the schema id, the field count and the named bit (`emit_struct`,
`native_codegen/inline_object.rs`; the row is `Heap::alloc_struct_unwritten`
in the recipe table, which takes the header word and the size as constants).
The size is the layout's, a constant. The runtime is
asked only for room, when the tip is full. `CodegenFn::store_field` then
stores each field:

- A value whose kind the compiler holds (a raw integer, float or atom, a
  comparison's answer, the empty list) is two stores in place: the raw word
  at its slot and the kind at its kind byte.
- A reference whose type is a tuple, a map or a binary
  (`ty_is_addressed_object`) names its object by address, so it is also two
  stores in place: the reference without its kind, and the kind the reference
  carries.
- Any other reference may be a list. Its word and kind are
  read out of it (`list_cell::stored_parts_of_ref`) and go through
  `fz_struct_store_ref`, one call that shares the spine if the value is a
  list, and writes the word at the slot and the kind byte at the offsets it
  is handed. The interpreter's struct update calls the same entry with
  `Stored::of(value)`, so it boxes no number either.

The payload is not zeroed first. Every slot and kind byte is written before
the construction's next instruction, and the collector runs only between
quanta (`end_quantum`), so nothing reads the object half built. The bytes
after the last kind byte only pad the object to whole 16-byte slots, and
nothing reads them. The
interpreter and the runtime's own tuples use `Heap::alloc_struct`, which does
zero the payload, since their stores are not adjacent to the allocation.

### A map is a flat sorted array, or above 32 entries a hash trie

Every map has one entry per strict structural key. Up to `MAP_FLAT_MAX` (32) entries they are stored in comparator order in one array; a larger map is a trie (below).
`TermComparator` borrows Node and SchemaRegistry and is the authority for
construction, lookup, updates, equality, order, and iteration. Equal tuple,
list, nested-map, and binary keys collide even when separately allocated.
Integer and float kinds remain distinct recursively; numeric ordering compares
exact mathematical values before using kind to break strict ties. Signed float
zeros are distinct strict keys but equal under widening comparison. Equal binary
bits share identity across inline and view storage. Named schemas retain
typed module segments, and tuples use typed arity, so display collisions never
alias identities. AOT transports the same segments without a rendered-name bridge.
Resource keys retain the generative ID in their existing off-heap owner.
After validity checks, retained value identity proves equality without visiting
children; a shared immutable DAG is not expanded into a tree of comparisons.
Distinct allocations still compare by structural contents.

Public slot/ref builders normalize once: stable sort, then last-value-wins
deduplication. An unpublished destination header records capacity and filled
count, so each input entry writes its next slot directly. Freeze normalizes
and compacts that same allocation, then clears construction state. A published
map cannot be reopened for mutation. A put finds its slot with the one
ordered search (`Heap::find_or_place`, whose body is `Heap::flat_slot` in
`runtime/src/heap/map_boundary.rs`); a delete and a lookup find theirs with
`Heap::find`. The search has two fronts before the term comparator: an integer
or atom key is looked for by its word and kind, and an inline binary of whole
bytes is ordered against inline binaries by its words read big-endian, then by
length. Any other key, or a binary beside a view or a bit string, is ordered by
`TermComparator` (`Heap::find_or_place_stored`). One writer
(`Heap::write_flat_map`) makes every flat map that comes from another: it takes
the source and an `Edit`, which inserts a `StoredEntry` at a slot, replaces the
value of the entry there, leaves an entry out, or changes nothing. The entries
kept are copied as their stored words and kind bytes, none decoded: each was
shared when it was first stored, so only the new key and value are published
(`Heap::publish_stored`). A replace copies the map whole and stores the one
value and its kind. An insert writes the kind bytes shifted by one from the
slot on, then the keys and the values in three runs of words around the new
key and value.

`fz_map_put`, the runtime entry a put (`%{m |+ k => v}`, `Prim::MapPut`)
calls, receives the key and the value as stored words and kinds and
hands them to `Heap::flat_put_stored`, which builds the `StoredEntry` without
decoding either into a value. It takes a flat map with any key and value kind,
and leaves a trie, a struct and a map already holding
`MAP_FLAT_MAX` entries to `Heap::map_put_slot`, which uses the same search and
the same writer. The result is always a new map, so a put onto a read-only
literal copies it.
`Heap::write_flat_map` is `#[inline(always)]` and lives in
`runtime/src/heap/map_boundary.rs`, the one machine-code boundary of the map
heap: it compiles into each caller (`map_put_slot` and the other map
operations), so the `Edit` stays in registers instead of crossing a call
through the stack. What a machine function holds is read from the inline
remarks of a release build (`-C remark=inline`).
A struct that leaves its schema is first written as the entries map it
spells, and the put or delete is then that map's. An absent deletion returns
the original map with no allocation. GC and
cross-heap transport preserve structural order without a sort.

A list, tuple or map literal whose every part is a constant is one `Const`
step carrying a `LiteralTerm` (`LiteralTerm::constant`,
`src/literal_term.rs`): its parts are not steps, and its type is computed from
the term by the rules the tuple, list and map steps use. Native code builds it
with `literal_var` and the interpreter with `literal_term_value`; a constant
tuple whose layout spreads its fields over lanes is encoded field by field
(`literal_bound`). A constant list is still built on the heap each time it is evaluated. A
constant map whose order the compiler knows (`LiteralTerm::entries_in_key_order`)
and that is flat (at most `MAP_FLAT_MAX` entries) is read-only program data in
compiled code (`native_codegen/map_literal.rs`): `Prim::MakeMap` with
`in_key_order` and every key and value an immediate or another read-only
object (tuple, binary, map) is one `.fz_static_map_*` object, written with the
runtime's own layout functions, and a use is its address. It is never
allocated or written, the collector and deep copy pass it by pointer, and the
emitter refuses a heap reference or a map past the flat limit. A flat map in
key order whose keys are all literals (an immediate, or a read-only object such as a
binary, named by its address with the literal bit, never marked) but whose values are
computed is one inline allocation (`emit_inline_map`, `Heap::alloc_flat_map_unwritten`
in the recipe table): the header word, the tag bytes a word at a time (a
constant unless a value's kind is known only at run time), each key's word and
kind as the read-only map stores them (`literal_key_word`) and each value's stored
form (`CodegenFn::stored_entry`, which marks a heap value shared as
`Heap::write_map_entries` does). One question, `literal_fields`, decides both
read-only and inline: whether every key (and then every value) is an immediate or a
read-only object. Any other literal fills
a destination through the runtime. A put (`Map.put`, which is `%{map |+ key
=> value}`) of a literal key onto a map
this function built in key order from literal keys (`Provenance` in
`NativeFnCtx`, which follows a map through block parameters entered once:
copied-call heads, a single return, a clause entry and an entry one tail hands
control to) is not a call: `fold_map_put` builds the one map of all the entries,
in the order `entries_in_key_order` gives, a put key replacing the value of an
equal key. The maps the chain
passed through are read by nothing, so `lower_make_map` does not build them
(`ir_dce::VarUses::live`: a value forwarded only to block parameters nothing
reads is dead). A put after a join of several paths, onto a key that is not a literal,
or onto a map of another origin, is the runtime's `fz_map_put`. The interpreter
builds the same literal on the heap, so the map-allocation counts of the two
differ, and a rendered map is walked whether or not its address is a literal.

`map_size` of a value made in the function is a constant, by the same
provenance. A map built in key order holds each of its entries once, so
`fold_map_count` answers `Provenance::map_count` (the number of entries) in
place of the `fz_map_count` call; a struct made by `Prim::MakeStruct`, or
stored into by `Prim::StructWith`, is in its own layout and answers
`struct_map_key_count` of its fields (one more than the field count: the
`__struct__` key counts, as `map_size(%Pt{})` does in Elixir). The map or
struct is then read by nothing and is not built. A struct that arrives as a
parameter is not folded, though its type names one module: a `%Pt{}` pattern
or written type is open, and a struct grown by a put of a new key is in the
entries layout, still of that type, with more keys than its schema has; it reads the
count from its header, whichever layout it is in. A `Map.put` of
a key known only at run time, or of a map of another origin, is counted at run
time.

A map literal whose keys are all ground literals, or that has one entry, is
sorted by the compiler, not the runtime. `entries_in_key_order`
(`crates/fz-types/src/ground_value.rs`) is the one function that answers a literal's
compile-time order, and it is the runtime's strict key order
(`TermComparator::key_order`): every integer before every float, integers by
value, floats by IEEE total order (`-0.0` before `0.0`, `1` and `1.0` two
keys), numbers before atoms, atoms by name and never by id (`true`, `false` and
`nil` are atoms of those names), atoms before binaries, binaries by bytes with
a prefix first (`Bin::cmp`; a `Binary` and a `Utf8Binary` of one text are one
key). The answer does not depend on the numbers a build gives atoms, and one
entry has no order to keep whatever its key. It writes `BackendStep::Map`'s
entries in key order, keeping the last entry written for a repeated key, and
marks the step `in_key_order`. The parity test in `map_literal_test.rs` holds
the compiler's order to the runtime's over generated keys of every kind. A
literal with a key known only at run time, or a float that is not finite,
leaves the order to the runtime. Every value is its own earlier step, so each is still
evaluated, in source order. Such a literal fills its destination in order and
ends in `fz_map_dest_publish` (`Heap::map_destination_publish`), which
publishes the entries where they stand; a debug build asserts the order. For
example, `%{b: f(), a: g(), b: h()}` calls `f`, `g` and `h` in that order and
puts `a` then `b`, with `h`'s value. A literal with a key not known while compiling
keeps its source order and ends in the freeze. A flat build destination is sorted where
it stands (`Heap::normalize_destination_entries`): entries move as the tag
byte and key and value words they are stored as, and only keys are decoded,
to be compared. A repeated key keeps its first slot and its last value, and
the survivors move down to the layout of the smaller count
(`compact_destination_entries`) before they are published in place. A
destination of more than `MAP_FLAT_MAX` entries is published as a trie from
its normalized entries. The interpreter and native code build every map
literal this way.

A single update of a flat map copies the array of at most 32 entries; an update
of a trie copies one path (below). Use bulk operations when touching several
keys. Iteration of a flat map
follows strict fz term order, including atom names and binary content;
Elixir's atom-key iteration may differ because it uses VM identity.

#### The hash trie above 32 entries

`term_hash` (`runtime/src/term_hash.rs`) is the one hash, and it agrees with
strict key equality: equal keys hash equal in every representation. Ints and
floats hash under different tags, a float by its bits; a bitstring by bit
length and content, whether inline or a view, with the bits
past its length left out; a tuple by arity and fields; a map as a sum over its
entries, so a flat map, a trie and a named struct spelling the same entries
hash alike; a pid, ref or resource by its word. An atom hashes by its key
hash (`atom_key_hash`, a hash of its name), which `AtomTable` keeps when it
interns the atom, and a closure by the hash of its source denotation, which the
`Node` keeps when it registers the denotation. Neither depends on an id, so trie order is the same under the
interpreter, `run` and `build`. A hash walks a tree of containers, so after 256
containers it remembers each container's hash by address and a shared
substructure costs one lookup.

A trie node (`runtime/src/any_value/map_node.rs`) is a Map object whose first
word has bit 62 set:

```text
trie node:   TRIE | total << 36 | child_map << 20 | data_map << 4
collision:   TRIE | COLLISION | count << 36
node body:   tag bytes, keys, values (one per data_map bit), children (one word per child_map bit)
```

The node size is a function of its header alone, and the low nibble stays
clear for the forwarding marker. A hash takes four bits per level, top bits
first, sixteen levels; a slot holds an entry or a child, and a node exists
only where two or more keys share the path, so a key set has one trie whatever
order built it. Keys with equal 64-bit hashes share a collision node and are
told apart by equality. `total` counts the entries at and beneath a node, so
the root answers `map_size` in constant time and bounds a map at 2^25 entries.
Compiled code reads that count from the header where it stands (`map_count.rs`,
the `fz_map_count` row of the recipe table): a flat map's `count << 4`, a trie
root's `total`; a struct's is the key count field of its header. A struct whose
field is all ones, and a destination still being filled, call `fz_map_count`. A value made in the function has no count to
read (see the `map_size` fold above).
The collector traces a node's own entries and its children from the header, and
deep copy and gift copy each node once per path that reaches it.

The child map lies right above the data map and the bits below the data map
are clear, so where an entry or a child sits is one left shift of the header
and a popcount: shifted by `60 - slot`, the header keeps the data bits below the
slot; by `44 - slot`, the child bits below the slot and every data bit, which is
the child word's distance from the first value. Compiled code walks a trie this
way (`WordKeyFind`, in `docs/pattern-matching.md`), and reads an atom's key hash
through `Process::atom_key_hashes`: the address of the table's word that holds
where the key hashes begin, which the table updates as it grows and which
stays where it is while the node lives.

Compiled code orders two atoms through `Process::atom_name_prefixes`, the
address of the table's word that holds where the name prefixes begin (the first
eight bytes of each name, big-endian and zero-padded, one word per atom id; it
moves with the table and stays where it is while the node lives). Two prefixes
that differ order as unsigned integers exactly as their names order.

`Heap::map_layout` answers `MapLayout::Trie` for a root. A map of more than 32
entries is always a trie and a map of 32 or fewer is always a flat array:
`alloc_map_slots`, `alloc_map_from_pairs` and the destination
freeze and publish make a trie when more than 32 entries result, a put of a new
key on a flat map of 32 entries makes one (`map_put_entry`), and a delete on a
trie of 33 entries makes the flat array (`trie_delete`). Debug builds assert
that no flat map is published with more than 32 entries.

Entries that come in any order, with a key possibly repeated (`alloc_map_slots`,
`alloc_map_from_pairs` and a build destination of more than
32 entries), all end in `runtime/src/heap/map_entries.rs`. Up to 32 entries are
ordered in a stack array by the cheapest comparison their keys allow and written
into one flat map; more are sorted by key hash, a repeated key being a run of equal
hashes, and become a trie, or the flat map when the repeats leave 32 or fewer. In
both the last value of a repeated key wins. `alloc_bulk_map_entries` takes entries
already in key order with no repeat and sorts nothing.

Put and delete on a trie (`trie_put`, `trie_delete` in
`runtime/src/heap/map_trie.rs`) copy the nodes on the path from the root to the
slot the key's hash names, and share every other node by pointer. A put
replaces the value of an equal key, fills an empty slot with an inline entry,
or, where the slot holds another key's entry, moves both into a new child
(repeating a level while their hash bits agree, and ending in a collision node
when all sixteen levels agree). Each copied node's `total` is updated. A delete
that leaves a child holding one entry pulls that entry up into its parent, so
a key set has one trie whichever puts and deletes built it; a collision node
keeps its entries in key order for the same reason. Deleting an absent key
returns the map it was given and allocates nothing. Nodes are allocated
bottom-up and each is complete before the next allocation; allocation never
collects (collection runs between quanta), and no old node is written. An
update `%{m | k: v}` of a trie stores into the trie it was given:
`map_update_copy` answers the root, each store of an existing key is a
`trie_put`, and a store of an absent key is the miss.
Enumeration (`map_view_entries`, `Enum`, `Map.to_list`, `for`,
`inspect`) is node order: a node's entries in slot order, then each child's. It
is a function of the hashes, so anything that needs key order sorts the entries. Entry `i` of a trie (`map_view_entry`) skips
whole children by their totals and costs one header read per child passed, so
reading every entry by index costs more than one walk; `Map.to_list`, `keys`
and `values` walk once (`Heap::map_list`). Equality and ordering of two maps are those of the
same entries in a flat map: ordering sorts both sides by key.

### A struct is a map in its own layout

A named struct is a map whose keys are its fields and `__struct__`. It has a
second physical layout, the schema-backed object, but no operation asks which
layout it holds: every map read and write goes through
`Heap::map_layout` (`runtime/src/heap/map_view.rs`), which answers
`MapLayout::Entries` for the sorted array, `MapLayout::Trie` for a trie root and `MapLayout::Struct` for a named
struct, and `None` for every other value, a tuple included. A struct's keys
come in map key order, `__struct__` among them; `SchemaRegistry::map_keys`
holds that order once per schema.

A struct answers a map question through its schema's `StructReading`
(`runtime/src/heap/struct_reading.rs`): the keys in map order, each key's atom
id, and for a field its declaration index, its slot offset and its kind offset;
for `__struct__` the module atom. A `Node` holds one reading per named schema,
indexed by schema id (`Node::struct_readings`), because atom ids belong to the
node. `Node::read_struct_schemas` builds the reading of each named schema its
registry gained since the last call; `Heap::register_schema` calls it, and the
three paths call it once their program's schemas are registered (the JIT when
the node is made, the AOT in `fz_aot_register_named_schemas`, the interpreter
in `register_struct_schemas`, which the macro path calls again on a running
process). A tuple has no schema and so no reading. A reading is never changed or freed,
and the table only grows, so a reading stays where it was built. Asking a
schema nobody read panics.

A lookup answers values: `StructReadings::locate` gives a key's position, what
answers it (`KeySlot::Module` or `KeySlot::Field`) and the struct's `SlotLayout`,
so no borrow of the table is alive while the heap is written. `StructReading::read_key`
answers a key's stored word and kind straight from a struct's object for
`fz_map_read`. A walk over every key (`map_list`, `map_view_entries`,
`map_batch`, `entries_spelling_a_struct`) takes one `&StructReading` per walk.
The table is a `GrowOnly` (`runtime/src/heap/grow_only.rs`): each reading is its
own allocation that is never moved, changed or freed while the table lives, so a
reading is read through `&` with no borrow flag. Its one `unsafe` pair carries
the three facts that make it sound. Each field's slot and kind byte are
`SlotLayout`'s, from the schema's field count. A struct's module, `__struct__` and field names are
atoms of the program's build-time table (`BackendSchema::atom_names`, owned by
`AtomOccurrence::Schema`), so building a reading appends no atom at run time.
`Heap::copy_struct` keeps the original's header without the shared mark; a
debug build checks it against the registry in `alloc_struct_unwritten`.

Comparison and printing read the map, not the layout.
`TermComparator` (`runtime/src/term.rs`) places a named struct in the map
category of the term order, after every tuple, and compares two maps by size,
then keys, then values in key order, reading either layout through
`MapTerm`. So `%Pt{x: 1, y: 2} == Map.put(%{x: 1, y: 2}, :__struct__, Pt)`,
each finds the other as a map key, a pin of one matches the other, and two
structs of one size and key set differ first by the module under
`__struct__`, the least of their keys. A struct's fields are compared in key
order whatever order it declares them in. Two structs of one schema share
size, keys and module, so only their fields are read.

A map prints as `%Name{...}` exactly when it holds what the struct it names
declares. A value in the struct layout always does. A map in the entries
layout does when `Heap::entries_spelling_a_struct` answers: its `__struct__`
names a registered schema and its keys are that schema's fields and nothing
else. Its fields print in declaration order. A `Range` prints as its literal
in either layout (`1..3`, `1..9//2`): `named_struct` is the one printer of a
named struct and writes a range that way. The schema is registered for each module
the program's types name, each module whose atom a body writes, and, where
the program makes an atom from text (`String.to_atom`), every module a value
can name, so a map given its module while the program runs prints as its
struct too. Any other map naming a module
prints as a map, `__struct__` among its keys: `Map.delete(p, :y)` is
`%{__struct__: Pt, x: 1}`.

Writes keep the struct layout while the key set stays the schema's.
`Map.put` of a field copies the object with that field replaced. A key outside
the schema, or a deletion, changes the key set, so the answer is published in
the entries layout with `__struct__` an ordinary key, exactly the map Elixir
makes (`Map.delete(p, :x)` is `%{__struct__: Pt, y: 2}`).

`%{m | k: v}` is one copy and one store per entry
(`runtime/src/heap/map_update.rs`). `Heap::map_update_copy` answers the map
the update stores into, and `Heap::map_update_store` replaces one value in it
and answers the map the next store takes; the last store's answer is the
result, and nothing freezes. `Prim::MapUpdateCopy` and `Prim::MapUpdateStore`
are those two in the IR, so the stores of one update form a chain and nothing
else holds the map until the last has answered. The runtime entries are
`fz_map_update_copy` and `fz_map_update_store`, which takes the key and the
value as stored words and kinds.

- A flat base is copied whole by `Heap::write_flat_map`, published header
  included. A store finds its key with the put's search (`Heap::flat_slot`),
  publishes the value and stores its word and kind nibble in the slot
  (`store_value`), so the copy stays in key order. Neither the key nor the
  value is decoded.
- A struct base is copied by `Heap::copy_struct`. A store of a field writes
  the copy's slot, so updating a struct keeps it one. `__struct__` lives in no
  slot: a store of the struct's own module changes nothing, and a store of any
  other module makes a map of the copy's entries that holds the new module as
  an ordinary key, and the later stores go into that map.
- A trie base is answered as it is, and each store is a `trie_put`.
- A store naming a key the base lacks answers `0`, and every later store
  passes `0` on. The entry returns it as the null ref, the same miss sentinel
  a map pattern's lookup answers; compiled code tests the last store's answer
  (`Prim::IsMapMiss`) and raises `KeyError`.

A store writes a map that is published from its first word, which is sound
because no collection runs between the copy and the last store: compiled code
makes every value before it asks for the copy and asks for nothing else until
the last store, and the interpreter reads and publishes every value before
the copy (`interp_map_update`). A collection promotes the young objects it
keeps, and a store into a promoted object is refused in a debug build
(`Heap::assert_written_object_is_young`).

Where the types say which struct the base is (`Types::sole_struct`) and every
key is a literal atom naming one of its fields, the update needs no
destination when the base is in the struct's own layout. It is
`BackendStep::StructUpdate { base, module, arity, stores, rewrite }`, which
cannot miss. It picks the object to store into, then `CodegenFn::store_field`
stores each replaced slot in place, the same stores a construction uses. The
object is the base itself when `rewrite` is `Rewrite` and the base's header
says it is not shared (see "Shared Lists, Structs And Binaries"); the update is then the
stores alone. Otherwise `fz_struct_copy` copies the base. For example,
`%{p | y: 5}` with `p` a `Point` of fields `x` and `y` is one store at slot 1
when nothing else holds `p`, and one copy and that store when something may.
Native code makes the choice inline; the interpreter calls
`fz_struct_reuse_or_copy`. The step asks the layout question a slot read asks.
A base in the entries layout takes the update's copy, each store's key
stored with its value.

Published language values are finite immutable DAGs. Low-level struct and closure
writes are unsafe construction operations whose caller must own the unpublished
object exclusively and supply published values with no path back. Map destinations
accept finite terms without back-edges and publish their fields when frozen.
Proper lists admit only a list tail or `[]`; collector tests may deliberately
construct cycles, but never publish them to term comparison. The comparator
allocates no visited set, temporary Process, or schema copies.
Checked float construction and ref decoding reject
nonfinite payloads before publication. Unfinished maps, internal absence
(`NULL`), forged nonfinite float payloads, and unregistered atoms also have no
language comparison semantics and are rejected at comparator entry.

## Shared Lists, Structs And Binaries

A list cell or a struct may be rewritten in place only when two answers agree.
The compiler's answer is a `RewritePermission` on the construction:
`can_rewrite` (src/compiler2/jobs/body.rs) grants `Rewrite` when nothing the
construction stores holds the source, and nothing that can run after it uses
the source. A map update's key check does not count: it reads the base only
on the miss arm, where the update wrote nothing, and its verdict `ok` is an
atom. The runtime's answer is a shared mark on the object: set, it means
something outside the body may hold the object, which is then never written
again.

The list link's **alias bit** protects a closed shared spine: a marked cell has
a marked tail. `ListCons::share_spine` stops at the first marked cell, so repeated
publication visits only newly protected cells plus one check per Share edge.
Shared cells cannot relink, and GC relocates the same logical tail without
changing this invariant. A gift copy marks every cell it writes (`link_list_tail`),
so a cell in a message is never rewritten in place. A collection marks nothing:
it copies the alias bit with the cell.

### Writes into kept objects

A minor collection does not trace through old blocks, so no old object may come
to point at a young one unrecorded. The shared mark means one thing, that a second
holder may exist; it is set by a send, a gift, a capture, a `Share` operand, a struct
field write and the compiler's holding a quoted-source root, and never by a
collection. A write in place into a list cell, a struct or a body frame
requires the target to be unshared and young; an old target is copied, and the
write goes to the copy. The age table (`heap/arena.rs`) is the authority for
"young": one byte per 32-byte granule, bit 0 set under a young block. Both
read the same byte from the biased table address the heap holds
(`Heap::age_bias`, one load): the runtime through `Heap::is_young`
(`Reservation::young_at`), compiled code through `INLINE_ALLOC_LAYOUT.age_bias`
and `CodegenFn::emit_is_young`. Either way the test is a shift, a byte load and
a bit test.
At a rewrite the shared test comes first (it also covers literal structs, which are
shared from birth), then the age test; a body frame tests its literal bit first,
since a literal frame lies outside the table. The in-place arm gains only the age
test. Each copy forced by an old target counts in `Heap::old_targets_copied`, on the
cold path only (see [runtime-telemetry](runtime-telemetry.md)).

The writers are `emit_list_reuse` and `Heap::reuse_or_alloc_list_cons_raw_kind` for
list cells, `CodegenFn::rewrite_unshared_struct` and `fz_struct_reuse_or_copy` for
structs, and `frame_young_or_copy` with `fz_frame_for_write` for frames.
`fz_tuple_put` always copies, and compiled code reaches the same copy through `fz_struct_copy`. A binary holds bytes and no pointers, so a write into
one cannot make an old object point at a young one.

The one exception is a destination fill, which cannot be copied because its
predecessor cell would still name the old object. The collector records open
destinations instead (`Heap::open_holes`; see Open Fields), and a fill is not a
rewrite.

`ListRetention { source, permission }` belongs to the exact list construction.
Identical raw head, kind, and tail retain the source even when shared or when
permission is `RetainOnly`. Changed contents require both `Rewrite` permission
and a clear alias bit; otherwise construction allocates. Physical source pointers
are traced roots, not independent semantic owners. Calls and structural tuple
fields mark actual `Share` operands before splitting ownership; `Transfer`
operands and one-shot continuation captures do not blanket-publish cells.

A cell built with its tail open (the result of an `Into` body) has no tail to
compare, so it is never an identity retention: `Enum.filter` keeping every
element allocates one cell per element. A private source cell can still be
relinked under `Rewrite` permission.

Materialized language containers publish their list fields at construction:
list-valued heads, tuple/named-struct fields, closure captures, and map keys/values.
Map allocation, put, and freeze share `write_ordered_map_entries`. A deep copy
copies each struct, map node and closure whole and then publishes each value it
stores in the copy (`copy_then_fix` in `heap/deep_copy.rs`). `Heap::write_field`
stores by field index through `store_struct_field`, which shares a list, struct or
binary the struct now holds, so every field write publishes what it stores, the
quoted-source builder's and the interpreter's included. No structural runtime scan
is added.

Cross-process send copies into storage the receiver will own: the sender
copies into a gift window on its own heap (`sched::gift_copy`), and the receiver
holds the segment in its mailbox until a receive takes the message, and
grafts it then. Every list cell and struct the copy
writes is shared from birth, so a message's cells are never
rewritten in place; copied container fields protect
receiver-side sharing the same way. A copy keeps no record of what it has copied,
as a send in BEAM does not, so a subterm reached twice arrives as two copies
and nothing in a gift is aliased within it. The sender's own cells are not marked merely
because a copy was sent. Self-send copies the message into a gift on the sender's own
heap, as a send to another process does, and the segment waits in the sender's
mailbox (`sched::self_send`), so the mailbox holds no reference to anything the
sender holds. The alias bit remains one-way within a heap.

A struct's shared mark is bit 4 of its header word
(`STRUCT_HEADER_SHARED_MASK`) and its named bit is bit 5
(`STRUCT_HEADER_NAMED_MASK`). The schema id sits in the high 24 bits
(`STRUCT_HEADER_SCHEMA_SHIFT`) and the low nibble is the forwarding marker, so
neither a schema read nor the collector notices the mark. `Heap::share` is the
one setter for both kinds: a list marks its spine, a struct its header. Native
code writes the same share where it stands (`CodegenFn::share`), shaped by
what the compiler knows of the value: nothing for a type whose values are
numbers or atoms, a test and a store of the mark for a struct, tuple or
binary, a test of a list's first cell before the runtime walks its spine
(`fz_share_list_spine`), and, when the type admits a mix, a branch on the
reference's kind that tests only the marked kinds the type admits
(`share_class` decides, as `ShareClass::Among`). A kind is admitted when the
type's intersection with that kind's top type is not empty: a struct kind
holds tuples and named structs, so a map type admits it; a binary kind marks
`BITSTRING` and `BINVIEW` alike; a list kind is any list. A value typed as a
map therefore costs one test, for a struct, because a flat or trie map's header
carries no mark (bit 4 is the low bit of its entry count, so it is never
written), while a named struct reached through the same lane is marked. A type
of unknown kind admits all three and tests them in that order (struct, binary,
list); a type that admits none is markless. An object already marked is only read,
since it may be read-only program data. A share is reached wherever a struct
can gain a second holder:

- a call argument or tuple field passed `Share` (`Prim::Share` natively,
  `publish_backend_capture` in the interpreter). The body lowering marks a
  call argument the caller keeps or another argument overlaps; the backend job
  then hands it over unmarked when every local callee it can reach only reads
  that parameter (see "A call argument whose callee only reads it" below), so
  `BackendCallArg.ownership` is what every path reads;
- a closure capture (`store_closure_capture_value`). The mid-flight
  continuation a reduction yield builds is not one: it takes the frame's values
  over rather than adding a holder, so it stores them unmarked
  (`store_closure_capture_taken`);
- a store into a container: a struct or tuple field, a list head, a map key
  or value (`publish_contained_parts`; natively `CodegenFn::stored_form`,
  shaped by the stored value's type as a call argument's share is, and the
  list cell a cons places);
- a gift copy (`struct_copy_header` in `heap/deep_copy.rs`).

A struct literal native code places in read-only program data
(`define_static_struct_literal`) carries the mark from birth, so it is only
ever read. Marking the struct alone is enough: everything it holds was marked
when it was stored. A collection never sets the mark, so an unshared struct may
be old; an update copies it (see "Writes into kept objects"). A struct update that stores into its
base is a hit at its reuse site and one that copies is a miss, reported by
`fz.runtime.reuse_site` (see [runtime-telemetry](runtime-telemetry.md#fzruntimereuse_site)).
Native code bumps the hit inline, at the site's own counter.

A binary's shared mark is `BINARY_SHARED_MASK`, the list link's alias bit,
in word 0 of both forms: a small bitstring's header and a view's header, whose
length then reads through `BITSTRING_HEADER_LEN_MASK`. A view's `BinRef` word
(`BinView::binref_word`, offset 16) carries no mark, so the collector and a deep
copy rewrite it freely. The mark is set once and never
cleared (`share_bitstring`, `BinView::share`), and `Heap::share` and
`publish_contained_parts` reach a binary at the same publish points as a
struct, and native code marks it in place as it does a struct. A view is born by
its `StubSite`: a filled or grown buffer and an in-place append are born
clear; a window of a buffer, a message copy and a static literal are born
shared (`StubSite::born_shared`). A small bitstring is born clear, a message
copy of one included, since the copy is the receiver's own; a literal image is
born shared. `fz_bs_slice_ref` returning its whole source marks it, as
the source then has two names. A reduction yield in native code marks nothing:
its continuation takes the yielding function's arguments over, and the
interpreter keeps its frame across the yield, so every path counts the same.
The process counts each binary it marks in `binaries_shared`, reported on
`process_exited`; native code adds to it inline at
`PROCESS_BINARIES_SHARED_OFFSET`.

### A call argument whose callee only reads it

A mark protects a value from the in-place update or cell reuse another holder
would otherwise suffer; a callee that only reads a parameter never keeps it, so
the mark on its argument protects nothing. `ExecutableEffects(E)` carries a
`ParamSet` of borrowed parameters beside its effects (`jobs/borrows.rs`;
the set has a place for every parameter a function can take): parameter `i` is
borrowed when every use in `E`'s specialized body is a dispatch or guard input,
an extern argument, or an argument to a callee position that is itself
borrowed. Returned, delivered, stored, captured, an update base or retention
source, bound in part by a case pattern, passed to a closure call, or a head
pattern that binds a part of it all keep it, and anything unproven is not
borrowed. The uses in an entry that never returns are not walked: control leaves
such an entry for no continuation, so no later holder sees a second name for the
parameter. The only way back to a holder is a handler, and what reaches it is
marked: whatever the entry stores of the parameter is marked where the second
holder is made, and the runtime's `raise` (`failure.rs`) marks the raised value
and its reason as it delivers them, which covers a parameter linked as the tail
of a thrown list. `diverging_entries` finds them as a least fixpoint over the entries: one
ending in `Unreachable`, an `if` or `try` whose branches all diverge, a dispatch
whose every successor diverges (a dispatch with no arm and a raising last resort
among them), and a call whose call edge never returns (`CallEdge::never_returns`).
A branch that returns keeps its uses. A function head escapes only the parameters
it destructures: `def f({a, _}, m)` and `def f([h | t], m)` keep their first
parameter and leave `m` judged by its uses. A parameter a head only tests (a
literal, a guard, `_`) or binds whole (`def f(m)`) is judged by its uses, a
whole binding being that parameter under another name. The head's
`LoweredClause.arguments` say which: each names a plan subject, and
`LoweredBody::dispatch_subject_origin` resolves it to the parameter it derives
from and the projection path from it; an empty path with a semantic role is a
whole binding, anything else escapes the parameter. A
parameter handed on in `Transfer` mode, as its last use usually is, counts by
the callee position it reaches like any other argument. A parameter handed to a member of its own recursive group is not
borrowed, and positions past 63 never are. The answer belongs to the
executable, not the function: `Kernel.map_size/1` keyed by `map` keeps only the
clause that calls an extern, and keyed by `any` also keeps the clause that
stores its argument in a `BadMapError`, which never returns, so both borrow it.

`produce_backend_executable_product` reads the mask of every local callee a
`Share` argument reaches, and `lower_call_args` writes `Transfer` into
`BackendCallArg.ownership` when every such callee borrows that position. A call
whose callee is not a local executable, and every closure call, keeps its mark.

## Open Fields

A builder that returns `[h | f(t)]` places the cell and leaves one field open;
a later fill closes it. The open field is named by a `FieldDestination`
(`runtime/src/heap/destination.rs`), a word of kind `ValueKind::DESTINATION`
(0xB): the cell's address in bits 0..47 (`FieldDestination::ADDRESS_MASK`) and a
selector in bits 48..63 saying which field of which cell. A destination is never a
ref word, so its selector has its own shift, independent of the ref word's layout;
every heap address lies below 2^48, which the arena asserts. `Layout` is the decoded selector:
`ListTail` (0, the link word), `StructField(ordinal)` (1 and up, the value
field with that ordinal) and `MapValue(slot)` (the top `MAP_SLOT_LIMIT` = 32
values, one slot of a published map node). `FieldDestination::STRUCT_FIELD_LIMIT`
is what the selector bits leave (65503 on every processor: 2^16 selectors less the
list tail and the 32 map slots); `fits(layout)`
says whether a field can be named, and `new` refuses one that cannot.

An open list tail is `ListLink::hole`, the terminator flag with address 0. An open
struct field or map value holds `OPEN_FIELD`: word 0 under the kind `STRUCT` (a
map entry's value nibble, the key nibble stays). That is a null reference, which
no filled field holds: a struct is never at address 0, and a filled int 0 or
atom 0 is told apart by its kind. `AnyValueRef::from_heap_object` refuses a null
address of a heap kind other than `LIST`, so `AnyValue::decode_parts` panics
(`heap value ref: NullAddress`) on the placeholder, and compare, hash, inspect, deep copy
and closure and map slot reads refuse an open field loudly; the send measure
refuses a list whose tail is a hole. The collector forwards a null address of a
heap kind as it is, so tracing an open field takes no branch of its own.
`DESTINATION` is the one kind that names a slot and never a value: it has no
`AnyValue` form and is not a value kind of a ref word. The 4-bit kind field has
sixteen values and fifteen kinds; `TAG_UNASSIGNED` (0xC) is the other one. Every
nibble reads as a `ValueKind` (`ValueKind::new` accepts any value of the field,
so a kind read needs no validity test and every ref-word decode stays free of
one), and the decodes (`AnyValue::from_ref`, `AnyValue::decode_parts`,
`AnyValueRef::storage_raw`) refuse a destination or the unassigned tag through
the one cold `refuse_kind_without_value`. A map value is opened only after
the map is published, because publish, sort and trie conversion move slots and
decode entries.

`Heap::alloc_open_list_cell`, `open_struct_field` and `open_map_value` open a
field; `fill_destination` closes it by storing the field's word and kind (a list
link keeps its shared mark). The fill is not a write barrier and keeps no other
record: a collection runs only at a yield or park, never between the stores. The
collector keeps the record instead. `Heap::open_holes` lists the destinations
whose field was still open when the last collection met them. A minor collection
reads each listed field as a root before anything else (it may hold a young value
by now), writes still-open ones down again, and rebuilds the list from the
destinations it meets; a major collection ignores the list and rebuilds it.
`Tracer::forward_slot` forwards a `DESTINATION` slot through
`forward_destination`, which forwards the named cell, rebases the address and
writes the field down if the copy's field is open. Every walk over kinded slots
reaches it through `forward_slot`, including the handler stack's records
(`HandlerStack::for_each_capture` hands each capture's word and kind to
`RootForwarder::forward_slot`). A destination whose holder is
dead still keeps its listed field's value until the next major collection.

`Heap::reuse_or_alloc_open_list_cell` opens a cell that a list match holds: an
unshared source cell is rewritten to hold the head with its tail open, a shared
one is left alone and a new open cell is placed. Filling the tail of a shared
cell shares the spine the fill links (`ListCons::share_spine`): a shared cell
holds only shared cells after it, which is what lets `share_spine` stop at the
first shared cell. Generated code does the same at a fill: it tests the cell's
shared bit and, only when set, calls `fz_share_list_spine` on the tail.

Generated code opens a tuple or struct with one allocation whose open field is
`OPEN_FIELD`, and a closure's capture slot holds a destination under kind
`DESTINATION` (`fz_closure_set_capture_destination`), so a frame, a yield stub's
captures and a park record keep the destination's kind and the collector rebases
it.

## GC: Roots, Edges, And Lifetime

The process heap is a moving, generational Cheney collector
(`runtime/src/heap/gc/`). The copy keeps no per-object counter: once the scan
finishes, `copied_bytes` is the fill of to-space (the fresh tip plus the blocks the
copy parked, `Heap::young_bytes`). To-space has two regions, each taking its
first block when its first copy is made. A list cell is copied into the cell
region (`gc/cells.rs`) together with every young, not yet copied cell its tail
chain leads to (`Tracer::copy_spine`), so a list lands in list order and every
copied cell's tail is final; the scan reads the region by address and forwards
only heads (`Tracer::scan_cells`). The spine stops at `[]`, an old cell, a cell
already copied (it links to the copy) or an open hole. Any other object goes to
the object to-space. One with an edge to forward (a closure, or a struct or map
node holding a value a collection may move) is listed on the worklist for the
scan; a struct or map node holding only immediates is finished at the copy
(`Tracer::has_movable_edge`), so `scanned_objects` is `copied_cells` plus the
worklist's length. The two regions' first blocks split one guess of what the
collection copies: a major's is `live_baseline` with `old_cell_bytes` of cells,
a minor's is `last_minor_copied_bytes` with `last_minor_cell_bytes` of cells.
The guess is capped at the table's last entry before the split, so the two
first blocks together are no larger than one; the cell region takes the cells'
share and the object to-space the rest. A minor collection first resumes in the
room left in the last block each region ended in (`Heap::take_resumable`): the
blocks a collection ends in with room left are kept last in `old_blocks`, the
object region's before the cell region's (`Heap::resumable`), and the minor
takes them off the end, copies above their tops, and joins each room back to
its block when it retires to-space. Its first new block is then the guess less
the room. A major copies out of every old block, so it resumes in none. A leaf (a bitstring, BinRef or resource) is finished as it is
copied, and so is a view, whose one edge, its BinRef, is forwarded then, and a
struct or map node holding only immediates (`Tracer::finish_copy`). `copied_objects` adds those to the worklist length, each counted as it was made. Blocks have an age: the tip and the blocks allocation
has parked since the last collection, and the blocks a graft brought, are young;
blocks a collection filled with survivors are old. A minor collection copies the
reachable objects of the young blocks into fresh blocks, which become old, and
leaves old objects where they are; a major collection copies every reachable
object (`Heap::next_generation` chooses). Nothing old points at anything young
except an *open field*: data is immutable, and a list cell in an old block is
copied rather than rewritten (see "Writes into kept objects"), but a cell whose field was left open
(see Open Fields) is closed in place wherever it lives. An
`AnyValueRef` can point into it, so a bare ref is a *temporary*: it must not
`AnyValueRef` can point into it, so a bare ref is a *temporary*: it must not
survive an allocation, a yield, a GC, or any runtime call that may allocate or
yield, unless it has been stored in a traced root.

GC copies each reachable object as a whole unit, then follows only the payload
slots whose object-local kind byte says `is_heap()`
(`Tracer::scan_cells` for list heads; `Tracer::trace` for struct fields, map
keys, values and child nodes, and closure captures, which it reads through
`heap/edges.rs`'s `for_each_edge`, as the send measurement and the deep copy
do; a continuation frame through `continuation_for_each_edge`; a view's
`BinRef` is forwarded as the view is copied, `Tracer::finish_copy`; a resource stub holds
no heap edge):

```text
copy:   every reachable object moves as a unit
follow: only heap-shaped payload words become child roots
```

Heap-object refs (`Map, List, Struct, Closure, Bitstring, BinView, BinRef, Resource`)
are followed as edges. A scalar payload can *look* like an address, but the kind byte is the
authority, so scalars are never chased. An int, float or reference is a word
and a kind and has no ref, so no root or edge holds one as a ref. An atom or
pid ref has no payload to copy: GC and deep copy leave it as it is, like
`null`, and a measuring pass charges it nothing. Generated code packs and
reads a pid ref inline (`immediate_ref_word`, `address_value`). A reference
crosses an extern as its word: a `ref` result is answered as the word with the
constant reference kind in its destination's lane, and a `ref` parameter is the
word of the binding's stored pair. Compiled code places no opaque box, and
the interpreter's `AnyValue::Opaque` of a reference stays a word and a kind.

Off-heap binaries and resources have their own atomic reference counts. A
16-byte `BinRef` owns one edge to a `SharedBin`, and a binary view names its
heap's `BinRef` without owning an edge; a resource stub owns one edge to a
`Resource`. Both off-heap objects are 16-ALIGNED, the same invariant the process
heap keeps, and for the same reason: a stub or view holds the address in word 0,
and word 0 is where Cheney writes a forwarding marker — a pointer with a set low
nibble. At 8-byte alignment half of those addresses have a set nibble and a live
object would read as forwarded, so the sweep would write into the object it is
releasing. Alignment is what keeps a live pointer and a marker
distinguishable by construction.

The marker is the only use of the low nibble. Each kind names one marker word —
word 1 of a list cons, word 0 of every other kind — whose live value has a clear
low nibble, so "low nibble set" is the whole forwarding test: one read, no
confirming word (`runtime/src/heap/gc/forwarding.rs`). Copying a view into another heap makes that heap its own `BinRef`, which retains
one edge. Cheney copies a live view and traces its `BinRef`, copied and forwarded
once; moving a `BinRef` during GC preserves its edge; sweeping an unreachable `BinRef` or resource stub
or dropping its heap releases it. An immediate last release of a `SharedBin`
invokes the allocation's destructor and reclaims its storage. A `Resource`
holds its destructor as the value-ref word of a literal (capture-free) closure,
which lives outside every heap; deferred resource release reclaims the wrapper
and returns `(destructor, payload)` for later destructor dispatch. The 16-byte
resource stub is `shared_ptr` and `off_heap_next` alone. A deep copy of a stub
retains the shared `Resource` and copies no closure. Static binaries keep a
permanent anchor and use a no-op destructor.

Lifetime tests observe these exact allocations. A retained handle keeps the
pointer valid while checking which heap-owned edges remain. Separate scoped
destructor observations prove actual final release, including GC, cross-heap
sharing and cross-thread release. A retained witness alone does not prove
destruction, and allocations made by another test do not enter either proof.

## Persistent Roots

Anything that outlives a scheduler or GC boundary is held as `AnyValueRef`,
because the ref is self-describing — a scalar ref has no children, a heap ref is
scanned by object layout, and sentinels have no children. The process mailbox is
a `Mailbox` (`runtime/src/mailbox.rs`), which is no root: every message waits in its
gift segment outside the heap; a parked receive
(`runtime/src/park.rs`) keeps its pinned inputs, per-outcome matcher outputs,
and semantic/physical arguments as `Vec<AnyValueRef>`. Map construction carries its unpublished
heap destination through the same value representation.

## Policy: one value model, copy on cross-process send

There is exactly one dynamic value model: a value is its word and its kind.
Heap objects store the pair in their layout, and a value that crosses a runtime
entry outside a container travels as a `Stored`. That single model is why a
value built on one execution path reads correctly on another.

`send` hands the message to `fz_send(pid, word, kind)`, which returns nothing;
`Kernel.send/2` answers the message itself. The runtime
(`src/exec/runtime.rs send_via`) never shares heap pointers across processes:
the sender copies what the receiver will keep into a gift window on its own heap
and queues the segment on the receiver's `in_queue`; the receiver moves a message
and its segment into its mailbox at its next dispatch and grafts the segment when
a receive takes the message (see [scheduler](scheduler-zero-arg-closures.md)):

```text
self-send:                copy the message into a gift; it waits in the sender's own mailbox
cross-process, parked:    run the receiver's matcher on the sender's word and kind;
                          on a hit, gift the clause's roots (nothing when the clause
                          reads none) and wake the receiver; on a miss, gift the
                          whole message, which joins the receiver's mailbox when
                          it drains its in-queue
cross-process, not waiting: gift the whole message; it joins the receiver's
                          mailbox when it drains its in-queue
```

There is no scalar side path inside send: a number, atom, pid or the empty list
is its own copy, measures zero, and crosses as its word and kind.
