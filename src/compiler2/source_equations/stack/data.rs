use std::collections::{BTreeMap, BTreeSet};

use fz_types::{MapLiteralKey, Ty, Types};

use super::LabelId;
use crate::telemetry::{Telemetry, TelemetryExt as _};

/// The equations a data solve hands the kernel to solve together: the type
/// table their ground types live in, the live node ids and the node table
/// they index.
const DATA_EQUATIONS_SOLVING: &[&str] = &["fz", "compiler2", "stack_data", "solving"];

#[derive(Clone, Copy, Debug)]
pub enum DataLabel {
    /// The kernel type available for a concrete value. A binary literal,
    /// for example, has this kind's type without inhabiting every binary.
    Ground(Ty),
    /// A symbolic label declared to admit the whole underlying type.
    WholeKind(Ty),
    Empty,
    EmptyMap,
    Cons,
    Tuple,
    /// A library operation the solver follows, over its one operand.
    Primitive(Primitive),
    /// A map literal: its operands alternate keys and values.
    Map,
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum SiteOperand {
    Label(LabelId),
    /// A nested constructor reached by this same witness.
    Local(LabelId),
    /// An earlier field of this row read from the same source value.
    SameValue(usize),
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct SiteRecord {
    pub witness: usize,
    pub label: LabelId,
    pub operands: Vec<SiteOperand>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DataError {
    MissingLabel(LabelId),
    MissingSite(LabelId),
    ConflictingSite(LabelId),
    Unsupported(LabelId),
    /// An operation at `site` met an operand alternative of a shape it does
    /// not read, such as a list operation meeting a tuple.
    UnexpectedLeaf {
        site: LabelId,
        leaf: &'static str,
    },
}

impl DataError {
    /// The label the decline is about.
    pub fn label(&self) -> LabelId {
        match *self {
            DataError::MissingLabel(label)
            | DataError::MissingSite(label)
            | DataError::ConflictingSite(label)
            | DataError::Unsupported(label)
            | DataError::UnexpectedLeaf { site: label, .. } => label,
        }
    }
}

/// Each label's answer: its type, or why an optional label has none.
pub type LabelAnswers = BTreeMap<LabelId, Result<Ty, DataError>>;

/// Optional scalar labels may lack a representable type. Those labels are
/// answered with the decline that omits them, and the mandatory and
/// surviving equations are solved together.
pub fn materialize_with_optional(
    tel: &impl Telemetry,
    types: &mut Types,
    labels: &[DataLabel],
    records: &[SiteRecord],
    required: &[LabelId],
    optional: &[LabelId],
) -> Result<LabelAnswers, DataError> {
    let reached = ReachedSites::new(records)?;
    let equations = DataEquations::new(labels, &reached);
    equations.solve(tel, types, required, optional)
}

#[derive(Default)]
struct ReachedSites<'a> {
    global: BTreeMap<LabelId, Vec<&'a SiteRecord>>,
    local: BTreeMap<(usize, LabelId), &'a SiteRecord>,
}

impl<'a> ReachedSites<'a> {
    fn new(records: &'a [SiteRecord]) -> Result<Self, DataError> {
        let mut reached = Self::default();
        for record in records {
            let key = (record.witness, record.label);
            if let Some(previous) = reached.local.insert(key, record) {
                if previous != record {
                    return Err(DataError::ConflictingSite(record.label));
                }
                continue;
            }
            reached.global.entry(record.label).or_default().push(record);
        }
        Ok(reached)
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct NodeId(usize);

impl NodeId {
    /// The node's place in the node table.
    pub(crate) fn index(self) -> usize {
        self.0
    }
}

/// The library calls the solver follows as operations on their argument.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(crate) enum Primitive {
    Reverse,
    FromList,
    /// `elem(tuple, k)`, and a pattern's read of a tuple's field `k`.
    Field(usize),
}

impl Primitive {
    /// The kind of value the operation returns, when the solver knows it
    /// without its operand: `:maps.from_list` returns a map.
    pub(crate) fn image_kind(self, types: &mut Types) -> Option<Ty> {
        match self {
            Primitive::Reverse | Primitive::Field(_) => None,
            Primitive::FromList => Some(types.map_top()),
        }
    }
}

pub(crate) enum Node {
    Declined(DataError),
    Ground(Ty),
    WholeKind(Ty),
    Empty,
    EmptyMap,
    Alternatives(Vec<NodeId>),
    Cons(NodeId, NodeId),
    Tuple {
        fields: Vec<NodeId>,
        equal_fields: Vec<(usize, usize)>,
    },
    Primitive(Primitive, NodeId, LabelId),
    /// A map literal's entries: each key resolved to a field or a key type
    /// when the site is read, each value an equation.
    MapLiteral(Vec<(MapLiteralKey, NodeId)>),
    /// The maps `:maps.from_list` builds from a list of these `{key, value}`
    /// pairs, each key known by its type; `empty` when the list may be empty.
    PairsMap {
        pairs: BTreeSet<(Ty, NodeId)>,
        empty: bool,
    },
    /// A list of any length whose every element is one of `items`; `empty`
    /// when it may have none.
    HomogeneousList {
        items: BTreeSet<NodeId>,
        empty: bool,
    },
}

impl Node {
    pub(crate) fn shape(&self) -> &'static str {
        match self {
            Node::Declined(_) => "declined",
            Node::Ground(_) => "ground",
            Node::WholeKind(_) => "whole_kind",
            Node::Empty => "empty",
            Node::EmptyMap => "empty_map",
            Node::Alternatives(_) => "alternatives",
            Node::Cons(..) => "cons",
            Node::Tuple { .. } => "tuple",
            Node::Primitive(Primitive::Reverse, ..) => "reverse",
            Node::Primitive(Primitive::FromList, ..) => "from_list",
            Node::Primitive(Primitive::Field(_), ..) => "field",
            Node::MapLiteral(_) => "map_literal",
            Node::PairsMap { .. } => "pairs_map",
            Node::HomogeneousList { .. } => "homogeneous_list",
        }
    }

    fn emit(&self, types: &mut Types, get: impl Fn(NodeId) -> Ty) -> Ty {
        match self {
            Node::Ground(value) | Node::WholeKind(value) => *value,
            Node::Empty => types.empty_list(),
            Node::EmptyMap => empty_map(types),
            Node::Alternatives(alternatives) => union(types, alternatives.iter().copied().map(&get)),
            Node::Cons(head, tail) => types.cons_cell(get(*head), get(*tail)),
            Node::Tuple { fields, equal_fields } => {
                let fields = fields.iter().copied().map(get).collect::<Vec<_>>();
                types.tuple_with_equal_fields(&fields, equal_fields)
            }
            Node::HomogeneousList { items, empty } => {
                let item = union(types, items.iter().copied().map(get));
                if *empty {
                    types.list(item)
                } else {
                    types.non_empty_list(item)
                }
            }
            Node::MapLiteral(entries) => {
                let entries = entries
                    .iter()
                    .map(|(key, value)| (key.clone(), get(*value)))
                    .collect::<Vec<_>>();
                types.map_literal_of_keys(&entries)
            }
            Node::PairsMap { pairs, empty } => {
                let entries = pairs
                    .iter()
                    .flat_map(|(key, value)| {
                        types
                            .map_entries_of_key_type(key, get(*value))
                            .expect("a pair's key was checked to be a kind of key")
                    })
                    .collect::<Vec<_>>();
                let map = types.map_of_entries(&entries);
                if *empty {
                    map
                } else {
                    let empty = empty_map(types);
                    types.difference(map, empty)
                }
            }
            Node::Primitive(..) | Node::Declined(_) => {
                unreachable!("only supported data equations are live")
            }
        }
    }
}

fn union(types: &mut Types, values: impl Iterator<Item = Ty>) -> Ty {
    values.fold(types.none(), |left, right| types.union(left, right))
}

fn empty_map(types: &mut Types) -> Ty {
    types.map_literal_of_keys(&[])
}

struct DataEquations<'a> {
    labels: &'a [DataLabel],
    reached: &'a ReachedSites<'a>,
    allocated: BTreeMap<(LabelId, Option<usize>), NodeId>,
    nodes: Vec<Node>,
    open_local: BTreeSet<NodeId>,
    /// The node written for a row of these fields.
    rows: BTreeMap<RowKey, NodeId>,
    /// The node written for a choice between these members.
    choices: BTreeMap<BTreeSet<NodeId>, NodeId>,
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Constructor {
    Cell,
    Tuple,
}

/// What makes two rows the same row: the constructor and the node in each
/// position.
type RowKey = (Constructor, Vec<NodeId>);

/// The key of a node that is a row: a list cell, or a tuple whose fields are
/// free of each other.
fn row_key(node: &Node) -> Option<RowKey> {
    match node {
        Node::Cons(head, tail) => Some((Constructor::Cell, vec![*head, *tail])),
        Node::Tuple { fields, equal_fields } if equal_fields.is_empty() => Some((Constructor::Tuple, fields.clone())),
        _ => None,
    }
}

/// The rows of one choice, each position holding the nodes it may be. No two
/// rows are equal, and no two differ in a single position.
#[derive(Default)]
struct Rows(Vec<(Constructor, Vec<BTreeSet<NodeId>>)>);

impl Rows {
    /// Adds a row without changing what the rows say together. A row equal to
    /// one already here is that row. A row that differs from one in a single
    /// position joins it, the position holding both: `{:a, :x} | {:a, :y}` is
    /// `{:a, :x | :y}`. Rows that differ in two positions stay apart.
    fn add(&mut self, (constructor, fields): RowKey) {
        let mut fields: Vec<_> = fields.into_iter().map(|field| BTreeSet::from([field])).collect();
        while let Some(joined) = self
            .0
            .iter()
            .position(|(other, others)| *other == constructor && joins(constructor, others, &fields))
        {
            let (_, others) = self.0.remove(joined);
            for (position, other) in fields.iter_mut().zip(others) {
                position.extend(other);
            }
        }
        self.0.push((constructor, fields));
    }
}

/// Whether two rows of one constructor differ in at most one position. A
/// list cell joins another only at its head: the kernel reads a list as
/// empty or a cell, tail by tail.
fn joins(constructor: Constructor, left: &[BTreeSet<NodeId>], right: &[BTreeSet<NodeId>]) -> bool {
    left.len() == right.len()
        && left.iter().zip(right).filter(|(left, right)| left != right).count() <= 1
        && (constructor == Constructor::Tuple || left[1] == right[1])
}

impl<'a> DataEquations<'a> {
    fn new(labels: &'a [DataLabel], reached: &'a ReachedSites<'a>) -> Self {
        Self {
            labels,
            reached,
            allocated: BTreeMap::new(),
            nodes: Vec::new(),
            open_local: BTreeSet::new(),
            rows: BTreeMap::new(),
            choices: BTreeMap::new(),
        }
    }

    /// The one node for a choice between `members`.
    fn choice(&mut self, members: BTreeSet<NodeId>) -> NodeId {
        if let Some(&only) = members.first()
            && members.len() == 1
        {
            return only;
        }
        if let Some(&written) = self.choices.get(&members) {
            return written;
        }
        let mut rows = Rows::default();
        let mut others = Vec::new();
        for &member in &members {
            match row_key(&self.nodes[member.0]) {
                Some(row) => rows.add(row),
                None => others.push(member),
            }
        }
        let node = self.alternatives_of(others, rows);
        let id = self.push(node);
        self.choices.insert(members, id);
        id
    }

    /// A choice between `members` and `rows`, each row written once.
    fn alternatives_of(&mut self, mut members: Vec<NodeId>, rows: Rows) -> Node {
        for (constructor, fields) in rows.0 {
            let fields = fields.into_iter().map(|position| self.choice(position)).collect();
            members.push(self.row_node(constructor, fields));
        }
        Node::Alternatives(members)
    }

    /// The one node for the row of these fields.
    fn row_node(&mut self, constructor: Constructor, fields: Vec<NodeId>) -> NodeId {
        let row = (constructor, fields);
        if let Some(&written) = self.rows.get(&row) {
            return written;
        }
        let node = match (constructor, row.1.as_slice()) {
            (Constructor::Cell, &[head, tail]) => Node::Cons(head, tail),
            _ => Node::Tuple {
                fields: row.1.clone(),
                equal_fields: Vec::new(),
            },
        };
        let id = self.push(node);
        self.rows.insert(row, id);
        id
    }

    fn push(&mut self, node: Node) -> NodeId {
        let id = NodeId(self.nodes.len());
        self.nodes.push(node);
        id
    }

    fn allocate(&mut self, types: &Types, label: LabelId, witness: Option<usize>) -> Result<NodeId, DataError> {
        let key = (label, witness);
        if let Some(&id) = self.allocated.get(&key) {
            if self.open_local.contains(&id) {
                return Err(DataError::Unsupported(label));
            }
            return match self.nodes[id.0] {
                Node::Declined(error) => Err(error),
                _ => Ok(id),
            };
        }
        let shape = *self.labels.get(label.0).ok_or(DataError::MissingLabel(label))?;
        let definition = match shape {
            DataLabel::Ground(value) if !types.has_open_vars(&value) => Some(Node::Ground(value)),
            DataLabel::WholeKind(value) if !types.has_open_vars(&value) => Some(Node::WholeKind(value)),
            DataLabel::Empty => Some(Node::Empty),
            DataLabel::EmptyMap => Some(Node::EmptyMap),
            DataLabel::Ground(_) | DataLabel::WholeKind(_) => {
                return Err(DataError::Unsupported(label));
            }
            DataLabel::Cons | DataLabel::Tuple | DataLabel::Primitive(_) | DataLabel::Map => None,
        };
        if let Some(definition) = definition {
            let id = self.push(definition);
            self.allocated.insert(key, id);
            return Ok(id);
        }
        let pending = self.push(Node::Alternatives(Vec::new()));
        self.allocated.insert(key, pending);
        let definition = if let Some(witness) = witness {
            self.open_local.insert(pending);
            let result = self
                .reached
                .local
                .get(&(witness, label))
                .ok_or(DataError::MissingSite(label))
                .and_then(|record| self.row(types, shape, record));
            self.open_local.remove(&pending);
            result
        } else {
            self.reached
                .global
                .get(&label)
                .ok_or(DataError::MissingSite(label))
                .and_then(|records| self.site_definition(types, shape, label, records))
        };
        match definition {
            Ok(definition) => {
                if let Some(row) = row_key(&definition) {
                    if let Some(&written) = self.rows.get(&row) {
                        self.allocated.insert(key, written);
                        return Ok(written);
                    }
                    self.rows.insert(row, pending);
                }
                self.nodes[pending.0] = definition;
                Ok(pending)
            }
            Err(error) => {
                self.nodes[pending.0] = Node::Declined(error);
                Err(error)
            }
        }
    }

    fn site_definition(
        &mut self,
        types: &Types,
        shape: DataLabel,
        label: LabelId,
        records: &[&SiteRecord],
    ) -> Result<Node, DataError> {
        if let DataLabel::Primitive(operation) = shape {
            let mut inputs = BTreeSet::new();
            for record in records {
                let [operand] = record.operands.as_slice() else {
                    return Err(DataError::Unsupported(label));
                };
                inputs.insert(self.operand(types, record, *operand)?);
            }
            // The operation's image distributes over the union of its
            // admitted inputs. Nested operands keep their own witness here.
            let input = self.choice(inputs);
            return Ok(Node::Primitive(operation, input, label));
        }
        let mut rows = Rows::default();
        let mut others = Vec::new();
        for record in records {
            let node = self.row(types, shape, record)?;
            match row_key(&node) {
                Some(row) => rows.add(row),
                None => others.push(self.push(node)),
            }
        }
        Ok(self.alternatives_of(others, rows))
    }

    fn operand(&mut self, types: &Types, record: &SiteRecord, operand: SiteOperand) -> Result<NodeId, DataError> {
        match operand {
            SiteOperand::Label(label) => self.allocate(types, label, None),
            SiteOperand::Local(label) => self.allocate(types, label, Some(record.witness)),
            SiteOperand::SameValue(_) => Err(DataError::Unsupported(record.label)),
        }
    }

    fn row(&mut self, types: &Types, shape: DataLabel, record: &SiteRecord) -> Result<Node, DataError> {
        let mut arguments = Vec::with_capacity(record.operands.len());
        let mut equal_fields = Vec::new();
        for (index, &operand) in record.operands.iter().enumerate() {
            let value = if let SiteOperand::SameValue(earlier) = operand {
                let value = arguments
                    .get(earlier)
                    .copied()
                    .ok_or(DataError::Unsupported(record.label))?;
                equal_fields.push((earlier, index));
                value
            } else {
                self.operand(types, record, operand)?
            };
            arguments.push(value);
        }
        Ok(match (shape, arguments.as_slice()) {
            (DataLabel::Cons, &[head, tail]) if equal_fields.is_empty() => Node::Cons(head, tail),
            (DataLabel::Tuple, _) => Node::Tuple {
                fields: arguments,
                equal_fields,
            },
            (DataLabel::Primitive(operation), &[root]) => Node::Primitive(operation, root, record.label),
            (DataLabel::Map, _) if equal_fields.is_empty() => self.map_literal(types, &arguments, record.label)?,
            _ => return Err(DataError::Unsupported(record.label)),
        })
    }

    /// A map literal's entries from its alternating key and value operands.
    /// A key must already stand as one type, not an equation of its own.
    fn map_literal(&self, types: &Types, operands: &[NodeId], site: LabelId) -> Result<Node, DataError> {
        let (entries, []) = operands.as_chunks::<2>() else {
            return Err(DataError::Unsupported(site));
        };
        entries
            .iter()
            .map(|&[key, value]| {
                let key = self.key_type(key).ok_or(DataError::Unsupported(site))?;
                let key = types
                    .as_map_key(&key)
                    .map_or(MapLiteralKey::Typed(key), MapLiteralKey::Field);
                Ok((key, value))
            })
            .collect::<Result<_, _>>()
            .map(Node::MapLiteral)
    }

    /// The type a map key's node stands for, when it is one type and not an
    /// equation.
    fn key_type(&self, key: NodeId) -> Option<Ty> {
        match self.nodes[key.0] {
            Node::Ground(ty) | Node::WholeKind(ty) => Some(ty),
            _ => None,
        }
    }

    fn solve(
        mut self,
        tel: &impl Telemetry,
        types: &mut Types,
        required: &[LabelId],
        optional: &[LabelId],
    ) -> Result<LabelAnswers, DataError> {
        let mut roots: BTreeMap<_, _> = required
            .iter()
            .copied()
            .map(|label| self.allocate(types, label, None).map(|node| (label, node)))
            .collect::<Result<_, _>>()?;
        let mut declined = BTreeMap::new();
        let candidates: Vec<_> = optional
            .iter()
            .copied()
            .filter(|label| !roots.contains_key(label))
            .filter_map(|label| match self.allocate(types, label, None) {
                Ok(node) => Some((label, node)),
                Err(error) => {
                    declined.insert(label, Err(error));
                    None
                }
            })
            .collect();
        for index in 0..self.nodes.len() {
            self.resolve(types, NodeId(index));
        }
        let mut live = self.live_equations(roots.values().copied())?;
        for (label, node) in candidates {
            match self.live_equations(std::iter::once(node)) {
                Ok(dependencies) => {
                    roots.insert(label, node);
                    live.extend(dependencies);
                }
                Err(error) => {
                    declined.insert(label, Err(error));
                }
            }
        }
        if live.is_empty() {
            return Ok(declined);
        }
        let mut index = vec![0; self.nodes.len()];
        for (binder, node) in live.iter().enumerate() {
            index[node.0] = binder;
        }
        tel.raw_event3(DATA_EQUATIONS_SOLVING, &*types, &live, &self.nodes);
        let types = types.recursive(live.len(), |types, variables| {
            live.iter()
                .map(|node| self.nodes[node.0].emit(types, |id| variables[index[id.0]]))
                .collect()
        });
        declined.extend(roots.into_iter().map(|(label, node)| (label, Ok(types[index[node.0]]))));
        Ok(declined)
    }

    fn live_equations(&self, roots: impl Iterator<Item = NodeId>) -> Result<BTreeSet<NodeId>, DataError> {
        let mut pending: Vec<_> = roots.collect();
        let mut seen = BTreeSet::new();
        while let Some(node) = pending.pop() {
            if !seen.insert(node) {
                continue;
            }
            match &self.nodes[node.0] {
                Node::Alternatives(children) | Node::Tuple { fields: children, .. } => pending.extend(children),
                Node::Cons(head, tail) => pending.extend([*head, *tail]),
                Node::MapLiteral(entries) => pending.extend(entries.iter().map(|(_, value)| *value)),
                Node::PairsMap { pairs, .. } => pending.extend(pairs.iter().map(|(_, value)| *value)),
                Node::HomogeneousList { items, .. } => pending.extend(items),
                Node::Declined(error) => return Err(*error),
                _ => {}
            }
        }
        Ok(seen)
    }

    /// Replaces a primitive with the node its operation gives. A primitive
    /// met again while its own operation runs reads as declined.
    fn resolve(&mut self, types: &mut Types, node: NodeId) {
        let Node::Primitive(operation, root, label) = self.nodes[node.0] else {
            return;
        };
        let leaf = self.nodes[node.0].shape();
        self.nodes[node.0] = Node::Declined(DataError::UnexpectedLeaf { site: label, leaf });
        let definition = match operation {
            Primitive::Reverse => self
                .list_graph(types, root, label)
                .map(|list| Self::reverse(root, &list)),
            Primitive::FromList => self
                .list_graph(types, root, label)
                .and_then(|list| self.pairs_map(types, root, &list, label)),
            Primitive::Field(field) => self.field(types, root, field, label),
        };
        self.nodes[node.0] = definition.unwrap_or_else(Node::Declined);
    }

    /// The leaves `root` may be, each primitive among them resolved first.
    fn alternatives(&mut self, types: &mut Types, root: NodeId) -> Vec<NodeId> {
        let mut pending = vec![root];
        let mut seen = BTreeSet::new();
        let mut leaves = Vec::new();
        while let Some(node) = pending.pop() {
            if !seen.insert(node) {
                continue;
            }
            self.resolve(types, node);
            if let Node::Alternatives(choices) = &self.nodes[node.0] {
                pending.extend(choices);
            } else {
                leaves.push(node);
            }
        }
        leaves
    }

    fn list_graph(
        &mut self,
        types: &mut Types,
        root: NodeId,
        site: LabelId,
    ) -> Result<BTreeMap<NodeId, ListStep>, DataError> {
        let mut graph = BTreeMap::new();
        let mut pending = vec![root];
        while let Some(node) = pending.pop() {
            if graph.contains_key(&node) {
                continue;
            }
            let mut step = ListStep::default();
            for alternative in self.alternatives(types, node) {
                match self.nodes[alternative.0] {
                    Node::Empty => step.empty = true,
                    Node::Cons(head, tail) => {
                        step.cells.push((head, tail));
                        pending.push(tail);
                    }
                    ref leaf => {
                        return Err(DataError::UnexpectedLeaf {
                            site,
                            leaf: leaf.shape(),
                        });
                    }
                }
            }
            graph.insert(node, step);
        }
        Ok(graph)
    }

    /// A reversed list holds the elements of its operand and is empty only
    /// if the operand can be. Which element ends up where is not followed.
    fn reverse(root: NodeId, list: &BTreeMap<NodeId, ListStep>) -> Node {
        Node::HomogeneousList {
            items: list
                .values()
                .flat_map(|step| &step.cells)
                .map(|&(head, _)| head)
                .collect(),
            empty: list[&root].empty,
        }
    }

    /// Each `{key, value}` pair a list cell may hold, its key as a type. A
    /// key that may be several types gives a pair for each.
    fn pairs(&mut self, types: &mut Types, head: NodeId, site: LabelId) -> Result<BTreeSet<(Ty, NodeId)>, DataError> {
        let mut pairs = BTreeSet::new();
        for alternative in self.alternatives(types, head) {
            let Some((Constructor::Tuple, fields)) = row_key(&self.nodes[alternative.0]) else {
                return Err(DataError::Unsupported(site));
            };
            let &[key, value] = fields.as_slice() else {
                return Err(DataError::Unsupported(site));
            };
            for key in self.alternatives(types, key) {
                let key = self
                    .key_type(key)
                    .filter(|key| types.map_key_kinds(key).is_some())
                    .ok_or(DataError::Unsupported(site))?;
                pairs.insert((key, value));
            }
        }
        Ok(pairs)
    }

    /// Field `index` of every tuple the operand may be: a tuple row's own
    /// field equation, or the field of a type the operand admits whole. Any
    /// other shape declines.
    fn field(&mut self, types: &mut Types, root: NodeId, index: usize, site: LabelId) -> Result<Node, DataError> {
        let mut fields = Vec::new();
        for leaf in self.alternatives(types, root) {
            let field = match self.nodes[leaf.0] {
                Node::Tuple { ref fields, .. } => *fields.get(index).ok_or(DataError::Unsupported(site))?,
                Node::Ground(ty) | Node::WholeKind(ty) => {
                    let field = types.tuple_field_type(&ty, index);
                    self.push(Node::WholeKind(field))
                }
                ref leaf => {
                    return Err(DataError::UnexpectedLeaf {
                        site,
                        leaf: leaf.shape(),
                    });
                }
            };
            fields.push(field);
        }
        Ok(Node::Alternatives(fields))
    }

    fn pairs_map(
        &mut self,
        types: &mut Types,
        root: NodeId,
        list: &BTreeMap<NodeId, ListStep>,
        site: LabelId,
    ) -> Result<Node, DataError> {
        let pairs =
            homogeneous_alphabet(list, |head| self.pairs(types, head, site))?.ok_or(DataError::Unsupported(site))?;
        Ok(Node::PairsMap {
            pairs,
            empty: list[&root].empty,
        })
    }
}

#[derive(Default)]
struct ListStep {
    empty: bool,
    cells: Vec<(NodeId, NodeId)>,
}

/// With one common alphabet and both tail choices for each head, every
/// positive length and every word over that alphabet has a derivation.
fn homogeneous_alphabet<T: Ord + Clone, E>(
    list: &BTreeMap<NodeId, ListStep>,
    mut head_members: impl FnMut(NodeId) -> Result<BTreeSet<T>, E>,
) -> Result<Option<BTreeSet<T>>, E> {
    let mut alphabet = None;
    for step in list.values().filter(|step| !step.cells.is_empty()) {
        let (mut end, mut grow) = (BTreeSet::new(), BTreeSet::new());
        for &(head, tail) in &step.cells {
            let members = head_members(head)?;
            if list[&tail].empty {
                end.extend(members.iter().cloned());
            }
            if !list[&tail].cells.is_empty() {
                grow.extend(members);
            }
        }
        if end.is_empty() || end != grow || alphabet.as_ref().is_some_and(|other| *other != end) {
            return Ok(None);
        }
        alphabet = Some(end);
    }
    Ok(Some(alphabet.unwrap_or_default()))
}
#[cfg(test)]
#[path = "data_test.rs"]
mod data_test;
