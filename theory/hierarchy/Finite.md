# When do two flat representations pay?

**Proved in Lean 4.** Banning nesting lets us ask whether each of two rules earns its place. It still leaves open how much the receiver already knows. In this example two rules beat either specialist with a literal fallback. One flat table of answers can tie them if the receiver has room for the table.

## What counts as one rule?

Fix the observable predictions and the permitted forms of a record before looking at the data. Each record is a leaf. A rule sees its own input and returns final cells. It cannot contain another rule, call a second evaluator, name a block, run a pipeline or read another record's result. A tag is an address on the channel. It cannot be evaluated as a record. The two records may travel in either order and must also be readable separately. The price of this independence matters.

The operational question concerns finite prediction rules. There is no appeal to a universal machine, an unbounded search or a real-valued parameter. The proof uses Lean's usual logic and natural numbers to count finite objects. Those are distinct from the allowed operations of a decoder. See [FlatBasis.lean](FlatBasis.lean) for the three record forms.

## A finite world with two kinds of regularity

An eight-row record says which one of eight vertices each vertex points to, if any. A cell is blank or contains one destination. A raw cell uses four bits, with value 8 reserved for a blank. There are two specialist rules.

| Form | Meaning | Payload | Number of distinct fields |
|---|---|---:|---:|
| Arithmetic | Row $i$ points to $(i+k)$ modulo 8 | 3 bits for $k$ | 8 |
| Graph | One edge starts in each half of the rows | 2 source bits and 3 destination bits per edge | 1,024 |

Take any one field of each kind. Score the number of incorrect rows **in each field separately**, including missing or invented edges. Every arithmetic field has eight occupied rows and every graph field has two. They differ in at least six rows, with equality possible. This distinction precedes all cost assumptions. The audit checks all 8,192 pairs.

### Proved minimum for exact communication

The sender and receiver share one independently prefix-decodable codebook. The maximum word length is 33 bits, enough for a tagged literal. The objective is the **worst-case sum of the two message lengths** across all choices of a shift and a graph. The proofs count both tags.

* If all eight shifts had codes of at most three bits, they would occupy all eight three-bit prefixes. There would be no room for even one graph code. Some shift therefore needs at least four bits.
* Similarly, some graph needs at least eleven bits. The two worst cases can occur together.
* One tag bit followed by the payload achieves **4 + 11 = 15 bits** for every pair. No third format can lower this worst-case message length under the same conditions. Equal-width records would require at least 22 bits per pair.

[FlatCodes.lean](FlatCodes.lean) proves the lower bound for every such codebook, and constructs a code attaining it. The proof uses `strict_count`, `prefix_floor` and `exact_minimum`. It permits a different code to shorten a particular pair at the expense of others. Supplying the type through the record position for free would allow 3 + 10 = 13 bits. That changes the channel.

### Counterexample to a universal requirement for two systems

A single flat table can use the same short addresses. Give it 1,032 rows of eight four-bit cells, or **33,024 resident bits**. These are literal outputs. The address selects one row without executing either specialist. `direct_read` verifies every answer even if all bits following the address are arbitrary. This exhibits one exact decoder with the same 15-bit messages.

The 33,024 bits price this particular literal layout. Other layouts or primitives may need less storage. If the table must be sent in that layout, its first use costs 33,039 bits including the pair. When it is already shared, count its resident memory and only 15 transmitted bits. Likewise a non-public specialist must pay for its own description and storage. A comparison which gives arbitrary prior knowledge to one side can reverse the result.

### Proved minimum with two wrong rows allowed

At two errors per field the optimum over independent prefix codes falls to **5 bits**. The eight shifts still need separate reconstructions, since different shifts disagree in all eight positions. No shift and graph can share a reconstruction, since their distance is at least six and twice the allowed error is four. There must still be a shift of length at least four and a graph of length at least one.

One bit can now stand for an empty field. Use the other prefix and three bits for a shift. The optimum preserves every shift and deletes both edges of every sparse graph. This is an example where the error criterion permits loss of the entire rare structure. [FlatLoss.lean](FlatLoss.lean) proves the lower bound even for arbitrary reconstructed fields and supplies the matching code. The lossy result has a larger set of possible predictions than the fixed specialist menu below.

## Where are both specialists necessary?

**Proved under the following finite prices.** A public policy chooses the available record types in advance. Compare arithmetic with raw fallback, graph with raw fallback, arithmetic with graph, and untagged raw data. Every two-type policy spends one tag bit per record. A literal is data, with no executable interpretation. A pair of raw fields can always use the plain 64-bit baseline.

Each specialist pays one unit for input transfer and one for output transfer. Arithmetic produces eight cells. The graph engine clears eight and scatters two edges. Reading a literal costs eight. Switching between specialist formats costs an additional $h$ units. This is an illustrative ledger, with all specialist hardware public. The unit prices are assumptions.

| Policy used on the pair | Message bits | Work at $h=1$ |
|---|---:|---:|
| Arithmetic and graph | 15 | 23 |
| Arithmetic and literal | 37 | 18 |
| Graph and literal | 44 | 20 |
| Literals only | 64 | 16 |
| Single resident table, priced separately | 15 | 16 |

For every pair and any per-field tolerance from zero through five, [FlatBudget.lean](FlatBudget.lean) proves that both specialists fit while every policy using at most one specialist fails exactly when

```math
15 \le B < 37 \quad\text{and}\quad 22+h \le T .
```

Here $B$ is the transmitted-bit budget and $T$ is the work budget. This claim compares the first four rows. It does not exclude arbitrary additional primitive rules. At six errors even a shift alone can approximate a suitable sparse record. With the separate table available, `table_opens` gives the exact additional feasible budgets for that alternative. For example, 15 bits, 16 work units and 33,024 bits of table storage suffice. Removing one resident bit excludes that specific layout.

The general lossy optimum at two errors and the fixed-menu bound answer different questions. An empty prediction is a new short option. The original graph record always specifies exactly two edges. A new short primitive or a change in allowable errors is a reason to recompute the frontier.

## When can a third format save work?

[Portfolio.lean](Portfolio.lean) gives the break-even test for a finite list of independent jobs. Each job goes to **one** standalone evaluator. Include all input and return translation work in its costs $m_i,g_i$. Let $s_M,s_G$ be installation costs and $h$ the fixed extra integration cost. The two-format menu beats the better singleton precisely when

```math
\sum_i (m_i-g_i)_+ > s_G+h
\qquad\text{and}\qquad
\sum_i (g_i-m_i)_+ > s_M+h .
```

Here the positive part is zero whenever the difference would be negative. For an incumbent pair with $p_i=\min(m_i,g_i)$, a third standalone format of cost $c_i$ cannot improve work while retaining the pair exactly when its additional setup covers $\sum_i(p_i-c_i)_+$. If formats can be retired, compare all four new choices $C,MC,GC,MGC$ with the best old choice. These formulae assume the router knows the prices. Any cost of discovering or transmitting the route must be counted.

### Worked example with identical answers

[MatrixGraph.lean](MatrixGraph.lean) checks dense matrix arithmetic, a sparse graph and a third format with masked coefficient slots. Each takes the original input directly. Conversion preserves every two-by-two matrix and every two-entry vector under four-bit arithmetic modulo 16. There are no graph calls inside the masked evaluator.

Take a one-edge matrix and a four-edge matrix. Each is used on 16 vectors and returned to dense storage. Dense work is four multiply-adds per vector. For $d$ nonzero entries the graph costs $4+d$ each way and $2d$ per vector. The masked format costs $4+2d$ to load, $4+d$ to return and $d$ per vector, assuming one active operation per enabled slot.

| Matrix | Dense | Graph | Masked |
|---|---:|---:|---:|
| One edge | 64 | 42 | 27 |
| Four edges | 64 | 144 | 84 |

At setup prices 4 and 6, plus 2 per extra format, totals are 132 for dense, 192 for graph and **118 for the pair**. If the masked format costs $s$ to install, keeping all three costs $105+s$. Replacing the graph costs $97+s$. The third ceases to improve work at $s=13$ if the original pair must stay and at **$s=21$** if replacement is allowed. At $s=15$ adding costs 120, while replacing costs 112. These are proved model costs, with no claim about hardware timings.

## Scope and reproduction

A flat codebook can represent diverse phenomena. Whether the cheapest implementation needs two primitive families depends on the allowed independent rules, receiver storage, message conventions, tolerance and work prices. No inference about the number of logical foundations of science follows. The example would lose its relevance to a scientific field if the allowed error erased the distinctions of interest or if the supposed specialist boundaries were chosen after fitting the data.

The price examples use 8-bit switch or setup fees, 9-bit work budgets and, for the record problem, 16-bit bit budgets. The counters are checked to fit. Lean's counting lemmas use finite indices, finite words and finite job lists. The generic price identities apply to each finite ledger. The example is deterministic. It uses neither fitted data nor random seeds.

[FiniteAudit.lean](FiniteAudit.lean) enumerates the outputs, checks both sides of budget thresholds, tests a no-gain control and prints the theorem dependencies. [Recorded output](finite_results.txt) includes the error histogram. The only dependency on earlier results in this branch is the finite indexing and pigeonhole machinery from [Hierarchy.lean](Hierarchy.lean).

From `theory/hierarchy` with Lean 4.16.0 and its standard library, run

```bash
nohup bash verify_finite.sh > rerun_finite.txt 2>&1 && diff -u finite_results.txt rerun_finite.txt
```
