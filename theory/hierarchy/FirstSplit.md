# Does the first split determine how many rules we need?

**No.** The [SAN introduction](https://github.com/jutaipal/self-abstracting-networks/blob/626656029c898c45c210efccc41344838d0be233/README.md) distinguishes an algorithm from its parameters. The same algorithm can serve many parameter settings. A library of several algorithms can use the same division of labour.

This gives three separate questions. How many fields describe one case? How many distinct predictions do we have to preserve? How many independent decoders can supply those predictions within budget? In the finite models below, each record is read directly. No decoder invokes another decoder. A selector and its payload jointly address an answer. There is no second stage of execution.

## What would make the first split worthwhile?

**Proved for a fixed way of storing repeated data.** Suppose a shared rule occupies $u$ bits and needs $p$ copies. Its settings occupy $v$ bits and need $q$ copies, with $p\le q$. A group travels together whenever one of its members changes. The positions of the copies are public. Each independently stored group incurs $h$ extra bits for its description and addressing. Then

```math
\begin{aligned}
L_{\text{together}}&=q(u+v)+h,\\
L_{\text{apart}}&=pu+qv+2h,\\
L_{\text{apart}}<L_{\text{together}}&\iff (q-p)u>h.
\end{aligned}
```

The savings come from avoiding repeated copies of the rule. If the parameters and rule always change together, there is nothing to save by this mechanism. Include any extra description of the schedule or translation convention in the incremental cost. This comparison concerns transmitted bits. A work cap must be satisfied separately. For standalone evaluator costs see [the earlier translation comparison](Finite.md).

### All cuts of a three-field description

Consider four predictions. The same algorithm A applies to all four. Context B is shared in pairs and parameter C is local to each prediction. Each field takes eight bits. Directly grouping fields costs one copy per refresh of the fastest-changing field in that group. No group can contain another group. These are the five possible partitions.

| Groups | Bits including overhead | Unique optimum for integer fees |
|---|---:|---|
| A, B, C separately | $56+3h$ | 0 through 7 |
| AB together, C separate | $64+2h$ | 9 through 31 |
| A separate, BC together | $72+2h$ | Never |
| AC together, B separate | $80+2h$ | Never |
| ABC together | $96+h$ | 33 through 255 |

There are ties at 8 and 32. At a fee of 16 bits, the cheapest binary split costs 96 bits. Keeping the algorithm separate from a combined context and parameters costs 104 bits. Even when two groups win, **which two** matters. [RoleCosts.lean](RoleCosts.lean) proves the general split inequality and all five cases. The thresholds belong to these widths and refresh schedules. A format that can reuse parts of a group changes the ledger.

## A change of coordinates alone cannot force a new decoder

[FirstSplit.lean](FirstSplit.lean) proves that any reversible relabelling of a finite address space preserves achievable predictions at the same error tolerance when the receiver may use any direct table. For example, $3\times8$ and $3\times2\times4$ both offer 24 addresses. They even use the same five bits with fixed-width fields. The latter simply divides a three-bit field into one bit and two bits. Relabelling gives no saving by itself. A conversion that has nonzero work or needs an extra dictionary must be priced separately.

Let $N_e$ be the smallest number of different final answers that collectively meet the error criterion on every required input. Assume each decoder can store **any** $r>0$ answers, the selector has enough states, and the decoders share no side channel. Then the exact minimum count is

```math
d_{\min}=\left\lceil N_e/r\right\rceil .
```

The proof is a capacity argument. The $d$ tables together contain at most $dr$ answers. Conversely, whenever $dr\ge N_e$, lay out an optimal set of answers in the available slots. The theorem `capacity` proves both directions. The selector still costs bits. With eight addresses per table, a task with $8k$ distinct required outputs has minimum count $k$ for each positive finite $k$. This counts operational decoders. It cannot count independent logical foundations. If a decoder is restricted to a particular family of functions, the capacity bound may be necessary yet insufficient.

A first division into three disjoint parts does not fix $N_e$. Three parts may share every answer or require disjoint answers. In the latter case the minimum cover sizes add if no acceptable reconstruction can serve two different parts. Even then the sizes must be specified. Three independent coordinates with $q$ possibilities each would instead yield $q^3$ distinguishable cases only if every combination occurs and all answers must be distinguished.

### Check on the earlier arithmetic and graph catalogue

[SplitCatalogue.lean](SplitCatalogue.lean) keeps all 1,032 [previous fields](Finite.md) fixed. Exact recovery requires 1,032 answers. Allowing two incorrect cells per field requires exactly nine. The eight shifts remain mutually separated and no shift can share an answer with a sparse graph. A single empty field suffices for every graph at this tolerance.

With eight slots per table, the minimum count falls from **129 to 2**. The fixed-width selector then needs eight bits or one bit respectively, in addition to the three-bit payload. The cheaper model erases both edges of every sparse graph. A scientific objective that values those edges must protect them in the error criterion.

## Can three win if table size is also a choice?

**Yes, under a specific finite storage constraint.** Take 24 distinct one-byte answers and five transmitted bits per question. Give every decoder the same payload width $w$ from zero through five bits, with $5-w$ selector bits. Each table reserves all $2^w$ slots. Each read goes straight to a byte. The public hardware format and table layout are fixed for a comparison. Count an extra $s$ resident bits per installed table.

| Tables | Selector bits | Payload bits | Reserved slots | Storage at $s=8$ |
|---:|---:|---:|---:|---:|
| 1 | 0 | 5 | 32 | 264 bits |
| 2 | 1 | 4 | 32 | 272 bits |
| 3 | 2 | 3 | 24 | 216 bits |

Lean checks **all 63 layouts** allowed by the selector, of which 21 can answer all queries. Every optimum uses three tables when $0<s<32$. At 32, one and three tie. Above 32, one wins. At zero, six, twelve and twenty-four can also tie three.

**Negative control.** If unused addresses can be omitted at no cost, the same 24 answers cost $192+ds$ bits. One table wins for every positive setup fee. The advantage of three came from the storage rule. No special property of an axiom system was needed.

## Scope and checks

The model treats an algorithm, context and parameter as finite fields in a description. The examples are proofs about code layout and capacity. Whether the SAN decomposition improves scientific prediction requires separate evidence about reuse, error and computation. A candidate reason to separate a third field is that it changes on its own schedule and the savings cover the extra cost. A mere change of labels cannot supply that evidence.

[SplitAudit.lean](SplitAudit.lean) independently enumerates the layouts and the five partitions, checks boundary cases and reports proof dependencies. The calculations use integer counts and finite precision. [Recorded output](split_results.txt) is deterministic. Run from `theory/hierarchy` with Lean 4.16.0.

```bash
nohup bash verify_split.sh > rerun_split.txt 2>&1 && diff -u split_results.txt rerun_split.txt
```
