# G08–G18 · A represented product inside pure ZF

The base is `integration/U1` at `7bc3d0b16f01db23babab30b0497b2cf7e365f7b`.
[Assembly](Assembly.lean) builds `UG2.graphs : Rule ready LocalProduct.graphs`
before receiving any other proof arguments. The eleven fields have no
outside parameters. `Outside` lists the seven earlier and the twenty-four
later geometric fields. The final application also takes the two arithmetic
records. [Audit](Audit.lean) checks every projection by definitional
equality, the segment and tape types, the checker equation and the PA use.

The unchanged U1 interface still requests the obstructed G23 dirty case.
None of G08–G18 uses that field. In particular these files do not assert a
closed upper tape. The present product has no dependency on the old-trace
recognition statement.

## Route through the proof

* [Pool](Pool.lean) separates the eligible graphs inside the large rank.
  [Carrier](Carrier.lean) first bounds all clean traces by a common
  iterated power set. It then forms the entire height relation, allowing
  more than one height per trace. [Generators](Generators.lean) extends
  both graphs to gamma at the same admissible height eta.
  [Cover](Cover.lean) reads a single height from a single representative.
* [Rows](Rows.lean) and [Table](Table.lean) use a common bound on rows.
  Membership of an output in the carrier is absent from the defining
  predicate. [Function](Function.lean) derives uniqueness from cleanliness
  and extensionality, then combines that result with closure.
* [Closure](Closure.lean) handles the identity directly. In the moving
  case [Product](Product.lean) uses the left representative at the
  designated old height. A small representative for the right cut is
  reflected by the identity inclusion. Its image is taken by the
  restriction of the same left representative. [Query](Query.lean)
  identifies the segment lookup with the original query, including when
  the two coordinates register a piece at different levels. The single
  separated cut of the lifted trace meets both the carrier and product
  tests. This avoids using G24 before its premise `ready` is available.
* [TransferReading](TransferReading.lean) specializes the elementary
  comparison to four fixed formulas. Transfer uses the actual assignment
  and the two satisfaction graphs. The interchange on test pairs yields
  the table law. [Readings](Readings.lean) builds the explicit local
  squares required by `Distribution.readings`.
* [Strict](Strict.lean) reuses the lifted trace for a putative self-loop.
  [NoLoop](NoLoop.lean) minimizes heights of that very left factor.
  Distributivity makes the value of the identity column idempotent.
  [Absorption](Absorption.lean) excludes every nonidentity idempotent.
  No column family, choice of representatives or height induction premise
  enters the unit laws.

## Larger subproofs

These are local review boundaries for the larger items in the blueprint.
Budgets are source lines for one part, with another split at twice the
budget. Adaptations in `Column` and `Arity` are tracked separately from
the new interface proofs. They use the cited sources from UG3 and UG1
with local names and the parameters of the current two maps.

| Part | Sequent or result to inspect | Budget |
| --- | --- | ---: |
| G14a | `Segments.supply`, `Query.compare` and `Closure.represented` | 450 |
| G14b | `Column.start` with the fixed factor 41 before closure | 350 |
| G14c | `LowProof.inLarger` and the restriction at the smaller rank | 950 |
| G14d | `Small.reflectWitness` and `Small.relative` on the same graph | 550 |
| G14e | `Absolute.provide`, `allStages`, `bigRoom` and `imageRoom` | 530 |
| G14f | Rank, paired graph and bounded quantifier comparisons | 800 |
| G14g | Language, assignment and truth graph bounds | 900 |
| G14h | Tarski clauses and truth agreement for the lower comparison | 850 |
| G14i | `Absolute.lower`, `Absolute.lifted` and the certificate fields | 700 |
| G14j | `HighProof.sampled` and `HighWindow.agreement` | 650 |
| G14k | `Product.interpolateLower` and `closure` | 240 |
| G17a | Square and piece bounds, common rank and left identity | 490 |
| G17b | `HighProof.decrease`, `Strict.descent` and `NoLoop.derive` | 300 |
| G17c | `Absorption.derive` and `units` | 140 |
| G18 | See the sequent breakdown in [CommonSquare](CommonSquare.lean) | per subproof |
