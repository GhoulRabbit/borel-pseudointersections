# Measurable pseudointersections and hyperfiniteness

The Lean files prove the equivalences in Theorems 1.1 and 2.2 of the [paper](../paper.pdf), starting from a measurable enumeration of the ambient equivalence classes. They include the colorings, component bound, compactness and independence of the tests, and measurability of the choices. All declarations listed here are in the namespace `Pseudo`.

## Measurable spaces and hypotheses

* The space `X` is a type with `MeasurableSpace X` and `MeasurableSpace.CountablySeparated X`. The latter means that countably many measurable sets separate points. The relation `E` is an equivalence relation.
* In [PBridge](PBridge.lean), `PartialListing E` consists of countably many measurable domains with measurable maps on them. A pair belongs to `E` exactly when it belongs to one of their graphs. This is the conclusion of Lusin–Novikov needed for a countable Borel equivalence relation on a standard Borel space. The proof of Lusin–Novikov is external. The maps need not be injective or have disjoint graphs. `PartialListing.total` extends them by the identity.
* Equivalently, [PBase](PBase.lean) takes a `Listing E`, a sequence of measurable maps with range at x equal to the E-class of x. Repetitions and arbitrary ordering are allowed. `Listing.relation_meas` in [PForward](PForward.lean) derives product measurability of E. There is no hypothesis giving a graph coloring, finite exhaustion, pseudointersection or compatible choice of enumerations.

## The two main statements

`pseudointersections_iff_hyperfinite` in [PBridge](PBridge.lean) proves Theorem 1.1 in the form of Coskey and Schneider's Definition 4.6. The input is a measurable map into sequences of infinite subsets of the naturals. The ranges of the sequences are equal as sets within each class. Centeredness means that the intersection over every finite set of indices is infinite. The output is a measurable map to infinite subsets. Its value is contained modulo a finite set in every input row, and values on related points differ by finite sets in both directions. The equivalence `cs_equiv` identifies this product-space statement with the coordinate formulation used in the other files.

`propertyP_iff_hyperfinite` in [PMain](PMain.lean) is the same equivalence for a total listing. `Exhausts` in [PBase](PBase.lean) requires measurable equivalence relations, finite classes at every stage, monotonicity, and union exactly E. No common bound on the class sizes is assumed.

`relative` in [PRelative](PRelative.lean) constructs one measurable injection A before quantifying over F. For **every** product-measurable subequivalence relation F of E, hyperfiniteness of F is equivalent to each of the following.

1. There are measurable infinite sets P(x) almost contained in A(x) and equal modulo finite sets on F.
2. There are measurable choices from A(x), one at each positive level. Related points eventually agree. Within an E-class, a point in a different F-class eventually rejects the labels chosen at x.

In [PSeparation](PSeparation.lean), `Choices.distinguishes` proves that for the resulting sets P(x), a pair x E y lies in F exactly when P(x) meets A(y) infinitely often. `first_power_fails` checks the three-vertex path with endpoint colors equal. Its two-color list covers all three vertices until the second power is used.

## Construction and proof map

* [PWalk](PWalk.lean) grows a finite connected patch by one boundary edge at a time. `component_list_bound` bounds the entire component by the list size, also when no finiteness is given at the start.
* [PBase](PBase.lean) uses reciprocal occurrences among the first m entries as edges. Loops are harmless for reachability and the separation condition compares only distinct vertices. Every related pair is eventually an edge. Measurability of fixed-length walks and connectivity follows by enumeration.
* [PRank](PRank.lean), [PGreedy](PGreedy.lean) and [PColors](PColors.lean) construct the power colorings. A finite list of at most (m+1)^m maps covers every radius-m ball. Finite separating prefixes give measurable ranks. Recoloring each rank once gives at most (2m+1)^m colors. The zero level uses a constant color.
* [PWords](PWords.lean) encodes the product of the first m color/bit coordinates, pairs the level with the finite list, proves finiteness of the low levels in each row, and constructs the measurable injection of vertices into streams. [PFamily](PFamily.lean) proves compactness of the range of the Boolean indicators and independence for disjoint finite families of streams. The all-negative pattern uses a further stream. Row injectivity is proved in [PRelative](PRelative.lean).
* [PRecover](PRecover.lean) intersects each chosen set with its own row. Edges survive once the retained tails agree. A component at level n then shares a label at some level m ≥ n. The list bound controls its size. [PForward](PForward.lean) obtains the required sets by applying property p to the classwise enumeration of the rows.
* [PMain](PMain.lean) proves the converse for arbitrary centered inputs by taking a measurable least element on finite classes. [PTight](PTight.lean) proves the size test on classes is measurable using finite sets of enumeration indices. The largest eligible classes coarsen with the threshold and eventually contain every related pair. [PBlocks](PBlocks.lean) intersects these classes with the current graph and takes connected components. [PRelative](PRelative.lean) uses the resulting path-length bound to exclude points of other F-classes.

## Conventions and limits

Rows of an input sequence are indexed from zero. The sequence of point choices uses index n for level n+1. An injective natural-number coding of the labels leaves some numbers unused. No unused number lies in any row. Trimming to the row removes these numbers together with the other finitely many exceptions. The compact family is represented in the product of discrete two-point spaces by the Boolean characteristic functions.

Sections 3–5 on probability distributions, weighted discrepancies and towers are proved in the manuscript and are outside the scope of these files. The finite computations in the repository are separate tests. The Lean proofs use ordinary classical mathematics.

## Lean 4.37.1

15 source files compiled with 0 warnings. The [record](verification-4.37.1.json) gives the source hashes, build order, warning counts and dependency revisions. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) fix Lean and [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

The following 4 declarations now depend on `Classical.choice`.

* `Pseudo.Listing.eventuallyLink`
* `Pseudo.Listing.gateInc`
* `Pseudo.Small.transfer`
* `Pseudo.tight_mono`

The following 3 declarations no longer depend on `propext`.

* `Pseudo.Listing.keepInc`
* `Pseudo.Listing.keepSym`
* `Pseudo.tail_equiv`

103 previously checked axiom sets are unchanged.

The direct build used the default warning policy. The logs were checked separately for warnings. The earlier scripts and verification records refer to Lean 4.19.0. The current run used direct compilation and separate axiom checks.

From this directory, with Elan, Git and Python 3.11 or later installed, run

```sh
lake update
lake exe cache get
python verify-4.37.1.py
```

The [rebuild script](verify-4.37.1.py) checks the pinned revisions and source hashes, compiles the files in a fresh directory and compares the axiom reports by name. Use `python verify-4.37.1.py --inputs-only` for a source and configuration check without compilation. For the original commands and evidence, check out the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/borel-pseudointersections/tree/4ff80ec1f4eacab65525f17f5d462feca28a5fb1).
