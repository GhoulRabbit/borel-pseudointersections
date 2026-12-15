# Verification and scope

The mathematical checks below are direct arguments. There is no machine formalization in this version.

## Source and scope

* [Coskey and Schneider, Cardinal characteristics and countable Borel equivalence relations](https://doi.org/10.1002/malq.201400111), Definition 4.6, the discussion following Figure 4, and Proposition 7.2. The [preprint](https://arxiv.org/abs/1103.2312v4) contains the same definitions and statement. The previous implication is from hyperfiniteness to property p. The converse is Theorem 1.1 of the present paper.
* [Kechris, Solecki and Todorcevic, Borel chromatic numbers](https://doi.org/10.1006/aima.1998.1771), Proposition 4.6, supplies the bounded degree coloring. The proof needs a proper coloring of the graph power at the level being tested.
* [Jackson, Kechris and Louveau, Countable Borel equivalence relations](https://doi.org/10.1142/S0219061302000138), Definitions 2.11 and 2.12. Our convention is their 1-amenability, with ordinary convergence for each related pair. The broader filter convention mentioned after their Definition 2.12 lies outside this paper. [Elek and Timár](https://arxiv.org/abs/2408.12565v5) study a uniform notion for bounded degree graphs. The random finite relations here impose no common diameter bound or uniform rate.
* The questions whether Borel boundedness implies hyperfiniteness or Borel amenability implies hyperfiniteness are left open. The weighted hypothesis requires one finite bound for all pairwise upper limits.

## Checks on the proofs

1. The ambient graphs exhaust every distinct related pair as an edge. Merely exhausting a generating graph would leave a gap for subrelations. At level m the cardinality of each closed ball of radius m is bounded by (2m+1)^m. The finite prefix records that coloring and an injective real code. Every finite Boolean pattern in the compact family occurs at every sufficiently high level.
2. At a fixed tail index every component uses one common label. A larger component than the list size would contain a connected subset of size one more than the list, whose graph diameter is no larger than the list size. This argument applies to infinite components too.
3. An admissible finite class in the exhaustion stays admissible when the size threshold increases. Classes at different stages are nested or disjoint. Keeping only edges internal to the largest eligible classes preserves monotonicity and bounds the distance used for the exclusion of other subrelation classes. The ambient assignment stays fixed as the subrelation changes.
4. In the probability construction the common center and radius determine the same label independently of the starting point. The radius interval has length n, so translating its start by d changes the uniform law by at most d/n in total variation. In the reverse direction related points with a common label give the same component once they are adjacent.
5. The clock construction works on one common probability space. Ties, even on exceptional samples, are broken in a fixed order. The components are finite on every sample. There is no assertion that one sample realizes eventual agreement for every related pair.
6. The path estimate counts disjoint blocks of vertices. Each finite set T can contain at most |T|/r complete blocks even if those blocks are far apart. The bound uses positive increments, hence the order of the arguments in the cost. The initial term counts at most min(N,|T|/r) blocks. Dividing by N permits dominated convergence even for an infinite first moment. For each retained path of length at most r the vertex of highest local level tests all its vertices. This step permits pair-dependent rates. Taking tail intersections of graphs precedes taking connectivity.
7. Corollary 4.4 requires convergence of the probability of belonging to a common class to one for every related pair, together with the uniform bound on the size-weighted separation. Singletons alone give the weighted bound for every relation, even though distinct points never merge. A random offset partition of the integers into intervals of length n has separation probability min(1,|x-y|/n), but its size-weighted separation converges to |x-y|. This tests the distinction between a bound for one pair and a common bound for all pairs.
8. The tower argument first collapses repetitions modulo finite sets. Analytic boundedness applies to the resulting well-orders on subsets of the natural numbers. The representative at each rank may vary by finitely many entries. The Borel upper bound controls the finitely many rows and neighbors required at each stage.

## Finite tests

Run `node check.mjs` without dependencies. The four-point tests cover all 41 first-stage graphs of maximum degree at most two, all pairs of nested partitions on four points, and all starting points and centers for the finite-ball test. The graph becomes complete at level three. The block test considers all nonempty subsets of eight positions and the four possible integer masses 0 through 3 at each of four block starts, setting a mass to zero if its start is absent. These tests check the combinatorial inequalities on finite examples. The arguments in the paper supply the infinite and Borel steps.

The recorded output is

```json
{"graphs":41,"chains":60,"colorTests":3730,"recoveryTests":39360,"ballTests":49200,"blockTests":65280}
```

## Search coverage

On 15 December 2026, searches checked the terminology Borel pseudo-intersecting, Borel pseudointersection, Borel tower-plugging, Borel slaloms, hyperfiniteness, weighted total variation, and randomized Borel hyperfiniteness. They included the original paper, its citation record in OpenAlex, arXiv, web-indexed mathematical sources and the public GitHub repository search across names, descriptions and README files. These checks found no earlier proof of the converse to Proposition 7.2. Repository search does not cover every source file, and citation indexes can miss manuscripts.
