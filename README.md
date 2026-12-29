# Borel pseudointersections and hyperfiniteness

Zirun Nie, Qiuzhen College, Tsinghua University · 16 December 2026 · Version 2.0

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean proofs](lean/README.md) · [Proof checks and scope](verification.md)

**Lean 4.37.1.** [`lean-v4.37.1`](https://github.com/GhoulRabbit/borel-pseudointersections/tree/lean-v4.37.1) fixes the proof files and toolchain for this check. See [build instructions](lean/README.md) and the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/borel-pseudointersections/tree/4ff80ec1f4eacab65525f17f5d462feca28a5fb1). The manuscript remains at version 2.0. Its statements and the scope of the formalization are unchanged. Historical checksums and version-specific scripts apply to the original snapshot.

## Original problem

Does the Borel pseudointersection property characterize hyperfinite countable Borel equivalence relations? Coskey and Schneider introduced property p in [Definition 4.6](https://arxiv.org/abs/1103.2312v4) and asked in the discussion following Figure 4 which properties in their diagram characterize hyperfiniteness. Their Proposition 7.2 gives the implication from hyperfiniteness.

## Results

**Yes.** A countable Borel equivalence relation has property p exactly when it is hyperfinite. One compact independent family suffices. Fixing the ambient relation fixes one Borel assignment from that family for every Borel subequivalence relation at once.

For that assignment, Borel choices of single acceptable labels that agree eventually on related points characterize hyperfiniteness. Finitely supported distributions on acceptable labels that approach one another in total variation for each related pair characterize Borel amenability in the sense of [Jackson, Kechris and Louveau's 1-amenability](https://doi.org/10.1142/S0219061302000138). A uniform bound on the limiting size-weighted discrepancies allows passage back to single choices. In the random finite relation criterion of Corollary 4.4, every related pair must also lie in the same random class with probability tending to one.

Borel boundedness also implies the Borel tower property. The general implications from Borel boundedness or from Borel amenability to hyperfiniteness remain open here.

## Measurable construction and Lean proofs

Joining each point to its first m listed values could give one vertex infinitely many neighbors. Requiring both points to list each other bounds the degree by m. A finite list of compositions then covers the radius-m ball. Recoloring in the order of finite distinguishing prefixes gives the power coloring directly.

Theorems 1.1 and 2.2 hold on any countably separated measurable space equipped with a measurable enumeration of the ambient classes. The Lean proofs start with the partial maps supplied by Lusin–Novikov. They construct the finite colorings, verify compactness and independence of the family, and prove both equivalences, including exclusion across different subrelation classes. The proof of Lusin–Novikov itself and Sections 3–5 on probability distributions, weighted discrepancies and towers are outside the formalization.

The [proof map](lean/README.md) gives the statements, hypotheses and reproduction commands. The [verification record](lean/verification-4.37.1.json) lists the source hashes and axiom dependencies for all 110 named proofs in 15 modules.

## 问题与主要结论

**可数 Borel 等价关系的伪交性质与超有限性**

Coskey 和 Schneider 的 Borel 伪交性质 p 能否刻画超有限性？答案是肯定的。同一个紧独立族还给出 Borel 顺从性（可和性，amenability）的概率刻画。文中采用 Jackson、Kechris 和 Louveau 的 1-amenability，即对每一对等价点要求普通收敛。推论 4.4 要求每对等价点落在同一随机类中的概率趋于 1，并要求分离时按类大小加权的期望有统一的极限上界。文中另证 Borel 有界性推出塔性质 t。

第二版以 Lusin–Novikov 定理给出的可测偏映射为输入，形式化核验了主定理 1.1、同一赋值对全部子关系的定理 2.2、紧独立族和图幂着色构造。Lusin–Novikov 定理本身及第 3 至 5 节的概率、加权代价和塔性质由文献或正文论证。

## Versions

[Version 1.0, 15 December 2026](https://github.com/GhoulRabbit/borel-pseudointersections/tree/b3820c9c4856e832ccdb4e06ea85c786165493de) · [Original PDF](https://github.com/GhoulRabbit/borel-pseudointersections/blob/b3820c9c4856e832ccdb4e06ea85c786165493de/paper.pdf) · [Original tag](https://github.com/GhoulRabbit/borel-pseudointersections/tree/v1.0)

First public commit `b3820c9c4856e832ccdb4e06ea85c786165493de`. Version 2.0 replaces the partial injections by mutual occurrences in a class enumeration, gives a direct coloring proof and adds the Lean formalization. The first version remains available at the fixed commit above.

## Citation

[Paper page](https://ghoulrabbit.github.io/borel-pseudointersections/) · [Version 2.0](https://github.com/GhoulRabbit/borel-pseudointersections/tree/v2.0) · [Versioned PDF](https://github.com/GhoulRabbit/borel-pseudointersections/blob/v2.0/paper.pdf)

```bibtex
@unpublished{NieBorelPseudointersections2026,
  author = {Nie, Zirun},
  title = {Borel pseudointersections and hyperfiniteness},
  year = {2026},
  note = {Preprint, version 2.0, 16 December 2026},
  url = {https://github.com/GhoulRabbit/borel-pseudointersections/tree/v2.0}
}
```

## Rebuilding the PDF

Run XeLaTeX twice on `paper.tex`. The source uses Times New Roman and TeX Gyre Termes Math. The acknowledgment describes the work of Astra, an AI assistant from OpenAI, on the research and writing.

PDF SHA-256 `619e13c08f4c8729242fc230dc46d6d7738f9f4fd1c158e059307d2d2ce31c46`
