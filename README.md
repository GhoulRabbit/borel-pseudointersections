# Borel pseudointersections and hyperfiniteness

Zirun Nie, Qiuzhen College, Tsinghua University · 15 December 2026 · Version 1.0

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Proof checks and scope](verification.md)

## The question

Does the Borel pseudointersection property characterize hyperfinite countable Borel equivalence relations? Coskey and Schneider introduced property p in [Definition 4.6](https://arxiv.org/abs/1103.2312v4) and asked in the discussion following Figure 4 which properties in their diagram characterize hyperfiniteness. Their Proposition 7.2 gives the implication from hyperfiniteness.

## Results

**Yes.** A countable Borel equivalence relation has property p exactly when it is hyperfinite. One compact independent family suffices. Fixing the ambient relation fixes one Borel assignment from that family for every Borel subequivalence relation at once.

For that assignment, Borel choices of single acceptable labels that agree eventually on related points characterize hyperfiniteness. Finitely supported distributions on acceptable labels that approach one another in total variation for each related pair characterize Borel amenability in the sense of [Jackson, Kechris and Louveau's 1-amenability](https://doi.org/10.1142/S0219061302000138). A uniform bound on the limiting size-weighted discrepancies allows passage back to single choices. In the random finite relation criterion of Corollary 4.4, every related pair must also lie in the same random class with probability tending to one.

Borel boundedness also implies the Borel tower property. The general implications from Borel boundedness or from Borel amenability to hyperfiniteness remain open here.

## 中文检索入口

**可数 Borel 等价关系的伪交性质与超有限性**

Coskey 和 Schneider 的 Borel 伪交性质 p 能否刻画超有限性？答案是肯定的。同一个紧独立族还给出 Borel 顺从性（可和性，amenability）的概率刻画。文中采用 Jackson、Kechris 和 Louveau 的 1-amenability，即对每一对等价点要求普通收敛。推论 4.4 要求每对等价点落在同一随机类中的概率趋于 1，并要求分离时按类大小加权的期望有统一的极限上界。文中另证 Borel 有界性推出塔性质 t。

## Citation

[Paper page](https://ghoulrabbit.github.io/borel-pseudointersections/) · [Version 1.0](https://github.com/GhoulRabbit/borel-pseudointersections/tree/v1.0) · [Versioned PDF](https://github.com/GhoulRabbit/borel-pseudointersections/blob/v1.0/paper.pdf)

```bibtex
@unpublished{NieBorelPseudointersections2026,
  author = {Nie, Zirun},
  title = {Borel pseudointersections and hyperfiniteness},
  year = {2026},
  note = {Preprint, version 1.0, 15 December 2026},
  url = {https://github.com/GhoulRabbit/borel-pseudointersections/tree/v1.0}
}
```

## Rebuilding the PDF

Run XeLaTeX twice on `paper.tex`. The source uses Times New Roman and TeX Gyre Termes Math. The acknowledgment describes Astra's role in the research and preparation of the paper.

PDF SHA-256 `0df0a4861c9048345203afe3c8a0d53ae8dd66112defb9647e6c5a7b3f53a98e`
