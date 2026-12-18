# Erdős #142 的命题、引用与贡献范围

## 题目版本

[平台冻结题面](https://www.goldbach.tech/problems/erdos/api/task?lemma=L-erdos-p142) 采用 [Google DeepMind Formal Conjectures 的下界变体](https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/142.lean#L50)。对每个固定整数 \(k>1\)，证明
\[
 r_k(N)=o(N/\log N).
\]
这里 \(r_k(N)\) 是 \(\{1,\ldots,N\}\) 中无正公差 \(k\) 项等差数列的集合的最大基数。[原题](https://www.erdosproblems.com/142) 另问渐近公式。本项工作仅处理上述小量估计。

## 直接用到的数学结果

OpenAI, [*Quasipolynomial Bounds for Arithmetic Progressions*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf), OpenAI Math Release preprint, 2026-09-23。固定版本为 [openai/math 的 0a7d702ba75db81ba09de7600adeefcd637588c1](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1)。

- [Model.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Combinatorics/Progressions/Model.lean) 定义 `HasAP`、`APFree`、`extremalNumber`、`QuantitativeDensityBound` 与 `ReciprocalProgressionTheorem`。
- [Results/Conclusions.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean) 的 `OAI.Erdos3.manuscript_main_theorems` 同时给出定量密度界和倒数和结论。主推导调用它的第一投影 `manuscriptQuantitativeDensityTheorem`，备用推导调用第二投影 `manuscriptReciprocalProgressionTheorem`。二者共用上游证明。
- [第 159 组范围说明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/159.md) 指定的 Comparator 目标是倒数和定理。此处定量结论以源码中的具体声明为准。纸面主定理中更强的界不参与以下推导。没有引用 Comparator 挑战文件作为证明。

## 从定量密度界到题面

1. 每个候选集 \(B\) 都是 \([1,N]\) 的有限子集，在上游定义中属于经 \(k\) 项无等差数列条件过滤的幂集。因此候选基数的上确界不超过上游的 \(R_k(N)=\texttt{extremalNumber}\ k\ N\)。只要单向不等式就够用。
2. 若 \(k=2\)，两个不同自然数按从小到大排序便是正公差二项等差数列。因此 \(R_2(N)\le 1\)。用 \(\log N=o(N)\) 即得结论。
3. 若 \(k\ge 3\)，上游的形式声明给出仅依赖于 \(k\) 的 \(C,c,\eta>0\)。对 \(N\ge3\)，置 \(t=\log\log N\)，有 \(R_k(N)\le CN\exp(-ct^{1+\eta})\)。当 \(N\) 充分大，\(t>0\) 且 \(ct^\eta\ge2\)，所以
\[
 0\le\frac{r_k(N)\log N}{N}
 \le C\exp(-ct^{1+\eta}+t)
 \le C\exp(-t)=\frac{C}{\log N}\longrightarrow0.
\]
小的 \(N\) 不影响极限。整个论证对每个固定 \(k\) 单独进行。

## 只从倒数和定理出发的第二条推导

固定 \(k\ge 2\) 及 \(\epsilon>0\)。先证明存在 \(M\)，使得任何位于 \((M,\infty)\) 的有限无 \(k\) 项等差数列集合的倒数和都小于 \(\epsilon\)。否则可递归取 \(r_0=0\) 及有限集 \(B_j\subset(k r_j,r_{j+1}]\)，每块无 \(k\) 项等差数列，倒数和至少 \(\epsilon\)。它们的并具有发散倒数和，故含有 \(a,a+d,\ldots,a+kd\)。若末项在第 \(j\) 块，则 \(k(a+d)\ge a+kd>k r_j\)。后 \(k\) 项全在第 \(j\) 块，产生矛盾。

对无 \(k\) 项等差数列的 \(A\subset[1,N]\) 和整数 \(0\le u<2N\)，令
\[
 B_u=\{m\in(M,N]\mid m+N=a+u\text{ 对某个 }a\in A\}.
\]
每个 \(B_u\) 都是平移后再截取的集合。对固定 \(m\)，\(a\mapsto m+N-a\) 给出 \(|A|\) 个不同合法参数。双重计数得到
\[
 |A|\sum_{M<m\le N}\frac1m
 \le \sum_{0\le u<2N}\sum_{m\in B_u}\frac1m\le 2N\epsilon .
\]
固定 \(M\) 后，充分大的 \(N\) 使左侧的调和和至少为 \((\log N)/2\)。故 \(|A|\le4\epsilon N/\log N\)。这条推导对 \(k=2\) 也适用。

## 自作部分与许可

本项目完成题面与上游定义对齐、上述两条蕴含的形式化、上游源码对平台工具链的迁移及验证脚本。上游密度界及倒数和定理的数学和主要代码归 OpenAI。关于倒数和问题的等价表述可参阅 [Hindman, European Journal of Combinatorics 9 (1988), 39–47](https://doi.org/10.1016/S0195-6698%2888%2980025-8)。[社区的有限分块定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/17d796117d78eb7029bc73ca519b52c493946ea9/lean/Conjectures/Erdos/ApFreeReciprocalBlocks.lean) 供比较，以上两条推导均未复制该模块。这里不主张首先发现这些数学推论。

上游源码采用 [Apache License 2.0](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/LICENSE)，附有原许可证。移植由 GPT-6 在 Codex 辅助下完成。原版使用 Lean 4.34.1。目标环境为 Lean 4.36.0 与 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。改动包括模块分组与导入、不可计算作用域、同名私有声明、概率质量函数与测度接口、半线性映射、光滑性调用、乘积密度估计及部分等式证明。逐文件对应关系与实测状态须以构建记录为准。
