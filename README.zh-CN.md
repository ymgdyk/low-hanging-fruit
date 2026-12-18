# 无三角图的支配数、匹配数与最小度

[English](README.md) · 简体中文 · [Lean 源码](MO519804Final.lean) · [验证日志](verification.txt)

本项目用 Lean 4 证明了 [Sylvain Le Coassin 在 MathOverflow 第 519804 题](https://mathoverflow.net/q/519804)中提出的主不等式。对任意至少有三个顶点的有限、连通、无三角形简单图 $G$，都有
$$
\gamma(G)+\delta(G)\leq \nu(G)+2.
$$

其中，$\gamma$ 是最小支配集的大小，$\delta$ 是最小度，$\nu$ 是最大匹配的边数。当 $\delta>2$ 时，这一结论把一般界 $\gamma\leq\nu$ 至少改进了 $\delta-2$。

## 如何复验

使用 Lean **4.37.1**，源码仅导入标准库 `Std`。若已安装 [elan](https://github.com/leanprover/elan)，项目根目录的 `lean-toolchain` 会指定版本。在项目根目录执行：

```sh
lean --version
lean MO519804Final.lean
```

使用独立安装的 Lean 时，可将命令中的 `lean` 换成对应可执行文件的路径。无需构建 Lake 项目、下载 Mathlib、生成证书或调用外部求解器。检查退出码是否为 0，并核对最后一行：

```text
'DomMatching.mo519804_extrema' depends on axioms: [propext, Classical.choice, Quot.sound]
```

程序也会打印中间定理的公理依赖。最终定理只依赖上述 Lean 标准公理。源码未使用 `sorry` 占位、自设公理或 `native_decide`。

## 如何读懂最终定理

从 [`DomMatching.mo519804_extrema`](MO519804Final.lean#L2493) 开始。列表 `U` 恰好列出每个顶点一次。邻接关系 `A` 对称、无自环且不含三角形。`CutConnected` 表示每个非空真顶点子集与其补集之间都有边。

参数 `d` 可以取所有顶点度数的任意公共下界，因此可以取最小度。结论给出最短的支配列表 `D` 和最大的匹配 `M`，满足 `D.length + d ≤ M.length + 2`。`Dom` 要求每个顶点自身被选中或与某个选中顶点相邻。`Mat` 要求匹配中的每一对都是图中的边，且所有端点互不重复。最短支配列表不可能含有重复顶点，因为删除重复项不影响支配性。

## 证明路线

1. **最小度不超过 2。** `one_per_edge` 给出无孤立顶点图的基本支配数上界。此时该界已经足够。
2. **匹配至多漏掉一个顶点。** `nearPerfectAll` 使用计数和覆盖论证，把困难情形归约到三组顶点数与度数参数：$(11,4)$、$(13,4)$、$(19,6)$，再逐一排除。
3. **最大匹配漏掉至少两个顶点。** `allOrderReduction` 表明，如果不等式不成立，就不可能存在满足条件的分隔集。`barrierExists` 再利用匹配边数达到最大这一条件，证明这样的分隔集必然存在，得到矛盾。使用者无需额外提供分隔证书。
4. **取最优值。** [`mo519804`](MO519804Final.lean#L2470) 先给出满足不等式的支配集和匹配。换成最小支配集和最大匹配后，左侧不会变大，右侧不会变小，因此得到最终结论。

## 范围与来源

本项目证明的是原帖的主不等式，不涵盖提问中每一条辅助猜想。证明在 AI 辅助下完成，并在本机通过 Lean 检查。内核验证针对上述形式化命题，不据此主张学术首创性。
