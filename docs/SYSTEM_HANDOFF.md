# 阶段交接：验证记录与复现指南

**本次研究已经归档，原题的无条件下界没有证明。** 两份 Lean 快照都在本地构建过，但没有向研究台提交证明，也没有研究台的核验结果。最后一个本地研究断点是 `99dda51883db`。

2026-11-30，研究台客户端确认未完成的认领已通过 `release abandoned` 归还。[Discussion #6069 的交接评论](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6069#discussioncomment-20006971)记录了当时的思路、失败的尝试和还缺的估计。下面区分哪些结果已由 Lean 检查，哪些仍需要额外的数学论证。

## 两份快照各验证了什么？

| 原研究提交（完整 SHA） | 本地验证的内容与边界 |
|---|---|
| `8276e84c3d09cc80c5425990fab51d9231715dee` | 在锁定版本下完整构建指定模块。`Riesz.full_budget` 是无条件的误差界；`Riesz.of_seven_eighths` 的结论与原题的冻结命题吻合，但必须先给出 `SevenEighths` 的证明。 |
| `99dda51883dbe5c4ef5b2a0bbdff0a66a1775e0f` | 完整构建指定模块。`strip_total` 无条件估计了一段近 1 零点的能量。Lean 确认 `of_large_right_log (large_of_rest h)` 能推出原下界；`h` 是尚缺的剩余能量界，既没有被证明，也没有被设为公理。 |

对上述相关声明抽查 `#print axioms`，结果只列出 `propext`、`Classical.choice` 和 `Quot.sound`。**“只用标准公理”不等于“定理没有前提”。** Lean 检查的是从 `SevenEighths` 或 `h` 推到结论的过程，不会替调用者证明这些前提。

后期快照还保留了直接追踪符号的路线：`Pole.pole_removed` 在原积分域隔离零点场的复平方，`Resonance.product_negligible` 证明一部分非共振配对可忽略，`OppositeOrdinates.hard_opposite` 控制两个纵坐标都很大、符号相反的单个配对。低高度奇特征的配对不能一概当成非负项删掉。[奇素数特例](odd-prime-obstruction.md)说明在什么假设下会出现一个确定的负项，以及其他项需要补回多大的量。

2026-11-30，归档提交 [`02495b6`](https://github.com/yumehanab1/goldbach-wide-signed-unconditional/commit/02495b621d0ab1361617087b1d96463a8943f4c5) 补充了 [GRH 的条件推论](../README.md#全-dirichlet-grh-直接推出原题下界)。`wideBand_of_GRH` 已用后期快照的编译产物在 Lean 4.36.0 中检查，并与基线的 `DirichletLNonvanishingRightOfHalf` 声明核对了实参类型；这次没有重建可选的 `ResearchSupport.GRH` 模块。这是认领结束后的文档更新，不是研究台裁决。

## 复现任一快照

归档只保存了源文件快照，**不能独立构建**。请先准备上游工程，再放入要检查的那一版。

1. 准备 [`CGandGameEngineLearner/goldbach-proofs` 的独立副本](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c16478b4c27fe9257f19a85521c6ad0a4a918e52)，检出公共基线 `c16478b4c27fe9257f19a85521c6ad0a4a918e52`。表中的两个提交是原研究分支的提交，不在本归档仓库的 Git 历史中；它们各自相对这个基线只新增了一个 Lean 文件。
2. 从[早期快照](../snapshots/8276e84c/WideSignedUnconditional.lean)和[后期快照](../snapshots/99dda518/WideSignedUnconditional.lean)中**只选一个**，复制到独立副本的 `lean/Conjectures/Goldbach/WideSignedUnconditional.lean`。它们实现同名模块，不能同时放入同一构建。
3. 使用上游 `lean/lean-toolchain` 和 `lean/lake-manifest.json` 锁定的版本：Lean **4.36.0**（编译器 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，其余依赖也按同一 manifest。进入该副本的 `lean/` 目录，依次核对版本、获取缓存，再构建选定的快照：

```sh
lake env lean --version
lake exe cache get
lake build Conjectures.Goldbach.WideSignedUnconditional
```

保留锁文件，不运行 `lake update`。构建成功只说明该快照及其依赖通过了检查，不表示原题已经解决。

## 给接手者的两个切入点

- **补齐可直接推出原题的前提。** 如果能找到与快照在 Lean 4.36.0 下兼容、且允许在项目受信环境中导入的无条件全 Dirichlet $7/8$ 无零定理，就能用已有的 `Riesz.of_seven_eighths`。这一定理必须覆盖所有正模数、所有特征及所有 $\Re s>7/8$ 的点，主特征在 $s=1$ 的极点除外。两版都保留了这个归约。[公开讨论](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6069)询问的正是这种算术输入。
- **先弄清带符号特例中的补偿。** 对假设的 $n=2p^3$ 零点列，估计其余零点项的**整体**带符号贡献，看能否证明 $\liminf\Re R_p/(2p^3)\ge e^{-6c}$。即使做到这一点，也只解决了这一族偶数上的补偿，还不是所有充分大偶数的证明。
