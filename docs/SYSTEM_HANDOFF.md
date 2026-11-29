# 阶段交接：已验证的接口与复现方法

截至 2026-11-30，保留后期研究断点 `99dda51883db`。归档只记录原有结果。原题的无条件下界仍未证明，未向研究台提交，亦无权威核验结果。

## 两个提交各验证了什么

| 原研究提交（完整 SHA） | 当时的本地验证 |
|---|---|
| `8276e84c3d09cc80c5425990fab51d9231715dee` | 在锁定环境中完整构建指定模块；以冻结命题原文核对 `Riesz.of_seven_eighths` 的结论类型。`Riesz.full_budget` 无条件成立；`of_seven_eighths` 需要显式的 `SevenEighths` 前提。|
| `99dda51883dbe5c4ef5b2a0bbdff0a66a1775e0f` | 完整构建指定模块；类型检查确认 `of_large_right_log (large_of_rest h)` 与原下界吻合，其中 `h` 是尚缺的剩余能量界。`strip_total` 无条件处理近 1 条带，未把 `h` 作为公理。|

上述抽查声明的 `#print axioms` 结果只列出 `propext`、`Classical.choice` 和 `Quot.sound`。定理参数是定理类型的一部分：这个检查不会为 `SevenEighths` 或 `h` 构造证明。

后期文件还保留带符号路线。`Pole.pole_removed` 在原积分域隔离零点的复平方；`Resonance.product_negligible` 去除一部分非共振配对；`OppositeOrdinates.hard_opposite` 控制高且异号的两个纵坐标。剩余低高度的奇特征配对不能按非负项删除。[奇素数特例](odd-prime-obstruction.md)给出了一项可以精确算出的条件性损失。

## 复现任一快照

1. 准备 [`CGandGameEngineLearner/goldbach-proofs` 的独立副本](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c16478b4c27fe9257f19a85521c6ad0a4a918e52)，检出公共基线 `c16478b4c27fe9257f19a85521c6ad0a4a918e52`。上述两个来源提交相对这个基线都只新增了一个 Lean 文件；它们是原研究提交，不是归档仓库的 Git 历史。
2. 从 [早期](../snapshots/8276e84c/WideSignedUnconditional.lean) 或 [后期](../snapshots/99dda518/WideSignedUnconditional.lean) 中**只选一个**文件，放入该副本的 `lean/Conjectures/Goldbach/WideSignedUnconditional.lean`。两者定义同名模块，不能同时放入同一构建。
3. 使用上游 `lean/lean-toolchain` 和 `lean/lake-manifest.json`。版本为 Lean **4.36.0**（编译器 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`；其余包也按同一 manifest。进入该副本的 `lean/` 目录运行：

```sh
lake env lean --version
lake exe cache get
lake build Conjectures.Goldbach.WideSignedUnconditional
```

保留锁文件，不运行 `lake update`。这里构建的是选定快照及其上游依赖，不是独立验证原题已经解决。

## 何时值得恢复研究

- **能直接推出原题的输入：** 项目受信、可与快照在 Lean 4.36.0 下共同使用的无条件全 Dirichlet $7/8$ 无零定理。它的范围须覆盖所有正模数、所有特征、所有 $\Re s>7/8$，主特征在 $s=1$ 的极点除外。两版均保留了 `Riesz.of_seven_eighths`。此前的[公开讨论](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6069)询问的是这类输入的来源。
- **能重开带符号路线的输入：** 对假设的 $n=2p^3$ 零点列，给出其余零点项**整体**的带符号估计，达到 $\liminf\Re R_p/(2p^3)\ge e^{-6c}$。这只解决该特例的补偿，不直接覆盖所有充分大偶数。
