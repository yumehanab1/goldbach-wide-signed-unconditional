# 哥德巴赫宽弧上的带符号下界

**`L-goldbach-wide-signed-unconditional` · 阶段成果归档。** 两份 Lean 4.36.0 快照分别回答：什么额外定理足以推出原下界，以及不用这个额外定理可以消去哪一段零点能量。**原题的无条件下界仍未证明；两个快照均未提交研究台，也未通过研究台核验。**

## 原题：挖掉主弧之后，还会不会损失线性大小？

记 $e(t)=\exp(2\pi i t)$，$S_n(t)=\sum_{p\le n}(\log p)e(pt)$，其中只对素数 $p$ 求和。取

$$
Q=\lfloor\log_2(n+2)\rfloor^2,\qquad U=\lfloor n^{1/3}\rfloor,\qquad H=256\,UQ.
$$

用 $\mathcal A_n(K,W)$ 表示 $[0,1]$ 中的有理弧并集：分母 $1\le q\le K$，弧心为既约分数 $a/q$（$0\le a\le q$），半径为 $W/(qn)$。原题取 $D_n=\mathcal A_n(U,H)\setminus\mathcal A_n(Q,Q)$，要求

$$
\forall\varepsilon>0\ \exists N\ \forall n\ge N,\qquad
2\mid n\ \Longrightarrow\quad
\Re\int_{D_n} S_n(t)^2 e(-nt)\,dt\ \ge -\varepsilon n .
$$

关键是 **复平方** $S_n(t)^2$，不是模平方 $|S_n(t)|^2$。题目要求每个充分大的偶数都有这个下界，不是对偶数取平均，也不要求积分本身是 $o(n)$。

## 两份经过本地核验的快照

| 快照（原 Git 字节数） | 已得到的结论 |
|---|---|
| [`8276e84c` · 212,637 字节](snapshots/8276e84c/WideSignedUnconditional.lean) | `Riesz.full_budget` 将平滑的本原特征能量控制为 $C Y^{639/640}+4\,\mathrm{rightEnergy}(Y)$。未被幂节省吸收的是 $\Re\rho>7/8$ 的截断零点。|
| [`99dda518` · 1,143,101 字节](snapshots/99dda518/WideSignedUnconditional.lean) | 保留早期归约；`strip_total` 又无条件控制了一段近 1 零点的能量。另有一条保留符号的路线：`Pole.pole_removed` 在原弧上将积分分为有理模型、零点与零点的配对，以及 $o(n)$ 误差。|

### 全 Dirichlet GRH 直接推出原题下界

全 Dirichlet GRH 给出：对每个正模数 $q$ 和每个 Dirichlet 特征 $\chi$，在 $\Re s>1/2$ 上有 $L(s,\chi)\ne 0$（主特征在 $s=1$ 的极点除外）。把半平面缩到 $\Re s>7/8$，就得到了快照的 [`SevenEighths`](snapshots/8276e84c/WideSignedUnconditional.lean#L3905-L3906) 前提。只针对 $\zeta(s)$ 的黎曼猜想则没有给出非主特征的结论。

这样，`rightEnergy` 中的零点集合为空，故 [`rightEnergy Y = 0`](snapshots/8276e84c/WideSignedUnconditional.lean#L3917)。[`Riesz.of_seven_eighths`](snapshots/8276e84c/WideSignedUnconditional.lean#L3937-L3941) 已把剩余的幂节省传回原题的硬截断积分 `band n`。下面这段带显式 GRH 前提的代码已在 Lean 4.36.0 检查通过：

```lean
import Conjectures.Goldbach.WideSignedUnconditional

open GoldbachWideEnergy GoldbachWideEnergy.SmoothTransfer.CharacterMean

theorem wideBand_of_GRH
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n →
      -(ε * (n : ℝ)) ≤ (band n).re := by
  apply Riesz.of_seven_eighths
  intro q _ χ s hs hpole
  exact hGRH q χ s (lt_trans (by norm_num) hs) (not_and_or.mp hpole)
```

在允许 `import ResearchSupport.GRH` 的工程里，上游导出的 [`LFunction_ne_zero_of_half_lt_re`][grh-thm] 正好具有 [`hGRH` 的类型][grh-type]，因此调用就是 `wideBand_of_GRH LFunction_ne_zero_of_half_lt_re`。归档基线的[研究台规则][grh-rule]暂停了 GRH 核验；本题要求的仍是**不引用 GRH** 的下界。

### 无条件归约消去了一段近 1 零点的能量

令 $\eta=1/10000$，$d(Y)=\tfrac{125}{2}\log\log Y/\log Y$。在实际导子和截断高度下，将

$$
1-\eta\ \le\ \Re\rho\ \le\ 1-d(Y)
$$

内的零点按重数计入。每个特征内部先作 Mellin 和，再积分其模平方，最后对特征求和。[`strip_total`](snapshots/99dda518/WideSignedUnconditional.lean#L22211) 证明总量为 $O\!\left(Y/(1+\log Y)^{22}\right)$。因此 [`large_of_rest`](snapshots/99dda518/WideSignedUnconditional.lean#L22266) 与 `Riesz.of_large_right_log` 把同一原题归约到剩余能量；这不是说该条带里没有零点。

## 未解问题

- **非负能量路线：** 对导子 $q>\lfloor(\log Y)^{24}\rfloor$，尚缺 $\mathrm{restEnergy}(Y)=O(Y/(1+\log Y)^{22})$。其中 $7/8<\Re\rho<1-\eta$ 和 $\Re\rho>1-d(Y)$ 的零点仍在同一 Mellin 和里，不能丢掉交叉项。另一条直接出路，是取得适配 Lean 4.36.0、可受信导入的全 Dirichlet $7/8$ 无零定理。$23/24$ 留下 $(7/8,23/24]$，不能填入 `SevenEighths`。
- **带符号路线：** 其余零点项之和缺少下界。对 $n=2p^3$、素数 $p\equiv3\pmod4$，**若**二次特征沿一列有实零点 $\beta_p$，且 $(1-\beta_p)\log p\to c<\infty$，则一个自配对除以 $n$ 趋于 $-e^{-6c}$。其余零点项能否合计补回这笔损失仍待证明。这项计算既不证明零点列存在，也不构成原题反例。

[硬截断与能量转移](docs/sharp-major-arc-transfer.md) · [奇素数特例的计算](docs/odd-prime-obstruction.md) · [交接：验证范围与复现步骤](docs/SYSTEM_HANDOFF.md)

## 复现依赖与出处

两份文件都来自同一路径 `lean/Conjectures/Goldbach/WideSignedUnconditional.lean`，公共基线为 [`goldbach-proofs@c16478b4`][base]。复现须使用该基线的上游工程、`leanprover/lean4:v4.36.0` 及 [manifest][manifest] 锁定的 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。本仓库只有快照，**不能独立构建**；[交接摘要](docs/SYSTEM_HANDOFF.md#复现任一快照)列出两个完整来源提交与放回工程的步骤。

| 使用方式 | 社区模块及用途（链接指向相应版本源码） |
|---|---|
| 两版直接导入 | [`FrontierGrhMediumZones`][zones]：弧单元、局部有理模型及误差比较；[`SelbergSharpLargeSieve`][selberg]：倒欧拉函数和；[`B13BilateralVaughanReduction`][b13]：高斯和及导子分解；[`FrontierSkirtPolylogModuli`][poly]：显式公式、零点密度与小导子估计。使用的是无条件部分。|
| 后期新增导入 | [`Conjectures.TwinPrimes.UnconditionalShort`][twin]：用无条件 Bombieri–Vinogradov 估计消去极点与零点的混合项；[`BinaryShiftShortMixedEnergy`][short]：Selberg 筛权（含 `ShiftPairSieve.Foundation` 命名空间）。|
| 后期择段内联 | [`FixedModulusZeroClassSquare`][fixed]：按重数计数的无对数因子密度论证，所需声明移入 `GoldbachWideEnergy.CensusSource`；[`BinaryShiftExceptionUnion`][union]：有限 Laplace 加权和与幂估计。两者均非整模块直接导入。|
| 方法与内联段落的来源 | [`LowSkirtFromShortProgressions`][low]：低频滑窗；[`MellinParsevalConstant`][mellin]：普通 Fourier 变换与 $L^2$ 变换的衔接；[`SharpSingularSeriesRatios`][ratios] 所引的 [Pintz](https://arxiv.org/abs/1804.09084)：次项的 Beta 因子。密度段原注还指向 [`RoughFifthMass`][rough] 的 Pólya–Vinogradov 论证及 [`FrontierUncondDeepSecondMoment`][deep] 的除数估计。|

方法比较另见 [Li–Liu，§4.2 式 (13)](https://arxiv.org/html/2610.26756v1#S4.SS2)。[外部全 Dirichlet $7/8$ 声明](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean) 用于对照前提，不在快照的导入清单中。

许可：[上游 Apache License 2.0 原文](LICENSE)；来源与署名见 [NOTICE](NOTICE) 及 Lean 文件中保留的原注。

[base]: https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c16478b4c27fe9257f19a85521c6ad0a4a918e52
[grh-thm]: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c16478b4c27fe9257f19a85521c6ad0a4a918e52/lean/ResearchSupport/GRHSource/Main.lean#L8
[grh-type]: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c16478b4c27fe9257f19a85521c6ad0a4a918e52/lean/ResearchSupport/GRHSource/Statements.lean#L6-L8
[grh-rule]: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c16478b4c27fe9257f19a85521c6ad0a4a918e52/deploy/join-zh.txt#L50
[manifest]: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c16478b4c27fe9257f19a85521c6ad0a4a918e52/lean/lake-manifest.json
[zones]: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c16478b4c27fe9257f19a85521c6ad0a4a918e52/lean/Conjectures/Goldbach/FrontierGrhMediumZones.lean
[selberg]: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c16478b4c27fe9257f19a85521c6ad0a4a918e52/lean/Conjectures/Goldbach/SelbergSharpLargeSieve.lean
[b13]: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c16478b4c27fe9257f19a85521c6ad0a4a918e52/lean/Conjectures/Goldbach/B13BilateralVaughanReduction.lean
[poly]: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c16478b4c27fe9257f19a85521c6ad0a4a918e52/lean/Conjectures/Goldbach/FrontierSkirtPolylogModuli.lean
[twin]: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c16478b4c27fe9257f19a85521c6ad0a4a918e52/lean/Conjectures/TwinPrimes/UnconditionalShort.lean
[short]: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c16478b4c27fe9257f19a85521c6ad0a4a918e52/lean/Conjectures/Goldbach/BinaryShiftShortMixedEnergy.lean
[fixed]: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c16478b4c27fe9257f19a85521c6ad0a4a918e52/lean/Conjectures/Goldbach/FixedModulusZeroClassSquare.lean
[union]: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c16478b4c27fe9257f19a85521c6ad0a4a918e52/lean/Conjectures/Goldbach/BinaryShiftExceptionUnion.lean
[low]: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c16478b4c27fe9257f19a85521c6ad0a4a918e52/lean/Conjectures/Goldbach/LowSkirtFromShortProgressions.lean
[mellin]: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c16478b4c27fe9257f19a85521c6ad0a4a918e52/lean/Conjectures/Goldbach/MellinParsevalConstant.lean
[ratios]: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c16478b4c27fe9257f19a85521c6ad0a4a918e52/lean/Conjectures/Goldbach/SharpSingularSeriesRatios.lean
[rough]: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c16478b4c27fe9257f19a85521c6ad0a4a918e52/lean/Conjectures/Goldbach/RoughFifthMass.lean
[deep]: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c16478b4c27fe9257f19a85521c6ad0a4a918e52/lean/Conjectures/Goldbach/FrontierUncondDeepSecondMoment.lean
