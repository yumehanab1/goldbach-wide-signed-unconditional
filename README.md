# 哥德巴赫宽弧上的带符号下界

这是研究台引理 `L-goldbach-wide-signed-unconditional` 的阶段成果归档。它研究的是哥德巴赫圆法中的一项误差，不是哥德巴赫猜想的完整证明。

- **题目问什么？** 在圆法积分里，去掉标准主弧后，扩宽区域里剩下的部分会不会把结果拉低一个与目标偶数 $n$ 同量级的量？
- **已经证明什么？** Lean 验证了这样的推论：只要所有 Dirichlet $L$ 函数在 $\Re s>7/8$ 的半平面无零点（排除主特征的极点），原下界就成立。全 Dirichlet GRH 提供更强的结论；单独的黎曼猜想不够。
- **为什么停在这里？** 不用这个无零区前提，也能控制若干类误差，但剩余零点的总贡献还没有所需的下界。**原题的无条件下界仍未证明，两份快照均未提交研究台，也没有研究台核验结果。** 本次认领已归还，细节见[交接记录](docs/SYSTEM_HANDOFF.md)。

## 原题：去掉主弧后，剩余积分会有多负？

圆法把素数配对的计数写成频率积分。靠近小分母分数（如 1/2、1/3）的频率上，素数和有较清楚的结构。这些分数周围的小区间叫**主弧**。扩宽弧不仅加宽区间，也把分母更大的分数纳进来。本题只看扩宽弧中**不属于原主弧**的部分。

这里算的是带相位的**复平方**，不是总为非负的模平方。因此积分的实部可以为正，也可以为负。题目只限制净亏损：即使结果是负的，亏损除以 $n$ 后也应当随偶数 $n$ 增大而趋于零。

严格地说，记 $e(t)=\exp(2\pi i t)$，$S_n(t)=\sum_{p\le n}(\log p)e(pt)$，其中只对素数 $p$ 求和。取

$$
Q=\lfloor\log_2(n+2)\rfloor^2,\qquad U=\lfloor n^{1/3}\rfloor,\qquad H=256\,UQ.
$$

用 $\mathcal A_n(K,W)$ 表示 $[0,1]$ 中的有理弧并集：分母 $1\le q\le K$，弧心为既约分数 $a/q$（$0\le a\le q$），半径为 $W/(qn)$。原题取 $D_n=\mathcal A_n(U,H)\setminus\mathcal A_n(Q,Q)$，要求

$$
\forall\varepsilon>0\ \exists N\ \forall n\ge N,\qquad
2\mid n\ \Longrightarrow\quad
\Re\int_{D_n} S_n(t)^2 e(-nt)\,dt\ \ge -\varepsilon n .
$$

无论 $\varepsilon$ 取得多小，这个下界都必须对每一个足够大的偶数成立，不是对偶数取平均。它也没有要求积分本身是 $o(n)$：大的正贡献不违反题意。式中的 $S_n(t)^2$ 不能换成 $|S_n(t)|^2$。

## 两份经过本地核验的快照

| 快照（原 Git 字节数） | 本地核验过的进展 | 还缺什么 |
|---|---|---|
| [`8276e84c` · 212,637 字节](snapshots/8276e84c/WideSignedUnconditional.lean) | `Riesz.full_budget` 将平滑的本原特征能量上界压到 $C Y^{639/640}+4\,\mathrm{rightEnergy}(Y)$。 | `rightEnergy` 中仍有 $\Re\rho>7/8$ 的截断零点。若这一项为零，前一项的幂节省就够用。 |
| [`99dda518` · 1,143,101 字节](snapshots/99dda518/WideSignedUnconditional.lean) | 保留早期归约。`strip_total` 无条件控制了一段近 1 零点的能量；`Pole.pole_removed` 另给出一条保留符号的分解。 | 能量路线还有两段零点未估；保留符号的路线缺少余项之和的下界。 |

两条路线从同一个积分出发。一条用**非负的平方误差**衡量近似有多准，便于逐块求上界；另一条直接追踪**哪些项为正、哪些项为负**，希望利用相消得到下界。两者都没有把剩余项自动视为零。

### 全 Dirichlet GRH 直接推出原题下界

早期快照把误差中未控制的部分集中到了 $\Re\rho>7/8$。因此真正需要的只是该半平面无零点。全 Dirichlet GRH 给出更强的结论：对每个正模数 $q$ 和每个 Dirichlet 特征 $\chi$，在 $\Re s>1/2$ 上有 $L(s,\chi)\ne 0$（主特征在 $s=1$ 的极点除外）。这就满足了快照的 [`SevenEighths`](snapshots/8276e84c/WideSignedUnconditional.lean#L3905-L3906) 前提。只针对 $\zeta(s)$ 的黎曼猜想并不管非主特征，所以不能代替它。

在这个前提下，`rightEnergy` 对应的零点集合为空，故 [`rightEnergy Y = 0`](snapshots/8276e84c/WideSignedUnconditional.lean#L3917)。[`Riesz.of_seven_eighths`](snapshots/8276e84c/WideSignedUnconditional.lean#L3937-L3941) 再把已得到的幂节省传回原题的硬截断积分 `band n`。以下代码已在 Lean 4.36.0 上类型检查通过；`hGRH` 是显式的定理前提，不是这段代码证明的结论。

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

在允许 `import ResearchSupport.GRH` 的工程里，上游 [`LFunction_ne_zero_of_half_lt_re`][grh-thm] 的[声明类型][grh-type]与 `hGRH` 一致，对应调用是 `wideBand_of_GRH LFunction_ne_zero_of_half_lt_re`。这里仅核对了条件推论和接口类型，没有重建可选 GRH 模块。归档基线的[研究台规则][grh-rule]暂停了 GRH 核验，所以上述推论不是在当时规则下可直接提交的无条件证明。

### 无条件归约消去了一段近 1 零点的能量

**非负能量路线。** 实部越接近 1 的零点，随尺度 $Y$ 增大时，其权重越难压低。后期快照先处理其中一段。令 $\eta=1/10000$，$d(Y)=\tfrac{125}{2}\log\log Y/\log Y$，所处理的范围是

$$
1-\eta\ \le\ \Re\rho\ \le\ 1-d(Y).
$$

在各导子实际使用的截断高度内，按重数收集这段零点：对每个特征先把对应的 Mellin 项加起来，再积分其模平方，最后对特征求和。[`strip_total`](snapshots/99dda518/WideSignedUnconditional.lean#L22211) 证明总量为 $O\!\left(Y/(1+\log Y)^{22}\right)$。这个上界已足够让 [`large_of_rest`](snapshots/99dda518/WideSignedUnconditional.lean#L22266) 和 `Riesz.of_large_right_log` 把原题归约到剩余能量。**控制的是整段零点的总影响，并非证明这段没有零点。**

**带符号路线。** `Pole.pole_removed` 将原积分分成有理模型和零点两两配对，模型与零点之间的混合项已计入 $o(n)$ 误差。`Resonance.product_negligible` 进一步控制了一部分非共振配对；`OppositeOrdinates.hard_opposite` 给出了单个高、异号纵坐标配对的估计。这些步骤缩小了需要估计的范围，但不保证剩余配对的实部非负。

## 未解问题

- **非负能量路线：** 对导子 $q>\lfloor(\log Y)^{24}\rfloor$，尚缺 $\mathrm{restEnergy}(Y)=O(Y/(1+\log Y)^{22})$。它保留 $7/8<\Re\rho<1-\eta$ 和 $\Re\rho>1-d(Y)$ 两段。两段在同一个 Mellin 和里，取模平方时会产生交叉项，不能把它们当成互不相干的两笔能量。如果能取得适配 Lean 4.36.0、可受信导入的全 Dirichlet $7/8$ 无零定理，也可以直接完成较早的路线。$23/24$ 的无零区仍留下 $(7/8,23/24]$，不能填入 `SevenEighths`。
- **带符号路线：** 需给剩余零点配对的**总和**一个下界。一个压力测试是取 $n=2p^3$，其中 $p\equiv3\pmod4$ 是素数。**若**二次特征沿一列有实零点 $\beta_p$，且 $(1-\beta_p)\log p\to c<\infty$，一个自配对除以 $n$ 就趋于 $-e^{-6c}$。这是一项不会随 $n$ 增大而相对消失的负贡献；能否被其余项补回仍待证明。这个计算既不证明这样的零点列存在，也不是原题的反例。

进一步阅读：[硬截断与能量转移](docs/sharp-major-arc-transfer.md) · [奇素数特例的计算](docs/odd-prime-obstruction.md) · [交接：验证范围与复现步骤](docs/SYSTEM_HANDOFF.md)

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
