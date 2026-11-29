# 奇二次特征：一项负贡献与尚缺的补偿

这是用[后期快照](../snapshots/99dda518/WideSignedUnconditional.lean)中已验证的核估计所作的**条件性纸笔分析**。它检验现有估计能否排除线性损失，不是零点存在性定理，也不是哥德巴赫引理的反例。

## 为什么只有一个分母能出现这个零点？

取趋于无穷的素数 $p\equiv3\pmod4$，令 $n=2p^3$，取 Legendre 特征 $\chi_p=(\cdot/p)$。它是导子为 $p$ 的本原奇二次特征，满足 $\chi_p^{-1}=\chi_p$。充分大时，窄弧的分母上界 $Q<p$，而 $p\le\lfloor n^{1/3}\rfloor<2p$：宽弧中只有 $q=p$ 这一行能容纳这个导子，且不扣除窄弧。

**现在加上假设：** 沿这列素数存在实零点 $0<\beta_p<1$，满足 $(1-\beta_p)\log p\to c<\infty$。取一个零点重数指标与自身作有序配对，记该项为 $D_p$。由 `MellinKernel.inverse_weight`，其系数为 $\chi_p(-1)|\tau(\chi_p)|^2/\varphi(p)=-p/(p-1)$。`GlobalModes.all_beta` 给出硬弧核的渐近式，故

$$
\frac{\Re D_p}{n}
=-\frac{p}{p-1}\,n^{2\beta_p-2} B(\beta_p,\beta_p)+o(1)
\ \longrightarrow\ -e^{-6c}.
$$

因为 $\beta_p\to1$，Beta 因子趋于 $B(1,1)=1$；指数中的 6 来自 $(2\beta_p-2)\log n=-2(1-\beta_p)(3\log p+\log 2)$。这是**一个**指标的自配对，不把实零点的共轭再数一遍。

## 余下的零点项需要给出多大下界？

有理模型不能在这列上补回该项：$q=p$ 行的有理系数只有 $1/(p-1)$。其余平方自由分母的系数绝对值为 $1/\varphi(q)^2$，非平方自由分母系数为零。由 `sum_cell_model_re` 与 `mass_loss`，弧质量差除以 $n$ 一致至多 $1+1/n$，对每个固定 $q$ 最终至多 $q/(2Q)\to0$。平方自由权的总和收敛，所以整个有理模型的实部是 $o(n)$。`Pole.pole_removed` 已将极点与零点的混合项计入 $o(n)$ 误差。

令 $R_p=\mathrm{pureZeros}(n)-D_p$，即扣去上述**一个**自配对后的全部零点项。若假设的零点列存在，原题沿**这列**要求

$$
\liminf_{p\to\infty}\frac{\Re R_p}{2p^3}\ \ge\ e^{-6c}.
$$

单个负项并不决定这个总和的符号。现有成果没有证明上述补偿，也没有证明其不可能。[`FrontierNoSiegelZero`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/16a24cd2e0824bb11d7ccb2b6dd941be9ec04939/lean/Conjectures/Goldbach/FrontierNoSiegelZero.lean) 给实二次特征的是固定常数除以对数的间隙；[`ZeroRepulsion`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/16a24cd2e0824bb11d7ccb2b6dd941be9ec04939/lean/Conjectures/Goldbach/DigitalMovingAlphabets.lean#L5092) 约束的是其他零点。两者都不能据此排除所有有限 $c$。

对这族实零点，足够的排除条件是：**每个** $A>0$ 都存在 $P(A)$，使上述素数 $p\ge P(A)$ 的每一个实零点都有 $(1-\beta)\log p>A$。外部全 Dirichlet $23/24$ 无零定理在数学上足以排除这一列，却不覆盖 $(7/8,23/24]$；它与可直接推出原下界的 `SevenEighths` 不是同一前提。
