# 奇二次特征：一项负贡献与尚缺的补偿

如果某类 $L$ 函数的零点足够靠近 1，宽弧积分会被它拉低多少？取一列形如 $n=2p^3$ 的偶数，可以把其中一个负项单独算出来。如果没有别的零点项补偿，它的大小与 $n$ 同阶。这是借助[后期快照](../snapshots/99dda518/WideSignedUnconditional.lean)中已验证的核估计所作的**条件性纸笔分析**：不证明这类零点存在，也不是原题的反例。

## 为什么选 $n=2p^3$？

令素数 $p\equiv3\pmod4$ 趋于无穷，取 $n=2p^3$，并考虑 Legendre 特征 $\chi_p=(\cdot/p)$。它是导子为 $p$ 的本原奇二次特征，满足 $\chi_p^{-1}=\chi_p$ 与 $\chi_p(-1)=-1$。这个导子的贡献只可能出现在分母为 $p$ 的倍数的弧上。对充分大的 $p$，窄弧的分母上界 $Q<p$，而 $p\le\lfloor n^{1/3}\rfloor<2p$，所以只剩 $q=p$ 这一组弧，且不会被扣去窄弧。

## 负号从哪里来？

**假设**沿这列素数有实零点 $0<\beta_p<1$，且 $(1-\beta_p)\log p\to c<\infty$。取这个零点的一个重数指标，让它与自身作有序配对，把该项记为 $D_p$。

`MellinKernel.inverse_weight` 给出系数 $\chi_p(-1)|\tau(\chi_p)|^2/\varphi(p)=-p/(p-1)$。高斯和的模平方给出正的大小，负号只来自奇特征的 $\chi_p(-1)=-1$。若是偶特征，同一个因子就取正号。再用 `GlobalModes.all_beta` 给出的硬弧核渐近式，得到

$$
\frac{\Re D_p}{n}
=-\frac{p}{p-1}\,n^{2\beta_p-2} B(\beta_p,\beta_p)+o(1)
\ \longrightarrow\ -e^{-6c}.
$$

因为 $\beta_p\to1$，Beta 因子趋于 $B(1,1)=1$。指数里的 6 来自 $(2\beta_p-2)\log n=-2(1-\beta_p)(3\log p+\log 2)$。这里只算**一个**指标跟自己的配对；零点是实数，不把它的共轭再算一遍。

## 还有什么能补回这笔损失？

**有理模型和混合项不够。** 在 $q=p$ 的弧上，有理模型的系数只有 $1/(p-1)$，随 $p$ 增大趋于零。其余平方自由分母的系数绝对值为 $1/\varphi(q)^2$，非平方自由分母的系数为零。由 `sum_cell_model_re` 与 `mass_loss`，宽窄弧的质量差除以 $n$ 后一致至多 $1+1/n$；对每个固定 $q$，最终还至多为 $q/(2Q)\to0$。平方自由分母的权重加起来是收敛的，因此整个有理模型的实部是 $o(n)$。`Pole.pole_removed` 也已把极点与零点的混合项计入 $o(n)$ 误差。

**其余零点项还有可能补偿。** 令 $R_p=\mathrm{pureZeros}(n)-D_p$，即扣去上述**一个**自配对后的全部零点项。若假设的零点列存在，原题沿**这列**要求

$$
\liminf_{p\to\infty}\frac{\Re R_p}{2p^3}\ \ge\ e^{-6c}.
$$

这就是需要补回的大小。算出一个负项，并不等于算出了总和的符号。现有成果既没有证明这个补偿量能达到，也没有证明它达不到。

## 能不能直接排除这列零点？

- [`FrontierNoSiegelZero`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/16a24cd2e0824bb11d7ccb2b6dd941be9ec04939/lean/Conjectures/Goldbach/FrontierNoSiegelZero.lean) 保证实二次特征的零点离 1 至少有一个固定常数除以对数的距离。这个常数是固定的，仍然允许 $(1-\beta_p)\log p$ 趋向某个更大的有限值。
- [`ZeroRepulsion`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/16a24cd2e0824bb11d7ccb2b6dd941be9ec04939/lean/Conjectures/Goldbach/DigitalMovingAlphabets.lean#L5092) 约束的是**其他**零点，不能据此排除产生这项贡献的零点本身。
- 外部全 Dirichlet $23/24$ 无零定理在数学上足以排除这列趋向 1 的零点。但它不控制 $(7/8,23/24]$，不能代替用来直接推出原题的 `SevenEighths`。

对这个实零点特例，足够的排除条件是：**每个** $A>0$ 都存在 $P(A)$，使上述素数 $p\ge P(A)$ 的每一个实零点都有 $(1-\beta)\log p>A$。这里需要的是“最终超过任意固定常数”，不是“超过某个固定常数”。即使排除了这个特例，也还需要处理原题中其他可能的负贡献。
