# 从硬弧积分到右侧零点能量

[早期快照](../snapshots/8276e84c/WideSignedUnconditional.lean) 用非负能量估计处理[原题](../README.md)中的带符号积分。两者并不相等：传递的是一个足以推出原下界的误差界。下面的 $n$ 始终是原题的偶数目标，$Y$ 是分块后的尺度。

## 为什么平滑估计能用于原来的硬截断？

1. **保留有理主项。** 在原弧的互不相交单元上，用有理模型 $M$ 逼近素数和 $S_n$。`band_error` 比较两个**复平方**的积分。利用 Parseval 给出的 $O(n(1+\log n))$ 总能量，若各单元的 $\int|S_n-M|^2$ 之和是 $o(n/(1+\log n))$，则 `of_energy` 给出原下界。有理模型的实部下界来自原来的弧，而不是在更大区域上换来的主项。
2. **同一弧心做频率平移。** 将 $0,\ldots,n$ 分为尺度 $Y=4\cdot 2^j$ 的块，保留末块在 $n+1$ 的截断。用有限傅里叶级数表示区间掩码；保留频率引起的平移同时作用在素数和与模型上，舍弃频率由离散 Parseval 控制。大块平移后仍落在同一弧心的比较弧上，小块单独用总能量估计。比较分母上界 $P=Y^{11/30}$ 不改变原题的 $U=\lfloor n^{1/3}\rfloor$。
3. **转为本原特征的平均。** 对既约分子作特征展开，按导子归并非本原提升，利用高斯和与 Parseval 控制权重；再把素数权换为 von Mangoldt 权 $\Lambda$，单估素数幂。于是只需对固定平滑权下的本原扭和能量 `vmMass` 取得幂节省。这里借用的是 [Li–Liu 的平方误差问题](https://arxiv.org/html/2610.26756v1#S4.SS2)，不是把其带符号结论直接缩到较小区域。

## `7/8` 前提究竟用在哪里？

有限高度的 Riesz 显式公式把扭和写成 Mellin 零点和；主特征的离散项单独处理。分部积分降低截断高度，Plancherel 与 Montgomery 族密度界控制 $1/2\le\Re\rho\le7/8$ 的能量。`Riesz.full_budget` 给出，对充分大的 $Y$ 和所选定的固定权 $w$，

$$
\mathrm{vmMass}(Y,w)\ \le\ C Y^{639/640}+4\,\mathrm{rightEnergy}(Y).
$$

这条不等式本身**无条件**。`rightEnergy` 保留实际导子所对应高度内的 $\Re\rho>7/8$ 零点，含单独计入的 $\zeta$ 项。若 `SevenEighths` 成立，则这些零点集合为空，`rightEnergy_vanishes` 给出零能量。`Riesz.of_seven_eighths` 正是在这里使用额外前提，再把 $Y^{639/640}$ 的节省传回全部充分大偶数。

## 后期快照还需要估计哪些零点？

[后期快照](../snapshots/99dda518/WideSignedUnconditional.lean) 先用 `remove_polylog` 处理 $\zeta$ 与导子不超过 $\lfloor(\log Y)^{24}\rfloor$ 的贡献。对剩余导子，`of_large_right_log` 只需 22 次对数节省，不再要求固定幂节省。

设 $\ell(Y)=1+\log Y$、$\eta=10^{-4}$、$d(Y)=\frac{125}{2}\log\log Y/\log Y$。在每个导子块的实际高度和比较弧上，`strip_total` 把 $1-\eta\le\Re\rho\le1-d(Y)$ 的族能量估为 $O(Y/\ell(Y)^{22})$。做法是按重数使用无对数因子的零点密度界，再作有限加权求和；没有把“零点个数有界”当成“零点不存在”。

将每个特征的 Mellin 和写成条带部分 $u$ 与其余部分 $v$，利用 $|u+v|^2\le2(|u|^2+|v|^2)$ 即可移除已估计的部分。`large_of_rest` 的前提仍是 $\mathrm{restEnergy}(Y)\,\ell(Y)^{22}\le A Y$ 对所有充分大的 $Y$ 成立。这里 $v$ 同时含中右段和最右端，$|v|^2$ 内部的交叉项尚在。**该前提没有在快照中证明。**
