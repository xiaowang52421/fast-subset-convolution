# Project B · Lean 4

**王祎慜（xiaowang5242）** · 6.3 Astra Algorithm Research · AI-assisted

This directory checks selected algebraic, counting and asymptotic lemmas in the manuscript. It does not formalize the whole algorithm or certify its global operation count.

## 复现

使用 Lean 4.36.0。库依赖固定到 [mathlib4 的指定提交](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)，其 lean-toolchain 与本项目一致。有 Elan 和 Python 3 的机器可从本目录运行

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env python ../verification/check_lean.py
```

前三条用于取得依赖并常规构建。最后一条在单独临时目录中重新编译项目所有模块，检查具名引理及定理清单与公理报告。已有同版本依赖时可在设好 LEAN_PATH、能直接调用 lean 的环境中运行 `python ../verification/check_lean.py`。本次实际使用后者，复用依赖的已编译对象，没有复用本项目的对象文件。没有声称从网络重新构建了 mathlib。

[本次逐项结果](../verification/lean.txt)包括版本、模块顺序和每条声明的公理。审计脚本检查是否只出现 Lean 标准的 `propext`、`Classical.choice` 和 `Quot.sound`。以 Lean 内核的逐声明检查为准。

## 证明范围

| 模块 | 所证内容 | 仍由论文说明的前提或工作 |
| --- | --- | --- |
| [Rank](ProjectB/Rank.lean) | 任意结合环的完整分秩恒等式 `ranked_exact` | 电路的规模及生成 |
| [Integral](ProjectB/Integral.lean) | 清分母的边、2 与 3 幂的整系数拼接、双伴随恢复 | 整个图的分母上界与矩阵参数 |
| [Interpolation](ProjectB/Interpolation.lean) · [Certificate](ProjectB/Certificate.lean) · [LocalUnit](ProjectB/LocalUnit.lean) | 补集多项式同余、模单位差下的统一证书、幂次商环单位差、逐素数提升、所有接收集合的统一修正 | 指定各素数处的数字多项式、首一模多项式及映射条件。未形式化 CRT 制表器的存在与时间 |
| [Bands](ProjectB/Bands.lean) · [Scan](ProjectB/Scan.lean) | 分层超额求和、确定性命中、两次张量扫描与线性恢复 | 实阈值的取整界、尾概率、批处理控制 |
| [Shear](ProjectB/Shear.lean) | 两次乘法交换子与幂等元隔离 | 具体二、三进制基矩阵见符号程序 |
| [Skew](ProjectB/Skew.lean) · [Clock](ProjectB/Clock.lean) | 扭曲二项展开、整分圆环特化、加法门与乘法门的时钟恒等式 | 任意共享有向无环图的编译器及行数 |
| [Repair](ProjectB/Repair.lean) | 二、三进制二阶消失，给定左逆后的全行修复 | 频率型集合、左逆的具体生成及路由 |
| [Cover](ProjectB/Cover.lean) | 按差异位置计色、存在一轮足量命中、轮数上界和唯一归属，求和得 $3^L$ | 逐位条件期望、端点及中间操作的程序与费用 |
| [Deformation](ProjectB/Deformation.lean) | 真实降幂记录等于总降幅的充要条件，以及至多 $Q$ 个元素的幺半群中每个元素的 $Q!$ 次幂均幂等 | 升根、通用截断映射、自由分裂代数、分量 CRT 与总运算界 |
| [Overlap](ProjectB/Overlap.lean) | 按交集大小任意右乘权重的 Möbius 恒等式，允许非交换系数 | 高效权重卷积、二次扩环与异或换基 |
| [Recurrence](ProjectB/Recurrence.lean) · [Dense](ProjectB/Dense.lean) | 归一化递推的几何累加和固定程序的次幂损失 | 从真实电路推到该标量递推、那里的固定常数 |
| [Flags](ProjectB/Flags.lean) · [Moments](ProjectB/Moments.lean) | 三态矩阵单位拼接、去标、整商增量与分秩二项式矩 | 寄存器的全局布局、短步费用与窗恢复算法 |
| [Pascal](ProjectB/Pascal.lean) · [Combined](ProjectB/Combined.lean) | 连续节点二项式矩阵行列式为 1，选择器、升秩与 zeta 换序及全局合并公式 `packed_row` | 这里用同一选择器的非负上标实现，预制和扫描的代价由正文核算 |
| [Transfer](ProjectB/Transfer.lean) | 非交换系数矩阵上的私有阶数恢复与重复祖先的交换子选择 | 系数树路径的编译及体积计数 |
| [Ball](ProjectB/Ball.lean) | 任意向下封闭族的异或平移子阵行列式的精确符号及绝对值为 1 | 给定包含关系的线性扩张和向下封闭性。编码秩比较及渐近尾界由附录 C 给出 |
| [Bucket](ProjectB/Bucket.lean) · [Padding](ProjectB/Padding.lean) | 网格每 $K$ 步至少翻倍，真阶数不超过 $u$ 的单项式在 $K$ 层内的形式次数不超过 $4u$，补恒等边的循环矩阵及势差为 1 的去标交换子 | 按树组成整个仿射矩阵、分圆局部置换和行预算由附录 D 证明 |

### 归一化说明

项目包括 24 个模块、124 条具名引理和定理。`Dense.close_normalized` 核对主定理所用的 $\sqrt{\log x}$ 势函数。`Recurrence.close_normalized` 保留较早的自然对数势函数 $\sqrt{\log x\log\log x}$。对足够大的参数，两者分别与论文加平移、以 2 为底的势函数相差常数因子。有限基例用固定倍率归一，保证小规模直接分支满足给定前提。将一次递推的加法项吸收进固定系数后，若子问题的对数长度至多为父问题的 $r^2$ 倍且 $0\le r<1$，总指数系数从 $A$ 增至 $A/(1-r)$。函数 $T$ 在量化 $\varepsilon$ 之前已经固定。

The theorem on the recurrence is conditional on its explicit scalar inequalities. The machine proofs never treat finite computations as asymptotic bounds.
