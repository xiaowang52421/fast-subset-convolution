# 任意交换环上的快速子集卷积

**王祎慜（xiaowang5242）** · 6.3 Astra Algorithm Research · Project B · AI-assisted

[中文研究报告](pdf/ProjectB-zh.pdf) · [中文数学证明](pdf/Proof-zh.pdf) · [English manuscript](pdf/Astra-Subset-Convolution.pdf) · [论文源码](paper/)

[研究稿 2026-12-27.1](https://github.com/xiaowang52421/fast-subset-convolution/tree/2026-12-27.1) · [SHA-256 清单](SHA256SUMS) · [文献与版本](Docs/literature.md) · [引用](CITATION.cff) · [BibTeX](CITATION.bib) · [版权](COPYRIGHT.md)

给定定义在 $n$ 元集合的所有子集上的两张表 $f,g$，一次求出全部 $2^n$ 个值

$$
h(S)=\sum_{T\subseteq S} f(T)g(S\setminus T).
$$

**研究稿第 1 版，尚未经过外部同行评审。** 文章给出一个确定性构造。在任意有单位交换环上，包括任意合数模数和含非零幂零元的环，所需的加、减、乘次数为

$$
2^n (1+n)\,2^{O\left(\sqrt{\log(2+n)}\right)}
=2^n n^{1+o(1)}.
$$

整个构造保持 $f$ 与 $g$ 的乘法次序，因此也适用于有单位结合环。系数从单位元生成，不在输入环中做除法。在能容纳全部地址的 $O(n+1)$ 位字模型上，控制工作另计，满足同阶上界。对一般抽象环，元素的位表示和运算代价需要单独指定。

## 结果与边界

令 $N=2^n$。全输入、稠密变换和盒乘使用上面的显式余项。短步和窄窗使用 $2^{O(\sqrt{\log(2+n)\log\log(4+n)})}$ 或更小余项。

| 目标 | 研究稿的结论 | 阅读位置 |
| --- | --- | --- |
| 所有输入，全部输出 | 单一算法，$N n^{1+o(1)}$ 次环运算 | §1–7 |
| 每个固定素数基数 $p$ 的 $k$ 位 Fourier 变换 | $\mathbb Z[1/p,\zeta_p]$ 上 $p^k\sqrt{1+k}\,2^{O_p(\sqrt{\log(2+k)})}$ | §4–7 |
| 只算两个输入都参与的乘法 | 整数双线性公式长至多 $Nn\,2^{O(\log^* n)}$ | §2–3 |
| 单步升秩、超立方体邻接矩阵乘向量 | $N n^{1-1/\sqrt2+o(1)}$ | §8、附录 A |
| 同时计算第 0 至 $u$ 步升秩 | $N n^{1-1/\sqrt2+o(1)}(1+u)^2$ | 附录 A、D |
| 两输入各限于至多 $\lfloor n^{1/10}\rfloor$ 个连续秩 | $N n^{1/2+o(1)}$，两窗位置可不同 | §8、附录 D |
| 两输入都在中央秩带内，宽度由附录 B、D 明确定义 | $N n\,\mathrm{polylog}\,n$ | 附录 B.6、D.6 |
| 有界边长截断多项式乘法 | 体积 $V$ 时为 $Vn^{1+o(1)}$ | §9 |
| 任意右侧交集大小权重、共同二次关系下的乘法和异或卷积 | $Nn^{1+o(1)}$，无需除以 2 | 附录 F |
| 固定有限交换环上各轴预先指定的有界次首一关系 | $Vn^{1+o(1)}$，允许重根和各轴不同的关系 | 附录 G |

对一般输入，**$O(Nn\,\mathrm{polylog}\, n)$、$O(Nn)$ 和平方根指数仍未解决**。构造的常数很大，本文没有声称在常用规模比经典实现快。

### 如何复核

1. 先看第 2、3 节。两套整数编码让任意 $k$ 个命中段都能恢复同一批输入。按秩偏差分带的计数保证命中段足够多。单用普通逐位变换就能得到较弱的 $\widetilde O(Nn^{3/2})$ 版本。
2. 第 4–7 节给出指数进一步下降的依据。重点检查共享矩阵根、退化子空间上的源与目的相位、真实行数、递归调用和清分母成本。重叠矩形按首次成功轮分配每对标签，单侧入射数由 $(1+b)^L$ 降到至多 $(2bL+1)3^L$。附录 E 证明在固定矩阵、固定距离和各次端点分别计费下，单阶段费用对数的最优首项。
3. 第 8 节的三态寄存器用于窄窗结论。全部输入的主定理不依赖这一步。第 9 节说明推广条件与已有方法的限制。附录 A、B 进一步降低升秩指数。附录 D 将精确阶数与决定时钟长度的形式次数分开，支持 $O(n^{(\sqrt2-1)/4})$ 的窗宽。附录 C 给出纯局部编码的维数限制，不能外推为一般复杂度下界。

4. 附录 F 先合并交集权重再做一次选行逆变换。附录 G 用辅助变量记录每次降幂的损失。一般结合环的第一种版本要求低次系数在中心，且它们生成的理想具有有界幂零指数。有限系数子环的版本要求固定类型数，各轴类型编号与次数已给，固定参数的常数可能极大。

### 与已有工作的关系

[Björklund 等](https://arxiv.org/abs/cs/0611101)建立了分秩和 Möbius 消去公式。[Zhao](https://doi.org/10.5281/zenodo.24544731) 已给出域上的非一致近一次指数。[Tomar v7](https://hexagonmath.org/pdf/2612.00225v7#page=151) 询问 $30$ 可逆时能否达到 $2^n n^{1+o(1)}$。[OpenAI](https://github.com/openai/math/tree/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026) 的固定基数 Fourier 电路、[Ye](https://arxiv.org/abs/2612.27217v1) 的整数 zeta 构造和此前[块筛卷积](https://github.com/xiaowang52421/block-sieve)的多尺度扫描都是直接前序。[Silva Ortiz v2](https://doi.org/10.5281/zenodo.24600561) 的特征零 Walsh 上界在根号里还含有二重对数。本文的主要贡献主张是一般环上的整数恢复、确定性分带、重叠覆盖和含生成费用的统一构造。逐项比较见[创新性分析](Docs/novelty.md)和[版本核查记录](Docs/literature.md)。

## 验证与审计

[复现步骤和输入范围](verification/README.md) · [测试记录](verification/tests.txt) · [Lean 工程](lean/) · [公理核查](verification/lean.txt) · [项目内独立数学复核](Docs/independent_review.md) · [附录 A–D 续审](Docs/secondary_audit.md) · [覆盖与附录 E 复核](Docs/cover_audit.md) · [附录 G 复核](Docs/box_review.md) · [证明审计](Docs/audit.md)

从仓库根目录运行下列命令。测试需要 Python 和支持 C++23 的 g++。Lean 可单独构建。

```sh
python -m pip install -r requirements.txt
python -B -X utf8 verify.py --long
```

[有限扫描程序](src/scan.py)包含真实编码、命中、解码和线性图的转置，小规模使用直接稠密基例。C++ 穷举核验的是分秩消去。其他测试单独实现缩小的 Fourier 层、退化子空间和非交换盒乘。Lean 共 24 个模块、124 条具名声明，覆盖部分关键引理及给定前提的参数递推。完整门表生成与费用归纳仍需审阅论文。另一 AI 智能体独立复核主稿，也参与了附录的部分推导。

## Fast subset convolution over arbitrary rings

**Research draft, version 1 · AI-assisted · Not peer-reviewed.** The [English paper](pdf/Astra-Subset-Convolution.pdf) gives a single deterministic construction for all outputs over any unital associative ring. The cost is $2^n(1+n)\,2^{O(\sqrt{\log(2+n)})}$ ring operations, including integer scalar generation. Control work is priced separately on address words. The smaller bilinear count excludes linear maps. The square-root exponent applies to narrow rank windows. The finite experiments and selected Lean proofs check parts of the argument. No practical speedup or complete machine verification is claimed.

Appendix G gives a separate result for multiplication on bounded boxes with prescribed monic relations, including repeated roots over a fixed finite commutative ring.

Please cite the manuscript and version you used. Corrections that identify a specific formula, model assumption, or counterexample are welcome in [Issues](https://github.com/xiaowang52421/fast-subset-convolution/issues).
