# 已有工作、可能的新贡献与优先权边界

王祎慜（xiaowang5242） · 6.3 Astra Algorithm Research · Project B · AI-assisted

以 2026-12-27 能取得的材料为准。[基础文献与文件指纹](literature-v1.md)和[续研核对记录](literature.md)包含原文链接。下文“新”只表示在这些可核对材料中没有找到同条件同结论的全文。排序按与核心问题的关系，不能当作全球优先权证明。

## 一、算法

| 比较对象 | 已知范围 | 本轮变化 | 还应核查的地方 |
|---|---|---|---|
| [Björklund 等](https://arxiv.org/pdf/cs/0611101) §§2.3–2.5 | 分秩 zeta、秩多项式、Möbius，$O(2^n n^2)$ 环运算 | 保留该恒等式。把选行和短乘法分别降低到可合成的费用 | 加权交集的原理已有先例 |
| [OpenAI](https://github.com/openai/math/tree/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026) Theorem 5.1、Lemma 6.1、§7 | 固定素数基 Fourier 用局部化，普通矩阵和快速短乘法的重要步骤在域上 | 两份互素奇阶清单，二次与奇阶二项式分裂，单位拆分及同步定标。附录 I 还处理不同的可逆中心矩阵 | 原文在域上的代数闭包下降、非零主元不能直接进入有零因子环 |
| [Zhao](https://doi.org/10.5281/zenodo.24544731) Theorems 4.1、5.1、6.2 | 非一致域模型中 $O_\epsilon(2^n n^{1+\epsilon})$，含有界盒版本 | 同一确定性算法，任意有单位结合环 $O(2^n n\log(2+n))$，相同数量级的地址工作，盒乘也推广 | 分秩敏感性、转置以及显式通道障碍均有先例 |
| [Tomar v7](https://hexagonmath.org/pdf/2612.00225v7) §5.6、§10 | 30 可逆时 $O_\epsilon(2^n n^{3/2+\epsilon})$，问 $1+o(1)$。二元域另有字操作结果 | 书面结论在环运算模型覆盖该问题，并给固定有限环 $O(2^n\log(2+n))$ 字时间 | 打包后的一个表操作不能计为原环一次操作。与二元域字模型分开比较 |
| [块筛项目](https://github.com/xiaowang52421/block-sieve/tree/2026-12-27.1) §§3–4 | 多尺度命中、共享和有限局部环剪切 | 有边权的路径网络代替逐尺度复用。旧项目中的有限性和素数供给不进入这里的子集卷积结论 | 未对块筛的全部复杂度或其 Lean 进度作新判断 |
| [Ye](https://arxiv.org/abs/2612.27217v1) 附录 A.3、[Silva Ortiz](https://doi.org/10.5281/zenodo.24600561) | 互素局部化到整数、显式速率已有工作 | 两套不同奇数阶清单、层级统一缩放及小基数生长模板各有专门作用 | 不主张 Bézout 或整数 zeta 的首次发现 |
| [本项目第一版](https://github.com/xiaowang52421/fast-subset-convolution/tree/2026-12-27.1) | $2^n n\,2^{O(\sqrt{\log n})}$，已有稠密整数剪切与短窗 | 每层增维，受限行上的贡献者可数。边权图在外部坐标上仅移位，调和求和变为单个对数 | 不可把旧的次多项式因子直接写成固定对数幂 |
| [Cantor–Kaltofen](https://kaltofen.math.ncsu.edu/bibliography/87/CaKa87_techrep.pdf) | 一般环上的快速普通乘法 | 本轮把单次、确定性、从单位元生成常数的代价压到 $a\sqrt{\log a}\,2^{O(\sqrt{\log\log a})}$ | 主稿自带较弱的初等叶算法。单对数结论用到 Bombieri–Vinogradov |
| [Schost 的报告公告](https://cs.uwaterloo.ca/events/seminar-symbolic-computation-rank-polynomial-multiplication-over-rings) | 已宣布整数上线性双线性秩 | 附录 G 给出生成细节、精确纠正、与低总费用同时实现，并反向得到通用整数编码器 | 未获得公告背后证明全文。存在性不主张首创，技术重合度待比对 |
| [van der Zwet](https://theses.liacs.nl/pdf/2024-2025-ZwetJvanderJasper.pdf) §5–6 | 域与环扩张上的反向乘法友好嵌入 | 对固定 $k$ 使用一份整数编码器和一次长度 $O_k(m)$ 的有序乘积，解码 $m$ 路逐点积 | 给出秩和多项式位时间生成，未承诺稠密解码线性费用 |
| [Bostan 等](https://arxiv.org/abs/0901.3657)、[Li 等](https://www.csd.uwo.ca/~mmorenom/Publications/LiMorenoMazaSchost-JSC.preprint-2007.pdf) | 三角集变形、升根和插值已有系统研究 | 对分轴关系给出按总降幅筛选，任意系数、共同幂零、阶乘可逆三条不同界 | 本稿未解决模任意三角集的最优算法 |

## 二、张量与障碍

| 比较对象 | 已有结果 | 本轮的独立增量 |
|---|---|---|
| [Zhu 与 Nie 完整稿 §8](https://github.com/erenup/w-tensor-product-rank/blob/b60a62dd7fc4595fa82dafdd56649e462440b38f/paper/sections/07_binary_monomials.tex) | 二元单项式外积的复部分对称秩，包含格上界 | 放开对称限制，且允许两大端各自合并的下界。任意二元对称张量及正特征例外。数值恰好重合的格公式不列入首创 |
| [Canino 等](https://arxiv.org/pdf/2512.05828)、[Behr](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/behr-tr29-2026-09-13/manuscript/TR29_two_factor_rank.tex) | 若干上界、两因子下界和重复根情形 | 处理任意因子数、耦合多项式求值、不可分铅笔与剩余腿的有限分块。原始三端全部合并后不适用这一等式 |
| [Zuiddam](https://ir.cwi.nl/pub/25695/LALG8327.pdf)、[Pullagurla](https://doi.org/10.5281/zenodo.24530819) | 三位普通秩 16，四位下界 34、实上界 43 | 四位给出 36 个有理项，三至五位有证书。对所有 $n$ 给出 $(n+5)2^{n-2}$ 的有理上界。不能由此写成四位恰为 36 |
| [Ganesh 等](https://arxiv.org/pdf/2608.10179)、[Dutta 与 Lysikov](https://arxiv.org/pdf/2510.13049) | 退化阶、误差次数和不同的非零点条件 | 对截断盒研究一般点几何秩、分裂弧、完整插值费用、特征幂、局部高阶取样及近最小秩范围。下界的量词以具体采样模型为限 |

## 三、优先复核顺序

1. 先独立验证主稿第 2、3 节的带权网络与外部系数长度。只需第一版的短窗和初等多项式界就可先判断固定次对数的 P3。
2. 再审第 4–9 节尤其两个素数清单、各级分母及同步占用寄存器。此步决定能否写单个对数。
3. 单独核附录 G 及相关代数几何文献。即使这一较深的加强失效，第一、二步推得的总环运算不引用它。附录 H 则依赖它。
4. 让张量方向的审阅者独立验证 36 项证书和三种秩模型。小规模有理分解可脱离全部大规模上界检验。再检查近秩下界的高度论证与例外集合。
