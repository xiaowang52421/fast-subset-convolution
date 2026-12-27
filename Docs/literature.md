# 原文核查和创新边界

截至 2026-12-27。检索未命中不能证明无人先做。下文区分所见陈述和本文使用的部分。

## 直接基线

- [Björklund、Husfeldt、Kaski、Koivisto，STOC 2007](https://arxiv.org/pdf/cs/0611101) §§2.3–2.4，式 (9)–(13)。先按大小作 zeta，再乘秩多项式，用布尔区间的交替和去除并集不对的项。任意环的 \(O(2^n n^2)\) 基线。推导保留两个输入的乘法顺序。
- [OpenAI，2026-11-24](https://github.com/openai/math/tree/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026)。核对 PDF 和 build 中的 [repair.tex](https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/build/repair.tex)、[kernel.tex](https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/build/kernel.tex)、[layers.tex](https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/build/layers.tex)。定理 5.1 为固定素数基数，系数环是 \(\mathbb Z[1/\ell,\zeta_\ell]\)，有有效构造和线性字长索引。引理 6.1 在域上用代数闭包中的生成及下降，不附带整数电路。§4 用谱预测、仿射矩阵幂和 Hermite 修复。§5 先构造带严格节省的有限模板，再递归。扩环拆成基坐标时须把独立输入行数和递归调用数一起乘以扩环秩。本文不使用该文任何下界。
- [Chunyin Zhao，Zenodo 24544731](https://doi.org/10.5281/zenodo.24544731)，2026-11-26，查询 latest 仍为 v1。§2 指明非一致电路。引理 3.1 进行坏坐标插补，定理 4.1 通过取样和联合界选投影，定理 5.1 用转置和补集得到域上 \(O_\varepsilon(2^n n^{1+\varepsilon})\)。定理 6.2 已证明有界边长截断乘法的域上版本。§7.1 计数所有显式秩通道，§7.3 讨论两腿单修复的难点，附录 A 定理 A.2 把两个宽至多 \(w\) 的窗归约为半环上一次单变量乘法，二进制时长度为 \(O(N(1+w))\)。均不应作为一般环已解的依据。
- [Tejasvi Singh Tomar，Hexagon 2612.00225v7](https://hexagonmath.org/pdf/2612.00225v7)，另见 [arXiv](https://arxiv.org/abs/2612.00720)。以指定的 Hexagon 版为准。定理 5.9(b) 使用三个 Walsh–Hadamard 因子及 \(2,3,5\) 的可逆性，(c) 涉及特征二。§5.6 命题 5.15 的 \(\mathbb F_2\) 结果借助大素数模提升，计 \(\Theta(n)\) 位字操作。命题 5.16 给出 30 可逆环的 \(O_\varepsilon(2^n n^{3/2+\varepsilon})\)。§10 第 151 页直接询问这些环上 \(2^n n^{1+o(1)}\) 是否足够。线性电路下界有额外文献依赖，本项目不据此作无条件宣称。
- [《固定模数下块筛卷积的近线性字时间算法》第二版](https://github.com/xiaowang52421/block-sieve/blob/2026-12-27.1/research/paper/paper.pdf)，核对原始 TeX 及 PDF。§3 多尺度命中、扫描、对偶化，§4 三坐标枢轴和四坐标同步，附录重建有限局部环上的固定基数 Fourier；其插值与误差为单位或零的处理有剩余域和幂零指数前提。新稿无需恢复旧项目的素数供给、理论字时间或整篇 Lean 工程。

## 额外检索

- [Javier Silva Ortiz，Zenodo 24600561 v2](https://doi.org/10.5281/zenodo.24600561)。其显式速率定理用于特征零域的二进制变换。不能直接当作三进制局部化的有效误差界。本文另作统一性论证。
- [Pullagurla，Zenodo 24530819](https://doi.org/10.5281/zenodo.24530819) 的小维 W 张量分解给出有限阶的秩改进。它和一般环的渐近算术电路属于不同目标。
- [Hexagon 检索](https://hexagonmath.org/search?q=subset%20convolution) 找到 Kintali、Pei 关于布尔电路的工作及 [Akiba 的 min-sum 卷积](https://hexagonmath.org/2612.06592v1)。[arXiv 题名检索](https://arxiv.org/search/?query=%22subset+convolution%22&searchtype=title) 与摘要 API 包括选定项、聚类、min-sum 和 FFT 实现。[Zenodo](https://zenodo.org/search?q=%22subset%20convolution%22) 的短语查询共 9 条，另检索 ranked zeta、Kronecker powers、zeta transform、logarithmic exponent 与 Fourier。DataCite 标题查询、GitHub 代码与预印本源文件、公开网页中英文检索都未见明确给出相同一般环上界的材料。检索的收录范围及时间均有限，此为优先权的初步判断。

## 核对版本

实读文件的 SHA-256 用于区分同题版本，不随本项目分发第三方全文。

| 文件 | SHA-256 |
| --- | --- |
| BHKK | 13CE093362F5586F4982005B2917B90BD236DE3C77F56FF71375876E15B54E84 |
| OpenAI | 275BF75A814D5DCFFB57EE906E5B7B90D817FBFB0EEF66DFD89940B118047523 |
| Zhao | A0F168B6464EED48A616D1DADD6918AE10561DB01ECDDBCFEB6F1A09A54B168E |
| Tomar v7 | 45097342AC5138AAF141D5FF3824A793AA0AF377C409F7E11F2D57E30F603AF8 |
| Silva Ortiz v2 | CF53CFAE4C3AB985DDB34C4AA8733E55E06DB2383A5F7935C5EB1BBC23157C15 |

### 重要补查：整数剪切已有更强深度结果

[Lixi Ye, Depth–Size Tradeoffs for the Walsh–Hadamard Transform, arXiv:2612.27217v1](https://arxiv.org/pdf/2612.27217#page=53)，2026-12-16。第 53–54 页定理 A.1(1) 同时给出整数 zeta 和 Hadamard 的分层线性电路，深度 \(O_\varepsilon(n^{1/2+\varepsilon})\)，连线数 \(O_\varepsilon(2^n n^{1/2+\varepsilon})\)。第 61–64 页附录 A.3 用基数 5、7 和 16 个坐标，交换子生成、自由模下降、逐层清分母、Bézout 拼接。定理 14.2 对一般环的深度权衡另有多项式前因子。全文未检到 subset convolution。PDF SHA-256 为 547F8E848DA99FDC2F52D26BE8F49DC8CF1F14ACB4272825976A495CE90908FC。

因此，整数剪切上界以及双素数拼接在本项目一律视为已有工作。2、3 与四维的演算可作替代构造，对分母、制备常数和生成器的显式核算仍有作用。只需非一致线性门数时，可以直接以定理 A.1(1) 作为输入。本文研究的主要新环节是通用扫描恢复、确定性分带及其用于全部子集卷积的整体费用。

### 矩阵根来源

[Bläser、Eisenbud、Schreyer 的 Ulrich complexity](https://www.sciencedirect.com/science/article/pii/S0926224517300827) 和 [d-fold matrix factorizations](https://www.cambridge.org/core/journals/nagoya-mathematical-journal/article/tensor-products-of-dfold-matrix-factorizations/526C84981550C9E71BECB481DC4F9B18) 是相关背景。OpenAI 引理 4.3 给出和式各项为仿射因子之积时的矩阵根。这里的要点在所有门同时可交换、允许重用已有子图、按系数矩阵作用付费；时钟直积的行数可指数大，只要求其对数与每行工作量受控。没有对一般代数几何方向声称优先权。

### 多项式乘法的模型

[Cantor 与 Kaltofen 的原始技术报告](https://kaltofen.math.ncsu.edu/bibliography/87/CaKa87_techrep.pdf) 导言明确包括结合非交换环，报告中的总环运算为 \(O(m\log m\log\log m)\)，非标量相乘为 \(O(m\log m)\)。本稿的双基数缩放递归只求自包含的准线性上界，不主张改善其总运算。另以自由代数分块给出变量相乘次数 \(m\,2^{O(\log^* m)}\) 的独立构造；此处未系统核定该单独计数的历史最优值。单看域上的有限扩域乘法或 Chudnovsky 型算法不能直接得出普适整数秩。

### 重叠覆盖、端点费用和交集权重

- 再核对 [OpenAI 的 kernel.tex](https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/build/kernel.tex#L149-L163) 中按首个不同位分割不等字母的步骤、[Silva Ortiz v2](https://doi.org/10.5281/zenodo.24600561) 的定理 1.1、1.7 和引理 7.1。前序已有正交标签、分侧端点和逐对中间操作。该版本的矩形入射界为 $(1+b)^L$，特征零 Walsh 变换给出 $\exp(O(\sqrt{\log k\log\log k}))$ 的损失。对原先的秩限制，不能将换一种叙述的证明当作新下界。第 6 节使用不交的位置集分类，但允许同一类中矩形重叠。按首个成功的着色轮选择每对的系数，入射界为 $(2bL+1)3^L$。附录 E 的谱与限制评价空间论证只约束固定矩阵及指定的费用。
- [Björklund 等 §2.5](https://arxiv.org/pdf/cs/0611101#page=6) 在式 (18) 之后提到用秩卷积控制交集大小。附录 F 的推广在逆变换之前用一次相关运算折叠任意右侧权重，使用第 3 节的选行上界。普通异或代数的变量平移和交集计数恒等式不单列为首创。
- 追加检索涉及覆盖分解、Hamming distance、Fourier transform、integer zeta、weighted covering product、overlap size 和 XOR convolution。比较仅限于可访问的版本。检索不到同界结果不等于证明优先权。

### 分轴首一模多项式和变形

[Li、Moreno Maza 与 Schost，§2.3 定理 2](https://www.csd.uwo.ca/~mmorenom/Publications/LiMorenoMazaSchost-JSC.preprint-2007.pdf#page=7)研究每个模多项式各自只含一个变量的情形。所查版本在域 $K$ 上要求 $2\le d_i\le |K|$，对每个固定 $\varepsilon>0$ 给出 $K_\varepsilon V^{1+\varepsilon}$ 次域运算，允许除法。另有单位差网格上的求值与插值。[Bostan、Chowdhury、van der Hoeven 与 Schost，§4.1–4.3](https://arxiv.org/pdf/0901.3657#page=11)研究三角集、变形升根与所需精度。前文包括在幂级数上插值后作精度分析的算法。

附录 G 只处理分轴的有界次首一关系。其精度不随轴数增长，凭借的是同一幂零理想和按总降幅抽取系数。这两个假设不能从一般三角集文献直接得出。分裂代数、幂等元分解和中国剩余定理是标准工具。贡献主张是将它们与上述抽取方式和指定行算法接合，从而在固定有限交换环的指定关系问题上给出 $V(1+n)2^{O(\sqrt{\log(2+n)})}$ 的显式费用。本文没有解决一般三角集乘法的最优复杂度。
