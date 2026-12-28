# 续研文献索引

已核对的前序及原文指纹见[第 1 版](literature-v1.md)。新检索限于进一步的比较，未命中不能证明优先权。
## 张量秩与无碰撞群模型

- [Wenqi Zhu 与 Ping Nie 的 TR-29 短提要](https://katewenqizhu.github.io/assets/pdf/tensor-rank/2026-11/tr29-sketch.pdf) 第 4 页的分批 Gram 配对是此轮研究的起点。短版只介绍 $W$ 乘积。阅读后我们以不相同的左右批处理两侧跨坐标任意线性形式，并研究一般二元型。
- 必须引用他们的[完整版本](https://github.com/erenup/w-tensor-product-rank/tree/b60a62dd7fc4595fa82dafdd56649e462440b38f)，特别是 [§8 源码](https://github.com/erenup/w-tensor-product-rank/blob/b60a62dd7fc4595fa82dafdd56649e462440b38f/paper/sections/07_binary_monomials.tex)。第 8.1 定理包含所有正指数二元单项式乘积的确切复部分对称秩。格 $\Delta=\operatorname{diag}(b_i+1)+\delta\mathbf1^\top$、指标盒避让与群特征分解和我们重新推导的上界相同。该文明确未声称全不对称秩和跨组并腿的秩。部分对称情形的结果地位另见 [OpenProblemsInNLA 的说明](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/tensor-computations/TR-29/README.md)。其中的 Lean 核验不自动覆盖我们的新结论。
- [Canino、Casarotti 和 Santarsiero](https://arxiv.org/pdf/2512.05828#page=14)，Theorems 1.1–1.2 及 Remark 4.4。通过符号曲线和二元 Waring 分解给出所有 $W$ 乘积的普通和部分对称上界。
- [Gałązka, Multigraded Apolarity](https://arxiv.org/pdf/1601.06211#page=26)，Theorem 1.5(i) 和 §7.1 为两个二元单项式给出同一组二项式关系与匹配上界。
- [Maximilian Behr, 2026-09-13](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/behr-tr29-2026-09-13/manuscript/TR29_two_factor_rank.tex) 第 5 节的两个二元型结论含重复根假设，证明部分对称下界，Corollary 5.4 给出二因子单项式等式。该文未给任意多个一般二元型的匹配上界。
- [Dev Pratap Singh, The rate of conversion of W-tensors into matrix multiplication](https://hexagonmath.org/pdf/2612.05985v1) 研究的是渐近退化到矩阵乘法的速率。本文不依赖其中的矩阵乘法指数或转换率。
- 检索使用 W states、Dicke、binary forms、TR-29、finite group embedding、subset convolution、Segre rank、partially symmetric rank、ordinary tensor rank 等关键词。公开检索仍可能遗漏同时期或异名文章。判定原创性应看放宽后的分解模型，不能单凭数值公式相同或不同。

## 多项式弧、普通三端秩与盒代数

- [Chen、Chitambar、Duan、Ji 和 Winter](https://arxiv.org/pdf/1003.3059)，区分多端外积和三端 Kronecker 幂。在三端模型中二位的 7 已有结果。[Zuiddam 2017](https://ir.cwi.nl/pub/25695/LALG8327.pdf#page=9) 的期刊版 Theorem 12 给出三位在复数域上的确切值 16。版本号及定理编号按期刊文本区分。
- [Aditya Reddy Pullagurla](https://doi.org/10.5281/zenodo.24530819)，核对 Zenodo 源码归档（下载记录摘要 MD5 为 94183d1b28dd486e13e095ab45abc6ce）。Theorems 1–4、Table 1 及第 3 节。四位以实数域上的 43 项分解把此前 48 降到 43，定义域是 $\mathbb Q(\sqrt{1213})$，其 34 下界对任意域成立。此轮的 36 项有理证书改进实数及复数上界。三种盒乘 $(b,n)=(3,2),(4,2),(3,3)$ 的 21、47、102 原先是有理上界。本文 18、34、63 使用相应的非实单位根，仅就扩域计。六次二变量的 79 下界亦已由该文给出。各小下界的消元与阴影论证在中英文稿均已逐项重述并核对，不作为本项目首创。
- [Ganesh、Koiran 和 Oliveira 2026](https://arxiv.org/pdf/2608.10179) Definition 1.2 退化阶、Definition 1.3 误差次数、Lemma 2.16、Lemma 2.18 及 Remark 2.19。[Dutta、Lysikov](https://arxiv.org/pdf/2510.13049#page=22) Definition 45 是所有非零参数的版本。本文代数闭包中的一般点模型对应前者，显式构造对后者也逐点成立。分解能否写在有理函数域上是第三个问题，文中没有声称解决 Remark 2.19 的两定义区分问题。Ganesh 等的 Theorem 1.7 要求正则切片，盒代数 $n>1$ 时一个元素不能生成整个局部代数，因为极大理想模平方维数为 $n$。因此不能直接套用其误差次数一的结论。
- 一般点精确秩 $N$ 的下界只用切片、可分整闭包、两套整基与局部赋值。书面证明包含有限自由、局部主理想及整基的验证。与生成函数分解的区别是允许在特殊样本损失秩，并计入该损失。未发现与本文完整取样费用相同的已发表结论。关键词包括 error degree、order of degeneration、Kronecker powers of W、rank of truncated polynomial multiplication、border rank、subset convolution 及四位秩 34、36、43。最新或未收录稿件仍可能影响新颖性。


## 坐标插入与任意环多项式乘法

- [第一版论文](https://github.com/xiaowang52421/fast-subset-convolution/tree/2026-12-27.1) 的稠密整数剪切、三态寄存器和小秩差算子在本轮重新给出，替换了尾部的分段扫描。旧的次多项式余项本身大于任意固定对数幂。新的调和和来自每个远秩各自线性费用的坐标插入。
- [OpenAI 预印本](https://github.com/openai/math/tree/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026) §6.2–6.4 及 §7，核查几何 Newton 分解、借用已占用寄存器、短轴同步、平滑素数、混合进制和两个端点的射流算法。该部分原论证对任意域。这里给出整数清分母后到任意环的单一构造。特别是原来所有 $p-1$ 都有因子 2，不能原样拼接。另一个差别是环上非零剪切参数不保证可逆。
- [Kedlaya, Notes on analytic number theory, Theorem 17.1](https://kskedlaya.org/ant/chap-bombieri.html)，核查 Bombieri–Vinogradov 的最大误差与求和范围。本稿只用 $X^{1/3}$ 以下模数和两个区间端点。所需的两份着色清单、低阶筛与二次块化归在本文另证。
- [Cantor–Kaltofen 技术报告](https://kaltofen.math.ncsu.edu/bibliography/87/CaKa87_techrep.pdf) 的任意环算法为基础比较。本文采用一份允许较大固定对数次幂的自足叶算法，并在新递推内使用。对超集中器、条件期望法、Hall 匹配、行列式不交路径消去不作原创声明，正文给出所用版本证明。检索任意环多项式乘法、复合模数、ranked zeta、Kronecker transforms、subset convolution、preprint、Zenodo、GitHub 等，尚未定位同模型同强度的完整结果。此项受收录延迟与检索范围限制。

## 整数双线性秩、反向嵌入和字操作

- [滑铁卢大学 Éric Schost 的报告公告](https://cs.uwaterloo.ca/events/seminar-symbolic-computation-rank-polynomial-multiplication-over-rings)，2026-11-20。公告明确提到 ChatGPT 得到整数上线性秩并使用 Chudnovsky 方法提升。所见材料未展示一般构造的全部细节，不能据此断定它与本文方法相同或不同。我们不主张存在性结论的优先权，独立给出整数矩阵的生成、位长及在低总费用程序内的使用。
- [Česnavičius, A modular description of the moduli stack of cyclic isogenies](https://arxiv.org/pdf/1511.07475)，§6.1、Proposition 6.4，核对粗模曲线在层级可逆时的性质，留意小特征。平面模方程在特殊点不是可直接替代的光滑模型。[Elkies、Howe、Kresch、Poonen、Wetherell、Zieve](https://math.mit.edu/~poonen/papers/phewkz.pdf) §3.3 的 Theorem 3.5 证明，使用素层级、超奇异点在二次域上的有理性和亏格界。本文另用 Weierstrass 系数直线限制有限点分歧指数。
- [Milne, Modular Functions and Modular Forms](https://www.jmilne.org/math/CourseNotes/MFc.pdf) 第 6 章及 [Sutherland, MIT 18.783 Lecture 19](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec19.pdf) 第 19.3 节、Theorems 19.14、19.17，核对经典模方程、两尖点与共轭级数。[Stacks Project 02O3](https://stacks.math.columbia.edu/tag/02O3)、[03H0](https://stacks.math.columbia.edu/tag/03H0)、[0E3B](https://stacks.math.columbia.edu/tag/0E3B) 用于上同调有限性、Stein 分解及高次数消失。
- [Bilu 与 Borichev, Remarks on Eisenstein](https://arxiv.org/pdf/1112.2290)，v2 Theorem 6.1。只用可分多项式的幂级数解的系数高度界。主稿将局部坐标换为普通幂级数，结合子式界控制每层有理行最简形，无须显式构造所有分支的共同数域。
- [J. van der Zwet, Leiden 学位论文](https://theses.liacs.nl/pdf/2024-2025-ZwetJvanderJasper.pdf)，§§5–6。域、有限环和扩环中的反向乘法友好嵌入有先例。主稿给出一组不选定目标环的整数矩阵、固定多输入同编码器与一次普通乘法。查阅了 polynomial multiplication rank over rings、integral bilinear complexity、reverse multiplication friendly embedding、Chudnovsky lifting 等不同术语，仍可能存在未索引的并行工作。
- [Tomar，指定 v7](https://hexagonmath.org/pdf/2612.00225v7) §5.6 Proposition 5.15 与 5.16 的模型不同。前者允许将二元域输入提升到另一个素数模数，以字时间计。项目的打包结论把低位索引的整个子集代数作为表项，适用于固定有限环，所有预处理同样计费。

## 补检及范围

检索到 2026-12-27，覆盖公开可访问的 GitHub、arXiv、Zenodo、Hexagon、论文作者主页、机构论文库及报告页。混合边长一节复查了 [Bostan 等的变形算法](https://arxiv.org/abs/0901.3657) 与 [Li 等的三角集算法](https://www.csd.uwo.ca/~mmorenom/Publications/LiMorenoMazaSchost-JSC.preprint-2007.pdf)。本稿只对分轴的一元首一关系作结论。通过外部独立系数构造公共扩环、处理一般可逆轴的标志位以及按字母次数亏损的插入，都是本文推导的具体步骤。未定位到把上述全部条件同时写出的公开版本。检索不到不能证明全球首发，也不能代替独立同行评审。
