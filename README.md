# 任意交换环上的快速子集卷积

**王祎慜（xiaowang5242）** · 6.3 Astra Algorithm Research · Project B · AI-assisted

[第二版下载](https://github.com/xiaowang52421/fast-subset-convolution/releases/tag/2026-12-28.1) · [中文研究报告](ProjectB2/pdf/第二轮研究报告.pdf) · [中文主稿](ProjectB2/pdf/任意环上的子集卷积和多项式乘法.pdf) · [English paper](ProjectB2/pdf/Subset-Convolution-and-Polynomial-Multiplication.pdf) · [复现与审计](ProjectB2/Docs/audit.md)

**研究稿第 2 版，2026 年 12 月 28 日。尚未经过外部同行评审。**

给定定义在 $n$ 元集合的所有子集上的两张表 $f,g$，同时求出全部 $2^n$ 个值

$$
h(S)=\sum_{T\subseteq S} f(T)g(S\setminus T).
$$

第二版给出一个确定性构造，主张在任意有单位结合环上以

$$
O\bigl(2^n(1+n)\log(2+n)\bigr)
$$

次环运算计算所有输出。算法从单位元生成整数常数，保持 $f$ 与 $g$ 的乘法次序，允许合数模数、零因子和非零幂零元。控制工作按 $O(n+1)$ 位地址字另计同阶。一般环的位时间取决于具体表示。

构造把不同表的一个新坐标插在不同位置，用带权网络压缩表，再在满足条件的少数地址恢复所需数据。中央秩层沿用第一版的短窗技术。主稿分别列出了固定次对数、单对数和限制双线性乘法门数量的证明依赖。

**结果边界**　附录 G 将含两个输入的乘法门限制到 $O(2^n(1+n))$ 个。总环运算仍有一个对数因子。附录 H 给出消去该因子的充分条件，条件尚未证实。有限实验和 Lean 工程仅覆盖部分构造和证明。

## 论文与复核材料

| 内容 | 中文 | English |
| --- | --- | --- |
| 子集卷积与整数多项式乘法 | [主稿，43 页](ProjectB2/pdf/任意环上的子集卷积和多项式乘法.pdf) | [Main paper, 48 pp.](ProjectB2/pdf/Subset-Convolution-and-Polynomial-Multiplication.pdf) |
| 二元对称张量、普通秩与单端分离 | [论文](ProjectB2/pdf/二元对称张量乘积的秩与子集卷积.pdf) | [Binary tensors](ProjectB2/pdf/Binary-Tensor-Ranks.pdf) |
| 张量变形次数与完整取样 | [论文](ProjectB2/pdf/子集卷积的张量秩与最优单变量插值.pdf) | [Error degree](ProjectB2/pdf/Error-Degree-and-Subset-Convolution.pdf) |
| 一般点秩略有富余的插值限制 | [论文](ProjectB2/pdf/接近最小秩的张量变形下界.pdf) | [Near-minimal rank](ProjectB2/pdf/Nearly-Minimal-Rank-Deformations.pdf) |
| 奇异矩阵在指定分层模型中的宽度与层数 | [补记](ProjectB2/pdf/奇异矩阵分解的临界宽度与精确层数.pdf) | [Summary](ProjectB2/Docs/proofs.md#21-critical-width-and-capacity) |

[LaTeX 源码与入口](ProjectB2/README.md) · [文献核查](ProjectB2/Docs/literature.md) · [与已有工作的比较](ProjectB2/Docs/novelty.md) · [项目内复核](ProjectB2/Docs/reviews/README.md) · [失败路线与局限](ProjectB2/Docs/failed_attempts.md)

## 复现

从仓库根目录进入 `ProjectB2`。以下第一条 Python 命令只依赖标准库，它逐项核验三至五位的整数证书。

```sh
cd ProjectB2
python -B -X utf8 verification/check_certificates.py
python -m pip install -r requirements.txt
python -B -X utf8 verification/run_all.py
```

四位的 [36 项证书](ProjectB2/certificates/W4-rank36.json) 有 4,096 个系数，验证的是 $768T$ 的整数恒等式。直接除以 768 还原 $T$ 需要该数在目标环中可逆。该证书可以独立于渐近算法核验。

完整测试包含 C++23 打包程序，使用 `--python-only` 可仅运行 Python 部分。[Lean 工程](ProjectB2/lean/README.md)单独构建。[有限测试记录](ProjectB2/verification/test-results.txt)和 [Lean 公理清单](ProjectB2/verification/lean-audit.txt)随源代码保存。没有运行理论阈值规模下的整套算法。

## 版本与引用

| 版本 | 主稿给出的总环运算上界，$n\ge 1$ | 固定版本 |
| --- | --- | --- |
| 第 2 版 | $O(2^n n\log(2+n))$ | [2026-12-28.1](https://github.com/xiaowang52421/fast-subset-convolution/tree/2026-12-28.1/ProjectB2) |
| 第 1 版 | $2^n n\,2^{O(\sqrt{\log(2+n)})}$ | [2026-12-27.1](https://github.com/xiaowang52421/fast-subset-convolution/tree/2026-12-27.1) |

第二版的论文、程序、证明与校验清单集中在 [ProjectB2/](ProjectB2/)。第一版的 `pdf/`、`paper/`、`Docs/`、`src/`、`tests/`、`verification/`、`lean/` 和 `verify.py` 保留原路径，使用第一版时请参照[当时的说明](https://github.com/xiaowang52421/fast-subset-convolution/blob/2026-12-27.1/README.md)。

[引用元数据](CITATION.cff) · [BibTeX](CITATION.bib) · [版权与引用](COPYRIGHT.md) · [全仓库校验清单](SHA256SUMS) · [第二版校验清单](ProjectB2/SHA256SUMS)

本项目保留权利，未授予通用开源许可证。欢迎在 [Issues](https://github.com/xiaowang52421/fast-subset-convolution/issues) 提供版本号、节号和可复核的更正。

## English

The [second research draft](ProjectB2/pdf/Subset-Convolution-and-Polynomial-Multiplication.pdf) proposes a deterministic, division-free algorithm for all subset convolution outputs over any unital associative ring. Its claimed bound is $O(2^n(1+n)\log(2+n))$ ring operations, with address control accounted for separately. The bound on ordered bilinear products is smaller. A strictly linear factor in the total operation count remains open. The draft has not received external peer review.

Start in [ProjectB2/](ProjectB2/README.md) for the current manuscripts, source files, exact certificates and reproducibility instructions. The original edition remains available at [its permanent tag](https://github.com/xiaowang52421/fast-subset-convolution/tree/2026-12-27.1).
