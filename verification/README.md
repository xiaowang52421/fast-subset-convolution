# 实验复现与证据范围

**王祎慜（xiaowang5242）** · 6.3 Astra Algorithm Research · AI-assisted

这些程序用不同方法检查有限恒等式。完整增长模板的常数使它远离实用规模。任何有限测试都不替代数学证明。

## 运行方式

从仓库根目录运行。建议在独立 Python 环境中使用 Python 3.12–3.14、NumPy 2.4.0、SymPy 1.14.0 和支持 C++23 的 g++。复现记录使用 Python 3.14.3 与 MinGW-w64 GCC 14.2.0。不要开启 Python 的优化选项，它会关闭断言。

```sh
python -m pip install -r requirements.txt
python -B -X utf8 verify.py
python -B -X utf8 verify.py --long
```

两条验证命令可任选其一。第二条比第一条多验证整系数分块乘法的 53、86、128、129 四个长度。可用 `--cxx` 指定编译器路径。C++ 文件在临时目录中编译并执行，失败会终止验证。固定随机种子写在各测试文件中。可按 `python -B -m tests.finite` 的形式单跑一个 Python 模块。

[完整测试输出](tests.txt) · [Lean 构建与公理](lean.txt) · [Lean 环境及前提](../lean/README.md) · [主稿复核](../Docs/independent_review.md) · [附录复核](../Docs/secondary_audit.md) · [覆盖复核](../Docs/cover_audit.md) · [盒乘复核](../Docs/box_review.md)

## 最小可运行例子

以下示例只需 Python 标准库，数组以低位在前的子集掩码作索引。

```python
from src.scan import subset_convolution, direct

f, g = [1, 2, 3, 4], [5, 0, 2, 1]
h = subset_convolution(f, g)
assert h == direct(f, g) == [5, 10, 17, 25]
assert [z % 6 for z in h] == [5, 4, 5, 1]
```

此处先在整数上运算再取模。真正的环元素逐门试验见 [finite.py](../tests/finite.py) 中的 `Element`，含截断多项式和上三角矩阵。

## 逐项核对

| 程序 | 检查内容 | 证据边界 |
| --- | --- | --- |
| [exhaustive.cpp](../tests/exhaustive.cpp) | 共 29,534,403 对穷举，加 1,716 对随机。逐子集枚举与分秩消去核对 | 这里用逐位稠密变换，只验证 BHKK 部分 |
| [finite.py](../tests/finite.py) | 1,013 个接收子集的整数左逆，302 次树恢复，64 次转置对偶，40 对整数卷积和 110 对环卷积 | [scan.py](../src/scan.py) 生成实际有限扫描线性图。短例另取满足覆盖的分组，稠密部分用直接基例 |
| [bands.py](../src/bands.py) | 真正的阈值 $K=8$，含 408 个符号地址和 $n=2^{44}$ 的八层下探例 | 用区间和紧凑表示单个地址，无需分配 $2^n$ 项的表 |
| [symbolic.py](../tests/symbolic.py) | 精确核对 2、3 两套剪切字、单位、交换子和 Vandermonde 等式 | 使用有理数和六维正则表示，非浮点拟合 |
| [correction.py](../tests/correction.py) | 第二次遍历 1,013 个子集，逐个恢复整个自由代数，核对递归双线性乘法数 | [packed.py](../src/packed.py) 以简短直接的多项式内核模拟，未给出准线性实测 |
| [routing.py](../tests/routing.py) | 标签恒等矩阵、双位 Fourier 核、20,000 次退化坐标搬移 | 验证小参数恒等式和独立抽样的搬移 |
| [spectral.py](../tests/spectral.py) | 2 到 5 次共享根，最多 36,000 行。Hermite 修复含 320 个坏行模式 | [clocks.py](../src/clocks.py) 显式分配小电路时钟行 |
| [flags.py](../tests/flags.py) | 54 个非交换权配置与 18,943 个秩窗位置 | 检查交换子、不除以 3 的去标公式和二项式插值 |
| [endpoints.py](../tests/endpoints.py) | 退化子空间上常权和非秩一权重各 476,488 项 | 省略陪集相位有 466,103 项不符，忽略权重有 466,746 项不符 |
| [tagged_power.py](../tests/tagged_power.py) | 203,904 个组合短步输出 | 以普通秩替换整商有 54,090 项不符 |
| [fourier_level.py](../tests/fourier_level.py) | 模 9 的一层缩小模型，1,024 行乘 256 个地址 | 略去修复后有 233,022 项不符。未调用增长递归 |
| [box.py](../tests/box.py) | 模 72 的二阶非交换矩阵，三个混合边长盒，共 316 个矩阵坐标 | 错转置正则表示后有 298 项不符 |
| [amplified.py](../tests/amplified.py) | 附录 A 的 858 个距离权值，10,800 个长符号与逆，三组查询在四词网格上的 216 个基输入 | 按位对照三态交换子与显式矩阵。省略交换有 102 个输入不符 |
| [color.py](../tests/color.py) | 二、三进颜色共 1,600 次交换，模 72 的二阶截断环上 4,097 条带权边 | 插值只用于索引域。记录了 103 次中间重色，完整交换后恢复互异 |
| [transfer.py](../tests/transfer.py) | 祖先时钟、私有阶数、两层系数树及连续秩合并 | 在 512 个独立时钟上核对 81,920 项。全局正逆各 19,151 项。只保留一个私有初态时有 1,575 项不符 |
| [local_obstruction.py](../tests/local_obstruction.py) | 854 个平移子阵的整数行列式，另构造 128 阶满秩例。复算四维所有 167 个非空下理想和半径边界的精确符号 | 一条半径为 1 的线路容量只有 104。此障碍只限制附录 C 所述的编码 |
| [rounded.py](../tests/rounded.py) | 112 棵模 72 系数树、1,175 个分圆作用和 2,452 次折回列星，4,096 行上的 8 次提升矩阵根 | 共核对 491,520 项。省略补边常数后有 206,120 项不符 |
| [exact_buckets.py](../tests/exact_buckets.py) | 在整数上逐层核对 728 棵树的路径数与取整界 | 454,302 次越界舍弃均无损失。只留形式次数至 $u$ 会有 5,395 项不符 |
| [pair_check.py](../tests/pair_check.py) | 3,336 个四字母自由矩形上显式完成向量和协向量的同步换基 | 440 个矩形的子空间配对退化，仍可扩为完整可逆换基 |
| [generalized.py](../tests/generalized.py) | 95,421 个广义二项式逆矩阵的条目 | 把负整数指数一律改为 0 后有 37,628 项不符 |
| [cover.py](../tests/cover.py) | [条件期望着色与首个见证](../src/cover.py)覆盖七组共 34,304 对，出现 668 张非直积掩码 | 重复扣除会错 10,880 项。另查七个素数的 Hermite 商与 5、7 的所有单列核 |
| [cover_bound_checks.py](../tests/cover_bound_checks.py) | 附录 E 的 3,288 次混合差分、107 个有限评价基、59 个非空高阶截面 | 投影式取整数幂精确比较 |
| [linear_cover_xor.py](../tests/linear_cover_xor.py) | 636,112 次入射，有 328 个非常值掩码，另比对 2,044 个整数异或结果 | 省略掩码时会错 1,167 个输出 |
| [overlap.py](../tests/overlap.py) | [带权秩卷积](../src/overlap.py)与异或各 2,794 项，二次商环 3,465 项 | 非交换权重错置到左侧有 1,170 项不符。二次商环换回原基后扩环非常数坐标全部为零 |
| [deformation.py](../tests/deformation.py) | 升根后插值的 5,139 项，含零因子的分量 CRT 合并 1,372 项 | 只取零阶会错 970 项。31 组有多于一个非零分量，497 个零分量也参与运算 |
| [box_check.py](../tests/box_check.py) | 模 8 和模 27 的二次扩环中检查 12,960 项，模 216 检查 8,640 组三次余式 | 降幅遗漏导致 1,258 项错误。另检查了 216 个根差、1,728 个三元组及 720 个非零分量的逆 |

其中 endpoints、tagged_power、fourier_level、box、local_obstruction、exact_buckets、pair_check、cover_bound_checks、linear_cover_xor 和 box_check 的核对程序由另行复核的项目内智能体独立编写。负对照故意破坏一个因子或操作，用于判断试验能否捕捉该类错误。

### 输入规模

- C++ 在 $n=1$ 枚举模数 2、3、4、6、8、9、12、30、72 的全部函数对，$n=2$ 枚举 2、3、4、6，$n=3$ 枚举 2。相加即表中总数。随机对拍覆盖 $n=0,\ldots,12$。
- 随机 C++ 与 Python 环测试使用模数 2、3、4、5、6、8、9、12、30、72、998244353。Python 的 Jet 是 $(\mathbb Z/q)[t]/(t^3)$，UT 是 $2\times 2$ 上三角矩阵环。分别显式核验幂零元及乘法次序。
- 没有把线程数、编译时长、测试总数、打印的位数或单次运行耗时当成渐近复杂度证据。对称性、退化子空间和幂零误差均需独立的数学论证。
