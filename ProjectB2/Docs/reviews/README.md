# 同项目独立复核与交叉推导

王祎慜（xiaowang5242） · 6.3 Astra Algorithm Research · Project B · AI-assisted

本目录由同一项目的另一智能体独立计算、再与主稿推导交叉检查。复核者参与提出若干关键构造，特别是插入一位和超集中器编码。没有外部审稿人的背书。各条笔记反映形成时的版本，含后续被加强的中间界和条件命题。正式表述、假设与最终参数以[论文目录](../../README.md)和[范围审计](../audit.md)为准。

## 算法主线

1. [借用一位](borrow.md)先给出普适整数插值。[线性费用编码](borrow_linear.md)把长地址段看成多项式的独立系数，用移位和小图实现同一层的编码。
2. [环上短乘法](polynomial_audit.md)检查混合基、素数挑选、单位和复杂度。[线性整数秩](rank_audit.md)专门检查曲线输入、整基、分块与修正，后者只在加强乘法门数等结论中使用。
3. [严格线性的条件归约](tree_reduction.md)处理嵌入、根单位、跨带共用和中心端，低偏差代价的改进目前没有证明。
4. [一般可逆轴](axes_review.md)讨论异构轴及首一关系。[奇异轴](singular_axes.md)给出宽度限制和第一阶下界，端点和对角层的定义是必要假设。

## 失败路线与局部结论

- [多位插入](multi_insert.md)、[高低对折](fold.md)、[多路折叠限制](fold_obstructions.md)。
- [局部投影](local_projection.md)、[方向数](direction_bound.md)、[中心平移](heisenberg_limit.md)。相应限制不能直接推出一般模型下界。

## 张量与插值

- [二元型](binary_forms.md)、[混合特征](ordinary_mixed.md)、[两端分组](gram_rank.md)。
- [最小秩变形](full_arc.md)、[特征幂盒](box_arc_audit.md)、[多参数取样](multi_arc.md)。正式稿进一步改进了最后一项的取整损失。
- [近最小秩初步估计](near_arc.md)、[特征二近似交换](near_centralizer.md)、[次数改进](near_sharp.md)、[几何分支与高度](near_unconditional.md)、[续审和取样费用](near_audit.md)。部分早期估计有额外假设，请依各节的假设阅读。

独立测试程序已合入 [verification](../../verification)，入口为 [run_all.py](../../verification/run_all.py)。搜集到的外部工作见[文献核查](../literature.md)。
