# Manuscript sources · 论文源码

**王祎慜（xiaowang5242）** · 6.3 Astra Algorithm Research · Project B · AI-assisted

| 稿件 | 主文件 | 已排版版本 |
| --- | --- | --- |
| 研究报告与结果评估 | [report-zh.tex](report-zh.tex) | [报告 PDF](../pdf/ProjectB-zh.pdf) |
| 独立数学证明 | [proof-zh.tex](proof-zh.tex) | [中文 PDF](../pdf/Proof-zh.pdf) |
| Fast subset convolution over arbitrary rings | [astra.tex](astra.tex) | [English PDF](../pdf/Astra-Subset-Convolution.pdf) |

三个主文件共享 [sources.tex](sources.tex) 的参考文献。各节的输入顺序由主文件给出。英文和中文数学证明的主节号相同。

## 编译

从本目录运行下列命令。使用 Tectonic 0.17 的 XeTeX 后端，或用安装了 fontspec、xeCJK、amsmath、amsthm、mathtools 和常用版式包的 XeLaTeX 连跑两遍。公式和文献不需要外部 BibTeX 数据库。

```sh
tectonic -X compile --untrusted astra.tex
tectonic -X compile --untrusted proof-zh.tex
tectonic -X compile --untrusted report-zh.tex
```

随附 PDF 在 Windows 上使用宋体、黑体、楷体、微软雅黑、Cambria、Arial 与 Consolas 排版。没有 SimSun 时源码选用 TeX Gyre、Latin Modern 与 Fandol 字体。其他字体组合可能改变分页，尤其请核对姓名中的“祎”“慜”字形。字体本身未随仓库分发。

The checked PDFs were typeset with Tectonic using the Windows font set listed above. The source selects TeX-distributed fonts on systems without SimSun. Page breaks may differ. The mathematical arguments do not depend on external code or a private copy of any cited paper.
