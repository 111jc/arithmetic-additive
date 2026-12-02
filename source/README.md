# 一个二维加法减法博弈的完整 Grundy 值与染色证明

梁家聪（Jiacong Liang） · 研究稿 1.0 · 2026 年 12 月 2 日

`paper-zh.pdf` 和 `paper-en.pdf` 是同一研究稿的中英文文本。英文姓名按汉语拼音书写，两份文件均保留中文署名。本文回答 Larsson、Saha 和 Yokoo 在定义 48 后、图 17 附近提出的具体问题。他们提出了染色规则及其边界斜率。本稿给出证明、求出整个棋盘的四种值，并确定中间区域的完整周期格。[原论文](https://doi.org/10.1016/j.tcs.2024.114775) · [图 17 与问题原文](https://arxiv.org/html/2307.12458v4#S9)

## 用一个例子读公式

每步同时从两堆取走 (1,2)、(3,4) 或 (4,6) 枚石子。原位置 (12,19) 的 Grundy 值为 3。有一条制胜走法是取 (4,6)，剩下 (8,13)，值为 0。形式化核对也包括论文中位于边界上的 (12,17)。

以原始堆大小 X,Y 为输入，令 x=X，t=⌊Y/2⌋。当 6x≤7t，用下标 x mod 7 查表 (0,1,0,1,2,3,2)。当 6x>7t 且 3t<2x，结果为 t mod 4。余下位置用下标 (t−2x) mod 8 查表 (0,3,2,3,2,1,0,1)。下标自 0 起，余数总取非负值。在更一般的正整数缩放下，定理 1 说明如何更换 x,t。

## 重放验证

使用 `lean-toolchain` 指定的官方 Lean 4.19.0 及其 Lake。在解压目录依次执行以下命令。工程只依赖 Lean 自带的库，独立检查使用 Python 3.10 或更新版本的标准库。[Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0)

```sh
lean --version
lake build
lake env lean -t 0 ArithmeticAdditive.lean
lake env lean -t 0 CheckStatements.lean
lake env lean --run Replay.lean
python check.py
```

| 问题 | 文件与声明 |
| --- | --- |
| 全象限的值能否从小矩形推出 | `ArithmeticAdditive/Formula.lean` 的 `formula_local`。四种平移传递递推，矩形内的 221 个等式用内核 `decide` 核对 |
| 是不是原游戏的 Grundy 值 | `ArithmeticAdditive/Game.lean` 的 `scaled_value`、`arithmetic_value`、`zero_iff_options`。从原始合法走法定义递归游戏，包括两个坐标的全部余数类 |
| 图 17 的中间染色会不会漏掉或多染 | `ArithmeticAdditive/Coloring.lean` 的 `figure17`。从原坐标的两个种子和三个颜色定义可达性，两端外侧集合有严格的端点约定 |
| 周期是否还有遗漏，生成函数是否重复计数 | `ArithmeticAdditive/Geometry.lean` 的 `interior_period_iff`、`period_basis`、`zero_iff_index`、`index_injective`。后两项验证形式幂级数的系数解释 |
| 对照书面规则的独立命题 | `CheckStatements.lean` 用原坐标下的三组数另写走法关系，证明每点的值在后继中缺失，且所有更小的值均能一步抵达。它还核对正文例子的三个值和实际走法 |

`lean-check.txt` 记录了干净目录中重建及内核重放的实际输出。项目声明未引入新公理。所审计定理至多使用 Lean 的 `propext`、`Classical.choice`、`Quot.sound`。重放程序报告其检查的安全全定义声明和跳过的编译器辅助项数。核对文件完整性可用包内的 `verify_hashes.py`。[Lean 的公理说明](https://lean-lang.org/doc/reference/latest/Axioms/)

## 数值对照

`check.py` 在原始坐标逐点枚举合法选项求 mex，单独从原论文的种子向前传播颜色，再与闭式逐项比对。另一路径直接展开生成函数相应的五个参数族。程序在有任何失配时返回错误。`numerical.json` 保存实际输出和小矩形在各行的全部值。

| 对照 | 范围 | 结果 |
| --- | --- | --- |
| 原始法则的全部值与染色覆盖的零值 | 0≤X≤768，0≤Y≤1024，共 788,225 点 | 全部一致 |
| 正整数横纵尺度分别变化 | 1≤u≤5，1≤v≤7，各查 104×108 点，共 393,120 点 | 全部一致 |
| 零值生成函数的系数及唯一计数 | 769×513 个系数，共 394,497 个 | 全部一致 |

## 排版与引用

在本目录用 Tectonic 或 XeLaTeX 编译 `paper-zh.tex`、`paper-en.tex`。两种语言共用 `manuscript.tex` 和已附的矢量图 `atlas.pdf`。用 XeLaTeX 时各运行两次以解析内部引文。中文字体适配 Windows 宋体或 TeX Live 的 Fandol 字体。如需重绘图，安装 ReportLab 后可执行 `python make_figure.py`。图中的格点来自动态规划和前向染色。

`CITATION.bib` 给出本地版本的作者、题目和版本。公开时请按实际平台记录补入该版本的标识。详见 `查新与署名.md`。`priority/` 保存针对本次文件清单准备的加盐时间戳申请材料。稿内披露了 OpenAI Codex（GPT-6）在查新、推导、证明、代码与写作中的使用。当前阶段为署名作者审阅。
