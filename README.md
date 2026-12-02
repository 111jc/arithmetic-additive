# 一个二维加法减法博弈的完整 Grundy 值与染色证明

复现包 v1.0.0 已在 Zenodo 归档，版本 DOI 为 `10.5281/zenodo.24741879`。[Zenodo 归档](https://doi.org/10.5281/zenodo.24741879) · [GitHub Release](https://github.com/111jc/arithmetic-additive/releases/tag/v1.0.0)

[中文阅读稿](paper/zh.pdf) · [英文阅读稿](paper/en.pdf) · [本次运行日志](review/run.log)

对具体二维步集 {(1,2),(3,4),(4,6)} 给出全象限的分区公式，证明前作图 17 的染色刻画，并确定中间区域的周期格。

## 复核结果与发表范围

九项指定定理通过内核重放。788,225 个格点直接递推，35 组缩放测试和归档 JSON 一致。

图 17 的规则与研究问题归原作者。结论针对这组动作与论文规定的缩放。 [Larsson、Saha 与 Yokoo，图 17](https://arxiv.org/html/2307.12458v4#S9)

仓库引用条目沿用稿内姓名梁家聪（Jiacong Liang），版本状态为作者审阅稿。[引用条目](CITATION.cff)

## 代码、原稿与证据

[印刷定理的 Lean 对照](source/CheckStatements.lean) · [数值结果](source/numerical.json) · [原稿说明](source/README.md)

`source/` 保存核验时所用的原版工程和原稿相对路径。`paper/` 给出本次整理的阅读稿，原稿版本或本地校订号为 1.0。[文件摘要](FILES.sha256)

## 复现

需要Lean 4.19.0、Lake、Python 3.10+。在整理总库根目录运行以下命令。脚本在临时目录中从源码构建，逐项核对 SHA-256 与原包清单，输出写到 `verification-run/`。

```sh
python research/verify.py arithmetic-additive
```

单项导出包根目录的对应命令为 `python verify.py`。可用 `--lean-bin` 指定 Lean 与 Lake 的 bin 目录。[本项复核命令](checks.json)

## 引用与许可

作者为梁家聪（Jiacong Liang）。代码及 Lean 证明采用 MIT，论文和自制图表采用 CC BY 4.0，第三方材料沿用原许可。[引用信息](CITATION.cff) · [许可适用范围与全文](LICENSE)
