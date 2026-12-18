# OEIS A308644 猜想 2：最小反例

原题：https://oeis.org/A308644 。Least.lean 的 leastFailure 证明 7654105 在 r=3 不可表示，在 r=1 可表示，所有更小正整数在两支均可表示。不主张 r=1 对更大整数恒成立或首次发现。draft.md 为英文草稿。

解压后进入本目录。需要 Python 3.10+ 和 Lean 4.37.1（仅 Std）。Lean 在 PATH 中时运行 `python build.py`，否则运行：

```powershell
python build.py "D:\数学证明\lean-4.37.1-windows\bin\lean.exe"
```

已含全部 76 个 Lean 模块，无须先生成。可选 `python gen.py` 会重新生成证书源码。内存紧张时先设 `$env:LEAN_JOBS=1`。编译结果查看 progress.txt、Least.log 和 Final.log；原验收日志保存在 verified/。`python check_sun.py` 可另做整数枚举。证明依赖 propext、Classical.choice、Quot.sound。
