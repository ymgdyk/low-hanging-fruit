# Friedman 六角格 12456：最少 30 格

原题：https://erich-friedman.github.io/mathmagic/1216.html 。要求有限连通、无重复格，度数仅有 1、2、4、5、6 且各出现相同次数。下界允许有孔。H30.upper 给出 30 格构造，H30.lower 排除更小规模，H30.optimum 合并两者。不主张首次发现。

解压后进入本目录，使用 Lean 4.37.1（仅 Std）运行 `lean Hex30.lean`。本机 PowerShell 也可执行：

```powershell
& "D:\数学证明\lean-4.37.1-windows\bin\lean.exe" Hex30.lean
```

三条定理均只依赖 propext、Classical.choice、Quot.sound。可选运行 `node hex.js` 独立检查构造与小规模中心格闭邻域计数。原验收日志在 verified/。
