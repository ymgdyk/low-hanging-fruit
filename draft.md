

**The least exception to Conjecture 2 in OEIS A308644**

**Abstract.** Zhi-Wei Sun conjectured that every positive integer is represented by each of two restricted sums of one exponential and two quadratic terms. The least exception is 7,654,105. It occurs for parameter 3, not for parameter 1. A table of local obstructions proves nonrepresentation, and a bitset certificate checked by the Lean kernel establishes coverage below the exception.

**1. Statement.** Put (Q_{k,s}(x)=x(kx+s)/2). Let (R_r) consist of (9^a16^b+Q_{3,1}(c)+Q_{7,r}(d)) for nonnegative integers (a,b) and arbitrary integers (c,d). [Conjecture 2 in OEIS A308644](https://oeis.org/A308644), distinct from the conjecture concerning the sequence itself, asserts that every positive integer lies in both (R_1) and (R_3). The present (r=1,3) formulation appears in [revision 16, dated June 14, 2019](https://oeis.org/history/view?seq=A308644&v=16).

**Theorem.** Write (N=7{,}654{,}105). All positive integers below (N) lie in both sets, while (N\in R_1\setminus R_3). This does not address universality of (R_1) above (N).

**2. Nonrepresentation.** Each quadratic summand is a nonnegative integer, so any representation requires (t=9^a16^b\le N). A representation in (R_3) would give
[
H=168(N-t)+34=7X^2+3Y^2,qquad X=6c+1,quad Y=14d+3.
]
The following rows, indexed by (a=0,\ldots,7), list a prime for each admissible (b), starting at zero:

```text
577 149 13 79 61 13
13 61 67 13 467
29 13 167 53 13
401 127 13 563
13 131 29
47 13
211
13
```

In each case (p\mid H), (p^2\nmid H), and (-21) is a quadratic nonresidue modulo (p). If (Y\not\equiv0\pmod p), then ((7X/Y)^2\equiv-21\pmod p), a contradiction. Thus (p\mid Y) and then (p\mid X), contrary to (p^2\nmid H). By contrast, (N=1+Q_{3,1}(1564)+Q_{7,1}(-1067)=1+3{,}669{,}926+3{,}984{,}178).

**3. Coverage below the exception.** Row (s) and bit (i) represent the integer (256i+s), where (0\le s<256). Starting with the singleton zero, take successive unions of translates by (Q_{3,1}(c)) for (-2259\le c\le2259), by (Q_{7,r}(d)) for (-1480\le d\le1480), and by the 27 powers (t) above. At each stage an occupied bit yields a witness by appending the translating parameter to the witness from the preceding stage. The final rows contain the entire target mask for ([1,N]) when (r=1) and for ([1,N-1]) when (r=3). These are positive coverage checks; the bounded parameter lists need not exhaust all representations. The generator supplies integer masks. Lean independently checks the shift and union identities and proves that occupied bits imply actual representations. Together with the local obstructions, this proves the theorem. No priority claim is made.


