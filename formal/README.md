# A complete Lean proof for MathOverflow 485037

**Vincent M. Stark · 20 December 2026**

[Proof.lean](Proof.lean) proves the [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/01f87703a86c09ba691790ae5fb07112aa67be3f/statements/mo-485037.lean) for [Zhi-Wei Sun’s question](https://mathoverflow.net/questions/485037). A perfect power is an integer $b^e$ with $b,e\ge 2$. The Fibonacci indices satisfy $2<m<n$, and the Lucas indices satisfy $0\le m<n$. The final theorem identifies the **sets of values**.

| Sequence | Values | Witnesses for inclusion |
|---|---|---|
| Fibonacci | $16$ | $F_3F_6$ |
| Lucas | $8,36,4$ | $L_0L_3$, $L_0L_6$, $L_1L_3$ |

The [preprint](../LucasProducts.pdf) proves the new Lucas result and cites earlier work on the other cases. This supplement proves all cases inside Lean. Its final declaration is `OMA.S_mo_485037.main`. The statement file with a placeholder is never imported. The definitions of the Lucas sequence and of a perfect power, and the theorem signature, are copied exactly. The verifier reconstructs the upstream file in memory and checks its SHA256 digest.

## Reproduction

Use a clean LF checkout on Linux with Git, Python 3.10 or newer, and [elan](https://github.com/leanprover/elan). Run from the top level of this repository. A new build needs the Lean toolchain, the Mathlib cache and space for the external library.

```sh
git clone https://github.com/Siddhartha-Mahajan/suranyi-lean.git suranyi-lean
git -C suranyi-lean checkout --detach 4bed305bd6c6483ccb9302893305b21e50e759c0
(cd suranyi-lean && lake exe cache get)
python3 formal/verify.py ./suranyi-lean
```

If the required OAI modules have already been built, append `--prebuilt`. The verifier checks the source and build configuration against the pinned snapshot, creates an empty temporary build directory, compiles [Proof.lean](Proof.lean) and checks the axiom report. It then runs `leanchecker` on the new declarations and runs `leanchecker-paranoid` when that binary is available. For a more resource-intensive replay of the imported environment as well, append `--fresh`.

The [verification log](verification.txt) uses Lean 4.35.0-rc2 with Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`. The axiom check gives exactly `propext`, `Classical.choice` and `Quot.sound`. The verifiers are Lean kernel checks. They do not establish priority, peer review or acceptance by Left to Solve.

## Proof guide

* **Sections 1–5** use OpenAI’s hexagonal comparison for the two signs of a square root of a ratio of conjugate units. In the Fibonacci case their difference introduces a factor of $\sqrt5$. For a prime $p\ge7$ shared by both terms and dividing neither index, the valuations agree. An odd prime exponent therefore excludes multiplicities one and two at such primes. The competing upper and lower bounds are inconsistent at every larger index $n\ge1100$.
* **Sections 6–12** use the Fibonacci recurrence modulo a prime congruent to 3 modulo 4. If $4\mid k$ and $k>0$, there is such a prime for which the pair $(F_k,F_{k+1})$ reduces to $(0,-1)$. Applying this to sums or differences of indices obstructs squares. A gcd descent, a residue table modulo 16 and the Lucas triple-angle identity finish the exceptional cases.
* **Sections 13–15** check both sequences through $n=1100$ by kernel reduction. From a term $X$ and the product $P$ of earlier eligible terms, the code proposes a divisor $r$ and verifies that $r$ is coprime to both $P$ and $X/r$. Thus a prime-exponent power product forces $r$ itself to be a power. Each $r$ is smaller than $2^{97}$, or it is smaller than $256^{97}$ and coprime to $255!$. Both tests force the exponent below 97. For each remaining prime $q$ a prime $p=qk+1$ with $r^k\bmod p$ outside $\{0,1\}$ excludes the power by Fermat’s theorem. Lean checks the table of exponents, every auxiliary prime and every residue obstruction. Small exceptional indices are tested directly. No Python result enters the proof.
* **Section 16** takes a prime divisor of an arbitrary exponent, combines the finite, square and large-index cases, and supplies witnesses for all four product values.

## Attribution

[The manuscript](../LucasProducts.pdf) gives the mathematical sources. The classification for Fibonacci products was proved by Bugeaud, Luca, Mignotte and Siksek. McDaniel and Ribenboim and the references in Luca and Patel cover the relevant Lucas squares. The two-sign construction builds on Santiago Pineda Montoya. The proof imports OpenAI’s spectral inequality through [Siddhartha Mahajan’s pinned distribution](https://github.com/Siddhartha-Mahajan/suranyi-lean/tree/4bed305bd6c6483ccb9302893305b21e50e759c0), whose [patch record](https://github.com/Siddhartha-Mahajan/suranyi-lean/blob/4bed305bd6c6483ccb9302893305b21e50e759c0/OAI/PATCHES.md) identifies the underlying OpenAI source.

The statement was formalized by @llostinthesauce. Its definitions and signature are reproduced with the placeholder replaced by a proof. See the [upstream notices](NOTICE.upstream) and [Apache License 2.0](LICENSE) for the Lean source.

OpenAI Codex developed the argument, wrote and checked the proof and prepared this supplement under Vincent M. Stark’s direction.
