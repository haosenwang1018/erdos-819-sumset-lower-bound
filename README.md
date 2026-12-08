# Erdős Problem #819 — Breaking the 1991 Erdős–Freud $\frac{3}{8}$ Lower Bound

This repository contains a self-contained, 100% elementary proof and independent verification script improving the 1991 Erdős–Freud lower bound on **Erdős Problem #819**.

## Main Result

Let
$$f(N) = \max\left\{\bigl|(A + A) \cap [1, N]\bigr| \;:\; A \subseteq \{1, \dots, N\},\; |A| = \lfloor N^{1/2} \rfloor\right\}.$$
Then
$$\liminf_{N \to \infty} \frac{f(N)}{N} \ge \frac{5\sqrt{2} - 4}{8} = 0.383883476\dots > \frac{3}{8} = 0.375.$$

- **Proof:** [`PROOF_819.md`](PROOF_819.md) (1-page elementary proof using a cyclic shift of Ruzsa's Sidon set $S_{r} \subseteq [0, M-1]$ for $M = p(p-1) \le \lfloor N/2 \rfloor - 2$, two corner intervals $T_{0} = \{1, \dots, k_{0}\}$ and $T_{1} = \{M - k_{0}, \dots, M - 1\}$, second-order Bonferroni with $|(S_{r}+t)\cap(S_{r}+t')| \le 1$, and an exact cyclic-shift overlap lemma).
- **Empirical companion:** Replacing the corner intervals $T_{0}, T_{1}$ by two small Ruzsa Sidon sets reaches `0.41344` at $N = 517{,}144$.
- **Independent verification:**
  ```bash
  python3 verify_819.py
  ```

## Attribution & License

Developed by Haosen Wang (`haosenwang1018`) with AI assistance. Released under the MIT License.
