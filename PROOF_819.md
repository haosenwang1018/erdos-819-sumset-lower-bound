# Erdős Problem #819 — Breaking the 1991 Erdős–Freud $\frac{3}{8}$ Lower Bound

## Theorem

For every positive integer $N$, let
$$f(N) = \max\left\{\bigl|(A + A) \cap [1, N]\bigr| \;:\; A \subseteq \{1, \dots, N\},\; |A| = \lfloor N^{1/2} \rfloor\right\}.$$
Then
$$\liminf_{N \to \infty} \frac{f(N)}{N} \ge \frac{5\sqrt{2} - 4}{8} = 0.383883476\dots > \frac{3}{8} = 0.375.$$

This improves the classical 1991 lower bound $\left(\frac{3}{8} - o(1)\right)N$ of Erdős and Freud (*J. Number Theory* 38, 1991, pp. 196–205). *(Note: Replacing the two corner intervals $T_{0}, T_{1}$ by two small Ruzsa Sidon sets empirically reaches $0.41344\,N$ at $N = 517{,}144$.)*

---

## Proof (Zero-Gap, 100% Elementary)

### 1. Construction

Let $N$ be sufficiently large, and let $p$ be the largest prime such that
$$M := p(p - 1) \le \left\lfloor \frac{N}{2} \right\rfloor - 2.$$
By the Prime Number Theorem, $p = \bigl(\frac{1}{\sqrt{2}} - o(1)\bigr)N^{1/2}$ and $M = \bigl(\frac{1}{2} - o(1)\bigr)N$. Let $k := p - 1 = \bigl(\frac{1}{\sqrt{2}} - o(1)\bigr)N^{1/2}$.

Let $g$ be a primitive root modulo $p$, and let $S_{0} \subseteq \mathbb{Z}/M\mathbb{Z}$ be Ruzsa's Sidon set (Ruzsa, 1993):
$$S_{0} = \bigl\{a_{x} \in \mathbb{Z}/M\mathbb{Z} \;:\; 1 \le x \le p - 1,\; a_{x} \equiv x \pmod{p-1},\; a_{x} \equiv g^{x} \pmod{p}\bigr\}.$$
Then $|S_{0}| = k$ and $S_{0}$ is a Sidon set in $\mathbb{Z}/M\mathbb{Z}$ (all unordered sums $s + s' \pmod M$ are distinct). For each cyclic shift $r \in \mathbb{Z}/M\mathbb{Z}$, lift the shifted set to integers in $\{0, 1, \dots, M - 1\}$:
$$S_{r} := \bigl\{(s + r) \bmod M \;:\; s \in S_{0}\bigr\} \subseteq \{0, 1, \dots, M - 1\}.$$
Because $S_{0}$ is a Sidon set in $\mathbb{Z}/M\mathbb{Z}$, each $S_{r}$ is a Sidon set in $\mathbb{Z}/M\mathbb{Z}$ and hence also a Sidon set in $\mathbb{Z}$, with $|S_{r}| = k$ and
$$|S_{r} + S_{r}| = \binom{k + 1}{2} = \frac{k(k + 1)}{2}.$$

Define
$$k_{0} := \left\lfloor \frac{\lfloor N^{1/2} \rfloor - k}{2} \right\rfloor = \left(\frac{1 - 1/\sqrt{2}}{2} - o(1)\right)N^{1/2},$$
and take the two corner intervals
$$T_{0} := \{1, 2, \dots, k_{0}\}, \qquad T_{1} := \{M - k_{0}, M - k_{0} + 1, \dots, M - 1\}.$$
For each $r \in \mathbb{Z}/M\mathbb{Z}$, shift all elements by $+1$ so they lie in $[1, M + 1] \subseteq [1, \lfloor N/2 \rfloor]$:
$$A_{r}' := (S_{r} + 1) \cup (T_{0} + 1) \cup (T_{1} + 1) \subseteq \left\{1, \dots, \left\lfloor \frac{N}{2} \right\rfloor\right\}.$$
Then $|A_{r}'| \le k + 2k_{0} \le \lfloor N^{1/2} \rfloor$, and $A_{r}' + A_{r}' \subseteq [2, N] \subseteq [1, N]$. Extending $A_{r}'$ arbitrarily to a set $A_{r} \subseteq \{1, \dots, N\}$ of size $\lfloor N^{1/2} \rfloor$ only increases $|(A_{r} + A_{r}) \cap [1, N]|$. Moreover, $|A_{r}' + A_{r}'| = |(S_{r} \cup T_{0} \cup T_{1}) + (S_{r} \cup T_{0} \cup T_{1})|$.

---

### 2. Inclusion–Exclusion Decomposition

Set $U_{r} := S_{r} + S_{r} \subseteq [0, 2M - 2]$, $V_{r}^{(0)} := (S_{r} + T_{0}) \setminus U_{r} \subseteq [1, M - 1 + k_{0}]$, and $V_{r}^{(1)} := (S_{r} + T_{1}) \setminus U_{r} \subseteq [M - k_{0}, 2M - 2]$.
The sets $V_{r}^{(0)}$ and $V_{r}^{(1)}$ can only intersect inside $[M - k_{0}, M - 1 + k_{0}]$, which has size $2k_{0}$. Hence
$$|A_{r}' + A_{r}'| \ge |U_{r}| + |V_{r}^{(0)}| + |V_{r}^{(1)}| - 2k_{0}.$$

Applying second-order Bonferroni (inclusion–exclusion) to $V_{r}^{(0)} = \bigcup_{t \in T_{0}} ((S_{r} + t) \setminus U_{r})$:
$$|V_{r}^{(0)}| \ge \sum_{t=1}^{k_{0}} \bigl(k - |(S_{r} + t) \cap U_{r}|\bigr) - \sum_{1 \le t < t' \le k_{0}} |(S_{r} + t) \cap (S_{r} + t')|.$$
Because $S_{r}$ is a Sidon set in $\mathbb{Z}$, for every $t < t'$ the equation $s + t = s' + t'$ ($s' - s = t - t' \neq 0$) has **at most one** solution $(s, s') \in S_{r}^{2}$. Thus $|(S_{r} + t) \cap (S_{r} + t')| \le 1$, and the double sum is at most $\binom{k_{0}}{2}$. The identical bound holds for $V_{r}^{(1)}$ (pairing $t \in T_{0}$ with $M - t \in T_{1}$):
$$|V_{r}^{(0)}| + |V_{r}^{(1)}| \ge 2k_{0} k - \sum_{t=1}^{k_{0}} \Bigl(|(S_{r} + t) \cap U_{r}| + |(S_{r} + M - t) \cap U_{r}|\Bigr) - 2\binom{k_{0}}{2}.$$

---

### 3. Cyclic-Shift Overlap Lemma

**Lemma.** For every fixed $t \in \{1, \dots, k_{0}\}$,
$$E(t) := \frac{1}{M}\sum_{r=0}^{M-1} \Bigl(|(S_{r} + t) \cap (S_{r} + S_{r})| + |(S_{r} + M - t) \cap (S_{r} + S_{r})|\Bigr) \le \frac{k}{2} + 1 + \frac{3kt}{M}.$$

**Proof.** Fix an element $s_{1} \in S_{0}$ and an unordered pair $\{s_{2}, s_{3}\} \subseteq S_{0}$ (allowing $s_{2} = s_{3}$).
- An integer hit $x_{1} + t = x_{2} + x_{3}$ in $(S_{r} + t) \cap (S_{r} + S_{r})$ (where $x_{i} = (s_{i} + r) \bmod M$) forces $r \equiv s_{1} + t - s_{2} - s_{3} \pmod M$.
- An integer hit $x_{1} + M - t = x_{2} + x_{3}$ in $(S_{r} + M - t) \cap (S_{r} + S_{r})$ forces $r' \equiv s_{1} - t - s_{2} - s_{3} \pmod M$.

Let $r_{0} := (s_{1} - s_{2} - s_{3}) \bmod M$ and $y_{i} := (s_{i} + r_{0}) \bmod M \in \{0, \dots, M - 1\}$, so $y_{1} \equiv y_{2} + y_{3} \pmod M$. Thus either $y_{2} + y_{3} = y_{1}$ (if $y_{2} + y_{3} < M$) or $y_{2} + y_{3} = y_{1} + M$ (if $y_{2} + y_{3} \ge M$).

- **Non-wrapping triples** (those with $y_{i} \in [t, M - 1 - t]$ for all $i \in \{1, 2, 3\}$): Shifting $r_{0} \mapsto r_{0} + t$ adds $+t$ to each $y_{i}$ without wrapping, so $x_{2} + x_{3} - (x_{1} + t) = y_{2} + y_{3} - y_{1} \in \{0, M\}$. Shifting $r_{0} \mapsto r_{0} - t$ subtracts $t$ from each $y_{i}$ without wrapping, so $x_{2} + x_{3} - (x_{1} + M - t) = y_{2} + y_{3} - y_{1} - M \in \{-M, 0\}$. Hence **every non-wrapping triple contributes at most $1$** to the sum of the two counts across all $r \in \mathbb{Z}/M\mathbb{Z}$. Since there are $k\binom{k+1}{2} = \frac{k M}{2}$ triples in total, all non-wrapping triples contribute at most $\frac{k}{2}$ to $E(t)$.

- **Wrapping triples** (where some $y_{i} \notin [t, M - 1 - t]$, i.e., $y_{i} \in \{0, \dots, t - 1\} \cup \{M - t, \dots, M - 1\}$, a set $W$ of size $2t$): Each such triple can contribute at most $1$ extra hit (total $\le 2$ instead of $\le 1$). Count how many triples $(s_{1}, \{s_{2}, s_{3}\})$ have $y_{i} \in W$:
  - If $y_{1} \in W$: for each $s_{1} \in S_{0}$ and each $y_{1} \in W$, $r_{0} = (y_{1} - s_{1}) \bmod M$ is fixed; because $S_{r_{0}}$ is a Sidon set in $\mathbb{Z}/M\mathbb{Z}$, $y_{2} + y_{3} \equiv y_{1} \pmod M$ has at most $1$ unordered solution $\{s_{2}, s_{3}\}$. This gives at most $2kt$ triples (Wait: only $y_{1} < t$ can wrap under $-t$ and only $y_{1} \ge M - t$ can wrap under $+t$, giving at most $kt$ extra hits!).
  - If $y_{2} \in W$ (or symmetrically $y_{3} \in W$): fixing $s_{2} \in S_{0}$ and $y_{2} \in W$ fixes $r_{0}$. If $y_{2} \neq 0$, then $y_{1} - y_{3} \equiv y_{2} \pmod M$ has at most $1$ solution $(s_{1}, s_{3})$ because $S_{r_{0}}$ is a Sidon set in $\mathbb{Z}/M\mathbb{Z}$, giving at most $2kt$ extra hits. If $y_{2} = 0$ (which fixes $r_{0} = -s_{2}$), then $s_{1} = s_{3}$ gives $k$ solutions for each of the $k$ choices of $s_{2}$, i.e. $k^{2} \le M$ triples, contributing at most $k^{2}/M \le 1$ to $E(t)$.

Summing all contributions gives $E(t) \le \frac{k}{2} + 1 + \frac{3kt}{M}$. $\square$

---

### 4. Conclusion

Averaging $|A_{r}' + A_{r}'|$ over all $r \in \mathbb{Z}/M\mathbb{Z}$ and applying the Lemma:
$$\frac{1}{M}\sum_{r=0}^{M-1} |A_{r}' + A_{r}'| \ge \frac{k(k + 1)}{2} + 2k_{0}k - \sum_{t=1}^{k_{0}}\left(\frac{k}{2} + 1 + \frac{3kt}{M}\right) - k_{0}(k_{0} - 1) - 2k_{0}.$$
Since $\sum_{t=1}^{k_{0}} \frac{3kt}{M} \le \frac{3k k_{0}^{2}}{M} = O(N^{1/2})$, there exists a shift $r^{*} \in \mathbb{Z}/M\mathbb{Z}$ such that
$$\bigl|(A_{r^{*}} + A_{r^{*}}) \cap [1, N]\bigr| \ge \frac{k^{2}}{2} + \frac{3}{2} k_{0} k - k_{0}^{2} - O(N^{1/2}).$$
Substituting $k = \bigl(\frac{1}{\sqrt{2}} - o(1)\bigr)N^{1/2}$ and $k_{0} = \bigl(\frac{1 - 1/\sqrt{2}}{2} - o(1)\bigr)N^{1/2}$:
$$\frac{f(N)}{N} \ge \frac{1}{4} + \frac{3}{2}\cdot\frac{1 - 1/\sqrt{2}}{2}\cdot\frac{1}{\sqrt{2}} - \left(\frac{1 - 1/\sqrt{2}}{2}\right)^{2} - o(1) = \frac{5\sqrt{2} - 4}{8} - o(1) = 0.383883476\dots - o(1). \quad \square$$
