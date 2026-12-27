# A Formal Disproof of MathOverflow 109489 in Lean 4

This repository provides a self-contained, formally verified disproof in **Lean 4** (depending only on **Mathlib**) of **MathOverflow Question 109489**: *"Making a graph well-covered without changing its Shannon capacity"*, posed by Tobias Fritz in October 2012.

The proof was constructed in collaboration with AI agent (Codex + GPT-6.2 Astra) for the [Left to Solve](https://lefttosolve.com/) project, where it has been merged as [`proofs/mo-109489.lean`](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-109489.lean) against the project's formal statement [`statements/mo-109489.lean`](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-109489.lean). This repository repackages both the statement and the disproof as a standalone Lake project.

We construct an explicit finite simple graph $`G`$ on $`105{,}933`$ vertices satisfying

```math
\alpha(G) = \Theta(G) = 3483
```

such that no finite well-covered simple graph $`H`$ containing $`G`$ as an induced subgraph can satisfy $`\Theta(H) = \Theta(G)`$—even if the requirement $`\alpha(H) = \alpha(G)`$ is omitted. The upper bound $`\Theta(G) \le 3483`$ combines a vertex-weighted Lovász $`\vartheta`$-type positive semidefinite kernel and a vertex-weighted Haemers matrix-rank bound (both built over the 27 lines on a cubic surface / the Schläfli graph) via the Cauchy–Schwarz inequality.

---

## 1. Original Problem Statement

* **Source**: Tobias Fritz, *"making a graph well-covered without changing its Shannon capacity"*, MathOverflow Question 109489 (posted October 12, 2012), <https://mathoverflow.net/questions/109489/making-a-graph-well-covered-without-changing-its-shannon-capacity>
* **Companion question**: Tobias Fritz, *"graphs with independence number = Shannon capacity"*, MathOverflow Question 108851 (posted October 4, 2012), <https://mathoverflow.net/questions/108851/graphs-with-independence-number-shannon-capacity>

Let $`G = (V, E)`$ be a finite simple (undirected, loopless) graph:

1. **Independence number $`\alpha(G)`$**: the maximum cardinality of an independent set in $`G`$.
2. **Strong graph power $`G^{\boxtimes k}`$**: the graph on $`V^k`$ in which two distinct $`k`$-tuples $`x \neq y`$ are adjacent if and only if for every coordinate $`i \in \lbrace 1, \dots, k\rbrace`$, either $`x_i = y_i`$ or $`\lbrace x_i, y_i\rbrace \in E`$.
3. **Shannon capacity $`\Theta(G)`$**:

   ```math
   \Theta(G) = \sup_{k \ge 1} \alpha(G^{\boxtimes k})^{1/k} = \lim_{k \to \infty} \alpha(G^{\boxtimes k})^{1/k},
   ```

   where equality between the supremum and the limit holds by supermultiplicativity $`\alpha(G^{\boxtimes (k+m)}) \ge \alpha(G^{\boxtimes k})\,\alpha(G^{\boxtimes m})`$.
4. **Well-covered graph**: a graph in which every inclusion-maximal independent set has the same cardinality (equivalently, every maximal independent set has size $`\alpha(G)`$).

**Question (MathOverflow 109489).** *Given a finite simple graph $`G`$, can one always add new vertices so that $`G`$ embeds as an induced subgraph into some finite well-covered simple graph $`H`$ with $`\alpha(H) = \alpha(G)`$ and $`\Theta(H) = \Theta(G)`$?*

### Main Formal Results

```lean
def Statement : Prop :=
  ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      Nonempty (G ↪g H) ∧
      WellCovered H ∧
      H.indepNum = G.indepNum ∧
      shannonCapacity H = shannonCapacity G
```

Here `G ↪g H` (`SimpleGraph.Embedding G H`) is an injective vertex map $`f : V \hookrightarrow \mathrm{Fin}\,n`$ satisfying $`H.\mathrm{Adj}(f(u), f(v)) \iff G.\mathrm{Adj}(u, v)`$, i.e., an isomorphism onto an induced subgraph of $`H`$.

In [`Mo109489/Proof.lean`](Mo109489/Proof.lean), we prove its negation (`Mo109489.disproof`), as well as the stronger refutation dropping `H.indepNum = G.indepNum` (`Mo109489.disproof_without_indepNum`):

```lean
theorem disproof : ¬ Statement.{u}

theorem disproof_without_indepNum : ¬ ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      Nonempty (G ↪g H) ∧
      WellCovered H ∧
      shannonCapacity H = shannonCapacity G
```

---

## 2. Proof Overview

### Why Dual Weighted Certificates?

A natural strategy to refute uniformization into well-covered graphs is to start with a graph $`G`$ satisfying $`\alpha(G) = \Theta(G) = M`$ that contains an "incomplete" independent set $`\mathcal{R}`$ of size $`M - \delta`$ ($`\delta \gt 0`$). Any well-covered induced supergraph $`H \supseteq G`$ with $`\alpha(H) \ge M`$ must extend $`\mathcal{R}`$ to a maximal independent set of size $`\alpha(H) \ge M`$, thereby supplying at least $`\delta`$ new vertices that are pairwise non-adjacent and non-adjacent to $`\mathcal{R}`$. One then aims to pair these $`\delta`$ new vertices with existing parts of $`G`$ in $`H^{\boxtimes 2}`$ to exceed $`M^2`$ independent pairs.

However, a *single* standard upper bound on Shannon capacity (such as Lovász's $`\vartheta(G)`$ alone or Haemers' rank bound $`\mathcal{R}_{\mathbb{R}}(G)`$ alone) cannot simultaneously certify $`\Theta(G) \le M`$ while leaving enough room in $`G^{\boxtimes 2}`$ for $`\delta`$ completions of $`\mathcal{R}`$ to push $`\alpha(H^{\boxtimes 2})`$ strictly above $`M^2`$: any single sub-additive/multiplicative witness that tightly bounds $`G`$ tends to forbid the complementary rectangles needed in $`H^{\boxtimes 2}`$.

To overcome this, we combine two incompatible upper-bound mechanisms—a PSD kernel bound (Lovász $`\vartheta`$) and a biorthogonal rank bound (Haemers rank)—on a graph join (complement of a disjoint union of channels), introducing per-vertex weights $`w_p(x), w_q(x) \gt 0`$ with $`w_p(x)\,w_q(x) \ge 1`$ and coupling the two weighted code sums via the Cauchy–Schwarz inequality.

---

### Step 1: The 27 Lines on a Cubic Surface and the Schläfli Graph

Let $`I = \mathrm{Fin}\,27`$ index the 27 lines on a smooth cubic surface (6 exceptional curves, 6 conics, and 15 connecting lines). This configuration supplies:

* **The 16-regular Schläfli graph** $`\mathrm{adj}(i, j)`$ ($`\mathrm{SRG}(27, 16, 10, 8)`$).
* **Two centered PSD integer Gram matrices** $`X_u, X_v \in \mathbb{Z}^{27 \times 27}`$ (`xu`, `xv`):
  * $`X_u(i, i) = 4`$, $`X_u(i, j) = 1`$ if $`\mathrm{adj}(i, j)`$, $`X_u(i, j) = -2`$ if $`i \neq j \land \neg\mathrm{adj}(i, j)`$, and $`X_u^2 = 18 X_u`$.
  * $`X_v(i, i) = 40`$, $`X_v(i, j) = -5`$ if $`\mathrm{adj}(i, j)`$, $`X_v(i, j) = 4`$ if $`i \neq j \land \neg\mathrm{adj}(i, j)`$, and $`X_v^2 = 54 X_v`$.
* **Haemers' 7-dimensional integer biorthogonal representation** $`p_A, p_B : I \to \mathbb{Z}^7`$ (`pA`, `pB`):
  * $`\langle p_A(i), p_B(i) \rangle = 1`$ for all $`i \in I`$,
  * $`\langle p_A(i), p_B(j) \rangle = 0`$ whenever $`\mathrm{adj}(i, j)`$,
  * Every $`p_B(i)`$ contains at least one coordinate equal to $`1`$ (`pivot`), allowing elementary dual-basis completion in $`\mathbb{R}^7`$.

All of these finite integer identities are verified directly inside Lean's trusted kernel via `decide +kernel` (`Counter.lineData` and `Counter.pivot`).

---

### Step 2: Construction of the Confusability Graph $`G`$

Set $`M = 3483`$. The vertex set `Letter` of $`G`$ is a disjoint union of independent groups indexed by `Gr`:

| Group family | Number of groups | Group size $`\mathrm{size}(g)`$ | Rank parameter $`p(g)`$ | PSD parameter $`q(g)`$ | Weight $`w_p = p/\mathrm{size}`$ | Weight $`w_q = q/\mathrm{size}`$ | Product $`w_p \cdot w_q`$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $`K`$ | $`1`$ | $`3483`$ | $`3483`$ | $`3483`$ | $`1`$ | $`1`$ | $`1`$ |
| $`R_i`$ ($`i \in I`$) | $`27`$ | $`127`$ | $`129`$ | $`127^2 / 129`$ | $`129 / 127`$ | $`127 / 129`$ | $`1`$ |
| $`U_i`$ ($`i \in I`$) | $`27`$ | $`144`$ | $`129`$ | $`144^2 / 129`$ | $`129 / 144`$ | $`144 / 129`$ | $`1`$ |
| $`V_i`$ ($`i \in I`$) | $`27`$ | $`294`$ | $`294`$ | $`294`$ | $`1`$ | $`1`$ | $`1`$ |
| $`Z_i`$ ($`i \in I`$) | $`27`$ | $`3189`$ | $`3189`$ | $`3189`$ | $`1`$ | $`1`$ | $`1`$ |
| $`Y`$ | $`1`$ | $`1092`$ | $`1425`$ | $`837`$ | $`1425 / 1092`$ | $`837 / 1092`$ | $`\frac{1192725}{1192464} \gt 1`$ |

The total number of vertices is:

```math
|V(G)| = 3483 + 27(127 + 144 + 294 + 3189) + 1092 = 105{,}933.
```

Each group is an independent set in $`G`$. Two vertices from distinct groups $`g \neq h`$ are non-adjacent (distinguishable) in $`G`$ if and only if $`\mathrm{sep}(g, h)`$ holds, where $`\mathrm{sep}`$ is the symmetric relation defined solely by:

* **Channel 1 ($`\lbrace R_i, U_i\rbrace`$)**:
  * $`\mathrm{sep}(R_i, R_j)`$ for $`i \neq j`$,
  * $`\mathrm{sep}(R_i, U_j)`$ for $`i \neq j`$,
  * $`\mathrm{sep}(U_i, U_j)`$ for $`i \neq j`$ with $`\neg\mathrm{adj}(i, j)`$.
* **Channel 2 ($`\lbrace V_i, Z_i, Y\rbrace`$)**:
  * $`\mathrm{sep}(V_i, V_j)`$ when $`\mathrm{adj}(i, j)`$,
  * $`\mathrm{sep}(Z_i, V_i)`$ for each $`i \in I`$,
  * $`\mathrm{sep}(V_i, Y)`$ for all $`i \in I`$.

All other pairs of distinct groups (in particular, $`K`$ versus everything outside $`K`$, and Channel 1 versus Channel 2) have $`\neg\mathrm{sep}(g, h)`$ and are therefore completely adjacent in $`G`$. Consequently, $`G`$ is a graph join $`G_K \ast G_1 \ast G_2`$ (connected of diameter $`2`$).

---

### Step 3: Upper Bound $`\Theta(G) \le 3483`$

Let $`\mathcal{C} \subseteq V(G)^n`$ be any independent set in $`G^{\boxtimes n}`$, so any two distinct words $`c \neq c' \in \mathcal{C}`$ have at least one coordinate $`t`$ where $`c_t \neq c'_t`$ and $`\lbrace c_t, c'_t\rbrace \notin E(G)`$.

1. **Weighted PSD Kernel Bound (`Counter.qbound`)**:
   Using the inductive cone `Cone` of finite nonnegative sums of rank-one kernels $`v(x)v(y)`$, we construct a group kernel $`K_{\mathrm{group}}`$ from the 27-point centering kernel, $`X_u`$, and $`X_v`$ (with parameters $`\alpha = \frac{27 \cdot 127^2 / 129}{3483}`$ and $`\beta = \frac{9 \cdot 294}{3483}`$) satisfying $`K_{\mathrm{group}}(g, h) = -1`$ whenever $`\mathrm{sep}(g, h)`$ and $`1 + K_{\mathrm{group}}(g, g) \le M / q(g)`$. Multiplying $`(1 + K_{\mathrm{group}})`$ by an intra-group centering factor $`(1 + K_{\mathrm{clone}})`$ gives a kernel $`Q`$ on `Letter` such that:
   * $`Q - 1 \in \mathrm{Cone}`$ (so $`\sum_{x, y} a_x a_y Q(x, y) \ge \left(\sum_x a_x\right)^2`$),
   * $`Q(x, y) = 0`$ whenever $`x \neq y`$ and $`\lbrace x, y\rbrace \notin E(G)`$,
   * $`w_q(x)\,Q(x, x) \le M`$ for all $`x \in V(G)`$.

   Taking the $`n`$-fold tensor product $`B(c, c') = \prod_{t=1}^n Q(c_t, c'_t)`$ and evaluating against $`a(c) = \prod_{t=1}^n w_q(c_t) \gt 0`$, all off-diagonal terms vanish on $`\mathcal{C}`$, yielding:

   ```math
   \left(\sum_{c \in \mathcal{C}} a(c)\right)^2 \le \sum_{c \in \mathcal{C}} a(c)^2 B(c, c) \le M^n \sum_{c \in \mathcal{C}} a(c) \implies \sum_{c \in \mathcal{C}} \prod_{t=1}^n w_q(c_t) \le M^n.
   ```

2. **Weighted Biorthogonal Rank Bound (`Counter.pbound`)**:
   For each $`i \in I`$, choosing a pivot coordinate where $`p_B(i)`$ equals $`1`$ explicitly extends $`(p_A(i), p_B(i))`$ to dual bases of $`\mathbb{R}^7`$: 1 primal/dual vector used for $`V_i`$ (tensored with $`\mathbb{R}^{294}`$) and 6 complementary primal/dual vectors used for $`Z_i`$ (tensored with $`\mathbb{R}^{294}`$ and direct-summed with $`\mathbb{R}^{1425}`$, matching $`6 \times 294 + 1425 = 3189`$), while $`Y`$ occupies the back $`\mathbb{R}^{1425}`$ block. Notice that:

   ```math
   7 \times 294 + 1425 = 2058 + 1425 = 3483 = M, \qquad 27 \times 129 = 3483 = M.
   ```

   Thus Channel 2 packs into $`\mathbb{R}^{3483}`$, Channel 1 packs $`R_i`$ and $`U_i`$ (which satisfy $`\neg\mathrm{sep}(R_i, U_i)`$) into the same $`i`$-th block of $`\mathbb{R}^{27 \times 129} \cong \mathbb{R}^{3483}`$, and $`K`$ uses the standard basis of $`\mathbb{R}^{3483}`$.

   Clearing rational denominators with $`\mathrm{den} = 127 \cdot 144 \cdot 1092`$, each vertex $`x`$ in group $`g`$ receives $`\mathrm{mult}(g) = \mathrm{den} \cdot p(g) / \mathrm{size}(g) \in \mathbb{N}`$ biorthogonal slot vectors in $`\mathbb{R}^{M \cdot \mathrm{den}}`$. Tensoring over $`n`$ coordinates produces $`\sum_{c \in \mathcal{C}} \prod_{t=1}^n \mathrm{mult}(c_t)`$ biorthogonal pairs in $`(\mathbb{R}^{M \cdot \mathrm{den}})^{\otimes n}`$, so matrix rank (`Counter.rankBound`) gives:

   ```math
   \sum_{c \in \mathcal{C}} \prod_{t=1}^n \mathrm{mult}(c_t) \le (M \cdot \mathrm{den})^n \implies \sum_{c \in \mathcal{C}} \prod_{t=1}^n w_p(c_t) \le M^n.
   ```

3. **Cauchy–Schwarz Synthesis (`Counter.length_bound`, `Counter.alpha_upper`)**:
   Since $`w_p(x)\,w_q(x) \ge 1`$ for every $`x \in V(G)`$ (`Counter.pq`), Cauchy–Schwarz gives:

   ```math
   |\mathcal{C}| \le \sum_{c \in \mathcal{C}} \sqrt{\prod_{t=1}^n w_p(c_t)} \sqrt{\prod_{t=1}^n w_q(c_t)} \le \sqrt{\sum_{c \in \mathcal{C}} \prod_{t=1}^n w_p(c_t)} \sqrt{\sum_{c \in \mathcal{C}} \prod_{t=1}^n w_q(c_t)} \le \sqrt{M^n}\sqrt{M^n} = M^n.
   ```

   Hence $`\alpha(G^{\boxtimes n}) \le 3483^n`$ for every $`n \ge 1`$, so $`\Theta(G) \le 3483`$. Since $`K`$ is an independent set of size $`3483`$, we conclude $`\alpha(G) = \Theta(G) = 3483`$.

---

### Step 4: Violation in Length 2 After Any Well-Covered Completion

Suppose $`f : G \hookrightarrow H`$ is an induced subgraph embedding into a finite well-covered simple graph $`H`$.

1. **Forced new vertices (`Counter.newLetters`)**:
   The image $`f(K)`$ is an independent set of size $`3483`$, so $`\alpha(H) \ge 3483`$. Meanwhile, $`\mathcal{R} = \bigsqcup_{i \in I} R_i`$ is an independent set in $`G`$ of size $`27 \times 127 = 3429`$ (since $`\mathrm{sep}(R_i, R_j)`$ holds for all $`i \neq j`$). Extending $`f(\mathcal{R})`$ to a maximal independent set $`T \subseteq V(H)`$ and applying `WellCovered H` gives $`|T| = \alpha(H) \ge 3483`$. Thus $`T \setminus f(\mathcal{R})`$ contains at least $`3483 - 3429 = 54`$ distinct vertices $`w_0, \dots, w_{53} \in V(H)`$ that are:
   * pairwise non-adjacent in $`H`$, and
   * non-adjacent in $`H`$ to every vertex of $`f(\mathcal{R})`$.

2. **Three families of rectangles in $`H^{\boxtimes 2}`$ (`Counter.rect`, `Counter.rectApart`, `Counter.squareLower`)**:
   Consider the following three disjoint families of ordered pairs in $`V(H)^2`$:
   * $`\mathrm{Ubox} = \bigl\lbrace \big(f(U_i, s),\, f(V_i, t)\big) \;\bigm|\; i \in \mathrm{Fin}\,27,\; s \in \mathrm{Fin}\,144,\; t \in \mathrm{Fin}\,294 \bigr\rbrace`$ of size $`27 \times 144 \times 294 = 1{,}143{,}072`$;
   * $`\mathrm{Rbox} = \bigl\lbrace \big(f(R_i, r),\, f(Z_i, v)\big) \;\bigm|\; i \in \mathrm{Fin}\,27,\; r \in \mathrm{Fin}\,127,\; v \in \mathrm{Fin}\,3189 \bigr\rbrace`$ of size $`27 \times 127 \times 3189 = 10{,}935{,}081`$;
   * $`\mathrm{Wbox} = \bigl\lbrace \big(w_a,\, f(Y, b)\big) \;\bigm|\; a \in \mathrm{Fin}\,54,\; b \in \mathrm{Fin}\,1092 \bigr\rbrace`$ of size $`54 \times 1092 = 58{,}968`$.

   Every pair of distinct elements across $`\mathrm{Ubox} \sqcup \mathrm{Rbox} \sqcup \mathrm{Wbox}`$ is non-adjacent in $`H^{\boxtimes 2}`$, **regardless of how $`w_0, \dots, w_{53}`$ are connected to $`U, V, Z, Y, K`$**:
   * $`\mathrm{Ubox}(i) \text{ vs } \mathrm{Ubox}(j)`$: separated in coordinate 2 when $`i \neq j \land \mathrm{adj}(i, j)`$ (via $`\mathrm{sep}(V_i, V_j)`$), and in coordinate 1 when $`i \neq j \land \neg\mathrm{adj}(i, j)`$ (via $`\mathrm{sep}(U_i, U_j)`$).
   * $`\mathrm{Ubox}(i) \text{ vs } \mathrm{Rbox}(j)`$: separated in coordinate 2 when $`i = j`$ (via $`\mathrm{sep}(V_i, Z_i)`$), and in coordinate 1 when $`i \neq j`$ (via $`\mathrm{sep}(U_i, R_j)`$).
   * $`\mathrm{Ubox}(i) \text{ vs } \mathrm{Wbox}`$: always separated in **coordinate 2** via $`\mathrm{sep}(V_i, Y)`$.
   * $`\mathrm{Rbox} \text{ vs } \mathrm{Wbox}`$: always separated in **coordinate 1** because every $`w_a`$ is non-adjacent to $`f(\mathcal{R})`$.
   * $`\mathrm{Rbox} \text{ vs } \mathrm{Rbox}`$ and $`\mathrm{Wbox} \text{ vs } \mathrm{Wbox}`$: separated in coordinate 1 across distinct first letters and in coordinate 2 within the same first letter.

   Summing the cardinalities gives an independent set in $`H^{\boxtimes 2}`$ of size:

   ```math
   1{,}143{,}072 + 10{,}935{,}081 + 58{,}968 = 12{,}137{,}121 \gt 12{,}131{,}289 = 3483^2.
   ```

   Therefore,

   ```math
   \Theta(H) \ge \sqrt{\alpha(H^{\boxtimes 2})} \ge \sqrt{12{,}137{,}121} \approx 3483.8371 \gt 3483 \ge \Theta(G),
   ```

   contradicting $`\Theta(H) = \Theta(G)`$.

---

## 3. Repository Structure

```text
.
├── Mo109489.lean             # Root module importing Statement and Proof
├── Mo109489/
│   ├── Statement.lean        # Problem definitions and `Mo109489.Statement` (Mathlib-only, zero `sorry`)
│   └── Proof.lean            # Counterexample construction and `Mo109489.disproof`
├── lakefile.toml             # Lake package configuration (strict `autoImplicit = false`)
├── lake-manifest.json        # Pinned Mathlib dependency (v4.33.1)
├── lean-toolchain            # Pinned Lean toolchain (`leanprover/lean4:v4.33.1`)
└── LICENSE                   # Apache License 2.0
```

---

## 4. Independent Verification

### Prerequisites

Install [`elan`](https://github.com/leanprover/elan) (the Lean 4 toolchain manager). The pinned toolchain (`leanprover/lean4:v4.33.1`) and Mathlib (`v4.33.1`) will be selected automatically.

### Build and Check Axioms

```bash
# 1. Fetch precompiled Mathlib build cache (avoids building Mathlib from source)
lake exe cache get

# 2. Compile the formal statement and disproof
lake build

# 3. Verify types and inspect axioms used by the theorems
lake env lean --stdin <<'EOF'
import Mo109489
#check @Mo109489.Statement
#check @Mo109489.disproof
#check @Mo109489.disproof_without_indepNum
#print axioms Mo109489.disproof
#print axioms Mo109489.disproof_without_indepNum
EOF
```

Expected axiom audit output:

```text
'Mo109489.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mo109489.disproof_without_indepNum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

* **Zero `sorry`s** anywhere in the repository.
* **Zero custom axioms or `native_decide`** (all finite matrix checks run in Lean's kernel via `decide +kernel`).
* **Only `Mathlib`** is imported as an external dependency.

---

## 5. References

1. **Tobias Fritz**, *"making a graph well-covered without changing its Shannon capacity"*, MathOverflow Question 109489 (2012). <https://mathoverflow.net/questions/109489>
2. **Tobias Fritz**, *"graphs with independence number = Shannon capacity"*, MathOverflow Question 108851 (2012). <https://mathoverflow.net/questions/108851>

---

## 6. Credits and Links

* **Proof and counterexample**: yuka30240, constructed in collaboration with the AI agent (Codex + GPT-6.2 Astra).
* **Merged upstream proof (Open Math Agents)**: <https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-109489.lean>
* **Upstream formal statement (Open Math Agents)**: Adapted from <https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-109489.lean> (contributed by `@sjortiz`).
* **Original mathematical question**: Tobias Fritz ([MathOverflow 109489](https://mathoverflow.net/questions/109489/making-a-graph-well-covered-without-changing-its-shannon-capacity)).

