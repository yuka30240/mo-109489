/-
Adapted for standalone `Mathlib`-only verification from the Open Math Agents formalization
(<https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-109489.lean>,
credited to @sjortiz), replacing the placeholder theorem stub with a `sorry`-free `Prop` definition.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
import Mathlib

/-!
# MathOverflow 109489: Making a graph well-covered without changing its Shannon capacity

* **Source**: <https://mathoverflow.net/questions/109489/making-a-graph-well-covered-without-changing-its-shannon-capacity>
* **Author of original question**: Tobias Fritz (October 12, 2012)
* **Related question**: <https://mathoverflow.net/questions/108851/graphs-with-independence-number-shannon-capacity>
* **Upstream formal statement**: <https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-109489.lean> (Open Math Agents, `@sjortiz`)

The question concerns finite simple graphs, with Shannon capacity defined via strong graph powers.
By supermultiplicativity of the independence numbers of strong powers, the supremum of the
positive-power roots equals the limit $\lim_{k \to \infty} \alpha(G^{\boxtimes k})^{1/k}$.

This file depends only on `Mathlib` and contains no `sorry`. It defines the affirmative proposition
`Mo109489.Statement`, whose negation (`¬ Mo109489.Statement`) is proved in `Mo109489.Proof`.
-/

namespace Mo109489

universe u

/-- The `n`-th strong power $G^{\boxtimes n}$ of a simple graph $G$: two distinct vertex tuples
are adjacent if and only if in every coordinate they are equal or adjacent in $G$. -/
def strongPower {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    SimpleGraph (Fin n → V) where
  Adj x y := x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i)
  symm := by
    constructor
    intro x y h
    refine ⟨h.1.symm, fun i => ?_⟩
    exact (h.2 i).imp Eq.symm SimpleGraph.Adj.symm
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The Shannon capacity $\Theta(G)$ of a finite simple graph $G$: the supremum of the `k`-th
roots of the independence numbers of positive strong powers $G^{\boxtimes k}$ ($k = n + 1 \ge 1$). -/
noncomputable def shannonCapacity {V : Type*} [Finite V] (G : SimpleGraph V) : ℝ :=
  ⨆ n : ℕ, let k := n + 1
    ((strongPower G k).indepNum : ℝ) ^ (1 / (k : ℝ))

/-- A finite simple graph is well-covered if every inclusion-maximal independent set has
maximum cardinality $\alpha(G)$. -/
def WellCovered {V : Type*} [Finite V] (G : SimpleGraph V) : Prop :=
  ∀ s : Set V, Maximal G.IsIndepSet s → s.ncard = G.indepNum

/-- The affirmative claim of MathOverflow 109489: every finite simple graph $G$ embeds as an
induced subgraph (`G ↪g H`) into some finite well-covered simple graph $H$ with the same
independence number and the same Shannon capacity. -/
def Statement : Prop :=
  ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      Nonempty (G ↪g H) ∧
      WellCovered H ∧
      H.indepNum = G.indepNum ∧
      shannonCapacity H = shannonCapacity G

end Mo109489
