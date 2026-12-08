import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Combinatorics.Digraph.Basic

/-- A commutative bilinear algebra admitting a natural basis. -/
def KMV27.IsEvolutionAlgebra {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (μ : V →ₗ[k] V →ₗ[k] V) : Prop :=
  (∀ x y, μ x y = μ y x) ∧
    ∃ (ι : Type) (b : Module.Basis ι k V), ∀ i j, i ≠ j → μ (b i) (b j) = 0

/-- The arrow i → j is present precisely when the j-th coordinate of the square of B i is nonzero. -/
def KMV27.associatedGraph {k V ι : Type} [Field k] [AddCommGroup V] [Module k V]
    (μ : V →ₗ[k] V →ₗ[k] V) (B : Module.Basis ι k V) : Digraph ι where
  Adj i j := B.repr (μ (B i) (B i)) j ≠ 0

/-- A path records actual directed arrows, each traversed forwards or backwards. -/
structure KMV27.Path {V : Type} (Γ : Digraph V) (n : ℕ) where
  vertex : Fin (n + 1) → V
  edge : Fin n → V × V
  isEdge : ∀ i : Fin n, Γ.Adj (edge i).1 (edge i).2
  traverses : ∀ i : Fin n,
    edge i = (vertex i.castSucc, vertex i.succ) ∨
      edge i = (vertex i.succ, vertex i.castSucc)

/-- A cycle is any finite closed path. -/
def KMV27.IsCycle {V : Type} {Γ : Digraph V} {n : ℕ} (p : KMV27.Path Γ n) : Prop :=
  p.vertex 0 = p.vertex (Fin.last n)

/-- The difference of forward and backward traversal counts. -/
noncomputable def KMV27.pathBalance {V : Type} {Γ : Digraph V} {n : ℕ}
    (p : KMV27.Path Γ n) : ℤ := by
  classical
  exact
    ((Finset.univ.filter fun i : Fin n =>
      p.edge i = (p.vertex i.castSucc, p.vertex i.succ)).card : ℤ) -
    ((Finset.univ.filter fun i : Fin n =>
      p.edge i = (p.vertex i.succ, p.vertex i.castSucc)).card : ℤ)

/-- The gcd of the absolute values of all cycle balances, expressed by a generator
of the ideal that they generate in the integers. -/
noncomputable def KMV27.graphBalance {V : Type} (Γ : Digraph V) : ℕ :=
  (Submodule.IsPrincipal.generator
    (Ideal.span {z : ℤ | ∃ (n : ℕ) (p : KMV27.Path Γ n),
      KMV27.IsCycle p ∧ z = ((KMV27.pathBalance p).natAbs : ℤ)})).natAbs

/-- Kaygorodov, Martín González and Viruel, Question 27 (final balance question). -/
def wishpool_target_prop : Prop :=
  ∀ (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (μ : V →ₗ[k] V →ₗ[k] V),
    KMV27.IsEvolutionAlgebra μ →
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ]
        (B : Module.Basis ι k V) (F : Module.Basis κ k V),
        (∀ i j : ι, i ≠ j → μ (B i) (B j) = 0) →
        (∀ i j : κ, i ≠ j → μ (F i) (F j) = 0) →
        KMV27.graphBalance (KMV27.associatedGraph μ B) =
          KMV27.graphBalance (KMV27.associatedGraph μ F)
