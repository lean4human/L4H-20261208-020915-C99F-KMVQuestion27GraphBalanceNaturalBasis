-- trureturing-ref: 5946c2135a8058501e3e5253290a7f766ae1443c
import Target
import D5.S3.QuadraticForms.EvolutionAlgebras.DegenerateGraphBalanceRefutation

open D5.S3.QuadraticForms.EvolutionAlgebras.DegenerateGraphBalanceRefutation

private theorem graphBalance_eq {V : Type} (Γ : Digraph V) :
    KMV27.graphBalance Γ = graphBalance Γ := by
  have h :
      {z : ℤ | ∃ (n : ℕ) (p : KMV27.Path Γ n),
        KMV27.IsCycle p ∧ z = ((KMV27.pathBalance p).natAbs : ℤ)} =
      {z : ℤ | ∃ (n : ℕ) (p : Path Γ n),
        IsCycle p ∧ z = ((pathBalance p).natAbs : ℤ)} := by
    ext z
    constructor
    · rintro ⟨n, p, hc, hz⟩
      exact ⟨n, ⟨p.vertex, p.edge, p.isEdge, p.traverses⟩, hc, hz⟩
    · rintro ⟨n, p, hc, hz⟩
      exact ⟨n, ⟨p.vertex, p.edge, p.isEdge, p.traverses⟩, hc, hz⟩
  exact congrArg (fun s : Set ℤ =>
    (Submodule.IsPrincipal.generator (Ideal.span s)).natAbs) h

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply result
  intro k _ V _ _ _ μ hE ι κ _ _ B F hB hF
  have hb := h k V μ hE ι κ B F hB hF
  rw [graphBalance_eq, graphBalance_eq] at hb
  exact hb
