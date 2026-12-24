import PackingReduction
import Target

namespace ZeroSaturatedPacking

open SimpleGraph

theorem edist_of_closed_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    (closed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) (a b : S) :
    (G.induce S).edist a b = G.edist a.val b.val := by
  classical
  let f (v : V) : S := if h : v ∈ S then ⟨v, h⟩ else a
  have fixed (u : S) : f u.val = u := by simp [f, u.property]
  apply induce_edist_of_edge_retraction f fixed _ a b
  intro u v edge
  by_cases hu : u ∈ S
  · have hv := closed u hu v edge
    exact Or.inr (by simpa [f, hu, hv] using edge)
  · have hv : v ∉ S := fun hv => hu (closed v hv u edge.symm)
    exact Or.inl (by simp [f, hu, hv])

/-- Packing colorings of all connected components give a packing coloring of the graph. -/
theorem packing_of_components {V : Type*} (G : SimpleGraph V)
    (parts : ∀ c : G.ConnectedComponent, ∃ color : c.supp → Fin 4,
      IsPacking (G.induce c.supp) color) :
    ∃ color : V → Fin 4, IsPacking G color := by
  classical
  choose color packing using parts
  let result (v : V) : Fin 4 := color (G.connectedComponentMk v)
    ⟨v, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
  have atVertex (v : V) (c : G.ConnectedComponent) (hv : G.connectedComponentMk v = c) :
      result v = color c ⟨v, hv⟩ := by subst c; rfl
  refine ⟨result, ?_⟩
  intro u v distinct same
  by_cases comp : G.connectedComponentMk u = G.connectedComponentMk v
  · let c := G.connectedComponentMk u
    let a : c.supp := ⟨u, rfl⟩
    let b : c.supp := ⟨v, comp.symm⟩
    have au : result u = color c a := rfl
    have bv : result v = color c b := atVertex v c comp.symm
    have paths := edist_of_closed_induce
      (fun _ hu _ edge => c.mem_supp_of_adj_mem_supp hu edge) a b
    rw [au, ← paths]
    exact packing c a b (fun eq => distinct (congrArg Subtype.val eq)) (au.symm.trans (same.trans bv))
  · have unreachable : G.edist u v = ⊤ := by
      by_contra! finite
      exact comp (SimpleGraph.ConnectedComponent.sound (SimpleGraph.reachable_of_edist_ne_top finite))
    rw [unreachable]
    have top : ∀ c : Fin 4, threshold c < ⊤ := by decide +kernel
    exact top _

def ConnectedConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v ≤ 3) →
    (∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3) →
    (∀ v, G.degree v = 3 → OnShortCycle G v) →
    ∃ color : V → Fin 4, IsPacking G color

/-- The exact frozen target follows from its connected case. -/
theorem target_of_connected (connectedCase : ConnectedConjecture) : wishpool_target_prop := by
  intro V finite equality G adjacent subcubic zeroSat short
  classical
  suffices ∃ color : V → Fin 4, IsPacking G color by
    obtain ⟨color, packing⟩ := this
    refine ⟨color, ?_⟩
    intro u v distinct same
    have value := packing u v distinct same
    generalize hc : color u = c at value ⊢
    fin_cases c <;> simpa [threshold] using value
  apply packing_of_components G
  intro c
  let H := G.induce c.supp
  have connection : H.Connected := c.connected_toSimpleGraph
  have adjClosed {u v : V} (hu : u ∈ c.supp) (edge : G.Adj u v) : v ∈ c.supp :=
    c.mem_supp_of_adj_mem_supp hu edge
  have degree (u : c.supp) : H.degree u = G.degree u.val :=
    G.degree_induce_of_neighborSet_subset (fun _ edge => adjClosed u.property edge)
  apply connectedCase c.supp H connection
  · intro v
    rw [degree]
    exact subcubic v.val
  · intro u v edge
    rw [degree, degree]
    exact zeroSat u.val v.val edge
  · intro v cubic
    rw [degree] at cubic
    rcases short v.val cubic with ⟨a, b, va, vb, ab, e1, e2, e3⟩ |
        ⟨a, b, d, va, vb, vd, ab, ad, bd, e1, e2, e3, e4⟩
    · let a' : c.supp := ⟨a, adjClosed v.property e1⟩
      let b' : c.supp := ⟨b, adjClosed a'.property e2⟩
      exact Or.inl ⟨a', b', fun eq => va (congrArg Subtype.val eq),
        fun eq => vb (congrArg Subtype.val eq), fun eq => ab (congrArg Subtype.val eq),
        e1, e2, e3⟩
    · let a' : c.supp := ⟨a, adjClosed v.property e1⟩
      let b' : c.supp := ⟨b, adjClosed a'.property e2⟩
      let d' : c.supp := ⟨d, adjClosed b'.property e3⟩
      exact Or.inr ⟨a', b', d', fun eq => va (congrArg Subtype.val eq),
        fun eq => vb (congrArg Subtype.val eq), fun eq => vd (congrArg Subtype.val eq),
        fun eq => ab (congrArg Subtype.val eq), fun eq => ad (congrArg Subtype.val eq),
        fun eq => bd (congrArg Subtype.val eq), e1, e2, e3, e4⟩

end ZeroSaturatedPacking
