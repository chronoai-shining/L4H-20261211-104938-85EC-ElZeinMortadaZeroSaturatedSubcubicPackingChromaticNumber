import Target
import PackingComponents
import PackingPathAssembly
import PackingCycleAssembly

theorem ZeroSaturatedPacking.connected_solution :
    ZeroSaturatedPacking.ConnectedConjecture := by
  intro V finite equality G adjacent connected subcubic zeroSat short
  classical
  by_contra noPacking
  let key (v : V) : ℕ := (Fintype.equivFin V v).val
  have keyInjective : Function.Injective key := by
    intro u v equal
    exact (Fintype.equivFin V).injective (Fin.ext equal)
  obtain ⟨coreConnected, coreDegrees⟩ := ZeroSaturatedPacking.core_degree_two G
    keyInjective connected subcubic zeroSat short noPacking
  obtain ⟨l, nonempty, nodup, spans, chain, order⟩ := ZeroSaturatedPacking.degree_two_spine
    (G.induce (ZeroSaturatedPacking.Core G key)) coreConnected coreDegrees
  have positive : 0 < l.length := by
    cases l with
    | nil => exact (nonempty rfl).elim
    | cons _ _ => simp
  by_cases closed : 3 ≤ l.length ∧ G.Adj l[0].val l[l.length - 1].val
  · obtain ⟨c, good, marked⟩ := ZeroSaturatedPacking.pack_closed_core G key connected noPacking
      zeroSat l closed.1 nodup spans chain closed.2 order
    exact noPacking (ZeroSaturatedPacking.packing_after_terminals_suffices G key connected noPacking good marked)
  · have linear (i j : Fin l.length) (earlier : i.val < j.val)
        (edge : G.Adj l[i.val].val l[j.val].val) : j.val = i.val + 1 := by
      rcases order i j earlier edge with consecutive | ⟨first, last⟩
      · exact consecutive
      · by_contra notSuccessive
        have long : 3 ≤ l.length := by omega
        have atFirst : l[i.val] = l[0] := nodup.getElem_inj_iff.mpr first
        have atLast : l[j.val] = l[l.length - 1] := nodup.getElem_inj_iff.mpr (by omega)
        have edgeAtEnds : G.Adj l[0].val l[l.length - 1].val := by
          simpa only [atFirst, atLast] using edge
        exact closed ⟨long, edgeAtEnds⟩
    obtain ⟨c, good, marked⟩ := ZeroSaturatedPacking.pack_open_core G key connected noPacking
      zeroSat l positive nodup spans chain linear
    exact noPacking (ZeroSaturatedPacking.packing_after_terminals_suffices G key connected noPacking good marked)

theorem wishpool_solution : wishpool_target_prop :=
  ZeroSaturatedPacking.target_of_connected ZeroSaturatedPacking.connected_solution
