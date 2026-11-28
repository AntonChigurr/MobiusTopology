import MobiusTopology.TerminalCollapsedLoopCover

/-!
# Stage 6 — No extra identifications between non-tree edge interiors

This file addresses the second, independent geometric obligation:
`TerminalCollapsedLoopSeparation`.

The proof uses the previously established exact quotient equivalence,
injectivity outside the tree, and barycentric support uniqueness.

No new axioms or proof placeholders are introduced. Neither the global
bouquet homeomorphism nor preservation of homotopy type under contracting
the tree is claimed by this file.
-/

namespace MobiusTopology

private theorem interval_strict_of_ne_endpoints
    (t : Set.Icc (0 : ℝ) 1)
    (h0 : (t : ℝ) ≠ 0) (h1 : (t : ℝ) ≠ 1) :
    0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
  constructor
  · rcases lt_or_eq_of_le t.property.1 with h | h
    · exact h
    · exact False.elim (h0 h.symm)
  · rcases lt_or_eq_of_le t.property.2 with h | h
    · exact h
    · exact False.elim (h1 h)

/-- An interior point of a non-tree edge cannot be a point of the
spanning tree's geometric realization. -/
theorem terminal_nonTreeInterior_not_tree
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn)
    (t : Set.Icc (0 : ℝ) 1)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    terminalEdgePath n hn
      (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
      (coverEdge_spec n hn e).2.1 t ∉ terminalTreeCarrier n hn := by
  intro htree
  rw [← terminalTreeInclusion_range n hn] at htree
  obtain ⟨tw, htw⟩ := htree
  have hwval : tw.1 =
      (terminalEdgePath n hn
        (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
        (coverEdge_spec n hn e).2.1 t).1 := by
    exact congrArg Subtype.val htw
  have hsupport :
      barycentricSupport n
        (terminalEdgePath n hn
          (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
          (coverEdge_spec n hn e).2.1 t).1 =
        {coverEdgeFirst n hn e, coverEdgeSecond n hn e} := by
    change barycentricSupport n
       (barycentricEdge n (coverEdgeFirst n hn e)
          (coverEdgeSecond n hn e) (t:ℝ)) = _
    exact barycentricEdge_interior_support n _ _
      (coverEdge_spec n hn e).2.1.1 (t:ℝ) ht0 ht1
  have ha : coverEdgeFirst n hn e ∈ barycentricSupport n tw.1 := by
    rw [hwval, hsupport]
    simp
  have hb : coverEdgeSecond n hn e ∈ barycentricSupport n tw.1 := by
    rw [hwval, hsupport]
    simp
  have htadj := terminalTree_support_adj n hn tw
    (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
    ha hb (coverEdge_spec n hn e).2.1.1
  exact (coverEdge_spec n hn e).2.2 htadj

/-- A non-tree loop meets the common collapsed basepoint ONLY at its
two endpoints, even though the quotient itself is non-injective on T. -/
theorem terminal_nonTreeLoop_basepoint_iff
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn)
    (t : Set.Icc (0 : ℝ) 1) :
    terminalBouquetLoopSource n hn ⟨e,t⟩ =
      terminalCollapseBasepoint n hn ↔
      terminalBouquetIsEndpoint n hn ⟨e,t⟩ := by
  constructor
  · intro heq
    by_contra hnend
    have ht0 : (t : ℝ) ≠ 0 := by
      intro hzero
      exact hnend (Or.inl hzero)
    have ht1 : (t : ℝ) ≠ 1 := by
      intro hone
      exact hnend (Or.inr hone)
    obtain ⟨hpos, hlt⟩ := interval_strict_of_ne_endpoints t ht0 ht1
    have hnotTree := terminal_nonTreeInterior_not_tree n hn e t hpos hlt
    have htree : terminalEdgePath n hn
      (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
      (coverEdge_spec n hn e).2.1 t ∈ terminalTreeCarrier n hn := by
      apply (terminalCollapseProjection_eq_basepoint_iff n hn _).mp
      calc
        terminalTreeCollapseProjection n hn
           (terminalEdgePath n hn
              (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
              (coverEdge_spec n hn e).2.1 t) =
              terminalBouquetLoopSource n hn ⟨e,t⟩ :=
          (terminalCollapsedLoopSource_as_edge n hn e t).symm
        _ = terminalCollapseBasepoint n hn := heq
    exact hnotTree htree
  · intro hend
    exact terminalBouquetLoopSource_endpoint n hn ⟨e,t⟩ hend

/-- COMPLETE geometric separation: equality of loop values implies
that the interval parameters are literally the same or both endpoints. -/
theorem terminalCollapsedLoopSeparation_proved
    (n : ℕ) (hn : n ≥ 4) :
    TerminalCollapsedLoopSeparation n hn := by
  intro x y hxy
  rcases x with ⟨e,t⟩
  rcases y with ⟨f,s⟩
  by_cases hte : terminalBouquetIsEndpoint n hn ⟨e,t⟩
  · apply Or.inr
    refine ⟨hte, ?_⟩
    apply (terminal_nonTreeLoop_basepoint_iff n hn f s).mp
    calc
      terminalBouquetLoopSource n hn ⟨f,s⟩ =
        terminalBouquetLoopSource n hn ⟨e,t⟩ := hxy.symm
      _ = terminalCollapseBasepoint n hn :=
        (terminal_nonTreeLoop_basepoint_iff n hn e t).2 hte
  · have hse : ¬ terminalBouquetIsEndpoint n hn ⟨f,s⟩ := by
      intro hs
      have hbase := hxy.trans
        ((terminal_nonTreeLoop_basepoint_iff n hn f s).2 hs)
      exact hte ((terminal_nonTreeLoop_basepoint_iff n hn e t).1 hbase)
    have ht0 : (t:ℝ) ≠ 0 := by
      intro hz
      exact hte (Or.inl hz)
    have ht1 : (t:ℝ) ≠ 1 := by
      intro hz
      exact hte (Or.inr hz)
    have hs0 : (s:ℝ) ≠ 0 := by
      intro hz
      exact hse (Or.inl hz)
    have hs1 : (s:ℝ) ≠ 1 := by
      intro hz
      exact hse (Or.inr hz)
    obtain ⟨htpos, htlt⟩ := interval_strict_of_ne_endpoints t ht0 ht1
    obtain ⟨hspos, hslt⟩ := interval_strict_of_ne_endpoints s hs0 hs1
    have hnont := terminal_nonTreeInterior_not_tree n hn e t htpos htlt
    have hnons := terminal_nonTreeInterior_not_tree n hn f s hspos hslt
    have hq :
      terminalTreeCollapseProjection n hn
        (terminalEdgePath n hn
          (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
          (coverEdge_spec n hn e).2.1 t) =
      terminalTreeCollapseProjection n hn
        (terminalEdgePath n hn
          (coverEdgeFirst n hn f) (coverEdgeSecond n hn f)
          (coverEdge_spec n hn f).2.1 s) := by
      calc
        _ = terminalBouquetLoopSource n hn ⟨e,t⟩ :=
          (terminalCollapsedLoopSource_as_edge n hn e t).symm
        _ = terminalBouquetLoopSource n hn ⟨f,s⟩ := hxy
        _ = _ := terminalCollapsedLoopSource_as_edge n hn f s
    have horig :
      terminalEdgePath n hn
        (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
        (coverEdge_spec n hn e).2.1 t =
      terminalEdgePath n hn
        (coverEdgeFirst n hn f) (coverEdgeSecond n hn f)
        (coverEdge_spec n hn f).2.1 s := by
      rcases (terminalCollapseProjection_eq_iff n hn _ _).1 hq with heq | ⟨hmt,_⟩
      · exact heq
      · exact False.elim (hnont hmt)
    have hcoords := congrArg Subtype.val horig
    have hsupportPairs :
      ({coverEdgeFirst n hn e, coverEdgeSecond n hn e} : Finset (Vertex n)) =
      {coverEdgeFirst n hn f, coverEdgeSecond n hn f} := by
      exact barycentricEdge_interior_same_endpoints n
        (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
        (coverEdgeFirst n hn f) (coverEdgeSecond n hn f)
        (coverEdge_spec n hn e).2.1.1
        (coverEdge_spec n hn f).2.1.1
        (t:ℝ) (s:ℝ) htpos htlt hspos hslt hcoords
    have hedge :
      s(coverEdgeFirst n hn e, coverEdgeSecond n hn e) =
      s(coverEdgeFirst n hn f, coverEdgeSecond n hn f) := by
      apply fifthStage_sym2_toFinset_injective n
      simpa only [Sym2.toFinset_mk_eq] using hsupportPairs
    have hef : e = f := by
      apply Subtype.ext
      calc
        e.val = s(coverEdgeFirst n hn e, coverEdgeSecond n hn e) :=
          (coverEdge_spec n hn e).1
        _ = s(coverEdgeFirst n hn f, coverEdgeSecond n hn f) := hedge
        _ = f.val := (coverEdge_spec n hn f).1.symm
    subst f
    have heqt : (t:ℝ) = (s:ℝ) := by
      apply (barycentricEdge_parameter_injective n
        (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
        (coverEdge_spec n hn e).2.1.1)
      exact hcoords
    have hts : t = s := Subtype.ext heqt
    exact Or.inl (by cases hts; rfl)

/-- The actual continuous map from the finite interval bouquet to
the collapsed graph is now injective. -/
theorem terminalBouquetToCollapsed_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective (terminalBouquetToCollapsed n hn) :=
  (terminalBouquetToCollapsed_injective_iff n hn).2
    (terminalCollapsedLoopSeparation_proved n hn)

/-- Both independent global geometric obligations, combined. -/
theorem terminalBouquetToCollapsed_bijective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Bijective (terminalBouquetToCollapsed n hn) :=
  terminalBouquetToCollapsed_bijective_of_geometry n hn
    (terminalCollapsedLoopCover_proved n hn)
    (terminalCollapsedLoopSeparation_proved n hn)

#check terminal_nonTreeInterior_not_tree
#check terminal_nonTreeLoop_basepoint_iff
#check terminalCollapsedLoopSeparation_proved
#check terminalBouquetToCollapsed_bijective

#print axioms terminalCollapsedLoopSeparation_proved
#print axioms terminalBouquetToCollapsed_bijective

end MobiusTopology
