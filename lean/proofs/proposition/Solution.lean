-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.Graph.Domination.AlternatingQuarticFactor

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨8, ?_⟩
  simpa only [cosmeAlvarezZentenoDominationPolynomial,
    D5.S3.Combinatorics.Graph.Domination.LeafSupportJoin.domPoly,
    D5.S3.Combinatorics.Graph.DominatingSetAverage.domSets,
    SimpleGraph.IsDominating] using
    D5.S3.Combinatorics.Graph.Domination.AlternatingQuarticFactor.exists_connected_domination_quartic_alternating
