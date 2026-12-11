-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.Graph.Domination.AlternatingQuarticFactor

open Polynomial
open scoped BigOperators
open D5.S3.Combinatorics.Graph.DominatingSetAverage (mem_domSets)
open D5.S3.Combinatorics.Graph.Domination.LeafSupportJoin (domPoly)
open D5.S3.Combinatorics.Graph.Domination.AlternatingQuarticFactor
  (exists_connected_domination_quartic_alternating)

private theorem dominationPolynomial_eq_domPoly {n : ℕ} (G : SimpleGraph (Fin n)) :
    cosmeAlvarezZentenoDominationPolynomial G = domPoly G := by
  classical
  unfold cosmeAlvarezZentenoDominationPolynomial domPoly
  apply congrArg (fun sets : Finset (Finset (Fin n)) => ∑ S ∈ sets, (X : ℤ[X]) ^ S.card)
  ext S
  rw [Finset.mem_filter, mem_domSets]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), h⟩⟩

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  obtain ⟨G, p, hConnected, hMonic, hDegree, hIrreducible, hDvd, hAction⟩ :=
    exists_connected_domination_quartic_alternating
  refine ⟨8, G, p, hConnected, hMonic, hDegree, hIrreducible, ?_, hAction⟩
  rw [dominationPolynomial_eq_domPoly G]
  exact hDvd
