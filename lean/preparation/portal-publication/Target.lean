import Mathlib

open Polynomial
open scoped BigOperators

/-- The ordinary domination polynomial over the integers. -/
noncomputable def cosmeAlvarezZentenoDominationPolynomial {n : ℕ}
    (G : SimpleGraph (Fin n)) : ℤ[X] := by
  classical
  let dominatingSets := Finset.univ.powerset.filter fun S : Finset (Fin n) =>
    ∀ v, v ∈ (S : Set (Fin n)) ∨ ∃ w ∈ (S : Set (Fin n)), G.Adj v w
  exact ∑ S ∈ dominatingSets, (X : ℤ[X]) ^ S.card

/-- Cosme-Álvarez and Zenteno, arXiv:2611.37797v1, §6 after Proposition 6.3. -/
def wishpool_target_prop : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (p : ℚ[X]),
    G.Connected ∧ p.Monic ∧ p.natDegree = 4 ∧ Irreducible p ∧
      p ∣ (cosmeAlvarezZentenoDominationPolynomial G).map (algebraMap ℤ ℚ) ∧
      letI : Fact ((p.map (algebraMap ℚ p.SplittingField)).Splits) :=
        ⟨SplittingField.splits p⟩
      letI : DecidableEq (p.rootSet p.SplittingField) := Classical.decEq _
      Function.Injective (Gal.galActionHom p p.SplittingField) ∧
        (Gal.galActionHom p p.SplittingField).range =
          alternatingGroup (p.rootSet p.SplittingField)
