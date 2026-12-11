import Mathlib

def wishpool_target_prop : Prop :=
  ∃ alphabetSize : Nat,
    let Word := List (Fin alphabetSize)
    let insertsAtDegree (A B : Set Word) (k : Nat) (w : Word) : Prop :=
      0 < k ∧
        ∃ (pieces : List (Word × Word)) (tail : Word),
          pieces.length = k ∧
            (pieces.map Prod.snd).flatten ∈ A ∧
            ((pieces.map Prod.fst).flatten ++ tail) ∈ B ∧
            (pieces.map (fun p => p.1 ++ p.2)).flatten ++ tail = w
    let spectrum (A B : Set Word) (k : Nat) : Prop :=
      ∃ w : Word,
        insertsAtDegree A B k w ∧
          ∀ j : Nat, 0 < j → j < k → ¬ insertsAtDegree A B j w
    ∃ A B : Set Word,
      A.Finite ∧ B.Finite ∧
        (∀ u ∈ A, ∀ v ∈ B, ∀ q r : Nat, 0 < q → q ≤ r →
          spectrum ({u} : Set Word) ({v} : Set Word) r →
            spectrum ({u} : Set Word) ({v} : Set Word) q) ∧
        ∃ q r : Nat, 0 < q ∧ q < r ∧ ¬ spectrum A B q ∧ spectrum A B r
