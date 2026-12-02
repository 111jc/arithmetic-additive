import ArithmeticAdditive

/-! External statement check. The move predicate uses the three literal
published vectors. Both coordinates below are uncompressed heap sizes. -/
namespace ManuscriptAudit
open ArithmeticAdditive

def RawMove (X Y i j : Nat) : Prop :=
  (X=i+1 ∧ Y=j+2) ∨ (X=i+3 ∧ Y=j+4) ∨ (X=i+4 ∧ Y=j+6)

def value (x y : Nat) := formula x (y/2)

private def atOffset (x y a b : Nat) :=
  if a≤x ∧ b≤y then value (x-a) (y-b) else 4

private theorem compressedOption (x y a b : Nat) :
    atOffset x y a (2*b) = slot a b x (y/2) := by
  unfold atOffset slot value
  by_cases h : a≤x ∧ 2*b≤y
  · rw [if_pos h, if_pos (show a≤x ∧ b≤y/2 by omega)]
    rw [Nat.sub_mul_div _ _ _ h.2]
  · rw [if_neg h, if_neg (show ¬(a≤x ∧ b≤y/2) by omega)]

private theorem rawEquation (x y : Nat) :
    value x y = mex3 (atOffset x y 1 2) (atOffset x y 3 4) (atOffset x y 4 6) := by
  rw [compressedOption x y 1 1, compressedOption x y 3 2, compressedOption x y 4 3]
  exact formula_local x (y/2)

private theorem findOption {x y a b k : Nat} (hk : k<4)
    (he : k=atOffset x y a b) : a≤x ∧ b≤y ∧ value (x-a) (y-b)=k := by
  unfold atOffset at he
  split at he <;> omega

theorem formula_is_actual_mex (x y : Nat) :
    (∀ i j, RawMove x y i j → value i j ≠ value x y) ∧
    (∀ k, k < value x y → ∃ i j, RawMove x y i j ∧ value i j = k) := by
  have spec := mex3_spec (atOffset x y 1 2) (atOffset x y 3 4) (atOffset x y 4 6)
  dsimp only at spec
  rw [← rawEquation] at spec
  obtain ⟨bound,miss,hit⟩ := spec
  constructor
  · rintro i j (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · simpa [atOffset, ne_comm] using miss.1
    · simpa [atOffset, ne_comm] using miss.2.1
    · simpa [atOffset, ne_comm] using miss.2.2
  · intro k hk
    have h4 : k<4 := by omega
    rcases hit k hk with he | he | he
    · obtain ⟨_,_,hv⟩ := findOption h4 he
      exact ⟨_,_,.inl ⟨by omega,by omega⟩,hv⟩
    · obtain ⟨_,_,hv⟩ := findOption h4 he
      exact ⟨_,_,.inr (.inl ⟨by omega,by omega⟩),hv⟩
    · obtain ⟨_,_,hv⟩ := findOption h4 he
      exact ⟨_,_,.inr (.inr ⟨by omega,by omega⟩),hv⟩

example : value 12 17 = 0 ∧ value 12 19 = 3 ∧ value 8 13 = 0 ∧
    RawMove 12 19 8 13 := by unfold RawMove; decide

#print axioms formula_is_actual_mex
end ManuscriptAudit
