import ArithmeticAdditive.Formula

namespace ArithmeticAdditive

/-- A move on the original board subtracts a legal multiple pair (iu,jv). -/
def Move (u v X Y X' Y' : Nat) : Prop :=
  (X = X'+u ∧ Y = Y'+v) ∨
  (X = X'+3*u ∧ Y = Y'+2*v) ∨
  (X = X'+4*u ∧ Y = Y'+3*v)

def grundy (u v : Nat) (hu : 0 < u) (X Y : Nat) : Nat :=
  mex3
    (if _h : u ≤ X ∧ v ≤ Y then grundy u v hu (X-u) (Y-v) else 4)
    (if _h : 3*u ≤ X ∧ 2*v ≤ Y then grundy u v hu (X-3*u) (Y-2*v) else 4)
    (if _h : 4*u ≤ X ∧ 3*v ≤ Y then grundy u v hu (X-4*u) (Y-3*v) else 4)
termination_by X
decreasing_by all_goals omega

private theorem option_scaled {u v X Y : Nat} (hu : 0 < u) (hv : 0 < v)
    (ih : ∀ x, x < X → ∀ y, grundy u v hu x y = formula (x/u) (y/v))
    (a b : Nat) (ha : 0 < a) :
    (if _h : a*u ≤ X ∧ b*v ≤ Y then grundy u v hu (X-a*u) (Y-b*v) else 4) =
    slot a b (X/u) (Y/v) := by
  unfold slot
  simp only [Nat.le_div_iff_mul_le hu, Nat.le_div_iff_mul_le hv]
  by_cases h : a*u ≤ X ∧ b*v ≤ Y
  · simp only [h, dite_true, if_true]
    have hpos := Nat.mul_pos ha hu
    rw [ih _ (by omega), Nat.mul_comm a u, Nat.mul_comm b v,
      Nat.sub_mul_div _ _ _ (by simpa only [Nat.mul_comm] using h.1),
      Nat.sub_mul_div _ _ _ (by simpa only [Nat.mul_comm] using h.2)]
    simp
  · simp [h]

/-- Positive independent horizontal and vertical scaling, including every
residue class at both walls. The published arithmetic family has v = 2u. -/
theorem scaled_value (u v : Nat) (hu : 0 < u) (hv : 0 < v) (X Y : Nat) :
    grundy u v hu X Y = formula (X/u) (Y/v) := by
  induction X using Nat.strongRecOn generalizing Y with
  | ind X ih =>
    rw [grundy.eq_def]
    have one := option_scaled (X:=X) (Y:=Y) hu hv ih 1 1 (by decide)
    simp only [Nat.one_mul] at one
    rw [one, option_scaled hu hv ih 3 2 (by decide), option_scaled hu hv ih 4 3 (by decide)]
    exact (formula_local _ _).symm

theorem arithmetic_value (a X Y : Nat) (ha : 0 < a) :
    grundy a (2*a) ha X Y = formula (X/a) (Y/(2*a)) :=
  scaled_value _ _ ha (by omega) _ _

/-- This is the normal-play recursion expressed without nimbers: an opponent
has no move to a losing position. Its equivalence at zero ties the numeric
definition to win/loss play on the original board. -/
theorem zero_iff_options (u v : Nat) (hu : 0 < u) (X Y : Nat) :
    grundy u v hu X Y = 0 ↔
      ∀ X' Y', Move u v X Y X' Y' → grundy u v hu X' Y' ≠ 0 := by
  have mzero (a b c : Nat) : mex3 a b c = 0 ↔ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
    have h := mex3_spec a b c
    constructor
    · intro he; omega
    · intro hn
      by_cases hm : mex3 a b c = 0
      · exact hm
      · have := h.2.2 0 (by omega)
        omega
  rw [grundy.eq_def, mzero]
  constructor
  · rintro ⟨h1,h2,h3⟩ x y (h | h | h)
    · rcases h with ⟨rfl, rfl⟩
      simpa using h1
    · rcases h with ⟨rfl, rfl⟩
      simpa using h2
    · rcases h with ⟨rfl, rfl⟩
      simpa using h3
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · split
      next hl => exact h _ _ (.inl ⟨by omega, by omega⟩)
      next => decide
    · split
      next hl => exact h _ _ (.inr (.inl ⟨by omega, by omega⟩))
      next => decide
    · split
      next hl => exact h _ _ (.inr (.inr ⟨by omega, by omega⟩))
      next => decide

end ArithmeticAdditive
