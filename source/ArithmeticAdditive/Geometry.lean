import ArithmeticAdditive.Coloring

namespace ArithmeticAdditive

/-- Parameters indexing the five geometric series in the zero-set enumerator. -/
inductive Index where
  | lower (j k : Nat)
  | upper0 (i k : Nat)
  | upper2 (i k : Nat)
  | middle0 (i j : Nat)
  | middle2 (i j : Nat)
  deriving DecidableEq

def Index.cell : Index → Nat × Nat
  | .lower j k => (6*j+k+1, 4*j)
  | .upper0 i k => (7*i, 6*i+k+1)
  | .upper2 i k => (7*i+2, 6*i+k+3)
  | .middle0 i j => (7*i+6*j, 6*i+4*j)
  | .middle2 i j => (7*i+6*j+2, 6*i+4*j+2)

theorem index_injective (a b : Index) (h : a.cell = b.cell) : a = b := by
  cases a <;> cases b <;> simp_all [Index.cell] <;> omega

/-- Coefficient interpretation of the rational generating function: each cell
has at most one parameter, and its coefficient is one exactly at zero. -/
theorem zero_iff_index (x t : Nat) : formula x t = 0 ↔ ∃ e : Index, e.cell = (x,t) := by
  rw [zero_decomposition]
  constructor
  · rintro (⟨j,h⟩ | (⟨i,h⟩ | ⟨i,h⟩) | ⟨i,j,h | h⟩)
    · exact ⟨.lower j (x-6*j-1), by simp [Index.cell]; omega⟩
    · exact ⟨.upper0 i (t-6*i-1), by simp [Index.cell]; omega⟩
    · exact ⟨.upper2 i (t-6*i-3), by simp [Index.cell]; omega⟩
    · exact ⟨.middle0 i j, by simp [Index.cell]; omega⟩
    · exact ⟨.middle2 i j, by simp [Index.cell]; omega⟩
  · rintro ⟨e,he⟩
    cases e with
    | lower j k =>
      simp [Index.cell] at he
      exact .inl ⟨j, by omega, by omega⟩
    | upper0 i k =>
      simp [Index.cell] at he
      exact .inr (.inl (.inl ⟨i, by omega, by omega⟩))
    | upper2 i k =>
      simp [Index.cell] at he
      exact .inr (.inl (.inr ⟨i, by omega, by omega⟩))
    | middle0 i j =>
      simp [Index.cell] at he
      exact .inr (.inr ⟨i,j,.inl ⟨by omega, by omega⟩⟩)
    | middle2 i j =>
      simp [Index.cell] at he
      exact .inr (.inr ⟨i,j,.inr ⟨by omega, by omega⟩⟩)

/-- Both wall slacks and both coordinates exceed a prescribed margin. -/
def Deep (B x t : Int) : Prop :=
  B ≤ x ∧ B ≤ t ∧ B ≤ 3*t-2*x ∧ B ≤ 6*x-7*t

def InteriorPeriod (p q : Int) : Prop :=
  ∃ B : Int, 1 ≤ B ∧ ∀ x t : Int, Deep B x t → Deep B (x+p) (t+q) →
    formula x.toNat t.toNat = formula (x+p).toNat (t+q).toNat

private def phaseValue (x t : Int) : Nat := middleWord (((t-2*x)%8).toNat)

private theorem deep_formula {B x t : Int} (hB : 1 ≤ B) (h : Deep B x t) :
    formula x.toNat t.toNat = phaseValue x t := by
  rcases h with ⟨_,_,_,_⟩
  have heq : (t.toNat+6*x.toNat)%8 = ((t-2*x)%8).toNat := by omega
  simp only [formula, phaseValue, if_neg (show ¬ 6*x.toNat ≤ 7*t.toNat by omega),
    if_neg (show ¬ 3*t.toNat < 2*x.toNat by omega), heq]

private def magnitude (a : Int) : Int := if a < 0 then -a else a

private theorem magnitude_bounds (a : Int) :
    0 ≤ magnitude a ∧ -(magnitude a) ≤ a ∧ a ≤ magnitude a := by
  unfold magnitude
  split <;> omega

/-- Every phase can be tested arbitrarily far from both interfaces, with its
translate still inside. The vector (13,10) is the sum of the two periods. -/
private theorem realize (B p q r : Int) (hB : 1 ≤ B) (hr : 0 ≤ r ∧ r < 8) :
    ∃ x t : Int, Deep B x t ∧ Deep B (x+p) (t+q) ∧ (t-2*x)%8 = r := by
  have hp := magnitude_bounds p
  have hq := magnitude_bounds q
  let n := B+64+8*(magnitude p+magnitude q)
  refine ⟨13*n, 10*n+r, ?_, ?_, ?_⟩
  · unfold Deep; dsimp [n]; omega
  · unfold Deep; dsimp [n]; omega
  · omega

private theorem middle_zero_signed (z : Int) :
    middleWord ((z%8).toNat) = 0 ↔ z%8 = 0 ∨ z%8 = 6 := by
  have hr : (z%8).toNat < 8 := by omega
  have table : ∀ i : Fin 8, middleWord i.val = 0 ↔ i.val=0 ∨ i.val=6 := by decide
  have h := table ⟨(z%8).toNat,hr⟩
  change middleWord ((z%8).toNat) = 0 ↔ (z%8).toNat=0 ∨ (z%8).toNat=6 at h
  rw [h]
  omega

theorem interior_period_iff (p q : Int) : InteriorPeriod p q ↔ (q-2*p)%8=0 := by
  constructor
  · rintro ⟨B,hB,hp⟩
    have shiftZero (r : Int) (hr : r=0 ∨ r=6) :
        (r+q-2*p)%8=0 ∨ (r+q-2*p)%8=6 := by
      obtain ⟨x,t,hd,hd',ht⟩ := realize B p q r hB (by omega)
      have eq := hp x t hd hd'
      rw [deep_formula hB hd, deep_formula hB hd'] at eq
      have isZero : phaseValue x t = 0 := (middle_zero_signed _).2 (by omega)
      have isZero' := (middle_zero_signed _).1 (eq ▸ isZero : phaseValue (x+p) (t+q) = 0)
      omega
    have h0 := shiftZero 0 (.inl rfl)
    have h6 := shiftZero 6 (.inr rfl)
    omega
  · intro h
    refine ⟨1,by decide,?_⟩
    intro x t hd hd'
    rw [deep_formula (by decide : (1:Int) ≤ 1) hd,
        deep_formula (by decide : (1:Int) ≤ 1) hd']
    unfold phaseValue
    rw [show ((t+q)-2*(x+p))%8 = (t-2*x)%8 by omega]

theorem period_basis (p q : Int) :
    InteriorPeriod p q ↔ ∃ i j : Int, p=7*i+6*j ∧ q=6*i+4*j := by
  rw [interior_period_iff]
  constructor
  · intro h
    let k := (q-2*p)/8
    have hk : q-2*p=8*k := by dsimp [k]; omega
    exact ⟨p+6*k, -p-7*k, by omega, by omega⟩
  · rintro ⟨i,j,hp,hq⟩
    have he : q-2*p=8*(-i-j) := by omega
    rw [he]; omega

end ArithmeticAdditive
