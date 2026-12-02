import Std

/-! A formula on the compressed board, with moves (1,1), (3,2), (4,3).
The proof checks a finite rectangle and transports the local mex equation
across the rest of the quadrant. -/
namespace ArithmeticAdditive

def upperWord (r : Nat) : Nat :=
  match r with
  | 0 | 2 => 0
  | 1 | 3 => 1
  | 4 | 6 => 2
  | _ => 3

def middleWord (r : Nat) : Nat :=
  match r with
  | 0 | 6 => 0
  | 5 | 7 => 1
  | 2 | 4 => 2
  | _ => 3

def formula (x t : Nat) : Nat :=
  if 6*x ≤ 7*t then upperWord (x % 7)
  else if 3*t < 2*x then t % 4
  else middleWord ((t + 6*x) % 8)

/-- The value 4 denotes an absent option. Only values 0 to 3 affect the mex. -/
def mex3 (a b c : Nat) : Nat :=
  if 0 ≠ a ∧ 0 ≠ b ∧ 0 ≠ c then 0
  else if 1 ≠ a ∧ 1 ≠ b ∧ 1 ≠ c then 1
  else if 2 ≠ a ∧ 2 ≠ b ∧ 2 ≠ c then 2
  else 3

theorem mex3_spec (a b c : Nat) :
    let m := mex3 a b c
    m < 4 ∧ (m ≠ a ∧ m ≠ b ∧ m ≠ c) ∧
      ∀ k, k < m → k = a ∨ k = b ∨ k = c := by
  dsimp only
  unfold mex3
  repeat' split
  all_goals refine ⟨by omega, by omega, ?_⟩
  all_goals intro k hk; omega

def slot (a b x t : Nat) : Nat :=
  if a ≤ x ∧ b ≤ t then formula (x-a) (t-b) else 4

def Local (x t : Nat) : Prop :=
  formula x t = mex3 (slot 1 1 x t) (slot 3 2 x t) (slot 4 3 x t)

instance (x t : Nat) : Decidable (Local x t) := inferInstanceAs (Decidable (_ = _))

private theorem rectangle : ∀ x : Fin 17, ∀ t : Fin 13, Local x.val t.val := by decide

private theorem shiftEast (x t : Nat) (h : 3*t < 2*x) :
    formula (x+1) t = formula x t := by
  simp only [formula, if_neg (show ¬ 6*(x+1) ≤ 7*t by omega),
    if_neg (show ¬ 6*x ≤ 7*t by omega), if_pos h,
    if_pos (show 3*t < 2*(x+1) by omega)]

private theorem shiftNorth (x t : Nat) (h : 6*x ≤ 7*t) :
    formula x (t+1) = formula x t := by
  simp only [formula, if_pos h, if_pos (show 6*x ≤ 7*(t+1) by omega)]

private theorem shiftU (x t : Nat) (h : 2*x ≤ 3*t) :
    formula (x+7) (t+6) = formula x t := by
  have hmod : ((t+6) + 6*(x+7)) % 8 = (t+6*x) % 8 := by omega
  have hup : (6*(x+7) ≤ 7*(t+6)) = (6*x ≤ 7*t) := propext (by omega)
  simp only [formula, hup, Nat.add_mod_right, if_neg (show ¬ 3*t < 2*x by omega),
    if_neg (show ¬ 3*(t+6) < 2*(x+7) by omega), hmod]

private theorem shiftV (x t : Nat) (h : 7*t < 6*x) :
    formula (x+6) (t+4) = formula x t := by
  have hmod : ((t+4) + 6*(x+6)) % 8 = (t+6*x) % 8 := by omega
  have hlo : (3*(t+4) < 2*(x+6)) = (3*t < 2*x) := propext (by omega)
  simp only [formula, if_neg (show ¬ 6*x ≤ 7*t by omega),
    if_neg (show ¬ 6*(x+6) ≤ 7*(t+4) by omega), hlo, Nat.add_mod_right, hmod]

private abbrev Foot (a b : Nat) : Prop :=
  a ≤ 4 ∧ b ≤ 3 ∧ 2*a ≤ 3*b ∧ 3*b ≤ 2*a+1 ∧ 7*b ≤ 6*a+1 ∧ 6*a ≤ 7*b+4

private theorem shiftSlot (a b x t p q : Nat)
    (ha : a ≤ x+p ↔ a ≤ x) (hb : b ≤ t+q ↔ b ≤ t)
    (h : a ≤ x → b ≤ t → formula ((x-a)+p) ((t-b)+q) = formula (x-a) (t-b)) :
    slot a b (x+p) (t+q) = slot a b x t := by
  unfold slot
  simp only [ha, hb]
  split
  next hleg =>
    rw [show x+p-a = (x-a)+p by omega, show t+q-b = (t-b)+q by omega]
    exact h hleg.1 hleg.2
  next => rfl

private theorem transport (x t p q : Nat)
    (h : ∀ a b, Foot a b → slot a b (x+p) (t+q) = slot a b x t)
    (prev : Local x t) : Local (x+p) (t+q) := by
  have h0 := h 0 0 (by decide)
  simp only [slot, Nat.zero_le, and_self, if_true, Nat.sub_zero] at h0
  unfold Local at *
  rw [h0, h 1 1 (by decide), h 3 2 (by decide), h 4 3 (by decide)]
  exact prev

private theorem east (x t : Nat) (hx : 4 ≤ x) (hl : 3*t < 2*x)
    (prev : Local x t) : Local (x+1) t := by
  apply transport x t 1 0 _ prev
  intro a b hab
  rcases hab with ⟨_, _, _, _, _, _⟩
  apply shiftSlot <;> try omega
  intro ha hb
  apply shiftEast
  omega

private theorem north (x t : Nat) (ht : 3 ≤ t) (hu : 6*x+1 ≤ 7*t)
    (prev : Local x t) : Local x (t+1) := by
  apply transport x t 0 1 _ prev
  intro a b hab
  rcases hab with ⟨_, _, _, _, _, _⟩
  apply shiftSlot <;> try omega
  intro ha hb
  apply shiftNorth
  omega

private theorem shiftULocal (x t : Nat) (hx : 4 ≤ x) (ht : 3 ≤ t) (hl : 2*x+1 ≤ 3*t)
    (prev : Local x t) : Local (x+7) (t+6) := by
  apply transport x t 7 6 _ prev
  intro a b hab
  rcases hab with ⟨_, _, _, _, _, _⟩
  apply shiftSlot <;> try omega
  intro ha hb
  apply shiftU
  omega

private theorem shiftVLocal (x t : Nat) (_hx : 4 ≤ x) (ht : 3 ≤ t) (hu : 7*t+5 ≤ 6*x)
    (prev : Local x t) : Local (x+6) (t+4) := by
  apply transport x t 6 4 _ prev
  intro a b hab
  rcases hab with ⟨_, _, _, _, _, _⟩
  apply shiftSlot <;> try omega
  intro ha hb
  apply shiftV
  omega

theorem formula_local (x t : Nat) : Local x t := by
  induction hsum : x+t using Nat.strongRecOn generalizing x t with
  | ind n ih =>
    have cover : (x < 17 ∧ t < 13) ∨
        (5 ≤ x ∧ 3*t < 2*(x-1)) ∨
        (4 ≤ t ∧ 6*x+1 ≤ 7*(t-1)) ∨
        (11 ≤ x ∧ 9 ≤ t ∧ 2*(x-7)+1 ≤ 3*(t-6)) ∨
        (10 ≤ x ∧ 7 ≤ t ∧ 7*(t-4)+5 ≤ 6*(x-6)) := by omega
    rcases cover with small | he | hn | hu | hv
    · exact rectangle ⟨x, small.1⟩ ⟨t, small.2⟩
    · have step := east (x-1) t (by omega) he.2 (ih _ (by omega) _ _ rfl)
      simpa only [show x-1+1=x by omega] using step
    · have step := north x (t-1) (by omega) hn.2 (ih _ (by omega) _ _ rfl)
      simpa only [show t-1+1=t by omega] using step
    · have step := shiftULocal (x-7) (t-6) (by omega) (by omega) hu.2.2 (ih _ (by omega) _ _ rfl)
      simpa only [show x-7+7=x by omega, show t-6+6=t by omega] using step
    · have step := shiftVLocal (x-6) (t-4) (by omega) (by omega) hv.2.2 (ih _ (by omega) _ _ rfl)
      simpa only [show x-6+6=x by omega, show t-4+4=t by omega] using step

end ArithmeticAdditive
