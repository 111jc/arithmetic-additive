import ArithmeticAdditive.Game

namespace ArithmeticAdditive

/- The three sets below use the compressed ordinate t. Strict inequalities in
the outer rays assign the interface seeds to the middle coloring. -/
def Lower (x t : Nat) : Prop := ∃ j, t = 4*j ∧ 6*j < x

def Upper (x t : Nat) : Prop :=
  (∃ i, x = 7*i ∧ 6*i < t) ∨ (∃ i, x = 7*i+2 ∧ 6*i+2 < t)

def Middle (x t : Nat) : Prop :=
  ∃ i j : Nat, (x = 7*i+6*j ∧ t = 6*i+4*j) ∨
    (x = 7*i+6*j+2 ∧ t = 6*i+4*j+2)

private theorem upper_zero (n : Nat) : upperWord (n%7) = 0 ↔ n%7 = 0 ∨ n%7 = 2 :=
  (show ∀ r : Fin 7, upperWord r.val = 0 ↔ r.val = 0 ∨ r.val = 2 from by decide)
    ⟨n%7, by omega⟩

private theorem middle_zero (n : Nat) : middleWord (n%8) = 0 ↔ n%8 = 0 ∨ n%8 = 6 :=
  (show ∀ r : Fin 8, middleWord r.val = 0 ↔ r.val = 0 ∨ r.val = 6 from by decide)
    ⟨n%8, by omega⟩

private theorem zero_residues (x t : Nat) :
    formula x t = 0 ↔
    (6*x ≤ 7*t ∧ (x%7 = 0 ∨ x%7 = 2)) ∨
    (7*t < 6*x ∧ 3*t < 2*x ∧ t%4 = 0) ∨
    (7*t < 6*x ∧ 2*x ≤ 3*t ∧ ((t+6*x)%8 = 0 ∨ (t+6*x)%8 = 6)) := by
  unfold formula
  split
  · rw [upper_zero]; omega
  · split
    · omega
    · rw [middle_zero]; omega

theorem zero_decomposition (x t : Nat) :
    formula x t = 0 ↔ Lower x t ∨ Upper x t ∨ Middle x t := by
  rw [zero_residues]
  constructor
  · rintro (⟨hu,hres⟩ | ⟨_,hl,hres⟩ | ⟨hu,hl,hres⟩)
    · rcases hres with h | h
      · by_cases ht : 6*(x/7) < t
        · exact .inr (.inl (.inl ⟨x/7, by omega, ht⟩))
        · exact .inr (.inr ⟨x/7, 0, .inl ⟨by omega, by omega⟩⟩)
      · by_cases ht : 6*(x/7)+2 < t
        · exact .inr (.inl (.inr ⟨x/7, by omega, ht⟩))
        · exact .inr (.inr ⟨x/7, 0, .inr ⟨by omega, by omega⟩⟩)
    · exact .inl ⟨t/4, by omega, by omega⟩
    · let k := (t+6*x)/8
      rcases hres with h | h
      · have hk : t+6*x = 8*k := by dsimp [k]; omega
        exact .inr (.inr ⟨6*k-5*x, k-t, .inl ⟨by omega, by omega⟩⟩)
      · have hk : t+6*x = 8*k+6 := by dsimp [k]; omega
        exact .inr (.inr ⟨6*k+4-5*x, k+1-t, .inr ⟨by omega, by omega⟩⟩)
  · rintro (⟨j,h⟩ | (⟨i,h⟩ | ⟨i,h⟩) | ⟨i,j,h | h⟩)
    · omega
    · omega
    · omega
    · by_cases hj : j=0
      · subst j
        exact .inl ⟨by omega, .inl (by simp [h.1])⟩
      · have heq : t+6*x = 8*(6*i+5*j) := by omega
        exact .inr (.inr ⟨by omega, by omega, .inl (by simp [heq])⟩)
    · by_cases hj : j=0
      · subst j
        exact .inl ⟨by omega, .inr (by simp [h.1, Nat.mul_add_mod])⟩
      · have heq : t+6*x = 8*(6*i+5*j+1)+6 := by omega
        exact .inr (.inr ⟨by omega, by omega, .inr (by rw [heq]; omega)⟩)

theorem middle_disjoint {x t : Nat} (hm : Middle x t) : ¬Lower x t ∧ ¬Upper x t := by
  obtain ⟨i,j,hm⟩ := hm
  constructor
  · rintro ⟨k,hk⟩; omega
  · rintro (⟨k,hk⟩ | ⟨k,hk⟩) <;> omega

theorem outer_disjoint {x t : Nat} (hl : Lower x t) : ¬Upper x t := by
  obtain ⟨j,hj⟩ := hl
  rintro (⟨k,hk⟩ | ⟨k,hk⟩) <;> omega

inductive Hue where | purple | green | blue

/-- The middle coloring of Figure 17, on the *original*, uncompressed board. -/
inductive Painted : Hue → Nat → Nat → Prop where
  | seed (r : Nat) (hr : r < 2) : Painted .purple 0 r
  | toGreen {x y} : Painted .purple x y → Painted .green (x+2) (y+4)
  | toPurple {x y} : Painted .green x y → Painted .purple (x+5) (y+8)
  | toBlue {c x y} : Painted c x y → Painted .blue (x+6) (y+8)

private def description : Hue → Nat → Nat → Prop
  | .purple, x, t => ∃ i, x = 7*i ∧ t = 6*i
  | .green, x, t => ∃ i, x = 7*i+2 ∧ t = 6*i+2
  | .blue, x, t => Middle x t

private theorem middle_of_desc {c x t} (hd : description c x t) : Middle x t := by
  cases c with
  | purple => obtain ⟨i,hi⟩ := hd; exact ⟨i,0,.inl (by simpa using hi)⟩
  | green => obtain ⟨i,hi⟩ := hd; exact ⟨i,0,.inr (by simpa using hi)⟩
  | blue => exact hd

private theorem paint_desc {c x y} (hp : Painted c x y) : description c x (y/2) := by
  induction hp with
  | seed r hr => exact ⟨0, rfl, by omega⟩
  | toGreen _ ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i, by omega, by omega⟩
  | toPurple _ ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i+1, by omega, by omega⟩
  | toBlue _ ih =>
    obtain ⟨i,j,h | h⟩ := middle_of_desc ih
    · exact ⟨i,j+1,.inl ⟨by omega, by omega⟩⟩
    · exact ⟨i,j+1,.inr ⟨by omega, by omega⟩⟩

private theorem purple_spine (i r : Nat) (hr : r < 2) :
    Painted .purple (7*i) (12*i+r) := by
  induction i with
  | zero => simpa using Painted.seed r hr
  | succ i ih =>
    have step := Painted.toPurple (Painted.toGreen ih)
    rwa [show 7*i+2+5=7*(i+1) by omega,
      show 12*i+r+4+8=12*(i+1)+r by omega] at step

private theorem blue_ray {c x y} (hp : Painted c x y) (j : Nat) :
    ∃ d, Painted d (x+6*j) (y+8*j) := by
  induction j with
  | zero => exact ⟨c, by simpa using hp⟩
  | succ j ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨.blue, by simpa [Nat.mul_succ, Nat.add_assoc] using Painted.toBlue hd⟩

theorem painted_iff (x y : Nat) : (∃ c, Painted c x y) ↔ Middle x (y/2) := by
  constructor
  · rintro ⟨c,hc⟩
    exact middle_of_desc (paint_desc hc)
  · rintro ⟨i,j,h | h⟩
    · obtain ⟨d,hd⟩ := blue_ray (purple_spine i (y%2) (by omega)) j
      exact ⟨d, by rwa [show 7*i+6*j=x by omega, show 12*i+y%2+8*j=y by omega] at hd⟩
    · obtain ⟨d,hd⟩ := blue_ray (Painted.toGreen (purple_spine i (y%2) (by omega))) j
      exact ⟨d, by rwa [show 7*i+2+6*j=x by omega, show 12*i+y%2+4+8*j=y by omega] at hd⟩

/-- The exact middle-segment question of Larsson, Saha and Yokoo. -/
theorem figure17 (x y : Nat) :
    (∃ c, Painted c x y) ↔
    grundy 1 2 (by decide) x y = 0 ∧ ¬Lower x (y/2) ∧ ¬Upper x (y/2) := by
  rw [painted_iff, scaled_value 1 2 (by decide) (by decide), Nat.div_one, zero_decomposition]
  constructor
  · intro hm
    exact ⟨.inr (.inr hm), middle_disjoint hm⟩
  · rintro ⟨hl | hu | hm, hnl, hnu⟩
    · exact (hnl hl).elim
    · exact (hnu hu).elim
    · exact hm

end ArithmeticAdditive
