import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1

namespace OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1
open OMA.S_oeis_a340230

def H1 : Prop := ∀ m : ℕ, 0 < m →
  ((m % 2 = 1 ∧ m.divisors.card = 6 ∧ ¬3 ∣ m+6) ∨
   (m % 2 = 0 ∧ m.divisors.card = 12 ∧ ¬3 ∣ m+5)) →
  Good 7 m → 213536830501 ≤ m

def H2 : Prop := ∀ m : ℕ, 0 < m →
  ((m % 2 = 1 ∧ m.divisors.card = 6 ∧ 3 ∣ m+6) ∨
   (m % 2 = 0 ∧ m.divisors.card = 12 ∧ 3 ∣ m+5)) →
  Good 7 m → 213536830501 ≤ m

theorem main : H1 → H2 → OMA.R_oeis_a340230_R1_H2_R1_H3_R1.H3 := by
  intro rough divisible m hm cases good
  rcases cases with ⟨h,k⟩ | ⟨h,k⟩
  · by_cases hd : 3 ∣ m+6
    · exact divisible m hm (Or.inl ⟨h,k,hd⟩) good
    · exact rough m hm (Or.inl ⟨h,k,hd⟩) good
  · by_cases hd : 3 ∣ m+5
    · exact divisible m hm (Or.inr ⟨h,k,hd⟩) good
    · exact rough m hm (Or.inr ⟨h,k,hd⟩) good

end OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1
