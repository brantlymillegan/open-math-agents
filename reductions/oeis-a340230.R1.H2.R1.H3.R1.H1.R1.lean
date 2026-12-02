import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1

namespace OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H1_R1
open OMA.S_oeis_a340230

def H1 : Prop := ∀ m : ℕ, ¬3 ∣ m+6 → 0 < m → m % 8 = 5 →
  m.divisors.card = 4 → Good 7 m → 213536830501 ≤ m

def H2 : Prop := ∀ m : ℕ, (m+6).factorization 3 = 1 → 0 < m → m % 8 = 5 →
  m.divisors.card = 4 → Good 7 m → 213536830501 ≤ m

def H3 : Prop := ∀ m : ℕ, 1 < (m+6).factorization 3 → 0 < m → m % 8 = 5 →
  m.divisors.card = 4 → Good 7 m → 213536830501 ≤ m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a340230_R1_H2_R1_H3_R1.H1 := by
  intro primeToThree one several m hm h8 k good
  by_cases h : 3 ∣ m+6
  · have pos := (show Nat.Prime 3 by decide).factorization_pos_of_dvd (by omega : m+6 ≠ 0) h
    by_cases h1 : (m+6).factorization 3 = 1
    · exact one m h1 hm h8 k good
    · exact several m (by omega) hm h8 k good
  · exact primeToThree m h hm h8 k good

end OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H1_R1
