import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1

namespace OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1

open OMA.S_oeis_a340230

def H1 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  2906631 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 3079125 →
  Good 7 m → 213536830501 ≤ m

def H2 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  3079125 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 3244725 →
  Good 7 m → 213536830501 ≤ m

def H3 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  3244725 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 3440151 →
  Good 7 m → 213536830501 ≤ m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 h3 q m hm kind div bot top good
  let x := (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod
  change 2906631 ≤ x at bot
  change x < 3440151 at top
  by_cases c0 : x < 3079125
  · exact h1 q m hm kind div (show 2906631 ≤ x by omega) (show x < 3079125 by omega) good
  by_cases c1 : x < 3244725
  · exact h2 q m hm kind div (show 3079125 ≤ x by omega) (show x < 3244725 by omega) good
  exact h3 q m hm kind div (show 3244725 ≤ x by omega) (show x < 3440151 by omega) good

end OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
