import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1

namespace OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1

open OMA.S_oeis_a340230

def H1 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  2537535 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 2629935 →
  Good 7 m → 213536830501 ≤ m

def H2 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  2629935 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 2811375 →
  Good 7 m → 213536830501 ≤ m

def H3 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  2811375 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 2906631 →
  Good 7 m → 213536830501 ≤ m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 q m hm kind div bot top good
  let x := (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod
  change 2537535 ≤ x at bot
  change x < 2906631 at top
  by_cases c0 : x < 2629935
  · exact h1 q m hm kind div (show 2537535 ≤ x by omega) (show x < 2629935 by omega) good
  by_cases c1 : x < 2811375
  · exact h2 q m hm kind div (show 2629935 ≤ x by omega) (show x < 2811375 by omega) good
  exact h3 q m hm kind div (show 2811375 ≤ x by omega) (show x < 2906631 by omega) good

end OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
