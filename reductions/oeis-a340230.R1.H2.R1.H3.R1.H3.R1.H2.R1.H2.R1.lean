import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1

namespace OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a340230

def H1 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  80223 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 101871 →
  Good 7 m → 213536830501 ≤ m

def H2 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  101871 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 165375 →
  Good 7 m → 213536830501 ≤ m

def H3 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  165375 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 292383 →
  Good 7 m → 213536830501 ≤ m

def H4 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  292383 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 862125 →
  Good 7 m → 213536830501 ≤ m

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 q m hm kind div bot top good
  let x := (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod
  change 80223 ≤ x at bot
  change x < 862125 at top
  by_cases c0 : x < 101871
  · exact h1 q m hm kind div (show 80223 ≤ x by omega) (show x < 101871 by omega) good
  by_cases c1 : x < 165375
  · exact h2 q m hm kind div (show 101871 ≤ x by omega) (show x < 165375 by omega) good
  by_cases c2 : x < 292383
  · exact h3 q m hm kind div (show 165375 ≤ x by omega) (show x < 292383 by omega) good
  exact h4 q m hm kind div (show 292383 ≤ x by omega) (show x < 862125 by omega) good

end OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
