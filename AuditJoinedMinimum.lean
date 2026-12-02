import JoinedMinimum

theorem A340230.verified_minimum : type_of% @_root_.OMA.S_oeis_a340230.main :=
  A340230.packaged_minimum

theorem OMA.solution : type_of% @_root_.OMA.S_oeis_a340230.main :=
  A340230.verified_minimum

example : IsLeast {m : ℕ | 1 ≤ m ∧ OMA.S_oeis_a340230.Good 7 m} 213536830501 :=
  OMA.solution

#print axioms A340230.verified_minimum
#print axioms OMA.solution
