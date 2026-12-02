import OMAReductions.R_oeis_a340230_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H1_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H2_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1

/-- Each argument matches a separate accepted proof in the manifest. -/
theorem A340230.all_checked_leaves_imply_minimum
    (case1 : OMA.R_oeis_a340230_R1.H1)
    (case2 : OMA.R_oeis_a340230_R1_H2_R1.H1)
    (case3 : OMA.R_oeis_a340230_R1_H2_R1.H2)
    (case4 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H1_R1.H1)
    (case5 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H1_R1.H2)
    (case6 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H1_R1.H3)
    (case7 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H2_R1.H1)
    (case8 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H2_R1.H2)
    (case9 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H2_R1.H3)
    (case10 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H2_R1.H4)
    (case11 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1.H1)
    (case12 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1)
    (case13 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2)
    (case14 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3)
    (case15 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1)
    (case16 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2)
    (case17 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3)
    (case18 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1)
    (case19 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2)
    (case20 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3)
    (case21 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1)
    (case22 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2)
    (case23 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3)
    (case24 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1)
    (case25 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2)
    (case26 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3)
    (case27 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1)
    (case28 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2)
    (case29 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3)
    (case30 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1)
    (case31 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2)
    (case32 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3)
    (case33 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1)
    (case34 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2)
    (case35 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3)
    (case36 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1)
    (case37 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2)
    (case38 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3)
    (case39 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1)
    (case40 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2)
    (case41 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3)
    (case42 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1)
    (case43 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2)
    (case44 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3)
    (case45 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1)
    (case46 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2)
    (case47 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3)
    (case48 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1)
    (case49 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2)
    (case50 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3)
    (case51 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1)
    (case52 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2)
    (case53 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3)
    (case54 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1)
    (case55 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2)
    (case56 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H3)
    (case57 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1)
    (case58 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2)
    (case59 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H3)
    (case60 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1.H4)
    : type_of% @_root_.OMA.S_oeis_a340230.main :=
  (OMA.R_oeis_a340230_R1.main case1 (OMA.R_oeis_a340230_R1_H2_R1.main case2 case3 (OMA.R_oeis_a340230_R1_H2_R1_H3_R1.main (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H1_R1.main case4 case5 case6) (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H2_R1.main case7 case8 case9 case10) (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1.main case11 (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1.main (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.main (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.main case12 case13 case14) (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.main case15 case16 case17) (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.main case18 case19 case20) (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.main case21 case22 case23)) (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.main (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.main case24 case25 case26) (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.main case27 case28 case29) (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.main case30 case31 case32) (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.main case33 case34 case35)) (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.main (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.main case36 case37 case38) (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.main case39 case40 case41) (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.main case42 case43 case44) (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.main case45 case46 case47)) (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.main (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.main case48 case49 case50) (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.main case51 case52 case53) (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.main case54 case55 case56) (OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.main case57 case58 case59)))) case60)))

#print axioms A340230.all_checked_leaves_imply_minimum
