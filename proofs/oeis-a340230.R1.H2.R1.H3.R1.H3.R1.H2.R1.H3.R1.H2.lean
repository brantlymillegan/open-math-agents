-- Credit: Vioano wrote the modular Lean proof of minimality for A340230(7).
-- Credit: Brantly Millegan (brantlymillegan) adapted the reduction and three case proofs for Left to Solve with Codex.
-- Source: Left to Solve receipts 70626 (reduction) and 70604, 70605, 70606 (cases).
-- Credit: chenran818 combined those cases in this file in PR #334801.
import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib
section
namespace OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
open OMA.S_oeis_a340230
def H1 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  1323135 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 1461915 →
  Good 7 m → 213536830501 ≤ m
def H2 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  1461915 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 1590435 →
  Good 7 m → 213536830501 ≤ m
def H3 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  1590435 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 1673595 →
  Good 7 m → 213536830501 ≤ m
theorem main : H1 → H2 → H3 → OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 q m hm kind div bot top good
  let x := (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod
  change 1323135 ≤ x at bot
  change x < 1673595 at top
  by_cases c0 : x < 1461915
  · exact h1 q m hm kind div (show 1323135 ≤ x by omega) (show x < 1461915 by omega) good
  by_cases c1 : x < 1590435
  · exact h2 q m hm kind div (show 1461915 ≤ x by omega) (show x < 1590435 by omega) good
  exact h3 q m hm kind div (show 1590435 ≤ x by omega) (show x < 1673595 by omega) good
end OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
end
section
section
namespace A340230
inductive DivisorChain : ℕ → ℕ → ℕ → Prop
  | one (lo : ℕ) : DivisorChain lo 1 1
  | step {lo p e t u : ℕ} (prime : p.Prime) (lower : lo ≤ p) (positive : 0 < e)
      (tail : DivisorChain (p+1) t u) :
      DivisorChain lo ((e+1)*t) (p^e*u)
theorem divisorChain_of_pos (n lo : ℕ) (hn : n ≠ 0)
    (rough : ∀ p : ℕ, p.Prime → p ∣ n → lo ≤ p) : DivisorChain lo n.divisors.card n := by
  induction n using Nat.strong_induction_on generalizing lo with
  | h n ih =>
    by_cases h1 : n=1
    · subst n
      simpa using DivisorChain.one lo
    let p := n.minFac
    let e := n.factorization p
    let u := n / p^e
    have hp : p.Prime := Nat.minFac_prime h1
    have hpn : p ∣ n := Nat.minFac_dvd n
    have he : 0 < e := hp.factorization_pos_of_dvd hn hpn
    have hu : 0 < u := Nat.ordCompl_pos p hn
    have hnot : ¬p ∣ u := Nat.not_dvd_ordCompl hp hn
    have hm : p^e*u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have ht : n.divisors.card = (e+1)*u.divisors.card := by
      conv_lhs => rw [←hm]
      rw [((Nat.coprime_ordCompl hp hn).pow_left e).card_divisors_mul, Nat.divisors_prime_pow hp]
      simp [u,e]
    have hlt : u < n := by
      rw [←hm]
      have big : 1 < p^e := hp.one_lt.trans_le (Nat.le_self_pow he.ne' p)
      simpa using Nat.mul_lt_mul_of_pos_right big hu
    have htail (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : p+1 ≤ q := by
      have le : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hd.trans (Nat.ordCompl_dvd n p))
      have ne : q ≠ p := by rintro rfl; exact hnot hd
      omega
    have c := DivisorChain.step hp (rough p hp hpn) he (ih u hlt (p+1) hu.ne' htail)
    rwa [←ht,hm] at c
theorem DivisorChain.exponent_bound {lo t n : ℕ} (c : DivisorChain lo t n) :
    ∃ s : ℕ, t ≤ 2^s ∧ lo^s ≤ n := by
  induction c with
  | one => exact ⟨0,by simp,by simp⟩
  | @step lo p e t u hp hlo he tail ih =>
    obtain ⟨s,hd,hs⟩ := ih
    refine ⟨e+s,?_,?_⟩
    · rw [pow_add]
      exact Nat.mul_le_mul Nat.lt_two_pow_self hd
    · rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hlo _)
        ((Nat.pow_le_pow_left (by omega : lo ≤ p+1) _).trans hs)
theorem DivisorChain.rough_power {lo t n h : ℕ} (c : DivisorChain lo t n) (positive : 0 < lo)
    (needed : h = 0 ∨ 2^(h-1) < t) : lo^h ≤ n := by
  obtain ⟨s,ht,hn⟩ := c.exponent_bound
  have hle : h ≤ s := by
    rcases needed with h0 | hneed
    · omega
    · by_contra! hbad
      have rev := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ h-1 by omega)
      omega
  exact (Nat.pow_le_pow_right positive hle).trans hn
theorem DivisorChain.forced_power {ℓ lo t n : ℕ} (hℓ : ℓ.Prime) (chain : DivisorChain lo t n)
    (hd : ℓ ∣ t) : ∃ p, p.Prime ∧ p^(ℓ-1) ∣ n := by
  induction chain with
  | one => exact False.elim (hℓ.not_dvd_one hd)
  | @step lo p e t r hp hlo he tail ih =>
    rcases hℓ.dvd_mul.mp hd with h | h
    · have lb := Nat.le_of_dvd (by omega : 0 < e+1) h
      exact ⟨p, hp, dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : ℓ-1 ≤ e)) r⟩
    · obtain ⟨p, hp, hw⟩ := ih h
      exact ⟨p, hp, dvd_mul_of_dvd_right hw _⟩
end A340230
end
section
namespace A340230.PrimePower
inductive Chain : ℕ → ℕ → ℕ → Prop
  | one (lo : ℕ) : Chain lo 0 1
  | step {lo p k v u : ℕ} (hp : p.Prime) (hlo : lo ≤ p) (hv : 0 < v)
      (tail : Chain (p+1) k u) :
      Chain lo (v+k) (p ^ (2^v-1) * u)
private theorem eq_one_of_card_one {n : ℕ} (hn : n ≠ 0) (h : n.divisors.card = 1) : n = 1 := by
  by_contra hh
  have hs : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [Nat.mem_divisors, hn]
  have bound := Finset.card_le_card hs
  simp [Ne.symm hh, h] at bound
theorem chain_of_tau (k n lo : ℕ) (hn : n ≠ 0) (ht : n.divisors.card = 2^k)
    (rough : ∀ p : ℕ, p.Prime → p ∣ n → lo ≤ p) : Chain lo k n := by
  induction k using Nat.strong_induction_on generalizing n lo with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      have h1 := eq_one_of_card_one hn (by simpa using ht)
      subst n
      exact .one lo
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp at ht
      exact hk (Nat.pow_right_injective (by decide : 2 ≤ 2) (by simpa using ht.symm : 2^k = 2^0))
    let p := n.minFac
    let e := n.factorization p
    let u := n / p^e
    have hp : p.Prime := Nat.minFac_prime hn1
    have hpn : p ∣ n := Nat.minFac_dvd n
    have he : 0 < e := hp.factorization_pos_of_dvd hn hpn
    have hu : 0 < u := Nat.ordCompl_pos p hn
    have hnot : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hn
    have hm : p ^ e * u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have htau : n.divisors.card = (e+1)*u.divisors.card := by
      conv_lhs => rw [← hm]
      rw [((Nat.coprime_ordCompl hp hn).pow_left e).card_divisors_mul, Nat.divisors_prime_pow hp]
      simp [u,e]
    have hd : e+1 ∣ 2^k := ⟨u.divisors.card, ht.symm.trans htau⟩
    obtain ⟨v,hvk,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hvpos : 0 < v := by
      by_contra! h
      have : v = 0 := by omega
      simp [this] at hv
      omega
    have hchild : u.divisors.card = 2^(k-v) := by
      rw [← Nat.pow_div hvk (by decide : 0 < 2), ← ht, htau, hv,
        Nat.mul_div_cancel_left _ (by positivity)]
    have hrough (q : ℕ) (hq : q.Prime) (hqu : q ∣ u) : p+1 ≤ q := by
      have hl : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hqu.trans (Nat.ordCompl_dvd n p))
      have hne : q ≠ p := by rintro rfl; exact hnot hqu
      omega
    have tail := ih (k-v) (by omega) u (p+1) hu.ne' hchild hrough
    have chain := Chain.step hp (rough p hp hpn) hvpos tail
    have hk' : v + (k-v) = k := by omega
    have he' : 2^v-1 = e := by omega
    rwa [hk', he', hm] at chain
theorem Chain.pow_le {lo k n : ℕ} (c : Chain lo k n) : lo^k ≤ n := by
  induction c with
  | one => simp
  | @step lo p k v u hp hlo hv tail ih =>
    have he : v ≤ 2^v-1 := by have := Nat.lt_two_pow_self (n:=v); omega
    calc
      lo^(v+k) = lo^v * lo^k := by rw [pow_add]
      _ ≤ p^(2^v-1) * (p+1)^k := Nat.mul_le_mul
        ((Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right hp.pos he))
        (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := Nat.mul_le_mul_left _ ih
theorem Chain.zero {lo n : ℕ} (c : Chain lo 0 n) : n = 1 := by
  generalize hk : 0 = k at c
  cases c with
  | one => rfl
  | step hp hlo hv tail => omega
private theorem odd_power_unit {p v : ℕ} (hp : p.Prime) (hlo : 7 ≤ p) (hv : 0 < v) :
    p^(2^v-1) ≡ p [MOD 24] := by
  have hh (q : ℕ) (hq : 2 ≤ q) (hq' : q < p) : p % q ≠ 0 := by
    intro h
    have := (Nat.dvd_prime_two_le hp hq).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have tab : ∀ s : Fin 24, s.val%2 ≠ 0 → s.val%3 ≠ 0 → s.val^2 % 24 = 1 := by decide +kernel
  have a := tab ⟨p%24, Nat.mod_lt p (by decide)⟩
  have h2 : (p%24)%2 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 24)]; exact hh 2 (by decide) (by omega)
  have h3 : (p%24)%3 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 24)]; exact hh 3 (by decide) (by omega)
  have hs : p^2 ≡ 1 [MOD 24] := by
    change p^2 % 24 = 1
    rw [Nat.pow_mod]
    exact a h2 h3
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
  have hpos : 0 < 2^v := by positivity
  have e : 2^(v+1)-1 = 2*(2^v-1)+1 := by rw [pow_succ]; omega
  rw [e, pow_succ, pow_mul]
  simpa using (hs.pow (2^v-1)).mul (Nat.ModEq.refl p)
theorem terminal_residue {base p v : ℕ} (hp : p.Prime) (hlo : 7 ≤ p) (hv : 0 < v)
    (hm : (base*p^(2^v-1)) % 24 = 19) : p % 24 = (19*(base%24))%24 := by
  have he := (Nat.ModEq.refl base).mul (odd_power_unit hp hlo hv)
  have h : (base*p)%24 = 19 := Eq.trans (show (base*p)%24 = _ from he.symm) hm
  have tab : ∀ a r : Fin 24, (a.val*r.val)%24 = 19 → r.val = (19*a.val)%24 := by decide +kernel
  apply tab ⟨base%24,Nat.mod_lt _ (by decide)⟩ ⟨p%24,Nat.mod_lt _ (by decide)⟩
  simpa only [← Nat.mul_mod] using h
def scan (visit : ℕ → Bool) (cap exp step : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, start =>
    if start^exp ≤ cap then visit start && scan visit cap exp step fuel (start+step) else true
theorem scan_mem (visit : ℕ → Bool) (cap exp step fuel start j : ℕ)
    (hh : scan visit cap exp step fuel start = true) (hj : j < fuel)
    (hu : (start+j*step)^exp ≤ cap) : visit (start+j*step) = true := by
  induction fuel generalizing start j with
  | zero => omega
  | succ fuel ih =>
    have hs : start^exp ≤ cap := (Nat.pow_le_pow_left (Nat.le_add_right _ _) _).trans hu
    simp only [scan, if_pos hs, Bool.and_eq_true] at hh
    cases j with
    | zero => simpa using hh.1
    | succ j =>
      have eq : start+(j+1)*step = (start+step)+j*step := by ring
      rw [eq] at hu ⊢
      exact ih _ j hh.2 (by omega) hu
def inspect (bound : ℕ) (primeOK reject : ℕ → Bool) (recur : ℕ → ℕ → ℕ → Bool)
    (k lo base v : ℕ) : Bool :=
  let ex := 2^v-1
  let remaining := k-v
  let cap := bound/base
  if remaining = 0 then
    let strt := (lo/24)*24 + (19*(base%24))%24
    scan (fun p => decide (p < lo) || !primeOK p || reject (base*p^ex)) cap ex 24 (bound+1) strt
  else
    scan (fun p => !primeOK p || recur remaining (p+1) (base*p^ex))
      cap (ex+remaining) 1 (bound+1) lo
def verify (bound : ℕ) (primeOK reject : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, base => reject base
  | depth+1, k, lo, base =>
    if k = 0 then reject base
    else (List.range k).all fun j => inspect bound primeOK reject
      (verify bound primeOK reject depth) k lo base (j+1)
theorem verify_sound (bound : ℕ) (primeOK reject : ℕ → Bool)
    (prime_ok : ∀ p : ℕ, p.Prime → primeOK p = true) (depth k lo base n : ℕ)
    (hd : k ≤ depth) (hlo : 7 ≤ lo) (hb : 0 < base) (c : Chain lo k n)
    (hbound : base*n ≤ bound) (hmod : (base*n)%24 = 19)
    (checked : verify bound primeOK reject depth k lo base = true) : reject (base*n) = true := by
  induction depth generalizing k lo base n with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    simpa [c.zero,verify] using checked
  | succ depth ih =>
    cases c with
    | one => simpa [verify] using checked
    | @step lo p k v u hp hlp hv tail =>
      have ht : v+k ≠ 0 := by omega
      simp only [verify,if_neg ht,List.all_eq_true,List.mem_range] at checked
      have jlt : v-1 < v+k := by omega
      have hi := checked (v-1) jlt
      rw [show v-1+1 = v by omega] at hi
      let e := 2^v-1
      have he : 0 < e := by
        change 0 < 2^v-1
        have := Nat.lt_two_pow_self (n:=v)
        omega
      have hlower : p^k ≤ u :=
        (Nat.pow_le_pow_left (by omega : p ≤ p+1) k).trans tail.pow_le
      have hcap : p^(e+k) ≤ bound/base := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add, Nat.mul_comm _ base]
        exact (Nat.mul_le_mul_left base (Nat.mul_le_mul_left _ hlower)).trans hbound
      have pbound : p ≤ bound := (Nat.le_self_pow (by omega : e+k ≠ 0) p).trans
        (hcap.trans (Nat.div_le_self _ _))
      have hrem : v+k-v = k := by omega
      by_cases hk : k=0
      · subst k
        have hu := tail.zero
        subst u
        simp only [Nat.mul_one] at hmod hbound ⊢
        have hr := terminal_residue hp (hlo.trans hlp) hv hmod
        let start := lo/24*24+(19*(base%24))%24
        let j := p/24-lo/24
        have hidx : start+j*24 = p := by
          dsimp [start,j]
          omega
        have hj : j < bound+1 := by dsimp [j]; omega
        simp only [inspect,hrem,ite_true] at hi
        have hh := scan_mem _ _ _ _ _ start j hi hj
          (by simpa only [hidx,Nat.add_zero] using hcap)
        rw [hidx] at hh
        simpa [not_lt.mpr hlp,prime_ok p hp,e] using hh
      · simp only [inspect,hrem,if_neg hk] at hi
        have hidx : lo+(p-lo)*1=p := by omega
        have hh := scan_mem _ _ _ _ _ lo (p-lo) hi (by omega)
          (by simpa only [hidx] using hcap)
        rw [hidx] at hh
        simp only [prime_ok p hp,Bool.not_true,Bool.false_or] at hh
        have hnext :=  ih k (p+1) (base*p^e) u (by omega) (by omega) (Nat.mul_pos hb (pow_pos hp.pos _)) tail
          (by simpa only [Nat.mul_assoc] using hbound) (by simpa only [Nat.mul_assoc] using hmod) hh
        simpa only [Nat.mul_assoc] using hnext
theorem prime_start_bound (primeOK reject : ℕ → Bool)
    (prime_ok : ∀ p : ℕ, p.Prime → primeOK p = true)
    (checked : verify 213536830506 primeOK reject 7 7 7 1 = true)
    (reject_sound : ∀ m : ℕ, m < 213536830501 → m.Prime → m % 24 = 13 → ((m+1)/2).Prime →
      (m+6).Coprime 30 → (∀ i : ℕ, i < 7 →
        (m+i).divisors.card = 2^i*m.divisors.card) → reject (m+6) = false)
    (m : ℕ) (hp : m.Prime) (hres : m%24=13) (hh : ((m+1)/2).Prime)
    (hc : (m+6).Coprime 30)
    (hrun : ∀ i : ℕ, i < 7 → (m+i).divisors.card = 2^i*m.divisors.card) :
    213536830501 ≤ m := by
  by_contra! small
  have ht : m.divisors.card = 2 := by simp [hp.divisors, ne_of_lt hp.one_lt]
  have htq : (m+6).divisors.card = 2^7 := by
    simpa [ht] using hrun 6 (by decide)
  have rough (p : ℕ) (hprime : p.Prime) (hd : p ∣ m+6) : 7 ≤ p := by
    by_contra! h
    have hh30 : p ∣ 30 := by
      interval_cases p <;> first | decide | norm_num at hprime
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hprime,hd,hh30⟩) hc
  have rep := chain_of_tau 7 (m+6) 7 (by omega) htq rough
  have yes := verify_sound 213536830506 primeOK reject prime_ok 7 7 7 1 (m+6)
    (by decide) (by decide) (by decide) rep (by omega) (by omega) checked
  simp [reject_sound m small hp hres hh hc hrun] at yes
end A340230.PrimePower
end
section
namespace A340230.ExactEnumeration
open PrimePower (scan scan_mem)
def divisorChoices (t : ℕ) : List ℕ :=
  (List.range (t+1)).filter fun d => decide (2 ≤ d) && t % d == 0
theorem mem_divisorChoices (d u : ℕ) (hd : 2 ≤ d) (hu : 0 < u) :
    d ∈ divisorChoices (d*u) := by
  apply List.mem_filter.mpr
  have h := Nat.mul_le_mul_left d hu
  refine ⟨List.mem_range.mpr (by omega), ?_⟩
  simp [hd]
def needed (t : ℕ) : ℕ := if t ≤ 1 then 0 else (t-1).log2 + 1
theorem needed_bound (t : ℕ) : needed t=0 ∨ 2^(needed t-1)<t := by
  by_cases h : t ≤ 1
  · simp [needed,h]
  · right
    simp only [needed,if_neg h,Nat.add_sub_cancel]
    have := Nat.log2_self_le (show t-1 ≠ 0 by omega)
    omega
private theorem count_pos {lo t n : ℕ} (c : DivisorChain lo t n) : 0 < t := by
  induction c with
  | one => decide
  | step hp hlo he tail ih => exact Nat.mul_pos (by omega) ih
private theorem one_tail {lo t n : ℕ} (c : DivisorChain lo t n) (ht : t=1) : n=1 := by
  cases c with
  | one => rfl
  | @step lo p e t u hp hl he tail =>
    have h := Nat.mul_le_mul_left (e+1) (count_pos tail)
    have : e+1 ≤ (e+1)*t := by simpa using h
    omega
def inspect (bound modulus : ℕ) (primes reject : ℕ → Bool)
    (residues : ℕ → ℕ → List ℕ) (recur : ℕ → ℕ → ℕ → Bool)
    (t lo base d : ℕ) : Bool :=
  let e := d-1
  let rest := t/d
  if rest=1 then
    (residues base e).all fun r =>
      scan (fun p => decide (p<lo) || !primes p || reject (base*p^e))
        (bound/base) e modulus (bound+1) (lo/modulus*modulus+r)
  else
    scan (fun p => !primes p || recur rest (p+1) (base*p^e))
      (bound/base) (e+needed rest) 1 (bound+1) lo
def verify (bound modulus : ℕ) (primes reject : ℕ → Bool) (choices : ℕ → List ℕ)
    (residues : ℕ → ℕ → List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, _, base => decide (t=1) && reject base
  | depth+1, t, lo, base =>
    if t=1 then reject base else (choices t).all fun d =>
      inspect bound modulus primes reject residues
        (verify bound modulus primes reject choices residues depth) t lo base d
theorem verify_sound (bound modulus minPrime : ℕ) (primes reject : ℕ → Bool)
    (choices : ℕ → List ℕ) (residues : ℕ → ℕ → List ℕ) (allowed : ℕ → Prop)
    (choice_ok : ∀ d u : ℕ, 2≤d → 0<u → d ∈ choices (d*u))
    (residue_ok : ∀ base p e : ℕ, minPrime≤p → p.Prime → 0<e →
      allowed (base*p^e) → p%modulus ∈ residues base e)
    (depth lo t n base : ℕ) (hb : 0<base) (hlo : minPrime≤lo)
    (prime_ok : ∀ p : ℕ, p.Prime → p ∣ n → primes p=true)
    (c : DivisorChain lo t n) (hbound : base*n≤bound) (hallow : allowed (base*n))
    (checked : verify bound modulus primes reject choices residues depth t lo base=true) :
    reject (base*n)=true := by
  induction depth generalizing lo t n base with
  | zero =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at checked
    simpa [one_tail c checked.1] using checked.2
  | succ depth ih =>
    cases c with
    | one => simpa [verify] using checked
    | @step lo p e t u hp hlp he tail =>
      have pd : p ∣ p^e*u := dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _
      have pok := prime_ok p hp pd
      have qok (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : primes q=true :=
        prime_ok q hq (dvd_mul_of_dvd_right hd _)
      have hpos := count_pos tail
      have hne : (e+1)*t ≠ 1 := by
        have h := Nat.mul_le_mul_left (e+1) hpos
        simp only [Nat.mul_one] at h
        omega
      simp only [verify,if_neg hne,List.all_eq_true] at checked
      have choice := checked (e+1) (choice_ok (e+1) t (by omega) hpos)
      have rest : ((e+1)*t)/(e+1)=t := Nat.mul_div_cancel_left _ (by omega)
      have pover : p^(needed t) ≤ u := (Nat.pow_le_pow_left (by omega : p≤p+1) _).trans
        (tail.rough_power (by omega) (needed_bound t))
      have cap : p^(e+needed t) ≤ bound/base := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ base]
        exact (Nat.mul_le_mul_left base (Nat.mul_le_mul_left _ pover)).trans hbound
      have pb : p ≤ bound := (Nat.le_self_pow (by omega : e+needed t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases ht : t=1
      · have hu := one_tail tail ht
        subst u
        simp only [Nat.mul_one] at hallow hbound ⊢
        simp only [inspect,rest,Nat.add_sub_cancel] at choice
        rw [if_pos ht, List.all_eq_true] at choice
        have hrow := choice (p%modulus) (residue_ok base p e (hlo.trans hlp) hp he hallow)
        let j := p/modulus-lo/modulus
        let s := lo/modulus*modulus+p%modulus
        have hd : lo/modulus ≤ p/modulus := Nat.div_le_div_right hlp
        have hsum : lo/modulus + j = p/modulus := by dsimp [j]; omega
        have idx : s+j*modulus=p := by
          calc
            _ = p%modulus+(lo/modulus+j)*modulus := by dsimp [s]; ring
            _ = p := by rw [hsum,Nat.mul_comm (p/modulus),Nat.mod_add_div]
        have jbound : j < bound+1 := Nat.lt_succ_of_le
          (((Nat.sub_le (p/modulus) (lo/modulus)).trans (Nat.div_le_self p modulus)).trans pb)
        have hpbound : p^e ≤ bound/base := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using hbound)
        have hh := scan_mem _ _ _ _ _ s j hrow jbound (by rwa [idx])
        rw [idx] at hh
        simpa [not_lt.mpr hlp,pok] using hh
      · simp only [inspect,rest,if_neg ht,Nat.add_sub_cancel] at choice
        have idx : lo+(p-lo)*1=p := by omega
        have hh := scan_mem _ _ _ _ _ lo (p-lo) choice (by omega) (by rwa [idx])
        rw [idx] at hh
        simp only [pok,Bool.not_true,Bool.false_or] at hh
        have next := ih (p+1) t u (base*p^e) (Nat.mul_pos hb (pow_pos hp.pos _)) (by omega)
          qok tail (by simpa [Nat.mul_assoc] using hbound) (by simpa [Nat.mul_assoc] using hallow) hh
        simpa [Nat.mul_assoc] using next
end A340230.ExactEnumeration
end
section
namespace A340230
def Run (m : ℕ) : Prop :=
  ∀ i : ℕ, i < 7 → (m + i).divisors.card = 2 ^ i * m.divisors.card
theorem tau_le_two_pow_length {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card ≤ 2 ^ n.primeFactorsList.length := by
  have hf := ArithmeticFunction.cardFactors_eq_sum_factorization (n := n)
  simp only [ArithmeticFunction.cardFactors_apply, Finsupp.sum, Nat.support_factorization] at hf
  rw [Nat.card_divisors hn, hf]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, 2 ^ n.factorization p :=
      Finset.prod_le_prod' fun _ _ => Nat.lt_two_pow_self
    _ = _ := Finset.prod_pow_eq_pow_sum _ _ _
def Covers (b mask : ℕ) : Prop :=
  ∀ p : Fin b, p.val.Prime → p.val ∣ mask
instance (b mask : ℕ) : Decidable (Covers b mask) := inferInstanceAs
  (Decidable (∀ p : Fin b, p.val.Prime → p.val ∣ mask))
theorem rough_tau {q b mask h : ℕ} (hq : q ≠ 0) (hb : 0 < b) (hc : Covers b mask)
    (hg : q.Coprime mask) (hu : q < b ^ (h + 1)) : q.divisors.card ≤ 2 ^ h := by
  have hmin (p : ℕ) (hp : p ∈ q.primeFactorsList) : b ≤ p := by
    by_contra! hh
    have hd := hc ⟨p, hh⟩ (Nat.prime_of_mem_primeFactorsList hp)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, Nat.prime_of_mem_primeFactorsList hp, Nat.dvd_of_mem_primeFactorsList hp, hd⟩) hg
  have hprod := q.primeFactorsList.pow_card_le_prod b hmin
  rw [Nat.prod_primeFactorsList hq] at hprod
  have hlength : q.primeFactorsList.length ≤ h := by
    by_contra! hh
    exact (not_lt_of_ge ((Nat.pow_le_pow_right hb hh).trans hprod)) hu
  exact (tau_le_two_pow_length hq).trans (Nat.pow_le_pow_right (by decide) hlength)
def smallTau (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactorsList.toFinset, (d.primeFactorsList.count p + 1)
theorem smallTau_eq {d : ℕ} (hd : d ≠ 0) : smallTau d = d.divisors.card := by
  rw [Nat.card_divisors hd]
  simp only [smallTau, Nat.primeFactorsList_count_eq, Nat.primeFactors]
structure Rule where
  offset : ℕ
  smooth : ℕ
  cap : ℕ
  mask : ℕ
  offset_lt : offset < 7
  excludes : ∀ q : ℕ, q ≠ 0 → q.Coprime mask → q < cap →
    (smooth * q).divisors.card < 3 * 2 ^ offset
def mkRule (i d b mask h td : ℕ)
    (hi : i < 7) (hd : d ≠ 0) (hb : 0 < b) (hc : Covers b mask)
    (ht : smallTau d = td) (hu : td * 2 ^ h < 3 * 2 ^ i) : Rule where
  offset := i
  smooth := d
  cap := b ^ (h + 1)
  mask := d * mask
  offset_lt := hi
  excludes := by
    intro q hq hg hcap
    obtain ⟨hqd, hqm⟩ := Nat.coprime_mul_iff_right.mp hg
    rw [hqd.symm.card_divisors_mul, ← smallTau_eq hd, ht]
    exact (Nat.mul_le_mul_left td (rough_tau hq hb hc hqm hcap)).trans_lt hu
theorem square_three_divisors {r : ℕ} (hr : 2 ≤ r) : 3 ≤ (r*r).divisors.card := by
  have h1 : 1 < r := by omega
  have hr2 : r < r*r := by nlinarith
  have hn : r*r ≠ 0 := by positivity
  have hs : ({1,r,r*r} : Finset ℕ) ⊆ (r*r).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with h | h | h <;> subst d <;> simp [Nat.mem_divisors, hn]
  have hz := Finset.card_le_card hs
  simpa [ne_of_lt h1, ne_of_lt hr2, ne_of_lt (h1.trans hr2)] using hz
def Rule.accepts (w : Rule) (r : ℕ) : Bool :=
  let n := r*r + w.offset
  let q := n / w.smooth
  w.smooth * q == n && q < w.cap && q.gcd w.mask == 1
theorem Rule.sound (w : Rule) {r : ℕ} (hr : 2 ≤ r) (hw : w.accepts r = true) :
    ¬Run (r*r) := by
  let q := (r*r + w.offset) / w.smooth
  change (w.smooth*q == r*r+w.offset && q < w.cap && q.gcd w.mask == 1) = true at hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
  obtain ⟨⟨heq,hcap⟩,hg⟩ := hw
  have hq : q ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at heq
    have : 0 < r*r := by positivity
    omega
  have ht := w.excludes q hq hg hcap
  rw [heq] at ht
  intro hrun
  rw [hrun w.offset w.offset_lt] at ht
  have hs := Nat.mul_le_mul_left (2 ^ w.offset) (square_three_divisors hr)
  omega
def NoSquares (start stop : ℕ) : Prop :=
  ∀ r : ℕ, start ≤ r → r < stop → ¬Run (r*r)
theorem NoSquares.join {a b c : ℕ} (hl : NoSquares a b) (hr : NoSquares b c) :
    NoSquares a c := by
  intro r ha hc
  by_cases h : r < b
  · exact hl r ha h
  · exact hr r (by omega) hc
structure Cutoff where
  base : ℕ
  mask : ℕ
  pos : 0 < base
  cover : Covers base mask
structure Family where
  offset : ℕ
  smooth : ℕ
  height : ℕ
  count : ℕ
  offset_lt : offset < 7
  smooth_ne : smooth ≠ 0
  count_eq : smallTau smooth = count
  limit : count * 2 ^ height < 3 * 2 ^ offset
def Family.rule (f : Family) (c : Cutoff) : Rule :=
  mkRule f.offset f.smooth c.base c.mask f.height f.count
    f.offset_lt f.smooth_ne c.pos c.cover f.count_eq f.limit
def popChoice : ℕ → ℕ → ℕ × ℕ
  | 0, bits => (0, bits)
  | fuel+1, bits =>
    if bits % 2 = 0 then (0, bits / 2)
    else
      match popChoice fuel (bits/2) with
      | (n, rest) => (n+1, rest)
def pickRule (families : ℕ → ℕ → Family) (cut : ℕ → ℕ → Cutoff)
    (r bits : ℕ) : Rule × ℕ :=
  match popChoice 64 bits with
  | (n, rest) =>
    let f := families (r % 210) n
    let q := (r*r + f.offset) / f.smooth
    (f.rule (cut f.height q), rest)
def checkEncoded (choose : ℕ → ℕ → Rule × ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len+1, r, bits =>
    match choose r bits with
    | (w, rest) => w.accepts r && checkEncoded choose len (r+1) rest
theorem checkEncoded_sound (choose : ℕ → ℕ → Rule × ℕ) (len start bits : ℕ)
    (hstart : 2 ≤ start) (hc : checkEncoded choose len start bits = true) :
    NoSquares start (start + len) := by
  induction len generalizing start bits with
  | zero => intro r h₁ h₂; omega
  | succ len ih =>
    obtain ⟨w,z,hchoose⟩ : ∃ w z, choose start bits = (w,z) := ⟨_,_,rfl⟩
    simp only [checkEncoded, hchoose, Bool.and_eq_true] at hc
    obtain ⟨hw,hrest⟩ := hc
    intro r hlo hhi
    by_cases heq : r = start
    · subst r
      exact w.sound hstart hw
    · exact ih (start+1) z (by omega) hrest r (by omega) (by omega)
end A340230
end
section
namespace A340230.RoughSquareBound
open ExactEnumeration (needed needed_bound)
theorem exists_prime_square {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (rough : ∀ q : ℕ, q.Prime → q ∣ n → r ≤ q)
    (three : 3 ∣ n.divisors.card) :
    ∃ p : ℕ, p.Prime ∧ p^2 ∣ n ∧ p^2 * r^(needed n.divisors.card - 2) ≤ n := by
  have chain := divisorChain_of_pos n 0 hn (fun _ _ _ => Nat.zero_le _)
  obtain ⟨p, hp, ps⟩ := DivisorChain.forced_power Nat.prime_three chain three
  change p^2 ∣ n at ps
  refine ⟨p, hp, ps, ?_⟩
  obtain ⟨u, hu⟩ := ps
  have un : u ≠ 0 := fun h => hn (by simp [hu,h])
  have ud : u ∣ n := hu ▸ dvd_mul_left u _
  have lower (q : ℕ) (hq : q ∈ u.primeFactorsList) : r ≤ q :=
    rough q (Nat.prime_of_mem_primeFactorsList hq) ((Nat.dvd_of_mem_primeFactorsList hq).trans ud)
  have prod := u.primeFactorsList.pow_card_le_prod r lower
  rw [Nat.prod_primeFactorsList un] at prod
  have len : n.primeFactorsList.length = 2 + u.primeFactorsList.length := by
    change ArithmeticFunction.cardFactors n = 2 + ArithmeticFunction.cardFactors u
    rw [hu, ArithmeticFunction.cardFactors_mul (pow_ne_zero _ hp.ne_zero) un,
      ArithmeticFunction.cardFactors_apply_prime_pow hp]
  have enough : needed n.divisors.card ≤ n.primeFactorsList.length := by
    rcases needed_bound n.divisors.card with zero | low
    · omega
    · by_contra! bad
      have upper := tau_le_two_pow_length hn
      have lowerpow := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show n.primeFactorsList.length ≤ needed n.divisors.card - 1 by omega)
      omega
  exact (Nat.mul_le_mul_left (p^2)
    ((Nat.pow_le_pow_right hr (show needed n.divisors.card-2 ≤ u.primeFactorsList.length by omega)).trans prod)).trans_eq hu.symm
theorem mask_excludes_three {n r cut mask : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (rough : ∀ q : ℕ, q.Prime → q ∣ n → r ≤ q) (hs : Squarefree mask)
    (covered : ∀ q : ℕ, q.Prime → q ≤ cut → q ∣ mask)
    (small : n < (cut+1)^2 * r^(needed n.divisors.card - 2))
    (hit : n.gcd (((mask%n)*(mask%n))%n) ∣ mask%n) : ¬3 ∣ n.divisors.card := by
  intro three
  obtain ⟨p,hp,ps,bound⟩ := exists_prime_square hn hr rough three
  have ple : p ≤ cut := by
    by_contra! high
    have low := Nat.mul_le_mul_right (r^(needed n.divisors.card-2))
      (Nat.pow_le_pow_left (by omega : cut+1≤p) 2)
    omega
  have pn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans ps
  have pa : p ∣ mask%n := (Nat.dvd_mod_iff pn).mpr (covered p hp ple)
  have p2n : p*p ∣ n := by simpa only [pow_two] using ps
  have pg : p*p ∣ n.gcd (((mask%n)*(mask%n))%n) :=
    Nat.dvd_gcd p2n ((Nat.dvd_mod_iff p2n).mpr (mul_dvd_mul pa pa))
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp ((Nat.dvd_mod_iff p2n).mp (pg.trans hit))
end A340230.RoughSquareBound
end
section
namespace A340230.StripCounts
def stripPow (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => p.maxPowDvdDiv n
  | k+1, n =>
    if n % p = 0 then
      let er := stripPow p k (n/p)
      (er.1+1, er.2)
    else (0,n)
theorem stripPow_eq (p k n : ℕ) (hp : 1 < p) (hn : n ≠ 0) :
    stripPow p k n = p.maxPowDvdDiv n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases hd : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero hd
      have eq := Nat.mul_div_cancel' d
      have nz : n/p ≠ 0 := fun h => hn (by simpa [h] using eq.symm)
      rw [stripPow,if_pos hd,ih _ nz]
      exact (eq ▸ Nat.maxPowDvdDiv_base_mul hp nz).symm
    · rw [stripPow,if_neg hd,Nat.maxPowDvdDiv_of_not_dvd (fun dv => hd (Nat.mod_eq_zero_of_dvd dv))]
def stripList : List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], n, t => some (n,t)
  | p::ps, n, t =>
    let er := stripPow p 48 n
    if t % (er.1+1) = 0 then stripList ps er.2 (t/(er.1+1)) else none
def strip (n t : ℕ) : Option (ℕ × ℕ) := stripList [2,3,5,7] n t
theorem stripList_sound (ps : List ℕ) (n t : ℕ)
    (primes : ∀ p ∈ ps, Nat.Prime p) (hn : n ≠ 0) (ht : n.divisors.card=t) :
    ∃ r t', stripList ps n t = some (r,t') ∧ 0<r ∧ r.divisors.card=t' ∧
      r∣n ∧ ∀ p∈ps, ¬p∣r := by
  induction ps generalizing n t with
  | nil => exact ⟨n,t,rfl,Nat.pos_of_ne_zero hn,ht,dvd_rfl,by simp⟩
  | cons p ps ih =>
    have hp := primes p (by simp)
    let e := padicValNat p n
    let u := n.divMaxPow p
    have hprod : p^e*u = n := Nat.pow_padicValNat_mul_divMaxPow p n
    have ud : u∣n := hprod ▸ dvd_mul_left u _
    have un : u ≠ 0 := fun h => hn (by simpa [h] using hprod.symm)
    have pu : ¬p∣u := Nat.not_dvd_divMaxPow hp.one_lt hn
    have hfactor : (e+1)*u.divisors.card=t := by
      rw [←ht,←hprod,((hp.coprime_iff_not_dvd.mpr pu).pow_left e).card_divisors_mul,
        Nat.divisors_prime_pow hp]
      simp
    have hmod : t % (e+1) = 0 := Nat.mod_eq_zero_of_dvd ⟨_,hfactor.symm⟩
    have hcard : u.divisors.card=t/(e+1) := by
      rw [←hfactor,Nat.mul_div_cancel_left _ (by omega)]
    obtain ⟨r,t',ok,rpos,rt,ru,exclude⟩ := ih u (t/(e+1)) (fun q h => primes q (by simp [h])) un hcard
    refine ⟨r,t',?_,rpos,rt,ru.trans ud,?_⟩
    · simp only [stripList,stripPow_eq p 48 n hp.one_lt hn]
      change (if t%(e+1)=0 then stripList ps u (t/(e+1)) else none)=_
      rwa [if_pos hmod]
    · intro q hq hd
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact pu (hd.trans ru)
      · exact exclude q hmem hd
theorem strip_sound {n t : ℕ} (hn : n≠0) (ht : n.divisors.card=t) :
    ∃ r t', strip n t=some (r,t') ∧ 0<r ∧ r.divisors.card=t' ∧
      (∀ p : ℕ, p.Prime → p∣r → 11≤p) := by
  have primes : ∀ p∈([2,3,5,7] : List ℕ), Nat.Prime p := by decide
  obtain ⟨r,t',h,hr,hc,_,excluded⟩ := stripList_sound _ n t primes hn ht
  refine ⟨r,t',h,hr,hc,?_⟩
  intro p hp hd
  by_contra! small
  have cases : ∀ q : Fin 11, q.val.Prime → q.val ∈ ([2,3,5,7] : List ℕ) := by decide
  exact excluded p (cases ⟨p,small⟩ hp) hd
end A340230.StripCounts
end
section
namespace A340230.SmallSquarefreeMasks
def cut (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 53
  | 1 => 251
  | 2 => 997
  | 3 => 4093
  | 4 => 16381
  | _ => 65521
def value (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 0x1c443f2f861d29c3a
  | 1 => 0x75876a8b2c6d3039b0cd06a3aab1d037bd5fdf2eab001d7b6d95221389e29429d5b3ca94ca545d023e06
  | 2 => 0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696
  | 3 => 0x4fe43c99ab1d4b82fb62181608cdf254da35e2509ca1ed2c61a2bc632b4ab01e7665bdc31494e92728925dd7211e8f94b33cf972e2da39b982cb3198b48b74f444d48c40a4286b87bea0b342dd5b00cfd3fe713196fe1a8ef91bfdb256567e83d0f5e4ef8f6f9ff93a21acff3cb617353bc083f1ab635e8507d26ee4308e43ea5d24dde0b1c0b54c1ae384925f2bc1b4283dd5a1d6818e43ed2055fb92d7615f7aeeeb20453336aede273f9dbc43147355bed9561b3167d47f61365a5992721e1c3cd5e6b1b79446b05bc870771d736d4107df5b51059b9a3bff8319130832b54f6820037de9ea7b9cf653b6d1c0d9a37e82d299f2b2116364710c914889f6c5c434731116567cef6d762085c1ce7e7f208db9f843b93d4478594a76af1793d223c27d0702cd452d627568648bad61b1ef7ec587d8ee97c3ad83eef04dd264c0ea1dad1adea22ae802a68734da7e4a1312de6e133630b46620919769a561060cc0caedfd396a9ade2550c1603d29840d68d64c2926fe0d7d245f1819f8ec09ed98e718eb0c68415bd6dbcceb2ae3a354611db9601f72512100a679c9baadc7e2ef50684dae00f67df611174a37f0e0d4ab9828a78c8e5d7a07fd94fd92813231964f0475240b9a774bf08d679d0ff0f27ba0923366a8e3d56f04134f2f87b6acb0e79f4806136de2f7443a0a3d2f3a4716ec861f62dcfc63f58a181987d26ec1c05015a9223b822688cd18e8934197b55f94bd3fbbf956d93c74cb54193fa4235492be0371bac7c60c03b2d3ab16fac739a8b664739ac4334684779568f7ba8358664e5012ef9447d20db63182edebe75ec48aa62444146a198b25836d74d954225debb8bde3fd1fc702db92d856c497cf39a316cdb72d61f205a8eeffbbf4e1c08e4fdc500a6931ff93603bdb5302749b6faa6674a337c963c027a1af07146ea2a7db8fb555d5fc9a6c63def4697757c11e623c79733d1a9e1ed585af2fe3667580230c2bfdb9bb81938dbf0a7cbf93ef619c08baa76
  | 4 => 0x8c8adb36af6569a95372224afa6da5e9f7501a21daf44994283fd93c9928ff0472b37b16bd0f2938b4c7a7074b686bb867da86dc734fd61429733b6502c3789c29a37c433893c067b34c9cebb7cbf10e1d522c8c6743ab6b89b086d703cd88b3ae7627078e12a50f457af020bf21024dc42651e6116efcd649c122ec536dbbaff3289118d8c5a30d4e689a12e829b711ec7571e4702a79d15e52ea9cabe7cb7ad77f016d16db34bb559c53a1a6fe088c18a0d2b252a40f70a1a891f54e9c078d4447cf31b1aec3e49b95db90047e3b6ddd1d5b8f672e72c6cdbca823b35267959a71c0ee8774347c2892d6b4052f05ad3d4f7ccb469f114e4182da9eff9e61a9ebec0cf963430ebdd89296e941a547eda6ef7b814d202d4f5cf61d4d1c0f4b67cb9d13b53148151848762f3b5ca0a067c3e93a5a5b33b3808b19c61e81d571b79deeaa6245ac6fb91299b7b73705cfa16580b4ee9dc6fe1a158b662e6679050a5fb25752872516aff93f840e95d2f1a68b8d499ecef4521d7069b6a2ef0c45fa8f2cfbeaf2beec4a0b0787ea11b529adfdc3828124aac248571edd2f337b6918bfd2bdd3ed24897bcd1970b13ae244d644bdb9a06c7f800cef01aed1393aa63b93477593f54226e80a824104dc5ac72440be06ea0e2bb67fdca846f83410d2ec825f660d813e733c1cc68ea0d0865d4cad4e38c99897f54ed628e6f801624549ec72b171eabf9af5b9b227a2dcc73bfdabbf48147bfaed86fdcceb94a5c8abd392fc04dca04dc799bd5276616c36e3626abfa8ced9a685dc65dd231eab0e57f5a60ee2fc46bb0a3cd2b5ff170de6c80e91854cf8e1a2c79f2395965c33a1e23996d9a91fb8dc5f838f099e8c0327d45f08670c28b9e520b32c15a81dc62a245ded473078720a6a9a595c76a40ab87ca792a09f2c4f564267708bfde96fa7acc97744010619736afd70a44158cbac991ad0364ebb3887d5a72a2b0e3c0fa2df5d4f0249dff1379a482a66899ff8c73cc33d195a2b2916f1941df16cb2d5d57cc4a27646012656b6b5c1e096d919118df5a0adca81b6c08d570da1f8c23a110c4e12765b8b037ee785347452636cbb93ebcf5c650e551a559615b40a791040aeec4a695117dc1c4e2b426e60d1be5494aba0f9bcaeaa1a324891f07b2d23bf64dcacb23d329e2f3c5166ef502d4289284b2f4b13afd7eb97849d26250adaf96e6b850c315bf9a7df0fb8765ccc8a05d198a6e510c47fd515d1b2e98a52cd40b1ea231cd9e34218f3bc3b4c2d8cdcf3ae60c2cbebb8a50d7f41c2fe5f9269ca4b967d38aba99f7972948d3d8bf801af18224dd4d6af8645eea822523ed4e50126e62048cbd4f029ed89a058d0a937e761cb9d9d8633a35f6a87fc85653ddaf880a6a29a4ca100f2891b5162c5c7fd45fef2393997fb9a3c2d3f1d46f599a376a6a3676af79387ef4a6d8cd7d6171785eb8d42291531afcc0942899fdaa9ca8b70fb960c7967fc7537a3cffb2b426e0f3fc9b0eb4694a5ff6365a481c6133c0acb3c20e262cfcd3e0707b0407f5266d09bb2626190c28db2ccffa0254f6a21c16d9efae081bf0d9b9e70a4b78fc226e8f6805db9466ac4fb8747d4eaabbeb1a4dfd9b2f8d8fc4b733807bbd4054fbdff024780a7a1de8b476dd165250286a22d2563f6d786957489807f5200a4e4493f239555bf93ca515d5f183ff08c5c12eda23f9887a655a312bed9d3ad969add6fdb8e34e4bed5d1567b44f45a0057307021aabbef3929cf8996576f0029785dda3718cb7481e897f348fa4efc445de15533c3502104eda177c96da11748422ba332502f7d5dffcb944f53be3623c87e8d6131d8922161220d4af7dcb59236ad663e7a85d6dd49390f7b702233f9be052f7e659d9fae62dc1041744681d2fd4671abb7666b03641cd8367f9c514c58eaefd5410198d89a31773f8b45a710f99008a7c595195b518cec9ff3ee02e91e493069c6e91c8f73ca350e3ef3a4f7f4bc854b370b0c6293ba0c8777e6b4c55afb46c82ef1bf0174bc99b16a8e91fb663f8feb31209ea35a2f3c36ab972ed4e11c4fd3a3a43333a86f4f4bb10576d1f14ff81f4d3d22063e4c4313893f487d404518e04fe771ba18f10597ee160e1a4dc8ad0ea329ab5cfa3d2ba1a06b413c6de8fcdc182b2452e3ac895afef18c62d3e4b4d2c134500515990def467cf31d6a47d86e22dd9aed7a6ab778618cf70a9673e159442002933d0cfb0d77b8105a7a24ac83db9cfc5dc2826bd7c4c22395180c289d65badb31a6d690ade53bae43de95b6ed9302e7cc0382d145dbdc764d3beadb48a31b9040f5a53629bad66ec5b116f3277c95f667ccc8ac8b49373cdffdec8256d62fa392f39cd863aa39582f9ef082054f8b7115c5fa772f4322e371b1d82c4f086ed1b1d879c56762bf361cbfb2cf30fcad2f6a1b3825011d7019cd3e238706f50e5fe77103c5e7175e5d99736e26cf63bf7e29740d9089ef78c90cb60f882fb9a1e417a16de56f3a5d2395e83bd658708a4d0299814070a2961bbade9138a1fc4936f74adad188dc24cb28e57e6009149987301bd4bb49b9ceeb633891e93a17a8b185f454ac197c38cb12429c5a38d2280fae3bf39d80353247d94046a1fcb64873843d7a57dcdac1caae98ba0c5123dac69c942792b73b85472822680a51aaeac2b9542ef0a51f5e93c8ec4a0e967f32c8a0c5e350446b127ce528d6538f567a689d6cb8a14a528c21af79ccc0aa0b7606dfb768f46ddfe5f9581b578b4a26ea15008e633175ae2bfb98ace643a9d60064b808949861482b147a3adc400fb3acbe59d65314e8b0391f747c70a3d220cb046ce4ca60c41f4e9f0a63d5bea3181ef83cbab20b74f1a7cfe7dce0e57f2e930a53c2599cf10686711aa29c59cfb8dcf3c2bfbc7c2809a6e5ca277902bcc1d1defff69875199411e42e808e8cb3563791022962ae7dc0ba55f7d9a025b1fb6f4833129c2356ac954edb3b8b161b514b79af81a4867e2ae25c7fff1bae251b41c1386f1506e9902c30e938b7578444726f20998c01dcdf64c4d61bb4046a51522e82a283298da25f010f36b162750ea6ff241c8bc4fd49dc8aefe21f556cd4c8e20c57ba044135e4e2599c2aea0306161962f07eb1fec12819940c4cddb6b4a56cf891c75198f94a2392d2cd04edb49280c32a25ff21b70401f93bed118e9107b7acdf4a3e51d78cb5deb321d14aaef369232b4c92b917c1a39f1a31b8d6abe215bb793cfdb2dd5c696290b6dde0332cf5fcdf5a28570481329c77fa35047393544d290dc16ed5f6132aaef70b4e6035b7966aa0456897ca756d421c9776d08ed3b296fcf98b711aa4790ec9ce5d412217386f09cb27819ba4f45864b0857d3c0bbd4e022a65ccff7d0777a619a082375f1d243b831d13c433f6ffff4448728ecc81b0951e9d966edc4dd6bb0c546dba09258b3558cc25147ae8270ed39a365845174afe674acb687be74f28478ce1a956f34f0acc02a43be894f98287b782fe5e3a0203cd9b9523b9a29cffbbd9c5317543cba6333543f9315765b78f3f9c4914d46795b2d6bf9e523d70cc4036fef44d7cd82668b8b2b3bf1a93eeb7d866745f95767fe38f14e8fdcaad7657cfbf40718e6946f2384b8b3fb89f02cc5247e4604dc01a0694366605af6f493ef83d1841590908a3168c8a359732f4e8c3ca7dbc07344a234f93888c13781516853bc26859bde283e7ba8a0bdab01a8f75329a6fb43331a26cb127c54db43d22dfad4e0c5a2872e625e8ceefe4069422964194a4e11c339763abb1718f4571682ff140624686978f61b4620dac0ce274069bd2d8d05cd88fa455166cf4183ca988f8bbb1f76fc45e296d95ab4184ee17df540ec720f8e6d95cdacfadeddd1a8a284a2a5a3498332839f9058da07f9a481c1a920398b06d76ce432d760af696a4a1b07b70dca2e31cad5a3ffd83ab5b6db2766927617df5c8ffb90f6e145256e85e76a3f62d06e2c862f9678084a6afbd061519f77267a7367abc67c3392aca512497e68a307844faf07879902f95e10984c64aa741561742aa4620d99676380a1f5dc7a0386af6a2bdc767b8085762da40a334c35e4ecfb78b7d931159ddae4462e44d293f2
  | _ => 0x5ffa2bad4ea35a04327da80510a0f881646a47a75969c3b945c8e9522b2061dcb451dabd24fb2d6801e6381c36dee9569c3c504b10f2cee045ed71e339ac972cee688c7307d728eaa30064c689f6b4a3cbf86fc15ac3e9c53d4979b510a203d9fbd16e8e95521adc2e769d5b2521197dec038475f99bdd51384f1c798857164d2d96e98ae22acfb7d265015663c7c0a18985ee0b572d79f33b0362174aa177b393418b3f4de82b84c0c862bbc615c8e9119274f91b691dd411094a8f7f28eadd7a631c5630c99e37e72e68304239d68512e36938ce9d194a2aec74f303e055c66929c91d841f20223ecf61ef37e01ce18c55f91f4b8c0b9e747eeae9e62ea636bcfe7c5ef9963bf0029efbf1db10abe8412756595847eacce0ce6a2faaa4e91a364e78637781afc8c8936be524556fddd3800d88d2841e320fb0042bdf29dc74e95463c3c1d0409ae7c68c0bd7b76087923391071ee5a3fe90cf9e60e3dcaa1922c92811bd14d2ce1439f61f6dd19cc1c75c179cac2bae6d94cff694c53a87b8e1c972051c2cd0b15f1cc5018aad164720b7810aef0930819e79512e9d6dd97b9a04ac147b6ac8001e66d0a09838d8ad25b88de1cc8339069d743a49f847ebed2e26c041c4d1036761cbf38855e21ed804219845fafb068554c80e092a5862869c6d70ca7ed81922e936de433cb874b6d21a99fcd595e4fc4c9cc31fc24e78483bc712bd9fb5a456fe307fe5001f2f5920d54a5f91f528e69cd2e4e5f10d06eb23495a346e32a8f068fab67a59848b66f93657aa838bb43771d61a4ec66e3d33d364dc162db635e4e2d41ba4d0676acdf88406e29fc62c554e690aedf5712335e26f0445368e1e20fcc78b7e688bab4e08c312c4224e649ac809d14293a8d507e0b7eb3d6e2feaa4c2787f110b2d7b2f30c840738d2a5036b77cecf75a42b64ac92ee46032eca3bd8f818eec4579a6513efbd0aff4f9039894265fb344ffe3fce1ed7546cd371e125eab19558ea7b407ca3ed23b7c7e620f9a58d08ae5210e2bd66cc08967d418755fa0d0905377a313614fdd0f65e775b6f2920dd675b2b3e528fd47d7397721a5abdd78b96b7f3333c2fd7ef960ef2d9608c4e12f6d108a8e21435e8e9625c7d9f1523e15aae6b12118bd2769433c3859cdbf3914305defbc0b697f6d7544fc8285a6c73ccd01dcf50d1d2abdb895dc43501aafd7aa956dc86beaaaf7c1c2620fb898f8e3daa4999296a2ad9d156c6658123ee9c1e176334d51bfb324a56cf96d04fd98551f73ab8ed58bdcd7302ea7faa2db3a59264e4ef95b5fc19bc52f9bf3e301d5e7495676f21ac1a6c4d559736aea364aeae585d06173a0ec39401542615cb2dccf72f6f28190d829567ee10aa2857cea784476652dc97664a0113041d3c2db3e59304443bb7ff6187bb74da965b77630962b1e15f52733f339edeb79a720e78e85472be4794d547750f86b32d635b8afd594ef36ccb7b824ada73883ea2fe4f699a5ddcc79c6d2ba5aed22736bd9e76470871f08d54856cdda78c9c2e949a18f2b9763036551f010fc7c8aca95d23e3a20ae7e8137910f5398dee1fbbf5b0dca316cf5c1b8d389fe168f5165872a32830f8fbef3467e35eb120f78a7a1dc75fe55cdd420889240bfc188e9d01e9574f69a7e5b6e5ffddc010787f178dc7bd6f9c9284367b14fcaae69bb178a0f55115c596aafae28c1109fbd8929ea4ecf101b41c0c2bca6d0a0cdec36f32c63e478eff00d6a0a9b72c2d475a04fd6bb09941093c9ed57c2850e76a8c127dbcc7f095306c4ebeb82ab2418548ca5b581579f550fda7488ec8446a68b99ae0a7bd97618dff22e84133e839a3854b34a4bf609561f31cc02747d6a8a5e7832132480fd9f770cc079aa73659267b076245b03c08de616b53ea0a26a1945f93213d4026efc487aedfa75e8322d9a3027c7ea36506e309d36a426b5d33720004c4f491100ad6dcb99ea121687a32667b11077322435660d7467979e455b0382e963d769def4c4976f47fb62c24cbb8b2365104a77b2ddd24be97ed2c476b294282485fe7278b80042d5ddc6fb7921aad40c234b73784db7113ae81b7077a7fa5c2d6e0e7ffcb87d18454fd37aea2420102900ce305c67785cdd843fc6d464c679dc429aabb90b0fc5a001e1a6e2c02862c849c8e0ab975d7ad281f41e7582de111d5aa8e20606cd1ce35faa4c9bcd73d7488619282b110e7b32686bfd9d1da022eae02f25140770c2119da55f309cd49c365c56a263d633b1c2db127f2bd5a0f724875cb4d50112554b8cff93200ee28c726cf421f25c3e5c255b1ab41ee41063bc27a10380b6deef8724c830e6e1d127f25d4b90714fb22f0318e9ba60be9baff96575a1782019572601a4c9a9de182e66987e9ab127fdb56d60070873035ded72ab02adcd871206159b55a8339ab2e18c3217a4efd476c84ca83e77faea6fcd2dfb531b97b106d4be290422d031ce4cf41bff81e32514a3499e117315865c590ec7532ce2f01032e9074775432df7a54a8ca43c653f09859c1525a482f789dd535ab417003ddd2078b9ef5f792d21d9b121e07a126594777635e3adcbe098566caf81283243843564a0c75d3db5a21218e760e90e7430d882b27d056eb5b40a9e95d5af602c221eb263c0e2f4d92403b0686c61c4dc781286ed0aeef8e3e8d316a7193d3b9dd14e700778a56dcf11409750d1d1c7dec4b1206c6cfb699fd9798dc76008a54b10d1058580084b521bef07949657efe929bc02210ab52278f8738a3c77f6a9ce2fb5b0413e6a39683481befeab322a1023f31d1c00369363d6442966fecdb215426d47b2fac28ec73d273a6af7b3e29fffc329e48b9925f0de9a378f2dc19cd687daaef751c0d97675119f493492f232e802187e965112062773b64a44c99e61e66cbcbdd9f6f7fa57f7370b7eb82346ba4dcd0c13950267632539b567078d488d1a96562d094f58bea92da8157959fee309602208aa411fd8b9f38aad362ce27a613a02939fd9a5dd77719d06b0fddc6975404c1c7b34a17fe98c4ca22393d6b0148f3a1ddb48e63ade13c3efb778229b6aeb7675c819d50f8a0a2f4e76fe0d48cf4f9bb7aea2e6e8cefa08fec4f2615eca86370c4acb8ca17c1d43afcb5f9b84aab024be7b1cfc4ab2c97d646e6b9a15967cca92a40d19437677669e8ec11e7690cbc965480635c419b64414eb4a4434deac0e0f6c9689eee5af6ca6959a67fb6dfc45f9de06dcc2a38e01e7b880ce151c8885aeb9e5b513fac57aa5dbb2ec8f92110b96347e5debd710929b15973f41e5cd33e59297fea93a0b45f173c9753fcdc33828271c2f9dd7e142ee045f09fe3e185ef0ecd7192239e683a57c5cfb9e25f5dc3bd9b8f6fc066d006f6abe78bbaa44dd140cfe03b6dc1b5e23ee8ce667f65be32928b5d9fa4492d308d570877efb55fe16ce00503e1bf6956629e5e0e328a9fb37950f72953b97fcd8a8bfcd51ef53786b0e9df1b82b51afde944e315fd1d3cc11c9742a7d7734ec8ad702561c51c7ae39d55218c3b23a5c0af2ac36f4275e6b1f3cde75290940e163c428cd66f1111ea6b0a82e733284829bb3fae1a7d6a75eae04d9b17b8d749d33cf113fb4db1e61178ee54029d620a268b3f008771cbc51da3016c7786ad811f2fb030578e126271d94a712a4ec0f6ad16bd1445dc5bd699f539abb661f9de42abf84370bfa39553f013c5cfad64b6605deb76f80960f5062248ab189f8eb1c6f7d01ac77ea88c2bc9218e45070f66aec323020e1cf916510049304c953e63dff6474a58f2d3fb4c9c373df453522cfa09eff6f2b9ab174d803694bcd1869b5c67a701078e6fe487b2bce0bd6b7f96bdfb1d9d7d22b2884220eddbf3fc5142788c7b2f54b7a636cbf417939ac3799186bf08c8cde9f7cf6161c7ea11460bbc72c979b654a485f29cb4ae63838b1a0bf624dc50791a8152e0dfbb7fd86fa7909e025ef1dacac38a6c3e4d2a3fa6816c4911c4086e9cb0f624c4aa278103c93d27fe69c2f1f11766b6995d443bed969bd049f0e3c7a1e82cee5e70414701984490c95631b5231eac7133637065dfaf508bee710869d51586fb32739257bb90b9223d7a561d43f72a0b74ec9ea5d12bd0fd763c84a17a3c9faf1b445c777123c03a1681822348b95f0e8c52f6b1227ec85297aca38fb55641b5f22059c383dab220e3dcb69db51670ff6aef897a5965e82b6834c0038f7ab4c6cfa3aa7e373ca49cc5087314768be5b8d5858216c959d67f0037792f06ec8293e77411782ea6f087c6c17f9b577ec89ceda7cb88efcc6f7513909f458c1c6a2cf010b1800e69daa1a6586e7c6d47ca4e8f53a933313bbcfa7b2a8f641902204fa98fd29f61f4093bc51082857197c40daa6346d5869c3a8065fda21cfbddb16ed1087d1d2b8efb07bd2fa8f748eca86a2b2e5dc1b20f902b240892520ff335ef2664239b349a92741d273641e640b77a1ed2bb81aef87c69d453543408dd783ff72e809a68288dbf1fa0d99de6d98f913aab9db760b10bf739b49bf703c417bce3c63a522f5c0305e84ce4c755b1f9755c513f7f99b1e1ff00de2d19361a58d42e96b41c40dcf0a3a876f20780047afd000bbf1e61574568730692829b58f180089a4de0ea339c4840aad6c517e269ecb3036eebffaa19ebf039b990b924299310edf4be97c58b150596bf30c84b8bb6a27a21a22b1b901f45c4107af5a1620094443d404a93cdf142ebe32ecfff812a6020fd1db4124a2a2784a1893ba98f715dbbe3a3724a0cb9aa912212ee6511ce527c7050b350f1f8e41670c3fd6a1627a64dc0ead5eb4cbdc68ec613ae2a3cf647e91ae16698e2e07547e4a3288f64aa9ae8e33ece554d6087c25f52f7ca4588aaeefd92ee2d48ca6a3c0b44755a80a8659aebf4930d94638556e399ce516f4eb934d894d08faecb9bb22cdfca0428e941d962736abdd0ef300b1de958196f25b7fbde635e4db0cf4c26ceeb0348b928ca8b6e4c0e9b7e7e7a2a88760e7ffd532439da9900be1a2182b198a07aa55593637901fbdbad4dbe549bca9dda9347dc9ad533b5c9bd4b40d774b5bbde0057d9521748fd8387c2c6078143f7311a8ae37c8477154ae71e1464b330320c4d00356658d317f3e7264260d423b33256128a57a63007413cdc5361262d246a2a4662aaa43b779f342e5b0ae849f948a79e88e216d501727a5da7b407bba7136c396c34990a465566816d637fa9deaa176beda8fc41335a6072e9ab887b174bdc1927ea65dea778bdc14d9be61994bb75fb0eebd1c8d7d1efc1888d2d43b575928c784cb39ffdf98d0ca1aeea66a77508d165c41281affd39b78053affc8059e7d3545e211460562637ed263195b647f256701c23042acfa77984a485204c5c03ff6beb44ddfcaa3052809d3c0f6bb3458aae2633789d69e04b5d8bef0fd3e33aa4f5e4bf42b9c259572295bd17dee69a5dcfd95111fcd2a22b35aa6e0e97090f01c87becaa0b2050f9a1b23c3b8890a8264226bcf69c46d57d6dfc56285fe798892a9346ecf53efe533616e90d980a43dc5d3248b9b2e5250941f7a45050c0090bade2a8748fa53eab924939ef966c434c3e289d56cea316612c6a93916957b79cba71491f44b88327148a278aac64668e37bfe8e84dc21c55898488098b2aaab605ec863784c696cf7c15efbbcae986983c35113a5ebdeed43424a5bca08edc9aa2d7ea288713c1d2ffd696062f7e26889de7739e05fec3a2d90e14f42831fff082bf575c96247871cda3dc64dbff6710220ab45eb4f326d5212f97a61be38b872fda7259ed6040c82c1e8a4cd11ce78862eedb37df0a478680458fbcc9525ddd9e10fa0c59f64b52c163a295c45fd8d793e3a10fcc86d90357471b2ca1555fc819debf0731c2adaf823df232b937eb301459c31f95383c67fbe3b5ccff9982c02799e97dda63630eb11c0f568197d4f61d6cc7705c0339aba7f4e1fd97ef30b078de3c99fcce317b0d29e355feb4353b604e7b6f4ca2ec265786b137c8a2eb232352df43b257ea9120b18875298146449283685bd406b1682d802bdf31543deeee24e25534ba5af1a82e231e08408ba92baecfa90ab87bd92b25d048ccd9637620d55e12aaa17aebacc8054532b05a26fc2ac57c591b5697e6b2c984acb22742132f84615c74d5e2f85fe3243b979b9cfeb7816db8f284d67ebb8169a1641588590e9c39c2a70d47ebb643fe520d88ddbdcee75341cfd6cf9d7d7ace664d55b51d0ff65de714ba802744180dc106989adc71165b1bb53e99e4498a301fed19a1819c9f84d4a4c25273e9e5411822f51315e20a751d072cace5936ffb280aac42cd97f0bbbc678597d64e460e01ca0a18eda94bab35941dc4c1f5c1afa7d6c583fcc02887f820b9b1b0efa682cab79d4c01749fe1cc2021fd1b903656a89946c1f041cfcc6e90b3c64cc4d4e8406fdff1283824fbf085136e3c74f1a11c98fa1c4f0d2eef4ff370f28fd99900c2eb1ab4a00cb26c606cc263d90442ac64566d56e28c48d88d54182890d8a7cc31346ee14457d9bf593904945f6c2b98e9a09da8b9fe5431bb4280f0956afafc9a68a18e6282d54716f27802000bb3ce9902df771f263b0745c0795d5570ba830b8b61b9d9a0e3ec5fb4ddc886672d2a4bb917e9f7eb8865ffee133fa09997189f423f11df0e962b780f38d7eeaf9c140e1a6afa77bf61155a643392a1e6832c220e21ea4b6f53f524e9e18dcfa10504b3e3efbe3f6108207178750e3ce66edd660e23ad15eb1e0b0d75bbb9a6971d181ce6cbe1e2bff84693ad55864d303890a756e7481f90f01846e692a92a940c3fa54a499be34086a46dd332de054b7234e581c48c1b8c47ed1ef040dce1d8f05ee79c5494b7508df4179c4069979c705b96021825f1e4a9ccd2cbea8e660befaaf595d17dca0051c56ed96259f0c34f0f7edd748e2eebeb78af4c2425cadbc55e774f1a7f5565288c0953bd6f40c57aeafaa0e952ca6948a58abcee25330a69fef2d4e190a29bdba6ae7be26abb2c63f6decb80f357dfb943ed124fd42cc716a1164457ea6af845de0bf7452cfbaeba802045ec40914827d8e5fc621b183e2528dbdaf132a7dfd35948c0ae9f453b17e66141ff047f74b9a83e6101406b9c55594293c4b847e587c51d01308f0251d31f325f350a9367850d6e4633a47017979601e1cce155d9dd358e00a3d134d1a3aab6f8d807ff6cf4461bcd1632ef3ead0964dd39afd9f984c53dc30fd8121e0271f907108c192fb99c33c2c44509272479feae46630eb76dcc63e80aae7e9557892b3fcd2c7bb22c7c238a631a65bde3ceb07f9f011222608bf39a37b0fc310050710bcd549ef767f25152dde712c3d4f82fed65a2098ddbf7277b00bbadc81280f5c49a4d6256509a076c53482648cce25aa2c191c9e98497f253a23ff1579b6c150d0b800bb4048f31673a3f636bc17689bf22c5bbcef2cd4f27779c3d27e9926666c3df354811f6baea1932c73d89d2b755e474c72a561a841028cf4d4e2dcdc8271e28045cf7030a4f6ea382032c7d1312a6f9a4931e1e61637d4227c9d3916b010888d7218978bc251ea1debf96701b274337001105c1605c6c34ad4f3d83328ac4db18ba0d62a73cf8b0b461f153a5bf1e1dc6fdd33efae820d5ada69c194a73bcc809d28f202db46e78fc23aec9f871f068c89485373c2376808ee45082c326f4d87a4c4b6ef0ffba3aa0105c6b03998dd5c207185f48c4e6e63c3be86cbb6d6e28ffcfd1f09fcd18493bf6678de7601be77a5d37390a78bc890eb39cb4b6f0c47ff021d3a308f1bb470161ed540f375655e89e4ba5a5eab57dbd9072c0ca2c7b231ecb5cd0cf07a1231b98de57b7f258215ae7fcd8db04ca4fa9acfa7b49dd2dd1eee953a9f119c847e229e3eecb1d825ee7ef66ada2e6618bd758ecd093f03949ae207dfa8ab7de1dbb7195772a35b6788a9a77dc8cfd252d3c7b40f58601de184fe4e33bd1be23139deddd851fb0b709899c557ce08be9d4afacde5e5f8508acba619df8e6ed138a253c571c0e9d9c71c4b7f99d1ee9a705b606596dde932b31d79b7521ed6ce12a20fca304b8a652014e3a5452d1d70de95d1eba154365fff6fc1011ef7ca8e5fe6a109e20a4173f9918c3a68626416bf9c5b0a94a37908f3ba810c8e4e968f0778fd98258b8b8f346700c89001d726d56fb73dc9d3cbba4d1208c01f73ec2065ce539bd6ff996759d4a35bd51767a9373745fa06387a12ea6fb859cb2c601c2cd8615f08a82aec3addd0110d581a96db0b3cb39808bba18f1ab61568be2960c4641d245dc1568ac6348dcf3843c7b3665556847c8fe0ffaec3002c493d9495c380199b13aa7bf900d11f0305f6b9c6a45b371bf8437edc73aa16d29379c2691dd1109d5255c024e2d8da3932334e85754169ac4927cc8af1f80efaa04ebb7b1efce49fca2c5c64dc3ef9120c6df5a7cd70737c7d223f6977ea127a3e5f31d0445232e310642772ce18f622c4d846b85cce11d211b0ed19cbf2deebb1acc4c9c48672a3792fa35e7dd6d2b5f3b30445a475603dcdda179c093deacd8f71d36a48ba43e08036cc6b0f4aaf6a237e68bed05d94b90b59a8b2e16700d8a01649c83e2762ae132fe435fbada501a19c38fe22a78c68c42e5540092e5b9f68fd0309ccf1aef2d4fdbf1e407a1f13f5468c9c0cfc8c62f0adb18484dbb5d91d150b6ccf3c57d6fe416feddd440503b4b9a1447b938e6990e4d217d498ccb4064c637bcb18595b9ab8246712d2bb9069ea2b02f1b8c43211b637cee2127799e9d51ccc4ccb3c6f87ab50559be364346c49a72c3c598f9c1cd79afa812bde64123248ae2e444223ef29eba3bf96578f57e02fa3d72516fc9b2bf5280debc1b5e0af763f63459d93e061d78aaaf3bf78a0714e0bcfb1a03063a65c9a20ed1daa0f18f89d0494e4c75c7d520d39407608f475ab468f8116110e1f9a77b27145ab71ae06ce7689485a01577a38be07dbcad44fe121705f4921fd49e404bb24e62d6ef068ad91ae16eb5f8f55f282062d50dccea18984554f4141bd295454b298a468e2f92cc82e9d62bce8be68975d74ec198a7a2844ffa4f94de1849a14752911c85412d1d506d6e6ed28525ab641a4996ecaafe26190486581bcb1bcf3cb136060d1cf649c121e3041d84257c90af17cb514276aeb0e39339c746a739bf4a769bc5a7e27165d6f39b142745274e9c672453cddb3b613cf227f66c20316e45ee72beb7e5ac8bd69c19591e9d1a669837533f3852bbd841dec4c8e41cc32fe17acefb26fe57fa91321ad113872406db3eb72697544c7df709b9129944b9d99f6afe904181d5ec61d05e73eef170db7e46d264b1380c4189a0ca5e76a0b5b8712964064fd41bf706d9c834905d23a31ab5a039385d38e370fec63df0b86d876ebe3aaf011d3fdf93d7c663519737d32d71f7b5af4044a91d2c5c7eb0625886edca8a0295f4d2e8ead2b0d290b3b855d3e49880286cf720e5076299a10a7dc43cc6bd236fb47d28e5d249171be047fd000e89d08e065521e65955aacb118e071ca3193352072047c6ad97e92f7cf9d1a00384573de2440e946288cb2e8274539139d594a2116f747ccb03274763151adeeb946fefb4ee0ee85a4099f7152be87640163fcdb9a5769aa0cd19c16d8ea5ab883787ecdcd4531363c7f853b9206eeec6a5dad41afe757bccfc7b3c8a4f94b4218c9091ac1b2114aca5a45ee1d8feb57c66db2d467aed04c9310b5a1720d737ea1cc136bbbf6c8e629fd440f8457ba1ee728e72d8fcfa674b6a502d04b38175386a87cc0ad07ad08254be0108873dac1f80fdb92c69db8f9a80caec42c07145635efdf670dcaa89029a48e81cb3072ddc031307d743127ca6d484ee4bbbb657a00381de992c3d8ce01f68fb6ae1957190717e37b9bea454092e69ea72c8c13f2840d4a41d2b70e039b85f8d9219cefdc7dc90d2a516e8008a27ddb2f06c11614b70371fee3ddc84c9aab34d681f63b34a0dc81e82fad464cf2a0a734504d4f0263cd8c5d4c621363e3426b7af3ec4dc0a04ddc3d98ede9c6deec4d1afcd2a7e7861bcba72019f0b84d97b37154b1c7a7f456a6ac499098771214675670ee34af1171384552842583461ad35c0afcd1421a42059b9ed0786b99288dd516d132e8bcf6793908487ed8f15c8446cc35030749312b14445ed1dc6fc94f4e52eaee65d4c63155761c90d4e81c70d1f92d0339637eb3cf0d15d9c8464df9c87777f38a80aca3ba790f4d08da4390997ed24bbae43ae989d6758ac0cc3234dcac8443e80f0c512899f6ec2ecf425cc29107a3a2f1099feac2204aa9c11317e127d80255943855167bbbb4bbfee78b559d1eeb4611ec6cf7432c2505b396f5cc3788b78cb2003a1f2686834c3f791d6ef37d7a875575e09eb77ae4a0adfdea7a6efbad193079a7f8366b1566be8ab2f1f2aa63b8ba9a4db0b3b1b099a4947562e342d77498f17e4c1b7550c20b47e05cc851e31d5aeb576249787e8ed07f62f4dcef0fe457bb9fd85d6697f98e5ba5d4d9e221b06f6594ef7d83b7b34a3a310151e436f2ab06fe3b47ffa750d0c5e0f456db3de45a064af194eae3e37fc01e4d00da7157a89bac83da0d6547cc569da6f3ce41be8f48c546daf2d6b060ae0e1ac66e9ee2e1eaf767577242fbc7bfd0d4a0fcea6bb5e0f816e84ddda33f7c54f714f0c389877c8f91485e7bed31701a1a1bef244bdd508b48ed7bc3292f0f45948a0edbe8573a9269d1c79f662caf407f02ee57374a76b2e719a43e51f3e409d5c7d944e1e9598b488499c065159bd11f3754acfe44d913b25f40a8f35e1740d6e5badfecaf067c0e7396f19ae0559cf5db3ab5c24082268e2f274b1d514489b4de0aa446d48aed8dc94051e4c520c6cb49b3123a6a6fe47f1d540c0e654b3eb951874b7ad7f70ed85e27140e5900477de94222517f9632127f567e1af1412b6a897f8252ccceeba8736b2b7681a25f953488bdc5622b843f02711c5f5c6861488ea927ac20d6ede2379f97250840262f9f42dd7402bc99e7d61879d8ea2882d60da8c3c38c556c8be30ac86d396b71b16bd07480f60ab462a7a9e6008438bf4d8602e474b6e62698169243159ae0a717f309878119fed2f8db42f4d345fa1d861e12585ee2f731083db9f378e2ed0e5fa84a42981dc87c5761d4919d7fc43c667974700a2b82a5306dddf637e207c5b2c539de8c9f7af4b34ecfc1bdd1b697d24e85d3161951d728f773b1c84355c7811013fbcbec1f9329b6c72797b751e0c27026d9e434e51733eb0593231d259a4ab6aa41db3b64f9c91b6ef40a8d76c7ba514d5f76fac515962098494dd56d43a0af0d9f646650b4adac58f84577f68aaa95cb7fa88086dd5c0d8332914540b022ae16fb55c4bd65b10abf012d9dd9e362a2f33fe071af582c27cf6ac35bc9bb4ce5cfd3c9543560635857fd8e9ab02089b535fb9a2e2223131755e4aa139cd964a6bdd430d8ff1bb2ca504fcda20d47bbfe1c710204bc0d8c36094a55e4194f41dce95652f26b25fa25fe5c03e0b68158a39d20a04f8c0bf8497d4ab20157a7536f56e07620fdfaacd310a6b4a8e4fb3276eaf487a43e463bdd2dcf8e04838d0374ec52d81933b477a083e26ce37349090be0a3a862193744955857d0bdab339d87b185b9af67742cbc313828b1e8831f7f30522f668a3bb56c3cc45f5e7d48885e56a13b14bebbd82e1fa500aea45aa3584e2c740821ba4e9c45c655f9c5e6c71ae910f725efd9d7166306e1fc103767696c10cf8bb78ef69cbd294c45d87b03457e66716208ca251241e4277dff8c17f6af7c2ee19eda81b4e9bfc21ec7b68a2d1dcdba5a0e69e6be76ee51e5449c39e083666111640781a348d4e512104e488a3a9e85e1f58fe25e65eff4e42545f71d69c92d2b71ea3948f4af7e5bd5a1f3cd87f0bb474896b623f48b6328e2430df70a4eed5d6d36d0a922f8400d5ca70cf7edbf46802a05121b5ebb4f80ea9056f4bbd6cfe621839eafc9773ae3b66899edb16b7ed7ff3063bcceb868bcb4643afdf1e880de5be407f84b779cc85a3237fdc48819a20aa9b4cb6c8c9b75667bc0584f134beaef3e96a9403040132e505aca4a04b7dc294fb31aff3e0a23eaca698f111022ef05257776d52ff949730e4bd8fa5807d1e976468380bf090a52200cb28c821698ecb99e5badd6648c4887eaadbfa42bd927c1d014fb4ad0b5b2a6ce423a7253f9b5664cdb4e0e5108f51cb5544d75be698ce676313193113f22af8b3fdf9f7c689f4ad492ad508518c345709834e3def26fad6ad474cdceb194360ba7a87a6595d80a7f09d2e75dfdb2f9ad89569462b3e8162912d3aaf8ef65cb641b6efec746405420d3228d2d7d090701b55e76c87eebc70579a83e429524be664c10411d4e76497d13afda0a2299ba17e6da685aeeb1607a0bc6fd6820d663635e58d2789ada460562e1a314f03bc4d7e842de1c1518cdc73f70115e669988cb5e0e55b9449ebeb9afbf762cc82e4ac84fe6272564e9eb62f1a1eff3989200b4ed2eae16853e14d7cac2cb9e8af564e705c899a499b452ebfc419980100c708bd00cd0f633c773abeabf35a5d70186c63c7e43b9a4cdbcba1be99f047fa2e53e7194af3247bd2f9f0556a06346f296717812f635203e24408a4525cfaacbfadf3d30f38384d95e301b287f62f0a593210f673f78df0d44a9e6d09e3791c4e42dcc562aeaca2aa77fb0a491aa87f47f947aa83be3a46cf7d09ad14f6c8b50cecb5a4f03d027f10e1e1c9356133e963d65777954e26dc3d58be0652a42a6b8381c01ce55f7435e6957fe9b1951e2c01539292497f59fb074bbcc98e82375e4d40ce89ae9a0dd12f4799e343f73444c8ccb0680706c95628a086bcf01aea3265f17ade8a07c1905040316753b2661465ca91485d2d14a8480fd2add5b7d0be99f5d3105d8473f432b87543790083a7da9b6d5d084938c926d61703c722f3eeb6a279f148e762ed9c88c3c18d382515b0b5a63fa01c2d607eb06aafd35c8aef247bab1a6082bfe329ef8a94b636cd8660499fec8e09cf14250c964f80d497182a3e1989f6d5b78389e96ea85d7b67842680ebfde46d978dd8ba33fe97652396c14b532c9c387fb3630fc5e5678b5ed7c7bfed5c237170fea0f758670280d371d67b47ff6c50f1289dc736f801c4b8819531600c41726e0a40810db7e86ee49b3d6c4daf2a063ee207934cad84db0e010a78152feb8f1c9e9eb48ced9c4323aa960a32eb01b5b1c4db2b7d5abbacba7f46241a3023c08bd70bf283b7e3027ed6c2d3e06388ce14992eedd21cc5943a5c795c890b677b71597deeee39957e8362b47e8c74e58039b4e0e175a54a853bbd049ac964ebc6c458e4c5dfd65c68d36a0987d913d406d59a6db74d437fd5290a6c7acb8382b835a730684a58bd3c4809b6ec21de46ac5da55ee4612c16364fd89a85f8a06aea34eca714489d44eeda6239b6b8d8c85900d2575c9140503ef21f897eaf5e80e3ee40ddce6f1d1f35934dc2b542cc28253e6dc9d971b6460ce85b8cea1a833baa3ce78c6f78ce290f88d7d37a053e1d51419a3ea3b1687cd818de85e2f3ed21478d687f609009061ce21b768cff47ed9647c60ef12cfd28b82e7f1aaefeeb29e126845d2369e4f01a6a21be63f7d3e07d18096be3e26ba8a06defdc28ce90b0576f57984d6db477d3bec4d697eff34e9fb36a378a0d9ab2796eb4a036fb35624112388ffd6252adf53942d3bba3ed321d65d3d8205fd45263102fede7b00950516228a8b5318ee29c51c2fbe2d624016c296d3cb42adf941ef555ac38e8d6feaa55def4b89b7d1b10e303298e24743275c58fd6c7b472e5d6b74787cd826f18125f8bfe5268872732cf77f7e99862d7d4564805fd28235890ae2f70d4ce1d3d88ba74e03c717de6f513f5c7e2c3fd41c76ae63a1091924cb17727c194a30fdf5056c9f3ac939129c3770400479b158d7403721c7a12ee81ca453affe24fc1b42fe3e5de0b6240d0eadb2d04ad34ab86c33ba8b6e1b1f9125ae8c1456ba0950b716c12a33900c8fbcfffc4eec6b4ca0c4a2fdc33e0ca0deeff01cb5e7f5291eb6185aee662027e4ad95ef3f2b329aaa3719d6eff1b01c6294c5721d57ae41fc0f604bd5a98b8ebaa4b7c751600aeaf097146938e8b901f6bbf88af531c7db6da7e7c9d26f95b53c57006a53d940c3e94a8f9638ace9ba7769569add350952cf6a3c8974a47104439be8a9cd7789a456aad434a5ba4aad4667093b914c954f0b5260222c7d1e48b7d4ad7ea09016666c11499e4083dcb31e16fd98af93f7987e7735119e73c0082d88c63ed0613f3baa6efca9cc1369d6a8e262c30b580aff74296d5d386697c8d1398b1f3b8d1eb025cb4cacefa83b7cb9cfc5d2f3a9bead719d03c4742930a773d0556e9533e11dc6688cea408114ecad5cbc87430ae4913bdd0680399c643a54d5e117d796bc5b860c33a6d558ffae0ff7a98f87d04f3544d6b472bd33bd10a0ae5800f24cc14e73573f2163ef753d6c3e9f361cb02e3153f0d652eada6ad61e776166a7dd1d43bce16179efb3a29ccfd8f1e842818c1788915aaeae0635c8dec3aecbb0bdec7d9ba08045ca0f3b91224093ab06dd6390d42f2213079760afd19ad1c18e4101e432e5d19def57c791865dcb02e6050671ac11bdbd4c52cdc7d4e0f5d4f87ff4e7a734cb3ed0f0fbf4dec2d69f553a2316f75c763327695ee1c87d8ef13900be669dcb36bc400fbb57fcad39f5f3152b0e8cf519c7f63d3694e7050c6b8b564269aa42964d89c4a71dd3b9412c5a344846bebc1dedbe7e17801c8d2f2129c9b4185b26b120b579fd0612051adcc8937fd016f1dc6c9d89a483bf045436f32300f12ef53e981bb07c50453cbc1f4352c9ebe1a7f05a555614adc6d47d85e51df5acebeb66c4d6b26f8d01f1bde67486592d8eb646ac81d67f6cc2fcbacbd2034e3090ca0709f0defba2d8e94c81c99362ebe0aaaaf4d7cbca108cfd75d7029a113095c3a17a05490ab5cb0dadec734e2ffacc5fbb743b98a704060b628458fe930a6073b0f7a9b056312ccc3d6c919571e596c6a7df8c4b4fee8dd6cf4e40d5d48ef9e100e6f5a6f8b2280e5f7a4d48f6ac7260567183248d027a672db86cb695a9b92c5a0b6a9482c4a9961456c4b7de6ddbf5cbb897bf9411739edc4f5ec8a1faa424bd09310ef27e86a1bc3642efe1f5a121be175d6b68d4c2e1c56a51a63972543aa32aa967715b26e39b72b8d9b4f60a91ceaa3da5fdae47b8dbf6e56a6eda40e1943ae5e8d71346f278b7a5e5dcdeb7220ca27388fa608ebf5644ad1bdc5d445e1ba1d32d83902837c6e900fbe932bf2ba71b84753f5149b03b735c1a8cc37c9b79c7f4881d28c319e25edea46f2ac6986ae907a7e595d4fe151609e19069211c9c0a88ae4c65b32f71b183c391f83f781d869568b67774927c72de71c98157cbdf2d3b56de569418d23b0004d8f09ace0b7684d6f9ad4433cc7ca471a8bdbd4b4b396fabd9db448e983e8a699949e10e6f18118c5f04fc90b150309dfe40fbb7cfae057e99a9d6e508c9449c59c5e6d133620934577a470e006bf7454b79a11d6fe232ab7dbc83296d7d31414a85ef055fd79f665dfd9001f68acf97920d0c7ec01f12ad24af68ba7988f4305b82925e68442dbb69ac7e07a5c295121537ad12ce64949ca350873a0ddae726610f46a6ccaaee0d89514c3c7d964d642359323bafa732fd39861d0eb1792cb5d29e9e67379ab2631571661028a6b32ab7b7d2fb3d5162a5061eede9ad2ab2dc8e75fd7d3cff6cb209f86ee322af01c03c19d03647cf1718e0235d0c08d1f74437b0147672b4feeef311e62b36896284066c4913c9ed12b956bd0e3b486025c292f26d6f706d211e64f3648c91ea63cff91046ed3a7257dd3d2c6873fb6614dda46ca626c88faa5ea793a7ce0712bd77a7445bd51c6dbcbe3b736bcd969d4bcad019007cf738549e1c6f90c535800790e11eee6215bf8052a61fa4db261f3b36bb0f6f44ff84a683eefdb679bbc6af3c4ff74d491b9b814c8e7f37690fdbf01fbadd989e6019ad978e5121e26b1d4bdc4c1f5faf1c533656b9c17ac5c31f5dfed3785a71b14c2f29245951b253afa2cdb6866f51245ad6fe690393515f129558b049272cacd52f412ea20600a51100e6d528fd7d37f683377a2e69dd36ec3ebd87ffd278bb948075eff51477404104643c1736a28839f8369b185349d5a8e10d9f9688c74ed10848442f5155d128f36b8b1e5088dd7c74fd63ec6e66d2de68956234e899b1136d1d9ddabb35a70690b71fe5d362e89f09f8c0e5f1337ea83369888b726806add4c2bd94e81b7baf9f4dc348d70db03998bc14b59daa253693293a11d1fec6b242000da70dfaec80aafa0154ce2ea8d922bfd94cdd67796c5a24bc7ac91f11e00f639ef1d034a0409e285823e7893bf9ba5f9e14adcb84611c7a08d9aec66ecf48d15cf65f008f32c0c3b0cb9e40db87cba1517256cc1d2
end A340230.SmallSquarefreeMasks
namespace A340230.SmallSquarefreeMasks.PeriodicBits
def repeatBits (d k : ℕ) : ℕ := (2 ^ (d * k) - 1) / (2 ^ d - 1)
private def bitSum (d k : ℕ) : ℕ := ∑ i ∈ Finset.range k, 2 ^ (d * i)
private theorem bitSum_succ (d k : ℕ) :
    bitSum d (k + 1) = bitSum d k + 2 ^ (d * k) := by
  simp [bitSum, Finset.sum_range_succ]
private theorem bitSum_lt {d : ℕ} (hd : 0 < d) (k : ℕ) :
    bitSum d k < 2 ^ (d * k) := by
  induction k with
  | zero => simp [bitSum]
  | succ k ih =>
    have hexp : d * k + 1 ≤ d * (k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [bitSum_succ]
    calc
      bitSum d k + 2 ^ (d * k) < 2 ^ (d * k) + 2 ^ (d * k) := by omega
      _ = 2 ^ (d * k + 1) := by rw [pow_succ, Nat.mul_two]
      _ ≤ 2 ^ (d * (k + 1)) := Nat.pow_le_pow_right (by decide) hexp
theorem repeatBits_eq_sum {d : ℕ} (hd : 0 < d) (k : ℕ) :
    repeatBits d k = ∑ i ∈ Finset.range k, 2 ^ (d * i) := by
  have hpow : 2 ≤ 2 ^ d := by
    have h := Nat.one_lt_two_pow (Nat.ne_of_gt hd)
    omega
  simpa only [repeatBits, ← pow_mul] using (Nat.geomSum_eq (m := 2 ^ d) hpow k).symm
private theorem bitSum_testBit {d : ℕ} (hd : 0 < d) (k n : ℕ) :
    (bitSum d k).testBit n = true ↔ ∃ j < k, d * j = n := by
  induction k with
  | zero => simp [bitSum]
  | succ k ih =>
    rw [bitSum_succ, ← Nat.or_two_pow_eq_add_of_lt (bitSum_lt hd k), Nat.testBit_or]
    simp only [Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨j, hj, he⟩ | he)
      · exact ⟨j, Nat.lt_succ_of_lt hj, he⟩
      · exact ⟨k, Nat.lt_succ_self k, he⟩
    · rintro ⟨j, hj, he⟩
      by_cases h : j < k
      · exact Or.inl ⟨j, h, he⟩
      · have heq : j = k := by omega
        exact Or.inr (heq ▸ he)
theorem testBit_repeatBits {d : ℕ} (hd : 0 < d) (k n : ℕ) :
    (repeatBits d k).testBit n = true ↔ n < k * d ∧ d ∣ n := by
  rw [repeatBits_eq_sum hd]
  change (bitSum d k).testBit n = true ↔ _
  rw [bitSum_testBit hd]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hj hd, ⟨j, rfl⟩⟩
  · rintro ⟨hn, ⟨j, rfl⟩⟩
    refine ⟨j, (Nat.mul_lt_mul_left hd).mp ?_, rfl⟩
    simpa [Nat.mul_comm] using hn
end A340230.SmallSquarefreeMasks.PeriodicBits
namespace A340230.SmallSquarefreeMasks
private theorem primorial_step (n : ℕ) :
    primorial (n+1) = primorial n * (if (n+1).Prime then n+1 else 1) := by
  classical
  unfold primorial
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [*, mul_comm]
def intervalProduct : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, a, flags =>
    (if flags.testBit 0 then 1 else a+1) * intervalProduct k (a+1) (flags >>> 1)
theorem intervalProduct_correct (n a flags : ℕ)
    (h : ∀ j < n, flags.testBit j = false ↔ (a + (j + 1)).Prime) :
    primorial (a+n) = primorial a * intervalProduct n a flags := by
  induction n generalizing a flags with
  | zero => simp [intervalProduct]
  | succ k ih =>
    have hs (j : ℕ) (hj : j < k) :
        (flags >>> 1).testBit j = false ↔ (a+1+(j+1)).Prime := by
      rw [Nat.testBit_shiftRight]
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using h (1+j) (by omega)
    have h0 := h 0 (by omega)
    simp only [Nat.zero_add] at h0
    rw [show a+(k+1)=a+1+k by omega, ih (a+1) (flags >>> 1) hs, primorial_step a, intervalProduct]
    cases hb : flags.testBit 0 <;> simp_all [mul_assoc]
end A340230.SmallSquarefreeMasks
namespace A340230.SmallSquarefreeMasks
def multiples (d : ℕ) : ℕ :=
  A340230.SmallSquarefreeMasks.PeriodicBits.repeatBits d (65521 / d + 1) <<< (2*d)
private theorem multiples_spec {d n : ℕ} (hd : 0 < d) (hn : n ≤ 65521) :
    (multiples d).testBit n = true ↔ 2*d ≤ n ∧ d ∣ n := by
  rw [multiples, Nat.testBit_shiftLeft]
  by_cases hdn : 2*d ≤ n
  · simp only [hdn, decide_true, Bool.true_and, true_and]
    rw [A340230.SmallSquarefreeMasks.PeriodicBits.testBit_repeatBits hd]
    have lower : 65521 < (65521 / d + 1)*d := by simpa only [Nat.mul_comm d] using Nat.lt_mul_div_succ 65521 hd
    have hdiv : d ∣ 2*d := by simp
    simpa only [show n-2*d < (65521/d+1)*d by omega, true_and] using
      (Nat.dvd_sub_iff_left hdn hdiv)
  · simp [hdn]
def qualified (d : ℕ) : Bool := (2 ≤ d) && (d == 2 || d % 2 != 0) &&
    (d == 3 || d % 3 != 0) && (d == 5 || d % 5 != 0) && (d == 7 || d % 7 != 0)
private theorem qualified_two_le {d : ℕ} (h : qualified d = true) : 2 ≤ d := by
  simp only [qualified, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1
private theorem qualified_prime {d : ℕ} (hd : d.Prime) : qualified d = true := by
  have keep (q : ℕ) (hq : 2 ≤ q) : (d == q || d % q != 0) = true := by
    by_cases h : d % q = 0
    · rcases (Nat.dvd_prime hd).mp (Nat.dvd_of_mod_eq_zero h) with hq' | rfl
      · omega
      · simp
    · simp [h]
  simp only [qualified, hd.two_le, decide_true, keep 2 (by decide), keep 3 (by decide),
    keep 5 (by decide), keep 7 (by decide), Bool.and_self]
def flags : ℕ → ℕ
  | 0 => 3
  | k+1 => if qualified (k+1) then flags k ||| multiples (k+1) else flags k
private theorem flags_spec {n : ℕ} (hn : n ≤ 65521) (k : ℕ) :
    (flags k).testBit n = true ↔ n < 2 ∨
        ∃ d : ℕ, qualified d = true ∧ d ≤ k ∧ 2*d ≤ n ∧ d ∣ n := by
  induction k with
  | zero =>
    have tiny : (3:ℕ).testBit n = true ↔ n < 2 := by
      change ((2:ℕ)^2-1).testBit n = true ↔ _
      rw [Nat.testBit_two_pow_sub_one]
      simp
    simpa [flags,qualified] using tiny
  | succ k ih =>
    rw [flags]
    by_cases p : qualified (k+1) = true
    · simp only [p, if_true, Nat.testBit_or, Bool.or_eq_true, ih, multiples_spec (by have := qualified_two_le p; omega : 0 < k+1) hn]
      constructor
      · rintro ((h|⟨d,hd,hdk,hs,hv⟩)|⟨hs,hv⟩)
        · exact Or.inl h
        · exact Or.inr ⟨d,hd,by omega,hs,hv⟩
        · exact Or.inr ⟨k+1,p,by omega,hs,hv⟩
      · rintro (h|⟨d,hd,hdk,hs,hv⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_or_eq_of_le hdk with h|rfl
          · exact Or.inl (Or.inr ⟨d,hd,by omega,hs,hv⟩)
          · exact Or.inr ⟨hs,hv⟩
    · rw [if_neg p, ih]
      constructor
      · rintro (h|⟨d,hd,hdk,hs,hv⟩)
        · exact Or.inl h
        · exact Or.inr ⟨d,hd,by omega,hs,hv⟩
      · rintro (h|⟨d,hd,hdk,hs,hv⟩)
        · exact Or.inl h
        · have hne : d ≠ k+1 := by rintro rfl; exact p hd
          exact Or.inr ⟨d,hd,by omega,hs,hv⟩
theorem flags_prime {n : ℕ} (hn : n ≤ 65521) :
    (flags 255).testBit n = false ↔ n.Prime := by
  rw [Bool.eq_false_iff]
  change (¬ (flags 255).testBit n = true) ↔ _
  rw [flags_spec hn]
  constructor
  · intro h
    by_contra nh
    have hn2 : 2 ≤ n := by by_contra! small; exact h (Or.inl small)
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hd := hp.two_le
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) nh
    have bound : n.minFac ≤ 255 := by
      by_contra! hx
      have := Nat.pow_le_pow_left (by omega : 256 ≤ n.minFac) 2
      omega
    exact h (Or.inr ⟨n.minFac,qualified_prime hp,bound,(Nat.mul_le_mul_right _ hd).trans
      (by simpa [pow_two] using hsq),Nat.minFac_dvd _⟩)
  · rintro hp (h|⟨d,hd,_,hs,hv⟩)
    · have := hp.two_le; omega
    · exact (Nat.prime_def_lt'.mp hp).2 d (qualified_two_le hd) (by have := qualified_two_le hd; omega) hv
end A340230.SmallSquarefreeMasks
namespace A340230.SmallSquarefreeMasks
def balancedProduct : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, n, bits => intervalProduct n a bits
  | h+1, a, n, bits =>
    let k := n / 2
    balancedProduct h a k (bits % 2^k) *
      balancedProduct h (a+k) (n-k) (bits >>> k)
theorem balancedProduct_correct (h a n bits : ℕ)
    (good : ∀ j < n, bits.testBit j = false ↔ (a+(j+1)).Prime) :
    primorial (a+n) = primorial a * balancedProduct h a n bits := by
  induction h generalizing a n bits with
  | zero => exact intervalProduct_correct n a bits good
  | succ h ih =>
    let k := n / 2
    have hk : k ≤ n := Nat.div_le_self _ _
    have left (j : ℕ) (hj : j < k) :
        (bits % 2^k).testBit j = false ↔ (a+(j+1)).Prime := by
      simpa only [Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and] using good j (by omega)
    have right (j : ℕ) (hj : j < n-k) :
        (bits >>> k).testBit j = false ↔ (a+k+(j+1)).Prime := by
      rw [Nat.testBit_shiftRight]
      simpa only [Nat.add_assoc] using good (k+j) (by omega)
    rw [show a+n = a+k+(n-k) by omega, ih (a+k) (n-k) _ right, ih a k _ left]
    exact Nat.mul_assoc _ _ _
def piece (bits depth start len : ℕ) : ℕ :=
  balancedProduct depth start len ((bits >>> (start+1)) % 2^len)
theorem primorial_piece (bits depth start len : ℕ)
    (hb : ∀ n ≤ 65521, bits.testBit n = false ↔ n.Prime)
    (hr : start+len ≤ 65521) :
    primorial (start+len) = primorial start * piece bits depth start len := by
  apply balancedProduct_correct
  intro j hj
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp only [hj, decide_true, Bool.true_and]
  have := hb (start+1+j) (by omega)
  simpa only [Nat.add_assoc, Nat.add_comm 1 j] using this
end A340230.SmallSquarefreeMasks
namespace A340230.SmallSquarefreeMasks
private def window (a len : ℕ) := piece (flags 255) 9 a len
private theorem window_correct (a len : ℕ) (hr : a + len ≤ 65521) :
    primorial (a + len) = primorial a * window a len :=
  primorial_piece _ _ _ _ (fun _ hn => flags_prime hn) hr
private theorem advance (a len x y : ℕ) (hr : a + len ≤ 65521)
    (prior : primorial a = x) (step : x * window a len = y) :
    primorial (a + len) = y := by
  rw [window_correct a len hr, prior, step]
private theorem tier0 : primorial 53 = value 0 :=
  advance 0 53 1 (value 0) (by decide) primorial_zero (by decide +kernel)
private theorem tier1 : primorial 251 = value 1 :=
  advance 53 198 (value 0) (value 1) (by decide) tier0 (by decide +kernel)
private theorem tier2 : primorial 997 = value 2 :=
  advance 251 746 (value 1) (value 2) (by decide) tier1 (by decide +kernel)
private theorem tier3 : primorial 4093 = value 3 :=
  advance 997 3096 (value 2) (value 3) (by decide) tier2 (by decide +kernel)
private theorem tier4 : primorial 16381 = value 4 :=
  advance 4093 12288 (value 3) (value 4) (by decide) tier3 (by decide +kernel)
private theorem tier5 : primorial 65521 = value 5 :=
  advance 16381 49140 (value 4) (value 5) (by decide) tier4 (by decide +kernel)
theorem value_eq_primorial (i : Fin 6) : value i = primorial (cut i) := by
  fin_cases i
  · exact tier0.symm
  · exact tier1.symm
  · exact tier2.symm
  · exact tier3.symm
  · exact tier4.symm
  · exact tier5.symm
theorem value_squarefree (i : Fin 6) : Squarefree (value i) := by
  rw [value_eq_primorial]
  exact squarefree_primorial _
theorem prime_dvd (i : Fin 6) {p : ℕ} (hp : p.Prime) (h : p ≤ cut i) :
    p ∣ value i := by
  rw [value_eq_primorial]
  exact hp.dvd_primorial_iff.mpr h
end A340230.SmallSquarefreeMasks
end
section
namespace A340230.SquarefulExceptions
private def witnesses : List (ℕ × ℕ × ℕ × ℕ) := [
  (166746132844, 6, 4, 16), (170987977924, 6, 0, 268),
  (96821685724, 6, 0, 76), (137320744324, 6, 0, 76),
  (162304981924, 6, 5, 81), (143923896124, 6, 4, 64),
  (207599207524, 6, 0, 236), (98058948124, 6, 1, 625),
  (94718041324, 6, 4, 16), (202166259124, 6, 1, 17125),
  (135024109324, 6, 4, 16), (91046716924, 6, 4, 512),
  (99515376724, 6, 0, 14044), (201461821324, 6, 4, 16),
  (163100813324, 6, 4, 16), (99924284524, 6, 4, 16),
  (115744953724, 6, 0, 4916), (142986267124, 6, 1, 1625),
  (156605990524, 6, 2, 10602), (124554938524, 6, 5, 124554938529),
  (95207182324, 6, 2, 673542), (193804836219, 6, 0, 81),
  (140254818219, 6, 5, 16), (197555538759, 6, 1, 40),
  (204110183650, 12, 0, 1850), (62316197050, 12, 6, 64),
  (85148666950, 12, 1, 85148666951), (83563051450, 12, 6, 64),
  (188566884724, 6, 0, 1348), (171733314747, 6, 5, 64),
  (36583258630, 12, 0, 2890), (89251809250, 12, 0, 250),
  (99503447350, 12, 0, 2050), (197273879644, 12, 0, 306532),
  (206930977324, 6, 4, 16), (190029325450, 12, 6, 16),
  (201505107370, 12, 6, 16), (138793512580, 12, 2, 138793512582),
  (111222752020, 12, 3, 111222752023), (131206950520, 12, 0, 40),
  (172075334920, 12, 0, 40), (140254818220, 12, 4, 16),
  (126890919150, 12, 2, 16), (73248773319, 6, 1, 40),
  (99941522, 6, 4, 99941526), (1832424722, 6, 2, 640484),
  (2938224482, 6, 3, 35400295), (4237705922, 6, 1, 6171),
  (9228154658, 6, 5, 2401), (27527495522, 6, 1, 1539483),
  (32218895858, 6, 1, 252339), (59153552882, 6, 1, 1809),
  (64175830322, 6, 0, 146882), (72375666722, 6, 5, 8281),
  (167482726322, 6, 6, 167482726328), (193590064322, 6, 0, 354482),
  (182924541339, 6, 0, 123), (126814717023, 6, 2, 88126975),
  (174894357471, 6, 1, 10144), (165370584219, 6, 1, 860),
  (114832113819, 6, 0, 237), (124683605469, 6, 1, 1370),
  (124683605470, 12, 0, 1370), (213057829671, 6, 0, 123),
  (115348492869, 6, 1, 130), (115348492870, 12, 0, 130),
  (100072142619, 6, 1, 86980), (116833393671, 6, 1, 776),
  (204110183649, 6, 1, 1850), (85148666949, 6, 0, 573),
  (83563051449, 6, 1, 1150), (154227533223, 6, 1, 632),
  (115752327321, 6, 0, 16257), (115752327322, 12, 3, 115752327325),
  (100893821673, 6, 0, 46239), (208217540721, 6, 1, 25978),
  (151077000369, 6, 0, 489), (70274865369, 6, 1, 170),
  (70274865370, 12, 0, 170), (208837990929, 6, 1, 1030),
  (197273879643, 6, 0, 237), (185782352673, 6, 5, 185782352678),
  (131440234647, 6, 1, 56872), (128043923547, 6, 3, 6252450),
  (139513532889, 6, 1, 260830), (139513532890, 12, 0, 260830),
  (117209468084, 6, 0, 116)]
def knownBad (m K : ℕ) : Bool := witnesses.any (fun w => w.1 == m && w.2.1 == K)
private def valid (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let j := w.2.2.1
  let d := w.2.2.2
  let n := w.1+j
  let u := n/d
  let t := smallTau d
  let target := 2^j*w.2.1
  decide (j<7 ∧ d≠0 ∧ d*u=n ∧ d.gcd u=1 ∧
    ((u=1 ∧ t≠target) ∨ (1<u ∧ (target%t≠0 ∨ target<2*t))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : witnesses.all valid = true := by decide +kernel
private theorem two_le_tau {u : ℕ} (h : 1<u) : 2 ≤ u.divisors.card := by
  have subs : ({1,u} : Finset ℕ) ⊆ u.divisors := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz|hz <;> rw [hz] <;> apply Nat.mem_divisors.mpr
    · exact ⟨one_dvd _,by omega⟩
    · exact ⟨dvd_rfl,by omega⟩
  have c := Finset.card_le_card subs
  simpa [ne_of_lt h] using c
theorem knownBad_sound (m K : ℕ) (hk : knownBad m K = true) :
    ¬ (∀ i : ℕ, i<7 → (m+i).divisors.card=2^i*K) := by
  intro run
  obtain ⟨⟨a,k,j,d⟩,mem,h⟩ := List.any_eq_true.mp hk
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨rfl,rfl⟩ := h
  let u := (a+j)/d
  have hv := List.all_eq_true.mp checked (a,k,j,d) mem
  change decide (j<7 ∧ d≠0 ∧ d*u=a+j ∧ d.gcd u=1 ∧
    ((u=1 ∧ smallTau d≠2^j*k) ∨ (1<u ∧ (2^j*k%smallTau d≠0 ∨ 2^j*k<2*smallTau d)))) = true at hv
  obtain ⟨hj,hd,hm,co,bad⟩ := of_decide_eq_true hv
  have cop : d.Coprime u := co
  rw [smallTau_eq hd] at bad
  have val : d.divisors.card*u.divisors.card=2^j*k :=
    (cop.card_divisors_mul.symm.trans (congrArg (fun x : ℕ => x.divisors.card) hm)).trans (run j hj)
  rcases bad with ⟨hu,wrong⟩|⟨hu,rem|below⟩
  · exact wrong (by simpa [hu] using val)
  · exact rem (Nat.mod_eq_zero_of_dvd ⟨_,val.symm⟩)
  · have greater := Nat.mul_le_mul_left d.divisors.card (two_le_tau hu)
    rw [val] at greater
    omega
end A340230.SquarefulExceptions
end
section
namespace A340230.ReducedCheck
open ExactEnumeration
def rows : List (ℕ×ℕ) := [0,1,2,3,4,5].map fun i : Fin 6 => (SmallSquarefreeMasks.cut i, SmallSquarefreeMasks.value i)
private def Valid (z : ℕ×ℕ) := Squarefree z.2 ∧ ∀ p, Nat.Prime p → p≤z.1 → p∣z.2
private theorem rows_valid (z : ℕ×ℕ) (h : z∈rows) : Valid z := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨SmallSquarefreeMasks.value_squarefree i, fun _ hp h => SmallSquarefreeMasks.prime_dvd i hp h⟩
def testMask (n weight : ℕ) : List (ℕ×ℕ) → Bool
  | [] => false
  | (c,p)::rest => if n < (c+1)^2 * weight then
      let a := p%n
      a % (n.gcd ((a*a)%n)) == 0
    else testMask n weight rest
private theorem testMask_false {n : ℕ} (hn : n≠0)
    (hr : ∀ p : ℕ, p.Prime → p∣n → 11≤p) (h3 : 3∣n.divisors.card)
    (xs : List (ℕ×ℕ)) (hv : ∀ z∈xs, Valid z) :
    testMask n (11^(needed n.divisors.card-2)) xs=false := by
  induction xs with
  | nil => rfl
  | cons z tail ih =>
    obtain ⟨c,p⟩ := z
    simp only [testMask]
    split
    · rename_i hsmall
      have hrow := hv (c,p) (by simp)
      by_contra! h
      have hd : n.gcd (((p%n)*(p%n))%n)∣p%n := Nat.dvd_of_mod_eq_zero (by simpa using h)
      exact RoughSquareBound.mask_excludes_three hn (by decide : 0<11) hr hrow.1 hrow.2 hsmall hd h3
    · exact ih fun r rh => hv r (by simp [rh])
def term (n t : ℕ) : Bool := match StripCounts.strip n t with
  | none => true
  | some (u,v) => if v==1 then u != 1 else
      decide (u<11^needed v) || ((v%3 == 0) && testMask u (11^(needed v-2)) rows)
theorem term_false {n t : ℕ} (hn : n≠0) (ht : n.divisors.card=t) : term n t=false := by
  obtain ⟨u,v,hs,hu,hv,rough⟩ := StripCounts.strip_sound hn ht
  simp only [term,hs]
  by_cases one : v=1
  · have h1 := (Nat.divisors_card_eq_one_iff u).mp (hv.trans one)
    simp [one,h1]
  · have c := divisorChain_of_pos u 11 (by omega) rough
    have low := c.rough_power (by decide : 0<11) (needed_bound _)
    rw [hv] at low
    simp only [one,beq_iff_eq,if_false,not_lt_of_ge low,decide_false,Bool.false_or]
    by_cases div : 3∣u.divisors.card
    · rw [←hv,testMask_false (by omega) rough div rows rows_valid,Bool.and_false]
    · have hmod : v%3≠0 := by simpa [Nat.dvd_iff_mod_eq_zero,hv] using div
      simp [hmod]
def runOffsets (m K : ℕ) (is : List ℕ) : Bool := is.any fun i => term (m+i) (2^i*K)
private theorem offsets_false {m K : ℕ} (hm : 0 < m) (h : ∀ i<7, (m+i).divisors.card=2^i*K)
    (is : List ℕ) (hi : ∀ i∈is, i<7) : runOffsets m K is=false := by
  simp only [runOffsets,List.any_eq_false]
  intro i hmem yes
  simp [term_false (by omega : m+i≠0) (h i (hi i hmem))] at yes
private theorem except_false {m K : ℕ} (h : ∀ i<7, (m+i).divisors.card=2^i*K) :
    SquarefulExceptions.knownBad m K=false := by
  by_contra! hn
  exact SquarefulExceptions.knownBad_sound m K (by simpa using hn) h
def alone (m K skip : ℕ) : Bool := runOffsets m K ([6,5,4,3,2,1,0].filter (·!=skip)) ||
  SquarefulExceptions.knownBad m K
def paired (l K : ℕ) : Bool := runOffsets l K [5,4,3,2,1] ||
  ((term l K || SquarefulExceptions.knownBad l K) &&
    (term (l+7) (128*K) || SquarefulExceptions.knownBad (l+1) (2*K)))
theorem alone_false {m K : ℕ} (hm : 0 < m) (h : ∀ i<7, (m+i).divisors.card=2^i*K) (skip : ℕ) : alone m K skip=false := by
  have hi (i : ℕ) (hh : i∈[6,5,4,3,2,1,0].filter (·!=skip)) : i<7 := by
    have h1 := (List.mem_filter.mp hh).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h1
    omega
  simp [alone,offsets_false hm h _ hi,except_false h]
theorem paired_left_false {l K : ℕ} (hl : 0<l) (h : ∀ i<7, (l+i).divisors.card=2^i*K) : paired l K=false := by
  have hi (i : ℕ) (hh : i∈[5,4,3,2,1]) : i<7 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hh; omega
  have start : l.divisors.card=K := by simpa using h 0 (by decide)
  simp [paired,offsets_false hl h _ hi,term_false (by omega : l≠0) start,except_false h]
theorem paired_right_false {l K : ℕ} (h : ∀ i<7, (l+1+i).divisors.card=2^i*(2*K)) : paired l K=false := by
  have common : runOffsets l K [5,4,3,2,1]=false := by
    simp only [runOffsets,List.any_eq_false]
    intro i hi yes
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    have hi1 : 1 ≤ i := by omega
    have eq := h (i-1) (by omega)
    have power : 2^(i-1)*(2*K)=2^i*K := by rw [←Nat.mul_assoc,←Nat.pow_succ,show (i-1).succ=i by omega]
    rw [show l+1+(i-1)=l+i by omega,power] at eq
    simp [term_false (by omega : l+i≠0) eq] at yes
  have last : (l+7).divisors.card=128*K := by simpa [Nat.add_assoc,←Nat.mul_assoc] using h 6 (by decide)
  simp [paired,common,term_false (by omega : l+7≠0) last,except_false h]
end A340230.ReducedCheck
end
section
namespace A340230.SquarefulTrees
inductive Family where
  | left | right | paired | half
  deriving DecidableEq
def bound (f : Family) : ℕ := if f=.half then 106768415253 else 213536830506
def divisorCount (f : Family) (K : ℕ) : ℕ := match f with
  | .left | .paired => 64*K
  | .right | .half => 32*K
def lower (f : Family) : ℕ := if f=.half then 5 else 3
def allowed (f : Family) (q : ℕ) : Bool := if f=.half then q%4 == 1 else true
end A340230.SquarefulTrees
end
section
namespace A340230.PrimePower
theorem scan_mono (f g : ℕ → Bool) (hfg : ∀ p, f p=true → g p=true)
    (cap exp step fuel start : ℕ) (h : scan f cap exp step fuel start=true) :
    scan g cap exp step fuel start=true := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    by_cases hs : start^exp ≤ cap
    · simp only [scan,if_pos hs,Bool.and_eq_true] at h ⊢
      exact ⟨hfg start h.1,ih _ h.2⟩
    · simp [scan,hs]
private theorem inspect_mono (bound : ℕ) (primeOK reject : ℕ → Bool)
    (f g : ℕ → ℕ → ℕ → Bool) (hfg : ∀ k l b, f k l b=true → g k l b=true)
    (k lo base v : ℕ) (h : inspect bound primeOK reject f k lo base v = true) :
    inspect bound primeOK reject g k lo base v = true := by
  by_cases hz : k-v=0
  · simpa only [inspect,if_pos hz] using h
  · simp only [inspect,if_neg hz] at h ⊢
    apply scan_mono _ _ _ _ _ _ _ _ h
    intro p hp
    simp only [Bool.or_eq_true] at hp ⊢
    exact hp.imp_right (hfg _ _ _)
def checkedTree (bound : ℕ) (primeOK reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, lo, base => known 0 k lo base || reject base
  | depth+1, k, lo, base =>
    known (depth+1) k lo base ||
      (if k=0 then reject base else (List.range k).all fun j =>
        inspect bound primeOK reject (checkedTree bound primeOK reject known depth) k lo base (j+1))
theorem checkedTree_sound (bound : ℕ) (primeOK reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : ∀ d k l b, known d k l b=true → verify bound primeOK reject d k l b=true)
    (depth k lo base : ℕ) (h : checkedTree bound primeOK reject known depth k lo base=true) :
    verify bound primeOK reject depth k lo base=true := by
  induction depth generalizing k lo base with
  | zero =>
    simp only [checkedTree,Bool.or_eq_true] at h
    exact h.elim (hk _ _ _ _) id
  | succ depth ih =>
    simp only [checkedTree,Bool.or_eq_true] at h
    rcases h with h | h
    · exact hk _ _ _ _ h
    by_cases hz : k=0
    · simpa only [verify,if_pos hz] using (show reject base=true by simpa [hz] using h)
    · simp only [verify,if_neg hz,List.all_eq_true] at h ⊢
      intro j hj
      exact inspect_mono _ _ _ _ _ ih _ _ _ _ (h j hj)
def rowCheck (bound : ℕ) (primeOK reject : ℕ → Bool) (row : ℕ) : Bool :=
  verify bound primeOK reject (row%8) (row/8%8) (row/64%32768) (row/2097152)
def RowSpan (ok : ℕ → Bool) (start stop : ℕ) : Prop :=
  ∀ i, start ≤ i → i < stop → ok i=true
structure RowCertificate (ok : ℕ → Bool) (first last : ℕ) : Type where
  checked : RowSpan ok first last
theorem RowSpan.join {ok : ℕ → Bool} {a b c : ℕ} (l : RowSpan ok a b) (r : RowSpan ok b c) :
    RowSpan ok a c := by
  intro i hlo hhi
  by_cases h : i < b
  · exact l i hlo h
  · exact r i (by omega) hhi
def rowBlock (ok : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, start => ok start && rowBlock ok n (start+1)
theorem rowBlock_sound (ok : ℕ → Bool) (len start : ℕ) (hh : rowBlock ok len start=true) :
    RowSpan ok start (start+len) := by
  induction len generalizing start with
  | zero => intro i h1 h2; omega
  | succ len ih =>
    simp only [rowBlock,Bool.and_eq_true] at hh
    intro i hlo hhi
    by_cases hi : i=start
    · simpa [hi] using hh.1
    · exact ih _ hh.2 i (by omega) (by omega)
def recognizedBy (rowAt indexOf : ℕ → ℕ) (size depth k lo base : ℕ) : Bool :=
  let i := indexOf base
  let row := rowAt i
  decide (i<size) && row%8 == depth && row/8%8 == k &&
    row/64%32768 == lo && row/2097152 == base
theorem recognizedBy_sound (bound : ℕ) (primeOK reject : ℕ → Bool) (rowAt indexOf : ℕ → ℕ)
    (size : ℕ) (hRows : RowSpan (fun i => rowCheck bound primeOK reject (rowAt i)) 0 size)
    (d k l b : ℕ) (hit : recognizedBy rowAt indexOf size d k l b=true) :
    verify bound primeOK reject d k l b=true := by
  simp only [recognizedBy,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hit
  obtain ⟨⟨⟨⟨hi,hd⟩,hk⟩,hl⟩,hb⟩ := hit
  have h := hRows (indexOf b) (by omega) hi
  simpa only [rowCheck,hd,hk,hl,hb] using h
end A340230.PrimePower
end
section
namespace A340230.PrimeFilter
def powLoop (modulus : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _ => acc % modulus
  | fuel+1, acc, a, e =>
    if e=0 then acc % modulus else
      powLoop modulus fuel (if e%2=1 then (acc*a)%modulus else acc)
        ((a*a)%modulus) (e/2)
theorem powLoop_eq (n fuel acc a e : ℕ) (limit : e < 2^fuel) :
    powLoop n fuel acc a e = (acc*a^e)%n := by
  induction fuel generalizing acc a e with
  | zero =>
    have he : e = 0 := by simpa using limit
    simp [powLoop,he]
  | succ fuel ih =>
    by_cases hz : e=0
    · simp [powLoop,hz]
    rw [powLoop,if_neg hz]
    have hl : e/2 < 2^fuel := by rw [pow_succ] at limit; omega
    rw [ih _ _ _ hl]
    have hsq : ((a*a)%n)^(e/2) ≡ (a*a)^(e/2) [MOD n] := (Nat.mod_modEq _ _).pow _
    by_cases he : e%2=1
    · rw [if_pos he]
      have hmod := (Nat.mod_modEq (acc*a) n).mul hsq
      have eq : (acc*a)*(a*a)^(e/2) = acc*a^e := by
        calc
          _ = acc*(a^(2*(e/2))*a) := by rw [pow_mul,pow_two]; ring
          _ = _ := by rw [←pow_succ, show 2*(e/2)+1=e by omega]
      rw [eq] at hmod
      exact hmod
    · rw [if_neg he]
      have hmod := (Nat.ModEq.refl acc).mul hsq
      have eq : acc*(a*a)^(e/2) = acc*a^e := by
        rw [←pow_two, ←pow_mul, show 2*(e/2)=e by omega]
      rw [eq] at hmod
      exact hmod
def fermatTwo (n : ℕ) : Bool := powLoop n 38 1 2 (n-1) == 1
theorem fermatTwo_prime {p : ℕ} (hp : p.Prime) (h₂ : 2 < p) (hhi : p ≤ 2^38) :
    fermatTwo p = true := by
  have hf : ¬p ∣ 2 := fun h => (not_le_of_gt h₂) (Nat.le_of_dvd (by decide) h)
  have h := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hf).symm
  rw [Nat.totient_prime hp] at h
  change (2^(p-1))%p = 1%p at h
  rw [Nat.mod_eq_of_lt hp.one_lt] at h
  simp [fermatTwo, powLoop_eq p 38 1 2 (p-1) (by omega),h]
def smallMask : ℕ := 0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696
set_option maxRecDepth 4096 in
private theorem smallMask_dvd : smallMask ∣ (997 : ℕ).factorial := by decide +kernel
def trialMask : ℕ := 0x924cba6ae99dfa084537facc54948df0c23da044d8cabe0edd75bc6
def possiblePrime (p : ℕ) : Bool :=
  if p ≤ 167 then (0x8820a00a08800228a20208828828208a20a08a28ac).testBit p
  else p.gcd trialMask == 1
private theorem trialMask_dvd : trialMask ∣ (167 : ℕ).factorial := by decide +kernel
private theorem possiblePrime_small : ∀ n : Fin 168,
    n.val.Prime → possiblePrime n.val = true := by decide +kernel
theorem possiblePrime_prime (p : ℕ) (hp : p.Prime) : possiblePrime p = true := by
  by_cases h : p ≤ 167
  · exact possiblePrime_small ⟨p,by omega⟩ hp
  · have hno : ¬p ∣ trialMask := fun d => h (hp.dvd_factorial.mp (d.trans trialMask_dvd))
    simp [possiblePrime,h,hp.coprime_iff_not_dvd.mpr hno]
def viable (m : ℕ) : Bool :=
  let half := (m+1)/2
  (m%48 == 37 || m%768 == 637) &&
  (m%9 == 1 || m%9 == 4 || m%81 == 25 || m%81 == 52) &&
  (decide (m ≤ 1994) || (m*half).gcd smallMask == 1) &&
  fermatTwo m && fermatTwo half
theorem viable_of {m : ℕ} (hm : m.Prime) (hh : ((m+1)/2).Prime) (hu : m ≤ 2^38)
    (h₂ : m%48=37 ∨ m%768=637)
    (h₃ : m%9=1 ∨ m%9=4 ∨ m%81=25 ∨ m%81=52) : viable m = true := by
  have bound : (m+1)/2 ≤ 2^38 := by omega
  have hc : m ≤ 1994 ∨ (m*((m+1)/2)).gcd smallMask=1 := by
    by_cases h : m ≤ 1994
    · exact Or.inl h
    · have cop (p : ℕ) (hp : p.Prime) (big : 997<p) : p.Coprime smallMask :=
        hp.coprime_iff_not_dvd.mpr fun d =>
          (not_le_of_gt big) (hp.dvd_factorial.mp (d.trans smallMask_dvd))
      exact Or.inr (Nat.coprime_mul_iff_left.mpr
        ⟨cop m hm (by omega), cop _ hh (by omega)⟩)
  simp only [viable,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨⟨h₂,by tauto⟩,hc⟩,fermatTwo_prime hm (by omega) hu⟩,
    fermatTwo_prime hh (by omega) bound⟩
end A340230.PrimeFilter
end
section
namespace A340230.PrimeGaps
open PrimePower
private def word0 : Array ℕ := #[0x1001083105001083001001083001001083001001000042, 0x105001001083105001083105001083001001083001083105, 0x83105187001083105001083001083105001001083001083, 0x108310518720928b30d001083001001083001001083001, 0x105001083105001001083105187209001001083105001083, 0x1083105187209001001083105001083105001083001083, 0x108310518720928b00108310518720928b001001083001, 0x83105001083105187209001001083105001083001001083, 0x187209001001083001083105001001083105001083105001, 0x30d00108300100108300108310518720928b30d001083105, 0x8300100108310518720900108310500108310518720928b, 0x1083001083105001083105001083105187001083105001, 0x105187209001083105187001083001083105187001083105, 0x83105001083001083105001001083105187209001001083, 0x108310518720928b001083001001083001083105187001, 0x28b001083105001083001083105187001083001083105187, 0x10500108310518720928b30d38f411001001083105187209, 0x83105001001083105001083105001083105187209001083, 0x1083105001001083105001083105001083105187209001, 0x8310518720900108310518720928b001001083001083105, 0x8310518720928b001001083105001083105001083001001, 0x187001083105187209001083105187001083105001083001, 0x105001083105001083105187001083105187209001083105, 0x83105187001083001083105001083105187001083001083]
private def word1 : Array ℕ := #[0x28b00108310518720900108310518720928b30d001083001, 0x209001001083001001083105187209001001083105187209, 0x108300100108300108310518720928b30d001083105187, 0x30d38f41149300108300100108300108310518720928b30d, 0x8310518720900108310518700108300108310518720928b, 0x20928b30d001083105001083105001083001083105187001, 0x1083105187001083105001083105001083001083105187, 0x20900100108310500108300108310518720928b001083105, 0x187209001001083105187209001083105001001083105187, 0x108310518720928b30d38f411001083105001001083105, 0x105001083105187001083105001083105001083001001083, 0x108310518720928b30d38f411493515001083105001083, 0x105001083105187209001083105187001083105187209001, 0x8300108310518720928b001083105187001083105001083, 0x8310518720928b001083105001001083105001083105001, 0x100108310518720928b30d38f411001083105187209001, 0x20928b001083001001083001083105001001083105001083, 0x49351559761969b71d79f821001083105001001083105187, 0x18700108310500108310500108310518720928b30d38f411, 0x8310518720900108310518720928b30d38f411001083105, 0x108310500108300100108300108310518720928b30d001, 0x108310518720928b001083105001001083001083105187, 0x20928b001083105001083001001083001001083105187209, 0x20928b00108310518700108310518720928b001083105187]
private def word2 : Array ℕ := #[0x1083105187001083105001083001083105001083105187, 0x8300108310518720928b30d001083001083105187001083, 0x187209001083105001001083105001083001001083105001, 0x108310500108310518720928b30d38f411493001083105, 0x8300108310518720928b30d38f411493515597001001083, 0x18720900100108310518720928b001083105187209001001, 0x1083105001083105001083105001083105187001083105, 0x28b00100108300108310500108310518720928b30d38f411, 0x108310518720928b001083105187209001083105187209, 0x18720928b30d00108310518720928b30d38f001083105187, 0x83105187209001001083001001083001083105001083105, 0x30d38f41100108310500108310500108310518720928b001, 0x100108310518720928b30d38f00100108310518720928b, 0x10518700108310500108310518720928b30d38f411493515, 0x83105001083105187001083001001083001083105001083, 0x18720928b30d001083105187209001001083105187209001, 0x8310518720928b001083105001083105187209001083105, 0x108310518720928b001083105187209001001083001001, 0x100108300108310500100108310518720928b30d38f001, 0x10518720928b30d38f411001083105187001083105187209, 0x108300108310518720928b30d38f411493515597001083, 0x100108310518720928b30d38f001083105187001083105, 0x8300100108310518720928b30d38f001083105187001083, 0x18720928b001083001083105001083105001083105187001]
private def word3 : Array ℕ := #[0x10500108310518720928b30d38f411493515001001083105, 0x10518720928b30d001083105001083001083105001001083, 0x1083105001083001083105001001083001083105001083, 0x18720928b30d00108310500108310500108310518720928b, 0x10518700108310518720928b001083105001083001083105, 0x20928b30d38f411493515597619001083001083105001083, 0x10518720900108310518720928b30d38f411001083105187, 0x515001083105001001083105001083001083105187001083, 0x108310518720928b00108310518720928b30d38f411493, 0x28b00108300108310518700108310518720928b30d38f001, 0x8310518720900108310518720928b30d001083105187209, 0x1083001083105001083105001083105187001083001001, 0x1083105001001083001083105187001083105001083001, 0x83001083105187001083105187209001001083105187209, 0x18720928b00108310518720900108310518720928b30d001, 0x10518720928b30d38f001001083001083105001001083105, 0x10518700108310500108300108310518720928b30d001083, 0x108310518720928b30d38f411001083001083105001083, 0x187001083105001083105001083105187209001083105187, 0x28b30d00108310518720928b001083105187209001083105, 0x61969b001001083105001083105001083001083105187209, 0x10518720900100108310518720928b30d38f411493515597, 0x8300108310518720928b30d001083001083105187001083, 0x20928b00108310500108310518720928b001083105187001]
private def word4 : Array ℕ := #[0x18720928b30d38f411493001083105001083001083105187, 0x8310518720928b30d38f001001083105187209001083105, 0x108300108310518720928b30d38f411493515597619001, 0x10518720928b00108300108310500108310518720928b001, 0x515001083105187001083001083105187001083105001083, 0x20928b00100108300100108310518720928b30d38f411493, 0x10518720928b30d38f41149351559761969b001083105187, 0x83105001083001083105001083105001083105001001083, 0x108310518720928b00108300108310518720928b001001, 0x100108310518720928b30d38f001001083105187209001, 0x28b30d38f41149300108310500108310518720928b30d38f, 0x8310518700108310518720928b30d38f001083105187209, 0x10518720928b30d38f411493515001001083001001083001, 0x20900108310500108310518720928b001083105187001083, 0x187209001083105001001083105001083001001083105187, 0x100108310518720900108310518720928b001001083105, 0x8300108310500108310518720928b30d001083105187209, 0x30d38f001083105001083105001083105187001083105001, 0x30d00108300100108310518720928b00108310518720928b, 0x20900108310518700108300108310500108310518720928b, 0x493515001083105001083105001083105187001083105187, 0x10518720900100108310500108310518720928b30d38f411, 0x38f41100108310500108300108310518720928b30d001083, 0x20928b30d00108310518720900100108310518720928b30d]
private def word5 : Array ℕ := #[0x18720928b30d001083105187209001001083001083105187, 0x10518720928b30d38f411001083105187001083001083105, 0x20928b001001083105001083001001083105001083001083, 0x108310518720928b30d38f411493001083001083105187, 0x8310518720928b00108310518720928b30d38f411493515, 0x493515001083105001001083105001083105001083001001, 0x28b30d38f00108310500100108310518720928b30d38f411, 0x10500100108310518720928b001083105001083105187209, 0x108310518720928b30d38f00108310518720928b001083, 0x100108300108310518720928b30d001083105001083001, 0x28b30d38f41149351559700108310518720928b30d38f411, 0x187209001001083105001083105187209001083105187209, 0x105001083105187209001001083105187209001001083105, 0x83105001083105187209001001083105187209001001083, 0x20928b30d38f41149351559761969b71d001083105187001, 0x187001083105187209001001083105187209001083105187, 0x20928b30d38f411001083105187209001083105001083105, 0x18720928b00108310518720928b001083105001083105187, 0x108310500108310518720928b30d38f411001001083105, 0x8310518720928b30d38f411001083105001083105001083, 0x8310500108310518720928b30d001083105187209001001, 0x10518720928b30d38f411493515597001083001001083001, 0x20928b30d38f00108310500108310518720928b001001083, 0x38f411001083105001083105001083105187001083105187]
private def word6 : Array ℕ := #[0x100108310518720928b30d38f00108310518720928b30d, 0x83105187209001083105001083105001001083105001083, 0x108310518720928b00108310518720928b001083105001, 0x41100108300108310500100108310518720928b30d38f411, 0x41149351559700108310518700108310518720928b30d38f, 0x108310500108300100108300108310518720928b30d38f, 0x108310518720928b30d00108300108310518720928b001, 0x20900108310518720928b30d38f41149351559761969b71d, 0x20928b30d00108310518720928b001083105001083105187, 0x10518720928b001083105187209001083105001083105187, 0x209001083105001083105187001083105001083001001083, 0x8310500108310518720928b30d001083001001083105187, 0x1001083105187209001001083105001083001083105001, 0x10518700108310518720928b00108310518720928b30d38f, 0x108310500108300108310518720928b30d38f411001083, 0x108310500108310500108310500100108310518720928b, 0x8310500108310518720928b30d38f41149351559761969b, 0x18720900108310518700108300108310518720928b30d001, 0x30d38f41100108310518720928b001083105187001083105, 0x38f41149351559700108300100108300108310518720928b, 0x108310500108310518720928b00108310518720928b30d, 0x30d00108310500108310500108310518720928b30d38f001, 0x10518720928b30d00108310518720900108310518720928b, 0x18720928b30d38f41149351559761969b71d001083001083]
private def word7 : Array ℕ := #[0x1083105187001083105001083105001083105001083105, 0x8300108310500108310518720928b001001083001083105, 0x108310518720928b30d38f411493515001083105001001, 0x100108310518720928b30d38f411001083001001083105, 0x59761900108300108310500100108310518720928b001083, 0x8310500108310500108310518720928b30d38f411493515, 0x61969b71d79f001083105187209001083105187001083001, 0x20928b30d38f00108310518720928b30d38f411493515597, 0x187209001001083001001083001083105001001083105187, 0x18700108300108310500108310518720928b30d001083105, 0x28b30d38f411493001083105001083105187209001083105, 0x51559761969b71d001083105001001083001083105187209, 0x108310518700108300108310518720928b30d38f411493, 0x105001083105187001083105001083105001083105187209, 0x8310500100108310500108300108310518720928b001083, 0x28b30d38f001001083105187209001001083105001083001, 0x10518720928b30d38f411493001083105001083105187209, 0x8310518720928b30d00108310518720928b001083001083, 0x10500108310518720928b30d38f41149351559761969b001, 0x38f41100108300108310518720928b30d38f411493001083, 0x108300108310500108310518700108310518720928b30d, 0x108310500108310500108310518720928b30d001083105, 0x8310518720928b001083105187209001001083105187209, 0x1083105187209001001083105187209001083105187001]
private def word8 : Array ℕ := #[0x59700108310518720900108310518720928b001083105187, 0x10518700108300100108310518720928b30d38f411493515, 0x20928b30d38f411001083105187001083001083105001083, 0x1001083105001083105001083105187209001083105187, 0x20900100108310518720928b001083105187209001083105, 0x83105187001083105001083105001083105001083105187, 0x1083105001001083105001083105187209001083105001, 0x597001083105187001083105187209001083105001083105, 0x49351500108310500108310518720928b30d38f411493515, 0x18720928b30d38f41100100108310518720928b30d38f411, 0x69b71d001083105187209001083105187001083001083105, 0x8310518700108310518720928b30d38f411493515597619, 0x10518720900100108300108310518720928b30d38f411001, 0x20928b30d38f411001083001083105001001083105001083, 0x38f41100108310518720928b001083105187001083105187, 0x10500108310518720928b30d38f00108310518720928b30d, 0x8310518720900108310500108310518720928b001001083, 0x1083105187209001083105001001083105187209001001, 0x28b30d38f41149351559700108300108310518720928b30d, 0x20900100108310518720928b30d38f001001083105187209, 0x20928b30d38f411493001083105187209001001083105187, 0x28b30d38f001083105187001083001001083001083105187, 0x10518720928b001001083105001083105001083105187209, 0x108300108310518700108310518720928b30d38f001083]
private def word9 : Array ℕ := #[0x10518720928b30d38f41149351559761969b71d001083105, 0x83105001083001083105001001083105187209001001083, 0x18720928b001083001083105001083105187001083105001, 0x108310518720928b001083105187001083105001083105, 0x20900108310518720928b00108310518720928b30d001083, 0x108310518720928b30d38f411493515597001083105187, 0x41149351500100108310500108310518720928b001083105, 0x28b30d38f41100108310518700108310518720928b30d38f, 0x20928b30d001083105001083105187209001083105187209, 0x187001083105187209001083105001001083001083105187, 0x51559761969b71d001083105001083001083105001083105, 0x8310518720928b30d00108310518720928b30d38f411493, 0x10518720900108310518720928b001001083105187209001, 0x28b30d38f41100100108310518720928b30d38f001001083, 0x8310518720928b30d38f411493515597001083105187209, 0x28b30d38f00108310500108310518720928b30d38f411001, 0x8310500108310518720928b30d38f411001083105187209, 0x108310500108300108310518720928b30d38f411001001, 0x105001083105187209001083105187001083105187209001, 0x209001001083105001083001083105187001083105001083, 0x108310500108300108310518720928b001001083105187, 0x18720928b30d00108300108310518720928b001001083105, 0x8310500108300108310518720928b30d38f411001083105, 0x8310518700108300108310518720928b30d38f411493001]
private def word10 : Array ℕ := #[0x18720928b30d001083001083105187001083001083105001, 0x28b00108310518720928b30d001083001083105001083105, 0x38f41149351559761969b71d001001083001083105187209, 0x28b30d38f41149351559700108300108310518720928b30d, 0x8310518720928b001083105001083105001083105187209, 0x8310500108310518720928b30d00108310518720928b001, 0x10500108310518720928b30d38f411001083001001083001, 0x8300108310500108310518700108310518720928b001083, 0x69b71d00108310518720928b00100108310518720928b001, 0x28b30d38f00108310518720928b30d38f411493515597619, 0x20928b30d38f411493515001083105001001083105187209, 0x18720900108310500108310518720928b30d001083105187, 0x18700108300100108310500108310518720928b001083105, 0x515597001083105001083105001083105187209001083105, 0x8310518720928b30d00108310518720928b30d38f411493, 0x108310518720928b001083105187001083001083105001, 0x20900100108310518720900108310518720928b30d38f411, 0x20928b30d38f411493001083105001083001001083105187, 0x108310518720928b30d001083001083105001083105187, 0x28b00108310500108310518720928b30d001083001001083, 0x8310518720928b30d38f411493515597001083105187209, 0x105187209001083105187001083105001083105187209001, 0x10518720928b30d38f41149351559761969b71d001001083, 0x108300108310518720928b001001083105001083001083]
private def word11 : Array ℕ := #[0x59761969b71d79f82100108310500108310518720928b30d, 0x8310518720928b00108310518720928b30d38f411493515, 0x1083001001083105187209001083105001083105187001, 0x18700108310518720900108310518720928b30d38f411493, 0x8310518720900100108310518720928b30d38f001083105, 0x8310518720928b00100108300108310518720928b30d001, 0x18700108310500108310518720928b30d38f001083105001, 0x105187001083105001083001083105187001083001083105, 0x8310500108310518720928b001083105001083105001083, 0x30d38f411001083105187001083105001083105001083001, 0x10518720928b30d38f41149300108300108310518720928b, 0x108310518720900100108310518720928b001083001083, 0x100108310518720928b001083105187209001001083105, 0x71d00108310500108310518720928b30d38f411493001083, 0x8310500108310518720928b30d38f41149351559761969b, 0x10518720928b001083105187209001083105187001083001, 0x20928b30d38f41149351559761969b001001083105001083, 0x18720928b30d38f001001083001083105001001083105187, 0x10518720900108310500100108310518720928b001083105, 0x10518720928b30d38f411493515597001083105187001083, 0x20928b30d38f41100108310500108310518720928b001083, 0x108310518720928b30d001083001083105001083105187, 0x10500108310518700108310518720928b001083001083105, 0x18720928b00108310500108300108310518720928b001083]
private def word12 : Array ℕ := #[0x28b30d38f00100108310518720928b001083105001083105, 0x8300108310518720928b30d38f411493001083105187209, 0x108310518720928b30d38f411001083105187209001001, 0x100108300108310518720928b30d001083001083105187, 0x8310500108310518720928b30d38f411493515001083105, 0x18720900108310500108310500108310518720928b30d001, 0x1001083001001083105187209001001083105001083105, 0x8310500108300100108310518720928b30d38f411493515, 0x20928b30d00108310500108310518720928b001083105001, 0x10500108310518720928b001083105187209001083105187, 0x51559761969b71d79f8218a3001083001083105187001083, 0x8310518720928b30d00108310518720928b30d38f411493, 0x100108310500108300108310500108310518720928b001, 0x38f00108310518720928b00108310500108310518720928b, 0x8310518700108310518720900100108310518720928b30d, 0x18720928b00100108310518720928b30d38f411493515001, 0x20928b30d38f411001083105001083001083105001083105, 0x108300108310500108310518720928b001001083105187, 0x18720928b00108310500108310518700108310518720928b, 0x8310500108310518720928b001083105001083001083105, 0x108300108310518720928b00108310518720928b001001, 0x10518720928b30d38f00108310500108310518720928b30d, 0x411001083105187001083105187209001001083105001083, 0x61969b71d79f82100108310500108310518720928b30d38f]
private def word13 : Array ℕ := #[0x59761969b00100108310518720928b30d38f411493515597, 0x38f41149351500100108310518720928b30d38f411493515, 0x108310518720900100108310500108310518720928b30d, 0x108310518700108300108310500100108310518720928b, 0x20900100108310500108310518720928b30d38f411493515, 0x83105187001083105001083001083105187001083105187, 0x10518720928b30d38f41100108310518720928b001083001, 0x10518720928b30d38f41149300108310518720928b001083, 0x1083001083105187001083105001083105001083001083, 0x100108310518720928b00108310518720928b30d38f001, 0x83001001083105187209001083105187001083105187209, 0x8310518720928b00108310518720928b30d001083105001, 0x108310518700108310518720928b30d38f411493515001, 0x8300100108310518720928b30d38f41149351559761969b, 0x108300100108300108310518720928b30d38f411493001, 0x10518720928b00108310518720900108310518720928b30d, 0x8310518720928b30d38f00108310518720928b001001083, 0x108310518720928b30d38f41149351559761969b001001, 0x18700108310518720928b30d38f411493515001083105187, 0x10518720928b30d001083105001083105001083001083105, 0x8310500108310518720928b001083105187001083001083, 0x108310518720928b30d38f411493001083001083105001, 0x10518720928b00100108310518720928b30d38f411001083, 0x8310518720928b30d001083105001083001083105001083]
private def word14 : Array ℕ := #[0x18700108310518720900108310518720928b30d38f411001, 0x41149351559761969b71d79f001083105187209001083105, 0x108310518720900108310500108310518720928b30d38f, 0x10518720928b30d38f001083105001001083105001083105, 0x69b00108310500108310518720928b001001083105001083, 0x18720900100108310518720928b30d38f411493515597619, 0x10500108310518720928b30d38f001083105187001083105, 0x515597001083105187209001083105001083105187001083, 0x20928b30d38f41149300108310518720928b30d38f411493, 0x1001083105187209001001083105187209001083105187, 0x28b30d38f41149300108310500108300108310518720928b, 0x38f41100108310518720928b001001083001083105187209, 0x10518720900100108310518720900108310518720928b30d, 0x38f00108310518720928b30d38f411493001083001001083, 0x20928b30d38f41149351559761900108310518720928b30d, 0x28b001083001083105001083105187001083001083105187, 0x10518720928b001083105187001083105001083105187209, 0x8310518700108300108310500108310518720928b001083, 0x28b30d38f00100108310518720928b30d38f411493515001, 0x8310518720900108310518720928b30d001083105187209, 0x108310518720928b00108310518720928b001083105001, 0x30d38f41149300108300108310500108310518720928b30d, 0x8310500108310518720928b00108300108310518720928b, 0x108310518720928b30d38f001083105001083105001001]
private def word15 : Array ℕ := #[0x100108310518720928b30d38f411493515001083105187, 0x10518700108310518720928b30d38f41149351559761969b, 0x8310518720928b30d38f411493001083001083105001083, 0x28b30d38f41149351559700108310518720928b001083001, 0x8300108310518720928b30d38f411493001083105187209, 0x18720928b30d38f001001083105187209001083105187001, 0x108310518720928b00108310518720928b001001083105, 0x8310518720928b30d38f41149351559761969b71d79f821, 0x108310500108310518720928b001083105001083001001, 0x1083105001001083001083105001083105187001083105, 0x41149300108300108310518720928b30d38f411493515597, 0x108310500108310518720900108310518720928b30d38f, 0x10500108310500108300108310518720928b30d001083105, 0x8310518720900108310500108310518720928b001001083, 0x20928b30d38f411493001083105001083105187209001001, 0x18720928b30d38f411493515597619001083001083105187, 0x20928b30d38f411493515001083105001001083001083105, 0x8310518720928b30d38f411493515597001001083105187, 0x411493515597001083105001083001001083105001083001, 0x8300108310518700108310500108310518720928b30d38f, 0x18720928b30d38f41149351559761969b71d79f821001001, 0x10518720928b30d38f001083105187001083105001083105, 0x20900100108310518720900100108310518720928b001083, 0x83105187001083001083105187001083105001083105187]
private def word16 : Array ℕ := #[0x10518720928b30d38f41149351500108310518720928b001, 0x59761900108300108310518720928b30d001083105001083, 0x20928b00100108300108310518720928b30d38f411493515, 0x187001083001083105187001083105187209001083105187, 0x10518720928b30d00108300108310518720928b001083105, 0x108310500108310518720928b30d38f001083105001083, 0x1083105187001083105001083105001083001083105187, 0x10500100108310518720928b001083105187209001083105, 0x8310518700108310518720928b30d38f001083105001083, 0x10518720900108310518720928b001083105001083105001, 0x8300108310518720928b30d38f411001083105001001083, 0x108310518720928b001083105001083105001083105001, 0x108310500108310518700108310518720928b30d38f411, 0x10518720928b30d38f411001083105187001083105187209, 0x38f41100108310500108310518720928b30d001083001083, 0x108310518700108310518720900108310518720928b30d, 0x28b00108310500100108310518720928b001083105187209, 0x69b71d79f8218a300108310518720928b001083105187209, 0x10500108300108310518720928b30d38f411493515597619, 0x38f411001083001001083105001083001083105187001083, 0x108310500108310518720928b00108310518720928b30d, 0x28b30d38f411001083001083105001083105001083105187, 0x28b30d38f411493515597001001083001001083105187209, 0x20928b30d001083105001083105001083001083105187209]
private def word17 : Array ℕ := #[0x18720928b30d38f41149351559761969b71d001083105187, 0x8310518720928b001083105001083001083105001083105, 0x108300108310518720928b30d38f411493001083105001, 0x1083105001083105001083105187001083001083105187, 0x8310518720928b30d38f41149351559761969b71d001083, 0x8310518700108310518720928b001083105187209001001, 0x30d38f411493515597001083105187001083105187209001, 0x8300108310518720928b00108310500108310518720928b, 0x61969b00100108310500108300108310518720928b30d001, 0x18720928b30d00108310518720928b30d38f411493515597, 0x10518720928b00100108310518720928b30d38f001083105, 0x8310518720928b30d38f411493001083001083105001083, 0x187001083105001083105001083105001083105187209001, 0x28b30d00108310518720928b001083105187209001083105, 0x8310518720928b30d001083105187209001083105187209, 0x108310518720928b30d00108310518720928b30d38f001, 0x38f00108310500108310518720928b30d001083105187209, 0x8310500108310518700108310500108310518720928b30d, 0x18720928b30d38f41149300108310518720928b30d38f001, 0x83001001083001083105001001083105187209001083105, 0x8310500100108310518720900100108310518720928b001, 0x100108310500108310518720928b30d38f411493515001, 0x20900108310518700108310518720928b30d38f411001083, 0x18720928b30d38f411493515001083105187001083105187]
private def word18 : Array ℕ := #[0x10518720928b30d38f411001083105187209001001083105, 0x38f41100108300100108300108310518720928b30d001083, 0x8310518700108310500108300100108310518720928b30d, 0x30d38f41149351559761969b71d001001083105187209001, 0x38f41149351559761969b71d00108300108310518720928b, 0x38f41100100108310518720900100108310518720928b30d, 0x10518720928b30d38f41100108300108310518720928b30d, 0x8310518720900108310518720928b30d001083105001083, 0x8218a300108310518720928b30d38f411493001083001001, 0x108310518720928b30d38f41149351559761969b71d79f, 0x8300108310518720928b30d001083105001083001083105, 0x108310518720900108310518720928b30d38f411493001, 0x10518720928b30d38f41149351500108310518720928b30d, 0x28b30d38f41149351559761969b71d001001083105001083, 0x108310518720900108310518720928b001083105187209, 0x18720928b30d00108300100108310518720928b30d38f411, 0x8310518720928b30d38f411493515001083105001083105, 0x8310518720928b00100108310518720928b30d38f411001, 0x1083105187001083001083105187001083001083105001, 0x41100108310518720928b001001083105187209001083105, 0x20928b30d00108310518720900108310518720928b30d38f, 0x18720928b30d00108310518720928b30d38f001083105187, 0x83001083105001001083105001083105001083001083105, 0x108310518720928b30d38f41149351559761969b001001]
private def word19 : Array ℕ := #[0x10500108310518720928b30d38f41149351559761969b001, 0x8300108310518720928b30d001083105001083001001083, 0x30d38f00108310518720928b30d00108310518720928b001, 0x10500108300108310518720928b30d00108310518720928b, 0x83105001083105001083001083105001083105187001083, 0x1083001083105187001083001083105187001083105001, 0x18700108310518720928b30d38f00108310518720928b30d, 0x10518700108310518720928b001083001083105001083105, 0x108310518720900100108310518720928b30d38f001083, 0x30d38f411493515597619001083105001083001083105187, 0x10518700108310518720900108310500108310518720928b, 0x20928b30d00108310518720928b001083105001083001083, 0x18720928b30d38f41149351559761969b71d001083105187, 0x38f41149351500108310518720928b30d001083001083105, 0x8310518720928b00108310518700108310518720928b30d, 0x105001083105187209001083105187001083105001083001, 0x8310500108310518720900108310518720928b30d001083, 0x18720928b00108310518720928b001083105187209001001, 0x108310500108310500108310518720928b30d001083105, 0x8310500108310518720900108310518720928b30d38f411, 0x108300108310518720928b30d38f411001083105187001, 0x105187209001001083105187209001083105001001083105, 0x83105187209001083105001083105001083105187001083, 0x108310518720900108310518720928b30d38f411001001]
private def word20 : Array ℕ := #[0x108310518700108310500108300108310518720928b001, 0x10518720928b30d00108310518720928b001083105187209, 0x18720900108310518700108300108310518720928b001083, 0x18720928b30d38f411493001083105001083105001083105, 0x20928b30d38f00108310518720928b30d001083001083105, 0x108310518720900108310518720928b30d001083105187, 0x100108310518720928b001083105187209001083105187, 0x10518720928b00108310500108310518720928b30d38f411, 0x108300100108310518720928b001083105187209001083, 0x108310518700108300108310500108310518720928b001, 0x41149351559761969b71d79f8218a39259a7a29aab001083, 0x18720900100108300100108300108310518720928b30d38f, 0x30d00108310500108310500108310518720928b001083105, 0x8310500108310500108310500108300108310518720928b, 0x51559761969b71d79f8218a3001083105001083105187001, 0x18720928b30d38f41100108310518720928b30d38f411493, 0x10500108310518720928b001001083105001083001083105, 0x8310518720928b30d001083001083105001083105001083, 0x10518720928b00108310518720928b30d38f411493515001, 0x8310518720900108310518720928b30d38f411001001083, 0x8310518720928b30d38f411493515597619001083105001, 0x100108300108310518720928b30d38f411493515597001, 0x8310500108300108310518720928b30d001083001001083, 0x108310518720928b30d38f001083105187001083105001]
private def word21 : Array ℕ := #[0x61969b71d79f8218a39259a7a2900100108310518720928b, 0x8300100108300108310518720928b30d38f411493515597, 0x108310500108310518720928b30d38f411493515597001, 0x30d00108300108310518720928b30d38f411001001083105, 0x38f41149351559761969b00108310500108310518720928b, 0x108310518720928b30d38f41100108310518720928b30d, 0x28b00108310518720900108310500108310518720928b30d, 0x71d00108310518720928b001083105001001083105187209, 0x8310500108310518720928b30d38f41149351559761969b, 0x108310518720928b30d001083105001083105001083001, 0x8300108310518720928b30d38f411493515597001001083, 0x20928b30d38f411493515597619001083105001083105001, 0x10518720928b30d38f411001083105187209001083105187, 0x71d001083105001083105001083105187001083105001083, 0x108300108310518720928b30d38f41149351559761969b, 0x28b30d38f00100108310518720928b00108310518720928b, 0x8310518720928b001083001083105001001083105187209, 0x108300108310500100108310518720928b30d38f411001, 0x18720928b00108310518720928b30d38f411493515597619, 0x51559700108300108310518720928b001083105001083105, 0x30d38f41149351559700108310518720928b30d38f411493, 0x100108310500108310518720928b00108310518720928b, 0x20928b30d38f41149351559761969b00108310518720928b, 0x18720928b001083105001083001083105187001083105187]
private def word22 : Array ℕ := #[0x108310500108310518720928b30d38f411001001083105, 0x10518720928b30d38f411493001083105001083105001083, 0x8310500108310500100108310518720928b30d38f001083, 0x10500108310518720900108310518720928b30d38f411001, 0x597001083105001083105001083105187001083001001083, 0x18720928b30d38f00108310518720928b30d38f411493515, 0x105001083105187209001083105187001083105001083105, 0x20928b30d38f41149351500108310518720928b30d001083, 0x108310518720928b30d38f001083105187001083105187, 0x41149351500100108300108310518720928b001001083105, 0x28b30d38f41100108310518700108310518720928b30d38f, 0x30d38f41149351559761969b71d79f821001083105187209, 0x18720928b30d38f41100108310500100108310518720928b, 0x209001083105187001083105001083105001083001083105, 0x8310518720928b30d38f411001083105187001083105187, 0x28b30d38f001083105187001083001001083001083105001, 0x10518720928b00108310518720928b001001083105187209, 0x108300108310518720928b30d38f411001083105001083, 0x18720928b001083105001001083105001083105001083105, 0x10518720928b30d38f411493001083105187209001083105, 0x8310518720928b30d38f41100108310518720928b001083, 0x100108310518720928b30d38f001001083105001083001, 0x69b71d00108300108310518720928b30d001083105187209, 0x18720900100108310518720928b30d38f411493515597619]
private def word23 : Array ℕ := #[0x30d38f41149351559700100108310518720928b001083105, 0x8310518720928b30d38f00108310500108310518720928b, 0x8310518720928b001001083105187209001083105187001, 0x100108310500108310518720928b30d38f411493515001, 0x10518720928b30d38f41149300108310518720928b30d38f, 0x20928b00108310518720928b001001083105187209001083, 0x10518720900108310518720928b30d38f411001083105187, 0x8310518720900100108310500108310518720928b001083, 0x18720928b30d38f411001083105187209001083105001001, 0x10500108300108310500108310518720928b001001083105, 0x69b00108310518720928b30d38f411493515597001001083, 0x108300100108310518720928b30d38f411493515597619, 0x28b00108310518720928b30d38f001001083105187209001, 0x20928b30d38f411493515001083105187001083105187209, 0x1083105187209001001083001083105001001083105187, 0x18720928b00108310518720928b30d38f411493001083105, 0x10518720928b001083105187001083105187209001083105, 0x30d38f411001083001083105001083105001083105001083, 0x41100108310518720928b00108300100108310518720928b, 0x10500108310518720928b00100108310518720928b30d38f, 0x18720928b00108310518720928b30d38f001001083001083, 0x108310518720928b30d00108310518720928b001083105, 0x8300108310518720928b30d38f411001083105187001083, 0x8310500108310518720928b30d00108310518720928b001]
private def word24 : Array ℕ := #[0x493001083001083105001083105187001083001083105001, 0x20900108310518720928b00108310518720928b30d38f411, 0x30d38f00100108300108310518720928b30d001083105187, 0x61969b71d00108310518720928b00100108310518720928b, 0x8310500108300108310518720928b30d38f411493515597, 0x38f41149300108310518720928b30d38f411493515597001, 0x18720928b30d38f41149351559700108310518720928b30d, 0x10518720928b001083105187001083105187209001083105, 0x108310500108310518720928b001083105187209001083, 0x18700108310500108310518720928b00108310518720928b, 0x10518720928b30d00108310518720928b30d38f001083105, 0x61969b71d79f8218a3001083105001083001083105001083, 0x30d38f41149300108310518720928b30d38f411493515597, 0x51559761969b71d00108310518720900108310518720928b, 0x108310518720928b00108310518720928b30d38f411493, 0x10518720928b30d38f41149351559761969b001001083001, 0x10500108310518720928b30d00108310518720928b001083, 0x8310518700108310518720928b30d38f411493515001083, 0x30d00108310500108310518720928b30d38f411001083001, 0x8300108310518720928b30d38f41100108310518720928b, 0x49351559761969b71d79f821001083105001001083105001, 0x10518720928b30d38f41100108310518720928b30d38f411, 0x38f41100108310500108310518720928b30d38f001001083, 0x20928b30d38f41149351559700100108310518720928b30d]
private def word25 : Array ℕ := #[0x108310518720928b001083105001001083001083105187, 0x10518700108310518720900108310518720928b001083105, 0x18720928b00108310518720928b30d38f001083105001083, 0x18720928b30d001083105187209001083105187001083105, 0x38f41149351559761969b71d79f8218a39259a7001083105, 0x108300108310500100108310500108310518720928b30d, 0x100108300108310518720928b30d00108310518720928b, 0x83105187209001083105001083105187001083001001083, 0x83105001083105001083105001001083105001083105001, 0x30d38f41149351559700108310500108310518720928b001, 0x8310518720900100108310518720900108310518720928b, 0x108310500108310500108310518720928b001083105001, 0xbafc31cb300108310500108310500108310518720928b30d, 0x38f41149351559761969b71d79f8218a39259a7a29aabb2d, 0x8310518720928b30d38f41149300108310518720928b30d, 0x187001083105187209001001083105187209001083105001, 0x20928b00108310518720928b001083105187209001083105, 0x8310518720928b30d001083001083105001001083105187, 0x18720928b00108310518700108310518720928b30d38f001, 0x8310518720928b30d38f411493515001083105001083105, 0x493515001083105001083105187001083105187209001001, 0x28b30d38f41149351500100108310518720928b30d38f411, 0x83105187209001083105187001083105001083105187209, 0x420c400100108310518720928b00108310518720928b001]
private def word (i : ℕ) : ℕ :=
  let j := i/24
  ((if j<13 then (if j<6 then (if j<3 then (if j<1 then word0 else (if j<2 then word1 else word2)) else (if j<4 then word3 else (if j<5 then word4 else word5))) else (if j<9 then (if j<7 then word6 else (if j<8 then word7 else word8)) else (if j<11 then (if j<10 then word9 else word10) else (if j<12 then word11 else word12)))) else (if j<19 then (if j<16 then (if j<14 then word13 else (if j<15 then word14 else word15)) else (if j<17 then word16 else (if j<18 then word17 else word18))) else (if j<22 then (if j<20 then word19 else (if j<21 then word20 else word21)) else (if j<24 then (if j<23 then word22 else word23) else (if j<25 then word24 else word25))))))[i%24]?.getD 0
def gap (n : ℕ) : ℕ := if n<19968 then (word (n/32) >>> (6*(n%32)))%64 else 0
private def linked (n : ℕ) : Bool := gap n == 0 || (!PrimeFilter.possiblePrime n && gap n == gap (n+1)+1)
set_option maxRecDepth 4096 in
private def cert0 : RowCertificate linked 0 128 :=
  ⟨rowBlock_sound linked 128 0 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert128 : RowCertificate linked 128 256 :=
  ⟨rowBlock_sound linked 128 128 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert256 : RowCertificate linked 256 384 :=
  ⟨rowBlock_sound linked 128 256 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert384 : RowCertificate linked 384 512 :=
  ⟨rowBlock_sound linked 128 384 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert512 : RowCertificate linked 512 640 :=
  ⟨rowBlock_sound linked 128 512 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert640 : RowCertificate linked 640 768 :=
  ⟨rowBlock_sound linked 128 640 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert768 : RowCertificate linked 768 896 :=
  ⟨rowBlock_sound linked 128 768 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert896 : RowCertificate linked 896 1024 :=
  ⟨rowBlock_sound linked 128 896 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert1024 : RowCertificate linked 1024 1152 :=
  ⟨rowBlock_sound linked 128 1024 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert1152 : RowCertificate linked 1152 1280 :=
  ⟨rowBlock_sound linked 128 1152 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert1280 : RowCertificate linked 1280 1408 :=
  ⟨rowBlock_sound linked 128 1280 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert1408 : RowCertificate linked 1408 1536 :=
  ⟨rowBlock_sound linked 128 1408 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert1536 : RowCertificate linked 1536 1664 :=
  ⟨rowBlock_sound linked 128 1536 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert1664 : RowCertificate linked 1664 1792 :=
  ⟨rowBlock_sound linked 128 1664 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert1792 : RowCertificate linked 1792 1920 :=
  ⟨rowBlock_sound linked 128 1792 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert1920 : RowCertificate linked 1920 2048 :=
  ⟨rowBlock_sound linked 128 1920 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert2048 : RowCertificate linked 2048 2176 :=
  ⟨rowBlock_sound linked 128 2048 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert2176 : RowCertificate linked 2176 2304 :=
  ⟨rowBlock_sound linked 128 2176 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert2304 : RowCertificate linked 2304 2432 :=
  ⟨rowBlock_sound linked 128 2304 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert2432 : RowCertificate linked 2432 2560 :=
  ⟨rowBlock_sound linked 128 2432 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert2560 : RowCertificate linked 2560 2688 :=
  ⟨rowBlock_sound linked 128 2560 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert2688 : RowCertificate linked 2688 2816 :=
  ⟨rowBlock_sound linked 128 2688 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert2816 : RowCertificate linked 2816 2944 :=
  ⟨rowBlock_sound linked 128 2816 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert2944 : RowCertificate linked 2944 3072 :=
  ⟨rowBlock_sound linked 128 2944 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert3072 : RowCertificate linked 3072 3200 :=
  ⟨rowBlock_sound linked 128 3072 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert3200 : RowCertificate linked 3200 3328 :=
  ⟨rowBlock_sound linked 128 3200 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert3328 : RowCertificate linked 3328 3456 :=
  ⟨rowBlock_sound linked 128 3328 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert3456 : RowCertificate linked 3456 3584 :=
  ⟨rowBlock_sound linked 128 3456 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert3584 : RowCertificate linked 3584 3712 :=
  ⟨rowBlock_sound linked 128 3584 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert3712 : RowCertificate linked 3712 3840 :=
  ⟨rowBlock_sound linked 128 3712 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert3840 : RowCertificate linked 3840 3968 :=
  ⟨rowBlock_sound linked 128 3840 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert3968 : RowCertificate linked 3968 4096 :=
  ⟨rowBlock_sound linked 128 3968 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert4096 : RowCertificate linked 4096 4224 :=
  ⟨rowBlock_sound linked 128 4096 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert4224 : RowCertificate linked 4224 4352 :=
  ⟨rowBlock_sound linked 128 4224 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert4352 : RowCertificate linked 4352 4480 :=
  ⟨rowBlock_sound linked 128 4352 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert4480 : RowCertificate linked 4480 4608 :=
  ⟨rowBlock_sound linked 128 4480 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert4608 : RowCertificate linked 4608 4736 :=
  ⟨rowBlock_sound linked 128 4608 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert4736 : RowCertificate linked 4736 4864 :=
  ⟨rowBlock_sound linked 128 4736 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert4864 : RowCertificate linked 4864 4992 :=
  ⟨rowBlock_sound linked 128 4864 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert4992 : RowCertificate linked 4992 5120 :=
  ⟨rowBlock_sound linked 128 4992 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert5120 : RowCertificate linked 5120 5248 :=
  ⟨rowBlock_sound linked 128 5120 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert5248 : RowCertificate linked 5248 5376 :=
  ⟨rowBlock_sound linked 128 5248 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert5376 : RowCertificate linked 5376 5504 :=
  ⟨rowBlock_sound linked 128 5376 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert5504 : RowCertificate linked 5504 5632 :=
  ⟨rowBlock_sound linked 128 5504 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert5632 : RowCertificate linked 5632 5760 :=
  ⟨rowBlock_sound linked 128 5632 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert5760 : RowCertificate linked 5760 5888 :=
  ⟨rowBlock_sound linked 128 5760 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert5888 : RowCertificate linked 5888 6016 :=
  ⟨rowBlock_sound linked 128 5888 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert6016 : RowCertificate linked 6016 6144 :=
  ⟨rowBlock_sound linked 128 6016 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert6144 : RowCertificate linked 6144 6272 :=
  ⟨rowBlock_sound linked 128 6144 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert6272 : RowCertificate linked 6272 6400 :=
  ⟨rowBlock_sound linked 128 6272 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert6400 : RowCertificate linked 6400 6528 :=
  ⟨rowBlock_sound linked 128 6400 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert6528 : RowCertificate linked 6528 6656 :=
  ⟨rowBlock_sound linked 128 6528 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert6656 : RowCertificate linked 6656 6784 :=
  ⟨rowBlock_sound linked 128 6656 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert6784 : RowCertificate linked 6784 6912 :=
  ⟨rowBlock_sound linked 128 6784 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert6912 : RowCertificate linked 6912 7040 :=
  ⟨rowBlock_sound linked 128 6912 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert7040 : RowCertificate linked 7040 7168 :=
  ⟨rowBlock_sound linked 128 7040 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert7168 : RowCertificate linked 7168 7296 :=
  ⟨rowBlock_sound linked 128 7168 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert7296 : RowCertificate linked 7296 7424 :=
  ⟨rowBlock_sound linked 128 7296 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert7424 : RowCertificate linked 7424 7552 :=
  ⟨rowBlock_sound linked 128 7424 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert7552 : RowCertificate linked 7552 7680 :=
  ⟨rowBlock_sound linked 128 7552 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert7680 : RowCertificate linked 7680 7808 :=
  ⟨rowBlock_sound linked 128 7680 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert7808 : RowCertificate linked 7808 7936 :=
  ⟨rowBlock_sound linked 128 7808 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert7936 : RowCertificate linked 7936 8064 :=
  ⟨rowBlock_sound linked 128 7936 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert8064 : RowCertificate linked 8064 8192 :=
  ⟨rowBlock_sound linked 128 8064 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert8192 : RowCertificate linked 8192 8320 :=
  ⟨rowBlock_sound linked 128 8192 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert8320 : RowCertificate linked 8320 8448 :=
  ⟨rowBlock_sound linked 128 8320 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert8448 : RowCertificate linked 8448 8576 :=
  ⟨rowBlock_sound linked 128 8448 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert8576 : RowCertificate linked 8576 8704 :=
  ⟨rowBlock_sound linked 128 8576 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert8704 : RowCertificate linked 8704 8832 :=
  ⟨rowBlock_sound linked 128 8704 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert8832 : RowCertificate linked 8832 8960 :=
  ⟨rowBlock_sound linked 128 8832 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert8960 : RowCertificate linked 8960 9088 :=
  ⟨rowBlock_sound linked 128 8960 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert9088 : RowCertificate linked 9088 9216 :=
  ⟨rowBlock_sound linked 128 9088 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert9216 : RowCertificate linked 9216 9344 :=
  ⟨rowBlock_sound linked 128 9216 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert9344 : RowCertificate linked 9344 9472 :=
  ⟨rowBlock_sound linked 128 9344 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert9472 : RowCertificate linked 9472 9600 :=
  ⟨rowBlock_sound linked 128 9472 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert9600 : RowCertificate linked 9600 9728 :=
  ⟨rowBlock_sound linked 128 9600 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert9728 : RowCertificate linked 9728 9856 :=
  ⟨rowBlock_sound linked 128 9728 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert9856 : RowCertificate linked 9856 9984 :=
  ⟨rowBlock_sound linked 128 9856 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert9984 : RowCertificate linked 9984 10112 :=
  ⟨rowBlock_sound linked 128 9984 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert10112 : RowCertificate linked 10112 10240 :=
  ⟨rowBlock_sound linked 128 10112 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert10240 : RowCertificate linked 10240 10368 :=
  ⟨rowBlock_sound linked 128 10240 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert10368 : RowCertificate linked 10368 10496 :=
  ⟨rowBlock_sound linked 128 10368 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert10496 : RowCertificate linked 10496 10624 :=
  ⟨rowBlock_sound linked 128 10496 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert10624 : RowCertificate linked 10624 10752 :=
  ⟨rowBlock_sound linked 128 10624 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert10752 : RowCertificate linked 10752 10880 :=
  ⟨rowBlock_sound linked 128 10752 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert10880 : RowCertificate linked 10880 11008 :=
  ⟨rowBlock_sound linked 128 10880 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert11008 : RowCertificate linked 11008 11136 :=
  ⟨rowBlock_sound linked 128 11008 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert11136 : RowCertificate linked 11136 11264 :=
  ⟨rowBlock_sound linked 128 11136 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert11264 : RowCertificate linked 11264 11392 :=
  ⟨rowBlock_sound linked 128 11264 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert11392 : RowCertificate linked 11392 11520 :=
  ⟨rowBlock_sound linked 128 11392 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert11520 : RowCertificate linked 11520 11648 :=
  ⟨rowBlock_sound linked 128 11520 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert11648 : RowCertificate linked 11648 11776 :=
  ⟨rowBlock_sound linked 128 11648 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert11776 : RowCertificate linked 11776 11904 :=
  ⟨rowBlock_sound linked 128 11776 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert11904 : RowCertificate linked 11904 12032 :=
  ⟨rowBlock_sound linked 128 11904 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert12032 : RowCertificate linked 12032 12160 :=
  ⟨rowBlock_sound linked 128 12032 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert12160 : RowCertificate linked 12160 12288 :=
  ⟨rowBlock_sound linked 128 12160 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert12288 : RowCertificate linked 12288 12416 :=
  ⟨rowBlock_sound linked 128 12288 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert12416 : RowCertificate linked 12416 12544 :=
  ⟨rowBlock_sound linked 128 12416 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert12544 : RowCertificate linked 12544 12672 :=
  ⟨rowBlock_sound linked 128 12544 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert12672 : RowCertificate linked 12672 12800 :=
  ⟨rowBlock_sound linked 128 12672 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert12800 : RowCertificate linked 12800 12928 :=
  ⟨rowBlock_sound linked 128 12800 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert12928 : RowCertificate linked 12928 13056 :=
  ⟨rowBlock_sound linked 128 12928 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert13056 : RowCertificate linked 13056 13184 :=
  ⟨rowBlock_sound linked 128 13056 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert13184 : RowCertificate linked 13184 13312 :=
  ⟨rowBlock_sound linked 128 13184 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert13312 : RowCertificate linked 13312 13440 :=
  ⟨rowBlock_sound linked 128 13312 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert13440 : RowCertificate linked 13440 13568 :=
  ⟨rowBlock_sound linked 128 13440 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert13568 : RowCertificate linked 13568 13696 :=
  ⟨rowBlock_sound linked 128 13568 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert13696 : RowCertificate linked 13696 13824 :=
  ⟨rowBlock_sound linked 128 13696 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert13824 : RowCertificate linked 13824 13952 :=
  ⟨rowBlock_sound linked 128 13824 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert13952 : RowCertificate linked 13952 14080 :=
  ⟨rowBlock_sound linked 128 13952 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert14080 : RowCertificate linked 14080 14208 :=
  ⟨rowBlock_sound linked 128 14080 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert14208 : RowCertificate linked 14208 14336 :=
  ⟨rowBlock_sound linked 128 14208 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert14336 : RowCertificate linked 14336 14464 :=
  ⟨rowBlock_sound linked 128 14336 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert14464 : RowCertificate linked 14464 14592 :=
  ⟨rowBlock_sound linked 128 14464 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert14592 : RowCertificate linked 14592 14720 :=
  ⟨rowBlock_sound linked 128 14592 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert14720 : RowCertificate linked 14720 14848 :=
  ⟨rowBlock_sound linked 128 14720 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert14848 : RowCertificate linked 14848 14976 :=
  ⟨rowBlock_sound linked 128 14848 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert14976 : RowCertificate linked 14976 15104 :=
  ⟨rowBlock_sound linked 128 14976 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert15104 : RowCertificate linked 15104 15232 :=
  ⟨rowBlock_sound linked 128 15104 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert15232 : RowCertificate linked 15232 15360 :=
  ⟨rowBlock_sound linked 128 15232 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert15360 : RowCertificate linked 15360 15488 :=
  ⟨rowBlock_sound linked 128 15360 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert15488 : RowCertificate linked 15488 15616 :=
  ⟨rowBlock_sound linked 128 15488 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert15616 : RowCertificate linked 15616 15744 :=
  ⟨rowBlock_sound linked 128 15616 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert15744 : RowCertificate linked 15744 15872 :=
  ⟨rowBlock_sound linked 128 15744 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert15872 : RowCertificate linked 15872 16000 :=
  ⟨rowBlock_sound linked 128 15872 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert16000 : RowCertificate linked 16000 16128 :=
  ⟨rowBlock_sound linked 128 16000 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert16128 : RowCertificate linked 16128 16256 :=
  ⟨rowBlock_sound linked 128 16128 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert16256 : RowCertificate linked 16256 16384 :=
  ⟨rowBlock_sound linked 128 16256 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert16384 : RowCertificate linked 16384 16512 :=
  ⟨rowBlock_sound linked 128 16384 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert16512 : RowCertificate linked 16512 16640 :=
  ⟨rowBlock_sound linked 128 16512 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert16640 : RowCertificate linked 16640 16768 :=
  ⟨rowBlock_sound linked 128 16640 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert16768 : RowCertificate linked 16768 16896 :=
  ⟨rowBlock_sound linked 128 16768 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert16896 : RowCertificate linked 16896 17024 :=
  ⟨rowBlock_sound linked 128 16896 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert17024 : RowCertificate linked 17024 17152 :=
  ⟨rowBlock_sound linked 128 17024 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert17152 : RowCertificate linked 17152 17280 :=
  ⟨rowBlock_sound linked 128 17152 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert17280 : RowCertificate linked 17280 17408 :=
  ⟨rowBlock_sound linked 128 17280 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert17408 : RowCertificate linked 17408 17536 :=
  ⟨rowBlock_sound linked 128 17408 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert17536 : RowCertificate linked 17536 17664 :=
  ⟨rowBlock_sound linked 128 17536 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert17664 : RowCertificate linked 17664 17792 :=
  ⟨rowBlock_sound linked 128 17664 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert17792 : RowCertificate linked 17792 17920 :=
  ⟨rowBlock_sound linked 128 17792 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert17920 : RowCertificate linked 17920 18048 :=
  ⟨rowBlock_sound linked 128 17920 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert18048 : RowCertificate linked 18048 18176 :=
  ⟨rowBlock_sound linked 128 18048 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert18176 : RowCertificate linked 18176 18304 :=
  ⟨rowBlock_sound linked 128 18176 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert18304 : RowCertificate linked 18304 18432 :=
  ⟨rowBlock_sound linked 128 18304 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert18432 : RowCertificate linked 18432 18560 :=
  ⟨rowBlock_sound linked 128 18432 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert18560 : RowCertificate linked 18560 18688 :=
  ⟨rowBlock_sound linked 128 18560 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert18688 : RowCertificate linked 18688 18816 :=
  ⟨rowBlock_sound linked 128 18688 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert18816 : RowCertificate linked 18816 18944 :=
  ⟨rowBlock_sound linked 128 18816 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert18944 : RowCertificate linked 18944 19072 :=
  ⟨rowBlock_sound linked 128 18944 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert19072 : RowCertificate linked 19072 19200 :=
  ⟨rowBlock_sound linked 128 19072 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert19200 : RowCertificate linked 19200 19328 :=
  ⟨rowBlock_sound linked 128 19200 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert19328 : RowCertificate linked 19328 19456 :=
  ⟨rowBlock_sound linked 128 19328 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert19456 : RowCertificate linked 19456 19584 :=
  ⟨rowBlock_sound linked 128 19456 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert19584 : RowCertificate linked 19584 19712 :=
  ⟨rowBlock_sound linked 128 19584 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert19712 : RowCertificate linked 19712 19840 :=
  ⟨rowBlock_sound linked 128 19712 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def cert19840 : RowCertificate linked 19840 19968 :=
  ⟨rowBlock_sound linked 128 19840 (by decide +kernel)⟩
private theorem table : RowSpan linked 0 19968 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert0.checked cert128.checked) (RowSpan.join cert256.checked cert384.checked)) (RowSpan.join (RowSpan.join cert512.checked cert640.checked) (RowSpan.join cert768.checked (RowSpan.join cert896.checked cert1024.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert1152.checked cert1280.checked) (RowSpan.join cert1408.checked (RowSpan.join cert1536.checked cert1664.checked))) (RowSpan.join (RowSpan.join cert1792.checked cert1920.checked) (RowSpan.join cert2048.checked (RowSpan.join cert2176.checked cert2304.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert2432.checked cert2560.checked) (RowSpan.join cert2688.checked (RowSpan.join cert2816.checked cert2944.checked))) (RowSpan.join (RowSpan.join cert3072.checked cert3200.checked) (RowSpan.join cert3328.checked (RowSpan.join cert3456.checked cert3584.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert3712.checked cert3840.checked) (RowSpan.join cert3968.checked (RowSpan.join cert4096.checked cert4224.checked))) (RowSpan.join (RowSpan.join cert4352.checked cert4480.checked) (RowSpan.join cert4608.checked (RowSpan.join cert4736.checked cert4864.checked)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert4992.checked cert5120.checked) (RowSpan.join cert5248.checked cert5376.checked)) (RowSpan.join (RowSpan.join cert5504.checked cert5632.checked) (RowSpan.join cert5760.checked (RowSpan.join cert5888.checked cert6016.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert6144.checked cert6272.checked) (RowSpan.join cert6400.checked (RowSpan.join cert6528.checked cert6656.checked))) (RowSpan.join (RowSpan.join cert6784.checked cert6912.checked) (RowSpan.join cert7040.checked (RowSpan.join cert7168.checked cert7296.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert7424.checked cert7552.checked) (RowSpan.join cert7680.checked (RowSpan.join cert7808.checked cert7936.checked))) (RowSpan.join (RowSpan.join cert8064.checked cert8192.checked) (RowSpan.join cert8320.checked (RowSpan.join cert8448.checked cert8576.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert8704.checked cert8832.checked) (RowSpan.join cert8960.checked (RowSpan.join cert9088.checked cert9216.checked))) (RowSpan.join (RowSpan.join cert9344.checked cert9472.checked) (RowSpan.join cert9600.checked (RowSpan.join cert9728.checked cert9856.checked))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert9984.checked cert10112.checked) (RowSpan.join cert10240.checked cert10368.checked)) (RowSpan.join (RowSpan.join cert10496.checked cert10624.checked) (RowSpan.join cert10752.checked (RowSpan.join cert10880.checked cert11008.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert11136.checked cert11264.checked) (RowSpan.join cert11392.checked (RowSpan.join cert11520.checked cert11648.checked))) (RowSpan.join (RowSpan.join cert11776.checked cert11904.checked) (RowSpan.join cert12032.checked (RowSpan.join cert12160.checked cert12288.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert12416.checked cert12544.checked) (RowSpan.join cert12672.checked (RowSpan.join cert12800.checked cert12928.checked))) (RowSpan.join (RowSpan.join cert13056.checked cert13184.checked) (RowSpan.join cert13312.checked (RowSpan.join cert13440.checked cert13568.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert13696.checked cert13824.checked) (RowSpan.join cert13952.checked (RowSpan.join cert14080.checked cert14208.checked))) (RowSpan.join (RowSpan.join cert14336.checked cert14464.checked) (RowSpan.join cert14592.checked (RowSpan.join cert14720.checked cert14848.checked)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert14976.checked cert15104.checked) (RowSpan.join cert15232.checked cert15360.checked)) (RowSpan.join (RowSpan.join cert15488.checked cert15616.checked) (RowSpan.join cert15744.checked (RowSpan.join cert15872.checked cert16000.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert16128.checked cert16256.checked) (RowSpan.join cert16384.checked (RowSpan.join cert16512.checked cert16640.checked))) (RowSpan.join (RowSpan.join cert16768.checked cert16896.checked) (RowSpan.join cert17024.checked (RowSpan.join cert17152.checked cert17280.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert17408.checked cert17536.checked) (RowSpan.join cert17664.checked (RowSpan.join cert17792.checked cert17920.checked))) (RowSpan.join (RowSpan.join cert18048.checked cert18176.checked) (RowSpan.join cert18304.checked (RowSpan.join cert18432.checked cert18560.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert18688.checked cert18816.checked) (RowSpan.join cert18944.checked (RowSpan.join cert19072.checked cert19200.checked))) (RowSpan.join (RowSpan.join cert19328.checked cert19456.checked) (RowSpan.join cert19584.checked (RowSpan.join cert19712.checked cert19840.checked))))))))
private theorem gap_step {n : ℕ} (h : 0<gap n) : PrimeFilter.possiblePrime n=false ∧ gap n=gap (n+1)+1 := by
  have low : n<19968 := by by_contra! hx; simp [gap,not_lt.mpr hx] at h
  have hl := table n (by omega) low
  simpa [linked,Nat.ne_of_gt h] using hl
theorem reach {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n≤p) : n+gap n≤p := by
  induction h : p-n generalizing n with
  | zero =>
    have he : n=p := by omega
    subst n
    by_cases hz : gap p=0
    · simp [hz]
    · have hc := (gap_step (Nat.pos_of_ne_zero hz)).1
      simp [PrimeFilter.possiblePrime_prime p hp] at hc
  | succ d ih =>
    by_cases hz : gap n=0
    · simpa [hz] using hn
    · have hc := (gap_step (Nat.pos_of_ne_zero hz)).2
      have next := ih (n+1) (by omega) (by omega)
      omega
end A340230.PrimeGaps
end
section
namespace A340230.ExactEnumeration
private def select (key t : ℕ) (xs : List ℕ) : List ℕ := if t=key then xs else divisorChoices t
private theorem select_eq {k : ℕ} {xs : List ℕ} (hc : xs=divisorChoices k) (t : ℕ) : select k t xs=divisorChoices t := by
  unfold select; split <;> simp_all
private theorem list1 : [] = divisorChoices 1 := by decide +kernel
private theorem list2 : [2] = divisorChoices 2 := by decide +kernel
private theorem list3 : [3] = divisorChoices 3 := by decide +kernel
private theorem list4 : [2,4] = divisorChoices 4 := by decide +kernel
private theorem list6 : [2,3,6] = divisorChoices 6 := by decide +kernel
private theorem list8 : [2,4,8] = divisorChoices 8 := by decide +kernel
private theorem list9 : [3,9] = divisorChoices 9 := by decide +kernel
private theorem list12 : [2,3,4,6,12] = divisorChoices 12 := by decide +kernel
private theorem list16 : [2,4,8,16] = divisorChoices 16 := by decide +kernel
private theorem list18 : [2,3,6,9,18] = divisorChoices 18 := by decide +kernel
private theorem list24 : [2,3,4,6,8,12,24] = divisorChoices 24 := by decide +kernel
private theorem list32 : [2,4,8,16,32] = divisorChoices 32 := by decide +kernel
private theorem list36 : [2,3,4,6,9,12,18,36] = divisorChoices 36 := by decide +kernel
private theorem list48 : [2,3,4,6,8,12,16,24,48] = divisorChoices 48 := by decide +kernel
private theorem list64 : [2,4,8,16,32,64] = divisorChoices 64 := by decide +kernel
private theorem list72 : [2,3,4,6,8,9,12,18,24,36,72] = divisorChoices 72 := by decide +kernel
private theorem list96 : [2,3,4,6,8,12,16,24,32,48,96] = divisorChoices 96 := by decide +kernel
private theorem list128 : [2,4,8,16,32,64,128] = divisorChoices 128 := by decide +kernel
private theorem list144 : [2,3,4,6,8,9,12,16,18,24,36,48,72,144] = divisorChoices 144 := by decide +kernel
private theorem list192 : [2,3,4,6,8,12,16,24,32,48,64,96,192] = divisorChoices 192 := by decide +kernel
private theorem list256 : [2,4,8,16,32,64,128,256] = divisorChoices 256 := by decide +kernel
private theorem list288 : [2,3,4,6,8,9,12,16,18,24,32,36,48,72,96,144,288] = divisorChoices 288 := by decide +kernel
private theorem list384 : [2,3,4,6,8,12,16,24,32,48,64,96,128,192,384] = divisorChoices 384 := by decide +kernel
private theorem list512 : [2,4,8,16,32,64,128,256,512] = divisorChoices 512 := by decide +kernel
private theorem list576 : [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,144,192,288,576] = divisorChoices 576 := by decide +kernel
private theorem list768 : [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,768] = divisorChoices 768 := by decide +kernel
private theorem list1152 : [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,128,144,192,288,384,576,1152] = divisorChoices 1152 := by decide +kernel
private theorem list1536 : [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,512,768,1536] = divisorChoices 1536 := by decide +kernel
def fastChoices (t : ℕ) : List ℕ :=
  (if t<64 then (if t<12 then (if t<4 then (if t<2 then select 1 t [] else (if t<3 then select 2 t [2] else select 3 t [3])) else (if t<8 then (if t<6 then select 4 t [2,4] else select 6 t [2,3,6]) else (if t<9 then select 8 t [2,4,8] else select 9 t [3,9]))) else (if t<24 then (if t<16 then select 12 t [2,3,4,6,12] else (if t<18 then select 16 t [2,4,8,16] else select 18 t [2,3,6,9,18])) else (if t<36 then (if t<32 then select 24 t [2,3,4,6,8,12,24] else select 32 t [2,4,8,16,32]) else (if t<48 then select 36 t [2,3,4,6,9,12,18,36] else select 48 t [2,3,4,6,8,12,16,24,48])))) else (if t<288 then (if t<128 then (if t<72 then select 64 t [2,4,8,16,32,64] else (if t<96 then select 72 t [2,3,4,6,8,9,12,18,24,36,72] else select 96 t [2,3,4,6,8,12,16,24,32,48,96])) else (if t<192 then (if t<144 then select 128 t [2,4,8,16,32,64,128] else select 144 t [2,3,4,6,8,9,12,16,18,24,36,48,72,144]) else (if t<256 then select 192 t [2,3,4,6,8,12,16,24,32,48,64,96,192] else select 256 t [2,4,8,16,32,64,128,256]))) else (if t<576 then (if t<384 then select 288 t [2,3,4,6,8,9,12,16,18,24,32,36,48,72,96,144,288] else (if t<512 then select 384 t [2,3,4,6,8,12,16,24,32,48,64,96,128,192,384] else select 512 t [2,4,8,16,32,64,128,256,512])) else (if t<1152 then (if t<768 then select 576 t [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,144,192,288,576] else select 768 t [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,768]) else (if t<1536 then select 1152 t [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,128,144,192,288,384,576,1152] else select 1536 t [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,512,768,1536])))))
theorem fastChoices_eq (t : ℕ) : fastChoices t=divisorChoices t := by
  unfold fastChoices
  exact (if h : t<64 then by rw [if_pos h]; exact (if h : t<12 then by rw [if_pos h]; exact (if h : t<4 then by rw [if_pos h]; exact (if h : t<2 then by rw [if_pos h]; exact select_eq list1 t else by rw [if_neg h]; exact (if h : t<3 then by rw [if_pos h]; exact select_eq list2 t else by rw [if_neg h]; exact select_eq list3 t)) else by rw [if_neg h]; exact (if h : t<8 then by rw [if_pos h]; exact (if h : t<6 then by rw [if_pos h]; exact select_eq list4 t else by rw [if_neg h]; exact select_eq list6 t) else by rw [if_neg h]; exact (if h : t<9 then by rw [if_pos h]; exact select_eq list8 t else by rw [if_neg h]; exact select_eq list9 t))) else by rw [if_neg h]; exact (if h : t<24 then by rw [if_pos h]; exact (if h : t<16 then by rw [if_pos h]; exact select_eq list12 t else by rw [if_neg h]; exact (if h : t<18 then by rw [if_pos h]; exact select_eq list16 t else by rw [if_neg h]; exact select_eq list18 t)) else by rw [if_neg h]; exact (if h : t<36 then by rw [if_pos h]; exact (if h : t<32 then by rw [if_pos h]; exact select_eq list24 t else by rw [if_neg h]; exact select_eq list32 t) else by rw [if_neg h]; exact (if h : t<48 then by rw [if_pos h]; exact select_eq list36 t else by rw [if_neg h]; exact select_eq list48 t)))) else by rw [if_neg h]; exact (if h : t<288 then by rw [if_pos h]; exact (if h : t<128 then by rw [if_pos h]; exact (if h : t<72 then by rw [if_pos h]; exact select_eq list64 t else by rw [if_neg h]; exact (if h : t<96 then by rw [if_pos h]; exact select_eq list72 t else by rw [if_neg h]; exact select_eq list96 t)) else by rw [if_neg h]; exact (if h : t<192 then by rw [if_pos h]; exact (if h : t<144 then by rw [if_pos h]; exact select_eq list128 t else by rw [if_neg h]; exact select_eq list144 t) else by rw [if_neg h]; exact (if h : t<256 then by rw [if_pos h]; exact select_eq list192 t else by rw [if_neg h]; exact select_eq list256 t))) else by rw [if_neg h]; exact (if h : t<576 then by rw [if_pos h]; exact (if h : t<384 then by rw [if_pos h]; exact select_eq list288 t else by rw [if_neg h]; exact (if h : t<512 then by rw [if_pos h]; exact select_eq list384 t else by rw [if_neg h]; exact select_eq list512 t)) else by rw [if_neg h]; exact (if h : t<1152 then by rw [if_pos h]; exact (if h : t<768 then by rw [if_pos h]; exact select_eq list576 t else by rw [if_neg h]; exact select_eq list768 t) else by rw [if_neg h]; exact (if h : t<1536 then by rw [if_pos h]; exact select_eq list1152 t else by rw [if_neg h]; exact select_eq list1536 t)))))
theorem mem_fastChoices (d u : ℕ) (hd : 2 ≤ d) (hu : 0 < u) :
    d ∈ fastChoices (d*u) := fastChoices_eq (d*u) ▸ mem_divisorChoices d u hd hu
end A340230.ExactEnumeration
end
section
namespace A340230.PrimeScan
open ExactEnumeration
def walk (yes : ℕ → Bool) (cap e : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, lo =>
    let p := lo+PrimeGaps.gap lo
    if p^e≤cap then yes p && walk yes cap e fuel (p+1) else true
theorem walk_mem (yes : ℕ → Bool) (cap e fuel lo p : ℕ) (hp : p.Prime) (hl : lo≤p)
    (hc : p^e≤cap) (hf : p-lo<fuel) (hh : walk yes cap e fuel lo=true) : yes p=true := by
  induction fuel generalizing lo with
  | zero => omega
  | succ fuel ih =>
    let x := lo+PrimeGaps.gap lo
    have hx : x≤p := PrimeGaps.reach hp lo hl
    have he := (Nat.pow_le_pow_left hx e).trans hc
    change (if x^e≤cap then yes x && walk yes cap e fuel (x+1) else true)=true at hh
    rw [if_pos he,Bool.and_eq_true] at hh
    by_cases hxp : x=p
    · simpa [hxp] using hh.1
    · apply ih (x+1) (by omega) (by dsimp [x] at *; omega) hh.2
private theorem walk_mono (f g : ℕ → Bool) (fg : ∀ p, f p=true → g p=true)
    (cap e fuel lo : ℕ) (h : walk f cap e fuel lo=true) : walk g cap e fuel lo=true := by
  induction fuel generalizing lo with
  | zero => rfl
  | succ fuel ih =>
    let x := lo+PrimeGaps.gap lo
    by_cases hc : x^e≤cap
    · simp only [walk,show (lo+PrimeGaps.gap lo)^e≤cap from hc, if_true,Bool.and_eq_true] at h ⊢
      exact ⟨fg _ h.1, ih _ h.2⟩
    · simp [walk,show ¬(lo+PrimeGaps.gap lo)^e≤cap from hc]
def branch (B : ℕ) (allowed reject : ℕ → Bool) (next : ℕ → ℕ → ℕ → Bool) (t lo b d : ℕ) : Bool :=
  let e := d-1
  let u := t/d
  if u=1 then walk (fun p => let q := b*p^e; !allowed q || reject q) (B/b) e (B+1) lo else
    walk (fun p => next u (p+1) (b*p^e)) (B/b) (e+needed u) (B+1) lo
def tree (B : ℕ) (allowed reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, lo, b => known 0 t lo b || (decide (t=1) && reject b)
  | depth+1, t, lo, b => known (depth+1) t lo b ||
    (if t=1 then reject b else (fastChoices t).all fun d =>
      branch B allowed reject (tree B allowed reject known depth) t lo b d)
def empty (_ _ _ _ : ℕ) : Bool := false
private theorem count_pos {lo t n : ℕ} (c : DivisorChain lo t n) : 0<t := by
  induction c with
  | one => decide
  | step hp hl he tail ih => exact Nat.mul_pos (by omega) ih
private theorem tail_one {lo t n : ℕ} (c : DivisorChain lo t n) (ht : t=1) : n=1 := by
  cases c with
  | one => rfl
  | @step lo p e t u hp hl he tail =>
    have := count_pos tail
    have := Nat.mul_le_mul_left (e+1) this
    omega
theorem tree_sound (B : ℕ) (allowed reject : ℕ → Bool) (depth t lo n b : ℕ)
    (hb : 0<b) (c : DivisorChain lo t n) (bound : b*n≤B) (valid : allowed (b*n)=true)
    (h : tree B allowed reject empty depth t lo b=true) : reject (b*n)=true := by
  induction depth generalizing t lo n b with
  | zero =>
    simp only [tree,empty,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
    simpa [tail_one c h.1] using h.2
  | succ depth ih =>
    cases c with
    | one => simpa [tree,empty] using h
    | @step lo p e t u hp hlp he tail =>
      have ht := count_pos tail
      have hne : (e+1)*t ≠ 1 := by
        have := Nat.mul_le_mul_left (e+1) ht
        omega
      simp only [tree,empty,Bool.false_or,if_neg hne,List.all_eq_true] at h
      have br := h (e+1) (mem_fastChoices (e+1) t (by omega) ht)
      have rest : ((e+1)*t)/(e+1)=t := Nat.mul_div_cancel_left _ (by omega)
      have lowerBound : p^(needed t)≤u := (Nat.pow_le_pow_left (by omega : p≤p+1) _).trans
        (tail.rough_power (by omega) (needed_bound t))
      have cap : p^(e+needed t) ≤ B/b := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ b]
        exact (Nat.mul_le_mul_left b (Nat.mul_le_mul_left _ lowerBound)).trans bound
      have pb : p ≤ B := (Nat.le_self_pow (by omega : e+needed t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases hone : t=1
      · have hu := tail_one tail hone
        subst u
        simp only [Nat.mul_one] at bound valid ⊢
        simp only [branch,rest,Nat.add_sub_cancel,if_pos hone] at br
        have last : p^e ≤ B/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using bound)
        have hh := walk_mem _ _ _ _ _ p hp hlp last (by omega) br
        simpa [valid] using hh
      · simp only [branch,rest,Nat.add_sub_cancel,if_neg hone] at br
        have hh := walk_mem _ _ _ _ _ p hp hlp cap (by omega) br
        have next := ih t (p+1) u (b*p^e) (Nat.mul_pos hb (pow_pos hp.pos e)) tail
          (by simpa [Nat.mul_assoc] using bound) (by simpa [Nat.mul_assoc] using valid) hh
        simpa [Nat.mul_assoc] using next
theorem expand (B : ℕ) (allowed reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : ∀ d t lo b, known d t lo b=true → tree B allowed reject empty d t lo b=true)
    (d t lo b : ℕ) (h : tree B allowed reject known d t lo b=true) :
    tree B allowed reject empty d t lo b=true := by
  induction d generalizing t lo b with
  | zero =>
    simp only [tree,Bool.or_eq_true] at h
    simp only [tree,empty,Bool.false_or] at hk ⊢
    exact h.elim (hk _ _ _ _) id
  | succ d ih =>
    simp only [tree,Bool.or_eq_true] at h
    rcases h with hk' | h
    · exact hk _ _ _ _ hk'
    simp only [tree,empty,Bool.false_or]
    by_cases ht : t=1
    · simpa only [if_pos ht] using (show reject b=true by simpa only [if_pos ht] using h)
    · simp only [if_neg ht,List.all_eq_true] at h ⊢
      intro e he
      have hh := h e he
      by_cases hu : t/e=1
      · simpa only [branch,if_pos hu] using hh
      · simp only [branch,if_neg hu] at hh ⊢
        exact walk_mono _ _ (fun p => ih _ _ _) _ _ _ _ hh
end A340230.PrimeScan
end
section
namespace A340230.ReducedRuns
open SquarefulTrees
def reject (f : SquarefulTrees.Family) (K q : ℕ) : Bool := match f with
  | .left => ReducedCheck.alone (q-6) K 6
  | .right => ReducedCheck.alone (q-5) K 5
  | .paired => ReducedCheck.paired (q-6) K
  | .half => ReducedCheck.alone (2*q-6) K 6
def subtree (f : SquarefulTrees.Family) (K : ℕ) (hint : ℕ → ℕ → ℕ → ℕ → Bool) :=
  PrimeScan.tree (bound f) (allowed f) (reject f K) hint
def search (f : SquarefulTrees.Family) (K : ℕ) := subtree f K PrimeScan.empty 12 (divisorCount f K) (lower f) 1
theorem search_sound {f : SquarefulTrees.Family} {K q : ℕ} (hq : 0<q) (small : q≤bound f)
    (ht : q.divisors.card=divisorCount f K) (hlo : ∀ p, p.Prime → p∣q → lower f≤p)
    (hres : allowed f q=true) (checked : search f K=true) : reject f K q=true := by
  have c := divisorChain_of_pos q (lower f) (by omega) hlo
  rw [ht] at c
  simpa using PrimeScan.tree_sound (bound f) (allowed f) (reject f K) 12 (divisorCount f K)
    (lower f) q 1 (by decide) c (by simpa using small) (by simpa using hres) checked
end A340230.ReducedRuns
end
section
namespace A340230.ReducedRuns
open PrimePower
def packedCheck (f : SquarefulTrees.Family) (K : ℕ) (known : ℕ → ℕ → ℕ → ℕ → Bool) (x : ℕ) : Bool :=
  subtree f K known (x%16) (x/16%2048) (x/32768%32768) (x/1073741824)
def hit (atRow index : ℕ → ℕ) (size d t l b : ℕ) : Bool :=
  let i := index b
  let x := atRow i
  decide (i<size) && x%16 == d && x/16%2048 == t && x/32768%32768 == l && x/1073741824 == b
theorem hit_sound (f : SquarefulTrees.Family) (K : ℕ) (atRow index : ℕ → ℕ) (size : ℕ)
    (cert : RowSpan (fun i => packedCheck f K PrimeScan.empty (atRow i)) 0 size)
    (d t l b : ℕ) (h : hit atRow index size d t l b=true) : subtree f K PrimeScan.empty d t l b=true := by
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hi,hd⟩,ht⟩,hl⟩,hb⟩ := h
  have hrow := cert (index b) (by omega) hi
  simpa only [packedCheck,hd,ht,hl,hb] using hrow
end A340230.ReducedRuns
end
namespace A340230.PairedParts
open ReducedRuns OMA.S_oeis_a340230
abbrev B := 213536830506
def primes : List ℕ := [3,5,7,11,13,17,19,23]
def key (ps : List ℕ) (n : ℕ) : ℕ := (ps.map fun p => p ^ n.factorization p).prod
private theorem strip_key {n p : ℕ} (pn : 0 < n) (hp : p.Prime) {ps : List ℕ} (sep : p ∉ ps) :
    let e := n.factorization p
    let u := n / p^e
    key (p::ps) n = p^e * key ps u := by
  let e := n.factorization p
  let u := n / p^e
  have hu : 0 < u := Nat.ordCompl_pos p pn.ne'
  have hm : p^e*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
  change p^e * key ps n = p^e * key ps u
  congr 1
  unfold key
  congr 1
  apply List.map_congr_left
  intro s hs
  have ne : s ≠ p := by intro eq; exact sep (eq ▸ hs)
  have zero : p.factorization s=0 := by
    rw [hp.factorization]
    simp [ne]
  have heq : n.factorization s = u.factorization s := by
    rw [←hm, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu.ne', Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply,zero,smul_zero,zero_add]
  rw [heq]
def sweep (L U : ℕ) (root : ℕ → ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], d, t, b =>
    if L ≤ b ∧ b < U ∧ 3 ∣ b ∧ b*29^(ExactEnumeration.needed t) ≤ B
    then root d t b else true
  | p::ps, d, t, b =>
    if U ≤ b then true else
    (List.range (Nat.log p (B/b) + 1)).all fun e =>
      if e+1 ∣ t then sweep L U root ps (if e=0 then d else d-1) (t/(e+1)) (b*p^e)
      else true
private theorem key_pos (ps : List ℕ) (n : ℕ) (prime : ∀ p∈ps, Nat.Prime p) :
    0 < key ps n := by
  induction ps with
  | nil => simp [key]
  | cons p ps ih =>
    have hp := prime p (by simp)
    have htail := ih (fun q hq => prime q (by simp [hq]))
    change 0 < p^_ * key ps n
    exact Nat.mul_pos (pow_pos hp.pos _) htail
theorem sweep_sound (L U : ℕ) (root : ℕ → ℕ → ℕ → Bool)
    (root_ok : ∀ d t b, root d t b = true → subtree .paired 6 PrimeScan.empty d t 29 b=true)
    (ps : List ℕ) (d t b n : ℕ)
    (distinct : ps.Nodup) (prime : ∀ p∈ps, Nat.Prime p)
    (pn : 0<n) (pb : 0<b) (cnt : n.divisors.card=t)
    (rough : ∀ p, p.Prime → p ∣ n → p∈ps ∨ 29≤p)
    (size : b*n ≤ B) (lower : L ≤ b*key ps n) (upper : b*key ps n < U)
    (three : 3 ∣ b*key ps n) (ok : sweep L U root ps d t b=true) :
    ReducedCheck.paired (b*n-6) 6=true := by
  induction ps generalizing d t b n with
  | nil =>
    have c := divisorChain_of_pos n 29 pn.ne' (by
      intro p hp hd
      simpa using (rough p hp hd))
    rw [cnt] at c
    have pow_le := c.rough_power (by decide) (ExactEnumeration.needed_bound t)
    have l : L ≤ b := by simpa [key] using lower
    have u : b < U := by simpa [key] using upper
    have thr : 3 ∣ b := by simpa [key] using three
    have small := (Nat.mul_le_mul_left b pow_le).trans size
    have atRoot : root d t b = true := by simpa [sweep,l,u,thr,small] using ok
    exact PrimeScan.tree_sound (SquarefulTrees.bound .paired) (SquarefulTrees.allowed .paired)
      (reject .paired 6) d t 29 n b pb c (by simpa [SquarefulTrees.bound] using size)
      (by rfl) (root_ok d t b atRoot)
  | cons p ps ih =>
    have hp := prime p (by simp)
    have dp := List.nodup_cons.mp distinct
    have tailprime : ∀ q∈ps, Nat.Prime q := fun q h => prime q (by simp [h])
    let e := n.factorization p
    let u := n/p^e
    have pu : 0<u := Nat.ordCompl_pos p pn.ne'
    have nu : ¬p∣u := Nat.not_dvd_ordCompl hp pn.ne'
    have prod : p^e*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
    have cp : Nat.Coprime p u := Nat.coprime_ordCompl hp pn.ne'
    have mult := (cp.pow_left e).card_divisors_mul
    rw [prod,cnt,Nat.divisors_prime_pow hp] at mult
    have count : t = (e+1)*u.divisors.card := by simpa using mult
    have dv : e+1 ∣ t := ⟨_,count⟩
    have cc : u.divisors.card=t/(e+1) := by rw [count,Nat.mul_div_cancel_left _ (by omega)]
    have keyeq : b*key (p::ps) n = (b*p^e)*key ps u := by
      rw [strip_key pn hp dp.1, Nat.mul_assoc]
    have live : ¬U≤b := by
      have h := Nat.le_mul_of_pos_right b (key_pos (p::ps) n prime)
      omega
    have npow := (Nat.le_mul_of_pos_right (p^e) pu).trans prod.le
    have bpow : p^e ≤ B/b := (Nat.le_div_iff_mul_le pb).mpr
      (by rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left b npow).trans size)
    have inside : e ∈ List.range (Nat.log p (B/b)+1) := by
      have := Nat.le_log_of_pow_le hp.one_lt bpow
      simp [List.mem_range]; omega
    simp only [sweep,if_neg live,List.all_eq_true] at ok
    have next := ok e inside
    rw [if_pos dv] at next
    have eq : (b*p^e)*u=b*n := by rw [Nat.mul_assoc,prod]
    have a := ih (if e=0 then d else d-1) (t/(e+1)) (b*p^e) u dp.2 tailprime pu
      (Nat.mul_pos pb (pow_pos hp.pos _)) cc (by
        intro v primev hd
        have hn : v ∣ n := prod ▸ dvd_mul_of_dvd_right hd _
        rcases rough v primev hn with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact False.elim (nu (h ▸ hd))
          · exact Or.inl h
        · exact Or.inr h)
      (eq ▸ size) (keyeq ▸ lower) (keyeq ▸ upper) (keyeq ▸ three) next
    simpa only [eq] using a
private theorem root_checks (q : ℕ) (pos : 0 < q) (odd : q%2=1) (h3 : 3∣q)
    (ub : q≤B) (ht : q.divisors.card=384) (L U : ℕ)
    (lo : L ≤ key primes q) (hi : key primes q < U)
    (root : ℕ → ℕ → ℕ → Bool) (root_ok : ∀ d t b, root d t b=true →
       subtree .paired 6 PrimeScan.empty d t 29 b = true)
    (checked : sweep L U root primes 12 384 1=true) :
    ReducedCheck.paired (q-6) 6=true := by
  have pp : ∀ p∈primes, Nat.Prime p := by decide
  have rough : ∀ p, p.Prime → p∣q → p∈primes ∨ 29≤p := by
    intro p hp hd
    by_cases l : p<29
    · have small : ∀ i : Fin 29, i.val.Prime → i.val=2 ∨ i.val∈primes := by decide
      rcases small ⟨p,l⟩ hp with h | h
      · change p=2 at h
        subst p; omega
      · exact Or.inl h
    · exact Or.inr (by omega)
  have e := (show Nat.Prime 3 by decide).factorization_pos_of_dvd pos.ne' h3
  have factor : 3 ∣ key primes q := dvd_mul_of_dvd_left (dvd_pow_self 3 e.ne') _
  simpa using sweep_sound L U root root_ok primes 12 384 1 q (by decide) pp pos (by decide)
    ht rough (by simpa using ub) (by simpa using lo) (by simpa using hi)
    (by simpa using factor) checked
theorem lower_bound (L U : ℕ) (root : ℕ → ℕ → ℕ → Bool)
    (root_ok : ∀ d t b, root d t b=true → subtree .paired 6 PrimeScan.empty d t 29 b=true)
    (checked : sweep L U root primes 12 384 1=true)
    (m : ℕ) (pos : 0 < m)
    (cases : (m%2=1 ∧ m.divisors.card=6 ∧ 3∣m+6 ∧ L≤key primes (m+6) ∧ key primes (m+6)<U) ∨
             (m%2=0 ∧ m.divisors.card=12 ∧ 3∣m+5 ∧ L≤key primes (m+5) ∧ key primes (m+5)<U))
    (good : Good 7 m) : 213536830501 ≤ m := by
  by_contra! small
  rcases cases with ⟨odd,k,h3,lo,hi⟩ | ⟨even,k,h3,lo,hi⟩
  · have h : ∀ i<7,(m+i).divisors.card=2^i*6 := by simpa only [Good,k] using good
    have r := root_checks (m+6) (by omega) (by omega) h3
      (by change m+6≤213536830506; omega) (by simpa using h 6 (by decide))
      L U lo hi _ root_ok checked
    simp [ReducedCheck.paired_left_false pos h] at r
  · have h : ∀ i<7,(m+i).divisors.card=2^i*12 := by simpa only [Good,k] using good
    have r := root_checks (m+5) (by omega) (by omega) h3
      (by change m+5≤213536830506; omega) (by simpa using h 5 (by decide))
      L U lo hi _ root_ok checked
    have eq : m+5-6+1=m := by omega
    have h' : ∀ i<7,(m+5-6+1+i).divisors.card=2^i*(2*6) := by simpa only [eq] using h
    rw [ReducedCheck.paired_right_false h'] at r
    exact Bool.noConfusion r
end A340230.PairedParts
namespace A340230.PairedLeaf
open ReducedRuns PrimePower PairedParts
private def aw0 : Array ℕ := #[0x95e0c8c00f0025, 0x98f1d2c00f0026, 0x9c4a3ac00f0026, 0x9dcccd400f0025, 0xa036e840100025, 0xa37e1640100026, 0xa7118e40100026, 0xa8aec9c0100025, 0xbf3946c0130025, 0xc322e0c0130026, 0xc76788c0130026, 0xc954bf40130025, 0xd3e585c0150025, 0xd83b67c0150026, 0xdcf62fc0150026, 0xde3ba540160025, 0xdf18b840150025, 0xe2c7ab40160026, 0xe7bd8340160026, 0xe9fab4c0160025, 0xf2e7e440180025, 0xf7e03240180026, 0xfd4c2a40180026, 0xffbeadc0180025, 0x111ea42c01b0025, 0x11784fcc01b0026, 0x11da224c01b0026, 0x12064a3401b0025, 0x130eca1401e0025, 0x13729c7401e0026, 0x13b42c0c01f0025, 0x13df81f401e0026]
private def aw1 : Array ℕ := #[0x1410a98c01e0025, 0x141b60ac01f0026, 0x148bf72c01f0026, 0x14bec95401f0025, 0x15a451f40220025, 0x1615ad540220026, 0x169156d40220026, 0x16c928ac0220025, 0x16ef15e40240025, 0x176735c40240026, 0x179477dc0250025, 0x17ea41440240026, 0x180ff9fc0250026, 0x1825683c0240025, 0x1896b67c0250026, 0x18d388040250025, 0x19849dc40280025, 0x1a0a46a40280026, 0x1a9c16240280026, 0x1acf61b402a0025, 0x1adde75c0280025, 0x1b5bcf1402a0026, 0x1bf5009402a0026, 0x1c3a26ec02a0025, 0x1cbf879c02d0025, 0x1d561bbc02d0026, 0x1dfa603c02d0026, 0x1e44864402d0025, 0x1f550f7c0310025, 0x1ff92c9c0310026, 0x209fd36c0330025, 0x20ac351c0310026]
private def aw2 : Array ℕ := #[0x20fd05640310025, 0x214535640340025, 0x214ab50c0330026, 0x21f379440340026, 0x22051f8c0330026, 0x225944f40330025, 0x228ff9540360025, 0x22b194c40340026, 0x230764bc0340025, 0x23355b4c0370025, 0x234501b40360026, 0x23edc5ec0370026, 0x240a7f340360026, 0x2463a44c0360025, 0x24801f3c0390025, 0x24b6f46c0370026, 0x2511c4140370025, 0x253f4e5c0390026, 0x260fdedc0390026, 0x266e03a40390025, 0x2905cd040400025, 0x29dcabe40400026, 0x2a5090f40420025, 0x2ac713640400026, 0x2b2e34540420026, 0x2b30e21c0400025, 0x2c1ffdd40420026, 0x2c40b6dc0450025, 0x2c8d21ac0420025, 0x2ce618d40460025, 0x2d2880fc0450026, 0x2dd145340460026]
private def aw3 : Array ℕ := #[0x2e255d7c0450026, 0x2e9781040450025, 0x2ed1d2b40460026, 0x2f45a0cc0460025, 0x302102ac04b0025, 0x30c664a404c0025, 0x311d1a4c04b0026, 0x31c5de8404c0026, 0x32301ccc04b0026, 0x32ac3fb404b0025, 0x32b68a8c04f0025, 0x32dc920404c0026, 0x335a5f7c04c0025, 0x33c02b2c04f0026, 0x34a6b0740520025, 0x34e1f1ac04f0026, 0x3564bed404f0025, 0x35ba77d40520026, 0x35f174640540025, 0x36e751540520026, 0x370c00440540026, 0x376f1e2c0520025, 0x37e19a4c0570025, 0x38403bc40540026, 0x38cb5dbc0540025, 0x39064cec0570026, 0x39d1c03405a0025, 0x3a459b6c0570026, 0x3a77222c05b0025, 0x3ad5bd140570025, 0x3b00999405a0026, 0x3ba95dcc05b0026]
private def aw4 : Array ℕ := #[0x3c4afb1405a0026, 0x3ce01c6c05a0025, 0x3cf7704c05b0026, 0x3d8e3c3405b0025, 0x3db20c040600025, 0x3e576dfc0610025, 0x3ef532e40600026, 0x3f9df71c0610026, 0x3fa231ec0630025, 0x404793e40640025, 0x4055ba640600026, 0x40ef7f8c0630026, 0x40f4db1c0600025, 0x41022f9c0610026, 0x419843c40640026, 0x41a2fae40610025, 0x425b1a0c0630026, 0x42ff3a740630025, 0x43078f440640026, 0x43ad5a3c0640025, 0x4427dfb406a0025, 0x458cdd1406a0026, 0x47124e9406a0026, 0x47c218ec06a0025, 0x48082b840700025, 0x4952ef740720025, 0x498176640700026, 0x49f8516c0730025, 0x4ad2fed40720026, 0x4b1d0de40700026, 0x4b43155c0750025, 0x4b7bc30c0730026]
private def aw5 : Array ℕ := #[0x4bd6d79c0700025, 0x4c75f8540720026, 0x4ccd4b7c0750026, 0x4d226d8c0730026, 0x4d33172c0720025, 0x4d333b440780025, 0x4dd89d3c0790025, 0x4de136f40730025, 0x4e7b57fc0750026, 0x4ec798240780026, 0x4f3d76840750025, 0x4f705c5c0790026, 0x5080b7a40780026, 0x5113871407e0025, 0x512d2cdc0790026, 0x5147d5dc0780025, 0x51f5f5a40790025, 0x52bc317407e0026, 0x5303acfc0810025, 0x548b76f407e0026, 0x54b67e1c0810026, 0x54f3d2e40840025, 0x555c948c07e0025, 0x5690d69c0810026, 0x56b0cac40840026, 0x56e3f8cc0870025, 0x5766f3e40810025, 0x57895ac40880025, 0x589636440840026, 0x58ab176c0870026, 0x5953dba40880026, 0x5971533c0840025]
private def aw6 : Array ℕ := #[0x597980ac08b0025, 0x5a9b95ec0870026, 0x5ac4449c08d0025, 0x5b480b240880026, 0x5b4e284c08b0026, 0x5b69a69408e0025, 0x5b7bb2940870025, 0x5c29d25c0880025, 0x5c9fb0bc08d0026, 0x5d4874f408e0026, 0x5d4d6acc08b0026, 0x5e3431b408b0025, 0x5ea4906c0930025, 0x5ea6553c08d0026, 0x5f52ca7408e0026, 0x5f90714408d0025, 0x603e910c08e0025, 0x60944a0c0930026, 0x62b1148c0930026, 0x632a3e3409a0025, 0x63a52ff40930025, 0x6475022409c0025, 0x651a641c09d0025, 0x6531a79409a0026, 0x6665280c09f0025, 0x6683300409c0026, 0x672bf43c09d0026, 0x6768491409a0026, 0x68680e6c09a0025, 0x687d7cac09f0026, 0x68c1338409c0026, 0x696da8bc09d0026]
private def aw7 : Array ℕ := #[0x69c44dfc09c0025, 0x6a726dc409d0025, 0x6ac6932c09f0026, 0x6aead5d40a60025, 0x6bcead5409f0025, 0x6cdafbbc0a90025, 0x6d1ada340a60026, 0x6f1526dc0a90026, 0x6f7dc7b40a60026, 0x7015e5940ae0025, 0x70918bcc0a60025, 0x70bb478c0af0025, 0x7183275c0a90026, 0x72060b7c0b10025, 0x7260fbf40ae0026, 0x729beb240a90025, 0x7309c02c0af0026, 0x73f631640b40025, 0x745b489c0b10026, 0x74e171740ae0026, 0x758de6ac0af0026, 0x76028a0c0ae0025, 0x765595440b40026, 0x768bb9440b80025, 0x76b0a9d40af0025, 0x76e6d11c0b10026, 0x780ce9640b10025, 0x787bdf2c0bb0025, 0x78ec30c40b40026, 0x78f8a6240b80026, 0x7a1748bc0b40025, 0x7a6c05140be0025]
private def aw8 : Array ℕ := #[0x7af2f2cc0bb0026, 0x7b9e05a40b80026, 0x7bb6c9040c00025, 0x7ccfc7dc0b80025, 0x7ced3f740be0026, 0x7da3654c0bb0026, 0x7da6eeec0c30025, 0x7e3ec7e40c00026, 0x7eda27340bb0025, 0x7fa8c4f40be0026, 0x80e4868c0be0025]
private def aAt (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 4 then (if j < 2 then (if j < 1 then aw0 else aw1) else (if j < 3 then aw2 else aw3)) else (if j < 6 then (if j < 5 then aw4 else aw5) else (if j < 7 then aw6 else (if j < 8 then aw7 else aw8)))))[i%32]?.getD 0
private def aIx (b : ℕ) : ℕ := (if b < 261479295 then (if b < 139636035 then (if b < 84334635 then (if b < 58483425 then (if b < 50128155 then (if b < 41999265 then (if b < 40970475 then (if b < 40093515 then 0 else 1) else (if b < 41366325 then 2 else 3)) else (if b < 43796025 then (if b < 42858585 then 4 else 5) else (if b < 44219175 then 6 else 7))) else (if b < 55547415 then (if b < 52272675 then (if b < 51153795 then 8 else 9) else (if b < 52777725 then 10 else 11)) else (if b < 57923775 then (if b < 56683935 then 12 else 13) else (if b < 58257045 then 14 else 15)))) else (if b < 71805195 then (if b < 63676305 then (if b < 60749325 then (if b < 59449005 then 16 else 17) else (if b < 61336275 then 18 else 19)) else (if b < 66400425 then (if b < 64979145 then 20 else 21) else (if b < 67041975 then 22 else 23))) else (if b < 79934085 then (if b < 74877075 then (if b < 73274355 then 24 else 25) else (if b < 75600525 then 26 else 27)) else (if b < 82643715 then (if b < 81569565 then 28 else 29) else (if b < 83353725 then 30 else (if b < 84159075 then 31 else 32)))))) else (if b < 109220265 then (if b < 98159985 then (if b < 92629845 then (if b < 87011925 then (if b < 86179275 then 33 else 34) else (if b < 90772605 then 35 else 36)) else (if b < 95570475 then (if b < 94655925 then 37 else 38) else (if b < 96191865 then 39 else 40))) else (if b < 101276175 then (if b < 100307025 then (if b < 98901495 then 41 else 42) else (if b < 100925055 then 43 else 44)) else (if b < 104129025 then (if b < 103132575 then 45 else 46) else (if b < 107030385 then 47 else 48)))) else (if b < 123045615 then (if b < 114750405 then (if b < 112449645 then (if b < 111609225 then 49 else 50) else (if b < 112687575 then 51 else 52)) else (if b < 118393275 then (if b < 117260325 then 53 else 54) else (if b < 120578535 then 55 else 56))) else (if b < 134105895 then (if b < 126951825 then (if b < 125736975 then 57 else 58) else (if b < 131417055 then 59 else 60)) else (if b < 137039175 then (if b < 136836315 then 61 else 62) else (if b < 138363225 then 63 else (if b < 139545945 then 64 else 65))))))) else (if b < 198273075 then (if b < 159643575 then (if b < 147931245 then (if b < 144965205 then (if b < 142690275 then (if b < 142401105 then 66 else 67) else (if b < 144068925 then 68 else 69)) else (if b < 146921775 then (if b < 145515825 then 70 else 71) else (if b < 147674835 then 72 else 73))) else (if b < 153094095 then (if b < 151166925 then (if b < 150696315 then 74 else 75) else (if b < 152627475 then 76 else 77)) else (if b < 155480325 then (if b < 153992475 then 78 else 79) else (if b < 156226455 then 80 else 81)))) else (if b < 185073525 then (if b < 177480765 then (if b < 172061505 then (if b < 161186025 then 82 else 83) else (if b < 175581945 then 84 else 85)) else (if b < 181112085 then (if b < 179422425 then 86 else 87) else (if b < 181155975 then 88 else 89))) else (if b < 189407295 then (if b < 186861675 then (if b < 185609655 then 90 else 91) else (if b < 188319285 then 92 else 93)) else (if b < 193550175 then (if b < 192172365 then 94 else 95) else (if b < 195420225 then 96 else (if b < 196375725 then 97 else 98)))))) else (if b < 230883345 then (if b < 213329025 then (if b < 208762785 then (if b < 204577065 then (if b < 201867435 then 99 else 100) else (if b < 205997715 then 101 else 102)) else (if b < 212537325 then (if b < 210503475 then 103 else 104) else (if b < 212705955 then 105 else 106))) else (if b < 221805675 then (if b < 217057995 then (if b < 215390175 then 107 else 108) else (if b < 220834845 then 109 else 110)) else (if b < 225353205 then (if b < 223948725 then 111 else 112) else (if b < 226254105 then 113 else (if b < 230282325 then 114 else 115))))) else (if b < 245221515 then (if b < 238212975 then (if b < 234382995 then (if b < 232507275 then 116 else 117) else (if b < 235933425 then 118 else 119)) else (if b < 242511885 then (if b < 239178555 then 120 else 121) else (if b < 244410075 then 122 else 123))) else (if b < 252886725 then (if b < 247473765 then (if b < 246771525 then 124 else 125) else (if b < 250238835 then 126 else 127)) else (if b < 255712275 then (if b < 255330075 then 128 else 129) else (if b < 258182925 then 130 else (if b < 258769665 then 131 else 132)))))))) else (if b < 388492335 then (if b < 326510415 then (if b < 291714885 then (if b < 272665575 then (if b < 269608185 then (if b < 266829255 then (if b < 264064185 then 133 else 134) else (if b < 266898555 then 135 else 136)) else (if b < 272359395 then (if b < 269840025 then 137 else 138) else (if b < 272447175 then 139 else 140))) else (if b < 281005725 then (if b < 275300025 then (if b < 275124465 then 141 else 142) else (if b < 278316675 then 143 else 144)) else (if b < 283858575 then (if b < 281142225 then 145 else 146) else (if b < 285865965 then 147 else 148)))) else (if b < 315048825 then (if b < 307543005 then (if b < 300975675 then (if b < 298095525 then 149 else 150) else (if b < 302123745 then 151 else 152)) else (if b < 310252635 then (if b < 308305305 then 153 else 154) else (if b < 313835445 then 155 else 156))) else (if b < 320699925 then (if b < 316600515 then (if b < 315671895 then 157 else 158) else (if b < 318092775 then 159 else 160)) else (if b < 323525475 then (if b < 322130655 then 161 else 162) else (if b < 323798475 then 163 else (if b < 323800785 then 164 else 165)))))) else (if b < 363083175 then (if b < 340478775 then (if b < 332357025 then (if b < 329176575 then (if b < 326651325 then 166 else 167) else (if b < 330425865 then 168 else 169)) else (if b < 337653225 then (if b < 333190935 then 170 else 171) else (if b < 340058565 then 172 else 173))) else (if b < 348187455 then (if b < 343768425 then (if b < 340915575 then 174 else 175) else (if b < 347016285 then 176 else 177)) else (if b < 355311495 then (if b < 354606525 then 178 else 179) else (if b < 356316345 then 180 else (if b < 358032675 then 181 else 182))))) else (if b < 375149775 then (if b < 367154865 then (if b < 364445235 then (if b < 363606705 then 183 else 184) else (if b < 366591225 then 185 else 186)) else (if b < 371901915 then (if b < 371559825 then 187 else 188) else (if b < 374666985 then 189 else 190))) else (if b < 382862025 then (if b < 380036475 then (if b < 375283755 then 191 else 192) else (if b < 380703015 then 193 else 194)) else (if b < 383412645 then (if b < 382962195 then 195 else 196) else (if b < 383708325 then 197 else (if b < 386561175 then 198 else 199))))))) else (if b < 470120805 then (if b < 429476355 then (if b < 403678275 then (if b < 396960795 then (if b < 391338675 then (if b < 391257405 then 200 else 201) else (if b < 395119725 then 202 else 203)) else (if b < 399815325 then (if b < 396989775 then 204 else 205) else (if b < 400825425 then 206 else 207))) else (if b < 417942525 then (if b < 413943075 then (if b < 405082755 then 208 else 209) else (if b < 415928205 then 210 else 211)) else (if b < 424057095 then (if b < 421347465 then 212 else 213) else (if b < 424438245 then 214 else 215)))) else (if b < 443618175 then (if b < 437912475 then (if b < 432733455 then (if b < 429968385 then 216 else 217) else (if b < 433721925 then 218 else 219)) else (if b < 439373025 then (if b < 438263595 then 220 else 221) else (if b < 442198575 then 222 else 223))) else (if b < 452176725 then (if b < 447849675 then (if b < 446471025 then 224 else 225) else (if b < 448443765 then 226 else 227)) else (if b < 457619085 then (if b < 456572655 then 228 else 229) else (if b < 465914295 then 230 else (if b < 467628525 then 231 else 232)))))) else (if b < 503528025 then (if b < 486378585 then (if b < 478249695 then (if b < 472830435 then (if b < 472146675 then 233 else 234) else (if b < 476105175 then 235 else 236)) else (if b < 480705225 then (if b < 479739645 then 237 else 238) else (if b < 482504715 then 239 else 240))) else (if b < 494969475 then (if b < 490232925 then (if b < 488034855 then 241 else 242) else (if b < 493058475 then 243 else 244)) else (if b < 497217105 then (if b < 496330065 then 245 else 246) else (if b < 497822325 then 247 else (if b < 498709575 then 248 else 249))))) else (if b < 518894145 then (if b < 512086575 then (if b < 507186225 then (if b < 505345995 then 250 else 251) else (if b < 507390345 then 252 else 253)) else (if b < 515685555 then (if b < 513474885 then 254 else 255) else (if b < 518488425 then 256 else 257))) else (if b < 527023035 then (if b < 523980765 then (if b < 523497975 then 258 else 259) else (if b < 526965075 then 260 else 261)) else (if b < 532056525 then (if b < 529510905 then 262 else 263) else (if b < 535441725 then 264 else (if b < 540615075 then 265 else 266)))))))))
private def aKnown := hit aAt aIx 267
private def aOK (i : ℕ) := packedCheck .paired 6 PrimeScan.empty (aAt i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah0 : RowSpan aOK 0 4 :=
  rowBlock_sound aOK 4 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah4 : RowSpan aOK 4 8 :=
  rowBlock_sound aOK 4 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah8 : RowSpan aOK 8 12 :=
  rowBlock_sound aOK 4 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah12 : RowSpan aOK 12 16 :=
  rowBlock_sound aOK 4 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah16 : RowSpan aOK 16 20 :=
  rowBlock_sound aOK 4 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah20 : RowSpan aOK 20 24 :=
  rowBlock_sound aOK 4 20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah24 : RowSpan aOK 24 28 :=
  rowBlock_sound aOK 4 24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah28 : RowSpan aOK 28 32 :=
  rowBlock_sound aOK 4 28 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah32 : RowSpan aOK 32 36 :=
  rowBlock_sound aOK 4 32 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah36 : RowSpan aOK 36 40 :=
  rowBlock_sound aOK 4 36 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah40 : RowSpan aOK 40 44 :=
  rowBlock_sound aOK 4 40 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah44 : RowSpan aOK 44 48 :=
  rowBlock_sound aOK 4 44 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah48 : RowSpan aOK 48 52 :=
  rowBlock_sound aOK 4 48 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah52 : RowSpan aOK 52 56 :=
  rowBlock_sound aOK 4 52 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah56 : RowSpan aOK 56 60 :=
  rowBlock_sound aOK 4 56 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah60 : RowSpan aOK 60 64 :=
  rowBlock_sound aOK 4 60 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah64 : RowSpan aOK 64 68 :=
  rowBlock_sound aOK 4 64 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah68 : RowSpan aOK 68 72 :=
  rowBlock_sound aOK 4 68 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah72 : RowSpan aOK 72 76 :=
  rowBlock_sound aOK 4 72 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah76 : RowSpan aOK 76 80 :=
  rowBlock_sound aOK 4 76 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah80 : RowSpan aOK 80 84 :=
  rowBlock_sound aOK 4 80 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah84 : RowSpan aOK 84 88 :=
  rowBlock_sound aOK 4 84 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah88 : RowSpan aOK 88 92 :=
  rowBlock_sound aOK 4 88 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah92 : RowSpan aOK 92 96 :=
  rowBlock_sound aOK 4 92 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah96 : RowSpan aOK 96 100 :=
  rowBlock_sound aOK 4 96 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah100 : RowSpan aOK 100 104 :=
  rowBlock_sound aOK 4 100 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah104 : RowSpan aOK 104 108 :=
  rowBlock_sound aOK 4 104 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah108 : RowSpan aOK 108 112 :=
  rowBlock_sound aOK 4 108 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah112 : RowSpan aOK 112 116 :=
  rowBlock_sound aOK 4 112 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah116 : RowSpan aOK 116 120 :=
  rowBlock_sound aOK 4 116 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah120 : RowSpan aOK 120 124 :=
  rowBlock_sound aOK 4 120 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah124 : RowSpan aOK 124 128 :=
  rowBlock_sound aOK 4 124 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah128 : RowSpan aOK 128 132 :=
  rowBlock_sound aOK 4 128 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah132 : RowSpan aOK 132 136 :=
  rowBlock_sound aOK 4 132 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah136 : RowSpan aOK 136 140 :=
  rowBlock_sound aOK 4 136 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah140 : RowSpan aOK 140 144 :=
  rowBlock_sound aOK 4 140 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah144 : RowSpan aOK 144 148 :=
  rowBlock_sound aOK 4 144 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah148 : RowSpan aOK 148 152 :=
  rowBlock_sound aOK 4 148 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah152 : RowSpan aOK 152 156 :=
  rowBlock_sound aOK 4 152 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah156 : RowSpan aOK 156 160 :=
  rowBlock_sound aOK 4 156 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah160 : RowSpan aOK 160 164 :=
  rowBlock_sound aOK 4 160 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah164 : RowSpan aOK 164 168 :=
  rowBlock_sound aOK 4 164 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah168 : RowSpan aOK 168 172 :=
  rowBlock_sound aOK 4 168 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah172 : RowSpan aOK 172 176 :=
  rowBlock_sound aOK 4 172 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah176 : RowSpan aOK 176 180 :=
  rowBlock_sound aOK 4 176 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah180 : RowSpan aOK 180 184 :=
  rowBlock_sound aOK 4 180 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah184 : RowSpan aOK 184 188 :=
  rowBlock_sound aOK 4 184 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah188 : RowSpan aOK 188 192 :=
  rowBlock_sound aOK 4 188 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah192 : RowSpan aOK 192 196 :=
  rowBlock_sound aOK 4 192 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah196 : RowSpan aOK 196 200 :=
  rowBlock_sound aOK 4 196 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah200 : RowSpan aOK 200 204 :=
  rowBlock_sound aOK 4 200 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah204 : RowSpan aOK 204 208 :=
  rowBlock_sound aOK 4 204 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah208 : RowSpan aOK 208 212 :=
  rowBlock_sound aOK 4 208 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah212 : RowSpan aOK 212 216 :=
  rowBlock_sound aOK 4 212 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah216 : RowSpan aOK 216 220 :=
  rowBlock_sound aOK 4 216 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah220 : RowSpan aOK 220 224 :=
  rowBlock_sound aOK 4 220 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah224 : RowSpan aOK 224 228 :=
  rowBlock_sound aOK 4 224 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah228 : RowSpan aOK 228 232 :=
  rowBlock_sound aOK 4 228 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah232 : RowSpan aOK 232 236 :=
  rowBlock_sound aOK 4 232 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah236 : RowSpan aOK 236 240 :=
  rowBlock_sound aOK 4 236 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah240 : RowSpan aOK 240 244 :=
  rowBlock_sound aOK 4 240 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah244 : RowSpan aOK 244 248 :=
  rowBlock_sound aOK 4 244 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah248 : RowSpan aOK 248 252 :=
  rowBlock_sound aOK 4 248 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah252 : RowSpan aOK 252 256 :=
  rowBlock_sound aOK 4 252 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah256 : RowSpan aOK 256 260 :=
  rowBlock_sound aOK 4 256 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah260 : RowSpan aOK 260 264 :=
  rowBlock_sound aOK 4 260 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah264 : RowSpan aOK 264 267 :=
  rowBlock_sound aOK 3 264 (by decide +kernel)
private theorem aAll : RowSpan aOK 0 267 := (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah0 ah4) (RowSpan.join ah8 ah12)) (RowSpan.join (RowSpan.join ah16 ah20) (RowSpan.join ah24 ah28))) (RowSpan.join (RowSpan.join (RowSpan.join ah32 ah36) (RowSpan.join ah40 ah44)) (RowSpan.join (RowSpan.join ah48 ah52) (RowSpan.join ah56 ah60)))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah64 ah68) (RowSpan.join ah72 ah76)) (RowSpan.join (RowSpan.join ah80 ah84) (RowSpan.join ah88 ah92))) (RowSpan.join (RowSpan.join (RowSpan.join ah96 ah100) (RowSpan.join ah104 ah108)) (RowSpan.join (RowSpan.join ah112 ah116) (RowSpan.join ah120 (RowSpan.join ah124 ah128)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah132 ah136) (RowSpan.join ah140 ah144)) (RowSpan.join (RowSpan.join ah148 ah152) (RowSpan.join ah156 ah160))) (RowSpan.join (RowSpan.join (RowSpan.join ah164 ah168) (RowSpan.join ah172 ah176)) (RowSpan.join (RowSpan.join ah180 ah184) (RowSpan.join ah188 (RowSpan.join ah192 ah196))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah200 ah204) (RowSpan.join ah208 ah212)) (RowSpan.join (RowSpan.join ah216 ah220) (RowSpan.join ah224 ah228))) (RowSpan.join (RowSpan.join (RowSpan.join ah232 ah236) (RowSpan.join ah240 ah244)) (RowSpan.join (RowSpan.join ah248 ah252) (RowSpan.join ah256 (RowSpan.join ah260 ah264)))))))
private theorem aSound : ∀ d t l b, aKnown d t l b = true → subtree .paired 6 PrimeScan.empty d t l b=true :=
  hit_sound _ _ aAt aIx 267 aAll
private def rw0 : Array ℕ := #[0x50c1fc00e8089, 0x50d48c00e8068, 0x51525c00e8067, 0x51d34400e8088, 0x52566c00e8088, 0x52b0fc00e8046, 0x52d15400e8088, 0x539e2c00e8087, 0x5414c400e8088, 0x54420c00e8088, 0x54621c00e8047, 0x54b22c00e8087, 0x54c14400e8088, 0x55077c00e8089, 0x55127400e8088, 0x55b2c400e8067, 0x55fdac00e8088, 0x563a9c00e8047, 0x565b6c00e8068, 0x567b9400e8089, 0x5686bc00e8087, 0x57017400e8088, 0x570fe400e8046, 0x57237c00e8088, 0x578c1c00e8089, 0x586b3c00e8066, 0x58c44c00e8068, 0x58f76400e8088]
private def rAt (i : ℕ) : ℕ :=
  let j := i/32
  (rw0)[i%32]?.getD 0
private def rIx (b : ℕ) : ℕ := (if b < 1393821 then (if b < 1369995 then (if b < 1340625 then (if b < 1324323 then 0 else (if b < 1332375 then 1 else 2)) else (if b < 1354815 then (if b < 1349019 then 3 else 4) else (if b < 1356885 then 5 else 6))) else (if b < 1382535 then (if b < 1377585 then 7 else (if b < 1380483 then 8 else 9)) else (if b < 1388625 then (if b < 1387659 then 10 else 11) else (if b < 1393119 then 12 else 13)))) else (if b < 1425501 then (if b < 1412775 then (if b < 1404081 then 14 else (if b < 1408875 then 15 else 16)) else (if b < 1416933 then (if b < 1414875 then 17 else 18) else (if b < 1417647 then 19 else 20))) else (if b < 1434375 then (if b < 1426425 then 21 else (if b < 1427679 then 22 else 23)) else (if b < 1454355 then (if b < 1448655 then 24 else 25) else (if b < 1457625 then 26 else 27)))))
private def rKnown := hit rAt rIx 28
private def rOK (i : ℕ) := packedCheck .paired 6 aKnown (rAt i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh0 : RowSpan rOK 0 2 :=
  rowBlock_sound rOK 2 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh2 : RowSpan rOK 2 4 :=
  rowBlock_sound rOK 2 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh4 : RowSpan rOK 4 6 :=
  rowBlock_sound rOK 2 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh6 : RowSpan rOK 6 8 :=
  rowBlock_sound rOK 2 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh8 : RowSpan rOK 8 10 :=
  rowBlock_sound rOK 2 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh10 : RowSpan rOK 10 12 :=
  rowBlock_sound rOK 2 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh12 : RowSpan rOK 12 14 :=
  rowBlock_sound rOK 2 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh14 : RowSpan rOK 14 16 :=
  rowBlock_sound rOK 2 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh16 : RowSpan rOK 16 18 :=
  rowBlock_sound rOK 2 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh18 : RowSpan rOK 18 20 :=
  rowBlock_sound rOK 2 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh20 : RowSpan rOK 20 22 :=
  rowBlock_sound rOK 2 20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh22 : RowSpan rOK 22 24 :=
  rowBlock_sound rOK 2 22 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh24 : RowSpan rOK 24 26 :=
  rowBlock_sound rOK 2 24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh26 : RowSpan rOK 26 28 :=
  rowBlock_sound rOK 2 26 (by decide +kernel)
private theorem rAll : RowSpan rOK 0 28 := (RowSpan.join (RowSpan.join (RowSpan.join rh0 (RowSpan.join rh2 rh4)) (RowSpan.join (RowSpan.join rh6 rh8) (RowSpan.join rh10 rh12))) (RowSpan.join (RowSpan.join rh14 (RowSpan.join rh16 rh18)) (RowSpan.join (RowSpan.join rh20 rh22) (RowSpan.join rh24 rh26))))
private theorem rSound : ∀ d t l b, rKnown d t l b = true → subtree .paired 6 PrimeScan.empty d t l b=true :=
  hit_sound _ _ rAt rIx 28 (fun k h₀ h₁ => PrimeScan.expand _ _ _ aKnown aSound _ _ _ _ (rAll k h₀ h₁))
private def root (d t b : ℕ) := rKnown d t 29 b
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem covered : sweep 1323135 1461915 root primes 12 384 1=true := by decide +kernel
def finish := lower_bound 1323135 1461915 root (fun d t b => rSound d t 29 b) covered
end A340230.PairedLeaf
theorem sub_H1 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro q m hm cases div lo hi good
  apply A340230.PairedLeaf.finish m hm _ good
  rcases cases with ⟨o,k,rfl⟩ | ⟨e,k,rfl⟩
  · exact Or.inl ⟨o,k,div,lo,hi⟩
  · exact Or.inr ⟨e,k,div,lo,hi⟩
end
section
section
namespace A340230
end A340230
end
section
namespace A340230.PrimePower
end A340230.PrimePower
end
section
namespace A340230.ExactEnumeration
open PrimePower (scan scan_mem)
end A340230.ExactEnumeration
end
section
namespace A340230
instance (b mask : ℕ) : Decidable (Covers b mask) := inferInstanceAs
  (Decidable (∀ p : Fin b, p.val.Prime → p.val ∣ mask))
end A340230
end
section
namespace A340230.RoughSquareBound
open ExactEnumeration (needed needed_bound)
theorem mask_excludes_threeHH2 {n r cut mask : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (rough : ∀ q : ℕ, q.Prime → q ∣ n → r ≤ q) (hs : Squarefree mask)
    (coveredHH2 : ∀ q : ℕ, q.Prime → q ≤ cut → q ∣ mask)
    (small : n < (cut+1)^2 * r^(needed n.divisors.card - 2))
    (hit : n.gcd (((mask%n)*(mask%n))%n) ∣ mask%n) : ¬3 ∣ n.divisors.card := by
  intro three
  obtain ⟨p,hp,ps,bound⟩ := exists_prime_square hn hr rough three
  have ple : p ≤ cut := by
    by_contra! high
    have low := Nat.mul_le_mul_right (r^(needed n.divisors.card-2))
      (Nat.pow_le_pow_left (by omega : cut+1≤p) 2)
    omega
  have pn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans ps
  have pa : p ∣ mask%n := (Nat.dvd_mod_iff pn).mpr (coveredHH2 p hp ple)
  have p2n : p*p ∣ n := by simpa only [pow_two] using ps
  have pg : p*p ∣ n.gcd (((mask%n)*(mask%n))%n) :=
    Nat.dvd_gcd p2n ((Nat.dvd_mod_iff p2n).mpr (mul_dvd_mul pa pa))
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp ((Nat.dvd_mod_iff p2n).mp (pg.trans hit))
end A340230.RoughSquareBound
end
section
namespace A340230.StripCounts
end A340230.StripCounts
end
section
namespace A340230.SmallSquarefreeMasks
end A340230.SmallSquarefreeMasks
namespace A340230.SmallSquarefreeMasks.PeriodicBits
end A340230.SmallSquarefreeMasks.PeriodicBits
namespace A340230.SmallSquarefreeMasks
end A340230.SmallSquarefreeMasks
namespace A340230.SmallSquarefreeMasks
end A340230.SmallSquarefreeMasks
namespace A340230.SmallSquarefreeMasks
end A340230.SmallSquarefreeMasks
namespace A340230.SmallSquarefreeMasks
end A340230.SmallSquarefreeMasks
end
section
namespace A340230.SquarefulExceptions
end A340230.SquarefulExceptions
end
section
namespace A340230.ReducedCheck
open ExactEnumeration
private theorem testMask_falseHH2 {n : ℕ} (hn : n≠0)
    (hr : ∀ p : ℕ, p.Prime → p∣n → 11≤p) (h3 : 3∣n.divisors.card)
    (xs : List (ℕ×ℕ)) (hv : ∀ z∈xs, Valid z) :
    testMask n (11^(needed n.divisors.card-2)) xs=false := by
  induction xs with
  | nil => rfl
  | cons z tail ih =>
    obtain ⟨c,p⟩ := z
    simp only [testMask]
    split
    · rename_i hsmall
      have hrow := hv (c,p) (by simp)
      by_contra! h
      have hd : n.gcd (((p%n)*(p%n))%n)∣p%n := Nat.dvd_of_mod_eq_zero (by simpa using h)
      exact RoughSquareBound.mask_excludes_threeHH2 hn (by decide : 0<11) hr hrow.1 hrow.2 hsmall hd h3
    · exact ih fun r rh => hv r (by simp [rh])
theorem term_falseHH2 {n t : ℕ} (hn : n≠0) (ht : n.divisors.card=t) : term n t=false := by
  obtain ⟨u,v,hs,hu,hv,rough⟩ := StripCounts.strip_sound hn ht
  simp only [term,hs]
  by_cases one : v=1
  · have h1 := (Nat.divisors_card_eq_one_iff u).mp (hv.trans one)
    simp [one,h1]
  · have c := divisorChain_of_pos u 11 (by omega) rough
    have low := c.rough_power (by decide : 0<11) (needed_bound _)
    rw [hv] at low
    simp only [one,beq_iff_eq,if_false,not_lt_of_ge low,decide_false,Bool.false_or]
    by_cases div : 3∣u.divisors.card
    · rw [←hv,testMask_falseHH2 (by omega) rough div rows rows_valid,Bool.and_false]
    · have hmod : v%3≠0 := by simpa [Nat.dvd_iff_mod_eq_zero,hv] using div
      simp [hmod]
private theorem offsets_falseHH2 {m K : ℕ} (hm : 0 < m) (h : ∀ i<7, (m+i).divisors.card=2^i*K)
    (is : List ℕ) (hi : ∀ i∈is, i<7) : runOffsets m K is=false := by
  simp only [runOffsets,List.any_eq_false]
  intro i hmem yes
  simp [term_falseHH2 (by omega : m+i≠0) (h i (hi i hmem))] at yes
theorem alone_falseHH2 {m K : ℕ} (hm : 0 < m) (h : ∀ i<7, (m+i).divisors.card=2^i*K) (skip : ℕ) : alone m K skip=false := by
  have hi (i : ℕ) (hh : i∈[6,5,4,3,2,1,0].filter (·!=skip)) : i<7 := by
    have h1 := (List.mem_filter.mp hh).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h1
    omega
  simp [alone,offsets_falseHH2 hm h _ hi,except_false h]
theorem paired_left_falseHH2 {l K : ℕ} (hl : 0<l) (h : ∀ i<7, (l+i).divisors.card=2^i*K) : paired l K=false := by
  have hi (i : ℕ) (hh : i∈[5,4,3,2,1]) : i<7 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hh; omega
  have start : l.divisors.card=K := by simpa using h 0 (by decide)
  simp [paired,offsets_falseHH2 hl h _ hi,term_falseHH2 (by omega : l≠0) start,except_false h]
theorem paired_right_falseHH2 {l K : ℕ} (h : ∀ i<7, (l+1+i).divisors.card=2^i*(2*K)) : paired l K=false := by
  have common : runOffsets l K [5,4,3,2,1]=false := by
    simp only [runOffsets,List.any_eq_false]
    intro i hi yes
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    have hi1 : 1 ≤ i := by omega
    have eq := h (i-1) (by omega)
    have power : 2^(i-1)*(2*K)=2^i*K := by rw [←Nat.mul_assoc,←Nat.pow_succ,show (i-1).succ=i by omega]
    rw [show l+1+(i-1)=l+i by omega,power] at eq
    simp [term_falseHH2 (by omega : l+i≠0) eq] at yes
  have last : (l+7).divisors.card=128*K := by simpa [Nat.add_assoc,←Nat.mul_assoc] using h 6 (by decide)
  simp [paired,common,term_falseHH2 (by omega : l+7≠0) last,except_false h]
end A340230.ReducedCheck
end
section
namespace A340230.SquarefulTrees
end A340230.SquarefulTrees
end
section
namespace A340230.PrimePower
end A340230.PrimePower
end
section
namespace A340230.PrimeFilter
end A340230.PrimeFilter
end
section
namespace A340230.PrimeGaps
open PrimePower
end A340230.PrimeGaps
end
section
namespace A340230.ExactEnumeration
end A340230.ExactEnumeration
end
section
namespace A340230.PrimeScan
open ExactEnumeration
end A340230.PrimeScan
end
section
namespace A340230.ReducedRuns
open SquarefulTrees
end A340230.ReducedRuns
end
section
namespace A340230.ReducedRuns
open PrimePower
end A340230.ReducedRuns
end
namespace A340230.PairedParts
open ReducedRuns OMA.S_oeis_a340230
def sweepHH2 (L U : ℕ) (rootHH2 : ℕ → ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], d, t, b =>
    if L ≤ b ∧ b < U ∧ 3 ∣ b ∧ b*29^(ExactEnumeration.needed t) ≤ B
    then rootHH2 d t b else true
  | p::ps, d, t, b =>
    if U ≤ b then true else
    (List.range (Nat.log p (B/b) + 1)).all fun e =>
      if e+1 ∣ t then sweepHH2 L U rootHH2 ps (if e=0 then d else d-1) (t/(e+1)) (b*p^e)
      else true
theorem sweep_soundHH2 (L U : ℕ) (rootHH2 : ℕ → ℕ → ℕ → Bool)
    (root_ok : ∀ d t b, rootHH2 d t b = true → subtree .paired 6 PrimeScan.empty d t 29 b=true)
    (ps : List ℕ) (d t b n : ℕ)
    (distinct : ps.Nodup) (prime : ∀ p∈ps, Nat.Prime p)
    (pn : 0<n) (pb : 0<b) (cnt : n.divisors.card=t)
    (rough : ∀ p, p.Prime → p ∣ n → p∈ps ∨ 29≤p)
    (size : b*n ≤ B) (lower : L ≤ b*key ps n) (upper : b*key ps n < U)
    (three : 3 ∣ b*key ps n) (ok : sweepHH2 L U rootHH2 ps d t b=true) :
    ReducedCheck.paired (b*n-6) 6=true := by
  induction ps generalizing d t b n with
  | nil =>
    have c := divisorChain_of_pos n 29 pn.ne' (by
      intro p hp hd
      simpa using (rough p hp hd))
    rw [cnt] at c
    have pow_le := c.rough_power (by decide) (ExactEnumeration.needed_bound t)
    have l : L ≤ b := by simpa [key] using lower
    have u : b < U := by simpa [key] using upper
    have thr : 3 ∣ b := by simpa [key] using three
    have small := (Nat.mul_le_mul_left b pow_le).trans size
    have atRoot : rootHH2 d t b = true := by simpa [sweepHH2,l,u,thr,small] using ok
    exact PrimeScan.tree_sound (SquarefulTrees.bound .paired) (SquarefulTrees.allowed .paired)
      (reject .paired 6) d t 29 n b pb c (by simpa [SquarefulTrees.bound] using size)
      (by rfl) (root_ok d t b atRoot)
  | cons p ps ih =>
    have hp := prime p (by simp)
    have dp := List.nodup_cons.mp distinct
    have tailprime : ∀ q∈ps, Nat.Prime q := fun q h => prime q (by simp [h])
    let e := n.factorization p
    let u := n/p^e
    have pu : 0<u := Nat.ordCompl_pos p pn.ne'
    have nu : ¬p∣u := Nat.not_dvd_ordCompl hp pn.ne'
    have prod : p^e*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
    have cp : Nat.Coprime p u := Nat.coprime_ordCompl hp pn.ne'
    have mult := (cp.pow_left e).card_divisors_mul
    rw [prod,cnt,Nat.divisors_prime_pow hp] at mult
    have count : t = (e+1)*u.divisors.card := by simpa using mult
    have dv : e+1 ∣ t := ⟨_,count⟩
    have cc : u.divisors.card=t/(e+1) := by rw [count,Nat.mul_div_cancel_left _ (by omega)]
    have keyeq : b*key (p::ps) n = (b*p^e)*key ps u := by
      rw [strip_key pn hp dp.1, Nat.mul_assoc]
    have live : ¬U≤b := by
      have h := Nat.le_mul_of_pos_right b (key_pos (p::ps) n prime)
      omega
    have npow := (Nat.le_mul_of_pos_right (p^e) pu).trans prod.le
    have bpow : p^e ≤ B/b := (Nat.le_div_iff_mul_le pb).mpr
      (by rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left b npow).trans size)
    have inside : e ∈ List.range (Nat.log p (B/b)+1) := by
      have := Nat.le_log_of_pow_le hp.one_lt bpow
      simp [List.mem_range]; omega
    simp only [sweepHH2,if_neg live,List.all_eq_true] at ok
    have next := ok e inside
    rw [if_pos dv] at next
    have eq : (b*p^e)*u=b*n := by rw [Nat.mul_assoc,prod]
    have a := ih (if e=0 then d else d-1) (t/(e+1)) (b*p^e) u dp.2 tailprime pu
      (Nat.mul_pos pb (pow_pos hp.pos _)) cc (by
        intro v primev hd
        have hn : v ∣ n := prod ▸ dvd_mul_of_dvd_right hd _
        rcases rough v primev hn with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact False.elim (nu (h ▸ hd))
          · exact Or.inl h
        · exact Or.inr h)
      (eq ▸ size) (keyeq ▸ lower) (keyeq ▸ upper) (keyeq ▸ three) next
    simpa only [eq] using a
private theorem root_checksHH2 (q : ℕ) (pos : 0 < q) (odd : q%2=1) (h3 : 3∣q)
    (ub : q≤B) (ht : q.divisors.card=384) (L U : ℕ)
    (lo : L ≤ key primes q) (hi : key primes q < U)
    (rootHH2 : ℕ → ℕ → ℕ → Bool) (root_ok : ∀ d t b, rootHH2 d t b=true →
       subtree .paired 6 PrimeScan.empty d t 29 b = true)
    (checked : sweepHH2 L U rootHH2 primes 12 384 1=true) :
    ReducedCheck.paired (q-6) 6=true := by
  have pp : ∀ p∈primes, Nat.Prime p := by decide
  have rough : ∀ p, p.Prime → p∣q → p∈primes ∨ 29≤p := by
    intro p hp hd
    by_cases l : p<29
    · have small : ∀ i : Fin 29, i.val.Prime → i.val=2 ∨ i.val∈primes := by decide
      rcases small ⟨p,l⟩ hp with h | h
      · change p=2 at h
        subst p; omega
      · exact Or.inl h
    · exact Or.inr (by omega)
  have e := (show Nat.Prime 3 by decide).factorization_pos_of_dvd pos.ne' h3
  have factor : 3 ∣ key primes q := dvd_mul_of_dvd_left (dvd_pow_self 3 e.ne') _
  simpa using sweep_soundHH2 L U rootHH2 root_ok primes 12 384 1 q (by decide) pp pos (by decide)
    ht rough (by simpa using ub) (by simpa using lo) (by simpa using hi)
    (by simpa using factor) checked
theorem lower_boundHH2 (L U : ℕ) (rootHH2 : ℕ → ℕ → ℕ → Bool)
    (root_ok : ∀ d t b, rootHH2 d t b=true → subtree .paired 6 PrimeScan.empty d t 29 b=true)
    (checked : sweepHH2 L U rootHH2 primes 12 384 1=true)
    (m : ℕ) (pos : 0 < m)
    (cases : (m%2=1 ∧ m.divisors.card=6 ∧ 3∣m+6 ∧ L≤key primes (m+6) ∧ key primes (m+6)<U) ∨
             (m%2=0 ∧ m.divisors.card=12 ∧ 3∣m+5 ∧ L≤key primes (m+5) ∧ key primes (m+5)<U))
    (good : Good 7 m) : 213536830501 ≤ m := by
  by_contra! small
  rcases cases with ⟨odd,k,h3,lo,hi⟩ | ⟨even,k,h3,lo,hi⟩
  · have h : ∀ i<7,(m+i).divisors.card=2^i*6 := by simpa only [Good,k] using good
    have r := root_checksHH2 (m+6) (by omega) (by omega) h3
      (by change m+6≤213536830506; omega) (by simpa using h 6 (by decide))
      L U lo hi _ root_ok checked
    simp [ReducedCheck.paired_left_falseHH2 pos h] at r
  · have h : ∀ i<7,(m+i).divisors.card=2^i*12 := by simpa only [Good,k] using good
    have r := root_checksHH2 (m+5) (by omega) (by omega) h3
      (by change m+5≤213536830506; omega) (by simpa using h 5 (by decide))
      L U lo hi _ root_ok checked
    have eq : m+5-6+1=m := by omega
    have h' : ∀ i<7,(m+5-6+1+i).divisors.card=2^i*(2*6) := by simpa only [eq] using h
    rw [ReducedCheck.paired_right_falseHH2 h'] at r
    exact Bool.noConfusion r
end A340230.PairedParts
namespace A340230.PairedLeaf
open ReducedRuns PrimePower PairedParts
private def aw0HH2 : Array ℕ := #[0xa1b9e3c00f0026, 0xa2e933400f0026, 0xa471b8400f0026, 0xa782c2400f0025, 0xa8d5c0c00f0026, 0xace13140100026, 0xae256bc0100026, 0xafc902c0100026, 0xb31030c0100025, 0xb47a9040100026, 0xce5719c0130026, 0xcfda1540130026, 0xd1cee240130026, 0xd5b87c40130025, 0xd768fec0130026, 0xe4a5b4c0150026, 0xe6528640150026, 0xe87d7740150026, 0xecd35940150025, 0xeeb29dc0150026, 0xefcd0240160026, 0xf18ebec0160026, 0xf3d4c1c0160026, 0xf860c7c0160025, 0xfa576d40160026, 0x1061b9d40180026, 0x108072fc0180026, 0x10a8356c0180026, 0x10f7ba4c0180025, 0x111a10c40180026, 0x1279185c01b0026, 0x129bbd9401b0026]
private def aw1HH2 : Array ℕ := #[0x12c8936401b0026, 0x13223f0401b0025, 0x1348f7ac01b0026, 0x149076e401e0026, 0x14b7082c01e0026, 0x14e8f15c01e0026, 0x1542ebbc01f0026, 0x154cc3bc01e0025, 0x156acbb401f0026, 0x1577de9401e0026, 0x159e660401f0026, 0x16059aa401f0025, 0x16322b8c01f0026, 0x175a4a440220026, 0x1786164c0220026, 0x17bec3fc0220026, 0x18301f5c0220025, 0x186112740220026, 0x18bf33f40240026, 0x18ed9d5c0240026, 0x1929ad4c0240026, 0x1971a8cc0250026, 0x19a160e40250026, 0x19a1cd2c0240025, 0x19d5ac640240026, 0x19df21f40250026, 0x1a5aa4140250025, 0x1a8ff95c0250026, 0x1b8907540280026, 0x1bbcab7c0280026, 0x1bff7fec0280026, 0x1c8528cc0280025]
private def aw2HH2 : Array ℕ := #[0x1cbee0440280026, 0x1cedf10402a0026, 0x1d24328c02a0026, 0x1d6a693c02a0026, 0x1df6d69c02a0025, 0x1e337a3402a0026, 0x1f054f8c02d0026, 0x1f3f7d2402d0026, 0x1f8ac73402d0026, 0x20215b5402d0025, 0x2062611c02d0026, 0x21cf22ec0310026, 0x220e8b440310026, 0x226099d40310026, 0x2304b6f40310025, 0x23340c9c0330026, 0x234b94fc0310026, 0x237612540330026, 0x23cb83240330026, 0x23e681740340026, 0x2429d5dc0340026, 0x247664c40330025, 0x2480f7cc0340026, 0x24c02eec0330026, 0x252f3bac0340025, 0x254b6b240360026, 0x257a7be40340026, 0x25915cec0360026, 0x25ebe11c0360026, 0x25fddffc0370026, 0x264520740370026, 0x26a0e97c0360025]
private def aw3HH2 : Array ℕ := #[0x26a155c40370026, 0x26ef15d40360026, 0x2759c0640370025, 0x2762c9ac0390026, 0x27a962cc0370026, 0x27aca7840390026, 0x280c3f140390026, 0x28cb6e340390025, 0x291dfcbc0390026, 0x2c43fb940400026, 0x2c97003c0400026, 0x2d026fac0400026, 0x2da8e5440420026, 0x2dd94e8c0400025, 0x2dfe874c0420026, 0x2e3617840400026, 0x2e6d58fc0420026, 0x2f4afc5c0420025, 0x2faab1740420026, 0x2fc043cc0450026, 0x3019d1e40450026, 0x3072b8a40460026, 0x308db6f40450026, 0x30cd956c0460026, 0x31432b9c0460026, 0x317581140450025, 0x31d9985c0450026, 0x322e57fc0460025, 0x3293e5540460026, 0x33ef00dc04b0026, 0x3450671404b0026, 0x34a175b404c0026]
private def aw4HH2 : Array ℕ := #[0x34ce72e404b0026, 0x35042a9c04c0026, 0x3583e78c04c0026, 0x35ca8a8404b0025, 0x3637662c04b0026, 0x3683616c04c0025, 0x36b8d43c04f0026, 0x36f1b32404c0026, 0x371f753404f0026, 0x37a4458404f0026, 0x38ade62404f0025, 0x38d032c40520026, 0x39209a0c04f0026, 0x393abfcc0520026, 0x39c4a37c0520026, 0x3a351c740540026, 0x3aa246dc0540026, 0x3ad86adc0520025, 0x3b2f8ccc0540026, 0x3b4f80f40520026, 0x3c4a18ac0540025, 0x3c4c7afc0570026, 0x3cbd91740570026, 0x3cc41ae40540026, 0x3d4feac40570026, 0x3e63d98405a0026, 0x3e749d640570025, 0x3ed8dc0c05a0026, 0x3ef301cc0570026, 0x3f164e5c05b0026, 0x3f7048bc05a0026, 0x3f8c9f9405b0026]
private def aw5HH2 : Array ℕ := #[0x4025bd6405b0026, 0x409f221c05a0025, 0x4121e8b405a0026, 0x4157f90405b0025, 0x41dc35ac05b0026, 0x429296940600026, 0x430f713c0600026, 0x43450b6c0610026, 0x43b104ac0600026, 0x43c334c40610026, 0x446679540610026, 0x44a9f51c0630026, 0x44f42b8c0600025, 0x452abbd40630026, 0x455c69f40640026, 0x457fb6840600026, 0x45ad02740610025, 0x45d162a40630026, 0x45de7f5c0640026, 0x463a037c0610026, 0x4686d74c0640026, 0x471eb0440630025, 0x47ae9d6c0630026, 0x47d7872c0640025, 0x4868ea640640026, 0x498b270406a0026, 0x4a15148c06a0026, 0x4ac7933c06a0026, 0x4c2c909c06a0025, 0x4cc6b83406a0026, 0x4db9e4140700026, 0x4e4ba9bc0700026]
private def aw6HH2 : Array ℕ := #[0x4f084f2c0700026, 0x4f1ecdc40720026, 0x4fb330cc0720026, 0x4fd1429c0730026, 0x5066f4540730026, 0x5073387c0720026, 0x50819a0c0700025, 0x512486040700026, 0x5128ad240730026, 0x51362c4c0750026, 0x51ce7b640750026, 0x51f347dc0720025, 0x529396740750026, 0x52991ff40720026, 0x52ac1ec40730025, 0x534d8ad40780026, 0x53536cec0730026, 0x53e9c5fc0780026, 0x53ffffac0790026, 0x541dcc940750025, 0x549d89840790026, 0x54b3f46c0780026, 0x54c806dc0750026, 0x556969140790026, 0x5648514c0780025, 0x56f6edc40780026, 0x570128340790025, 0x577c47e407e0026, 0x57b13abc0790026, 0x58205b2c07e0026, 0x58f4b05c07e0026, 0x5993a66c0810026]
private def aw7HH2 : Array ℕ := #[0x5a3ba5c40810026, 0x5a9d5abc07e0025, 0x5b150e540810026, 0x5b54bb9407e0026, 0x5bab04f40840026, 0x5c56f05c0840026, 0x5cc7df740810025, 0x5d356c4c0840026, 0x5d83a27c0810026, 0x5dc2637c0870026, 0x5e723af40870026, 0x5e74d8540880026, 0x5ef2642c0840025, 0x5f25fe7c0880026, 0x5f55ca440870026, 0x5fb289640840026, 0x600b3eec0880026, 0x608c36dc08b0026, 0x611ce8e40870025, 0x6141491408b0026, 0x61d5bfcc0880025, 0x61e1704c0870026, 0x61f1208c08d0026, 0x622b9ce408b0026, 0x629bbd440880026, 0x62a3956408e0026, 0x62a8d02408d0026, 0x635c93ac08e0026, 0x6396863408d0026, 0x6400448408b0025, 0x644bfadc08e0026, 0x64caa42c08b0026]
private def aw8HH2 : Array ℕ := #[0x6571f25408d0025, 0x661fdd9c0930026, 0x662ac93c08e0025, 0x663f3e1c08d0026, 0x66df65540930026, 0x66f98b1408e0026, 0x67d742240930026, 0x69c6fbc40930025, 0x6a9d0bec0930026, 0x6b010f8409a0026, 0x6bc9be0c09a0026, 0x6c65f93409c0026, 0x6ccd72bc09a0026, 0x6d186e0c09d0026, 0x6d31451c09c0026, 0x6de508a409d0026, 0x6e385c0c09c0026, 0x6e7d57bc09f0026, 0x6ed4dc1c09a0025, 0x6eedd0b409d0026, 0x6f4c8fb409f0026, 0x6fb526b409a0026, 0x704689ec09c0025, 0x7058ba0409f0026, 0x70ff60d409d0025, 0x7129c0a409c0026, 0x71e40d9c09d0026, 0x72710ea409f0025, 0x7358a78c09f0026, 0x735e89a40a60026, 0x7436e86c0a60026, 0x754eea9c0a60026]
private def aw9 : Array ℕ := #[0x7575e82c0a90026, 0x765233040a90026, 0x776f48940a90026, 0x777eeefc0a60025, 0x7870c2540a60026, 0x78f230640ae0026, 0x79a4a53c0af0026, 0x79a973b40a90025, 0x79d504ac0ae0026, 0x7a88c8340af0026, 0x7a9fa93c0a90026, 0x7afa8fdc0ae0026, 0x7b098eec0b10026, 0x7bb004840af0026, 0x7bf04f440b10026, 0x7d1aedd40b10026, 0x7d20ed740b40026, 0x7d45a63c0ae0025, 0x7dfe7d240af0025, 0x7e0b99dc0b40026, 0x7e432a140ae0026, 0x7efd770c0af0026, 0x7f3b4bcc0b40026, 0x7f702af40b10025, 0x7feac0d40b80026, 0x807210fc0b10026, 0x80daa7fc0b80026, 0x819aafac0b40025, 0x82021f5c0bb0026, 0x82111e6c0b80026, 0x82a0f7e40b40026, 0x82f5f2940bb0026]
private def aw10 : Array ℕ := #[0x84317c640bb0026, 0x847e0b4c0b80025, 0x858a2bc40b80026]
private def aAtHH2 (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 5 then (if j < 2 then (if j < 1 then aw0HH2 else aw1HH2) else (if j < 3 then aw2HH2 else (if j < 4 then aw3HH2 else aw4HH2))) else (if j < 8 then (if j < 6 then aw5HH2 else (if j < 7 then aw6HH2 else aw7HH2)) else (if j < 9 then aw8HH2 else (if j < 10 then aw9 else aw10)))))[i%32]?.getD 0
private def aIxHH2 (b : ℕ) : ℕ := (if b < 271042695 then (if b < 148038975 then (if b < 89830125 then (if b < 62862345 then (if b < 54090855 then (if b < 45319365 then (if b < 43108065 then (if b < 42706125 then 0 else 1) else (if b < 43911945 then 2 else (if b < 44259075 then 3 else 4))) else (if b < 46081035 then (if b < 45651375 then 5 else 6) else (if b < 46940355 then 7 else (if b < 47311425 then 8 else 9)))) else (if b < 59938515 then (if b < 54999945 then (if b < 54487125 then 10 else 11) else (if b < 56025585 then 12 else (if b < 56468475 then 13 else 14))) else (if b < 60945885 then (if b < 60377625 then 15 else 16) else (if b < 62082405 then 17 else (if b < 62573175 then 18 else 19))))) else (if b < 77481495 then (if b < 68710005 then (if b < 63918855 then (if b < 63322875 then 20 else 21) else (if b < 65110815 then 22 else (if b < 65625525 then 23 else 24))) else (if b < 69864795 then (if b < 69213375 then 25 else 26) else (if b < 71167635 then 27 else (if b < 71730225 then 28 else 29)))) else (if b < 86252985 then (if b < 78783705 then (if b < 78049125 then 30 else 31) else (if b < 80252865 then 32 else (if b < 80887275 then 33 else 34))) else (if b < 87702615 then (if b < 86884875 then 35 else 36) else (if b < 89176815 then 37 else (if b < 89338095 then 38 else 39)))))) else (if b < 115491285 then (if b < 103795965 then (if b < 97948305 then (if b < 90675585 then (if b < 90044325 then 40 else 41) else (if b < 92366505 then 42 else (if b < 93096675 then 43 else 44))) else (if b < 99594495 then (if b < 98665875 then 45 else 46) else (if b < 101451735 then 47 else (if b < 102253725 then 48 else 49)))) else (if b < 107508555 then (if b < 105540435 then (if b < 104556375 then 50 else 51) else (if b < 106719795 then 52 else (if b < 107501625 then 53 else 54))) else (if b < 108513405 then (if b < 108358425 then 55 else 56) else (if b < 110536965 then 57 else (if b < 111410775 then 58 else 59))))) else (if b < 130110435 then (if b < 121338945 then (if b < 117432315 then (if b < 116337375 then 60 else 61) else (if b < 119622195 then 62 else (if b < 120567825 then 63 else 64))) else (if b < 123378255 then (if b < 122227875 then 65 else 66) else (if b < 125679015 then 67 else (if b < 126672525 then 68 else 69)))) else (if b < 141805755 then (if b < 132297165 then (if b < 131063625 then 70 else 71) else (if b < 134764245 then 72 else (if b < 135829575 then 73 else 74))) else (if b < 144189045 then (if b < 142844625 then 75 else 76) else (if b < 146877885 then 77 else (if b < 147653415 then 78 else 79))))))) else (if b < 206621415 then (if b < 166353075 then (if b < 157196025 then (if b < 152934705 then (if b < 150134985 then (if b < 148735125 then 80 else 81) else (if b < 150577245 then 82 else (if b < 151680375 then 83 else 84))) else (if b < 154143675 then (if b < 153107955 then 85 else 86) else (if b < 155963115 then 87 else (if b < 156424905 then 88 else 89)))) else (if b < 162019935 then (if b < 159053895 then (if b < 157570875 then 90 else 91) else (if b < 159348735 then 92 else (if b < 160516125 then 93 else 94))) else (if b < 163300725 then (if b < 162026865 then 95 else 96) else (if b < 165048345 then 97 else (if b < 165196395 then 98 else 99))))) else (if b < 192913875 then (if b < 185663205 then (if b < 167972805 then (if b < 166406625 then 100 else 101) else (if b < 171105165 then 102 else (if b < 172457775 then 103 else 104))) else (if b < 188783595 then (if b < 187023375 then 105 else 106) else (if b < 191510865 then 107 else (if b < 192304035 then 108 else 109)))) else (if b < 200282355 then (if b < 194729535 then (if b < 193824225 then 110 else 111) else (if b < 198360855 then 112 else (if b < 199928925 then 113 else 114))) else (if b < 203206185 then (if b < 201749625 then 115 else 116) else (if b < 203648445 then 117 else (if b < 204694875 then 118 else 119)))))) else (if b < 239609475 then (if b < 224459235 then (if b < 217825335 then (if b < 209085975 then (if b < 207446085 then 120 else 121) else (if b < 210474495 then 122 else (if b < 212138325 then 123 else 124))) else (if b < 220749165 then (if b < 219421125 then 125 else 126) else (if b < 221486265 then 127 else (if b < 222366375 then 128 else 129)))) else (if b < 230452425 then (if b < 227400075 then (if b < 225616545 then 130 else 131) else (if b < 228644955 then 132 else (if b < 229520655 then 133 else 134))) else (if b < 233378145 then (if b < 231202125 then 135 else 136) else (if b < 237730185 then 137 else (if b < 238292145 then 138 else 139))))) else (if b < 254764125 then (if b < 246815415 then (if b < 242297055 then (if b < 240037875 then 140 else 141) else (if b < 244139805 then 142 else (if b < 245928375 then 143 else 144))) else (if b < 248766525 then (if b < 248242995 then 145 else 146) else (if b < 252872235 then 147 else (if b < 252911295 then 148 else 149)))) else (if b < 263599875 then (if b < 257161905 then (if b < 254871225 then 150 else 151) else (if b < 261682785 then 152 else (if b < 261957465 then 153 else 154))) else (if b < 266080815 then (if b < 264028275 then 155 else (if b < 264606615 then 156 else 157)) else (if b < 266545125 then 158 else (if b < 269053785 then 159 else 160)))))))) else (if b < 407321145 then (if b < 340626195 then (if b < 298298385 then (if b < 287997255 then (if b < 281271375 then (if b < 274071105 then (if b < 273185325 then 161 else 162) else (if b < 276237675 then 163 else (if b < 279225765 then 164 else 165))) else (if b < 283918635 then (if b < 282149595 then 166 else 167) else (if b < 284216625 then 168 else (if b < 286891605 then 169 else 170)))) else (if b < 292241565 then (if b < 290107125 then (if b < 289213155 then 171 else 172) else (if b < 290921085 then 173 else (if b < 291499425 then 174 else 175))) else (if b < 293052375 then (if b < 292837545 then 176 else 177) else (if b < 294551775 then 178 else (if b < 295810515 then 179 else 180))))) else (if b < 328395375 then (if b < 310723875 then (if b < 301326795 then (if b < 300656475 then 181 else 182) else (if b < 303708825 then 183 else (if b < 308464065 then 184 else 185))) else (if b < 319497255 then (if b < 313648335 then 186 else 187) else (if b < 322022925 then 188 else (if b < 326007045 then 189 else 190)))) else (if b < 337231125 then (if b < 331854705 then (if b < 331486155 then 191 else 192) else (if b < 334285875 then 193 else (if b < 334778535 then 194 else 195))) else (if b < 337667715 then (if b < 337432095 then 196 else 197) else (if b < 340337025 then 198 else (if b < 340405065 then 199 else 200)))))) else (if b < 369628875 then (if b < 352809765 then (if b < 346752945 then (if b < 343724535 then (if b < 343121625 then 201 else 202) else (if b < 346351005 then 203 else (if b < 346441725 then 204 else 205))) else (if b < 349494075 then (if b < 349397685 then 206 else 207) else (if b < 351957375 then 208 else (if b < 352321515 then 209 else 210)))) else (if b < 361894995 then (if b < 355269915 then (if b < 354902625 then 211 else 212) else (if b < 355598775 then 213 else (if b < 358242885 then 214 else 215))) else (if b < 364923405 then (if b < 364755825 then 216 else 217) else (if b < 366940665 then 218 else (if b < 367808175 then 219 else 220))))) else (if b < 390945555 then (if b < 382026645 then (if b < 375712155 then (if b < 373107735 then 221 else 222) else (if b < 378464625 then 223 else (if b < 380065455 then 224 else 225))) else (if b < 384483645 then (if b < 383069925 then 226 else 227) else (if b < 387300375 then 228 else (if b < 389150685 then 229 else 230)))) else (if b < 398235915 then (if b < 393255135 then (if b < 392226975 then 231 else 232) else (if b < 396136125 then 233 else (if b < 396178965 then 234 else 235))) else (if b < 401384025 then (if b < 399081375 then 236 else (if b < 399864465 then 237 else 238)) else (if b < 402837435 then 239 else (if b < 404950455 then 240 else 241))))))) else (if b < 477692775 then (if b < 435540105 then (if b < 417702285 then (if b < 411756345 then (if b < 410349555 then (if b < 407917125 then 242 else 243) else (if b < 410541075 then 244 else (if b < 410798115 then 245 else 246))) else (if b < 413721945 then (if b < 413593425 then 247 else 248) else (if b < 413807625 then 249 else (if b < 416752875 then 250 else 251)))) else (if b < 428341095 then (if b < 420675255 then (if b < 419434785 then 252 else 253) else (if b < 422750475 then 254 else (if b < 425491605 then 255 else 256))) else (if b < 428855175 then (if b < 428520015 then 257 else 258) else (if b < 431479125 then 259 else (if b < 431907525 then 260 else 261))))) else (if b < 462296835 then (if b < 454655565 then (if b < 447169275 then (if b < 443662065 then 262 else 263) else (if b < 448807905 then 264 else (if b < 452095875 then 265 else 266))) else (if b < 457579395 then (if b < 456350895 then 267 else 268) else (if b < 457986375 then 269 else (if b < 460931625 then 270 else 271)))) else (if b < 468535725 then (if b < 464860935 then (if b < 463427055 then 272 else 273) else (if b < 465269805 then 274 else (if b < 466822125 then 275 else 276))) else (if b < 471215745 then (if b < 470917755 then 277 else 278) else (if b < 473946165 then 279 else (if b < 474640425 then 280 else 281)))))) else (if b < 519836625 then (if b < 505163925 then (if b < 492026535 then (if b < 483797475 then (if b < 480002985 then 282 else 283) else (if b < 483893865 then 284 else (if b < 487438875 then 285 else 286))) else (if b < 496274625 then (if b < 492665355 then 287 else 288) else (if b < 500945445 then 289 else (if b < 501201855 then 290 else 291)))) else (if b < 513946125 then (if b < 510208335 then (if b < 507284505 then 292 else 293) else (if b < 510287085 then 294 else (if b < 511000875 then 295 else 296))) else (if b < 515810295 then (if b < 514320975 then 297 else 298) else (if b < 516055995 then 299 else (if b < 518783265 then 300 else 301))))) else (if b < 536522805 then (if b < 528672375 then (if b < 524827485 then (if b < 524729205 then 302 else 303) else (if b < 525429135 then 304 else (if b < 528457545 then 305 else 306))) else (if b < 532635075 then (if b < 529582725 then 307 else 308) else (if b < 533648115 then 309 else (if b < 534514365 then 310 else 311)))) else (if b < 545539995 then (if b < 540453375 then (if b < 538739775 then 312 else 313) else (if b < 543599595 then 314 else (if b < 545294295 then 315 else 316))) else (if b < 554458905 then (if b < 547896825 then 317 else (if b < 549289125 then 318 else 319)) else (if b < 555713235 then 320 else (if b < 560106225 then 321 else 322)))))))))
private def aKnownHH2 := hit aAtHH2 aIxHH2 323
private def aOKHH2 (i : ℕ) := packedCheck .paired 6 PrimeScan.empty (aAtHH2 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah0HH2 : RowSpan aOKHH2 0 4 :=
  rowBlock_sound aOKHH2 4 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah4HH2 : RowSpan aOKHH2 4 8 :=
  rowBlock_sound aOKHH2 4 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah8HH2 : RowSpan aOKHH2 8 12 :=
  rowBlock_sound aOKHH2 4 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah12HH2 : RowSpan aOKHH2 12 16 :=
  rowBlock_sound aOKHH2 4 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah16HH2 : RowSpan aOKHH2 16 20 :=
  rowBlock_sound aOKHH2 4 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah20HH2 : RowSpan aOKHH2 20 24 :=
  rowBlock_sound aOKHH2 4 20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah24HH2 : RowSpan aOKHH2 24 28 :=
  rowBlock_sound aOKHH2 4 24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah28HH2 : RowSpan aOKHH2 28 32 :=
  rowBlock_sound aOKHH2 4 28 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah32HH2 : RowSpan aOKHH2 32 36 :=
  rowBlock_sound aOKHH2 4 32 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah36HH2 : RowSpan aOKHH2 36 40 :=
  rowBlock_sound aOKHH2 4 36 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah40HH2 : RowSpan aOKHH2 40 44 :=
  rowBlock_sound aOKHH2 4 40 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah44HH2 : RowSpan aOKHH2 44 48 :=
  rowBlock_sound aOKHH2 4 44 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah48HH2 : RowSpan aOKHH2 48 52 :=
  rowBlock_sound aOKHH2 4 48 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah52HH2 : RowSpan aOKHH2 52 56 :=
  rowBlock_sound aOKHH2 4 52 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah56HH2 : RowSpan aOKHH2 56 60 :=
  rowBlock_sound aOKHH2 4 56 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah60HH2 : RowSpan aOKHH2 60 64 :=
  rowBlock_sound aOKHH2 4 60 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah64HH2 : RowSpan aOKHH2 64 68 :=
  rowBlock_sound aOKHH2 4 64 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah68HH2 : RowSpan aOKHH2 68 72 :=
  rowBlock_sound aOKHH2 4 68 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah72HH2 : RowSpan aOKHH2 72 76 :=
  rowBlock_sound aOKHH2 4 72 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah76HH2 : RowSpan aOKHH2 76 80 :=
  rowBlock_sound aOKHH2 4 76 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah80HH2 : RowSpan aOKHH2 80 84 :=
  rowBlock_sound aOKHH2 4 80 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah84HH2 : RowSpan aOKHH2 84 88 :=
  rowBlock_sound aOKHH2 4 84 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah88HH2 : RowSpan aOKHH2 88 92 :=
  rowBlock_sound aOKHH2 4 88 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah92HH2 : RowSpan aOKHH2 92 96 :=
  rowBlock_sound aOKHH2 4 92 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah96HH2 : RowSpan aOKHH2 96 100 :=
  rowBlock_sound aOKHH2 4 96 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah100HH2 : RowSpan aOKHH2 100 104 :=
  rowBlock_sound aOKHH2 4 100 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah104HH2 : RowSpan aOKHH2 104 108 :=
  rowBlock_sound aOKHH2 4 104 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah108HH2 : RowSpan aOKHH2 108 112 :=
  rowBlock_sound aOKHH2 4 108 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah112HH2 : RowSpan aOKHH2 112 116 :=
  rowBlock_sound aOKHH2 4 112 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah116HH2 : RowSpan aOKHH2 116 120 :=
  rowBlock_sound aOKHH2 4 116 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah120HH2 : RowSpan aOKHH2 120 124 :=
  rowBlock_sound aOKHH2 4 120 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah124HH2 : RowSpan aOKHH2 124 128 :=
  rowBlock_sound aOKHH2 4 124 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah128HH2 : RowSpan aOKHH2 128 132 :=
  rowBlock_sound aOKHH2 4 128 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah132HH2 : RowSpan aOKHH2 132 136 :=
  rowBlock_sound aOKHH2 4 132 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah136HH2 : RowSpan aOKHH2 136 140 :=
  rowBlock_sound aOKHH2 4 136 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah140HH2 : RowSpan aOKHH2 140 144 :=
  rowBlock_sound aOKHH2 4 140 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah144HH2 : RowSpan aOKHH2 144 148 :=
  rowBlock_sound aOKHH2 4 144 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah148HH2 : RowSpan aOKHH2 148 152 :=
  rowBlock_sound aOKHH2 4 148 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah152HH2 : RowSpan aOKHH2 152 156 :=
  rowBlock_sound aOKHH2 4 152 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah156HH2 : RowSpan aOKHH2 156 160 :=
  rowBlock_sound aOKHH2 4 156 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah160HH2 : RowSpan aOKHH2 160 164 :=
  rowBlock_sound aOKHH2 4 160 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah164HH2 : RowSpan aOKHH2 164 168 :=
  rowBlock_sound aOKHH2 4 164 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah168HH2 : RowSpan aOKHH2 168 172 :=
  rowBlock_sound aOKHH2 4 168 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah172HH2 : RowSpan aOKHH2 172 176 :=
  rowBlock_sound aOKHH2 4 172 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah176HH2 : RowSpan aOKHH2 176 180 :=
  rowBlock_sound aOKHH2 4 176 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah180HH2 : RowSpan aOKHH2 180 184 :=
  rowBlock_sound aOKHH2 4 180 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah184HH2 : RowSpan aOKHH2 184 188 :=
  rowBlock_sound aOKHH2 4 184 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah188HH2 : RowSpan aOKHH2 188 192 :=
  rowBlock_sound aOKHH2 4 188 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah192HH2 : RowSpan aOKHH2 192 196 :=
  rowBlock_sound aOKHH2 4 192 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah196HH2 : RowSpan aOKHH2 196 200 :=
  rowBlock_sound aOKHH2 4 196 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah200HH2 : RowSpan aOKHH2 200 204 :=
  rowBlock_sound aOKHH2 4 200 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah204HH2 : RowSpan aOKHH2 204 208 :=
  rowBlock_sound aOKHH2 4 204 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah208HH2 : RowSpan aOKHH2 208 212 :=
  rowBlock_sound aOKHH2 4 208 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah212HH2 : RowSpan aOKHH2 212 216 :=
  rowBlock_sound aOKHH2 4 212 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah216HH2 : RowSpan aOKHH2 216 220 :=
  rowBlock_sound aOKHH2 4 216 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah220HH2 : RowSpan aOKHH2 220 224 :=
  rowBlock_sound aOKHH2 4 220 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah224HH2 : RowSpan aOKHH2 224 228 :=
  rowBlock_sound aOKHH2 4 224 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah228HH2 : RowSpan aOKHH2 228 232 :=
  rowBlock_sound aOKHH2 4 228 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah232HH2 : RowSpan aOKHH2 232 236 :=
  rowBlock_sound aOKHH2 4 232 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah236HH2 : RowSpan aOKHH2 236 240 :=
  rowBlock_sound aOKHH2 4 236 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah240HH2 : RowSpan aOKHH2 240 244 :=
  rowBlock_sound aOKHH2 4 240 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah244HH2 : RowSpan aOKHH2 244 248 :=
  rowBlock_sound aOKHH2 4 244 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah248HH2 : RowSpan aOKHH2 248 252 :=
  rowBlock_sound aOKHH2 4 248 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah252HH2 : RowSpan aOKHH2 252 256 :=
  rowBlock_sound aOKHH2 4 252 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah256HH2 : RowSpan aOKHH2 256 260 :=
  rowBlock_sound aOKHH2 4 256 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah260HH2 : RowSpan aOKHH2 260 264 :=
  rowBlock_sound aOKHH2 4 260 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah264HH2 : RowSpan aOKHH2 264 268 :=
  rowBlock_sound aOKHH2 4 264 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah268 : RowSpan aOKHH2 268 272 :=
  rowBlock_sound aOKHH2 4 268 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah272 : RowSpan aOKHH2 272 276 :=
  rowBlock_sound aOKHH2 4 272 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah276 : RowSpan aOKHH2 276 280 :=
  rowBlock_sound aOKHH2 4 276 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah280 : RowSpan aOKHH2 280 284 :=
  rowBlock_sound aOKHH2 4 280 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah284 : RowSpan aOKHH2 284 288 :=
  rowBlock_sound aOKHH2 4 284 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah288 : RowSpan aOKHH2 288 292 :=
  rowBlock_sound aOKHH2 4 288 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah292 : RowSpan aOKHH2 292 296 :=
  rowBlock_sound aOKHH2 4 292 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah296 : RowSpan aOKHH2 296 300 :=
  rowBlock_sound aOKHH2 4 296 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah300 : RowSpan aOKHH2 300 304 :=
  rowBlock_sound aOKHH2 4 300 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah304 : RowSpan aOKHH2 304 308 :=
  rowBlock_sound aOKHH2 4 304 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah308 : RowSpan aOKHH2 308 312 :=
  rowBlock_sound aOKHH2 4 308 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah312 : RowSpan aOKHH2 312 316 :=
  rowBlock_sound aOKHH2 4 312 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah316 : RowSpan aOKHH2 316 320 :=
  rowBlock_sound aOKHH2 4 316 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah320 : RowSpan aOKHH2 320 323 :=
  rowBlock_sound aOKHH2 3 320 (by decide +kernel)
private theorem aAllHH2 : RowSpan aOKHH2 0 323 := (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah0HH2 ah4HH2) (RowSpan.join ah8HH2 (RowSpan.join ah12HH2 ah16HH2))) (RowSpan.join (RowSpan.join ah20HH2 ah24HH2) (RowSpan.join ah28HH2 (RowSpan.join ah32HH2 ah36HH2)))) (RowSpan.join (RowSpan.join (RowSpan.join ah40HH2 ah44HH2) (RowSpan.join ah48HH2 (RowSpan.join ah52HH2 ah56HH2))) (RowSpan.join (RowSpan.join ah60HH2 ah64HH2) (RowSpan.join ah68HH2 (RowSpan.join ah72HH2 ah76HH2))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah80HH2 ah84HH2) (RowSpan.join ah88HH2 (RowSpan.join ah92HH2 ah96HH2))) (RowSpan.join (RowSpan.join ah100HH2 ah104HH2) (RowSpan.join ah108HH2 (RowSpan.join ah112HH2 ah116HH2)))) (RowSpan.join (RowSpan.join (RowSpan.join ah120HH2 ah124HH2) (RowSpan.join ah128HH2 (RowSpan.join ah132HH2 ah136HH2))) (RowSpan.join (RowSpan.join ah140HH2 ah144HH2) (RowSpan.join ah148HH2 (RowSpan.join ah152HH2 ah156HH2)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah160HH2 ah164HH2) (RowSpan.join ah168HH2 (RowSpan.join ah172HH2 ah176HH2))) (RowSpan.join (RowSpan.join ah180HH2 ah184HH2) (RowSpan.join ah188HH2 (RowSpan.join ah192HH2 ah196HH2)))) (RowSpan.join (RowSpan.join (RowSpan.join ah200HH2 ah204HH2) (RowSpan.join ah208HH2 (RowSpan.join ah212HH2 ah216HH2))) (RowSpan.join (RowSpan.join ah220HH2 ah224HH2) (RowSpan.join ah228HH2 (RowSpan.join ah232HH2 ah236HH2))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah240HH2 ah244HH2) (RowSpan.join ah248HH2 (RowSpan.join ah252HH2 ah256HH2))) (RowSpan.join (RowSpan.join ah260HH2 ah264HH2) (RowSpan.join ah268 (RowSpan.join ah272 ah276)))) (RowSpan.join (RowSpan.join (RowSpan.join ah280 ah284) (RowSpan.join ah288 (RowSpan.join ah292 ah296))) (RowSpan.join (RowSpan.join ah300 (RowSpan.join ah304 ah308)) (RowSpan.join ah312 (RowSpan.join ah316 ah320)))))))
private theorem aSoundHH2 : ∀ d t l b, aKnownHH2 d t l b = true → subtree .paired 6 PrimeScan.empty d t l b=true :=
  hit_sound _ _ aAtHH2 aIxHH2 323 aAllHH2
private def rw0HH2 : Array ℕ := #[0x593a6c00e8047, 0x59e1c400e8047, 0x59f4e400e8088, 0x5a04ec00e8068, 0x5a837c00e8089, 0x5a911400e8087, 0x5aba5400e8047, 0x5ac0e400e8088, 0x5ae39400e8088, 0x5b647c00e8089, 0x5b7e8c00e8087, 0x5c1ffc00e8088, 0x5c244c00e8067, 0x5c6b7400e8046, 0x5ced6400e8088, 0x5d083400e8087, 0x5d267c00e8047, 0x5db78400e8087, 0x5de4cc00e8067, 0x5e752c00e8088, 0x5ea90400e8087, 0x5f70e400e8068, 0x5f86d400e8089, 0x5fc7cc00e8088, 0x601b8400e8067, 0x60a83c00e8089, 0x60f5ac00e8087]
private def rAtHH2 (i : ℕ) : ℕ :=
  let j := i/32
  (rw0HH2)[i%32]?.getD 0
private def rIxHH2 (b : ℕ) : ℕ := (if b < 1514205 then (if b < 1486485 then (if b < 1474875 then (if b < 1472625 then 0 else (if b < 1473849 then 1 else 2)) else (if b < 1482975 then 3 else (if b < 1483845 then 4 else 5))) else (if b < 1497375 then (if b < 1486905 then 6 else (if b < 1489125 then 7 else 8)) else (if b < 1509375 then (if b < 1499043 then 9 else 10) else (if b < 1509651 then 11 else 12)))) else (if b < 1550913 then (if b < 1526175 then (if b < 1522521 then 13 else (if b < 1524237 then 14 else 15)) else (if b < 1538355 then (if b < 1535457 then 16 else 17) else (if b < 1547595 then 18 else 19))) else (if b < 1569267 then (if b < 1563705 then 20 else (if b < 1565109 then 21 else 22)) else (if b < 1583631 then (if b < 1574625 then 23 else 24) else (if b < 1588587 then 25 else 26)))))
private def rKnownHH2 := hit rAtHH2 rIxHH2 27
private def rOKHH2 (i : ℕ) := packedCheck .paired 6 aKnownHH2 (rAtHH2 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh0HH2 : RowSpan rOKHH2 0 2 :=
  rowBlock_sound rOKHH2 2 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh2HH2 : RowSpan rOKHH2 2 4 :=
  rowBlock_sound rOKHH2 2 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh4HH2 : RowSpan rOKHH2 4 6 :=
  rowBlock_sound rOKHH2 2 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh6HH2 : RowSpan rOKHH2 6 8 :=
  rowBlock_sound rOKHH2 2 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh8HH2 : RowSpan rOKHH2 8 10 :=
  rowBlock_sound rOKHH2 2 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh10HH2 : RowSpan rOKHH2 10 12 :=
  rowBlock_sound rOKHH2 2 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh12HH2 : RowSpan rOKHH2 12 14 :=
  rowBlock_sound rOKHH2 2 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh14HH2 : RowSpan rOKHH2 14 16 :=
  rowBlock_sound rOKHH2 2 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh16HH2 : RowSpan rOKHH2 16 18 :=
  rowBlock_sound rOKHH2 2 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh18HH2 : RowSpan rOKHH2 18 20 :=
  rowBlock_sound rOKHH2 2 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh20HH2 : RowSpan rOKHH2 20 22 :=
  rowBlock_sound rOKHH2 2 20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh22HH2 : RowSpan rOKHH2 22 24 :=
  rowBlock_sound rOKHH2 2 22 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh24HH2 : RowSpan rOKHH2 24 26 :=
  rowBlock_sound rOKHH2 2 24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh26HH2 : RowSpan rOKHH2 26 27 :=
  rowBlock_sound rOKHH2 1 26 (by decide +kernel)
private theorem rAllHH2 : RowSpan rOKHH2 0 27 := (RowSpan.join (RowSpan.join (RowSpan.join rh0HH2 (RowSpan.join rh2HH2 rh4HH2)) (RowSpan.join (RowSpan.join rh6HH2 rh8HH2) (RowSpan.join rh10HH2 rh12HH2))) (RowSpan.join (RowSpan.join rh14HH2 (RowSpan.join rh16HH2 rh18HH2)) (RowSpan.join (RowSpan.join rh20HH2 rh22HH2) (RowSpan.join rh24HH2 rh26HH2))))
private theorem rSoundHH2 : ∀ d t l b, rKnownHH2 d t l b = true → subtree .paired 6 PrimeScan.empty d t l b=true :=
  hit_sound _ _ rAtHH2 rIxHH2 27 (fun k h₀ h₁ => PrimeScan.expand _ _ _ aKnownHH2 aSoundHH2 _ _ _ _ (rAllHH2 k h₀ h₁))
private def rootHH2 (d t b : ℕ) := rKnownHH2 d t 29 b
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem coveredHH2 : sweepHH2 1461915 1590435 rootHH2 primes 12 384 1=true := by decide +kernel
def finishHH2 := lower_boundHH2 1461915 1590435 rootHH2 (fun d t b => rSoundHH2 d t 29 b) coveredHH2
end A340230.PairedLeaf
theorem sub_H2 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro q m hm cases div lo hi good
  apply A340230.PairedLeaf.finishHH2 m hm _ good
  rcases cases with ⟨o,k,rfl⟩ | ⟨e,k,rfl⟩
  · exact Or.inl ⟨o,k,div,lo,hi⟩
  · exact Or.inr ⟨e,k,div,lo,hi⟩
end
section
section
namespace A340230
end A340230
end
section
namespace A340230.PrimePower
end A340230.PrimePower
end
section
namespace A340230.ExactEnumeration
open PrimePower (scan scan_mem)
end A340230.ExactEnumeration
end
section
namespace A340230
instance (b mask : ℕ) : Decidable (Covers b mask) := inferInstanceAs
  (Decidable (∀ p : Fin b, p.val.Prime → p.val ∣ mask))
end A340230
end
section
namespace A340230.RoughSquareBound
open ExactEnumeration (needed needed_bound)
theorem mask_excludes_threeHH3 {n r cut mask : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (rough : ∀ q : ℕ, q.Prime → q ∣ n → r ≤ q) (hs : Squarefree mask)
    (coveredHH3 : ∀ q : ℕ, q.Prime → q ≤ cut → q ∣ mask)
    (small : n < (cut+1)^2 * r^(needed n.divisors.card - 2))
    (hit : n.gcd (((mask%n)*(mask%n))%n) ∣ mask%n) : ¬3 ∣ n.divisors.card := by
  intro three
  obtain ⟨p,hp,ps,bound⟩ := exists_prime_square hn hr rough three
  have ple : p ≤ cut := by
    by_contra! high
    have low := Nat.mul_le_mul_right (r^(needed n.divisors.card-2))
      (Nat.pow_le_pow_left (by omega : cut+1≤p) 2)
    omega
  have pn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans ps
  have pa : p ∣ mask%n := (Nat.dvd_mod_iff pn).mpr (coveredHH3 p hp ple)
  have p2n : p*p ∣ n := by simpa only [pow_two] using ps
  have pg : p*p ∣ n.gcd (((mask%n)*(mask%n))%n) :=
    Nat.dvd_gcd p2n ((Nat.dvd_mod_iff p2n).mpr (mul_dvd_mul pa pa))
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp ((Nat.dvd_mod_iff p2n).mp (pg.trans hit))
end A340230.RoughSquareBound
end
section
namespace A340230.StripCounts
end A340230.StripCounts
end
section
namespace A340230.SmallSquarefreeMasks
end A340230.SmallSquarefreeMasks
namespace A340230.SmallSquarefreeMasks.PeriodicBits
end A340230.SmallSquarefreeMasks.PeriodicBits
namespace A340230.SmallSquarefreeMasks
end A340230.SmallSquarefreeMasks
namespace A340230.SmallSquarefreeMasks
end A340230.SmallSquarefreeMasks
namespace A340230.SmallSquarefreeMasks
end A340230.SmallSquarefreeMasks
namespace A340230.SmallSquarefreeMasks
end A340230.SmallSquarefreeMasks
end
section
namespace A340230.SquarefulExceptions
end A340230.SquarefulExceptions
end
section
namespace A340230.ReducedCheck
open ExactEnumeration
private theorem testMask_falseHH3 {n : ℕ} (hn : n≠0)
    (hr : ∀ p : ℕ, p.Prime → p∣n → 11≤p) (h3 : 3∣n.divisors.card)
    (xs : List (ℕ×ℕ)) (hv : ∀ z∈xs, Valid z) :
    testMask n (11^(needed n.divisors.card-2)) xs=false := by
  induction xs with
  | nil => rfl
  | cons z tail ih =>
    obtain ⟨c,p⟩ := z
    simp only [testMask]
    split
    · rename_i hsmall
      have hrow := hv (c,p) (by simp)
      by_contra! h
      have hd : n.gcd (((p%n)*(p%n))%n)∣p%n := Nat.dvd_of_mod_eq_zero (by simpa using h)
      exact RoughSquareBound.mask_excludes_threeHH3 hn (by decide : 0<11) hr hrow.1 hrow.2 hsmall hd h3
    · exact ih fun r rh => hv r (by simp [rh])
theorem term_falseHH3 {n t : ℕ} (hn : n≠0) (ht : n.divisors.card=t) : term n t=false := by
  obtain ⟨u,v,hs,hu,hv,rough⟩ := StripCounts.strip_sound hn ht
  simp only [term,hs]
  by_cases one : v=1
  · have h1 := (Nat.divisors_card_eq_one_iff u).mp (hv.trans one)
    simp [one,h1]
  · have c := divisorChain_of_pos u 11 (by omega) rough
    have low := c.rough_power (by decide : 0<11) (needed_bound _)
    rw [hv] at low
    simp only [one,beq_iff_eq,if_false,not_lt_of_ge low,decide_false,Bool.false_or]
    by_cases div : 3∣u.divisors.card
    · rw [←hv,testMask_falseHH3 (by omega) rough div rows rows_valid,Bool.and_false]
    · have hmod : v%3≠0 := by simpa [Nat.dvd_iff_mod_eq_zero,hv] using div
      simp [hmod]
private theorem offsets_falseHH3 {m K : ℕ} (hm : 0 < m) (h : ∀ i<7, (m+i).divisors.card=2^i*K)
    (is : List ℕ) (hi : ∀ i∈is, i<7) : runOffsets m K is=false := by
  simp only [runOffsets,List.any_eq_false]
  intro i hmem yes
  simp [term_falseHH3 (by omega : m+i≠0) (h i (hi i hmem))] at yes
theorem alone_falseHH3 {m K : ℕ} (hm : 0 < m) (h : ∀ i<7, (m+i).divisors.card=2^i*K) (skip : ℕ) : alone m K skip=false := by
  have hi (i : ℕ) (hh : i∈[6,5,4,3,2,1,0].filter (·!=skip)) : i<7 := by
    have h1 := (List.mem_filter.mp hh).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h1
    omega
  simp [alone,offsets_falseHH3 hm h _ hi,except_false h]
theorem paired_left_falseHH3 {l K : ℕ} (hl : 0<l) (h : ∀ i<7, (l+i).divisors.card=2^i*K) : paired l K=false := by
  have hi (i : ℕ) (hh : i∈[5,4,3,2,1]) : i<7 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hh; omega
  have start : l.divisors.card=K := by simpa using h 0 (by decide)
  simp [paired,offsets_falseHH3 hl h _ hi,term_falseHH3 (by omega : l≠0) start,except_false h]
theorem paired_right_falseHH3 {l K : ℕ} (h : ∀ i<7, (l+1+i).divisors.card=2^i*(2*K)) : paired l K=false := by
  have common : runOffsets l K [5,4,3,2,1]=false := by
    simp only [runOffsets,List.any_eq_false]
    intro i hi yes
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    have hi1 : 1 ≤ i := by omega
    have eq := h (i-1) (by omega)
    have power : 2^(i-1)*(2*K)=2^i*K := by rw [←Nat.mul_assoc,←Nat.pow_succ,show (i-1).succ=i by omega]
    rw [show l+1+(i-1)=l+i by omega,power] at eq
    simp [term_falseHH3 (by omega : l+i≠0) eq] at yes
  have last : (l+7).divisors.card=128*K := by simpa [Nat.add_assoc,←Nat.mul_assoc] using h 6 (by decide)
  simp [paired,common,term_falseHH3 (by omega : l+7≠0) last,except_false h]
end A340230.ReducedCheck
end
section
namespace A340230.SquarefulTrees
end A340230.SquarefulTrees
end
section
namespace A340230.PrimePower
end A340230.PrimePower
end
section
namespace A340230.PrimeFilter
end A340230.PrimeFilter
end
section
namespace A340230.PrimeGaps
open PrimePower
end A340230.PrimeGaps
end
section
namespace A340230.ExactEnumeration
end A340230.ExactEnumeration
end
section
namespace A340230.PrimeScan
open ExactEnumeration
end A340230.PrimeScan
end
section
namespace A340230.ReducedRuns
open SquarefulTrees
end A340230.ReducedRuns
end
section
namespace A340230.ReducedRuns
open PrimePower
end A340230.ReducedRuns
end
namespace A340230.PairedParts
open ReducedRuns OMA.S_oeis_a340230
def sweepHH3 (L U : ℕ) (rootHH3 : ℕ → ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], d, t, b =>
    if L ≤ b ∧ b < U ∧ 3 ∣ b ∧ b*29^(ExactEnumeration.needed t) ≤ B
    then rootHH3 d t b else true
  | p::ps, d, t, b =>
    if U ≤ b then true else
    (List.range (Nat.log p (B/b) + 1)).all fun e =>
      if e+1 ∣ t then sweepHH3 L U rootHH3 ps (if e=0 then d else d-1) (t/(e+1)) (b*p^e)
      else true
theorem sweep_soundHH3 (L U : ℕ) (rootHH3 : ℕ → ℕ → ℕ → Bool)
    (root_ok : ∀ d t b, rootHH3 d t b = true → subtree .paired 6 PrimeScan.empty d t 29 b=true)
    (ps : List ℕ) (d t b n : ℕ)
    (distinct : ps.Nodup) (prime : ∀ p∈ps, Nat.Prime p)
    (pn : 0<n) (pb : 0<b) (cnt : n.divisors.card=t)
    (rough : ∀ p, p.Prime → p ∣ n → p∈ps ∨ 29≤p)
    (size : b*n ≤ B) (lower : L ≤ b*key ps n) (upper : b*key ps n < U)
    (three : 3 ∣ b*key ps n) (ok : sweepHH3 L U rootHH3 ps d t b=true) :
    ReducedCheck.paired (b*n-6) 6=true := by
  induction ps generalizing d t b n with
  | nil =>
    have c := divisorChain_of_pos n 29 pn.ne' (by
      intro p hp hd
      simpa using (rough p hp hd))
    rw [cnt] at c
    have pow_le := c.rough_power (by decide) (ExactEnumeration.needed_bound t)
    have l : L ≤ b := by simpa [key] using lower
    have u : b < U := by simpa [key] using upper
    have thr : 3 ∣ b := by simpa [key] using three
    have small := (Nat.mul_le_mul_left b pow_le).trans size
    have atRoot : rootHH3 d t b = true := by simpa [sweepHH3,l,u,thr,small] using ok
    exact PrimeScan.tree_sound (SquarefulTrees.bound .paired) (SquarefulTrees.allowed .paired)
      (reject .paired 6) d t 29 n b pb c (by simpa [SquarefulTrees.bound] using size)
      (by rfl) (root_ok d t b atRoot)
  | cons p ps ih =>
    have hp := prime p (by simp)
    have dp := List.nodup_cons.mp distinct
    have tailprime : ∀ q∈ps, Nat.Prime q := fun q h => prime q (by simp [h])
    let e := n.factorization p
    let u := n/p^e
    have pu : 0<u := Nat.ordCompl_pos p pn.ne'
    have nu : ¬p∣u := Nat.not_dvd_ordCompl hp pn.ne'
    have prod : p^e*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
    have cp : Nat.Coprime p u := Nat.coprime_ordCompl hp pn.ne'
    have mult := (cp.pow_left e).card_divisors_mul
    rw [prod,cnt,Nat.divisors_prime_pow hp] at mult
    have count : t = (e+1)*u.divisors.card := by simpa using mult
    have dv : e+1 ∣ t := ⟨_,count⟩
    have cc : u.divisors.card=t/(e+1) := by rw [count,Nat.mul_div_cancel_left _ (by omega)]
    have keyeq : b*key (p::ps) n = (b*p^e)*key ps u := by
      rw [strip_key pn hp dp.1, Nat.mul_assoc]
    have live : ¬U≤b := by
      have h := Nat.le_mul_of_pos_right b (key_pos (p::ps) n prime)
      omega
    have npow := (Nat.le_mul_of_pos_right (p^e) pu).trans prod.le
    have bpow : p^e ≤ B/b := (Nat.le_div_iff_mul_le pb).mpr
      (by rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left b npow).trans size)
    have inside : e ∈ List.range (Nat.log p (B/b)+1) := by
      have := Nat.le_log_of_pow_le hp.one_lt bpow
      simp [List.mem_range]; omega
    simp only [sweepHH3,if_neg live,List.all_eq_true] at ok
    have next := ok e inside
    rw [if_pos dv] at next
    have eq : (b*p^e)*u=b*n := by rw [Nat.mul_assoc,prod]
    have a := ih (if e=0 then d else d-1) (t/(e+1)) (b*p^e) u dp.2 tailprime pu
      (Nat.mul_pos pb (pow_pos hp.pos _)) cc (by
        intro v primev hd
        have hn : v ∣ n := prod ▸ dvd_mul_of_dvd_right hd _
        rcases rough v primev hn with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact False.elim (nu (h ▸ hd))
          · exact Or.inl h
        · exact Or.inr h)
      (eq ▸ size) (keyeq ▸ lower) (keyeq ▸ upper) (keyeq ▸ three) next
    simpa only [eq] using a
private theorem root_checksHH3 (q : ℕ) (pos : 0 < q) (odd : q%2=1) (h3 : 3∣q)
    (ub : q≤B) (ht : q.divisors.card=384) (L U : ℕ)
    (lo : L ≤ key primes q) (hi : key primes q < U)
    (rootHH3 : ℕ → ℕ → ℕ → Bool) (root_ok : ∀ d t b, rootHH3 d t b=true →
       subtree .paired 6 PrimeScan.empty d t 29 b = true)
    (checked : sweepHH3 L U rootHH3 primes 12 384 1=true) :
    ReducedCheck.paired (q-6) 6=true := by
  have pp : ∀ p∈primes, Nat.Prime p := by decide
  have rough : ∀ p, p.Prime → p∣q → p∈primes ∨ 29≤p := by
    intro p hp hd
    by_cases l : p<29
    · have small : ∀ i : Fin 29, i.val.Prime → i.val=2 ∨ i.val∈primes := by decide
      rcases small ⟨p,l⟩ hp with h | h
      · change p=2 at h
        subst p; omega
      · exact Or.inl h
    · exact Or.inr (by omega)
  have e := (show Nat.Prime 3 by decide).factorization_pos_of_dvd pos.ne' h3
  have factor : 3 ∣ key primes q := dvd_mul_of_dvd_left (dvd_pow_self 3 e.ne') _
  simpa using sweep_soundHH3 L U rootHH3 root_ok primes 12 384 1 q (by decide) pp pos (by decide)
    ht rough (by simpa using ub) (by simpa using lo) (by simpa using hi)
    (by simpa using factor) checked
theorem lower_boundHH3 (L U : ℕ) (rootHH3 : ℕ → ℕ → ℕ → Bool)
    (root_ok : ∀ d t b, rootHH3 d t b=true → subtree .paired 6 PrimeScan.empty d t 29 b=true)
    (checked : sweepHH3 L U rootHH3 primes 12 384 1=true)
    (m : ℕ) (pos : 0 < m)
    (cases : (m%2=1 ∧ m.divisors.card=6 ∧ 3∣m+6 ∧ L≤key primes (m+6) ∧ key primes (m+6)<U) ∨
             (m%2=0 ∧ m.divisors.card=12 ∧ 3∣m+5 ∧ L≤key primes (m+5) ∧ key primes (m+5)<U))
    (good : Good 7 m) : 213536830501 ≤ m := by
  by_contra! small
  rcases cases with ⟨odd,k,h3,lo,hi⟩ | ⟨even,k,h3,lo,hi⟩
  · have h : ∀ i<7,(m+i).divisors.card=2^i*6 := by simpa only [Good,k] using good
    have r := root_checksHH3 (m+6) (by omega) (by omega) h3
      (by change m+6≤213536830506; omega) (by simpa using h 6 (by decide))
      L U lo hi _ root_ok checked
    simp [ReducedCheck.paired_left_falseHH3 pos h] at r
  · have h : ∀ i<7,(m+i).divisors.card=2^i*12 := by simpa only [Good,k] using good
    have r := root_checksHH3 (m+5) (by omega) (by omega) h3
      (by change m+5≤213536830506; omega) (by simpa using h 5 (by decide))
      L U lo hi _ root_ok checked
    have eq : m+5-6+1=m := by omega
    have h' : ∀ i<7,(m+5-6+1+i).divisors.card=2^i*(2*6) := by simpa only [eq] using h
    rw [ReducedCheck.paired_right_falseHH3 h'] at r
    exact Bool.noConfusion r
end A340230.PairedParts
namespace A340230.PairedLeaf
open ReducedRuns PrimePower PairedParts
private def aw0HH3 : Array ℕ := #[0xaff19dc00f0026, 0xb120ed400f0025, 0xb4c0b3400f0026, 0xb58782400f0026, 0xb613b1c00f0026, 0xbc13ef40100026, 0xbd5829c0100025, 0xc137ebc0100026, 0xc20c70c0100026, 0xc2a24b40100026, 0xe07ae3c0130026, 0xe1fddf40130025, 0xe69d9540130026, 0xe79b3c40130026, 0xe84e17c0130026, 0xf8bf86c0150026, 0xfa6c5840150025, 0xff8c0640150026, 0x100a51940150026, 0x1016b4ac0150026, 0x104e1d840160026, 0x106a394c0160025, 0x10c033ec0160026, 0x10d2a07c0160026, 0x10df9e440160026, 0x11d267b40180026, 0x11f120dc0180025, 0x124f1afc0180026, 0x12633e4c0180026, 0x127171740180026, 0x1418d6fc01b0026, 0x143b7c3401b0025]
private def aw1HH3 : Array ℕ := #[0x14a5759401b0026, 0x14bc2b0401b0026, 0x14cc2e3c01b0026, 0x165f464401e0026, 0x1685d78c01e0025, 0x16fbd02c01e0026, 0x171517bc01e0026, 0x17216b5c01f0026, 0x1726eb0401e0026, 0x17494b5401f0025, 0x17c343b401f0026, 0x17dd66a401f0026, 0x17efd49c01f0026, 0x1967daa40220026, 0x1993a6ac0220025, 0x1a199e4c0220026, 0x1a36535c0220026, 0x1a4a91640220026, 0x1aec24d40240026, 0x1b1a8e3c0240025, 0x1ba8855c0240026, 0x1bae49ec0250026, 0x1bc6f12c0240026, 0x1bdc64940240026, 0x1bde02040250025, 0x1c6ff8e40250026, 0x1c8f40140250026, 0x1ca54e2c0250026, 0x1df4b9340280026, 0x1e285d5c0280025, 0x1ec6537c0280026, 0x1ee82ccc0280026]
private def aw2HH3 : Array ℕ := #[0x1f000af40280026, 0x1f79036402a0026, 0x1faf44ec02a0025, 0x20553a8c02a0026, 0x2078ca9c02a0026, 0x2091de2402a0026, 0x21bf72ac02d0026, 0x21f9a04402d0025, 0x22ab952402d0026, 0x22d1b75402d0026, 0x22ec9aec02d0026, 0x24c8070c0310026, 0x25076f640310025, 0x25c963440310026, 0x25f2f2f40310026, 0x2610414c0310026, 0x264c513c0330026, 0x268e56f40330025, 0x270e76540340026, 0x2751cabc0340025, 0x27584a540330026, 0x278390c40330026, 0x27a2147c0330026, 0x281fbddc0340026, 0x284bdfac0340026, 0x286afe140340026, 0x2892c0840360026, 0x28d8b24c0360025, 0x2954e59c0370026, 0x299c26140370025, 0x29aea4ec0360026, 0x29dc7d7c0360026]
private def aw3HH3 : Array ℕ := #[0x29fcd1440360026, 0x2a7618740370026, 0x2aa4cc640370026, 0x2ac5badc0370026, 0x2ad92fcc0390026, 0x2b230da40390025, 0x2c04ff840390026, 0x2c356a340390026, 0x2c578e0c0390026, 0x302833740400026, 0x307b381c0400025, 0x3179283c0400026, 0x31ac7da40420026, 0x31af928c0400026, 0x31d5f1340400026, 0x32021fac0420025, 0x33080f4c0420026, 0x3340305c0420026, 0x3367c4640420026, 0x33f2ecec0450026, 0x344c7b040450025, 0x34b512040460026, 0x350feecc0460025, 0x355e69e40450026, 0x35991d140450026, 0x35c2812c0450026, 0x3625dd6c0460026, 0x36616bfc0460026, 0x368b6ac40460026, 0x387fcb7c04b0026, 0x38e131b404b0025, 0x3941f09404c0026]
private def aw4HH3 : Array ℕ := #[0x39a4a57c04c0025, 0x3a0b1f1404b0026, 0x3a4af68404b0026, 0x3a77fabc04b0026, 0x3ad2929c04c0026, 0x3b13456c04c0026, 0x3b40e45404c0026, 0x3b885fdc04f0026, 0x3bef00d404f0025, 0x3d28ed3404f0026, 0x3d6c322404f0026, 0x3d9ba11c04f0026, 0x3dcecf240520026, 0x3e395c2c0520025, 0x3f5319540540026, 0x3f7f47cc0520026, 0x3fc043bc0540025, 0x3fc51edc0520026, 0x3ff65de40520026, 0x410e2edc0540026, 0x4155bcac0540026, 0x418831140540026, 0x4199889c0570026, 0x420a9f140570025, 0x436489740570026, 0x43aea9640570026, 0x43dff7e405a0026, 0x43e2eddc0570026, 0x4454fa6c05a0025, 0x44a21cfc05b0026, 0x45186e3405b0025, 0x45bae40c05a0026]
private def aw5HH3 : Array ℕ := #[0x4607961c05a0026, 0x463daaa405a0026, 0x4682579405b0026, 0x46cfe50405b0026, 0x4706943c05b0026, 0x486cd6740600026, 0x48e9b11c0600025, 0x492efb8c0610026, 0x49ad24e40610025, 0x4a67993c0600026, 0x4ab345bc0630026, 0x4ab96f8c0600026, 0x4af324340600026, 0x4b2f0cc40610026, 0x4b340c740630025, 0x4b756ad40640026, 0x4b81be740610026, 0x4bbc0dcc0610026, 0x4bf7803c0640025, 0x4cbdf3d40630026, 0x4d125c440630026, 0x4d4de0fc0630026, 0x4d85675c0640026, 0x4ddaab2c0640026, 0x4e16ca940640026, 0x5002496406a0026, 0x508c36ec06a0025, 0x52321c8c06a0026, 0x528c849c06a0026, 0x52cc442406a0026, 0x548f27f40700026, 0x5520ed9c0700025]
private def aw6HH3 : Array ℕ := #[0x561372240720026, 0x56a7d52c0720025, 0x56d5973c0730026, 0x56ded1bc0700026, 0x573e5e0c0700026, 0x576b48f40730025, 0x5781bdb40700026, 0x5859e16c0750026, 0x586db8cc0720026, 0x58cefbdc0720026, 0x58f230840750025, 0x591390e40720026, 0x59352c540730026, 0x59974ac40730026, 0x59dc7a7c0730026, 0x5aa050b40780026, 0x5ac413640750026, 0x5b27e8940750026, 0x5b3c8bdc0780025, 0x5b6275cc0790026, 0x5b6e4dac0750026, 0x5bffffa40790025, 0x5d1a6dfc0780026, 0x5d80d54c0780026, 0x5dc90a740780026, 0x5de1e1840790026, 0x5e4924340790026, 0x5e91f40c0790026, 0x5f2d2f4407e0026, 0x5fd1428c07e0025, 0x61739e8c0810026, 0x61c7232c07e0026]
private def aw7HH3 : Array ℕ := #[0x621b9de40810025, 0x6232aebc07e0026, 0x627e840407e0026, 0x63ba0dd40840026, 0x641d7dc40810026, 0x6465f93c0840025, 0x648b9b740810026, 0x64d940cc0810026, 0x66007d1c0870026, 0x6673d85c0840026, 0x66b054940870025, 0x66c2a2340880026, 0x66e4882c0840026, 0x6733fd940840026, 0x6773c85c0880025, 0x68ca32f40870026, 0x6909117c08b0026, 0x693d74e40870026, 0x698eba5c0870026, 0x6991a67c0880026, 0x69be23b408b0025, 0x6a05c3cc0880026, 0x6a57a3f40880026, 0x6a8d5bac08d0026, 0x6b450b4408d0025, 0x6b4f80c408e0026, 0x6be8011408b0026, 0x6c087f0c08e0025, 0x6c5eb08408b0026, 0x6cb260bc08b0026, 0x6d76e82408d0026, 0x6def4e5408d0026]
private def aw8HH3 : Array ℕ := #[0x6e3e5bac08e0026, 0x6e4433ec08d0026, 0x6eb79d3c08e0026, 0x6f0d1d8408e0026, 0x6f1a3a3c0930026, 0x6fd9c1f40930025, 0x72239d540930026, 0x72a127c40930026, 0x72f9ad7c0930026, 0x74693de409a0026, 0x7531ec6c09a0025, 0x75ed881409c0026, 0x76afad2c09d0026, 0x76b8d3fc09c0025, 0x777c47c409d0025, 0x7797c60c09a0026, 0x781b501c09a0026, 0x7833f75c09f0026, 0x787810a409a0026, 0x79032f5409f0025, 0x7926ad1c09c0026, 0x79abedec09c0026, 0x79ee20a409d0026, 0x7a09e3d409c0026, 0x7a743cd409d0026, 0x7ad2cd6c09d0026, 0x7b7d07b409f0026, 0x7c04daa409f0026, 0x7c64a09c09f0026, 0x7d82fb040a60026, 0x7e5b59cc0a60025, 0x7fc96a4c0a90026]
private def aw9HH3 : Array ℕ := #[0x80a5b5240a90025, 0x80f1306c0a60026, 0x817f02fc0a60026, 0x81e303c40a60026, 0x83478b040a90026, 0x839423c40ae0026, 0x83d7efb40a90026, 0x843dc08c0a90026, 0x845648dc0af0026, 0x8476f80c0ae0025, 0x853a6bd40af0025, 0x85da930c0b10026, 0x86c153640b10025, 0x872cccac0ae0026, 0x87c17a3c0ae0026, 0x87f440340af0026, 0x882102540b40026, 0x882a50840ae0026, 0x8889c9240af0026, 0x88f33a1c0af0026, 0x898327440b10026, 0x8a1a66f40b10026, 0x8a850d4c0b10026]
private def aAtHH3 (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 5 then (if j < 2 then (if j < 1 then aw0HH3 else aw1HH3) else (if j < 3 then aw2HH3 else (if j < 4 then aw3HH3 else aw4HH3))) else (if j < 7 then (if j < 6 then aw5HH3 else aw6HH3) else (if j < 8 then aw7HH3 else (if j < 9 then aw8HH3 else aw9HH3)))))[i%32]?.getD 0
private def aIxHH3 (b : ℕ) : ℕ := (if b < 284736375 then (if b < 158488785 then (if b < 96814575 then (if b < 67480875 then (if b < 51022125 then (if b < 47730375 then (if b < 47383245 then (if b < 46433205 then 0 else 1) else (if b < 47586825 then 2 else 3)) else (if b < 49635495 then (if b < 49303485 then 4 else 5) else (if b < 50651055 then 6 else (if b < 50868675 then 7 else 8)))) else (if b < 60897375 then (if b < 59242365 then (if b < 58846095 then 9 else 10) else (if b < 60454485 then 11 else (if b < 60714225 then 12 else 13))) else (if b < 65646945 then (if b < 65207835 then 14 else 15) else (if b < 66990105 then 16 else (if b < 67277925 then 17 else 18))))) else (if b < 77123475 then (if b < 70559775 then (if b < 68849235 then (if b < 68388705 then 19 else 20) else (if b < 70257915 then 21 else 22)) else (if b < 74750445 then (if b < 70772625 then 23 else 24) else (if b < 75253815 then 25 else (if b < 76793535 then 26 else 27)))) else (if b < 86969025 then (if b < 84293055 then (if b < 77356125 then 28 else 29) else (if b < 84860685 then 30 else (if b < 86596965 then 31 else 32))) else (if b < 93835665 then (if b < 87231375 then 33 else 34) else (if b < 94467555 then 35 else (if b < 96400395 then 36 else 37)))))) else (if b < 119275065 then (if b < 109471635 then (if b < 99668205 then (if b < 97106625 then (if b < 97016535 then 38 else 39) else (if b < 97669845 then 40 else 41)) else (if b < 100398375 then (if b < 100096425 then 42 else 43) else (if b < 106559145 then 44 else (if b < 107276715 then 45 else 46)))) else (if b < 116007255 then (if b < 110273625 then (if b < 109941975 then 47 else 48) else (if b < 112920885 then 49 else (if b < 113681295 then 50 else 51))) else (if b < 116505675 then (if b < 116101755 then 52 else 53) else (if b < 116857125 then 54 else (if b < 116883585 then 55 else 56))))) else (if b < 135614115 then (if b < 129078495 then (if b < 120148875 then (if b < 119787525 then 57 else 58) else (if b < 125644365 then 59 else (if b < 126490455 then 60 else 61))) else (if b < 130024125 then (if b < 129633075 then 62 else 63) else (if b < 132006105 then 64 else (if b < 132895035 then 65 else 66)))) else (if b < 145417545 then (if b < 136607625 then (if b < 136196775 then 67 else 68) else (if b < 141548715 then 69 else (if b < 142501905 then 70 else 71))) else (if b < 146482875 then (if b < 146042325 then 72 else 73) else (if b < 154272195 then 74 else (if b < 155311065 then 75 else 76))))))) else (if b < 219356865 then (if b < 176108625 then (if b < 166233375 then (if b < 161715645 then (if b < 159649875 then (if b < 159169725 then 77 else 78) else (if b < 160633935 then 79 else 80)) else (if b < 164917935 then (if b < 163814805 then 81 else 82) else (if b < 165024405 then 83 else (if b < 165733425 then 84 else 85)))) else (if b < 171322515 then (if b < 169015275 then (if b < 168292215 then 86 else 87) else (if b < 169525125 then 88 else (if b < 170176545 then 89 else 90))) else (if b < 174524805 then (if b < 173357415 then 91 else 92) else (if b < 174827835 then 93 else (if b < 175578975 then 94 else 95))))) else (if b < 203345415 then (if b < 180929385 then (if b < 178860825 then (if b < 178095645 then 96 else 97) else (if b < 179400375 then 98 else (if b < 179719155 then 99 else 100))) else (if b < 185424525 then (if b < 184631265 then 101 else 102) else (if b < 185983875 then 103 else (if b < 201985245 then 104 else 105)))) else (if b < 209749995 then (if b < 208346985 then (if b < 207505935 then 106 else 107) else (if b < 208397475 then 108 else (if b < 209026125 then 109 else 110))) else (if b < 214961175 then (if b < 214041555 then 111 else 112) else (if b < 215609625 then 113 else (if b < 217889595 then 114 else 115)))))) else (if b < 249698295 then (if b < 236974815 then (if b < 224806725 then (if b < 222559155 then (if b < 221070465 then 116 else 117) else (if b < 223844985 then 118 else 119)) else (if b < 227112795 then (if b < 225484875 then 120 else 121) else (if b < 228088575 then 122 else (if b < 228776625 then 123 else 124)))) else (if b < 244497825 then (if b < 240155685 then (if b < 238570605 then 125 else 126) else (if b < 241772895 then 127 else (if b < 243451845 then 128 else 129))) else (if b < 246719655 then (if b < 245235375 then 130 else 131) else (if b < 247779675 then 132 else (if b < 248527125 then 133 else 134))))) else (if b < 267470775 then (if b < 259240905 then (if b < 256523085 then (if b < 251379765 then 135 else 136) else (if b < 257625225 then 137 else (if b < 258402375 then 138 else 139))) else (if b < 265602645 then (if b < 260986635 then 140 else 141) else (if b < 266326515 then 142 else (if b < 267391215 then 143 else 144)))) else (if b < 275145255 then (if b < 272862135 then (if b < 268277625 then 145 else 146) else (if b < 274034475 then 147 else (if b < 274861125 then 148 else 149))) else (if b < 282665565 then (if b < 276998085 then 150 else 151) else (if b < 283880025 then 152 else (if b < 284687865 then 153 else 154)))))))) else (if b < 429717015 then (if b < 364209615 then (if b < 315425565 then (if b < 297903375 then (if b < 292468995 then (if b < 287868735 then (if b < 286604955 then 155 else 156) else (if b < 289807245 then 157 else 158)) else (if b < 294611625 then (if b < 293725575 then 159 else 160) else (if b < 295736805 then 161 else (if b < 297007425 then 162 else 163)))) else (if b < 312075855 then (if b < 305818695 then (if b < 303773085 then 164 else 165) else (if b < 306953955 then 166 else (if b < 309020985 then 167 else 168))) else (if b < 313416675 then (if b < 313315695 then 169 else 170) else (if b < 314362125 then 171 else (if b < 315343665 then 172 else 173))))) else (if b < 327529125 then (if b < 321879285 then (if b < 316698525 then (if b < 316496565 then 174 else 175) else (if b < 317653875 then 176 else (if b < 318627855 then 177 else 178))) else (if b < 324237375 then (if b < 323262225 then 179 else 180) else (if b < 325147095 then 181 else (if b < 326544075 then 182 else 183)))) else (if b < 347279625 then (if b < 337841595 then (if b < 335581785 then 184 else 185) else (if b < 344753955 then 186 else (if b < 346235175 then 187 else 188))) else (if b < 357055335 then (if b < 354667005 then 189 else 190) else (if b < 361028745 then 191 else (if b < 363459915 then 192 else 193)))))) else (if b < 385875945 then (if b < 373613625 then (if b < 367030125 then (if b < 365926275 then (if b < 364360815 then 194 else 195) else (if b < 366662205 then 196 else 197)) else (if b < 370896435 then (if b < 370571355 then 198 else 199) else (if b < 372489975 then 200 else (if b < 373066785 then 201 else 202)))) else (if b < 380699865 then (if b < 375771825 then (if b < 374164245 then 203 else 204) else (if b < 376905375 then 205 else (if b < 380113965 then 206 else 207))) else (if b < 382673655 then (if b < 382335525 then 208 else 209) else (if b < 383294835 then 210 else (if b < 383488875 then 211 else 212))))) else (if b < 410110155 then (if b < 395462925 then (if b < 392181075 then (if b < 390503295 then 213 else 214) else (if b < 393364125 then 215 else (if b < 393771105 then 216 else 217))) else (if b < 399199185 then (if b < 396655875 then 218 else 219) else (if b < 401887395 then 220 else (if b < 408741795 then 221 else 222)))) else (if b < 419913585 then (if b < 411872175 then (if b < 411494265 then 223 else 224) else (if b < 413114625 then 225 else (if b < 418284405 then 226 else 227))) else (if b < 421717725 then (if b < 421101135 then 228 else 229) else (if b < 422989875 then 230 else (if b < 427827015 then 231 else 232))))))) else (if b < 503763975 then (if b < 454536225 then (if b < 442740375 then (if b < 432865125 then (if b < 431007885 then (if b < 430708005 then 233 else 234) else (if b < 431563275 then 235 else 236)) else (if b < 439520445 then (if b < 433910295 then 237 else 238) else (if b < 440550495 then 239 else (if b < 441408825 then 240 else 241)))) else (if b < 446912235 then (if b < 443517165 then (if b < 442788255 then 242 else 243) else (if b < 444690675 then 244 else (if b < 446032125 then 245 else 246))) else (if b < 450093105 then (if b < 449921745 then 247 else 248) else (if b < 452591685 then 249 else (if b < 453124035 then 250 else 251))))) else (if b < 478734165 then (if b < 462490875 then (if b < 459127305 then (if b < 455907375 then 252 else 253) else (if b < 461099925 then 254 else (if b < 462395115 then 255 else 256))) else (if b < 465782625 then (if b < 464381775 then 257 else 258) else (if b < 465997455 then 259 else (if b < 469135485 then 260 else 261)))) else (if b < 494625285 then (if b < 482241375 then (if b < 480791025 then 262 else 263) else (if b < 488263545 then 264 else (if b < 491551515 then 265 else 266))) else (if b < 497956095 then (if b < 497806155 then 267 else 268) else (if b < 501158385 then 269 else (if b < 501608835 then 270 else 271)))))) else (if b < 544784625 then (if b < 515158875 then (if b < 508144455 then (if b < 505283625 then (if b < 504167895 then 272 else 273) else (if b < 507562965 then 274 else 275)) else (if b < 511412265 then (if b < 510327675 then 276 else 277) else (if b < 511867125 then 278 else (if b < 513609525 then 279 else 280)))) else (if b < 529978995 then (if b < 520173225 then (if b < 517947885 then 281 else 282) else (if b < 521742375 then 283 else (if b < 526433985 then 284 else 285))) else (if b < 539585865 then (if b < 535976595 then 286 else 287) else (if b < 540822555 then 288 else (if b < 543146175 then 289 else 290))))) else (if b < 566965035 then (if b < 555061815 then (if b < 551880945 then (if b < 550625985 then 291 else 292) else (if b < 552991725 then 293 else (if b < 554659875 then 294 else 295))) else (if b < 558799605 then (if b < 555597315 then 296 else 297) else (if b < 561423555 then 298 else (if b < 565204185 then 299 else 300)))) else (if b < 572682825 then (if b < 570232845 then (if b < 569400975 then 301 else 302) else (if b < 570966165 then 303 else (if b < 571118625 then 304 else 305))) else (if b < 576768465 then (if b < 574410375 then 306 else 307) else (if b < 579246525 then 308 else (if b < 580993875 then 309 else 310)))))))))
private def aKnownHH3 := hit aAtHH3 aIxHH3 311
private def aOKHH3 (i : ℕ) := packedCheck .paired 6 PrimeScan.empty (aAtHH3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah0HH3 : RowSpan aOKHH3 0 4 :=
  rowBlock_sound aOKHH3 4 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah4HH3 : RowSpan aOKHH3 4 8 :=
  rowBlock_sound aOKHH3 4 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah8HH3 : RowSpan aOKHH3 8 12 :=
  rowBlock_sound aOKHH3 4 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah12HH3 : RowSpan aOKHH3 12 16 :=
  rowBlock_sound aOKHH3 4 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah16HH3 : RowSpan aOKHH3 16 20 :=
  rowBlock_sound aOKHH3 4 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah20HH3 : RowSpan aOKHH3 20 24 :=
  rowBlock_sound aOKHH3 4 20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah24HH3 : RowSpan aOKHH3 24 28 :=
  rowBlock_sound aOKHH3 4 24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah28HH3 : RowSpan aOKHH3 28 32 :=
  rowBlock_sound aOKHH3 4 28 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah32HH3 : RowSpan aOKHH3 32 36 :=
  rowBlock_sound aOKHH3 4 32 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah36HH3 : RowSpan aOKHH3 36 40 :=
  rowBlock_sound aOKHH3 4 36 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah40HH3 : RowSpan aOKHH3 40 44 :=
  rowBlock_sound aOKHH3 4 40 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah44HH3 : RowSpan aOKHH3 44 48 :=
  rowBlock_sound aOKHH3 4 44 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah48HH3 : RowSpan aOKHH3 48 52 :=
  rowBlock_sound aOKHH3 4 48 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah52HH3 : RowSpan aOKHH3 52 56 :=
  rowBlock_sound aOKHH3 4 52 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah56HH3 : RowSpan aOKHH3 56 60 :=
  rowBlock_sound aOKHH3 4 56 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah60HH3 : RowSpan aOKHH3 60 64 :=
  rowBlock_sound aOKHH3 4 60 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah64HH3 : RowSpan aOKHH3 64 68 :=
  rowBlock_sound aOKHH3 4 64 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah68HH3 : RowSpan aOKHH3 68 72 :=
  rowBlock_sound aOKHH3 4 68 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah72HH3 : RowSpan aOKHH3 72 76 :=
  rowBlock_sound aOKHH3 4 72 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah76HH3 : RowSpan aOKHH3 76 80 :=
  rowBlock_sound aOKHH3 4 76 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah80HH3 : RowSpan aOKHH3 80 84 :=
  rowBlock_sound aOKHH3 4 80 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah84HH3 : RowSpan aOKHH3 84 88 :=
  rowBlock_sound aOKHH3 4 84 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah88HH3 : RowSpan aOKHH3 88 92 :=
  rowBlock_sound aOKHH3 4 88 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah92HH3 : RowSpan aOKHH3 92 96 :=
  rowBlock_sound aOKHH3 4 92 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah96HH3 : RowSpan aOKHH3 96 100 :=
  rowBlock_sound aOKHH3 4 96 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah100HH3 : RowSpan aOKHH3 100 104 :=
  rowBlock_sound aOKHH3 4 100 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah104HH3 : RowSpan aOKHH3 104 108 :=
  rowBlock_sound aOKHH3 4 104 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah108HH3 : RowSpan aOKHH3 108 112 :=
  rowBlock_sound aOKHH3 4 108 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah112HH3 : RowSpan aOKHH3 112 116 :=
  rowBlock_sound aOKHH3 4 112 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah116HH3 : RowSpan aOKHH3 116 120 :=
  rowBlock_sound aOKHH3 4 116 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah120HH3 : RowSpan aOKHH3 120 124 :=
  rowBlock_sound aOKHH3 4 120 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah124HH3 : RowSpan aOKHH3 124 128 :=
  rowBlock_sound aOKHH3 4 124 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah128HH3 : RowSpan aOKHH3 128 132 :=
  rowBlock_sound aOKHH3 4 128 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah132HH3 : RowSpan aOKHH3 132 136 :=
  rowBlock_sound aOKHH3 4 132 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah136HH3 : RowSpan aOKHH3 136 140 :=
  rowBlock_sound aOKHH3 4 136 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah140HH3 : RowSpan aOKHH3 140 144 :=
  rowBlock_sound aOKHH3 4 140 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah144HH3 : RowSpan aOKHH3 144 148 :=
  rowBlock_sound aOKHH3 4 144 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah148HH3 : RowSpan aOKHH3 148 152 :=
  rowBlock_sound aOKHH3 4 148 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah152HH3 : RowSpan aOKHH3 152 156 :=
  rowBlock_sound aOKHH3 4 152 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah156HH3 : RowSpan aOKHH3 156 160 :=
  rowBlock_sound aOKHH3 4 156 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah160HH3 : RowSpan aOKHH3 160 164 :=
  rowBlock_sound aOKHH3 4 160 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah164HH3 : RowSpan aOKHH3 164 168 :=
  rowBlock_sound aOKHH3 4 164 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah168HH3 : RowSpan aOKHH3 168 172 :=
  rowBlock_sound aOKHH3 4 168 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah172HH3 : RowSpan aOKHH3 172 176 :=
  rowBlock_sound aOKHH3 4 172 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah176HH3 : RowSpan aOKHH3 176 180 :=
  rowBlock_sound aOKHH3 4 176 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah180HH3 : RowSpan aOKHH3 180 184 :=
  rowBlock_sound aOKHH3 4 180 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah184HH3 : RowSpan aOKHH3 184 188 :=
  rowBlock_sound aOKHH3 4 184 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah188HH3 : RowSpan aOKHH3 188 192 :=
  rowBlock_sound aOKHH3 4 188 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah192HH3 : RowSpan aOKHH3 192 196 :=
  rowBlock_sound aOKHH3 4 192 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah196HH3 : RowSpan aOKHH3 196 200 :=
  rowBlock_sound aOKHH3 4 196 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah200HH3 : RowSpan aOKHH3 200 204 :=
  rowBlock_sound aOKHH3 4 200 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah204HH3 : RowSpan aOKHH3 204 208 :=
  rowBlock_sound aOKHH3 4 204 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah208HH3 : RowSpan aOKHH3 208 212 :=
  rowBlock_sound aOKHH3 4 208 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah212HH3 : RowSpan aOKHH3 212 216 :=
  rowBlock_sound aOKHH3 4 212 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah216HH3 : RowSpan aOKHH3 216 220 :=
  rowBlock_sound aOKHH3 4 216 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah220HH3 : RowSpan aOKHH3 220 224 :=
  rowBlock_sound aOKHH3 4 220 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah224HH3 : RowSpan aOKHH3 224 228 :=
  rowBlock_sound aOKHH3 4 224 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah228HH3 : RowSpan aOKHH3 228 232 :=
  rowBlock_sound aOKHH3 4 228 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah232HH3 : RowSpan aOKHH3 232 236 :=
  rowBlock_sound aOKHH3 4 232 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah236HH3 : RowSpan aOKHH3 236 240 :=
  rowBlock_sound aOKHH3 4 236 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah240HH3 : RowSpan aOKHH3 240 244 :=
  rowBlock_sound aOKHH3 4 240 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah244HH3 : RowSpan aOKHH3 244 248 :=
  rowBlock_sound aOKHH3 4 244 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah248HH3 : RowSpan aOKHH3 248 252 :=
  rowBlock_sound aOKHH3 4 248 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah252HH3 : RowSpan aOKHH3 252 256 :=
  rowBlock_sound aOKHH3 4 252 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah256HH3 : RowSpan aOKHH3 256 260 :=
  rowBlock_sound aOKHH3 4 256 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah260HH3 : RowSpan aOKHH3 260 264 :=
  rowBlock_sound aOKHH3 4 260 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah264HH3 : RowSpan aOKHH3 264 268 :=
  rowBlock_sound aOKHH3 4 264 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah268HH3 : RowSpan aOKHH3 268 272 :=
  rowBlock_sound aOKHH3 4 268 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah272HH3 : RowSpan aOKHH3 272 276 :=
  rowBlock_sound aOKHH3 4 272 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah276HH3 : RowSpan aOKHH3 276 280 :=
  rowBlock_sound aOKHH3 4 276 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah280HH3 : RowSpan aOKHH3 280 284 :=
  rowBlock_sound aOKHH3 4 280 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah284HH3 : RowSpan aOKHH3 284 288 :=
  rowBlock_sound aOKHH3 4 284 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah288HH3 : RowSpan aOKHH3 288 292 :=
  rowBlock_sound aOKHH3 4 288 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah292HH3 : RowSpan aOKHH3 292 296 :=
  rowBlock_sound aOKHH3 4 292 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah296HH3 : RowSpan aOKHH3 296 300 :=
  rowBlock_sound aOKHH3 4 296 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah300HH3 : RowSpan aOKHH3 300 304 :=
  rowBlock_sound aOKHH3 4 300 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah304HH3 : RowSpan aOKHH3 304 308 :=
  rowBlock_sound aOKHH3 4 304 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah308HH3 : RowSpan aOKHH3 308 311 :=
  rowBlock_sound aOKHH3 3 308 (by decide +kernel)
private theorem aAllHH3 : RowSpan aOKHH3 0 311 := (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah0HH3 ah4HH3) (RowSpan.join ah8HH3 ah12HH3)) (RowSpan.join (RowSpan.join ah16HH3 ah20HH3) (RowSpan.join ah24HH3 (RowSpan.join ah28HH3 ah32HH3)))) (RowSpan.join (RowSpan.join (RowSpan.join ah36HH3 ah40HH3) (RowSpan.join ah44HH3 (RowSpan.join ah48HH3 ah52HH3))) (RowSpan.join (RowSpan.join ah56HH3 ah60HH3) (RowSpan.join ah64HH3 (RowSpan.join ah68HH3 ah72HH3))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah76HH3 ah80HH3) (RowSpan.join ah84HH3 (RowSpan.join ah88HH3 ah92HH3))) (RowSpan.join (RowSpan.join ah96HH3 ah100HH3) (RowSpan.join ah104HH3 (RowSpan.join ah108HH3 ah112HH3)))) (RowSpan.join (RowSpan.join (RowSpan.join ah116HH3 ah120HH3) (RowSpan.join ah124HH3 (RowSpan.join ah128HH3 ah132HH3))) (RowSpan.join (RowSpan.join ah136HH3 ah140HH3) (RowSpan.join ah144HH3 (RowSpan.join ah148HH3 ah152HH3)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah156HH3 ah160HH3) (RowSpan.join ah164HH3 ah168HH3)) (RowSpan.join (RowSpan.join ah172HH3 ah176HH3) (RowSpan.join ah180HH3 (RowSpan.join ah184HH3 ah188HH3)))) (RowSpan.join (RowSpan.join (RowSpan.join ah192HH3 ah196HH3) (RowSpan.join ah200HH3 (RowSpan.join ah204HH3 ah208HH3))) (RowSpan.join (RowSpan.join ah212HH3 ah216HH3) (RowSpan.join ah220HH3 (RowSpan.join ah224HH3 ah228HH3))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah232HH3 ah236HH3) (RowSpan.join ah240HH3 (RowSpan.join ah244HH3 ah248HH3))) (RowSpan.join (RowSpan.join ah252HH3 ah256HH3) (RowSpan.join ah260HH3 (RowSpan.join ah264HH3 ah268HH3)))) (RowSpan.join (RowSpan.join (RowSpan.join ah272HH3 ah276HH3) (RowSpan.join ah280HH3 (RowSpan.join ah284HH3 ah288HH3))) (RowSpan.join (RowSpan.join ah292HH3 ah296HH3) (RowSpan.join ah300HH3 (RowSpan.join ah304HH3 ah308HH3)))))))
private theorem aSoundHH3 : ∀ d t l b, aKnownHH3 d t l b = true → subtree .paired 6 PrimeScan.empty d t l b=true :=
  hit_sound _ _ aAtHH3 aIxHH3 311 aAllHH3
private def rw0HH3 : Array ℕ := #[0x61128c00e8047, 0x613ddc00e8088, 0x61b9e400e8046, 0x61d8d400e8089, 0x62712c00e8067, 0x628f2c00e8088, 0x62b43400e8089, 0x62cae400e8088, 0x62d23400e8087, 0x6389ac00e8088, 0x63b9c400e8047, 0x64277400e8047, 0x6474cc00e8047, 0x6538bc00e8087, 0x656e2c00e8067, 0x660ef400e8068]
private def rAtHH3 (i : ℕ) : ℕ :=
  let j := i/32
  (rw0HH3)[i%32]?.getD 0
private def rIxHH3 (b : ℕ) : ℕ := (if b < 1619085 then (if b < 1612875 then (if b < 1601145 then (if b < 1593207 then 0 else 1) else (if b < 1603125 then 2 else 3)) else (if b < 1617165 then (if b < 1614795 then 4 else 5) else (if b < 1618617 then 6 else 7))) else (if b < 1645875 then (if b < 1633905 then (if b < 1630827 then 8 else 9) else (if b < 1640925 then 10 else 11)) else (if b < 1661835 then (if b < 1658415 then 12 else 13) else (if b < 1672125 then 14 else 15))))
private def rKnownHH3 := hit rAtHH3 rIxHH3 16
private def rOKHH3 (i : ℕ) := packedCheck .paired 6 aKnownHH3 (rAtHH3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh0HH3 : RowSpan rOKHH3 0 2 :=
  rowBlock_sound rOKHH3 2 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh2HH3 : RowSpan rOKHH3 2 4 :=
  rowBlock_sound rOKHH3 2 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh4HH3 : RowSpan rOKHH3 4 6 :=
  rowBlock_sound rOKHH3 2 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh6HH3 : RowSpan rOKHH3 6 8 :=
  rowBlock_sound rOKHH3 2 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh8HH3 : RowSpan rOKHH3 8 10 :=
  rowBlock_sound rOKHH3 2 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh10HH3 : RowSpan rOKHH3 10 12 :=
  rowBlock_sound rOKHH3 2 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh12HH3 : RowSpan rOKHH3 12 14 :=
  rowBlock_sound rOKHH3 2 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh14HH3 : RowSpan rOKHH3 14 16 :=
  rowBlock_sound rOKHH3 2 14 (by decide +kernel)
private theorem rAllHH3 : RowSpan rOKHH3 0 16 := (RowSpan.join (RowSpan.join (RowSpan.join rh0HH3 rh2HH3) (RowSpan.join rh4HH3 rh6HH3)) (RowSpan.join (RowSpan.join rh8HH3 rh10HH3) (RowSpan.join rh12HH3 rh14HH3)))
private theorem rSoundHH3 : ∀ d t l b, rKnownHH3 d t l b = true → subtree .paired 6 PrimeScan.empty d t l b=true :=
  hit_sound _ _ rAtHH3 rIxHH3 16 (fun k h₀ h₁ => PrimeScan.expand _ _ _ aKnownHH3 aSoundHH3 _ _ _ _ (rAllHH3 k h₀ h₁))
private def rootHH3 (d t b : ℕ) := rKnownHH3 d t 29 b
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem coveredHH3 : sweepHH3 1590435 1673595 rootHH3 primes 12 384 1=true := by decide +kernel
def finishHH3 := lower_boundHH3 1590435 1673595 rootHH3 (fun d t b => rSoundHH3 d t 29 b) coveredHH3
end A340230.PairedLeaf
theorem sub_H3 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro q m hm cases div lo hi good
  apply A340230.PairedLeaf.finishHH3 m hm _ good
  rcases cases with ⟨o,k,rfl⟩ | ⟨e,k,rfl⟩
  · exact Or.inl ⟨o,k,div,lo,hi⟩
  · exact Or.inr ⟨e,k,div,lo,hi⟩
end
theorem OMA.solution : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 :=
  OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.main sub_H1 sub_H2 sub_H3
