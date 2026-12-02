import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
section

namespace A340230

/-- The factorization tree indexed by its exact divisor count. Its prime factors increase. -/
inductive DivisorChain : ℕ → ℕ → ℕ → Prop
  | one (lo : ℕ) : DivisorChain lo 1 1
  | step {lo p e t u : ℕ} (prime : p.Prime) (lower : lo ≤ p) (positive : 0 < e)
      (tail : DivisorChain (p+1) t u) :
      DivisorChain lo ((e+1)*t) (p^e*u)

/-- Peeling the entire power of the least prime gives every integer an entry in the tree. -/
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

/-- A single bound serves arbitrary multiplicative partitions, including 3 times a power of 2. -/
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

/-- To demand h prime factors it suffices that h-1 factors could not supply t divisors. -/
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

/-- A prime divisor of the divisor count forces a prime power in the integer. -/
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

/-- The successive distinct prime powers of an integer with 2^k divisors. -/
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

/-- Every integer in the specified divisor-count class is represented. -/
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

/-- The exponent sum gives a cheap safe stop in every prime loop. -/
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

/-- With an odd-prime terminal power, the target residue determines its prime residue. -/
theorem terminal_residue {base p v : ℕ} (hp : p.Prime) (hlo : 7 ≤ p) (hv : 0 < v)
    (hm : (base*p^(2^v-1)) % 24 = 19) : p % 24 = (19*(base%24))%24 := by
  have he := (Nat.ModEq.refl base).mul (odd_power_unit hp hlo hv)
  have h : (base*p)%24 = 19 := Eq.trans (show (base*p)%24 = _ from he.symm) hm
  have tab : ∀ a r : Fin 24, (a.val*r.val)%24 = 19 → r.val = (19*a.val)%24 := by decide +kernel
  apply tab ⟨base%24,Nat.mod_lt _ (by decide)⟩ ⟨p%24,Nat.mod_lt _ (by decide)⟩
  simpa only [← Nat.mul_mod] using h

/-- Walk an arithmetic progression, stopping as soon as its power exceeds the cap. -/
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

/-- Check one possible contribution v to the binary logarithm of the divisor count. -/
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

/-- The initial depth is k. Each recursive factor consumes at least one unit. -/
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

/-- Reduce the prime-start branch to one reflected enumeration and a rejection rule. -/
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

/-- Possible factors e+1 consumed from the divisor count when peeling p^e. -/
def divisorChoices (t : ℕ) : List ℕ :=
  (List.range (t+1)).filter fun d => decide (2 ≤ d) && t % d == 0

theorem mem_divisorChoices (d u : ℕ) (hd : 2 ≤ d) (hu : 0 < u) :
    d ∈ divisorChoices (d*u) := by
  apply List.mem_filter.mpr
  have h := Nat.mul_le_mul_left d hu
  refine ⟨List.mem_range.mpr (by omega), ?_⟩
  simp [hd]

/-- Number of prime factors forced by a divisor count t. -/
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

/-- The caller can supply an over-approximation of divisor choices and terminal
prime residue classes. Their completeness is a hypothesis of the soundness theorem. -/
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

/-- A run of seven divisor counts, starting at `m`. -/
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

/-- Counts divisors from the list of prime factors. Used only for small smooth parts. -/
def smallTau (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactorsList.toFinset, (d.primeFactorsList.count p + 1)

theorem smallTau_eq {d : ℕ} (hd : d ≠ 0) : smallTau d = d.divisors.card := by
  rw [Nat.card_divisors hd]
  simp only [smallTau, Nat.primeFactorsList_count_eq, Nat.primeFactors]

/-- A rule selects one offset and bounds the divisor count there. -/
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

/-- The interval is half-open so adjacent checked blocks compose directly. -/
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

/-- Read a unary index from the low bits. The fuel bounds work even on invalid data. -/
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

/-- A factor of three in the divisor count forces a square prime factor, with
room left for all other prime factors required by that divisor count. -/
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

/-- A squarefree mask covers every candidate for the forced square when the
numerical bound is small. Divisibility of the gcd by the mask remainder then
rules out a factor of three in the divisor count. -/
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

/-- Divide out a small prime one copy at a time. The fallback makes the
operation exact even on inputs larger than the finite certification range. -/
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

/-- At each prime, the divisor-count factor must divide the advertised count. -/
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

/-- An exact initial divisor count always survives peeling, and the remaining
integer has no prime divisor below eleven. -/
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

/-- Inclusive cutoffs for the six squarefree masks. -/
def cut (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 53
  | 1 => 251
  | 2 => 997
  | 3 => 4093
  | 4 => 16381
  | _ => 65521

/-- Products of all primes up to the corresponding inclusive cutoff. -/
def value (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 0x1c443f2f861d29c3a
  | 1 => 0x75876a8b2c6d3039b0cd06a3aab1d037bd5fdf2eab001d7b6d95221389e29429d5b3ca94ca545d023e06
  | 2 => 0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696
  | 3 => 0x4fe43c99ab1d4b82fb62181608cdf254da35e2509ca1ed2c61a2bc632b4ab01e7665bdc31494e92728925dd7211e8f94b33cf972e2da39b982cb3198b48b74f444d48c40a4286b87bea0b342dd5b00cfd3fe713196fe1a8ef91bfdb256567e83d0f5e4ef8f6f9ff93a21acff3cb617353bc083f1ab635e8507d26ee4308e43ea5d24dde0b1c0b54c1ae384925f2bc1b4283dd5a1d6818e43ed2055fb92d7615f7aeeeb20453336aede273f9dbc43147355bed9561b3167d47f61365a5992721e1c3cd5e6b1b79446b05bc870771d736d4107df5b51059b9a3bff8319130832b54f6820037de9ea7b9cf653b6d1c0d9a37e82d299f2b2116364710c914889f6c5c434731116567cef6d762085c1ce7e7f208db9f843b93d4478594a76af1793d223c27d0702cd452d627568648bad61b1ef7ec587d8ee97c3ad83eef04dd264c0ea1dad1adea22ae802a68734da7e4a1312de6e133630b46620919769a561060cc0caedfd396a9ade2550c1603d29840d68d64c2926fe0d7d245f1819f8ec09ed98e718eb0c68415bd6dbcceb2ae3a354611db9601f72512100a679c9baadc7e2ef50684dae00f67df611174a37f0e0d4ab9828a78c8e5d7a07fd94fd92813231964f0475240b9a774bf08d679d0ff0f27ba0923366a8e3d56f04134f2f87b6acb0e79f4806136de2f7443a0a3d2f3a4716ec861f62dcfc63f58a181987d26ec1c05015a9223b822688cd18e8934197b55f94bd3fbbf956d93c74cb54193fa4235492be0371bac7c60c03b2d3ab16fac739a8b664739ac4334684779568f7ba8358664e5012ef9447d20db63182edebe75ec48aa62444146a198b25836d74d954225debb8bde3fd1fc702db92d856c497cf39a316cdb72d61f205a8eeffbbf4e1c08e4fdc500a6931ff93603bdb5302749b6faa6674a337c963c027a1af07146ea2a7db8fb555d5fc9a6c63def4697757c11e623c79733d1a9e1ed585af2fe3667580230c2bfdb9bb81938dbf0a7cbf93ef619c08baa76
  | 4 => 0x8c8adb36af6569a95372224afa6da5e9f7501a21daf44994283fd93c9928ff0472b37b16bd0f2938b4c7a7074b686bb867da86dc734fd61429733b6502c3789c29a37c433893c067b34c9cebb7cbf10e1d522c8c6743ab6b89b086d703cd88b3ae7627078e12a50f457af020bf21024dc42651e6116efcd649c122ec536dbbaff3289118d8c5a30d4e689a12e829b711ec7571e4702a79d15e52ea9cabe7cb7ad77f016d16db34bb559c53a1a6fe088c18a0d2b252a40f70a1a891f54e9c078d4447cf31b1aec3e49b95db90047e3b6ddd1d5b8f672e72c6cdbca823b35267959a71c0ee8774347c2892d6b4052f05ad3d4f7ccb469f114e4182da9eff9e61a9ebec0cf963430ebdd89296e941a547eda6ef7b814d202d4f5cf61d4d1c0f4b67cb9d13b53148151848762f3b5ca0a067c3e93a5a5b33b3808b19c61e81d571b79deeaa6245ac6fb91299b7b73705cfa16580b4ee9dc6fe1a158b662e6679050a5fb25752872516aff93f840e95d2f1a68b8d499ecef4521d7069b6a2ef0c45fa8f2cfbeaf2beec4a0b0787ea11b529adfdc3828124aac248571edd2f337b6918bfd2bdd3ed24897bcd1970b13ae244d644bdb9a06c7f800cef01aed1393aa63b93477593f54226e80a824104dc5ac72440be06ea0e2bb67fdca846f83410d2ec825f660d813e733c1cc68ea0d0865d4cad4e38c99897f54ed628e6f801624549ec72b171eabf9af5b9b227a2dcc73bfdabbf48147bfaed86fdcceb94a5c8abd392fc04dca04dc799bd5276616c36e3626abfa8ced9a685dc65dd231eab0e57f5a60ee2fc46bb0a3cd2b5ff170de6c80e91854cf8e1a2c79f2395965c33a1e23996d9a91fb8dc5f838f099e8c0327d45f08670c28b9e520b32c15a81dc62a245ded473078720a6a9a595c76a40ab87ca792a09f2c4f564267708bfde96fa7acc97744010619736afd70a44158cbac991ad0364ebb3887d5a72a2b0e3c0fa2df5d4f0249dff1379a482a66899ff8c73cc33d195a2b2916f1941df16cb2d5d57cc4a27646012656b6b5c1e096d919118df5a0adca81b6c08d570da1f8c23a110c4e12765b8b037ee785347452636cbb93ebcf5c650e551a559615b40a791040aeec4a695117dc1c4e2b426e60d1be5494aba0f9bcaeaa1a324891f07b2d23bf64dcacb23d329e2f3c5166ef502d4289284b2f4b13afd7eb97849d26250adaf96e6b850c315bf9a7df0fb8765ccc8a05d198a6e510c47fd515d1b2e98a52cd40b1ea231cd9e34218f3bc3b4c2d8cdcf3ae60c2cbebb8a50d7f41c2fe5f9269ca4b967d38aba99f7972948d3d8bf801af18224dd4d6af8645eea822523ed4e50126e62048cbd4f029ed89a058d0a937e761cb9d9d8633a35f6a87fc85653ddaf880a6a29a4ca100f2891b5162c5c7fd45fef2393997fb9a3c2d3f1d46f599a376a6a3676af79387ef4a6d8cd7d6171785eb8d42291531afcc0942899fdaa9ca8b70fb960c7967fc7537a3cffb2b426e0f3fc9b0eb4694a5ff6365a481c6133c0acb3c20e262cfcd3e0707b0407f5266d09bb2626190c28db2ccffa0254f6a21c16d9efae081bf0d9b9e70a4b78fc226e8f6805db9466ac4fb8747d4eaabbeb1a4dfd9b2f8d8fc4b733807bbd4054fbdff024780a7a1de8b476dd165250286a22d2563f6d786957489807f5200a4e4493f239555bf93ca515d5f183ff08c5c12eda23f9887a655a312bed9d3ad969add6fdb8e34e4bed5d1567b44f45a0057307021aabbef3929cf8996576f0029785dda3718cb7481e897f348fa4efc445de15533c3502104eda177c96da11748422ba332502f7d5dffcb944f53be3623c87e8d6131d8922161220d4af7dcb59236ad663e7a85d6dd49390f7b702233f9be052f7e659d9fae62dc1041744681d2fd4671abb7666b03641cd8367f9c514c58eaefd5410198d89a31773f8b45a710f99008a7c595195b518cec9ff3ee02e91e493069c6e91c8f73ca350e3ef3a4f7f4bc854b370b0c6293ba0c8777e6b4c55afb46c82ef1bf0174bc99b16a8e91fb663f8feb31209ea35a2f3c36ab972ed4e11c4fd3a3a43333a86f4f4bb10576d1f14ff81f4d3d22063e4c4313893f487d404518e04fe771ba18f10597ee160e1a4dc8ad0ea329ab5cfa3d2ba1a06b413c6de8fcdc182b2452e3ac895afef18c62d3e4b4d2c134500515990def467cf31d6a47d86e22dd9aed7a6ab778618cf70a9673e159442002933d0cfb0d77b8105a7a24ac83db9cfc5dc2826bd7c4c22395180c289d65badb31a6d690ade53bae43de95b6ed9302e7cc0382d145dbdc764d3beadb48a31b9040f5a53629bad66ec5b116f3277c95f667ccc8ac8b49373cdffdec8256d62fa392f39cd863aa39582f9ef082054f8b7115c5fa772f4322e371b1d82c4f086ed1b1d879c56762bf361cbfb2cf30fcad2f6a1b3825011d7019cd3e238706f50e5fe77103c5e7175e5d99736e26cf63bf7e29740d9089ef78c90cb60f882fb9a1e417a16de56f3a5d2395e83bd658708a4d0299814070a2961bbade9138a1fc4936f74adad188dc24cb28e57e6009149987301bd4bb49b9ceeb633891e93a17a8b185f454ac197c38cb12429c5a38d2280fae3bf39d80353247d94046a1fcb64873843d7a57dcdac1caae98ba0c5123dac69c942792b73b85472822680a51aaeac2b9542ef0a51f5e93c8ec4a0e967f32c8a0c5e350446b127ce528d6538f567a689d6cb8a14a528c21af79ccc0aa0b7606dfb768f46ddfe5f9581b578b4a26ea15008e633175ae2bfb98ace643a9d60064b808949861482b147a3adc400fb3acbe59d65314e8b0391f747c70a3d220cb046ce4ca60c41f4e9f0a63d5bea3181ef83cbab20b74f1a7cfe7dce0e57f2e930a53c2599cf10686711aa29c59cfb8dcf3c2bfbc7c2809a6e5ca277902bcc1d1defff69875199411e42e808e8cb3563791022962ae7dc0ba55f7d9a025b1fb6f4833129c2356ac954edb3b8b161b514b79af81a4867e2ae25c7fff1bae251b41c1386f1506e9902c30e938b7578444726f20998c01dcdf64c4d61bb4046a51522e82a283298da25f010f36b162750ea6ff241c8bc4fd49dc8aefe21f556cd4c8e20c57ba044135e4e2599c2aea0306161962f07eb1fec12819940c4cddb6b4a56cf891c75198f94a2392d2cd04edb49280c32a25ff21b70401f93bed118e9107b7acdf4a3e51d78cb5deb321d14aaef369232b4c92b917c1a39f1a31b8d6abe215bb793cfdb2dd5c696290b6dde0332cf5fcdf5a28570481329c77fa35047393544d290dc16ed5f6132aaef70b4e6035b7966aa0456897ca756d421c9776d08ed3b296fcf98b711aa4790ec9ce5d412217386f09cb27819ba4f45864b0857d3c0bbd4e022a65ccff7d0777a619a082375f1d243b831d13c433f6ffff4448728ecc81b0951e9d966edc4dd6bb0c546dba09258b3558cc25147ae8270ed39a365845174afe674acb687be74f28478ce1a956f34f0acc02a43be894f98287b782fe5e3a0203cd9b9523b9a29cffbbd9c5317543cba6333543f9315765b78f3f9c4914d46795b2d6bf9e523d70cc4036fef44d7cd82668b8b2b3bf1a93eeb7d866745f95767fe38f14e8fdcaad7657cfbf40718e6946f2384b8b3fb89f02cc5247e4604dc01a0694366605af6f493ef83d1841590908a3168c8a359732f4e8c3ca7dbc07344a234f93888c13781516853bc26859bde283e7ba8a0bdab01a8f75329a6fb43331a26cb127c54db43d22dfad4e0c5a2872e625e8ceefe4069422964194a4e11c339763abb1718f4571682ff140624686978f61b4620dac0ce274069bd2d8d05cd88fa455166cf4183ca988f8bbb1f76fc45e296d95ab4184ee17df540ec720f8e6d95cdacfadeddd1a8a284a2a5a3498332839f9058da07f9a481c1a920398b06d76ce432d760af696a4a1b07b70dca2e31cad5a3ffd83ab5b6db2766927617df5c8ffb90f6e145256e85e76a3f62d06e2c862f9678084a6afbd061519f77267a7367abc67c3392aca512497e68a307844faf07879902f95e10984c64aa741561742aa4620d99676380a1f5dc7a0386af6a2bdc767b8085762da40a334c35e4ecfb78b7d931159ddae4462e44d293f2
  | _ => 0x5ffa2bad4ea35a04327da80510a0f881646a47a75969c3b945c8e9522b2061dcb451dabd24fb2d6801e6381c36dee9569c3c504b10f2cee045ed71e339ac972cee688c7307d728eaa30064c689f6b4a3cbf86fc15ac3e9c53d4979b510a203d9fbd16e8e95521adc2e769d5b2521197dec038475f99bdd51384f1c798857164d2d96e98ae22acfb7d265015663c7c0a18985ee0b572d79f33b0362174aa177b393418b3f4de82b84c0c862bbc615c8e9119274f91b691dd411094a8f7f28eadd7a631c5630c99e37e72e68304239d68512e36938ce9d194a2aec74f303e055c66929c91d841f20223ecf61ef37e01ce18c55f91f4b8c0b9e747eeae9e62ea636bcfe7c5ef9963bf0029efbf1db10abe8412756595847eacce0ce6a2faaa4e91a364e78637781afc8c8936be524556fddd3800d88d2841e320fb0042bdf29dc74e95463c3c1d0409ae7c68c0bd7b76087923391071ee5a3fe90cf9e60e3dcaa1922c92811bd14d2ce1439f61f6dd19cc1c75c179cac2bae6d94cff694c53a87b8e1c972051c2cd0b15f1cc5018aad164720b7810aef0930819e79512e9d6dd97b9a04ac147b6ac8001e66d0a09838d8ad25b88de1cc8339069d743a49f847ebed2e26c041c4d1036761cbf38855e21ed804219845fafb068554c80e092a5862869c6d70ca7ed81922e936de433cb874b6d21a99fcd595e4fc4c9cc31fc24e78483bc712bd9fb5a456fe307fe5001f2f5920d54a5f91f528e69cd2e4e5f10d06eb23495a346e32a8f068fab67a59848b66f93657aa838bb43771d61a4ec66e3d33d364dc162db635e4e2d41ba4d0676acdf88406e29fc62c554e690aedf5712335e26f0445368e1e20fcc78b7e688bab4e08c312c4224e649ac809d14293a8d507e0b7eb3d6e2feaa4c2787f110b2d7b2f30c840738d2a5036b77cecf75a42b64ac92ee46032eca3bd8f818eec4579a6513efbd0aff4f9039894265fb344ffe3fce1ed7546cd371e125eab19558ea7b407ca3ed23b7c7e620f9a58d08ae5210e2bd66cc08967d418755fa0d0905377a313614fdd0f65e775b6f2920dd675b2b3e528fd47d7397721a5abdd78b96b7f3333c2fd7ef960ef2d9608c4e12f6d108a8e21435e8e9625c7d9f1523e15aae6b12118bd2769433c3859cdbf3914305defbc0b697f6d7544fc8285a6c73ccd01dcf50d1d2abdb895dc43501aafd7aa956dc86beaaaf7c1c2620fb898f8e3daa4999296a2ad9d156c6658123ee9c1e176334d51bfb324a56cf96d04fd98551f73ab8ed58bdcd7302ea7faa2db3a59264e4ef95b5fc19bc52f9bf3e301d5e7495676f21ac1a6c4d559736aea364aeae585d06173a0ec39401542615cb2dccf72f6f28190d829567ee10aa2857cea784476652dc97664a0113041d3c2db3e59304443bb7ff6187bb74da965b77630962b1e15f52733f339edeb79a720e78e85472be4794d547750f86b32d635b8afd594ef36ccb7b824ada73883ea2fe4f699a5ddcc79c6d2ba5aed22736bd9e76470871f08d54856cdda78c9c2e949a18f2b9763036551f010fc7c8aca95d23e3a20ae7e8137910f5398dee1fbbf5b0dca316cf5c1b8d389fe168f5165872a32830f8fbef3467e35eb120f78a7a1dc75fe55cdd420889240bfc188e9d01e9574f69a7e5b6e5ffddc010787f178dc7bd6f9c9284367b14fcaae69bb178a0f55115c596aafae28c1109fbd8929ea4ecf101b41c0c2bca6d0a0cdec36f32c63e478eff00d6a0a9b72c2d475a04fd6bb09941093c9ed57c2850e76a8c127dbcc7f095306c4ebeb82ab2418548ca5b581579f550fda7488ec8446a68b99ae0a7bd97618dff22e84133e839a3854b34a4bf609561f31cc02747d6a8a5e7832132480fd9f770cc079aa73659267b076245b03c08de616b53ea0a26a1945f93213d4026efc487aedfa75e8322d9a3027c7ea36506e309d36a426b5d33720004c4f491100ad6dcb99ea121687a32667b11077322435660d7467979e455b0382e963d769def4c4976f47fb62c24cbb8b2365104a77b2ddd24be97ed2c476b294282485fe7278b80042d5ddc6fb7921aad40c234b73784db7113ae81b7077a7fa5c2d6e0e7ffcb87d18454fd37aea2420102900ce305c67785cdd843fc6d464c679dc429aabb90b0fc5a001e1a6e2c02862c849c8e0ab975d7ad281f41e7582de111d5aa8e20606cd1ce35faa4c9bcd73d7488619282b110e7b32686bfd9d1da022eae02f25140770c2119da55f309cd49c365c56a263d633b1c2db127f2bd5a0f724875cb4d50112554b8cff93200ee28c726cf421f25c3e5c255b1ab41ee41063bc27a10380b6deef8724c830e6e1d127f25d4b90714fb22f0318e9ba60be9baff96575a1782019572601a4c9a9de182e66987e9ab127fdb56d60070873035ded72ab02adcd871206159b55a8339ab2e18c3217a4efd476c84ca83e77faea6fcd2dfb531b97b106d4be290422d031ce4cf41bff81e32514a3499e117315865c590ec7532ce2f01032e9074775432df7a54a8ca43c653f09859c1525a482f789dd535ab417003ddd2078b9ef5f792d21d9b121e07a126594777635e3adcbe098566caf81283243843564a0c75d3db5a21218e760e90e7430d882b27d056eb5b40a9e95d5af602c221eb263c0e2f4d92403b0686c61c4dc781286ed0aeef8e3e8d316a7193d3b9dd14e700778a56dcf11409750d1d1c7dec4b1206c6cfb699fd9798dc76008a54b10d1058580084b521bef07949657efe929bc02210ab52278f8738a3c77f6a9ce2fb5b0413e6a39683481befeab322a1023f31d1c00369363d6442966fecdb215426d47b2fac28ec73d273a6af7b3e29fffc329e48b9925f0de9a378f2dc19cd687daaef751c0d97675119f493492f232e802187e965112062773b64a44c99e61e66cbcbdd9f6f7fa57f7370b7eb82346ba4dcd0c13950267632539b567078d488d1a96562d094f58bea92da8157959fee309602208aa411fd8b9f38aad362ce27a613a02939fd9a5dd77719d06b0fddc6975404c1c7b34a17fe98c4ca22393d6b0148f3a1ddb48e63ade13c3efb778229b6aeb7675c819d50f8a0a2f4e76fe0d48cf4f9bb7aea2e6e8cefa08fec4f2615eca86370c4acb8ca17c1d43afcb5f9b84aab024be7b1cfc4ab2c97d646e6b9a15967cca92a40d19437677669e8ec11e7690cbc965480635c419b64414eb4a4434deac0e0f6c9689eee5af6ca6959a67fb6dfc45f9de06dcc2a38e01e7b880ce151c8885aeb9e5b513fac57aa5dbb2ec8f92110b96347e5debd710929b15973f41e5cd33e59297fea93a0b45f173c9753fcdc33828271c2f9dd7e142ee045f09fe3e185ef0ecd7192239e683a57c5cfb9e25f5dc3bd9b8f6fc066d006f6abe78bbaa44dd140cfe03b6dc1b5e23ee8ce667f65be32928b5d9fa4492d308d570877efb55fe16ce00503e1bf6956629e5e0e328a9fb37950f72953b97fcd8a8bfcd51ef53786b0e9df1b82b51afde944e315fd1d3cc11c9742a7d7734ec8ad702561c51c7ae39d55218c3b23a5c0af2ac36f4275e6b1f3cde75290940e163c428cd66f1111ea6b0a82e733284829bb3fae1a7d6a75eae04d9b17b8d749d33cf113fb4db1e61178ee54029d620a268b3f008771cbc51da3016c7786ad811f2fb030578e126271d94a712a4ec0f6ad16bd1445dc5bd699f539abb661f9de42abf84370bfa39553f013c5cfad64b6605deb76f80960f5062248ab189f8eb1c6f7d01ac77ea88c2bc9218e45070f66aec323020e1cf916510049304c953e63dff6474a58f2d3fb4c9c373df453522cfa09eff6f2b9ab174d803694bcd1869b5c67a701078e6fe487b2bce0bd6b7f96bdfb1d9d7d22b2884220eddbf3fc5142788c7b2f54b7a636cbf417939ac3799186bf08c8cde9f7cf6161c7ea11460bbc72c979b654a485f29cb4ae63838b1a0bf624dc50791a8152e0dfbb7fd86fa7909e025ef1dacac38a6c3e4d2a3fa6816c4911c4086e9cb0f624c4aa278103c93d27fe69c2f1f11766b6995d443bed969bd049f0e3c7a1e82cee5e70414701984490c95631b5231eac7133637065dfaf508bee710869d51586fb32739257bb90b9223d7a561d43f72a0b74ec9ea5d12bd0fd763c84a17a3c9faf1b445c777123c03a1681822348b95f0e8c52f6b1227ec85297aca38fb55641b5f22059c383dab220e3dcb69db51670ff6aef897a5965e82b6834c0038f7ab4c6cfa3aa7e373ca49cc5087314768be5b8d5858216c959d67f0037792f06ec8293e77411782ea6f087c6c17f9b577ec89ceda7cb88efcc6f7513909f458c1c6a2cf010b1800e69daa1a6586e7c6d47ca4e8f53a933313bbcfa7b2a8f641902204fa98fd29f61f4093bc51082857197c40daa6346d5869c3a8065fda21cfbddb16ed1087d1d2b8efb07bd2fa8f748eca86a2b2e5dc1b20f902b240892520ff335ef2664239b349a92741d273641e640b77a1ed2bb81aef87c69d453543408dd783ff72e809a68288dbf1fa0d99de6d98f913aab9db760b10bf739b49bf703c417bce3c63a522f5c0305e84ce4c755b1f9755c513f7f99b1e1ff00de2d19361a58d42e96b41c40dcf0a3a876f20780047afd000bbf1e61574568730692829b58f180089a4de0ea339c4840aad6c517e269ecb3036eebffaa19ebf039b990b924299310edf4be97c58b150596bf30c84b8bb6a27a21a22b1b901f45c4107af5a1620094443d404a93cdf142ebe32ecfff812a6020fd1db4124a2a2784a1893ba98f715dbbe3a3724a0cb9aa912212ee6511ce527c7050b350f1f8e41670c3fd6a1627a64dc0ead5eb4cbdc68ec613ae2a3cf647e91ae16698e2e07547e4a3288f64aa9ae8e33ece554d6087c25f52f7ca4588aaeefd92ee2d48ca6a3c0b44755a80a8659aebf4930d94638556e399ce516f4eb934d894d08faecb9bb22cdfca0428e941d962736abdd0ef300b1de958196f25b7fbde635e4db0cf4c26ceeb0348b928ca8b6e4c0e9b7e7e7a2a88760e7ffd532439da9900be1a2182b198a07aa55593637901fbdbad4dbe549bca9dda9347dc9ad533b5c9bd4b40d774b5bbde0057d9521748fd8387c2c6078143f7311a8ae37c8477154ae71e1464b330320c4d00356658d317f3e7264260d423b33256128a57a63007413cdc5361262d246a2a4662aaa43b779f342e5b0ae849f948a79e88e216d501727a5da7b407bba7136c396c34990a465566816d637fa9deaa176beda8fc41335a6072e9ab887b174bdc1927ea65dea778bdc14d9be61994bb75fb0eebd1c8d7d1efc1888d2d43b575928c784cb39ffdf98d0ca1aeea66a77508d165c41281affd39b78053affc8059e7d3545e211460562637ed263195b647f256701c23042acfa77984a485204c5c03ff6beb44ddfcaa3052809d3c0f6bb3458aae2633789d69e04b5d8bef0fd3e33aa4f5e4bf42b9c259572295bd17dee69a5dcfd95111fcd2a22b35aa6e0e97090f01c87becaa0b2050f9a1b23c3b8890a8264226bcf69c46d57d6dfc56285fe798892a9346ecf53efe533616e90d980a43dc5d3248b9b2e5250941f7a45050c0090bade2a8748fa53eab924939ef966c434c3e289d56cea316612c6a93916957b79cba71491f44b88327148a278aac64668e37bfe8e84dc21c55898488098b2aaab605ec863784c696cf7c15efbbcae986983c35113a5ebdeed43424a5bca08edc9aa2d7ea288713c1d2ffd696062f7e26889de7739e05fec3a2d90e14f42831fff082bf575c96247871cda3dc64dbff6710220ab45eb4f326d5212f97a61be38b872fda7259ed6040c82c1e8a4cd11ce78862eedb37df0a478680458fbcc9525ddd9e10fa0c59f64b52c163a295c45fd8d793e3a10fcc86d90357471b2ca1555fc819debf0731c2adaf823df232b937eb301459c31f95383c67fbe3b5ccff9982c02799e97dda63630eb11c0f568197d4f61d6cc7705c0339aba7f4e1fd97ef30b078de3c99fcce317b0d29e355feb4353b604e7b6f4ca2ec265786b137c8a2eb232352df43b257ea9120b18875298146449283685bd406b1682d802bdf31543deeee24e25534ba5af1a82e231e08408ba92baecfa90ab87bd92b25d048ccd9637620d55e12aaa17aebacc8054532b05a26fc2ac57c591b5697e6b2c984acb22742132f84615c74d5e2f85fe3243b979b9cfeb7816db8f284d67ebb8169a1641588590e9c39c2a70d47ebb643fe520d88ddbdcee75341cfd6cf9d7d7ace664d55b51d0ff65de714ba802744180dc106989adc71165b1bb53e99e4498a301fed19a1819c9f84d4a4c25273e9e5411822f51315e20a751d072cace5936ffb280aac42cd97f0bbbc678597d64e460e01ca0a18eda94bab35941dc4c1f5c1afa7d6c583fcc02887f820b9b1b0efa682cab79d4c01749fe1cc2021fd1b903656a89946c1f041cfcc6e90b3c64cc4d4e8406fdff1283824fbf085136e3c74f1a11c98fa1c4f0d2eef4ff370f28fd99900c2eb1ab4a00cb26c606cc263d90442ac64566d56e28c48d88d54182890d8a7cc31346ee14457d9bf593904945f6c2b98e9a09da8b9fe5431bb4280f0956afafc9a68a18e6282d54716f27802000bb3ce9902df771f263b0745c0795d5570ba830b8b61b9d9a0e3ec5fb4ddc886672d2a4bb917e9f7eb8865ffee133fa09997189f423f11df0e962b780f38d7eeaf9c140e1a6afa77bf61155a643392a1e6832c220e21ea4b6f53f524e9e18dcfa10504b3e3efbe3f6108207178750e3ce66edd660e23ad15eb1e0b0d75bbb9a6971d181ce6cbe1e2bff84693ad55864d303890a756e7481f90f01846e692a92a940c3fa54a499be34086a46dd332de054b7234e581c48c1b8c47ed1ef040dce1d8f05ee79c5494b7508df4179c4069979c705b96021825f1e4a9ccd2cbea8e660befaaf595d17dca0051c56ed96259f0c34f0f7edd748e2eebeb78af4c2425cadbc55e774f1a7f5565288c0953bd6f40c57aeafaa0e952ca6948a58abcee25330a69fef2d4e190a29bdba6ae7be26abb2c63f6decb80f357dfb943ed124fd42cc716a1164457ea6af845de0bf7452cfbaeba802045ec40914827d8e5fc621b183e2528dbdaf132a7dfd35948c0ae9f453b17e66141ff047f74b9a83e6101406b9c55594293c4b847e587c51d01308f0251d31f325f350a9367850d6e4633a47017979601e1cce155d9dd358e00a3d134d1a3aab6f8d807ff6cf4461bcd1632ef3ead0964dd39afd9f984c53dc30fd8121e0271f907108c192fb99c33c2c44509272479feae46630eb76dcc63e80aae7e9557892b3fcd2c7bb22c7c238a631a65bde3ceb07f9f011222608bf39a37b0fc310050710bcd549ef767f25152dde712c3d4f82fed65a2098ddbf7277b00bbadc81280f5c49a4d6256509a076c53482648cce25aa2c191c9e98497f253a23ff1579b6c150d0b800bb4048f31673a3f636bc17689bf22c5bbcef2cd4f27779c3d27e9926666c3df354811f6baea1932c73d89d2b755e474c72a561a841028cf4d4e2dcdc8271e28045cf7030a4f6ea382032c7d1312a6f9a4931e1e61637d4227c9d3916b010888d7218978bc251ea1debf96701b274337001105c1605c6c34ad4f3d83328ac4db18ba0d62a73cf8b0b461f153a5bf1e1dc6fdd33efae820d5ada69c194a73bcc809d28f202db46e78fc23aec9f871f068c89485373c2376808ee45082c326f4d87a4c4b6ef0ffba3aa0105c6b03998dd5c207185f48c4e6e63c3be86cbb6d6e28ffcfd1f09fcd18493bf6678de7601be77a5d37390a78bc890eb39cb4b6f0c47ff021d3a308f1bb470161ed540f375655e89e4ba5a5eab57dbd9072c0ca2c7b231ecb5cd0cf07a1231b98de57b7f258215ae7fcd8db04ca4fa9acfa7b49dd2dd1eee953a9f119c847e229e3eecb1d825ee7ef66ada2e6618bd758ecd093f03949ae207dfa8ab7de1dbb7195772a35b6788a9a77dc8cfd252d3c7b40f58601de184fe4e33bd1be23139deddd851fb0b709899c557ce08be9d4afacde5e5f8508acba619df8e6ed138a253c571c0e9d9c71c4b7f99d1ee9a705b606596dde932b31d79b7521ed6ce12a20fca304b8a652014e3a5452d1d70de95d1eba154365fff6fc1011ef7ca8e5fe6a109e20a4173f9918c3a68626416bf9c5b0a94a37908f3ba810c8e4e968f0778fd98258b8b8f346700c89001d726d56fb73dc9d3cbba4d1208c01f73ec2065ce539bd6ff996759d4a35bd51767a9373745fa06387a12ea6fb859cb2c601c2cd8615f08a82aec3addd0110d581a96db0b3cb39808bba18f1ab61568be2960c4641d245dc1568ac6348dcf3843c7b3665556847c8fe0ffaec3002c493d9495c380199b13aa7bf900d11f0305f6b9c6a45b371bf8437edc73aa16d29379c2691dd1109d5255c024e2d8da3932334e85754169ac4927cc8af1f80efaa04ebb7b1efce49fca2c5c64dc3ef9120c6df5a7cd70737c7d223f6977ea127a3e5f31d0445232e310642772ce18f622c4d846b85cce11d211b0ed19cbf2deebb1acc4c9c48672a3792fa35e7dd6d2b5f3b30445a475603dcdda179c093deacd8f71d36a48ba43e08036cc6b0f4aaf6a237e68bed05d94b90b59a8b2e16700d8a01649c83e2762ae132fe435fbada501a19c38fe22a78c68c42e5540092e5b9f68fd0309ccf1aef2d4fdbf1e407a1f13f5468c9c0cfc8c62f0adb18484dbb5d91d150b6ccf3c57d6fe416feddd440503b4b9a1447b938e6990e4d217d498ccb4064c637bcb18595b9ab8246712d2bb9069ea2b02f1b8c43211b637cee2127799e9d51ccc4ccb3c6f87ab50559be364346c49a72c3c598f9c1cd79afa812bde64123248ae2e444223ef29eba3bf96578f57e02fa3d72516fc9b2bf5280debc1b5e0af763f63459d93e061d78aaaf3bf78a0714e0bcfb1a03063a65c9a20ed1daa0f18f89d0494e4c75c7d520d39407608f475ab468f8116110e1f9a77b27145ab71ae06ce7689485a01577a38be07dbcad44fe121705f4921fd49e404bb24e62d6ef068ad91ae16eb5f8f55f282062d50dccea18984554f4141bd295454b298a468e2f92cc82e9d62bce8be68975d74ec198a7a2844ffa4f94de1849a14752911c85412d1d506d6e6ed28525ab641a4996ecaafe26190486581bcb1bcf3cb136060d1cf649c121e3041d84257c90af17cb514276aeb0e39339c746a739bf4a769bc5a7e27165d6f39b142745274e9c672453cddb3b613cf227f66c20316e45ee72beb7e5ac8bd69c19591e9d1a669837533f3852bbd841dec4c8e41cc32fe17acefb26fe57fa91321ad113872406db3eb72697544c7df709b9129944b9d99f6afe904181d5ec61d05e73eef170db7e46d264b1380c4189a0ca5e76a0b5b8712964064fd41bf706d9c834905d23a31ab5a039385d38e370fec63df0b86d876ebe3aaf011d3fdf93d7c663519737d32d71f7b5af4044a91d2c5c7eb0625886edca8a0295f4d2e8ead2b0d290b3b855d3e49880286cf720e5076299a10a7dc43cc6bd236fb47d28e5d249171be047fd000e89d08e065521e65955aacb118e071ca3193352072047c6ad97e92f7cf9d1a00384573de2440e946288cb2e8274539139d594a2116f747ccb03274763151adeeb946fefb4ee0ee85a4099f7152be87640163fcdb9a5769aa0cd19c16d8ea5ab883787ecdcd4531363c7f853b9206eeec6a5dad41afe757bccfc7b3c8a4f94b4218c9091ac1b2114aca5a45ee1d8feb57c66db2d467aed04c9310b5a1720d737ea1cc136bbbf6c8e629fd440f8457ba1ee728e72d8fcfa674b6a502d04b38175386a87cc0ad07ad08254be0108873dac1f80fdb92c69db8f9a80caec42c07145635efdf670dcaa89029a48e81cb3072ddc031307d743127ca6d484ee4bbbb657a00381de992c3d8ce01f68fb6ae1957190717e37b9bea454092e69ea72c8c13f2840d4a41d2b70e039b85f8d9219cefdc7dc90d2a516e8008a27ddb2f06c11614b70371fee3ddc84c9aab34d681f63b34a0dc81e82fad464cf2a0a734504d4f0263cd8c5d4c621363e3426b7af3ec4dc0a04ddc3d98ede9c6deec4d1afcd2a7e7861bcba72019f0b84d97b37154b1c7a7f456a6ac499098771214675670ee34af1171384552842583461ad35c0afcd1421a42059b9ed0786b99288dd516d132e8bcf6793908487ed8f15c8446cc35030749312b14445ed1dc6fc94f4e52eaee65d4c63155761c90d4e81c70d1f92d0339637eb3cf0d15d9c8464df9c87777f38a80aca3ba790f4d08da4390997ed24bbae43ae989d6758ac0cc3234dcac8443e80f0c512899f6ec2ecf425cc29107a3a2f1099feac2204aa9c11317e127d80255943855167bbbb4bbfee78b559d1eeb4611ec6cf7432c2505b396f5cc3788b78cb2003a1f2686834c3f791d6ef37d7a875575e09eb77ae4a0adfdea7a6efbad193079a7f8366b1566be8ab2f1f2aa63b8ba9a4db0b3b1b099a4947562e342d77498f17e4c1b7550c20b47e05cc851e31d5aeb576249787e8ed07f62f4dcef0fe457bb9fd85d6697f98e5ba5d4d9e221b06f6594ef7d83b7b34a3a310151e436f2ab06fe3b47ffa750d0c5e0f456db3de45a064af194eae3e37fc01e4d00da7157a89bac83da0d6547cc569da6f3ce41be8f48c546daf2d6b060ae0e1ac66e9ee2e1eaf767577242fbc7bfd0d4a0fcea6bb5e0f816e84ddda33f7c54f714f0c389877c8f91485e7bed31701a1a1bef244bdd508b48ed7bc3292f0f45948a0edbe8573a9269d1c79f662caf407f02ee57374a76b2e719a43e51f3e409d5c7d944e1e9598b488499c065159bd11f3754acfe44d913b25f40a8f35e1740d6e5badfecaf067c0e7396f19ae0559cf5db3ab5c24082268e2f274b1d514489b4de0aa446d48aed8dc94051e4c520c6cb49b3123a6a6fe47f1d540c0e654b3eb951874b7ad7f70ed85e27140e5900477de94222517f9632127f567e1af1412b6a897f8252ccceeba8736b2b7681a25f953488bdc5622b843f02711c5f5c6861488ea927ac20d6ede2379f97250840262f9f42dd7402bc99e7d61879d8ea2882d60da8c3c38c556c8be30ac86d396b71b16bd07480f60ab462a7a9e6008438bf4d8602e474b6e62698169243159ae0a717f309878119fed2f8db42f4d345fa1d861e12585ee2f731083db9f378e2ed0e5fa84a42981dc87c5761d4919d7fc43c667974700a2b82a5306dddf637e207c5b2c539de8c9f7af4b34ecfc1bdd1b697d24e85d3161951d728f773b1c84355c7811013fbcbec1f9329b6c72797b751e0c27026d9e434e51733eb0593231d259a4ab6aa41db3b64f9c91b6ef40a8d76c7ba514d5f76fac515962098494dd56d43a0af0d9f646650b4adac58f84577f68aaa95cb7fa88086dd5c0d8332914540b022ae16fb55c4bd65b10abf012d9dd9e362a2f33fe071af582c27cf6ac35bc9bb4ce5cfd3c9543560635857fd8e9ab02089b535fb9a2e2223131755e4aa139cd964a6bdd430d8ff1bb2ca504fcda20d47bbfe1c710204bc0d8c36094a55e4194f41dce95652f26b25fa25fe5c03e0b68158a39d20a04f8c0bf8497d4ab20157a7536f56e07620fdfaacd310a6b4a8e4fb3276eaf487a43e463bdd2dcf8e04838d0374ec52d81933b477a083e26ce37349090be0a3a862193744955857d0bdab339d87b185b9af67742cbc313828b1e8831f7f30522f668a3bb56c3cc45f5e7d48885e56a13b14bebbd82e1fa500aea45aa3584e2c740821ba4e9c45c655f9c5e6c71ae910f725efd9d7166306e1fc103767696c10cf8bb78ef69cbd294c45d87b03457e66716208ca251241e4277dff8c17f6af7c2ee19eda81b4e9bfc21ec7b68a2d1dcdba5a0e69e6be76ee51e5449c39e083666111640781a348d4e512104e488a3a9e85e1f58fe25e65eff4e42545f71d69c92d2b71ea3948f4af7e5bd5a1f3cd87f0bb474896b623f48b6328e2430df70a4eed5d6d36d0a922f8400d5ca70cf7edbf46802a05121b5ebb4f80ea9056f4bbd6cfe621839eafc9773ae3b66899edb16b7ed7ff3063bcceb868bcb4643afdf1e880de5be407f84b779cc85a3237fdc48819a20aa9b4cb6c8c9b75667bc0584f134beaef3e96a9403040132e505aca4a04b7dc294fb31aff3e0a23eaca698f111022ef05257776d52ff949730e4bd8fa5807d1e976468380bf090a52200cb28c821698ecb99e5badd6648c4887eaadbfa42bd927c1d014fb4ad0b5b2a6ce423a7253f9b5664cdb4e0e5108f51cb5544d75be698ce676313193113f22af8b3fdf9f7c689f4ad492ad508518c345709834e3def26fad6ad474cdceb194360ba7a87a6595d80a7f09d2e75dfdb2f9ad89569462b3e8162912d3aaf8ef65cb641b6efec746405420d3228d2d7d090701b55e76c87eebc70579a83e429524be664c10411d4e76497d13afda0a2299ba17e6da685aeeb1607a0bc6fd6820d663635e58d2789ada460562e1a314f03bc4d7e842de1c1518cdc73f70115e669988cb5e0e55b9449ebeb9afbf762cc82e4ac84fe6272564e9eb62f1a1eff3989200b4ed2eae16853e14d7cac2cb9e8af564e705c899a499b452ebfc419980100c708bd00cd0f633c773abeabf35a5d70186c63c7e43b9a4cdbcba1be99f047fa2e53e7194af3247bd2f9f0556a06346f296717812f635203e24408a4525cfaacbfadf3d30f38384d95e301b287f62f0a593210f673f78df0d44a9e6d09e3791c4e42dcc562aeaca2aa77fb0a491aa87f47f947aa83be3a46cf7d09ad14f6c8b50cecb5a4f03d027f10e1e1c9356133e963d65777954e26dc3d58be0652a42a6b8381c01ce55f7435e6957fe9b1951e2c01539292497f59fb074bbcc98e82375e4d40ce89ae9a0dd12f4799e343f73444c8ccb0680706c95628a086bcf01aea3265f17ade8a07c1905040316753b2661465ca91485d2d14a8480fd2add5b7d0be99f5d3105d8473f432b87543790083a7da9b6d5d084938c926d61703c722f3eeb6a279f148e762ed9c88c3c18d382515b0b5a63fa01c2d607eb06aafd35c8aef247bab1a6082bfe329ef8a94b636cd8660499fec8e09cf14250c964f80d497182a3e1989f6d5b78389e96ea85d7b67842680ebfde46d978dd8ba33fe97652396c14b532c9c387fb3630fc5e5678b5ed7c7bfed5c237170fea0f758670280d371d67b47ff6c50f1289dc736f801c4b8819531600c41726e0a40810db7e86ee49b3d6c4daf2a063ee207934cad84db0e010a78152feb8f1c9e9eb48ced9c4323aa960a32eb01b5b1c4db2b7d5abbacba7f46241a3023c08bd70bf283b7e3027ed6c2d3e06388ce14992eedd21cc5943a5c795c890b677b71597deeee39957e8362b47e8c74e58039b4e0e175a54a853bbd049ac964ebc6c458e4c5dfd65c68d36a0987d913d406d59a6db74d437fd5290a6c7acb8382b835a730684a58bd3c4809b6ec21de46ac5da55ee4612c16364fd89a85f8a06aea34eca714489d44eeda6239b6b8d8c85900d2575c9140503ef21f897eaf5e80e3ee40ddce6f1d1f35934dc2b542cc28253e6dc9d971b6460ce85b8cea1a833baa3ce78c6f78ce290f88d7d37a053e1d51419a3ea3b1687cd818de85e2f3ed21478d687f609009061ce21b768cff47ed9647c60ef12cfd28b82e7f1aaefeeb29e126845d2369e4f01a6a21be63f7d3e07d18096be3e26ba8a06defdc28ce90b0576f57984d6db477d3bec4d697eff34e9fb36a378a0d9ab2796eb4a036fb35624112388ffd6252adf53942d3bba3ed321d65d3d8205fd45263102fede7b00950516228a8b5318ee29c51c2fbe2d624016c296d3cb42adf941ef555ac38e8d6feaa55def4b89b7d1b10e303298e24743275c58fd6c7b472e5d6b74787cd826f18125f8bfe5268872732cf77f7e99862d7d4564805fd28235890ae2f70d4ce1d3d88ba74e03c717de6f513f5c7e2c3fd41c76ae63a1091924cb17727c194a30fdf5056c9f3ac939129c3770400479b158d7403721c7a12ee81ca453affe24fc1b42fe3e5de0b6240d0eadb2d04ad34ab86c33ba8b6e1b1f9125ae8c1456ba0950b716c12a33900c8fbcfffc4eec6b4ca0c4a2fdc33e0ca0deeff01cb5e7f5291eb6185aee662027e4ad95ef3f2b329aaa3719d6eff1b01c6294c5721d57ae41fc0f604bd5a98b8ebaa4b7c751600aeaf097146938e8b901f6bbf88af531c7db6da7e7c9d26f95b53c57006a53d940c3e94a8f9638ace9ba7769569add350952cf6a3c8974a47104439be8a9cd7789a456aad434a5ba4aad4667093b914c954f0b5260222c7d1e48b7d4ad7ea09016666c11499e4083dcb31e16fd98af93f7987e7735119e73c0082d88c63ed0613f3baa6efca9cc1369d6a8e262c30b580aff74296d5d386697c8d1398b1f3b8d1eb025cb4cacefa83b7cb9cfc5d2f3a9bead719d03c4742930a773d0556e9533e11dc6688cea408114ecad5cbc87430ae4913bdd0680399c643a54d5e117d796bc5b860c33a6d558ffae0ff7a98f87d04f3544d6b472bd33bd10a0ae5800f24cc14e73573f2163ef753d6c3e9f361cb02e3153f0d652eada6ad61e776166a7dd1d43bce16179efb3a29ccfd8f1e842818c1788915aaeae0635c8dec3aecbb0bdec7d9ba08045ca0f3b91224093ab06dd6390d42f2213079760afd19ad1c18e4101e432e5d19def57c791865dcb02e6050671ac11bdbd4c52cdc7d4e0f5d4f87ff4e7a734cb3ed0f0fbf4dec2d69f553a2316f75c763327695ee1c87d8ef13900be669dcb36bc400fbb57fcad39f5f3152b0e8cf519c7f63d3694e7050c6b8b564269aa42964d89c4a71dd3b9412c5a344846bebc1dedbe7e17801c8d2f2129c9b4185b26b120b579fd0612051adcc8937fd016f1dc6c9d89a483bf045436f32300f12ef53e981bb07c50453cbc1f4352c9ebe1a7f05a555614adc6d47d85e51df5acebeb66c4d6b26f8d01f1bde67486592d8eb646ac81d67f6cc2fcbacbd2034e3090ca0709f0defba2d8e94c81c99362ebe0aaaaf4d7cbca108cfd75d7029a113095c3a17a05490ab5cb0dadec734e2ffacc5fbb743b98a704060b628458fe930a6073b0f7a9b056312ccc3d6c919571e596c6a7df8c4b4fee8dd6cf4e40d5d48ef9e100e6f5a6f8b2280e5f7a4d48f6ac7260567183248d027a672db86cb695a9b92c5a0b6a9482c4a9961456c4b7de6ddbf5cbb897bf9411739edc4f5ec8a1faa424bd09310ef27e86a1bc3642efe1f5a121be175d6b68d4c2e1c56a51a63972543aa32aa967715b26e39b72b8d9b4f60a91ceaa3da5fdae47b8dbf6e56a6eda40e1943ae5e8d71346f278b7a5e5dcdeb7220ca27388fa608ebf5644ad1bdc5d445e1ba1d32d83902837c6e900fbe932bf2ba71b84753f5149b03b735c1a8cc37c9b79c7f4881d28c319e25edea46f2ac6986ae907a7e595d4fe151609e19069211c9c0a88ae4c65b32f71b183c391f83f781d869568b67774927c72de71c98157cbdf2d3b56de569418d23b0004d8f09ace0b7684d6f9ad4433cc7ca471a8bdbd4b4b396fabd9db448e983e8a699949e10e6f18118c5f04fc90b150309dfe40fbb7cfae057e99a9d6e508c9449c59c5e6d133620934577a470e006bf7454b79a11d6fe232ab7dbc83296d7d31414a85ef055fd79f665dfd9001f68acf97920d0c7ec01f12ad24af68ba7988f4305b82925e68442dbb69ac7e07a5c295121537ad12ce64949ca350873a0ddae726610f46a6ccaaee0d89514c3c7d964d642359323bafa732fd39861d0eb1792cb5d29e9e67379ab2631571661028a6b32ab7b7d2fb3d5162a5061eede9ad2ab2dc8e75fd7d3cff6cb209f86ee322af01c03c19d03647cf1718e0235d0c08d1f74437b0147672b4feeef311e62b36896284066c4913c9ed12b956bd0e3b486025c292f26d6f706d211e64f3648c91ea63cff91046ed3a7257dd3d2c6873fb6614dda46ca626c88faa5ea793a7ce0712bd77a7445bd51c6dbcbe3b736bcd969d4bcad019007cf738549e1c6f90c535800790e11eee6215bf8052a61fa4db261f3b36bb0f6f44ff84a683eefdb679bbc6af3c4ff74d491b9b814c8e7f37690fdbf01fbadd989e6019ad978e5121e26b1d4bdc4c1f5faf1c533656b9c17ac5c31f5dfed3785a71b14c2f29245951b253afa2cdb6866f51245ad6fe690393515f129558b049272cacd52f412ea20600a51100e6d528fd7d37f683377a2e69dd36ec3ebd87ffd278bb948075eff51477404104643c1736a28839f8369b185349d5a8e10d9f9688c74ed10848442f5155d128f36b8b1e5088dd7c74fd63ec6e66d2de68956234e899b1136d1d9ddabb35a70690b71fe5d362e89f09f8c0e5f1337ea83369888b726806add4c2bd94e81b7baf9f4dc348d70db03998bc14b59daa253693293a11d1fec6b242000da70dfaec80aafa0154ce2ea8d922bfd94cdd67796c5a24bc7ac91f11e00f639ef1d034a0409e285823e7893bf9ba5f9e14adcb84611c7a08d9aec66ecf48d15cf65f008f32c0c3b0cb9e40db87cba1517256cc1d2

end A340230.SmallSquarefreeMasks

/-! Squarefree masks for the bounded divisor-chain search. A periodic binary word
marks all proper multiples of each eligible divisor. The word is proved correct for
the entire search interval. Numerical checks multiply disjoint slices of this word
in a balanced tree and identify each of the six constants with its primorial. -/


namespace A340230.SmallSquarefreeMasks.PeriodicBits

/-- A finite periodic mask, evaluated by a single geometric quotient. -/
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

/-- The fast quotient is exactly the sum of separated one-bits. -/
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

/-- Bit n of the finite periodic mask is set exactly at the first k multiples
of d, including zero. No assertion is made for the degenerate period d=0. -/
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

/-- The inclusive primorial after adjoining one more possible prime. -/
private theorem primorial_step (n : ℕ) :
    primorial (n+1) = primorial n * (if (n+1).Prime then n+1 else 1) := by
  classical
  unfold primorial
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [*, mul_comm]

/-- Product of the next n integers whose corresponding bitmap bit is zero. -/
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

/-- Setting every second and later multiple of d leaves the divisor itself unmarked. -/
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

/-- The wheel visits all primes as well as some harmless composite divisors. -/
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

/-- The bitmap begins with the two nonprimes 0 and 1. -/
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

/-- Split the bitmap before multiplying so both the extracted words and the product
    tree stay bounded by the size of their own interval. -/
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

/-- Evaluate a checked slice of a given global nonprime bitmap. -/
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

/-- Starting value, initial divisor count, failing offset, and a factor that
contains complete prime powers of that neighbor. -/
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

/-- The largest selected cutoff is 65,521. -/
def rows : List (ℕ×ℕ) := [0,1,2,3,4,5].map fun i : Fin 6 => (SmallSquarefreeMasks.cut i, SmallSquarefreeMasks.value i)

private def Valid (z : ℕ×ℕ) := Squarefree z.2 ∧ ∀ p, Nat.Prime p → p≤z.1 → p∣z.2

private theorem rows_valid (z : ℕ×ℕ) (h : z∈rows) : Valid z := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨SmallSquarefreeMasks.value_squarefree i, fun _ hp h => SmallSquarefreeMasks.prime_dvd i hp h⟩

/-- Once the size inequality holds, exactly one gcd tests all squares up to the cutoff. -/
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

/-- One packed row represents a depth, remaining weight, prime lower bound and product. -/
def rowCheck (bound : ℕ) (primeOK reject : ℕ → Bool) (row : ℕ) : Bool :=
  verify bound primeOK reject (row%8) (row/8%8) (row/64%32768) (row/2097152)

def RowSpan (ok : ℕ → Bool) (start stop : ℕ) : Prop :=
  ∀ i, start ≤ i → i < stop → ok i=true

/-- Store an arithmetic interval and its proof as an ordinary checked data declaration. -/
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

/-- Modular binary exponentiation. The fuel counts exponent bits. -/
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

/-- A one-sided Fermat test. Its rejection proves compositeness. -/
def fermatTwo (n : ℕ) : Bool := powLoop n 38 1 2 (n-1) == 1

theorem fermatTwo_prime {p : ℕ} (hp : p.Prime) (h₂ : 2 < p) (hhi : p ≤ 2^38) :
    fermatTwo p = true := by
  have hf : ¬p ∣ 2 := fun h => (not_le_of_gt h₂) (Nat.le_of_dvd (by decide) h)
  have h := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hf).symm
  rw [Nat.totient_prime hp] at h
  change (2^(p-1))%p = 1%p at h
  rw [Nat.mod_eq_of_lt hp.one_lt] at h
  simp [fermatTwo, powLoop_eq p 38 1 2 (p-1) (by omega),h]


/-- Product of the primes through 997. The sole mathematical fact used about
the stored integer is its verified divisibility into 997 factorial. -/
def smallMask : ℕ := 0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696

set_option maxRecDepth 4096 in
private theorem smallMask_dvd : smallMask ∣ (997 : ℕ).factorial := by decide +kernel

/-- The trial mask covers the small divisors needed for the factor enumeration.
For a large input, the test may pass composites. This is safe for enumeration. -/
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

/-- Skipping a composite interval keeps every possible prime in the enumeration. -/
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

/-- The next admissible integer is known to lie at or before the next prime. -/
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

/-- A tree state packs a depth, a divisor count, the lower prime and the prefix product. -/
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
namespace A340230.CompositeRuns
abbrev Counts (m K : ℕ) : Prop := ∀ i < 7, (m+i).divisors.card=2^i*K
end A340230.CompositeRuns
namespace A340230.HalfSplit
open PrimePower ReducedRuns CompositeRuns
open OMA.S_oeis_a340230

def exponents : List ℕ := [0,1,2,3,5,7,11,15]

def checkedState (e : ℕ) : Bool :=
  subtree .half 6 PrimeScan.empty (if e = 0 then 12 else 11) (192 / (e+1)) 6 (5^e)

private theorem exponents_of_small (e : Fin 16) (h : e.val + 1 ∣ 192) :
    e.val ∈ exponents := by
  revert h; exact (by decide +kernel : ∀ i : Fin 16, i.val + 1 ∣ 192 → i.val ∈ exponents) e

private theorem state_sound {q : ℕ} (pos : 0 < q) (ub : q ≤ 106768415253)
    (cnt : q.divisors.card = 192) (lower : ∀ p, Nat.Prime p → p ∣ q → 5 ≤ p)
    (allowed : SquarefulTrees.allowed .half q = true)
    (checks : q.factorization 5 ∈ exponents → checkedState (q.factorization 5) = true) :
    reject .half 6 q = true := by
  let e := q.factorization 5
  let s := q / 5^e
  have hp : Nat.Prime 5 := by decide
  have eq : 5^e * s = q := Nat.ordProj_mul_ordCompl_eq_self q 5
  have ps : 0 < s := Nat.ordCompl_pos 5 pos.ne'
  have cop : ¬ 5 ∣ s := Nat.not_dvd_ordCompl hp pos.ne'
  have hc := ((Nat.coprime_ordCompl hp pos.ne').pow_left (q.factorization 5)).card_divisors_mul
  rw [show ((5:ℕ) ^ q.factorization 5) * (q / 5 ^ q.factorization 5) = q from eq,
      Nat.divisors_prime_pow hp,cnt] at hc
  have mult : (e+1)*s.divisors.card=192 := by simpa [e,s] using hc.symm
  have ubE : e < 16 := by
    by_contra! big
    have bad := (Nat.pow_le_pow_right (by decide : 0 < 5) big).trans
      ((Nat.le_mul_of_pos_right (5^e) ps).trans (eq.le.trans ub))
    norm_num at bad
  have ok := checks (exponents_of_small ⟨e,ubE⟩ ⟨_,mult.symm⟩)
  have sc : s.divisors.card = 192 / (e+1) := by
    rw [←mult, Nat.mul_div_cancel_left _ (by positivity)]
  have sd : s ∣ q := eq ▸ dvd_mul_left _ _
  have chain := divisorChain_of_pos s 6 ps.ne' (by
    intro p pp divides
    have lo := lower p pp (divides.trans sd)
    by_contra! low
    have : p = 5 := by omega
    subst p
    exact cop divides)
  rw [sc] at chain
  have val := PrimeScan.tree_sound (SquarefulTrees.bound .half) (SquarefulTrees.allowed .half)
    (reject .half 6) (if e=0 then 12 else 11) (192/(e+1)) 6 s (5^e) (by positivity)
    chain (by simpa [eq,SquarefulTrees.bound] using ub) (by simpa [eq] using allowed) ok
  simpa only [eq] using val

theorem four_prime {p : ℕ} (hp : p.Prime) (odd : Odd p) (small : 4*p<213536830501)
    (h : Counts (4*p) 6) (checks : (2*p+3).factorization 5 ∈ exponents → checkedState ((2*p+3).factorization 5) = true) : False := by
  let q := 2*p+3
  have qodd : ¬2∣q := by dsimp [q]; omega
  have eq : 2*q=4*p+6 := by dsimp [q]; omega
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr qodd).card_divisors_mul
  have h6 := h 6 (by decide)
  rw [eq,h6,show (2:ℕ).divisors.card=2 by decide] at hc
  have ht : q.divisors.card=192 := by omega
  have p3 : p≠3 := by
    rintro rfl
    have bad := h 1 (by decide)
    exact (by decide +kernel : (4*3+1:ℕ).divisors.card≠2^1*6) bad
  have nr : ¬3∣q := by
    intro hq
    have hd : 3∣2*p := (Nat.dvd_add_left (dvd_refl 3)).mp hq
    have hdp := (Nat.prime_three.dvd_mul.mp hd).resolve_left (by decide)
    rcases (Nat.dvd_prime hp).mp hdp with h1 | h1 <;> omega
  have lower (r : ℕ) (hr : r.Prime) (hd : r∣q) : 5≤r := by
    by_contra! smallr
    have rh := hr.two_le
    interval_cases r <;> first | exact qodd hd | exact nr hd | norm_num at hr
  have hr : SquarefulTrees.allowed .half q=true := by
    obtain ⟨v,hv⟩ := odd
    change ((2*p+3)%4 == 1) = true
    simp only [beq_iff_eq]; omega
  have a := state_sound (q:=q) (by dsimp [q]; omega)
    (by dsimp [q]; omega) ht lower hr checks
  change ReducedCheck.alone (2*q-6) 6 6=true at a
  rw [eq,Nat.add_sub_cancel,ReducedCheck.alone_false (by have := hp.pos; omega) h] at a
  exact Bool.noConfusion a

theorem four_prime_lower (p : ℕ)
    (hp : p.Prime) (ho : Odd p) (checks : (2*p+3).factorization 5 ∈ exponents → checkedState ((2*p+3).factorization 5) = true) (run : Counts (4*p) (4*p).divisors.card) :
    213536830501 ≤ 4*p := by
  have notTwo : ¬2 ∣ p := by obtain ⟨a,ha⟩ := ho; omega
  have cop : Nat.Coprime 4 p := (Nat.prime_two.coprime_iff_not_dvd.mpr notTwo).pow_left 2
  have counts := cop.card_divisors_mul
  have second : p.divisors.card = 2 := by simp [hp.divisors,ne_of_lt hp.one_lt]
  rw [show (4 : ℕ).divisors.card = 3 by decide,second] at counts
  change (4*p).divisors.card = 6 at counts
  by_contra! small
  exact four_prime hp ho small (show Counts (4*p) 6 from counts ▸ run) checks

end A340230.HalfSplit

namespace A340230.HalfSplit
open ReducedRuns PrimePower

private def baseW0 : Array ℕ := #[0x15c5800402d0026,0x210d00040330026,0x20860040340047,0xe2c00c0240047,0x1d3600c0180048,0x11c4c0140180026,0x3789801409f0026,0x532320140640026,0x7030a01400c0027,0x9183e01400f0027,0xe801c0160088,0x103e401c01e0026,0x3886c01c0450026,0x4632c01c0a60026,0x6f80240250047,0x35c180240460026,0x49c040240840026,0x5507c0240640027,0x23ae0240310047,0x2475802c0390026,0x3dc0802c05b0026,0x2b1680340390026,0x25420340220048,0x1a6ce0340340026,0x1a54003c0280026,0x24e03c0070089,0x1c9c603c0610026,0x24dd00440250027,0x73204400a0089,0xfc1e0440460026,0x228e60440340026,0x106204c0310047]

private def baseW1 : Array ℕ := #[0x3c2204c0150048,0x2880604c05a0026,0x3fbe604c0700026,0x4875a04c07e0026,0x1c1c0540280047,0x17e360540250026,0x1d8720540330027,0x52d920540730026,0x2469c05c0b40026,0x283c06402a0047,0xa6680640160026,0x186a00640340026,0x331300640600026,0x12dc20640370026,0x5d3360640630026,0xf45806c0150026,0x304dc06c04c0026,0x46dcc06c0450027,0x4c80806c08e0026,0x5de06c0180047,0x587d60740630026,0x1385407c0250026,0x2784007c05a0026,0x4e8a07c004008a,0x80840180109,0x9be40840240026,0x222e80840a90026,0x4223c0840570027,0x141520840180027,0x4a9960840600026,0x2820808c0460026,0xc09400f0109]

private def baseW2 : Array ℕ := #[0xc3c009401f0026,0x395a00940460026,0x23bba0940390026,0x142c09c0220047,0x4e2a409c0570027,0x17bbe09c0180027,0x2409e09c04b0026,0xe9760a401b0026,0xff8a0ac02d0026,0x1e7f60ac0250026,0x32d5a0ac04b0026,0x330e00b40640026,0x3a3b80b404b0026,0xe65a0b40400026,0x1bba20b40310026,0x26d5e0b408e0026,0x91020bc0100027,0x357f20bc05a0026,0x6580c40160047,0x2a4440c40420026,0x1ada0c40250047,0x390ca0c40870026,0xf0ec0cc0240026,0x2a9280cc0370026,0x16d560cc02d0026,0x1db800d40930026,0x362840d409d0026,0x4da7e0d40870026,0x30d2c0dc0540027,0x3e2740dc0520026,0x1f4e60dc0330026,0x10d440e40240026]

private def baseW3 : Array ℕ := #[0x130d00e40340026,0x2b7d40e40630026,0x3b0a80e40a90026,0x13120e401b0048,0x22d2a0ec0370026,0x16680f401b0047,0x59020f40100026,0x1028a0f40100048,0x1fb5e0f405b0026,0x5a2860f406a0027,0x1b7cc0fc0880026,0x17ce7c0fc00a0028,0xadfc1040160026,0x162741040280026,0x2760c10c0340027,0x4756010c0700026,0x1d09e10c04f0026,0x1eeb210c0330026,0x167011401f0047,0x2d52c11404f0026,0x477881140a90026,0x17b461140450026,0x5a5ae1140780026,0x2bbfc11c0570026,0x3707411c0c90026,0xea211c0130047,0x1d7aa11c0460026,0xd141240450047,0x22a7c1240220027,0x4c5ac1240780026,0xc612401f0088,0x946e1240150026]

private def baseW4 : Array ℕ := #[0x6175e1240610027,0xcf0812c0180026,0x3f1612c0240048,0x23e6a12c05a0026,0x65f7212c0720026,0x9f81340160047,0x1f101340280047,0x2706c13406a0026,0x38ccc13404f0026,0x2a321340250047,0x23b1a1340280027,0x3ac3e1340930026,0x497661340810026,0x59a621340870026,0x18ce413c02a0026,0x101aac13c00c0027,0x18c82813c0100027,0x1cba13c0180047,0x3df9e13c0420026,0x1b2c1440330047,0x1c5bc1440310027,0x210ee1440700026,0x1706414c0720026,0x3ccb014c0ae0026,0x3e80814c0600026,0x193a14c01b0047,0x1681540160089,0x1935c15401e0027,0x2a21015409a0026,0x39ae41540610026,0x4b7441540540027,0xdb61540180047]

private def baseW5 : Array ℕ := #[0x1fae1540330047,0x1482a1540220026,0xc5b415c0370026,0x19afc15c0240026,0x3013015c04b0026,0x3d10015c0630026,0x2176615c0600026,0xa41640180088,0x120616400f0048,0x20de1640310047,0x441e61640750027,0x4e97a16406a0026,0x1a20816c04c0026,0x4573216c0930026,0x1b7541740240026,0x4d7221740720026,0x1abd017c04b0026,0x4056017c0840026,0x43d3c17c04c0026,0x5454c17c0540027,0x10e17c0130088,0xac18401b0088,0x319a41840400026,0x22da18402a0047,0x339161840370026,0x1b02018c0330026,0x1887a18c0310026,0xfec19401f0047,0x2c9301940630026,0x133e19402a0047,0x246e1940150048,0xbad21940340026]

private def baseW6 : Array ℕ := #[0x3854819c04b0026,0x4de9819c08e0026,0x228a619c0750026,0x2572219c0420026,0x3556e19c0520026,0x10221a40070048,0x22ace1a402a0026,0x3967a1a40720026,0x41a841ac08b0026,0xd9c1b40130047,0x336fc1b40750026,0xb49a1b40150026,0x346061b40450027,0x3fa7e1b40720026,0xfc41bc0390047,0x1a5d21bc0370026,0x14a81c40310047,0x5f4901c40700027,0xe361c40100047,0x204f21c40330026,0x198c1cc0240048,0xaff01cc0310026,0x2fa761cc0520027,0x4817a1cc08d0026,0x212c1d40280047,0x3f1581d404c0026,0x5c2301d40790027,0x1cfd61d40310026,0x2a51e1d40570026,0x4c2861d40720026,0x576fe1d40880026,0xacd41dc00f0026]

private def baseW7 : Array ℕ := #[0x222a81dc04c0026,0x3c5041dc06a0026,0x325e1dc00a0048,0x2aee61e402a0027,0xf081ec02d0047,0x1cb41ec0250047,0xe1941ec0460026,0x1d89e81ec00c0028,0x20fba1ec0250027,0x32c1a1ec05b0026,0x21981f40280048,0x35e1c1f40540026,0x4f6501f40520026,0x961f40160088,0x2d6c21f40a60026,0x58a8e1f40720026,0x18d01fc0370047,0xfa661fc01f0026,0x3e4e21fc0750026,0x4c8d420c0520026,0x290a20c0240047,0x11382140160047,0x262f821404c0026,0x2bd342140450026,0x4368c21406a0026,0x1bd8a21402a0026,0x29a421c0220048,0x1ef8c21c05a0026,0x3769021c07e0026,0x404c021c0b80026,0xe4f221c0130026,0x37b742240610026]

private def baseW8 : Array ℕ := #[0x164e222401e0026,0x1e5662240240027,0x3e4ba2240630026,0x4c42a22408b0026,0x1215022c01b0026,0x144dc22c02a0026,0x470f822c08d0026,0x24f7622c06a0026,0x514d823405b0026,0x199d623c0220027,0x2303a23c0360026,0x782440130088,0x1e2824402d0047,0xea422440250026,0x1586c24c02d0026,0x4576a24c09a0026,0x1b0c25401e0047,0x42f302540730027,0x168e2540390047,0x1567a2540220026,0x1457e25c0160026,0x18f5225c02d0026,0x3165625c0f40026,0xbd42640180047,0x76782640250026,0x10cdc2640180026,0x25e8e2640310026,0x375762640570026,0x6a19226400c0027,0xd59826c01e0026,0xf5a26c01f0047,0x15cf226c01f0026]

private def baseW9 : Array ℕ := #[0x3647a26c0730026,0x7f02740180047,0x1dd02740240047,0x8f4a2740280026,0x2164e2740610026,0x379c62740520026,0x12e37a2740130027,0x1e0427c0240047,0x2847827c04f0026,0x166627c02d0047,0x1fd1e27c02d0026,0x11b82840400047,0x14d82840160047,0x19ec2840340047,0x22202840310047,0x24d342840340026,0x2e39828404c0026,0x3b6242840870026,0x5199c28406a0026,0x2cf1628402d0027,0x19da028c0280026,0x3eefc28c0630026,0x33b82940250047,0x2ed602940420026,0xf322940340047,0xc0ee2940180026,0x1b18e29404c0026,0x289829c0250048,0x364429c0130048,0x115a29c0460047,0x6b9629c00c0027,0x1a582a40220047]

private def baseW10 : Array ℕ := #[0x1e45a2a40220027,0x26fce2a40840026,0x296162a40360026,0x5e3022a40790026,0x84682ac0250026,0x3ce982ac06a0026,0x4a9bc2ac0880026,0x15aa2ac02a0047,0x2ceee2ac0de0026,0x3dda22ac0570026,0x2f102b400f0026,0x13222b401f0047,0x20062b402d0048,0x3b9822b408d0026,0x119a42bc02a0026,0x4fa6a2bc0780026,0x25a8c2c40390026,0x1c222c40220047,0x7fbe2c400f0026,0x109e2cc0250047,0x10eea2cc01b0026,0x51dfa2cc0730026,0x1119f22cc00c0028,0xd06c2d40100026,0x4f5c02d408e0026,0x15822d40330047,0x2ab3a2d40d30026,0x4a1f62d40640026,0x264ec2dc0600026,0x9e2dc0100088,0xf762dc01b0047,0x5be262dc0810026]

private def baseW11 : Array ℕ := #[0x269d02e40330027,0x79862e40220026,0x1211a2e40160026,0x3d7a42ec04b0026,0x5ec742ec06a0026,0x2eb1e2ec0630026,0x4b93a2ec0780026,0x237702f402a0027,0x2cb182f40420026,0x3fa9c2f40520026,0x49bbe2f404f0026,0x187dc2fc0250026,0x3b5ac2fc04f0026,0x5faba2fc0730026,0x16eac3040540026,0x103c843040100027,0x12d23040180047,0x1c2763040220026,0x289ae3040420026,0x55d230c0100026,0x2006230c04c0026,0x49431400a0089,0x1968831402a0026,0x213243140280026,0x343d43140450026,0xfb631400f0047,0x6ea431c01f0026,0x3045c31c0870026,0x1a05032402d0027,0x259a3240280047,0xb0c32c0220047,0x1a4832c0160047]

private def baseW12 : Array ℕ := #[0x2ae7032c05b0026,0xf5a033402a0026,0x2b4803340340026,0x421bc3340730026,0xe923340250047,0x12af23340130027,0x340263340be0026,0xa04833c0250026,0x14a233c02d0047,0x5238e33c0790026,0x358f83440600026,0x655034c00c0026,0x1c3b434c0250026,0x29d1634c0360026,0x43f7234c08d0026,0x355dc3540400026,0x1eac63540310026,0x29f3e35408e0026,0x17fc35c01f0047,0x3b8835c0220048,0xf00035c00f0027,0xe6a35c04c0047,0x1956e35c0450026,0x1b8fa35c01f0027,0x47fea35c0640026,0xcdc3640150047,0x25dd436406a0026,0x3e4d836404c0026,0x18c636401e0047,0x2a38e3640790026,0x3a68a3640460026,0x92836c0160047]

private def baseW13 : Array ℕ := #[0x1c4c36c0310047,0xbda036c0100027,0x45f5036c05a0026,0x38e2236c0640026,0x5258e36c0870026,0x3f73837404c0026,0x5d8a37400a0048,0x4352437c04b0027,0xd67237c01b0026,0x24b83840240047,0x2353c3840600026,0x465c83840720026,0xe4238401b0047,0x195463840220026,0x28e1a3840390026,0x407723840630026,0x447e63840520026,0x58e038c00a0027,0x1a80838c01e0026,0x47e3438c0610026,0x2b07e3940340026,0x3d5123940780026,0x86c39c0130047,0x1353439c0280026,0x298ac39c0460026,0x1f8b639c09c0026,0xa943a401b0047,0xd503a40130048,0x3ede43a40810026,0x1a35e3a40600026,0x12343ac0220047,0x235143ac04b0026]

private def baseW14 : Array ℕ := #[0x29fb83ac04f0026,0x46b183ac05b0026,0x5b5f43ac0780027,0x2b6f63ac0930026,0x12e003b402d0026,0x539f03b40640026,0x1bfc3bc0340047,0x4d1d83bc0520026,0xcf23bc0160047,0x26ba3bc0220047,0xa3563bc01e0026,0x20e03c40130048,0x4dfe3c40160026,0x1d5023c40090027,0x58a9e3c406a0026,0x2bf963cc07e0026,0x5db4c3d40700026,0x14dde3d40250026,0x46ea83dc04c0026,0xd4fa3dc0310026,0x19b3643e40150027,0xcca3e400c0048,0x14fe3e401e0047,0x1f8c3ec01f0047,0xedcc3ec01b0026,0x16dbc3f40220026,0x111a3f40450047,0x431c3fc0130026,0x27e983fc0640026,0x703a3fc0100026,0x28da23fc0540026,0x414a63fc0b10026]

private def baseW15 : Array ℕ := #[0x18bc4040250047,0x25a040402d0047,0x1b0f04040360026,0x3ec6c40409d0026,0x214be40404f0026,0x10bc40c01b0047,0x179240c0220047,0x1d0c4140150047,0xca184140250026,0x4f48041404f0027,0xee63441400a0028,0xcd9e41c0160026,0x2bf4641c0460026,0x34b844240750026,0x43c244240420027,0x2d81842c0840026,0x10f642c0130047,0xb1c43402d0047,0x1ad784340240026,0x383a4340100026,0x30a1a4340880026,0x6a3c43c0130026,0x2df2443c0400026,0x169e643c0700026,0x9f44440130047,0x27fa444402d0026,0x331f64440540026,0x1ba9444c02a0026,0xe2c244c01b0026,0x4e99e44c0840026,0x13bc4540180047,0x4d1cc4540780026]

private def baseW16 : Array ℕ := #[0x429a24540750026,0xd80845c0250026,0x2e66645c09d0026,0xed544640150026,0x4db944640640026,0xce4640240088,0x113646401e0047,0x17f0a46c0330026,0x3a4a646c0790026,0x4226e46c0420027,0x24fa44740390026,0x7d6e4740100026,0x2ecde47404c0026,0xa0247c0180047,0x2a27647c0370026,0x7a5248400a0048,0x11d9a48402d0026,0x177d64840400026,0x2feda48408b0026,0x38d0a48404b0026,0x4217c48c0630026,0x1227e48c05a0026,0x2f35648c0390026,0x9a44940330047,0xa0084940130026,0x2db844940360027,0x2de404940310026,0x3f94249409f0026,0x2c25449c04c0027,0xd2a49c0150047,0x2f7a649c0880026,0x174284a401f0026]

private def baseW17 : Array ℕ := #[0x120e4a40160047,0x2c9e4a40250047,0x3e23a4a40930026,0x5693e4a40880026,0x217a44ac05b0026,0x1d344b40310047,0x1c24c4b402d0026,0xe24b40100088,0x1bd64b40130048,0xfeca4b404f0026,0x15344bc0150047,0x4b9e04bc05b0026,0x1e95e4bc0360026,0xbd604c40150026,0x1179c4c40330026,0x505144c40790026,0x362224c406a0026,0x13444cc0100048,0x1ab04cc0340047,0x11c804cc01b0026,0x31e904cc0540026,0x40c744cc04f0026,0x51b284cc08e0026,0x521fe4cc0720026,0xe53c4d401b0026,0x11ea84d40220026,0x1de1f04d400f0027,0x19224d40310047,0x19e984dc0330026,0x1f8d44dc01f0027,0x2892c4e40400026,0x52c904e408b0026]

private def baseW18 : Array ℕ := #[0xd6e4e401e0047,0x20cc24e40780026,0x393c64e405b0026,0x14784ec0280047,0x3de644ec0450027,0x52eb84ec0810026,0x1224ec0180088,0x1e0c4f40340047,0x12ea4f40250047,0x17364f40370047,0x107d64f401f0026,0x115c4fc0220047,0x12884fc0240047,0x436b04fc05b0026,0x1c1a4fc02d0047,0x2291a4fc0520026,0xc45040160088,0x3b6605040a60026,0xfce50401f0047,0x2bee5040280048,0xb7625040390026,0x313ae50408d0026,0x4539a50405a0026,0x1168250c0310026,0x1e90e50c0370026,0x175a25140250026,0xb2451c0160047,0x235c51c0180048,0x430051c0090048,0x27e4a51c0280027,0x31a2651c0400026,0x521ae51c0810026]

private def baseW19 : Array ℕ := #[0x10085240100047,0x1913052401b0026,0x9965240130047,0x80852c0100047,0xc5452c0250047,0xc90052c01b0026,0xfcf452c0130027,0x652c0130109,0x4be1652c0640026,0x85340100109,0xd053401b0088,0x101d85340250026,0x48c4a53409a0026,0x4dc6053c0640026,0x268d653c0390026,0xb16454400f0027,0x267ac5440280026,0x4ec3454409a0026,0x3536a5440640026,0x1fe454c0330047,0x1108454c01e0026,0x139654c01f0047,0x1350a54c0160026,0x1538254c0240026,0x425965540790026,0x2419c55c0390026,0x13e55c01e0088,0x328aa55c0630026,0x116fc56401f0026,0x22de45640370026,0x97d65640100026,0x11e9a56400c0048]

private def baseW20 : Array ℕ := #[0x3618256405b0026,0x156056c0240047,0xeaa856c0100026,0x8c5256c0130026,0x27dfa56c0520026,0x38cae56c07e0026,0x1a445740250048,0x1ac3857401b0027,0x2ec245740e70026,0x4cd6457407e0026,0x296cc57c0420026,0x4c4657c0180026,0x8b458401e0047,0x10e85840160047,0x241745840840026,0x4c14c5840700026,0x573085840790026,0x136da5840160027,0x2326a5840460026,0xd045940130047,0x1b4d85940330026,0x1dddc5940280026,0x2c87059c0dc0026,0x4406a59c0870026,0x1bcafa59c00f0027,0x16cc5a40240047,0x156b85a40330026,0x3b3045a40420027,0x544f85a40520027,0x137465a40310026,0x585ac0180088,0x14b345ac01b0026]

private def baseW21 : Array ℕ := #[0x4147c5ac0460026,0x4fa905ac0810026,0x2a51a5ac06a0026,0x468465ac0700026,0x42edc5b404b0026,0x4fcb85b40600026,0x1d7725b40370026,0x416745bc0570026,0x481185bc0810026,0x7d6385bc00c0027,0x3ae5bc00f0089,0x345465bc0b10026,0x11db85c40250026,0x159e05c40220026,0x4a4105c409a0026,0x3d6685cc07e0026,0xfdb25cc0150026,0x3ba7a5cc05a0026,0x17a05d401e0047,0x11a9c5d401b0026,0x1f3e5d40280047,0x1c2c85dc04f0026,0x4b2bc5dc0930026,0x56885e401e0048,0x32685ec0220048,0x313205ec0330026,0xd7e5ec0150047,0x3b2b45f406a0026,0xfb5825f400f0027,0x647d85fc0640027,0x18106040390047,0x1d8860402a0047]

private def baseW22 : Array ℕ := #[0x181006040370026,0x39e6860405b0026,0x20ca66040250026,0x358ae6040450026,0x4129e6040600026,0x12ba860c0250026,0x30ce860c0610026,0x3fd8860c0540027,0x1b9b3c60c0130027,0x4928e60c0730026,0x25d546140bb0026,0x1bd5e6140250026,0x165461c02a0047,0x2bc7461c05b0026,0x1b2a462404f0026,0xe2462c01f0047,0x9a86340130047,0x1441c6340330026,0x37f986340420027,0x434106340520026,0xe8c63c0130047,0x3c0a463c0ae0026,0x10b7a63c0130027,0x367c663c09c0026,0x36b4c6440570026,0x12126440360047,0x234264401f0047,0x199166440390026,0x1f60e64402a0026,0x7ec64c02a0047,0x102064c00f0048,0x2d9cc64c04b0026]

private def baseW23 : Array ℕ := #[0x4651c64c06a0026,0x2847465404b0026,0x3cb366540720026,0x575c66540570027,0x1a7c265c0610026,0x1bbb06640240026,0x3f0ba6640730026,0x5c96266405a0027,0x75b866c0150026,0x1c09466c0400026,0x5067866c05a0026,0x1d25a66c0370026,0x374b666c0bb0026,0x1c146740240047,0x35ce46740720026,0x2a70e67404f0026,0x115e467c0240026,0x12468401e0088,0x7fa6840130047,0x51d8a6840570026,0x7a01e6840070028,0x1f23868c09a0026,0xa2268c0180047,0x176a68c0330047,0xf28e68c0220026,0x1e07268c02a0026,0x23886940330047,0x251586940310027,0x13b66940160047,0x1478869c0250026,0x16b1469c0360026,0x5074c69c06a0026]

private def baseW24 : Array ℕ := #[0xe7269c0220047,0x381a669c05b0026,0xf2306a401e0026,0x2286ac0090089,0x9cd86ac01b0026,0x206e6ac0330047,0x686b40180088,0xfa46b40130047,0x3cdd86b40870026,0x18de086b400f0027,0x14ea6b40310047,0x2ec426b40570026,0x320366b406a0026,0x15b46bc01f0047,0x17126bc0360047,0x12dfa6bc01e0026,0x2e4426bc0340026,0x16aec6c40240026,0x2aad86c409c0026,0x38c6e6c40c00026,0x1a1086cc01f0027,0x477026cc04c0026,0x30edc6d405b0026,0x13ca66d40360026,0x1aad06dc0840026,0x4071c6dc0790026,0x12066dc0220047,0x45ffa6dc05b0026,0x155786e40250027,0x209f06e40390026,0xa5e46ec0150026,0x3d64c6ec0700026]

private def baseW25 : Array ℕ := #[0x1205a6ec0130026,0x213b86f40340026,0x10e6f401b0088,0xad26f40160047,0xe01a6f40100027,0xf5fa6f40160026,0x327506fc0700026,0x1a66fc0070089,0x1871c7040790026,0x11de7040240047,0x196267040240026,0x2b5427040400026,0x39fd670c0a60026,0x21c587140390026,0x354107140630026,0x22c2c71c02d0026,0x2866871c0390026,0x446d871c05b0026,0x221a71c01e0047,0x3861271c0370027,0x208c7240240047,0xe6347240180026,0x44e787240540026,0x502f07240780026,0x2d67e7240400026,0x3cb6a7240520026,0x42a5872c0700026,0x226ea72c0640026,0xe6673401b0047,0x2a6da73405a0026,0x2a8873c00f0048,0x23fbc73c0520026]

private def baseW26 : Array ℕ := #[0x134a73c0240047,0x121fe73c0330026,0x3215273c0420027,0x2317c7440310026,0x5d7dc74407e0026,0x182e74402d0047,0x380727440540026,0x31c1074c0870026,0x466ec74c0630026,0xf6674c01e0047,0x1d1274c0360047,0xf47540100088,0x13fb47540630026,0x15dc87540370026,0x31a8275404b0026,0x3b33e7540600026,0x4b70275406a0026,0x2cb9c75c0700026,0x29e7e75c0420026,0x329f275c0360026,0x8a1476400c0048,0xb31876400f0048,0x439707640a90026,0x41f767640570026,0x5572e7640780026,0x76c00a020a,0x3fac76c00f0026,0x25d1476c0420026,0x180676c0250047,0x28a3276c0460027,0x171587740250026,0x26a2c7740520026]

private def baseW27 : Array ℕ := #[0x14b67740240047,0x17727740340047,0x31b5477c08b0026,0x3ba5077c0400026,0x24a2677c0450026,0x4753a77c0750026,0xde47840150047,0x7b767840160026,0x119c78c0130047,0x1da4078c0420026,0x41f4e78c09c0026,0x210c79401f0047,0x17f707940390026,0x3de787940730026,0x5c8507940630026,0x514a79400f0026,0x1cbce79401e0026,0x2667e79404f0026,0x1f31279c0250027,0x2112679c0790026,0x27f507a405b0026,0x406547a407e0026,0x582687a406a0026,0x207a7a40220047,0x10a127a40160026,0xc907ac01e0047,0x356c07ac0540026,0x57c27ac0130026,0x25f4a7ac0400026,0x1ad47b40220047,0xdbcc7b40160026,0x346c7bc01e0048]

private def baseW28 : Array ℕ := #[0x666e7c40130026,0x175227c401f0027,0x3ceb27c40640026,0x214c7cc0180047,0xd4987cc0420026,0x330e47cc0390027,0xf887d40220047,0x7f407d40160026,0x29ca87d40360026,0x3c5247d405b0026,0x5144c7d40810026,0x15fa7d40250047,0x3d5be7d404f0026,0x474567d40630026,0x3a7a87dc04f0026,0x17b9a7dc02a0026,0x2746e7dc0720026,0x5157c7e40540026,0x9e27e40220047,0x16a9e7e40390026,0x2662e7e405b0026,0x6d2367e406a0027,0x1063c7ec0220026,0x47ee87ec0870026,0x2d8727ec0720026,0x3744e7ec0570026,0xb0e47f40370026,0x1f0d07f40420026,0x2b0387f404b0026,0x597f87f40730026,0x174667f402a0026,0x25ae07fc04b0026]

private def baseW29 : Array ℕ := #[0x3a1707fc06a0026,0x105a7fc0420047,0x11f0e7fc0310026,0x2860c80404c0026,0x3143c8040b40026,0x36e788040720026,0x3b8680400a0048,0x6f7a8040180026,0x15b6c80c0160027,0x2bee480c0640026,0x8293880c0090028,0x9ba80c01e0047,0x745e80c01b0026,0x4cd4280c0730026,0x5508280c0700026,0x2e97c81c0520026,0x18fa81c0240047,0x19c482400f0048,0x1bedc82404c0026,0x2cd908240460026,0x1bea82402d0047,0x943c82c0100026,0x26fa082c0090049,0x34ac482c04f0026,0x1d4a82c02d0047,0xa60282c0180026,0x2bb3682c0390026,0x4937a82c0520026,0x29b308340790026,0x18ce8340360047,0x1365a8340150026,0x48b7a8340870026]

private def baseW30 : Array ℕ := #[0xa5c83c02a0047,0x3095a83c0f00026,0xf408440220047,0x3b3ac84405b0026,0x3687a8440790026,0x3f3ee84400a0027,0x3b05c84c0570026,0x4c74484c0780026,0x11ebe84c0180026,0x3c79a84c0a90026,0x127bc8540340026,0x4ae1485408b0026,0x12968540180047,0x209528540400026,0x281a28540420026,0x186dc85c0330026,0x4b03c85c07e0026,0x895a86400a0027,0x2e5a68640e50026,0x45c886c0160026,0x4dad486c08b0026,0x1275e86c0250026,0x13fc8740180048,0x4bace87408e0026,0x3035c87c0540026,0x8fd287c00f0026,0x4f3a687c0880027,0x59b3a87c0600026,0xa9388840130026,0x305848840360027,0x9428840310047,0x433aa88409f0026]

private def baseW31 : Array ℕ := #[0x1fec88c0310047,0x595888c00c0048,0x4761488c0570026,0x4c56088c06a0026,0xe2688c0180047,0x15f688c0100047,0x4c14688c0640027,0x4f3488940930026,0x383e689404c0026,0x1db1a89c0310026,0x39e4689c09d0026,0xe48a40130088,0x1c6e8a40240047,0xc9168a40180026,0x348ee8a40c00026,0x475b68a40540027,0xf4428ac0130026,0x16c88b40180047,0x590588b40780026,0x9eea8b40220026,0x13ac68b402a0026,0x13a7928b40100027,0xd3a88bc00f0048,0x32a7c8bc04f0026,0x22e68bc0340047,0x414468bc0540026,0x888c40180088,0x16368c40150047,0x4166e8c406a0026,0xb64be8c400a0028,0xdab48cc0280026,0xa5628cc01e0026]

private def baseW32 : Array ℕ := #[0x1e8d48d40280026,0x393648d40700026,0x10cb68d40160026,0x21b6a8d404b0026,0x5d6808dc0780026,0x1119a8dc01b0026,0x2e8b48e40870026,0x1304248e400f0027,0xffe8e40310047,0x322b68e40340026,0x56b168e40610026,0x2c208ec0240048,0x1cfda8ec0390026,0x524fa8ec0520027,0xfe188f40220026,0x201dc8f40400026,0x24fca8f40310026,0x8fc00c020a,0x12f28fc0100047,0x1252a8fc02a0026,0x31a5890404f0026,0x384fc9040630026,0x36c9490c0640026,0x40fdc90c0810026,0x135c9140310047,0x26fa89140460026,0x2fdd891405a0026,0x55a2491407e0026,0x174e291c0340026,0x1d4029240520026,0x104fc92c01f0026,0x2332292c0ae0026]

private def baseW33 : Array ℕ := #[0x48f6e92c0610026,0xb9493402a0047,0x591409340750027,0x66c6493406a0026,0xd69340180088,0x1fbde9340310026,0x2da2493c0330027,0x2972693c0310027,0x30f7693c08e0026,0x452e89440450027,0x1512e9440250026,0x4f2de94408b0026,0xb04c694400c0027,0x2530094c0370026,0xddc294c0330026,0x264c694c0420027,0x24b969540240027,0x29d9e9540420026,0x11a2095c01e0026,0x3252c95c04c0026,0x399f895c04b0026,0x5135095c04f0027,0x46de295c0930026,0x3af449640790026,0x164be9640330026,0x4418e9640520026,0x144b896c0240026,0x3249a96c0460026,0x56c9696c0750026,0x1a189740310047,0x4c7c097405a0027,0x16e869740240026]

private def baseW34 : Array ℕ := #[0x10ec97c0250047,0xec1097c01f0026,0x1283897c0360026,0x2af3c97c09d0026,0x1ae297c0340047,0xf28297c00c0048,0x2dc5a97c05b0026,0x1e689840330047,0x126aa9840150026,0x144298c02d0047,0x17d3298c01f0026,0xc429940100047,0x132ca99401b0026,0x352269940610026,0x4ea5a99409c0026,0xc4499c0180047,0x19f099c01f0048,0x2fef499c0780026,0xdd7299c0280026,0x10eaa99c0150026,0x168e699c01e0027,0x21d5e99c0360026,0x339be99c0610026,0x642b299c0700026,0x1d310299c0130027,0xe6c9a40150047,0x1ea29a401b0047,0x1c8069a408d0026,0x326d09ac08d0026,0x3bd349ac0880026,0x2b29a9ac04c0026,0x12bc9b40400047]

private def baseW35 : Array ℕ := #[0x26f089b40340026,0x86f29b40180026,0x11d569b401f0027,0x286469b40540026,0x167f49bc01e0026,0x3e5109bc0520027,0xe6129bc0310026,0x24f029bc04c0026,0x1edc9c40250047,0x989cc0180088,0xe449cc0220047,0x376889cc05b0026,0x3eed89cc0640026,0x399809d40630027,0xd6aa9d40150026,0x28ee69d40610026,0x344289dc0e70026,0x41c2c9dc0460026,0x4a7a09dc0630026,0x3e4549ec0610026,0x35cfa9ec09c0026,0x280489f40700026,0x49db09f405a0026,0x15d129f40250026,0xd889fc0310047,0x2df689fc0450026,0x567749fc0780026,0xee69fc0330047,0xf7529fc0130026,0x3ceaa9fc0810026,0x4394e9fc0790026,0x1017329fc00f0027]

private def baseW36 : Array ℕ := #[0xf97aa0402d0026,0x33c62a040460026,0x2e930a0c0370027,0x9eaaa0c0150026,0x1cb72a0c02d0026,0xeec0a1401f0026,0x172a140180088,0x22a6a140220047,0xfdcaa140360026,0x11bdea140160026,0x25c94a1c0540026,0x3a770a1c0780026,0x2e3eea1c0a90026,0x597baa1c0570027,0x4410a240100026,0x548d4a240720026,0x19aea240250047,0x1a6deaa2400c0028,0x2247aea2400f0028,0x1e273ea2c0100027,0x918a3400f0047,0x1e3e6a340450026,0x3330ea340370026,0x17cc8a3c02d0026,0x25210a3c0400027,0x391fca3c0790026,0x78aa3c0280047,0x1fe46a3c0240026,0x20f0a4401b0048,0x13936a440610026,0x1edaea440280026,0x20e7ea440340026]

private def baseW37 : Array ℕ := #[0x4b1e2a440630026,0x519caa440600027,0x183d4a4c0220026,0x32e64a4c0e10026,0x10ce2a4c0160026,0x1dcb2a4c01e0027,0x5410ea4c05a0026,0x1f776a540370026,0xc10a5c01b0047,0x156eca5c0220026,0x22978a5c0390026,0x48466a5c0570026,0x4ce3aa5c0840027,0x29900a640370026,0x762a640130047,0x1da92a6402d0026,0x2873aa640360026,0x2f1dea6404b0026,0x4b50aa640630027,0x244ca6c0220047,0x4aae4a6c05b0026,0x29c86a6c04b0026,0x2548a7401f0047,0x183aca740420026,0xc2a740220088,0x2472ea7404b0026,0x1bc84a7c0420026,0x43c5ca7c09a0026,0x4a700a7c0750026,0xb1beea7c0100027,0x13338a840360026,0x44140a8406a0026]

private def baseW38 : Array ℕ := #[0x1836a8402a0047,0x1fa2a840280047,0x19c7ea8404b0026,0x32382a840de0026,0x1db64a8c01f0026,0x14726a8c04b0026,0x4c358a940790026,0xf1cea9404b0026,0x2e6fca9c05b0026,0x44feca9c0780026,0x182f0aa40280026,0x3ae04aa40630026,0x1249aaa401e0026,0x1ce22aa40340026,0x2285eaa40360026,0x31d4aaa405b0026,0x274bcaaa400a0028,0x28364aac02d0027,0xfdaaac0400047,0x22feaac02d0047,0x20f2eaac0340026,0x22894ab40250026,0x45e98ab405a0026,0x12372ab40240026,0x106abc01b0088,0xce1aabc0400026,0x1c6eeabc02d0026,0x2c348ac40780026,0x42c38ac40640026,0x72ac401f0088,0x12d3aac40400026,0x1b8aeac40340026]

private def baseW39 : Array ℕ := #[0x32c8eac408e0026,0x386caac40610027,0x11a4acc0360047,0x8cb0acc00c0027,0xe6ecacc01e0026,0x2a342acc0640026,0x1318aad40370026,0x1eb7aad40400026,0x3546aad40340027,0x3eacead408b0026,0x1c340adc0520026,0xf1eadc0240047,0x1752adc0100048,0x204eadc0340047,0x24a9aadc0400026,0x3c6aeadc0540026,0x14fd4ae402a0026,0x184eae40180047,0x2a9baae40400026,0x9dcaec0280047,0x308daaec0400027,0x36316aec0930026,0x4ab36aec0790026,0xec0af40150048,0x3d140af40b10026,0x13a2aaf40180026,0x2d5e2af40330026,0x30dbeaf40d80026,0xe4afc00f0088,0x2c770afc0460026,0x10dd6afc01e0026,0x25e2aafc0310026]

private def baseW40 : Array ℕ := #[0x2dbf2afc0610026,0x20bcb0402d0047,0x6c2b040150047,0x13646b040180026,0x2630eb040570026,0x385b0b0c0750026,0x86b2b0c02a0026,0x402e4b140ae0026,0xdceb140160047,0x16ccb1c0150048,0x305f8b1c0340026,0x49e2cb1c0730026,0x13deb1c0180047,0x144f2b1c0450026,0x2ade2b1c0420026,0x4710eb1c08b0026,0xe04b2402a0047,0x1250b240280047,0x4a310b240810026,0x1e2f6b240330026,0x17bd8b2c0570026,0x5a640b2c05a0027,0x1b12ab2c0240026,0x3c65eb2c0600026,0x286d8b3402a0026,0x2ad84b340540026,0x3a658b3404c0026,0x513f8b340570026,0x62feb3401f0026,0x14b6ab3401b0026,0x27bb8b3c0460026,0x3f0f6b3c06a0026]

private def baseW41 : Array ℕ := #[0x1ed8b440150048,0x1b7a2b440450026,0x1322b4c0130047,0x32576b4c07e0026,0x3f802b4c0b80026,0xb5400f020a,0x4662cb5407e0026,0x122d2b540180026,0x1df7eb540540026,0x1ac4b5c0280047,0x4f7e2b5c0750026,0xad74b640280026,0x19e14b640360026,0x25804b6402a0027,0x20a2b6402a0047,0x2f7fab640d20026,0x1104b6c01b0047,0x114c8b6c00f0048,0x21b48b6c0340026,0x4cf14b6c0630026,0x22a52b6c0450026,0x2a2a2b6c0600026,0x213cb7402a0047,0x1d0e0b740450026,0xc646b740220026,0x2f4deb740400026,0x4cfdeb740630026,0x2bb74b7c0d80026,0x258cb8401b0047,0x5d086b840600026,0x1a08b8c02a0047,0x210c4b8c0600026]

private def baseW42 : Array ℕ := #[0xd56b8c01b0047,0x12f2eb8c01b0026,0x3c4e6b8c0630026,0x10dcb940220047,0x17f44b940220026,0x417b8b9405b0026,0xf7eab9401b0027,0x437f4b9c06a0026,0x1976b9c0180047,0x138f6b9c0370026,0x297c0ba40cd0026,0x4dcceba407e0026,0x6ecbac0150047,0xf20bac0160047,0x1b6ebac0370047,0x137cebac01f0026,0x1f736bac0460026,0x26f86bac0370026,0x3ad7ebac0420026,0xd2ebb40100048,0x43796bb40840026,0x30fb2bbc0450026,0x35fc8bc404c0026,0x68ebc40180047,0x17462bcc04f0026,0x1b08abcc0630026,0x3fff4bd405a0026,0x2307abd40420026,0x31e5ebd40520026,0xb8bdc0180088,0xf6d0bdc01f0026,0x4021cbdc0400027]

private def baseW43 : Array ℕ := #[0xd06bdc0280047,0x153abdc01e0048,0x4500abdc0610026,0x3d050be40600026,0x25d8bec02d0048,0x2a5b0bec0730026,0x1f02bec0340047,0x13a9abec01e0026,0x2f0e2bec0520026,0x260cbf402a0047,0x304d0bf40600026,0x5d2bf401f0047,0x137ebf401b0047,0x49adebf40750026,0x1fb00bfc0390026,0x38204bfc0cd0026,0x10f44c0401b0026,0xe226c040340026,0x2d8e2c040310026,0xf614c0c0180026,0x2d754c0c0c90026,0xb1ec0c00a0089,0x19f6c0c02d0047,0x185a2c0c0460026,0x2de4c1401f0048,0x14210c1401e0026,0x187cac140280026,0x3457ec1408e0026,0x5b4eec140610026,0xc1c010020a,0x1770c1c0250047,0x4e6e2c1c0540026]

private def baseW44 : Array ℕ := #[0x28bc4c240720026,0x31738c240570026,0xf03ec240180026,0x18c1ac240540026,0x2eae4c2c0610026,0x1b2ac2c0180047,0x12c9cc340220026,0x3300ac340330027,0x1ac8cc3c0390026,0x2ce00c3c0520026,0x3e54cc3c0a90026,0x180ec3c0240047,0xaa26c3c0180026,0x321cac3c0720026,0xf14c440150047,0x38ff4c440750026,0x4653cc440840026,0x1a36c440130047,0x50a16c4c0610026,0x2d5ec540250048,0x1c786c5402d0026,0x1014c5c0370047,0x637ac5c0100026,0x23a94c640460026,0x265cc6c0310047,0xa3f84c6c00c0027,0xd4ad0c6c00f0027,0x15de2c6c01b0026,0x476dac6c0780026,0x4d5c8c7408d0026,0x1aa6c7402a0047,0x1a1aac7404b0026]

private def baseW45 : Array ℕ := #[0x276f2c740370026,0x34406c7405b0026,0x5435ac7407e0026,0x2c190c7c0c30026,0x356ac7c0240048,0x770ac7c0160026,0x16fdec7c0310026,0x10348c840220026,0x20194c8402a0026,0x3ddc0c840400026,0xd6f4c8c0180026,0x882c8c01f0047,0x1c188c9408b0026,0x3c0dcc9405a0026,0x2850ac940750026,0x1fa60c9c02a0026,0x116d8ca40400026,0xc3eca402a0047,0x467deca404b0026,0xfc4cac0280047,0x12ac6cac01f0026,0xbccb40130088,0x3f280cb40610026,0x60fe8cb40720027,0x23e5ecb40360026,0x2b6aecb40c00026,0xcb48cbc0180026,0x29d7ecbc0570026,0x2cbfacbc06a0026,0x4ece8cc40600026,0x2b392cc404f0026,0x1b962ccc02d0026]

private def baseW46 : Array ℕ := #[0x244d6ccc0400026,0x4a122ccc08b0026,0x20144cd40240027,0x34130cd40520026,0x1beacd40240047,0x44eecd40180048,0x2ebd8cdc0450026,0x5b00ccdc0750026,0xe0ecdc00f0047,0x13f86cdc0150026,0x17a20ce40750026,0x578c8ce40730027,0x1bfdace40220026,0xd7ccec0160047,0x1614cec0310047,0x3c156cec0400026,0xa90cf400a0048,0xcf70cf401b0026,0x1de24cf404b0026,0x23860cf404f0026,0xcb8cfc01e0047,0x982ccfc01b0026,0x34bf8cfc0840026,0x10d2cfc0280047,0xaf6acfc0150026,0x3972acfc0640026,0x1c87ad040250026,0x39c0ed0405a0026,0x1108d0c0280047,0x1566cd0c06a0026,0x2332d0c02d0047,0x3a0f2d0c0840026]

private def baseW47 : Array ℕ := #[0x1330d1402d0047,0x4e1a8d1404c0027,0xb5e2d140180026,0x53ffed140880026,0xbc6d1c01e0047,0x13316d1c0240026,0x55cb6d1c0600026,0xf4cd240160047,0x1780d240370047,0x3af9ed2404c0026,0x48934d2c04b0026,0x49618d2c07e0027,0xc48ed2c0240026,0x1d342d2c0630026,0xb9d4d3c00c0027,0x155b0d3c0280026,0x4fa1cd3c0610026,0x29182d3c0730026,0x278cd440250047,0x3f04cd440630026,0x14b8ad4404c0026,0x29924d4c04c0026,0x2f9a0d4c04b0026,0x43158d4c04f0027,0xd62cd540130026,0x2cd4cd540450026,0x10f04d5c0540026,0x50dacd5c0790026,0x1f998d6404b0026,0x46d22d6409d0026,0x2e42cd6c0570026,0xe0bed6c0180026]

private def baseW48 : Array ℕ := #[0x9aa2d7400f0026,0x3864ad740700026,0x3e086d7408d0026,0x27446d7c02a0026,0x4a0ecd840870026,0x1a22d840180048,0x2eebed8404f0026,0xf2d8c00f0089,0x34ea8d9405b0027,0x36cbcd9405a0026,0x563dcd940700026,0x13bfed940180026,0x28b26d940b40026,0x4a88ed940750026,0x208b0d9c0310026,0x28998d9c0370026,0x1bd7ed9c0340026,0x3f8fad9c0630026,0x94da40220088,0x18cacda401e0026,0x23ab2da40370026,0x24ea0dac0870026,0x1f5c2dac05a0026,0x3804cdb40730026,0x1dd5adb40240026,0x4078dbc00c0026,0x1a3f0dbc02a0026,0xde2dbc01f0047,0x4960adbc0630026,0x50ad6dbc0700026,0xeacdc402d0047,0x22e08dc402a0026]

private def baseW49 : Array ℕ := #[0x3e450dc40ae0026,0x8b16dc40180026,0x1cdbedc401f0026,0x403c2dc40880026,0x44c8dcc00f0026,0x28044dcc0b10026,0x1bf6dcc01f0047,0x14472dcc0390026,0xa3e8dd40330026,0x30034dd40400026,0x226add40240047,0x1857edd401e0026,0x56612dd40540027,0xcddc0100109,0x1268ddc0370047,0x18e7cddc0250026,0x18daddc0160047,0x2cf64de40360026,0x560d0de40870026,0x31906de40450026,0x12ae4dec0330026,0x20702dec02a0026,0x14544df401f0026,0x22068df402d0027,0x44e38df40790026,0x8034dfc0280026,0x2254cdfc0400026,0x460c8dfc08b0026,0x123b0e0401f0026,0x370c0e040420026,0x4bfe8e040880026,0xe26e040160047]

private def baseW50 : Array ℕ := #[0x1916e0401e0048,0x27562e040ae0026,0x11ace0c02a0047,0x89fce0c0160026,0xaee0c00f0088,0x2200ae0c0460026,0x4867ee0c0840026,0x1f7d0e1404f0026,0x39ce8e140780026,0x49c92e140610027,0x365a4e1c0880026,0xc6ae1c02d0047,0x149ee1c0280047,0x1d08e2c01f0047,0x18e2ce2c0310026,0x51484e2c0630026,0x18eee2c0090048,0x2316e2c02a0047,0x58b76e2c0720026,0x138d4e340390026,0x21a6ae340720026,0x462cae340540026,0x182e3c01b0088,0x21c92e3c0370026,0x1e6ce440310047,0x1aa84e4401e0027,0x4b378e4405a0026,0x1732e4401e0047,0x1157ee4401b0026,0x2d8aae440e10026,0x38a66e440780026,0x45faee4409f0026]

private def baseW51 : Array ℕ := #[0x1540e4c0280047,0xbaee4c0160047,0x1cdee4c0250047,0x29c2e4c0180048,0x192b2e4c01f0026,0x28352e4c0930026,0x2064e5401b0047,0x1092e5401f0047,0x11f46e540240026,0x265d6e540340026,0x50426e540600026,0x26448e5c0460026,0x1576e5c0280047,0xdfcee5c0150026,0x28d1ae5c04c0026,0xb50e640220047,0xbfc8e640150027,0x1a5ae640310047,0x30a4ee640840026,0x1b54ce6c0390026,0x37878e6c0720026,0x32320e7405a0026,0x47248e740600026,0x1cb6e7401b0047,0x50302e7407e0026,0x7438e7c00a0027,0x5e01ce7c0610026,0x22dd2e7c0640026,0x34db8e840700026,0x5f630e840720026,0x1b4eee840640026,0x31866e840420026]

private def baseW52 : Array ℕ := #[0x7888e8c0160026,0x3aa1ce8c09f0026,0x1faae8c02d0047,0x15f96e8c0400026,0x322c2e8c0310027,0x1631ce9402a0026,0x46c10e940810026,0x58d84e940750026,0xf78e9c0160048,0x14f0e9c0400047,0x1f0b8e9c0570026,0x36a10e9c04c0026,0x4a484e9c0720026,0x6ee9c01e0088,0x96d2e9c0180026,0x2d24ee9c0540026,0x33844ea404c0026,0x521b8ea40640026,0x36d96ea409f0026,0xa36eac0360047,0x2f4b2eac0700026,0x3183eeac0610026,0xd29ceb40160026,0x222f0eb40360026,0xf1aeb40090048,0x17b2eb40150047,0xa8ebc0130088,0x251a0ebc0280026,0x56c8cebc0720027,0x26d8eebc0c00026,0x154b4ec402a0026,0x136aec401e0047]

private def baseW53 : Array ℕ := #[0x21836ec40450026,0x5082aec40840026,0xb9cecc00f0047,0x12c7aecc02a0026,0x4b2d2ecc0750026,0x7ced40160088,0x8bf0ed401e0026,0x45fa0ed404b0026,0xa0eed401f0047,0x341e2ed40360026,0x880edc00a0089,0xfecedc0180047,0x3ea0eedc0af0026,0xe5eee40340047,0x2b804eec09f0026,0x4d56ceec05b0027,0x1342eec01f0047,0x6d7eeec0130026,0x1f482eec0360027,0x411eaeec0640026,0x53a66eec07e0026,0xe8ef40180088,0x91cef40250047,0x9490ef401b0026,0x17f24efc01b0027,0x33a1cefc0600026,0x39458efc0a60026,0x14d6efc01b0047,0x12e4f0402a0047,0x2d45cf040600026,0xbaf040100088,0x16fef040130048]

private def baseW54 : Array ℕ := #[0x17c8f0c0280047,0x24214f0c0310026,0x461a2f0c0730026,0x85f2f140130026,0xb7f4f1c0180026,0x23ef8f1c09f0026,0x1d76f1c0330047,0x19f02f1c0310026,0x35cb6f1c0640026,0x451a2f1c07e0026,0x4897ef1c00c0027,0x4e3baf1c0880026,0x160cf240220047,0x3f10f240160048,0x1e9a0f240700026,0x55a18f2405b0026,0x14432f2401b0027,0xd44f2c0460047,0x1f0af2c0250048,0x5aceaf2c07e0026,0x1a5cf340330047,0x1a994f3402d0026,0x3021cf340640026,0x20272f3409f0026,0x5d29ef340700026,0x170cf3c0250047,0x29ccf3c01e0047,0x3613cf3c0780026,0x26192f3c0810026,0x2a974f4404b0026,0x3c05cf4404f0027,0x17d6f440220047]

private def baseW55 : Array ℕ := #[0x2dec6f4405a0026,0x34cf0f4c0540026,0x3a72cf4c0390027,0x3b794f4c0640026,0xc642f4c00f0027,0x31fd2f4c04b0026,0xad12f540130027,0x23416f5409c0026,0x66ee6f540640027,0x56930f5c0730026,0x4ecc6f5c08d0026,0x1428f640330047,0x24ce8f640640026,0x2d442f6405a0026,0x473e2f640700026,0x50fbef6407e0026,0xd4f6c01f0088,0x22f6cf6c0400026,0x4e20cf6c0730026,0x29cfef6c0750026,0x3293cf740570027,0x3452af7404f0026,0xa54cf7c0100026,0x28cccf7c0360026,0x3c484f7c0700026,0x110ef7c0330047,0x1c94af7c0280026,0xbb60f840280026,0x2bab4f840610026,0x18b350f840130027,0x15f2f8401f0048,0x41756f840730026]

private def baseW56 : Array ℕ := #[0x11a80f8c0250026,0x3d3c4f8c0730026,0xc1d8f9c0100026,0xd916f9c0180026,0x193d0fa40280026,0x165efa40180047,0xddfafa40160026,0x13836fa401f0026,0x2248afa40250026,0x3090efa40730026,0x6930fac0100026,0x3e1dcfac0b40026,0x6a8ccfac06a0027,0x19756fac07e0026,0x153c4fb40180027,0x38c84fb409a0026,0x40d08fb40450026,0x127afb40180047,0x1ba4efb40220026,0x281eafb40730026,0x1088fbc0180047,0x409b8fbc0780026,0xeca6fbc0220026,0x28412fbc0340026,0x52776fbc0610027,0xff4fc401b0047,0xcca0fc40250026,0x2b4b6fc405a0026,0xca4fcc0180047,0x1ec86fcc0340026,0x28862fcc0310026,0x38c26fcc08e0026]

private def baseW57 : Array ℕ := #[0x2aecfd402a0047,0x14f1cfd40160026,0x1a0c0fd40340026,0xab2fd40180047,0x173a2fd40730026,0x1ea0fdc0310047,0xd318fdc02d0026,0x1e1ccfdc0340027,0x368d0fdc0700026,0x10036fdc0150026,0x1b50fe402a0047,0xd540fe40160026,0x42ac4fe405a0026,0x26e0afe40400026,0x348cafe40460026,0x1d78fec01b0048,0x3aec0fec0750026,0x1d712fec0340026,0x29102fec08b0026,0x4335efec0630026,0x49056fec0600027,0x1f078ff40310026,0x64c18ff40700027,0xf06ff40100047,0x21370ffc0930026,0x1e76ffc0160047,0x45df6ffc0780027,0x56caaffc0870026,0x163dd0040160027,0x1e1a50040400026,0x9f700401e0047,0x5718f0040700026]

private def baseW58 : Array ℕ := #[0x40c2500c05a0026,0x5816300c0750026,0x16da50140330026,0x46ca301406a0026,0x49ddb0140600026,0xc5501c00f0048,0x167d01c0310047,0x2acd01c0280047,0x1184d01c0150027,0x701c0150109,0xcd1b01c01b0026,0x29df301c0780026,0x4718701c0840026,0x3bdd902404f0026,0x498cb02404c0026,0xe8a902c02a0026,0xe86fd02c0100027,0xb02c0150109,0x41cc702c0780026,0x6157702c0750026,0xd0340150109,0x17ce903401b0026,0x2ea250340460026,0x1eb70340220047,0x818b03401e0026,0x112b2b0340100027,0x25c103c0250047,0x3494503c0930026,0x4942103c0880026,0x1bcb03c0280047,0x13ae703c01f0026,0x1b33703c0310026]

private def baseW59 : Array ℕ := #[0x110440150109,0xc2d04401f0047,0x221610440630026,0xa96704401e0026,0xa904c0160088,0x8dd04c0240047,0xbd5504c01e0026,0x236ad04c0540026,0x1917b504c0100027,0x1088704c0520026,0x22b290540570026,0xb9b0540130047,0x167a70540220026,0x1e601105c0100027,0x27b3f05c04f0026,0x253050640880026,0x87f06402d0047,0x15630640130047,0x2b15b0640460026,0x316870640070028,0x117d06c0220047,0x1c6d06c0280048,0x1286506c0150027,0x1fdad06c08d0026,0x101f06c0150047,0x4b2d706c0840026,0x12470740420047,0x120fb07401e0026,0x26bd707404c0026,0x2047fb07400f0027,0x264c9b0740100027,0x263507c0160048]

private def baseW60 : Array ℕ := #[0x134e907c01e0026,0x152fd07c0220026,0x43d7907c0720026,0x100610840150026,0x3a2670840810026,0xb908c01b0088,0xa84d08c0160026,0x1028908c0370026,0x1f77508c0220026,0x2197108c0240026,0x16bcf08c0340026,0x170b309401e0026,0xa8109c0100047,0x106d909c01b0026,0x44b9109c0810026,0x1d0f09c0280047,0x2482309c06a0026,0x4070309c0570026,0x7d8d0a40130026,0x405750a40450026,0x1f370a40360047,0x1d4b70a40240026,0x2c29b0a40390026,0x7650ac01b0047,0xed10ac0130047,0x17f5f0ac02a0026,0x27a10b402d0047,0x252b50b40460026,0x402590b40750026,0x82f0b40150047,0xbb50bc0240047,0x3cb790bc04f0026]

private def baseW61 : Array ℕ := #[0x5e20b0bc0790026,0x9d6b0c40310026,0x12b9b0c40280026,0x1e8470c401e0027,0x2cb3b0c40360026,0x45d2f0c40610026,0x12d0cc01e0088,0x10370cc0150047,0x2fbdf0cc06a0026,0x3561b0cc0c30026,0x39d330cc05b0026,0x5443f0cc0570026,0xb63d0d402a0026,0x197d30d40280026,0x272930d40450026,0x4c3ef0d40750026,0x1e7e90dc0870026,0x4f5f10dc07e0026,0x147f30dc01b0026,0xb8d0e40070048,0x355bd0e406a0026,0x219eb0e40460026,0x18a50ec0220047,0x254850ec02a0026,0x23630ec0250047,0x16a570ec01b0027,0x200bb0ec0420026,0x26b5f0ec0360026,0x22390f40330047,0x2d82b0f409a0026,0x120b90fc0340026,0x2726b0fc0420026]

private def baseW62 : Array ℕ := #[0x2a5330fc0400026,0x1e0231040370026,0x1b6910c01b0047,0xbd2110c0130026,0x2f5e110c0ea0026,0x3608510c0360027,0x255f10c02d0047,0x2325f10c0450026,0x3f58b10c0b10026,0x4097911406a0026,0x560311401b0026,0x1dd071140840026,0x4806b1140790026,0x1409711c01b0026,0x1e1eb11c0250026,0x2e2f311c04b0026,0x37cdd1240640026,0x487771240880026,0x4d1811340790026,0x87a713400f0027,0x1d2831340330026,0x1d6cf1340280026,0x324f13c0100026,0x3e7eb13c0720026,0x12491440160048,0x2277d1440370026,0x24b091440570026,0x57c9d1440720026,0x8314401e0088,0xb23f1440180026,0x355a31440540026,0x1d22514c0810026]

private def baseW63 : Array ℕ := #[0x5eee114c00c0027,0x1ff714c01e0047,0xf08f14c0180026,0x295a714c0780026,0x2efe314c09f0026,0x3e3411540540026,0x22e71540310048,0x2f20b1540870026,0xaf2515c01f0026,0x1eaf715c0460026,0xd21d1640240026,0x13cc11640390026,0x5f55916406a0027,0x1531640160088,0xd70116c0220026,0x2275516c0330026,0x1f4bf16c0310026,0x5b1c716c0790026,0x9591740220047,0x163d1740160047,0x244d517405b0026,0x570f117406a0026,0x1571740180088,0xeaef1740360026,0x1ca5f17401f0026,0x22bf17c0250047,0x75911840100026,0x28ac51840c90026,0x173b18402d0047,0x1c74318407e0026,0xfd118c0160047,0x1c5b518c0340026]

private def baseW64 : Array ℕ := #[0x3bc7118c0750026,0x3d85f18c0420026,0x11f91940370047,0x149b11940460026,0x1e0151940360026,0x331c71940790026,0x91e919c0160026,0x1a8d119c02a0026,0x106b19c0150047,0x32c211a40390026,0x108471a40250026,0xac51ac0250047,0x267111ac0be0026,0x9a531ac00c0048,0x4b1971ac09a0026,0x211b91b405a0026,0x47fcb1b406a0026,0x24f51bc02a0047,0x30491bc0280047,0xd51c40160088,0x113d1c40100048,0x17e11c40340047,0xeeb91c401e0026,0x2ca811c40540026,0x30c211c404b0026,0x583c51c40840026,0x22a8b1c404f0026,0x111b11cc01f0026,0x351791cc0370026,0x3fc2d1cc0870026,0x7171cc0160047,0x2aa31cc0090048]

private def baseW65 : Array ℕ := #[0x7e11d40130047,0xcc51dc0180047,0xd1a51dc00f0027,0x771dc0150088,0xb671dc0100047,0x12a831dc01e0026,0x2b1871dc0750026,0x201f31e405a0026,0x401471e40600026,0x168d1ec02a0047,0x161691ec04b0026,0x1b30d1ec0250026,0x215e11ec0370026,0xdf1ec0130088,0x4aa3b1ec0610026,0x5a5cb1ec0600026,0x1b711f40330047,0x391611f404c0026,0x6ef1f40180047,0x109eb1f40130026,0x1b17f1f40780026,0x19b11fc01b0047,0x47bf51fc07e0026,0xe3d71fc0240026,0x31f531fc0a90026,0x3fa771fc0600026,0xb320400f0088,0x16a0920c0250026,0x226b520c02d0026,0x2fbfd20c04c0026,0x852140150088,0x11fa12140420026]

private def baseW66 : Array ℕ := #[0x33d092140730026,0xea4f21400f0027,0x1ab472140310026,0x6c721c0240047,0x13303f21c0100027,0x1fbf522409d0026,0xfc4b2240180026,0x1a69d22c0750026,0x61d9522c0730027,0x3d11d23405a0026,0x15732340400047,0x2c6832340460026,0x25f6523c05a0026,0x8f23c0150088,0x1bf6f23c0370026,0xbe524400f0047,0x278cb2440450026,0x5064f2440870026,0x513d24c0130026,0x1ea724c0250047,0x1006f24c00c0048,0x14c9b24c00f0048,0x1c93724c0390026,0x3066724c05b0026,0x17d7125401f0026,0x309ed25408d0026,0x20cf25401e0048,0x3370b2540ae0026,0x164525c0240047,0x31f3925c0420026,0x1f11325c0400026,0x19bbb2640720026]

private def baseW67 : Array ℕ := #[0x232d26c0280047,0x5541526c0700027,0x55f0526c0870026,0xcb726c0100047,0x1b48d2740870026,0x3fced2740420026,0x4b38b27409c0026,0xc8d127c0150026,0x4a51927c0700026,0x1065727c0160026,0x170fb27c01f0026,0xa12840150088,0x18a6128401e0026,0x2053b2840310026,0x209872840280026,0xb48528c01f0026,0x148f28c0340047,0x3d19728c0600026,0xa64529400c0027,0x131b92940280026,0x90b2940100047,0x2a9b32940610026,0x9d529c0340047,0x217729c0250047,0x1eff92a40450026,0x18f4b2a40220026,0x1ff032a40330026,0x1e1872ac0220026,0x90d12b40150026,0x2ae392b40780026,0x2db572b40520026,0x350eb2b40400026]

private def baseW68 : Array ℕ := #[0x95b52bc0130026,0x2c2272bc0390026,0x19ba12c402a0026,0x33b412c40570026,0x812cc0130088,0x3cb992cc05b0026,0x425d52cc0720027,0x10b92d40180047,0x2a3b52d40540026,0x3d07d2d40610026,0x59e992d40640027,0x69972d400c0048,0x457d72d40720026,0x489d92dc0720026,0xf8c32dc0130026,0xf2d2e40130047,0x325cd2e40b80026,0x8bb2e40150047,0xbb2ec0150088,0x11eb2ec0100047,0x85ef2ec01f0026,0x2491b2ec0370026,0x1c152f401e0047,0x1a8912f405a0026,0x4b3dd2f404b0027,0x85d2fc0220047,0x10912fc02a0047,0x207b12fc05b0026,0x57ae52fc0810026,0x19a1f2fc01f0026,0x2e9472fc06a0026,0xc1b93040130026]

private def baseW69 : Array ℕ := #[0x375853040360027,0x4504530405b0026,0x293ef3040700026,0x3667b3040b80026,0xc69d30c0160026,0x1eacd30c0250026,0x4e35930c0780026,0x1694f30c0280026,0x30bab30c0340026,0x63d3f30c0610027,0x125bd31405b0026,0x35e7d31404b0026,0x4db593140570026,0x424bb3140930026,0xd06531c01e0026,0x588fd31c0730026,0xfd8331c0280026,0x3b14f31c0610026,0x216b1331c0130027,0x106932401f0047,0xe45332401e0026,0x13e8f3240240026,0x26b573240610026,0x28c2932c0310026,0x333bd32c08b0026,0xcb32c0150088,0x3d92b32c09a0026,0x5421b32c0840026,0x10d13340150047,0x2de6533404f0027,0x30b8333404c0026,0x199d33c01f0047]

private def baseW70 : Array ℕ := #[0x1bbf933c0240026,0x2dcd733c0370026,0x934400f0109,0xd13440150088,0x7433440160047,0x377bb34405a0026,0x2901934c0570026,0xf2a13540180026,0x1890535405a0026,0x310093540600026,0x8d73540150047,0x31f133540570026,0x3d38b3540a60026,0x16b8935c01f0026,0x2607535c02d0027,0x4cfe535c0790026,0x11a335c0160047,0x15ef35c0340047,0x450bf35c06a0026,0xde553640450026,0xd2736401f0047,0x2b9233640310026,0x328db3640730026,0x194536c0370047,0x1c8e936c0520026,0xf4f36c0240047,0xdd3740150088,0x20813740250047,0x20a273740220026,0x223ef37402a0026,0x332a33740420026,0x1655137c0630026]

private def baseW71 : Array ℕ := #[0x1fbb537c02a0027,0x377fb37c04b0026,0x41f8f37c04f0026,0x15c73840330047,0xb138c01f0088,0x5733938c0610027,0x2536b38c04f0026,0x4451338c0780026,0x1e313940240048,0x119c139401f0026,0x418bf3940880026,0x1be9b39c01e0026,0x1efd339c0310026,0x4c0eb39c05b0026,0x1d8013a40640026,0x30fb93a40310027,0x10a593ac02a0026,0x15bfd3ac0280026,0x511993ac0610026,0x13473ac0180047,0x393c33ac0450026,0x893b40250088,0x8bd3b401b0047,0x2782d3b40630026,0x3a4f53b40a90026,0x15a6f3b40600026,0x1c5133b402a0026,0x9b93bc0100047,0x132353bc0130027,0x3e6013bc09c0026,0x4131f3bc0700027,0xfc93c40360047]

private def baseW72 : Array ℕ := #[0xf353cc0370047,0x1f9d3cc0240047,0x2b3f73cc0790026,0x3af873cc0520026,0x1e4f13d40570026,0x488553d40720026,0x8953dc0160047,0x16413dc01b0047,0x18fd3dc02a0047,0x73393dc0240026,0xf73dc0150088,0x372373dc0600026,0x603a33dc0730026,0x363c53e40630026,0x3ba193e40700026,0xed73e40180047,0x118133e40130026,0x1c533ec0220047,0xfd3f40150088,0x204cf3f40390026,0x41d893fc0610026,0x23da73fc0240027,0x2ef633fc0e80026,0x4f854040090027,0x405214040610026,0x113074040220026,0x3d9f74040520026,0x3083540c0570026,0x1654340c0220026,0x3ada340c0c70026,0xe1b4140390047,0x1a84341402a0026]

private def baseW73 : Array ℕ := #[0x16ce541c0280026,0xacb41c0130047,0x2b59b41c02d0026,0x390bf41c0400026,0x15bd42401b0047,0x3cb5942407e0026,0x190f4240150047,0x144ab42405a0026,0x1431d42c0160026,0x2881d42c0600026,0x339d942c06a0026,0xa742c0100088,0x149342c0130048,0xef5342c0370026,0x2b27f42c0330027,0x3a31f42c04b0026,0x12a143401e0047,0x1fed14340340026,0x372b14340610026,0x1418f4340250026,0x18a9b4340370026,0x239d14440400026,0x3511d4440390026,0x5c0294440700026,0x49874440100026,0x19d6144c0370026,0x298f144c0400026,0x1d3344c02a0047,0x2a7fb44c0d20026,0x18f214540390026,0x406c54540b40026,0x4dd745400a0048]

private def baseW74 : Array ℕ := #[0x3252f4540640026,0x139c945c0570026,0x465e545c09c0026,0x153946c01b0047,0x16c946c0360047,0x5ff4946c0630026,0x6980546c0700026,0x3495746c0600026,0x1a2b14740220026,0x210114740280026,0x284474740c70026,0x4997b4740610026,0x1dd547c0220047,0xe0e3147c00f0027,0x24ab47c01e0048,0x1b69f47c01b0027,0x4e2bb47c0750026,0xcefd48401f0026,0x1ac7948402a0026,0x29d194840520026,0x47e594840460027,0x166b4840240047,0x1b99148c0250026,0x1843f48c02a0027,0x1f2694940720026,0x12ee74940540026,0x3d24b4940af0026,0x1326d49c0220026,0x183349c01e0047,0x613f49c0150026,0xd98f49c01b0026,0x3e79749c08e0026]

private def baseW75 : Array ℕ := #[0x7cd4a40100047,0xb1554a40150026,0x1c0094a40310026,0x21d014a40610026,0xc05f4a40220026,0x21f294ac0730026,0x12b4ac0150088,0x11f7f4ac0180027,0x33ce74ac0e50026,0xed94b401e0047,0x151814b401e0026,0x3f2294b40540026,0x67b74b40130026,0x3daeb4b40640026,0x127214bc0220026,0x1ceb54bc0420026,0x125f4bc0250047,0x1a1974bc0250026,0x1ddbf4bc02d0026,0x54c40100109,0x19054c401f0047,0x3f9354c40640026,0xd3ef4c40100027,0x23cdf4c40b10026,0x39ba94cc04c0027,0x11374cc0150047,0x196b4cc0330047,0x241c34cc0330026,0x1a354d402a0047,0x1034d40160088,0x6174d40090089,0x4685b4d404f0026]

private def baseW76 : Array ℕ := #[0x79554dc0150026,0x607354dc0600027,0x24b8b4dc02d0026,0x1afab14e40100027,0x4139b4e40540026,0x173bd4ec0240026,0x230694ec0390026,0x2192b4ec0a60026,0x330774ec0450026,0x3821b4ec04f0026,0x4187f4ec0720026,0x431e54f407e0026,0x19434f40240047,0x1cc94fc0360047,0x304894fc0390027,0x51c794fc05b0027,0x54af54fc05a0026,0x3ee534fc0b40026,0x47c834fc0720026,0x236e15040780026,0x4725d5040640026,0x55a655040810026,0xa6f50400f0048,0x24375040280047,0xb3950c0160047,0x14350c0150088,0xe75750c01f0026,0x2ba8750c0420026,0x2b8f951404b0027,0x512895140720026,0x116075140130026,0x311d75140400026]

private def baseW77 : Array ℕ := #[0x2096551c0330026,0x263a151c04b0026,0x40e3151c0720026,0x83bf51c0180026,0x5629f51c0790026,0x13bbd5240250026,0x20e4952404b0026,0x29c795240630026,0x447095240730026,0x81f52400c0089,0x1b8f152c04b0026,0x3240752c0360026,0x3fb4352c0520026,0x4037752c0730026,0x2724d5340570026,0x5da915340720026,0xbe2b5340180026,0x2271b53407e0026,0x10e4153c04b0026,0x1b7b53c0220047,0xe12353c0160026,0x4519b53c0600026,0x11555440150047,0x3308d54406a0026,0x4a46d54404f0026,0x10cb354401f0026,0x518a35440780026,0x95554c0150047,0x90af54c01f0026,0xe3955404b0047,0x31c415540dc0026,0x14ab55401f0047]

private def baseW78 : Array ℕ := #[0x131d55c0450047,0x15755c0150089,0x198c355c0220026,0x180f156402d0026,0x4ad0d5640700026,0x4da2b56409a0026,0x252e956c02d0026,0x158b756c04f0026,0x16ca55740400026,0xe35957c0220026,0x1718957c0280027,0x1cbc557c0400026,0x2f88d57c0810026,0xd19357c0150026,0x2117f57c0310026,0x3147b57c05a0026,0x1b2958401f0047,0x1cded5840330026,0x20d358402a0047,0x100435840160026,0x1a38b5840310026,0x32a8f58404c0026,0x24ddd58c0540026,0x28a0558c0400026,0x3652958c0520026,0x4631158c0460027,0x1d1f58c0240047,0x6dfb58c00f0026,0x3115f58c0d90026,0x71815940150026,0x125f95940160027,0x4314559408e0026]

private def baseW79 : Array ℕ := #[0x6e7cd5940090028,0x75940160109,0x3ef5940100089,0x83b59401e0047,0xc54b5940130026,0x47f335940700026,0x2b6559c0240047,0x266af59c0450026,0x4197359c04f0026,0x4c2fb59c0630026,0x1a8115a40280026,0x30cb55a40420026,0xc8b5a40160047,0xa8675a40240026,0x3985b5a409c0026,0xf87d5ac0450026,0x5e7c55ac0730026,0x116f5ac0150048,0x1df15b40250047,0x20c155b40360026,0xf5b40130109,0xc2d5bc0130047,0x198a95bc0330026,0x10d5c401e0088,0x16e495c40180026,0x1e8bf5c40390026,0x33bcf5c405b0026,0x551035c40870026,0x12a55d401b0047,0x3575d5d40390026,0x197b5d40150048,0x2e3275d40600026]

private def baseW80 : Array ℕ := #[0x1a455dc01e0047,0x271195dc0700026,0xb77f5dc0130026,0x142f35dc0640026,0x342475dc0520026,0x283a95e40340026,0x1475e401b0088,0xed9b5e40420026,0x390ff5e40390027,0x10e95ec0180048,0xbbcf5ec0220026,0x400875ec08e0026,0x173a675ec0100027,0x277915f40330026,0x9815fc0150047,0xe8f15fc0100026,0x1658d5fc0250026,0xb75fc0130088,0x2fb9b5fc0d30026,0x4bec75fc0840026,0x2fa0d6040570026,0x66560c0220047,0x18d6960c05b0026,0x27e0960c0870026,0xb4961401b0047,0x169d6140130047,0x2f6f16140330026,0x3b7e961407e0026,0x2d776140100048,0x439cb6140570026,0xb0ed6240130026,0x2508d6240450026]

private def baseW81 : Array ℕ := #[0x3228562c04f0026,0x3fa8962c0640026,0x206762c0280047,0x2828f62c0400026,0x4dc1f62c0790026,0x11f563401b0047,0xb7f96340160026,0x2eb63400c0089,0xdc8163c0130026,0x2b97563c04c0026,0x28d216440750026,0x3f0996440520026,0x21cb6440240047,0x186d64c01f0047,0x2c33d64c0450026,0xd4b64c00f0047,0x19b596540460026,0x4cced6540810026,0xa2f65c0250047,0x28db6640280047,0x16d1366401e0026,0xd2166c02d0047,0x2e5d766c0cd0026,0x3979366c0880026,0xf7b56740250026,0x10a76740330047,0x117167c01b0047,0x220b67c02a0047,0x14a8767c0340026,0x23b2767c0610026,0x2b37767c0600026,0x26968400a0089]

private def baseW82 : Array ℕ := #[0x430556840780026,0x511eb68408d0026,0x311968c0280048,0xccf568c0390026,0x3dafd68c06a0027,0x4ba6d68c0720026,0xdb68c0160088,0x52768c0090089,0x2df9f68c0540026,0x4262f68c0a60026,0x4e59768c0930026,0x17e96940160048,0xab69401e0088,0xe9176940180026,0x1ecdb69401f0027,0x21a8f6940330026,0x45c4b6940540026,0x3a89d69c0450027,0x6022d69c0750026,0xe5c769c02a0026,0x42ff769c08b0026,0x38f6d6a404b0027,0x36336a401f0048,0x906f6a402d0026,0x324d6ac0240047,0x163c56ac0180026,0xef8f6ac0330026,0x3fadb6ac0540026,0x13fa56b40280026,0x47acb6b40930026,0x343dd6bc0330027,0x361f16bc0610026]

private def baseW83 : Array ℕ := #[0x2805b6bc0310026,0x11b6c40180088,0xd9b6c40370047,0x1a7f6c40220047,0xc2136c40360026,0x43abf6c405a0026,0x18f16cc01e0047,0x1e1f96cc0280026,0x56b0d6cc0880026,0x5a1bd6cc0750026,0x6cbb6cc0220026,0xe05d6d400a0049,0xcbdb6d40240026,0xbd696dc0160026,0x14136dc01f0047,0x2d0136dc0c70026,0x46fb36dc0730026,0x17996e401b0047,0x1b7396e40360026,0x3a7836e40600026,0x50fdf6ec0880026,0x916f40130088,0x24816f402d0047,0x10c896f40310026,0xb8bf6f40100026,0x2485b6f404c0026,0xb7316fc0330026,0x11c36fc01e0047,0x26776fc0240047,0x1100f6fc0180026,0x79d70401f0047,0x342c37040610026]

private def baseW84 : Array ℕ := #[0xc8170c0420047,0x1575d70c0360026,0x16164d70c00f0027,0x1b8b70c0100048,0x11657140340047,0x1970b71402d0026,0x50fb771408b0027,0x255371c00c0026,0x49a597240520027,0x277b7240240048,0x10fe77240310026,0x1c52972c0330026,0x1e33d72c0280027,0x34c2d72c0780026,0x3e29172c0810026,0xe4b72c00c0048,0x1120f72c0150026,0x300fb72c04f0026,0x1ca0d7340220027,0x2425d7340390026,0x1e8373401e0047,0xfdf73c01e0047,0x12fc57440240026,0x1f6cd74c0730026,0x21a5974c02d0026,0x364a17540460026,0xbfdf75401b0026,0x2bf337540420026,0x428237540840026,0x14c1d75c0240027,0x2d89975c0370026,0x81775c0100047]

private def baseW85 : Array ℕ := #[0x175576401e0047,0x544b97640750026,0xa2fb7640130026,0x1ba477640390026,0x3abef76408b0026,0x60edf7640640026,0xa16d76c02d0026,0x10c1176c0280026,0x3faa776c04b0027,0x1008d7740100027,0x13cb577401e0026,0x5b66977405b0027,0x4cf5b7740640026,0x2e13977c0840026,0x37d1577c0570026,0x5222d77c07e0026,0x63d2f77c06a0026,0xc097840250047,0x1faf57840420026,0x2af6d7840be0026,0x2fa9f78404b0026,0x8578c0240088,0x28f378c0220047,0x12bef78c0360026,0x15d179400f0048,0x38bc17940810026,0xfa237940150026,0x4a14b7940780026,0xa4d79c01f0047,0xae57a40180047,0x178217a40420026,0x3efc57a40750026]

private def baseW86 : Array ℕ := #[0x968b7a402a0026,0xbf7ac0100088,0x29ac37ac0330026,0x161197b401f0026,0x236617b40af0026,0x136b77b40420026,0x2f9e37b40ae0026,0x1ddd7bc02a0048,0x5a057bc0150026,0xc4a97bc0160026,0x370a57bc0390026,0x1b3eb7bc02d0026,0x2a48b7bc0bb0026,0x42b8f7bc06a0026,0x1af3d7c40280026,0x4125f7c40790026,0x5d58b7c40780026,0x19f97cc0250047,0x2a16f7cc0390026,0x48f937cc0700026,0x20f277d40460026,0x2b3377d40390027,0x46ef97dc04f0027,0x25e97e401f0048,0x29cc57e402d0026,0x280d77e40450027,0x371777e409a0026,0x4b6db7e40610026,0x14ed7ec0180047,0x888d7ec0100026,0xd1997ec0250026,0xe177ec0330047]

private def baseW87 : Array ℕ := #[0x179c37ec0280026,0xc897f40130047,0x299a97f40b80026,0xb917fc0160047,0x180cf7fc0460026,0x629c98040780026,0xf178040180047,0x14c478040220026,0x21c178040280027,0x457938040810026,0x2044580c0330026,0x24e1980c0520026,0x3d51d80c04f0026,0x4f01f80c0540026,0x144498140280026,0x3da018140600026,0x41a758140630026,0x80c78140240026,0x4441181c05a0026,0xd5b81c0360047,0x17a9781c0240026,0x40c0381c0610026,0x2905582404b0026,0x2a7f78240340026,0x1cb4582c08e0026,0x28ec782c00a0027,0xcfd83401f0047,0x2dedd8340730026,0x184f78340180027,0x1797383c01f0026,0x1008f8440180026,0x3194984c08e0026]

private def baseW88 : Array ℕ := #[0x1396784c0220027,0x2c06b84c04f0026,0x3cf1f84c0790026,0x195cb8540360026,0x75d85c01e0047,0x4060585c0700026,0x49c6985c0790026,0x8785c01f0088,0x1070785c0160027,0x163ff85c0400026,0x3c04b85c08e0026,0x40ae98640930026,0x4bf6186408d0026,0x1662786404c0026,0x36a5f86c0540026,0x8d8740100088,0xdd587401b0047,0x523658740810026,0x224678740600026,0x183dd87c0780026,0x30ae187c0640026,0x18c787c0280047,0x3403387c0340027,0x50e4f87c08e0026,0x27dad8840360026,0x328618840520026,0x5f8840160088,0x6b0388401e0026,0x2603188c08b0026,0x3590588c04f0026,0x170ef88c01e0026,0x4439989404c0027]

private def baseW89 : Array ℕ := #[0x4c5178940730026,0x132589c0160047,0x1010989c0240026,0x2253989c0340026,0x2790389c0af0026,0x11018a40160047,0x24578a40330048,0x24abd8ac0310026,0x333298ac0420026,0xb278ac0100048,0x1ce538ac0540026,0x335518b40930026,0x15838b40220047,0x98bc00c0109,0x213d8bc0330047,0x60218bc01b0026,0x2d7c58bc0460026,0xac98c40390047,0x5751d8c40730026,0xb8c40160109,0x180078c40450026,0x2ebb38c40750026,0x32a978c40420026,0x33bc98cc0af0026,0x44a7d8cc09c0026,0xe4f8cc0310047,0x2c638cc01e0048,0x1fff78cc0570026,0x26faf8cc02a0026,0x483558d40600026,0x9d38d400f0047,0x1aa9f8d40370026]

private def baseW90 : Array ℕ := #[0xd98dc0220088,0x155b8dc0360047,0x1e3778dc0390026,0x2fa5f8dc0630026,0x459298e40790026,0x2ce0b8e404f0026,0x2fc878e40330026,0x34f598ec0570026,0x12418f40150047,0x118c18f40570026,0x29fc58f40720026,0x553f8f40180026,0x4ea4b8f40870027,0xc3698fc02d0026,0x175258fc0250026,0x4d11b8fc04b0027,0x68baf8fc0700026,0x13d59040250047,0xa5ed90400c0048,0x1435990401b0026,0x1f51590405b0026,0x148ae590400f0027,0x4c78d90c04f0026,0x2633f90c0a90026,0x335cb90c0720026,0x49ebb90c0570027,0xa799140240047,0xdfc191401e0026,0x4586d9140880026,0x2c25f9140360026,0xf50d91c04c0026,0x1d3b91c0250047]

private def baseW91 : Array ℕ := #[0x197bf91c01f0026,0x1ffa791c0360026,0x33f9391c08d0026,0x2032d92402d0026,0x353819240b40026,0x185b9240360047,0x234b92402a0048,0x4532b92405b0027,0x128192c01e0047,0x4a5d92c0150026,0x1681b92c02d0026,0x255ff92c0280026,0x25b799340450026,0x2a8d19340460026,0x3030d9340630026,0x14779340160047,0x112c39340240026,0x110d639340090028,0xa5193c0150047,0x1ab993c0160048,0xa0b593c0090049,0x359f993c0570026,0xbf93c01e0088,0x8f393c01b0047,0x11ef93c0130047,0x259eb93c0330026,0x1899440180089,0x2585d9440a60026,0x2d0ad94407e0026,0x493d99440720026,0xc4994c01b0047,0x14e395402a0047]

private def baseW92 : Array ℕ := #[0xa3139540160026,0xd8fb95400c0048,0x1dacb95402a0026,0x28f4395405b0026,0x186995c0310047,0x1b29195c02a0026,0x22ae195c0310026,0x237c595c0280026,0x10cb95c0100047,0x4dbb95c01b0048,0x262ef95c0330026,0x3a2db95c0640027,0x125d96401f0047,0x21f5d9640400026,0x229539640240026,0xfd96c0180088,0xada596c0360026,0x2583596c0310026,0xdaf96c02a0047,0xdac396c0100048,0x1ad4f96c05b0026,0x12d9597401e0026,0x31b239740460026,0x4b61597c0610026,0x524d397c0630026,0x134a198401f0026,0x36d6198409d0026,0x1039840100089,0x3bb4f9840540026,0x22a2598c0610026,0x40b6598c05b0026,0x1a2cb98c0360026]

private def baseW93 : Array ℕ := #[0x2cf9398c0370026,0x48d4798c0600026,0x278199402a0047,0x397f99940d20026,0x1b81799404f0026,0x10999c0160088,0x349999c00f0026,0x37a7d99c0540026,0xf81b99c0390026,0x429af99c08d0026,0x10799a40130047,0x2ed499a40540026,0xda9f9a40150026,0x2c02b9a40340027,0x4472f9a408e0026,0x4fba79a40700026,0x274659ac0340026,0x41ef59ac0810026,0x13f9ac01b0088,0x573019b405a0026,0x28dcb9b40280027,0x541979b40810026,0x59bd39b407e0026,0x637af9b40630027,0x9459bc0160047,0x1f259bc0310047,0xd5f9bc0220047,0x2410b9bc0420026,0x536139bc0870026,0xb6d9c401b0047,0x15bc19c40240026,0x1c5079c40600026]

private def baseW94 : Array ℕ := #[0x142919cc0370026,0x3698b9cc0600026,0xfbd9d40250047,0x17f19d402d0047,0x382f19d40be0026,0x29b79d400c0026,0x11e59dc02a0047,0x97e19dc0160026,0x1978b9dc0400026,0x254379dc0340026,0x42899e40150026,0x142339e402d0026,0x3055f9e40790026,0x16359ec0340047,0x22839ec0310047,0x237b79ec09d0026,0x3a0a79ec0570026,0x10299f40240047,0x185d9f40390047,0x409599f40540026,0x4ff719f408b0026,0x1e25f9f40520026,0x302459fc0720026,0x8b9fc0160088,0x3479fc0090089,0x1d41f9fc0540026,0x25f939fc04f0026,0x3ecd9a040460027,0x4aefda040730026,0x6267a0400f0026,0x2beb3a040d90026,0x1ed5a0c00a0026]

private def baseW95 : Array ℕ := #[0xb539a0c0130026,0x21e29a0c0330026,0x4d76da0c0880026,0x14cfba0c01f0026,0x2695ba0c0700026,0x30f61a140370026,0x1da97a140240026,0x37cf3a1409c0026,0x1bb9a1c0360047,0x4251fa1c0640026,0x4eac7a1c0810026,0x18541a240250026,0x22cd5a2409a0026,0x63a2401b0088,0xc7a240130088,0x1a2ba240330047,0x10f17a240220026,0x66903a240720027,0x961a2c0180047,0x39aa9a2c0c30026,0x9baba2c0160026,0x113fba2c01e0027,0x1e10fa2c0310026,0x35a34007010a,0x99a340100088,0x3f9c9a340840026,0x4b3b9a340640026,0x52691a3406a0026,0x170fa3402d0047,0x264ba340280047,0xfacba340150027,0x5be53a340790026]

private def baseW96 : Array ℕ := #[0x1581a3c02a0047,0x12ccda3c0450026,0x11cba3c01f0047,0x31d17a3c0630026,0xd775a4401f0026,0x3a121a440460026,0x321fba440880026,0x1265a4c0240047,0x821da4c0180026,0x20921a4c0340026,0x453a7a4c08e0026,0x14925a540310026,0x2774ba540c30026,0xf49a5c01e0047,0x373a5a5c0750026,0x1edffa5c0280026,0x368da6400c0026,0xdbba6401b0047,0x1f4fa6402d0047,0x4443fa640700026,0xc2da6c0180047,0x1a461a6c0420026,0x2fe47a6c0af0026,0x5e69a740160026,0xf4cda7401b0026,0x54db1a740840026,0xa9fa740150047,0x1f477a7406a0026,0x3b039a7c04c0026,0x181ba7c0220048,0x25397a7c0b80026,0x2e9fba7c0390026]

private def baseW97 : Array ℕ := #[0x5d9efa7c05b0027,0x9e4da8c0130026,0x2122da8c0450026,0x5e259a8c0640026,0x4b6efa8c0870026,0x13a3a940250047,0x1435efa9400c0028,0x2d06da9c0640026,0x21583a9c0240026,0x57273a9c0700026,0x1951aa40310047,0x2f365aa40610026,0x389c9aa40570026,0xa8dfaa401f0026,0xdcdaac0100047,0x11709aac0280026,0x3bd29aac0610026,0x21267aac02d0026,0x542cfaac0630027,0x6362dab400a0027,0x21bbab400c0048,0xb371abc0100026,0x29353abc0370026,0x2b6dfabc07e0026,0x125b5ac40180026,0x3f795ac407e0026,0xab3ac40150047,0x3e88bac40700026,0x3e6fdacc0460026,0xcdbacc0340047,0x63183acc06a0026,0x36af9ad40520026]

private def baseW98 : Array ℕ := #[0x2f6c3ad40460026,0x56e5adc0100026,0x3ac05adc0730026,0x2c87dae404b0026,0x1353ae40420047,0x212a7ae40360026,0x5970daec0730026,0x1c1faec02a0047,0x1895baec0450026,0xdadaf401e0047,0x316a1af40750026,0x147f1afc0240026,0xc1fafc0400047,0x19323afc0340026,0x446efafc05a0027,0x2014db0408e0026,0x6c9e9b040700026,0x2f17b0401b0048,0x44bd3b0408d0026,0xe201b0c00f0026,0x332f9b0c0bb0026,0x65fdb140160026,0x1569db140310026,0x1acbb1402d0047,0x931bb140220026,0xd3b1c00f0088,0x12cbb1c0150047,0x57a63b1c0840026,0x9a403b1c00a0028,0x2da85b240450026,0x32391b2404f0026,0x3dd81b240b10026]

private def baseW99 : Array ℕ := #[0x2b37b2401f0047,0x1835db2c0360026,0x382b1b2c09d0026,0x1e87b2c02a0047,0xe2d3b340280026,0x22837b340630026,0x24bc3b340420026,0x1689b3c01b0048,0x3e3f9b3c04b0026,0x65e59b3c0630027,0x1f66bb3c08b0026,0x37d6fb3c0600027,0xb05b440280047,0x1c99b4401e0047,0x72edb440150026,0x1a113b440810026,0x22c87b4402d0026,0x3643fb440400027,0x15d81b4c0340026,0x178d9b4c0250026,0xc50a1b4c00c0027,0x2f64bb4c0420026,0x1f1c1b540390026,0x24815b540360026,0x35efdb540700026,0xf663b5402d0026,0x2eb91b5c0600026,0x332a9b5c05a0026,0x12dbb5c01b0047,0x42bafb5c0450026,0x1eea5b6402a0026,0xf8bb640250047]

private def baseW100 : Array ℕ := #[0xfd6fb6401b0026,0x7db5b6c01b0026,0x21d55b6c0220027,0x2ab85b6c0390026,0x146fb6c00c0048,0x240fb6c01e0047,0xdcd5b7401f0026,0x1eb89b740880026,0x39619b740400027,0xba7b740280047,0x3dbd3b740610026,0x1a1db7c0240047,0x23b9fb7c0790026,0x30b6fb7c0520026,0x19b15b8402d0026,0x29abfb840370027,0x5b0fbb840750026,0x1be0db8c0460026,0x1d1fbb9402d0026,0x3b81fb9c0840026,0x13083fba400c0027,0x18af83ba400f0027,0x1d49a3ba40100027,0x47ddbac0070049,0xe549bac0160026,0x11d25bac0340026,0x17761bac0310026,0x367abbac0c70026,0x18b4fbb40330026,0x7d1bbc01b0047,0x235a1bbc0630026,0x39e91bbc0730026]

private def baseW101 : Array ℕ := #[0x135f7bbc0600026,0xf265bc401b0026,0x32b25bc40930026,0x49415bc40730026,0x4b229bc40810027,0x54059bc40840026,0x138bbc40220047,0x14b43bc40150027,0x15b3bcc01e0047,0x10397bcc01b0026,0x9dbd40240088,0x99bdbd40100026,0x25357bd407e0026,0x20791bdc0450026,0x1d753bdc0360026,0x16e5be40250047,0x13f61be401f0026,0xbbe40130109,0x14c1bec01e0047,0x32afdbec0780026,0x56101bec0840026,0x1534fbec0150027,0x2a1b1bf402d0026,0x41b09bf40400027,0xd57bf40280047,0x2e27bf402a0048,0x8b1fbf40150026,0x4fc9fbf409c0026,0x75bfc01b0088,0x14061bfc0220026,0x15c1c040370047,0x18f19c040460026]

private def baseW102 : Array ℕ := #[0x1ee39c0c0360026,0x34adbc0c0630026,0xaafdc1401f0026,0x3b649c140460027,0xb07c140150047,0x5d0fc1400f0026,0x1149c1c0180047,0xad25c1c0250026,0x10761c1c02d0026,0x41569c1c0750026,0x351e7c1c09a0026,0x4929dc240780026,0xc9bc240330047,0x151ffc240280026,0x338b7c240810026,0x15585c2c01e0026,0x16b65c2c0240026,0x206adc3402a0026,0x140bc340130047,0x1fb29c3c0220026,0x59635c3c0640026,0x411bbc3c09a0026,0x171ddc440370026,0x4790fc4408e0026,0x4fc4fc4406a0026,0x21559c4c04c0026,0x39c5dc4c0d30026,0xeab9c540160026,0x5c6ddc540780026,0xefc5401f0088,0x275d7c540400026,0x16aa9c5c0420026]

private def baseW103 : Array ℕ := #[0x238e9c5c0250026,0x123c5c0130088,0xa727c5c0340026,0x116dfc5c0070049,0x69dc6401b0047,0x1c7dc640220048,0x1bce5c640330026,0x5ed5bc640720026,0x246fdc6c0630026,0x1bb57c6c01e0026,0x27c4fc6c0720026,0xc4ddc7402a0026,0x11c3c7402d0047,0x2b527c740450026,0x43c2bc7408b0026,0xc705c7c0240026,0x232b1c7c0370026,0x223a7c7c0360026,0xb23c840150047,0x282c7c840880026,0x122dc8c0160047,0xcb55c8c0150026,0x306d1c8c0400026,0x1007c8c01e0047,0x1b51fc8c0790026,0x2e1e7c8c0810026,0x386c1c9406a0026,0x163c9401e0088,0x109fc9401b0047,0x2e6cbc9407e0026,0x7c9c00f0109,0x908fc9c00a0048]

private def baseW104 : Array ℕ := #[0x15187c9c02d0026,0x5d757c9c0640026,0x486a1ca40730026,0x148bca400f0047,0x4da6bca40750026,0x23a8dcac0360026,0x16b3cac0220047,0x5fbfcac01e0026,0xb9fbcac0160026,0x39153cac0600026,0x58297cac05b0026,0x1be89cb40250027,0xa67cb40370047,0x875cbc00f0047,0x1ff95cbc0750026,0x11dffcbc0280026,0x17d1fcc40240026,0xeedcd40360047,0x1a721cd40240026,0x451f1cd40700026,0x3c0bcd40130026,0x23b5fcd40640026,0x114d9cdc0250026,0x151c9cdc0180026,0x23a3cdc02d0047,0x29a7fcdc08d0026,0x3a933cdc05a0026,0x3f949ce408d0026,0x59ba5ce40840026,0x1a68fce40250026,0x40853ce404c0027,0x42667ce40b40026]

private def baseW105 : Array ℕ := #[0x27729cec0330026,0x9f7bcec0180026,0xff2fcec01e0026,0x2fbc7cec0540026,0xe75dcf40130026,0x13131cf40460026,0x66dd1cf40730026,0xdbd9cfc0180027,0x29f05cfc0450026,0x19f5bcfc0730026,0x2a31fcfc0330026,0x1bddd0400a0048,0x276cbd040520026,0x1315d0c0390047,0x121c9d0c0220026,0x2a76fd0c0450026,0x28f9dd140400026,0x2a997d140370026,0x270f5d1c0330026,0x638edd1c0750027,0xefd1c0180088,0x3942bd1c05a0026,0xf44dd240340026,0x3c62dd240af0026,0x49b75d2409c0026,0x17ba7d240310026,0x2120bd240420026,0x489afd2408e0026,0x1bb5d2c0340047,0x31699d2c04c0026,0x2e52fd2c0460026,0x2b89d340060049]

private def baseW106 : Array ℕ := #[0x176c9d3400c0048,0x19479d340700026,0x46bd1d3405b0026,0x76bbd340130026,0x1c9cbd340360026,0x42617d3409d0026,0x2c625d3c0570026,0x41101d3c0870026,0x10fbd3c0340047,0x1e48fd3c04c0026,0x389a7d3c05a0026,0xe9c9d440280026,0x1f87dd440340026,0x166fdd4c02a0026,0x154bd4c0250047,0x18e41d5401b0026,0x370add540370027,0x9c7d5400c0048,0x11fbd540280047,0xbb83d540150026,0x21efbd5402d0026,0x9b7dd5c0150026,0x38e2dd5c09f0026,0x8f2fd5c0130026,0x23447d5c0810026,0x28e83d5c0360027,0x935d6400c0047,0xee4fd6402a0026,0x1deefd640570026,0x9d6c0100109,0x135d6c0130089,0x55b21d6c0880026]

private def baseW107 : Array ℕ := #[0x25c23d6c0250027,0x18809d7402d0026,0x3e969d740570026,0xa33d740100047,0x10c05d7c0390026,0x50aadd7c06a0027,0x5aa41d840610026,0x158bd840180047,0x21093d840390027,0x13fdd8c01e0047,0x48389d8c0750026,0x10abd8c0390047,0x113a7d8c0150026,0xbfdd940240047,0x21f2e5d940100027,0x165e3d940520026,0x10e1d9c00a0048,0x16455d9c01b0026,0x313f9d9c0370027,0x1e5d3d9c02d0026,0x17eb5da406a0026,0x3fe8dda40780026,0xbb33da401b0026,0x2d067da40810026,0xbe49fda400f0027,0x14771dac01f0026,0x1cecbdac0360026,0x29e9bdac02a0027,0x373e3dac0630026,0x11b1ddb40330026,0x45a5ddb40520027,0x2c933dbc0790026]

private def baseW108 : Array ℕ := #[0x45037dbc0870026,0x504afdbc07e0026,0x59023dbc0630027,0x8391dc40150026,0x11f6ddc40160026,0x19e93dc40220026,0x20937dc40370026,0x34667dc40400026,0x94fdcc0130047,0x21ebdcc01f0048,0xd3a7dcc0150026,0x2565fdcc02d0026,0x59c43dcc0790026,0x35f39dd40870026,0x5ffdd40160047,0x2413dd40090048,0x125e5ddc0180026,0x2a70dddc0330026,0x353b5ddc07e0026,0x568e9ddc0720026,0x13e1de40280047,0x1c3e9de40280026,0x43e49de40640026,0xb3d7de401b0026,0xe253de40130027,0x2a57fde404c0026,0x2e1a7de409c0026,0x3e56bde40840026,0x5a1dec01e0047,0x313a9dec0700026,0xc923dec0160027,0x2f7bbdec0390026]

private def baseW109 : Array ℕ := #[0x1575df401f0047,0x1aeddf40360047,0x26415df40360026,0x12e85dfc01f0026,0x268f9dfc08d0026,0x1383dfc0150047,0x16d9bdfc02a0026,0x35007dfc0460026,0x15f29e040310026,0xf197e040100026,0x1bede0c0360047,0x23699e0c0420026,0x3454de0c05a0027,0xfac7e0c0240026,0x35457e0c04b0026,0x39917e0c0450026,0x408cfe0c0af0026,0x19c9e1401f0047,0x168f1e140640026,0x3a46de140520026,0x50529e1408d0026,0x3da89e1c0610026,0x3e9c5e1c04b0026,0x4aa59e1c0600026,0x8ffe1c01f0047,0x15ecbe1c0220026,0x1b907e1c0370026,0x9c9e240160047,0x44499e240600026,0x4ac81e2405a0026,0x5806be240870026,0x2e08de2c02d0027]

private def baseW110 : Array ℕ := #[0x33ac9e2c05a0026,0x5d33de2c0790026,0x25933e2c0460026,0xf77e340180047,0x3c707e340780026,0x48b21e3c0570026,0x1612be3c0180026,0x534dbe3c0750026,0x139e440160088,0x1075e440240047,0x15f9de4401e0026,0x34975e440520026,0x30101e4c0360026,0x15e0fe4c0610026,0x34fb7e4c0450026,0x2e899e540340027,0x3533de540790026,0x43b45e540460026,0x544e5e540700026,0x108b7e5401e0026,0x248a3e540330026,0x1d91e5c01f0047,0x35821e5c0450026,0x37635e5c0730026,0x52c7de5c0630026,0xfa77e5c0100027,0x13093e6401e0026,0x38f9be640540026,0x13577e6c0220026,0x18fb3e6c0280026,0x1fddde740370027,0x45a29e740750026]

private def baseW111 : Array ℕ := #[0x4edd1e740790026,0x13a5be7402d0026,0x30877e7408b0026,0x564c3e740600027,0xfbbe7c0130048,0x30a9fe7c04f0026,0x2059e8c0160048,0x1b24de8c0240027,0x2c101e8c0520026,0xe7e8c01e0088,0x61e87e8c0750026,0xe9e940220088,0x392f9e9405a0026,0x31117e940a60026,0x16fde9c0330047,0x424afe9c0880026,0x29385ea40520026,0x1319eac0240047,0x2da9eac0280047,0x19d0beac01b0026,0x1601deb40240026,0x18e99eb40340026,0x38dedeb40630026,0x24537eb40370026,0x360cfeb40420026,0x16245ebc01b0026,0x4a185ebc0930026,0x26d7ebc0310047,0x1484bebc05b0026,0x26831ec40330026,0x279f7ec40730026,0x27d7decc04b0026]

private def baseW112 : Array ℕ := #[0x30635ecc05a0026,0x532a7ecc0840026,0x12f1ed401e0047,0x36811ed40810026,0xc1bed40310047,0x170bed40280047,0x1cf47ed406a0026,0x3a661edc05b0026,0x2f77edc0220047,0xc833edc01e0026,0x179efedc0360026,0x84a1ee40100026,0x9d3dee400c0027,0x2f2b3ee40640026,0x16f35eec0420026,0x20b11eec0520026,0x3dd47eec0790026,0x27d55ef40340026,0x2c46def405b0026,0x378e5ef408b0026,0x62cb1ef40600027,0x27dfef401b0048,0x28f1bef40450026,0x9efc0130109,0x13bdbefc01b0026,0x92b9f0401b0026,0x219bdf040420026,0x3d89df040450026,0x55d17f040720026,0x2bd39f0c0310027,0x174bf0c0160047,0x2623f0c0310047]

private def baseW113 : Array ℕ := #[0x138bff0c0240026,0x1527f140220047,0x5638ff1c0810026,0x12a1f240390047,0x13415f240150026,0x3d265f2408b0026,0x77f24009010a,0x1f283f240370026,0x1aef1f2c0400026,0x1829df340520026,0x33c37f340540026,0x7df3c0220088,0x4c405f3c04c0027,0x181ff3c01f0047,0x4b23ff3c08d0026,0x554bff3c0730026,0xc69f440100047,0x130df440250047,0x14133f4402a0026,0xe91f4c0160047,0x3909df4c06a0026,0x1503f4c0220047,0x5b21ff4c0780026,0x175df540240047,0x55015f5405b0026,0x1b667f5401f0026,0x2b963f540520026,0x41cdbf540870026,0x7bff5c0180047,0xb97bf5c0220026,0x1c82ff5c0250026,0x25e93f5c0390026]

private def baseW114 : Array ℕ := #[0x11df6401b0088,0x18f1f640280047,0x10419f640160026,0x127a5f640520026,0x9e7f640240047,0x2323ff640340026,0x27957f640540026,0x33603f6404f0026,0x3993df6c04c0026,0x13dff6c0150047,0x31cd3f6c0f60026,0xc40df740150026,0x4034df740640026,0x47b9df7409f0026,0xaa13f7401b0026,0x2c77bf740810026,0xf1f7c01b0088,0xdc15f7c0160026,0x42e79f7c0570026,0x1dbbff7c0340026,0x217e7f7c0540026,0x195df840280047,0x303d9f8404c0026,0x46751f840790027,0x385bbf8408d0026,0x3a3cff840720026,0x19a55f8c0570026,0x2d20df8c04c0026,0x33cb1f8c0450026,0x3d5d1f8c0720026,0x893f8c0130047,0xae99f9401e0026]

private def baseW115 : Array ℕ := #[0x2165f9c0280047,0x23eff9c0330047,0x11cc3f9c04f0026,0x3583ff9c00a0027,0x23ca9fa404c0026,0x52f59fa40880026,0x12f3fa402d0047,0x4ce47fa40870026,0x99fac01b0088,0x1a2f5fac0220026,0x2bc99fac05a0026,0x1c25adfac0090028,0x35c8ffac09a0026,0xcdfb401e0088,0x11819fb40180026,0x44881fb40880026,0x51851fb40840026,0x19fffb40280047,0x39a7bfb40570026,0xfa9dfbc0180026,0x1a745fbc04c0026,0x3d515fbc0880026,0x4b039fbc0540026,0x14e67fbc0390026,0x43435fc40750026,0x36ebfc40250048,0xbf5fcc0150047,0x16739fcc0240026,0x2ee3dfcc0880026,0x37c6dfcc0840026,0x43919fcc0570026,0x19457fcc0280026]

private def baseW116 : Array ℕ := #[0x3652ffcc0460026,0x111e1fd404c0026,0x2f321fd40840026,0x1fe3fd40220047,0x14f5fdc01b0047,0x35241fdc0460027,0x1c93fdc02d0047,0x5343fdc00f0026,0x3070ffdc0b10026,0x6731fe40180026,0x18391fe40240026,0x1ee35fe40540026,0x36ba7fe40420026,0x50e03fe405a0027,0x52769fec06a0026,0x184bfec01b0047,0xf8e7fec0160026,0x43d9ffec07e0026,0xfc6dff401e0026,0x4518dff409d0026,0x530fdff40700026,0xebdffc0180047,0x2bc49ffc0450026,0x2f3f3ffc0310026,0x338b3ffc0520026]

private def baseAt (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 58 then (if j < 29 then (if j < 14 then (if j < 7 then (if j < 3 then (if j < 1 then baseW0 else (if j < 2 then baseW1 else baseW2)) else (if j < 5 then (if j < 4 then baseW3 else baseW4) else (if j < 6 then baseW5 else baseW6))) else (if j < 10 then (if j < 8 then baseW7 else (if j < 9 then baseW8 else baseW9)) else (if j < 12 then (if j < 11 then baseW10 else baseW11) else (if j < 13 then baseW12 else baseW13)))) else (if j < 21 then (if j < 17 then (if j < 15 then baseW14 else (if j < 16 then baseW15 else baseW16)) else (if j < 19 then (if j < 18 then baseW17 else baseW18) else (if j < 20 then baseW19 else baseW20))) else (if j < 25 then (if j < 23 then (if j < 22 then baseW21 else baseW22) else (if j < 24 then baseW23 else baseW24)) else (if j < 27 then (if j < 26 then baseW25 else baseW26) else (if j < 28 then baseW27 else baseW28))))) else (if j < 43 then (if j < 36 then (if j < 32 then (if j < 30 then baseW29 else (if j < 31 then baseW30 else baseW31)) else (if j < 34 then (if j < 33 then baseW32 else baseW33) else (if j < 35 then baseW34 else baseW35))) else (if j < 39 then (if j < 37 then baseW36 else (if j < 38 then baseW37 else baseW38)) else (if j < 41 then (if j < 40 then baseW39 else baseW40) else (if j < 42 then baseW41 else baseW42)))) else (if j < 50 then (if j < 46 then (if j < 44 then baseW43 else (if j < 45 then baseW44 else baseW45)) else (if j < 48 then (if j < 47 then baseW46 else baseW47) else (if j < 49 then baseW48 else baseW49))) else (if j < 54 then (if j < 52 then (if j < 51 then baseW50 else baseW51) else (if j < 53 then baseW52 else baseW53)) else (if j < 56 then (if j < 55 then baseW54 else baseW55) else (if j < 57 then baseW56 else baseW57)))))) else (if j < 87 then (if j < 72 then (if j < 65 then (if j < 61 then (if j < 59 then baseW58 else (if j < 60 then baseW59 else baseW60)) else (if j < 63 then (if j < 62 then baseW61 else baseW62) else (if j < 64 then baseW63 else baseW64))) else (if j < 68 then (if j < 66 then baseW65 else (if j < 67 then baseW66 else baseW67)) else (if j < 70 then (if j < 69 then baseW68 else baseW69) else (if j < 71 then baseW70 else baseW71)))) else (if j < 79 then (if j < 75 then (if j < 73 then baseW72 else (if j < 74 then baseW73 else baseW74)) else (if j < 77 then (if j < 76 then baseW75 else baseW76) else (if j < 78 then baseW77 else baseW78))) else (if j < 83 then (if j < 81 then (if j < 80 then baseW79 else baseW80) else (if j < 82 then baseW81 else baseW82)) else (if j < 85 then (if j < 84 then baseW83 else baseW84) else (if j < 86 then baseW85 else baseW86))))) else (if j < 102 then (if j < 94 then (if j < 90 then (if j < 88 then baseW87 else (if j < 89 then baseW88 else baseW89)) else (if j < 92 then (if j < 91 then baseW90 else baseW91) else (if j < 93 then baseW92 else baseW93))) else (if j < 98 then (if j < 96 then (if j < 95 then baseW94 else baseW95) else (if j < 97 then baseW96 else baseW97)) else (if j < 100 then (if j < 99 then baseW98 else baseW99) else (if j < 101 then baseW100 else baseW101)))) else (if j < 109 then (if j < 105 then (if j < 103 then baseW102 else (if j < 104 then baseW103 else baseW104)) else (if j < 107 then (if j < 106 then baseW105 else baseW106) else (if j < 108 then baseW107 else baseW108))) else (if j < 113 then (if j < 111 then (if j < 110 then baseW109 else baseW110) else (if j < 112 then baseW111 else baseW112)) else (if j < 115 then (if j < 114 then baseW113 else baseW114) else (if j < 116 then baseW115 else baseW116))))))))[i%32]?.getD 0

private def baseOffsetW0 : Array ℕ := #[0xa000a000500050003000300000000,0x1800180015001500130013000e000e,0x28002800240024001f001f001b001b,0x35003500340034002f002f00290029,0x430043003f003f003e003e00380038,0x500050004b004b0048004800470047,0x5c005c005900590056005600520052,0x6a006a0065006500640064005f005f,0x77007700720072006e006e006c006c,0x8e008e0085008500810081007b007b,0xa200a2009a009a0096009600930093,0xb000b000ae00ae00ac00ac00a700a7,0xc000c000bb00bb00b900b900b500b5,0xce00ce00c900c900c800c800c500c5,0xdf00df00d800d800d400d400d000d0,0xf000f000ea00ea00e400e400e300e3,0xfa00fa00f500f500f300f300f300f3,0x1090109010801080104010400ff00ff,0x114011401100110010e010e010b010b,0x127012701210121011d011d01170117,0x13b013b0136013601340134012b012b,0x14e014e014a014a01440144013f013f,0x15c015c015701570153015301500150,0x16b016b016701670163016301600160,0x17a017a0175017501730173016e016e,0x187018701810181017e017e017c017c,0x1920192018f018f018b018b018a018a,0x1a701a701a501a5019f019f01990199,0x1b601b601b401b401b101b101a901a9,0x1c601c601c401c401be01be01ba01ba,0x1d201d201d001d001cf01cf01cb01cb,0x1db01db01d901d901d701d701d401d4]

private def baseOffsetW1 : Array ℕ := #[0x1eb01eb01e701e701e501e501e001e0,0x1f501f501f101f101ef01ef01ed01ed,0x201020101fe01fe01fb01fb01f801f8,0x20d020d020a020a0207020702030203,0x21c021c0217021702140214020f020f,0x22a022a0225022502240224021f021f,0x23c023c0238023802310231022d022d,0x24b024b0247024702430243023e023e,0x25a025a025902590257025702500250,0x26d026d026902690263026302600260,0x27902790278027802730273026f026f,0x28a028a0286028602810281027c027c,0x29602960293029302930293028c028c,0x2a702a702a402a4029e029e02990299,0x2b502b502b202b202af02af02ac02ac,0x2bd02bd02bb02bb02b802b802b702b7,0x2cc02cc02ca02ca02c502c502be02be,0x2d402d402d002d002cf02cf02ce02ce,0x2e402e402e102e102dd02dd02d802d8,0x2f002f002ed02ed02e802e802e502e5,0x2fd02fd02fa02fa02f502f502f102f1,0x30d030d030603060303030303020302,0x3180318031603160314031403110311,0x326032603210321031e031e031c031c,0x32f032f032d032d032c032c03280328,0x33e033e033c033c033a033a03340334,0x3510351034b034b0347034703430343,0x3620362035e035e0359035903540354,0x3720372036b036b0368036803660366,0x37f037f037d037d0379037903740374,0x38e038e038603860383038303800380,0x39f039f039a039a0396039603910391]

private def baseOffsetW2 : Array ℕ := #[0x3af03af03af03af03a803a803a303a3,0x3c003c003bc03bc03b503b503b103b1,0x3cf03cf03ca03ca03c603c603c203c2,0x3d803d803d603d603d303d303d103d1,0x3e903e903e703e703e003e003dc03dc,0x3f603f603f103f103f003f003eb03eb,0x40404040400040003fe03fe03fa03fa,0x4110411040e040e040b040b04060406,0x41c041c041804180416041604140414,0x426042604210421041e041e041d041d,0x432043204300430042d042d04290429,0x4400440043d043d043a043a04370437,0x44f044f044b044b0449044904470447,0x4640464045f045f045c045c04590459,0x4700470046d046d0469046904680468,0x4780478047504750473047304730473,0x48a048a048504850482048204800480,0x49704970494049404930493048e048e,0x4a804a804a704a704a204a2049c049c,0x4ba04ba04b604b604b304b304ad04ad,0x4c804c804c604c604c404c404be04be,0x4d804d804d504d504d104d104ca04ca,0x4ea04ea04e604e604e204e204db04db,0x4fc04fc04f704f704f304f304f004f0,0x5090509050705070505050505010501,0x51e051e051805180514051405100510,0x5290529052505250522052205200520,0x53b053b0536053605300530052b052b,0x547054705430543053e053e053c053c,0x555055505530553054c054c054a054a,0x55d055d055a055a0558055805560556,0x56e056e056905690564056405630563]

private def baseOffsetW3 : Array ℕ := #[0x57d057d057805780573057305700570,0x5880588058605860584058405800580,0x59505950593059305920592058e058e,0x5a305a3059d059d0598059805970597,0x5af05af05ac05ac05aa05aa05a705a7,0x5ba05ba05b505b505b305b305b005b0,0x5c605c605c205c205bf05bf05bd05bd,0x5d405d405d005d005cd05cd05ca05ca,0x5e405e405e005e005dc05dc05da05da,0x5ee05ee05ee05ee05ea05ea05e705e7,0x5fa05fa05f805f805f505f505f205f2,0x60306030600060005fe05fe05fc05fc,0x60e060e060806080607060706040604,0x6190619061706170615061506120612,0x62d062d0628062806240624061e061e,0x6390639063606360634063406310631,0x64a064a0647064706420642063c063c,0x656065606530653064d064d064d064d,0x66b066b066606660660066006580658,0x67906790675067506730673066f066f,0x68806880685068506800680067c067c,0x69a069a069606960693069306900690,0x6aa06aa06a506a506a206a2069e069e,0x6b806b806b506b506ae06ae06ad06ad,0x6c406c406c306c306c006c006bc06bc,0x6d906d906d406d406d106d106cc06cc,0x6e906e906e606e606e106e106dd06dd,0x6f606f606f406f406f006f006eb06eb,0x7020702070207020700070006fb06fb,0x7140714070e070e070a070a07040704,0x725072507200720071c071c07190719,0x738073807350735072f072f072a072a]

private def baseOffsetW4 : Array ℕ := #[0x74507450742074207400740073c073c,0x75a075a07540754074f074f074d074d,0x76d076d076a076a0764076407600760,0x77f077f077a077a07740774076f076f,0x78c078c078b078b0785078507830783,0x79e079e079a079a0797079707920792,0x7b007b007ac07ac07a607a607a107a1,0x7be07be07bc07bc07b607b607b307b3,0x7cd07cd07c907c907c207c207c107c1,0x7d607d607d207d207d207d207d007d0,0x7e807e807e507e507df07df07d807d8,0x7f907f907f207f207ee07ee07ea07ea,0x80608060802080207fe07fe07fa07fa,0x8110811080f080f080b080b08090809,0x821082108200820081b081b08130813,0x8350835083008300829082908270827,0x8430843083e083e083b083b083a083a,0x84c084c084908490847084708450845,0x85c085c0858085808520852084f084f,0x86708670864086408600860085f085f,0x876087608720872086f086f086b086b,0x8800880087c087c087b087b08780878,0x88d088d088708870884088408820882,0x89908990896089608920892088f088f,0x8ae08ae08aa08aa08a408a4089f089f,0x8bf08bf08bc08bc08b708b708b308b3,0x8cd08cd08c708c708c608c608c208c2,0x8df08df08da08da08d708d708d308d3,0x8eb08eb08e808e808e408e408e308e3,0x8fb08fb08f508f508f008f008ee08ee,0x9060906090409040900090008ff08ff,0x91409140912091209110911090d090d]

private def baseOffsetW5 : Array ℕ := #[0x9200920091e091e091b091b09170917,0x9350935093009300928092809240924,0x9410941093d093d0939093909350935,0x94c094c094809480943094309430943,0x95b095b095809580956095609510951,0x96e096e096909690965096509600960,0x9800980097c097c0978097809730973,0x98d098d098b098b0985098509830983,0x9a009a0099c099c0998099809930993,0x9b209b209ae09ae09aa09aa09a509a5,0x9c009c009bd09bd09bb09bb09b609b6,0x9c909c909c809c809c609c609c309c3,0x9e609e609dd09dd09d609d609d009d0,0x9f509f509f209f209ef09ef09ea09ea,0xa000a0009fc09fc09fc09fc09f709f7,0xa0e0a0e0a0d0a0d0a090a090a050a05,0xa1e0a1e0a180a180a150a150a140a14,0xa280a280a250a250a200a200a1e0a1e,0xa320a320a300a300a2d0a2d0a2a0a2a,0xa3a0a3a0a380a380a350a350a330a33,0xa510a510a4b0a4b0a420a420a3f0a3f,0xa5e0a5e0a5c0a5c0a580a580a550a55,0xa6d0a6d0a6b0a6b0a660a660a610a61,0xa7a0a7a0a750a750a740a740a710a71,0xa870a870a840a840a800a800a7e0a7e,0xa950a950a920a920a8b0a8b0a880a88,0xa9d0a9d0a990a990a970a970a960a96,0xaad0aad0aa90aa90aa60aa60aa00aa0,0xabc0abc0ab80ab80ab50ab50ab10ab1,0xac70ac70ac30ac30ac10ac10abd0abd,0xad60ad60ad40ad40ad10ad10ace0ace,0xae30ae30ae10ae10adc0adc0ad70ad7]

private def baseOffsetW6 : Array ℕ := #[0xaf20af20aee0aee0aea0aea0ae50ae5,0xafd0afd0afa0afa0af80af80af60af6,0xb040b040b030b030aff0aff0afe0afe,0xb130b130b0f0b0f0b0e0b0e0b0b0b0b,0xb210b210b1f0b1f0b1c0b1c0b180b18,0xb2d0b2d0b2b0b2b0b270b270b250b25,0xb400b400b3d0b3d0b370b370b310b31,0xb4d0b4d0b480b480b470b470b440b44,0xb5e0b5e0b5a0b5a0b560b560b510b51,0xb720b720b6c0b6c0b680b680b630b63,0xb840b840b7f0b7f0b7e0b7e0b7a0b7a,0xb970b970b950b950b8f0b8f0b8c0b8c,0xba50ba50ba20ba20b9d0b9d0b990b99,0xbb80bb80bb30bb30bb00bb00baa0baa,0xbc60bc60bc20bc20bc00bc00bbd0bbd,0xbd60bd60bd10bd10bcd0bcd0bca0bca,0xbe80be80be50be50bdf0bdf0bdb0bdb,0xc000c000bf70bf70bf20bf20beb0beb,0xc0d0c0d0c0b0c0b0c070c070c040c04,0xc1c0c1c0c170c170c140c140c100c10,0xc270c270c250c250c210c210c210c21,0xc350c350c330c330c2e0c2e0c2a0c2a,0xc410c410c3f0c3f0c3c0c3c0c380c38,0xc4b0c4b0c490c490c460c460c430c43,0xc590c590c550c550c530c530c4f0c4f,0xc670c670c640c640c610c610c5d0c5d,0xc7a0c7a0c760c760c720c720c6c0c6c,0xc8b0c8b0c860c860c810c810c7e0c7e,0xc930c930c920c920c910c910c8e0c8e,0xc9d0c9d0c9c0c9c0c970c970c940c94,0xcad0cad0caa0caa0ca80ca80ca10ca1,0xcbc0cbc0cb60cb60cb20cb20caf0caf]

private def baseOffsetW7 : Array ℕ := #[0xcc60cc60cc20cc20cc00cc00cbe0cbe,0xcd30cd30cd10cd10ccf0ccf0ccb0ccb,0xcdf0cdf0cdb0cdb0cd90cd90cd60cd6,0xcef0cef0ceb0ceb0ce80ce80ce40ce4,0xcfe0cfe0cfa0cfa0cf40cf40cf20cf2,0xd0d0d0d0d0b0d0b0d050d050d020d02,0xd160d160d110d110d110d110d100d10,0xd270d270d240d240d200d200d1b0d1b,0xd320d320d300d300d2d0d2d0d2b0d2b,0xd460d460d3f0d3f0d3c0d3c0d360d36,0xd550d550d4f0d4f0d4d0d4d0d4b0d4b,0xd640d640d610d610d5d0d5d0d5a0d5a,0xd700d700d6d0d6d0d690d690d660d66,0xd7f0d7f0d7d0d7d0d790d790d740d74,0xd900d900d8d0d8d0d880d880d830d83,0xda30da30da00da00d9c0d9c0d940d94,0xdb50db50db10db10daa0daa0da80da8,0xdc50dc50dc30dc30dbf0dbf0dbb0dbb,0xdd50dd50dcf0dcf0dcc0dcc0dc80dc8,0xde40de40dde0dde0ddc0ddc0dda0dda,0xdee0dee0deb0deb0de60de60de60de6,0xdf90df90df40df40df10df10df00df0,0xe070e070e020e020dff0dff0dfd0dfd,0xe170e170e110e110e0e0e0e0e0b0e0b,0xe220e220e210e210e1d0e1d0e190e19,0xe2b0e2b0e290e290e280e280e230e23,0xe3c0e3c0e370e370e330e330e300e30,0xe500e500e4b0e4b0e480e480e400e40,0xe600e600e5f0e5f0e5a0e5a0e550e55,0xe730e730e6d0e6d0e680e680e640e64,0xe840e840e810e810e7a0e7a0e780e78,0xe950e950e920e920e8e0e8e0e890e89]

private def baseOffsetW8 : Array ℕ := #[0xe99]

private def baseOffsetAt (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 4 then (if j < 2 then (if j < 1 then baseOffsetW0 else baseOffsetW1) else (if j < 3 then baseOffsetW2 else baseOffsetW3)) else (if j < 6 then (if j < 5 then baseOffsetW4 else baseOffsetW5) else (if j < 7 then baseOffsetW6 else (if j < 8 then baseOffsetW7 else baseOffsetW8)))))[i%32]?.getD 0

private def baseOffset (i : ℕ) := (baseOffsetAt (i/8) >>> (16*(i%8)))%65536

private def baseScan (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 3737
  | k+1, i => if baseAt i/1073741824=b then i else baseScan b k (i+1)

private def baseIx (b : ℕ) :=
  let k := b%2048
  baseScan b (baseOffset (k+1)-baseOffset k) (baseOffset k)

private def baseK := hit baseAt baseIx 3737

private def baseOK (i : ℕ) := packedCheck .half 6 PrimeScan.empty (baseAt i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC0 : RowSpan baseOK 0 16 :=
  rowBlock_sound _ 16 0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC16 : RowSpan baseOK 16 32 :=
  rowBlock_sound _ 16 16 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC32 : RowSpan baseOK 32 48 :=
  rowBlock_sound _ 16 32 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC48 : RowSpan baseOK 48 64 :=
  rowBlock_sound _ 16 48 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC64 : RowSpan baseOK 64 80 :=
  rowBlock_sound _ 16 64 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC80 : RowSpan baseOK 80 96 :=
  rowBlock_sound _ 16 80 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC96 : RowSpan baseOK 96 112 :=
  rowBlock_sound _ 16 96 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC112 : RowSpan baseOK 112 128 :=
  rowBlock_sound _ 16 112 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC128 : RowSpan baseOK 128 144 :=
  rowBlock_sound _ 16 128 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC144 : RowSpan baseOK 144 160 :=
  rowBlock_sound _ 16 144 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC160 : RowSpan baseOK 160 176 :=
  rowBlock_sound _ 16 160 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC176 : RowSpan baseOK 176 192 :=
  rowBlock_sound _ 16 176 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC192 : RowSpan baseOK 192 208 :=
  rowBlock_sound _ 16 192 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC208 : RowSpan baseOK 208 224 :=
  rowBlock_sound _ 16 208 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC224 : RowSpan baseOK 224 240 :=
  rowBlock_sound _ 16 224 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC240 : RowSpan baseOK 240 256 :=
  rowBlock_sound _ 16 240 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC256 : RowSpan baseOK 256 272 :=
  rowBlock_sound _ 16 256 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC272 : RowSpan baseOK 272 288 :=
  rowBlock_sound _ 16 272 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC288 : RowSpan baseOK 288 304 :=
  rowBlock_sound _ 16 288 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC304 : RowSpan baseOK 304 320 :=
  rowBlock_sound _ 16 304 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC320 : RowSpan baseOK 320 336 :=
  rowBlock_sound _ 16 320 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC336 : RowSpan baseOK 336 352 :=
  rowBlock_sound _ 16 336 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC352 : RowSpan baseOK 352 368 :=
  rowBlock_sound _ 16 352 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC368 : RowSpan baseOK 368 384 :=
  rowBlock_sound _ 16 368 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC384 : RowSpan baseOK 384 400 :=
  rowBlock_sound _ 16 384 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC400 : RowSpan baseOK 400 416 :=
  rowBlock_sound _ 16 400 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC416 : RowSpan baseOK 416 432 :=
  rowBlock_sound _ 16 416 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC432 : RowSpan baseOK 432 448 :=
  rowBlock_sound _ 16 432 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC448 : RowSpan baseOK 448 464 :=
  rowBlock_sound _ 16 448 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC464 : RowSpan baseOK 464 480 :=
  rowBlock_sound _ 16 464 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC480 : RowSpan baseOK 480 496 :=
  rowBlock_sound _ 16 480 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC496 : RowSpan baseOK 496 512 :=
  rowBlock_sound _ 16 496 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC512 : RowSpan baseOK 512 528 :=
  rowBlock_sound _ 16 512 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC528 : RowSpan baseOK 528 544 :=
  rowBlock_sound _ 16 528 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC544 : RowSpan baseOK 544 560 :=
  rowBlock_sound _ 16 544 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC560 : RowSpan baseOK 560 576 :=
  rowBlock_sound _ 16 560 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC576 : RowSpan baseOK 576 592 :=
  rowBlock_sound _ 16 576 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC592 : RowSpan baseOK 592 608 :=
  rowBlock_sound _ 16 592 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC608 : RowSpan baseOK 608 624 :=
  rowBlock_sound _ 16 608 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC624 : RowSpan baseOK 624 640 :=
  rowBlock_sound _ 16 624 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC640 : RowSpan baseOK 640 656 :=
  rowBlock_sound _ 16 640 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC656 : RowSpan baseOK 656 672 :=
  rowBlock_sound _ 16 656 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC672 : RowSpan baseOK 672 688 :=
  rowBlock_sound _ 16 672 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC688 : RowSpan baseOK 688 704 :=
  rowBlock_sound _ 16 688 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC704 : RowSpan baseOK 704 720 :=
  rowBlock_sound _ 16 704 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC720 : RowSpan baseOK 720 736 :=
  rowBlock_sound _ 16 720 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC736 : RowSpan baseOK 736 752 :=
  rowBlock_sound _ 16 736 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC752 : RowSpan baseOK 752 768 :=
  rowBlock_sound _ 16 752 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC768 : RowSpan baseOK 768 784 :=
  rowBlock_sound _ 16 768 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC784 : RowSpan baseOK 784 800 :=
  rowBlock_sound _ 16 784 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC800 : RowSpan baseOK 800 816 :=
  rowBlock_sound _ 16 800 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC816 : RowSpan baseOK 816 832 :=
  rowBlock_sound _ 16 816 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC832 : RowSpan baseOK 832 848 :=
  rowBlock_sound _ 16 832 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC848 : RowSpan baseOK 848 864 :=
  rowBlock_sound _ 16 848 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC864 : RowSpan baseOK 864 880 :=
  rowBlock_sound _ 16 864 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC880 : RowSpan baseOK 880 896 :=
  rowBlock_sound _ 16 880 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC896 : RowSpan baseOK 896 912 :=
  rowBlock_sound _ 16 896 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC912 : RowSpan baseOK 912 928 :=
  rowBlock_sound _ 16 912 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC928 : RowSpan baseOK 928 944 :=
  rowBlock_sound _ 16 928 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC944 : RowSpan baseOK 944 960 :=
  rowBlock_sound _ 16 944 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC960 : RowSpan baseOK 960 976 :=
  rowBlock_sound _ 16 960 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC976 : RowSpan baseOK 976 992 :=
  rowBlock_sound _ 16 976 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC992 : RowSpan baseOK 992 1008 :=
  rowBlock_sound _ 16 992 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1008 : RowSpan baseOK 1008 1024 :=
  rowBlock_sound _ 16 1008 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1024 : RowSpan baseOK 1024 1040 :=
  rowBlock_sound _ 16 1024 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1040 : RowSpan baseOK 1040 1056 :=
  rowBlock_sound _ 16 1040 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1056 : RowSpan baseOK 1056 1072 :=
  rowBlock_sound _ 16 1056 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1072 : RowSpan baseOK 1072 1088 :=
  rowBlock_sound _ 16 1072 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1088 : RowSpan baseOK 1088 1104 :=
  rowBlock_sound _ 16 1088 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1104 : RowSpan baseOK 1104 1120 :=
  rowBlock_sound _ 16 1104 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1120 : RowSpan baseOK 1120 1136 :=
  rowBlock_sound _ 16 1120 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1136 : RowSpan baseOK 1136 1152 :=
  rowBlock_sound _ 16 1136 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1152 : RowSpan baseOK 1152 1168 :=
  rowBlock_sound _ 16 1152 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1168 : RowSpan baseOK 1168 1184 :=
  rowBlock_sound _ 16 1168 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1184 : RowSpan baseOK 1184 1200 :=
  rowBlock_sound _ 16 1184 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1200 : RowSpan baseOK 1200 1216 :=
  rowBlock_sound _ 16 1200 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1216 : RowSpan baseOK 1216 1232 :=
  rowBlock_sound _ 16 1216 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1232 : RowSpan baseOK 1232 1248 :=
  rowBlock_sound _ 16 1232 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1248 : RowSpan baseOK 1248 1264 :=
  rowBlock_sound _ 16 1248 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1264 : RowSpan baseOK 1264 1280 :=
  rowBlock_sound _ 16 1264 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1280 : RowSpan baseOK 1280 1296 :=
  rowBlock_sound _ 16 1280 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1296 : RowSpan baseOK 1296 1312 :=
  rowBlock_sound _ 16 1296 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1312 : RowSpan baseOK 1312 1328 :=
  rowBlock_sound _ 16 1312 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1328 : RowSpan baseOK 1328 1344 :=
  rowBlock_sound _ 16 1328 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1344 : RowSpan baseOK 1344 1360 :=
  rowBlock_sound _ 16 1344 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1360 : RowSpan baseOK 1360 1376 :=
  rowBlock_sound _ 16 1360 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1376 : RowSpan baseOK 1376 1392 :=
  rowBlock_sound _ 16 1376 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1392 : RowSpan baseOK 1392 1408 :=
  rowBlock_sound _ 16 1392 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1408 : RowSpan baseOK 1408 1424 :=
  rowBlock_sound _ 16 1408 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1424 : RowSpan baseOK 1424 1440 :=
  rowBlock_sound _ 16 1424 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1440 : RowSpan baseOK 1440 1456 :=
  rowBlock_sound _ 16 1440 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1456 : RowSpan baseOK 1456 1472 :=
  rowBlock_sound _ 16 1456 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1472 : RowSpan baseOK 1472 1488 :=
  rowBlock_sound _ 16 1472 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1488 : RowSpan baseOK 1488 1504 :=
  rowBlock_sound _ 16 1488 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1504 : RowSpan baseOK 1504 1520 :=
  rowBlock_sound _ 16 1504 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1520 : RowSpan baseOK 1520 1536 :=
  rowBlock_sound _ 16 1520 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1536 : RowSpan baseOK 1536 1552 :=
  rowBlock_sound _ 16 1536 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1552 : RowSpan baseOK 1552 1568 :=
  rowBlock_sound _ 16 1552 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1568 : RowSpan baseOK 1568 1584 :=
  rowBlock_sound _ 16 1568 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1584 : RowSpan baseOK 1584 1600 :=
  rowBlock_sound _ 16 1584 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1600 : RowSpan baseOK 1600 1616 :=
  rowBlock_sound _ 16 1600 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1616 : RowSpan baseOK 1616 1632 :=
  rowBlock_sound _ 16 1616 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1632 : RowSpan baseOK 1632 1648 :=
  rowBlock_sound _ 16 1632 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1648 : RowSpan baseOK 1648 1664 :=
  rowBlock_sound _ 16 1648 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1664 : RowSpan baseOK 1664 1680 :=
  rowBlock_sound _ 16 1664 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1680 : RowSpan baseOK 1680 1696 :=
  rowBlock_sound _ 16 1680 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1696 : RowSpan baseOK 1696 1712 :=
  rowBlock_sound _ 16 1696 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1712 : RowSpan baseOK 1712 1728 :=
  rowBlock_sound _ 16 1712 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1728 : RowSpan baseOK 1728 1744 :=
  rowBlock_sound _ 16 1728 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1744 : RowSpan baseOK 1744 1760 :=
  rowBlock_sound _ 16 1744 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1760 : RowSpan baseOK 1760 1776 :=
  rowBlock_sound _ 16 1760 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1776 : RowSpan baseOK 1776 1792 :=
  rowBlock_sound _ 16 1776 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1792 : RowSpan baseOK 1792 1808 :=
  rowBlock_sound _ 16 1792 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1808 : RowSpan baseOK 1808 1824 :=
  rowBlock_sound _ 16 1808 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1824 : RowSpan baseOK 1824 1840 :=
  rowBlock_sound _ 16 1824 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1840 : RowSpan baseOK 1840 1856 :=
  rowBlock_sound _ 16 1840 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1856 : RowSpan baseOK 1856 1872 :=
  rowBlock_sound _ 16 1856 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1872 : RowSpan baseOK 1872 1888 :=
  rowBlock_sound _ 16 1872 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1888 : RowSpan baseOK 1888 1904 :=
  rowBlock_sound _ 16 1888 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1904 : RowSpan baseOK 1904 1920 :=
  rowBlock_sound _ 16 1904 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1920 : RowSpan baseOK 1920 1936 :=
  rowBlock_sound _ 16 1920 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1936 : RowSpan baseOK 1936 1952 :=
  rowBlock_sound _ 16 1936 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1952 : RowSpan baseOK 1952 1968 :=
  rowBlock_sound _ 16 1952 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1968 : RowSpan baseOK 1968 1984 :=
  rowBlock_sound _ 16 1968 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1984 : RowSpan baseOK 1984 2000 :=
  rowBlock_sound _ 16 1984 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2000 : RowSpan baseOK 2000 2016 :=
  rowBlock_sound _ 16 2000 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2016 : RowSpan baseOK 2016 2032 :=
  rowBlock_sound _ 16 2016 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2032 : RowSpan baseOK 2032 2048 :=
  rowBlock_sound _ 16 2032 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2048 : RowSpan baseOK 2048 2064 :=
  rowBlock_sound _ 16 2048 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2064 : RowSpan baseOK 2064 2080 :=
  rowBlock_sound _ 16 2064 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2080 : RowSpan baseOK 2080 2096 :=
  rowBlock_sound _ 16 2080 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2096 : RowSpan baseOK 2096 2112 :=
  rowBlock_sound _ 16 2096 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2112 : RowSpan baseOK 2112 2128 :=
  rowBlock_sound _ 16 2112 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2128 : RowSpan baseOK 2128 2144 :=
  rowBlock_sound _ 16 2128 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2144 : RowSpan baseOK 2144 2160 :=
  rowBlock_sound _ 16 2144 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2160 : RowSpan baseOK 2160 2176 :=
  rowBlock_sound _ 16 2160 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2176 : RowSpan baseOK 2176 2192 :=
  rowBlock_sound _ 16 2176 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2192 : RowSpan baseOK 2192 2208 :=
  rowBlock_sound _ 16 2192 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2208 : RowSpan baseOK 2208 2224 :=
  rowBlock_sound _ 16 2208 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2224 : RowSpan baseOK 2224 2240 :=
  rowBlock_sound _ 16 2224 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2240 : RowSpan baseOK 2240 2256 :=
  rowBlock_sound _ 16 2240 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2256 : RowSpan baseOK 2256 2272 :=
  rowBlock_sound _ 16 2256 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2272 : RowSpan baseOK 2272 2288 :=
  rowBlock_sound _ 16 2272 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2288 : RowSpan baseOK 2288 2304 :=
  rowBlock_sound _ 16 2288 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2304 : RowSpan baseOK 2304 2320 :=
  rowBlock_sound _ 16 2304 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2320 : RowSpan baseOK 2320 2336 :=
  rowBlock_sound _ 16 2320 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2336 : RowSpan baseOK 2336 2352 :=
  rowBlock_sound _ 16 2336 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2352 : RowSpan baseOK 2352 2368 :=
  rowBlock_sound _ 16 2352 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2368 : RowSpan baseOK 2368 2384 :=
  rowBlock_sound _ 16 2368 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2384 : RowSpan baseOK 2384 2400 :=
  rowBlock_sound _ 16 2384 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2400 : RowSpan baseOK 2400 2416 :=
  rowBlock_sound _ 16 2400 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2416 : RowSpan baseOK 2416 2432 :=
  rowBlock_sound _ 16 2416 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2432 : RowSpan baseOK 2432 2448 :=
  rowBlock_sound _ 16 2432 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2448 : RowSpan baseOK 2448 2464 :=
  rowBlock_sound _ 16 2448 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2464 : RowSpan baseOK 2464 2480 :=
  rowBlock_sound _ 16 2464 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2480 : RowSpan baseOK 2480 2496 :=
  rowBlock_sound _ 16 2480 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2496 : RowSpan baseOK 2496 2512 :=
  rowBlock_sound _ 16 2496 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2512 : RowSpan baseOK 2512 2528 :=
  rowBlock_sound _ 16 2512 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2528 : RowSpan baseOK 2528 2544 :=
  rowBlock_sound _ 16 2528 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2544 : RowSpan baseOK 2544 2560 :=
  rowBlock_sound _ 16 2544 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2560 : RowSpan baseOK 2560 2576 :=
  rowBlock_sound _ 16 2560 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2576 : RowSpan baseOK 2576 2592 :=
  rowBlock_sound _ 16 2576 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2592 : RowSpan baseOK 2592 2608 :=
  rowBlock_sound _ 16 2592 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2608 : RowSpan baseOK 2608 2624 :=
  rowBlock_sound _ 16 2608 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2624 : RowSpan baseOK 2624 2640 :=
  rowBlock_sound _ 16 2624 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2640 : RowSpan baseOK 2640 2656 :=
  rowBlock_sound _ 16 2640 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2656 : RowSpan baseOK 2656 2672 :=
  rowBlock_sound _ 16 2656 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2672 : RowSpan baseOK 2672 2688 :=
  rowBlock_sound _ 16 2672 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2688 : RowSpan baseOK 2688 2704 :=
  rowBlock_sound _ 16 2688 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2704 : RowSpan baseOK 2704 2720 :=
  rowBlock_sound _ 16 2704 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2720 : RowSpan baseOK 2720 2736 :=
  rowBlock_sound _ 16 2720 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2736 : RowSpan baseOK 2736 2752 :=
  rowBlock_sound _ 16 2736 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2752 : RowSpan baseOK 2752 2768 :=
  rowBlock_sound _ 16 2752 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2768 : RowSpan baseOK 2768 2784 :=
  rowBlock_sound _ 16 2768 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2784 : RowSpan baseOK 2784 2800 :=
  rowBlock_sound _ 16 2784 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2800 : RowSpan baseOK 2800 2816 :=
  rowBlock_sound _ 16 2800 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2816 : RowSpan baseOK 2816 2832 :=
  rowBlock_sound _ 16 2816 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2832 : RowSpan baseOK 2832 2848 :=
  rowBlock_sound _ 16 2832 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2848 : RowSpan baseOK 2848 2864 :=
  rowBlock_sound _ 16 2848 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2864 : RowSpan baseOK 2864 2880 :=
  rowBlock_sound _ 16 2864 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2880 : RowSpan baseOK 2880 2896 :=
  rowBlock_sound _ 16 2880 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2896 : RowSpan baseOK 2896 2912 :=
  rowBlock_sound _ 16 2896 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2912 : RowSpan baseOK 2912 2928 :=
  rowBlock_sound _ 16 2912 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2928 : RowSpan baseOK 2928 2944 :=
  rowBlock_sound _ 16 2928 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2944 : RowSpan baseOK 2944 2960 :=
  rowBlock_sound _ 16 2944 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2960 : RowSpan baseOK 2960 2976 :=
  rowBlock_sound _ 16 2960 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2976 : RowSpan baseOK 2976 2992 :=
  rowBlock_sound _ 16 2976 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC2992 : RowSpan baseOK 2992 3008 :=
  rowBlock_sound _ 16 2992 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3008 : RowSpan baseOK 3008 3024 :=
  rowBlock_sound _ 16 3008 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3024 : RowSpan baseOK 3024 3040 :=
  rowBlock_sound _ 16 3024 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3040 : RowSpan baseOK 3040 3056 :=
  rowBlock_sound _ 16 3040 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3056 : RowSpan baseOK 3056 3072 :=
  rowBlock_sound _ 16 3056 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3072 : RowSpan baseOK 3072 3088 :=
  rowBlock_sound _ 16 3072 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3088 : RowSpan baseOK 3088 3104 :=
  rowBlock_sound _ 16 3088 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3104 : RowSpan baseOK 3104 3120 :=
  rowBlock_sound _ 16 3104 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3120 : RowSpan baseOK 3120 3136 :=
  rowBlock_sound _ 16 3120 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3136 : RowSpan baseOK 3136 3152 :=
  rowBlock_sound _ 16 3136 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3152 : RowSpan baseOK 3152 3168 :=
  rowBlock_sound _ 16 3152 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3168 : RowSpan baseOK 3168 3184 :=
  rowBlock_sound _ 16 3168 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3184 : RowSpan baseOK 3184 3200 :=
  rowBlock_sound _ 16 3184 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3200 : RowSpan baseOK 3200 3216 :=
  rowBlock_sound _ 16 3200 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3216 : RowSpan baseOK 3216 3232 :=
  rowBlock_sound _ 16 3216 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3232 : RowSpan baseOK 3232 3248 :=
  rowBlock_sound _ 16 3232 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3248 : RowSpan baseOK 3248 3264 :=
  rowBlock_sound _ 16 3248 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3264 : RowSpan baseOK 3264 3280 :=
  rowBlock_sound _ 16 3264 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3280 : RowSpan baseOK 3280 3296 :=
  rowBlock_sound _ 16 3280 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3296 : RowSpan baseOK 3296 3312 :=
  rowBlock_sound _ 16 3296 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3312 : RowSpan baseOK 3312 3328 :=
  rowBlock_sound _ 16 3312 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3328 : RowSpan baseOK 3328 3344 :=
  rowBlock_sound _ 16 3328 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3344 : RowSpan baseOK 3344 3360 :=
  rowBlock_sound _ 16 3344 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3360 : RowSpan baseOK 3360 3376 :=
  rowBlock_sound _ 16 3360 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3376 : RowSpan baseOK 3376 3392 :=
  rowBlock_sound _ 16 3376 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3392 : RowSpan baseOK 3392 3408 :=
  rowBlock_sound _ 16 3392 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3408 : RowSpan baseOK 3408 3424 :=
  rowBlock_sound _ 16 3408 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3424 : RowSpan baseOK 3424 3440 :=
  rowBlock_sound _ 16 3424 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3440 : RowSpan baseOK 3440 3456 :=
  rowBlock_sound _ 16 3440 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3456 : RowSpan baseOK 3456 3472 :=
  rowBlock_sound _ 16 3456 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3472 : RowSpan baseOK 3472 3488 :=
  rowBlock_sound _ 16 3472 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3488 : RowSpan baseOK 3488 3504 :=
  rowBlock_sound _ 16 3488 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3504 : RowSpan baseOK 3504 3520 :=
  rowBlock_sound _ 16 3504 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3520 : RowSpan baseOK 3520 3536 :=
  rowBlock_sound _ 16 3520 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3536 : RowSpan baseOK 3536 3552 :=
  rowBlock_sound _ 16 3536 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3552 : RowSpan baseOK 3552 3568 :=
  rowBlock_sound _ 16 3552 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3568 : RowSpan baseOK 3568 3584 :=
  rowBlock_sound _ 16 3568 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3584 : RowSpan baseOK 3584 3600 :=
  rowBlock_sound _ 16 3584 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3600 : RowSpan baseOK 3600 3616 :=
  rowBlock_sound _ 16 3600 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3616 : RowSpan baseOK 3616 3632 :=
  rowBlock_sound _ 16 3616 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3632 : RowSpan baseOK 3632 3648 :=
  rowBlock_sound _ 16 3632 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3648 : RowSpan baseOK 3648 3664 :=
  rowBlock_sound _ 16 3648 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3664 : RowSpan baseOK 3664 3680 :=
  rowBlock_sound _ 16 3664 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3680 : RowSpan baseOK 3680 3696 :=
  rowBlock_sound _ 16 3680 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3696 : RowSpan baseOK 3696 3712 :=
  rowBlock_sound _ 16 3696 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3712 : RowSpan baseOK 3712 3728 :=
  rowBlock_sound _ 16 3712 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC3728 : RowSpan baseOK 3728 3737 :=
  rowBlock_sound _ 9 3728 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseAll : RowSpan baseOK 0 3737 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join baseC0 (RowSpan.join baseC16 baseC32)) (RowSpan.join (RowSpan.join baseC48 baseC64) (RowSpan.join baseC80 baseC96))) (RowSpan.join (RowSpan.join baseC112 (RowSpan.join baseC128 baseC144)) (RowSpan.join (RowSpan.join baseC160 baseC176) (RowSpan.join baseC192 baseC208)))) (RowSpan.join (RowSpan.join (RowSpan.join baseC224 (RowSpan.join baseC240 baseC256)) (RowSpan.join (RowSpan.join baseC272 baseC288) (RowSpan.join baseC304 baseC320))) (RowSpan.join (RowSpan.join (RowSpan.join baseC336 baseC352) (RowSpan.join baseC368 baseC384)) (RowSpan.join (RowSpan.join baseC400 baseC416) (RowSpan.join baseC432 baseC448))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join baseC464 (RowSpan.join baseC480 baseC496)) (RowSpan.join (RowSpan.join baseC512 baseC528) (RowSpan.join baseC544 baseC560))) (RowSpan.join (RowSpan.join baseC576 (RowSpan.join baseC592 baseC608)) (RowSpan.join (RowSpan.join baseC624 baseC640) (RowSpan.join baseC656 baseC672)))) (RowSpan.join (RowSpan.join (RowSpan.join baseC688 (RowSpan.join baseC704 baseC720)) (RowSpan.join (RowSpan.join baseC736 baseC752) (RowSpan.join baseC768 baseC784))) (RowSpan.join (RowSpan.join (RowSpan.join baseC800 baseC816) (RowSpan.join baseC832 baseC848)) (RowSpan.join (RowSpan.join baseC864 baseC880) (RowSpan.join baseC896 baseC912)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join baseC928 (RowSpan.join baseC944 baseC960)) (RowSpan.join (RowSpan.join baseC976 baseC992) (RowSpan.join baseC1008 baseC1024))) (RowSpan.join (RowSpan.join baseC1040 (RowSpan.join baseC1056 baseC1072)) (RowSpan.join (RowSpan.join baseC1088 baseC1104) (RowSpan.join baseC1120 baseC1136)))) (RowSpan.join (RowSpan.join (RowSpan.join baseC1152 (RowSpan.join baseC1168 baseC1184)) (RowSpan.join (RowSpan.join baseC1200 baseC1216) (RowSpan.join baseC1232 baseC1248))) (RowSpan.join (RowSpan.join (RowSpan.join baseC1264 baseC1280) (RowSpan.join baseC1296 baseC1312)) (RowSpan.join (RowSpan.join baseC1328 baseC1344) (RowSpan.join baseC1360 baseC1376))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join baseC1392 (RowSpan.join baseC1408 baseC1424)) (RowSpan.join (RowSpan.join baseC1440 baseC1456) (RowSpan.join baseC1472 baseC1488))) (RowSpan.join (RowSpan.join (RowSpan.join baseC1504 baseC1520) (RowSpan.join baseC1536 baseC1552)) (RowSpan.join (RowSpan.join baseC1568 baseC1584) (RowSpan.join baseC1600 baseC1616)))) (RowSpan.join (RowSpan.join (RowSpan.join baseC1632 (RowSpan.join baseC1648 baseC1664)) (RowSpan.join (RowSpan.join baseC1680 baseC1696) (RowSpan.join baseC1712 baseC1728))) (RowSpan.join (RowSpan.join (RowSpan.join baseC1744 baseC1760) (RowSpan.join baseC1776 baseC1792)) (RowSpan.join (RowSpan.join baseC1808 baseC1824) (RowSpan.join baseC1840 baseC1856))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join baseC1872 (RowSpan.join baseC1888 baseC1904)) (RowSpan.join (RowSpan.join baseC1920 baseC1936) (RowSpan.join baseC1952 baseC1968))) (RowSpan.join (RowSpan.join baseC1984 (RowSpan.join baseC2000 baseC2016)) (RowSpan.join (RowSpan.join baseC2032 baseC2048) (RowSpan.join baseC2064 baseC2080)))) (RowSpan.join (RowSpan.join (RowSpan.join baseC2096 (RowSpan.join baseC2112 baseC2128)) (RowSpan.join (RowSpan.join baseC2144 baseC2160) (RowSpan.join baseC2176 baseC2192))) (RowSpan.join (RowSpan.join (RowSpan.join baseC2208 baseC2224) (RowSpan.join baseC2240 baseC2256)) (RowSpan.join (RowSpan.join baseC2272 baseC2288) (RowSpan.join baseC2304 baseC2320))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join baseC2336 (RowSpan.join baseC2352 baseC2368)) (RowSpan.join (RowSpan.join baseC2384 baseC2400) (RowSpan.join baseC2416 baseC2432))) (RowSpan.join (RowSpan.join baseC2448 (RowSpan.join baseC2464 baseC2480)) (RowSpan.join (RowSpan.join baseC2496 baseC2512) (RowSpan.join baseC2528 baseC2544)))) (RowSpan.join (RowSpan.join (RowSpan.join baseC2560 (RowSpan.join baseC2576 baseC2592)) (RowSpan.join (RowSpan.join baseC2608 baseC2624) (RowSpan.join baseC2640 baseC2656))) (RowSpan.join (RowSpan.join (RowSpan.join baseC2672 baseC2688) (RowSpan.join baseC2704 baseC2720)) (RowSpan.join (RowSpan.join baseC2736 baseC2752) (RowSpan.join baseC2768 baseC2784)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join baseC2800 (RowSpan.join baseC2816 baseC2832)) (RowSpan.join (RowSpan.join baseC2848 baseC2864) (RowSpan.join baseC2880 baseC2896))) (RowSpan.join (RowSpan.join baseC2912 (RowSpan.join baseC2928 baseC2944)) (RowSpan.join (RowSpan.join baseC2960 baseC2976) (RowSpan.join baseC2992 baseC3008)))) (RowSpan.join (RowSpan.join (RowSpan.join baseC3024 (RowSpan.join baseC3040 baseC3056)) (RowSpan.join (RowSpan.join baseC3072 baseC3088) (RowSpan.join baseC3104 baseC3120))) (RowSpan.join (RowSpan.join (RowSpan.join baseC3136 baseC3152) (RowSpan.join baseC3168 baseC3184)) (RowSpan.join (RowSpan.join baseC3200 baseC3216) (RowSpan.join baseC3232 baseC3248))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join baseC3264 (RowSpan.join baseC3280 baseC3296)) (RowSpan.join (RowSpan.join baseC3312 baseC3328) (RowSpan.join baseC3344 baseC3360))) (RowSpan.join (RowSpan.join (RowSpan.join baseC3376 baseC3392) (RowSpan.join baseC3408 baseC3424)) (RowSpan.join (RowSpan.join baseC3440 baseC3456) (RowSpan.join baseC3472 baseC3488)))) (RowSpan.join (RowSpan.join (RowSpan.join baseC3504 (RowSpan.join baseC3520 baseC3536)) (RowSpan.join (RowSpan.join baseC3552 baseC3568) (RowSpan.join baseC3584 baseC3600))) (RowSpan.join (RowSpan.join (RowSpan.join baseC3616 baseC3632) (RowSpan.join baseC3648 baseC3664)) (RowSpan.join (RowSpan.join baseC3680 baseC3696) (RowSpan.join baseC3712 baseC3728))))))))

private theorem baseSound : ∀ d t l b, baseK d t l b = true → subtree .half 6 PrimeScan.empty d t l b = true := hit_sound _ _ baseAt baseIx 3737 baseAll

private def midW0 : Array ℕ := #[0x5a1040100088,0x39ec8400f0047,0x4534040100047,0x55510400c0047,0x490c0090109,0x5440c00f0088,0x2df08c00c0047,0x40bd0c00f0047,0x846a0c00c0048,0x514007020a,0x3319400c0088,0x3883940130047,0x467a9400a0047,0x61df140090048,0xcc381400c0089,0x44749c00f0047,0x4e5e1c00f0047,0x51c91c0100047,0x55e31c0160047,0x6a4009020a,0x51a400a0109,0x42d2400c0088,0x6c3a40100088,0xc09a400c0089,0x2cd9a400a0047,0x33582400c0047,0x3e9fa40150047,0x49e7240130047,0x1bbd2c01b0089,0x3deb2c0100047,0x41adac0160047,0x60c82c0150047]

private def midW1 : Array ℕ := #[0x6b92ac00f0047,0x3733400a0088,0x4d1340150088,0x9f1b400a0089,0x492d340100047,0x53c5b40100047,0x5233c0130088,0x8e5bc0090089,0x25f33c00a0047,0x47c9bc0180047,0x6d62bc00a0048,0x3684400f0088,0x504c400c0088,0x19f7440090047,0x4ad7c40070048,0x4f4c00f0109,0x6cdcc0070089,0xa774c00a010a,0x1d054c00a0047,0x1da5f5f4c0160027,0x62d400c0109,0x4255400a0088,0x364ad400c0047,0x4c825400f0047,0x50f3d401b0047,0x20a0301540130027,0x406dc00f0088,0x50d5c0160088,0x23215c00c0047,0x5b86dc0150047,0x3ee400c0109,0x458e40130088]

private def midW2 : Array ℕ := #[0x72fde40100047,0x207ec006010a,0x3a46c0100088,0x5b16c0150088,0x653ec00f0088,0x6b7ec0130088,0xa22ec0250088,0x17776c0070089,0x5298ec0130047,0x33f400a0109,0x44df40100088,0xe37740060089,0x2c4b7400f0047,0x51e4740150047,0x619d740130047,0x2f597c0100047,0x3cadfc00c0047,0x5756fc0130047,0x63fc7c0130047]

private def midAt (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 1 then midW0 else (if j < 2 then midW1 else midW2)))[i%32]?.getD 0

private def midOffsetW0 : Array ℕ := #[0xf000f000900090004000400000000,0x26002600210021001c001c00130013,0x3a003a00340034002f002f002b002b,0x4f004f0049004900410041003e003e,0x53]

private def midOffsetAt (i : ℕ) : ℕ :=
  (midOffsetW0)[i%32]?.getD 0

private def midOffset (i : ℕ) := (midOffsetAt (i/8) >>> (16*(i%8)))%65536

private def midScan (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 83
  | k+1, i => if midAt i/1073741824=b then i else midScan b k (i+1)

private def midIx (b : ℕ) :=
  let k := b%32
  midScan b (midOffset (k+1)-midOffset k) (midOffset k)

private def midK := hit midAt midIx 83

private def midOK (i : ℕ) := packedCheck .half 6 baseK (midAt i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem midC0 : RowSpan midOK 0 16 :=
  rowBlock_sound _ 16 0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem midC16 : RowSpan midOK 16 32 :=
  rowBlock_sound _ 16 16 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem midC32 : RowSpan midOK 32 48 :=
  rowBlock_sound _ 16 32 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem midC48 : RowSpan midOK 48 64 :=
  rowBlock_sound _ 16 48 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem midC64 : RowSpan midOK 64 80 :=
  rowBlock_sound _ 16 64 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem midC80 : RowSpan midOK 80 83 :=
  rowBlock_sound _ 3 80 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem midAll : RowSpan midOK 0 83 :=
  (RowSpan.join (RowSpan.join midC0 (RowSpan.join midC16 midC32)) (RowSpan.join midC48 (RowSpan.join midC64 midC80)))

private theorem midSound : ∀ d t l b, midK d t l b = true → subtree .half 6 PrimeScan.empty d t l b = true := hit_sound _ _ midAt midIx 83 (fun i lo hi => PrimeScan.expand _ _ _ baseK baseSound _ _ _ _ (midAll i lo hi))

private def midJoin (d t l b : ℕ) := midK d t l b || baseK d t l b

private theorem midJoin_sound (d t l b : ℕ) (h : midJoin d t l b = true) : subtree .half 6 PrimeScan.empty d t l b = true := by
  simp only [midJoin,Bool.or_eq_true] at h
  exact h.elim (midSound d t l b) (baseSound d t l b)

private def topW0 : Array ℕ := #[0x1ff540090088,0x2a36400a0088,0x5c1d40060089,0x2e7c0090109,0x23b7c00a0088,0x25c4c0090088,0x2b3cc00c0088,0x3b59c0090088]

private def topAt (i : ℕ) : ℕ :=
  (topW0)[i%32]?.getD 0

private def topOffsetW0 : Array ℕ := #[0x80003000300000000]

private def topOffsetAt (i : ℕ) : ℕ :=
  (topOffsetW0)[i%32]?.getD 0

private def topOffset (i : ℕ) := (topOffsetAt (i/8) >>> (16*(i%8)))%65536

private def topScan (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 8
  | k+1, i => if topAt i/1073741824=b then i else topScan b k (i+1)

private def topIx (b : ℕ) :=
  let k := b%4
  topScan b (topOffset (k+1)-topOffset k) (topOffset k)

private def topK := hit topAt topIx 8

private def topOK (i : ℕ) := packedCheck .half 6 midJoin (topAt i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem topC0 : RowSpan topOK 0 8 :=
  rowBlock_sound _ 8 0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem topAll : RowSpan topOK 0 8 :=
  topC0

private theorem topSound : ∀ d t l b, topK d t l b = true → subtree .half 6 PrimeScan.empty d t l b = true := hit_sound _ _ topAt topIx 8 (fun i lo hi => PrimeScan.expand _ _ _ midJoin midJoin_sound _ _ _ _ (topAll i lo hi))

private def topJoin (d t l b : ℕ) := topK d t l b || midJoin d t l b

private theorem topJoin_sound (d t l b : ℕ) (h : topJoin d t l b = true) : subtree .half 6 PrimeScan.empty d t l b = true := by
  simp only [topJoin,Bool.or_eq_true] at h
  exact h.elim (topSound d t l b) (midJoin_sound d t l b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem cert2 : checkedState 2 = true :=
  PrimeScan.expand _ _ _ topJoin topJoin_sound _ _ _ _ (by decide +kernel)

theorem group (e : ℕ) (mem : e ∈ exponents) (h : min e 3 = 2) : checkedState e = true := by
  simp [exponents] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num at h
  · norm_num at h
  · exact cert2
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h

end A340230.HalfSplit

theorem OMA.solution : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro p hp ho h good
  apply A340230.HalfSplit.four_prime_lower p hp ho _ good
  intro mem
  exact A340230.HalfSplit.group _ mem h
