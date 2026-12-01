import OMAReductions.R_oeis_a117339_R2_H2_R1_H1_R1_H3_R1

/-!
For unequal positive seeds of sum at least 64 with at least one odd seed,
assume that the sum is 7-smooth and that its reduced value divides the
second seed. A later pair has a 7-smooth sum at most half the original sum,
within four updates. Writing the initial sum as `p*t` with largest prime `p`,
the second seed is `c*t` for `1 ≤ c < p`. The arithmetic table handles the
cases `p=5,7`, while `p=3` leads to a diagonal pair in at most two steps.
-/

namespace OMA.A117339Aligned
open OMA.S_oeis_a117339

def factorsLE (n k : ℕ) : Prop := ∀ p ∈ n.primeFactorsList, p ≤ k

def largest (n : ℕ) : ℕ := n.primeFactorsList.getLastD 1

lemma largest_eq_last {n : ℕ} (h : n.primeFactorsList ≠ []) :
    largest n = n.primeFactorsList.getLast h := by
  simp [largest, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]

lemma largest_mem {n : ℕ} (h : 1 < n) : largest n ∈ n.primeFactorsList := by
  rw [largest_eq_last ((Nat.primeFactorsList_ne_nil _).mpr h)]
  exact List.getLast_mem _

lemma factorsLE_largest (n : ℕ) : factorsLE n (largest n) := by
  intro p hp
  rw [largest_eq_last (List.ne_nil_of_mem hp)]
  exact (Nat.primeFactorsList_sorted n).pairwise.rel_getLast hp

lemma factorsLE_mono {n k l : ℕ} (h : factorsLE n k) (hkl : k ≤ l) : factorsLE n l :=
  fun p hp => (h p hp).trans hkl

lemma factorsLE_of_dvd {m n k : ℕ} (hn : 0 < n) (hd : m ∣ n) (h : factorsLE n k) : factorsLE m k := by
  intro p hp
  exact h p ((Nat.mem_primeFactorsList_iff_dvd (by omega : n ≠ 0) (Nat.prime_of_mem_primeFactorsList hp)).mpr ((Nat.dvd_of_mem_primeFactorsList hp).trans hd))

lemma factorsLE_self {n : ℕ} (hn : 0 < n) : factorsLE n n :=
  fun _ hp => Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactorsList hp)

lemma factorsLE_mul {u v k : ℕ} (hu : 0 < u) (hv : 0 < v) (h₁ : factorsLE u k) (h₂ : factorsLE v k) : factorsLE (u * v) k := by
  intro p hp
  exact ((Nat.mem_primeFactorsList_mul (by omega : u ≠ 0) (by omega : v ≠ 0)).mp hp).elim (h₁ p) (h₂ p)

lemma reduce_prime_times {p t : ℕ} (hp : p.Prime) (ht : 1 < t) (hb : factorsLE t p) :
    reduceSum (p * t) = t := by
  have hp2 := hp.two_le
  have hbound := factorsLE_mul hp.pos (by omega) (factorsLE_self hp.pos) hb
  have hprod : 1 < p * t := by nlinarith
  have hmem : p ∈ (p * t).primeFactorsList := (Nat.mem_primeFactorsList_iff_dvd (by omega) hp).mpr (dvd_mul_right _ _)
  have hl : largest (p * t) = p := le_antisymm (hbound _ (largest_mem hprod)) (factorsLE_largest _ _ hmem)
  change (if (p * t).Prime then p * t else (p * t) / largest (p * t)) = t
  rw [if_neg (Nat.not_prime_mul (by omega) (by omega)), hl]
  exact Nat.mul_div_cancel_left _ hp.pos

def smoothB (n k : ℕ) : Bool := n.primeFactorsList.all (fun d => decide (d ≤ k))

lemma factorsLE_iff (n k : ℕ) : smoothB n k = true ↔ factorsLE n k := by
  simp [smoothB, factorsLE, List.all_eq_true]

/-- The finite coefficient test covers each possible largest factor of the
common scale. In its last alternative a large prime divides the whole sum,
leaving the common scale at the next update. -/
lemma coefficient_table (p f m : ℕ) : (p = 5 ∨ p = 7) →
    (f = 3 ∨ f = 5 ∨ f = 7) → f ≤ p →
    2 ≤ m → m ≤ p →
      (f < m ∧ m.Prime) ∨
      (smoothB m f = true ∧
        ((smoothB (f+m) 7 = true ∧ 2*(f+m) ≤ p*f) ∨
         ((f+m).Prime ∧ 7 ≤ f+m ∧ smoothB (m+1) 7 = true ∧
          2*(m+1) ≤ p*f))) := by
  rintro (rfl | rfl) (rfl | rfl | rfl) hf hm hmp <;>
    first | omega | (interval_cases m <;> decide +kernel)

lemma aligned_large {a b p t c : ℕ} (hS : a+b=p*t) (hb : b=c*t)
    (hp : p=5 ∨ p=7) (hc : 1 ≤ c) (hc' : c<p) (ht : 1<t) (htB : factorsLE t p)
    (htO : Odd t) (hbig : 64 ≤ a+b) :
    ∃ i : ℕ, i ≤ 4 ∧ factorsLE (term a b i + term a b (i+1)) 7 ∧ 2*(term a b i + term a b (i+1)) ≤ a+b := by
  have hP : Nat.Prime p := by rcases hp with h|h <;> rw [h] <;> decide
  have hp7 : p≤7 := by omega
  let f := largest t
  have hfmem : f ∈ t.primeFactorsList := largest_mem ht
  have hfP := Nat.prime_of_mem_primeFactorsList hfmem
  have hfB := htB _ hfmem
  have hfd := Nat.dvd_of_mem_primeFactorsList hfmem
  have hf2 : f ≠ 2 := fun he => (Nat.not_even_iff_odd.mpr htO) (even_iff_two_dvd.mpr (he ▸ hfd))
  have hfc : f=3 ∨ f=5 ∨ f=7 := by
    have hl := hfP.two_le
    have hu : f≤7 := by omega
    interval_cases f <;> norm_num at *
  obtain ⟨u, htu⟩ := hfd
  have hu : 1 < u := by
    by_contra! h
    have h1 : f*u ≤ 7 := calc f*u ≤ f*1 := Nat.mul_le_mul_left _ h
                              _ ≤ 7 := by omega
    have h2 : p*t ≤ 49 := calc p*t ≤ 7*7 := Nat.mul_le_mul hp7 (by omega)
                               _ = _ := by decide
    omega
  have huB : factorsLE u f := factorsLE_of_dvd (by omega) (by rw [htu]; exact dvd_mul_left _ _) (factorsLE_largest t)
  have hf7 : f ≤ 7 := by omega
  have hu7 := factorsLE_mono huB hf7
  have ht7 := factorsLE_mono htB hp7
  have z2 : term a b 2 = t := by change reduceSum (a+b) = t; rw [hS]; exact reduce_prime_times hP ht htB
  let m := c+1
  have z3base : term a b 3 = reduceSum (m*t) := by
    change reduceSum (b + term a b 2) = _
    rw [z2,hb]; congr 1; dsimp [m]; ring
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hmp : m ≤ p := by dsimp [m]; omega
  rcases coefficient_table p f m hp hfc hfB hm hmp with ⟨hfm,hmP⟩ | ⟨hmf, hk⟩
  · have z3 : term a b 3 = t := z3base.trans (reduce_prime_times hmP ht (factorsLE_mono (factorsLE_largest t) hfm.le))
    refine ⟨2, by decide, ?_⟩
    change factorsLE (term a b 2 + term a b 3) 7 ∧ 2*(term a b 2 + term a b 3) ≤ a+b
    rw [z2,z3,← two_mul,hS]
    refine ⟨factorsLE_mul (by decide) (by omega) (factorsLE_mono (factorsLE_self (by decide)) (by decide)) ht7, ?_⟩
    rcases hp with h|h <;> rw [h] <;> omega
  · have z3 : term a b 3 = m*u := by
      rw [z3base, htu, show m*(f*u)=f*(m*u) by ring]
      exact reduce_prime_times hfP (by nlinarith) (factorsLE_mul (by omega) (by omega) ((factorsLE_iff _ _).mp hmf) huB)
    have hs2 : term a b 2 + term a b 3 = (f+m)*u := by rw [z2,z3,htu]; ring
    rcases hk with ⟨hsb, hsc⟩ | ⟨hsp, hsf, hsm, hsn⟩
    · refine ⟨2, by decide, ?_⟩
      change factorsLE (term a b 2 + term a b 3) 7 ∧ 2*(term a b 2 + term a b 3) ≤ a+b
      rw [hs2,hS,htu,← Nat.mul_assoc,← Nat.mul_assoc]
      exact ⟨factorsLE_mul (by omega) (by omega) ((factorsLE_iff _ _).mp hsb) hu7, Nat.mul_le_mul_right _ hsc⟩
    · have z4 : term a b 4 = u := by
        change reduceSum (term a b 2+term a b 3) = _
        rw [hs2]; exact reduce_prime_times hsp hu (factorsLE_mono hu7 hsf)
      refine ⟨3, by decide, ?_⟩
      change factorsLE (term a b 3 + term a b 4) 7 ∧ 2*(term a b 3 + term a b 4) ≤ a+b
      rw [z3,z4,show m*u+u=(m+1)*u by ring,hS,htu,← Nat.mul_assoc,← Nat.mul_assoc]
      exact ⟨factorsLE_mul (by omega) (by omega) ((factorsLE_iff _ _).mp hsm) hu7, Nat.mul_le_mul_right _ hsn⟩

/-- With largest factor 3, the second entry is one or two copies of `t`.
Both phases reach the same diagonal before a smooth sum of `t` appears. -/
lemma aligned_three {a b t c : ℕ} (hS : a+b=3*t) (hb : b=c*t)
    (hc : 1 ≤ c) (hc' : c<3) (ht : 1<t) (htB : factorsLE t 3)
    (htO : Odd t) (hbig : 64 ≤ a+b) :
    ∃ i : ℕ, i ≤ 4 ∧ factorsLE (term a b i + term a b (i+1)) 7 ∧ 2*(term a b i + term a b (i+1)) ≤ a+b := by
  have hfmem := largest_mem ht
  have hfP := Nat.prime_of_mem_primeFactorsList hfmem
  have hfB := htB _ hfmem
  have hfd := Nat.dvd_of_mem_primeFactorsList hfmem
  have hf2 : largest t ≠ 2 := fun he => (Nat.not_even_iff_odd.mpr htO) (even_iff_two_dvd.mpr (he ▸ hfd))
  have hf3 : largest t = 3 := by have hl := hfP.two_le; omega
  obtain ⟨u, htu⟩ := hf3 ▸ hfd
  have hu : 1 < u := by omega
  have huB : factorsLE u 3 := factorsLE_of_dvd (by omega) (by rw [htu]; exact dvd_mul_left _ _) htB
  have z2 : term a b 2 = t := by change reduceSum (a+b) = t; rw [hS]; exact reduce_prime_times (by decide) ht htB
  have zstep : reduceSum (t+t) = 2*u := by
    rw [show t+t=3*(2*u) by omega]
    exact reduce_prime_times (by decide) (by omega) (factorsLE_mul (by decide) (by omega) (factorsLE_mono (factorsLE_self (by decide)) (by decide)) huB)
  have zstep' : reduceSum (t+2*u) = u := by
    rw [show t+2*u=5*u by omega]
    exact reduce_prime_times (by decide) hu (factorsLE_mono huB (by decide))
  have hsmall : factorsLE (2*u+u) 7 ∧ 2*(2*u+u) ≤ a+b := by
    rw [show 2*u+u=t by omega]
    exact ⟨factorsLE_mono htB (by decide), by omega⟩
  rcases show c=1 ∨ c=2 by omega with h|h
  · have hb1 : b=t := by rw [hb,h,one_mul]
    have z3 : term a b 3 = 2*u := by change reduceSum (b+term a b 2)=_; rw [z2,hb1]; exact zstep
    have z4 : term a b 4 = u := by change reduceSum (term a b 2+term a b 3)=_; rw [z2,z3]; exact zstep'
    refine ⟨3, by decide, ?_⟩
    change factorsLE (term a b 3+term a b 4) 7 ∧ 2*(term a b 3+term a b 4) ≤ a+b
    rwa [z3,z4]
  · have hb2 : b=2*t := by rw [hb,h]
    have z3 : term a b 3 = t := by
      change reduceSum (b+term a b 2)=_
      rw [z2,hb2, show 2*t+t = 3*t by omega]; exact reduce_prime_times (by decide) ht htB
    have z4 : term a b 4 = 2*u := by change reduceSum (term a b 2+term a b 3)=_; rw [z2,z3]; exact zstep
    have z5 : term a b 5 = u := by change reduceSum (term a b 3+term a b 4)=_; rw [z3,z4]; exact zstep'
    refine ⟨4, by decide, ?_⟩
    change factorsLE (term a b 4+term a b 5) 7 ∧ 2*(term a b 4+term a b 5) ≤ a+b
    rwa [z4,z5]

lemma aligned_descent (a b : ℕ) (ha : 0<a) (hb : 0<b) (hne : a≠b) (ho : Odd a ∨ Odd b)
    (hs : factorsLE (a+b) 7) (hbig : 64≤a+b) (halign : reduceSum (a+b) ∣ b) :
    ∃ i : ℕ, i ≤ 4 ∧ factorsLE (term a b i + term a b (i+1)) 7 ∧ 2*(term a b i + term a b (i+1)) ≤ a+b := by
  let p := largest (a+b)
  have hmem : p ∈ (a+b).primeFactorsList := largest_mem (by omega)
  have hP := Nat.prime_of_mem_primeFactorsList hmem
  have hp7 := hs p hmem
  obtain ⟨t,hS⟩ := Nat.dvd_of_mem_primeFactorsList hmem
  have ht : 1<t := by
    by_contra! hh
    have ht' : p*t ≤ 7 := calc p*t ≤ p*1 := Nat.mul_le_mul_left _ hh
                               _ ≤ 7 := by omega
    omega
  have htB : factorsLE t p := factorsLE_of_dvd (by omega) (by rw [hS]; exact dvd_mul_left _ _) (factorsLE_largest (a+b))
  have haRed : reduceSum (a+b) = t := by
    calc reduceSum (a+b) = reduceSum (p*t) := congrArg reduceSum hS
         _ = t := reduce_prime_times hP ht htB
  rw [haRed] at halign
  obtain ⟨c,hb'⟩ := halign
  have hbc : b=c*t := by rw [hb', Nat.mul_comm]
  have hc : 1 ≤ c := Nat.pos_of_mul_pos_right (show 0 < c*t by omega)
  have hcp : c < p := Nat.lt_of_mul_lt_mul_right (show c*t < p*t by omega)
  have htO : Odd t := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have hd := even_iff_two_dvd.mp he
    have h1 : 2 ∣ a+b := hS ▸ dvd_mul_of_dvd_right hd p
    have h2 : 2 ∣ b := hbc ▸ dvd_mul_of_dvd_right hd c
    have h3 : 2 ∣ a := by omega
    rcases ho with h|h
    · exact (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr h3)
    · exact (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr h2)
  have hp2 : p ≠ 2 := by
    intro h
    have hc1 : c=1 := by omega
    have hb1 : b=t := by rw [hbc,hc1,one_mul]
    rw [h] at hS; omega
  have hpc : p=3 ∨ p=5 ∨ p=7 := by
    have hl := hP.two_le
    interval_cases p <;> norm_num at *
  rcases hpc with h|h
  · exact aligned_three (h ▸ hS) hbc hc (h ▸ hcp) ht (h ▸ htB) htO hbig
  · exact aligned_large hS hbc h hc hcp ht htB htO hbig

end OMA.A117339Aligned

theorem OMA.solution : OMA.R_oeis_a117339_R2_H2_R1_H1_R1_H3_R1.H1 := by
  intro a b ha hb hne ho hs hbig hd
  obtain ⟨i, hi, hsm, hbound⟩ := OMA.A117339Aligned.aligned_descent a b ha hb hne ho hs hbig hd
  have hpos : 0 < i := by
    by_contra! hn
    have hz : i = 0 := by omega
    subst i
    change 2*(a+b) ≤ a+b at hbound
    omega
  exact ⟨i, hpos, hi, hsm, by omega⟩
