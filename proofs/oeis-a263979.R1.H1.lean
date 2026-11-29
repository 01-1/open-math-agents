import OMAReductions.R_oeis_a263979_R1

open scoped Nat

namespace A263979Prime

private def modPower (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel+1, n =>
    if n = 0 then 1 else
      let z := modPower p a fuel (n / 2)
      ((if n % 2 = 0 then 1 else a) * (z*z)) % p

private theorem cast_modPower (p a : ℕ) [NeZero p] (fuel n : ℕ) (hn : n < 2^fuel) :
    (modPower p a fuel n : ZMod p) = (a : ZMod p)^n := by
  induction fuel generalizing n with
  | zero =>
      have : n = 0 := by simpa using hn
      subst n
      simp [modPower]
  | succ fuel ih =>
      by_cases h0 : n = 0
      · subst n
        simp [modPower]
      have hhalf : n/2 < 2^fuel := by
        rw [pow_succ] at hn
        omega
      have hm (t : ℕ) : ((t % p : ℕ) : ZMod p) = t := by
        rw [← ZMod.val_natCast, ZMod.natCast_zmod_val]
      simp only [modPower, if_neg h0, hm, Nat.cast_mul, ih _ hhalf]
      by_cases he : n % 2 = 0
      · rw [if_pos he, Nat.cast_one, one_mul, ← pow_add]
        congr 1
        omega
      · rw [if_neg he, ← pow_add, ← pow_succ']
        congr 1
        omega

private theorem primeInFactors {q : ℕ} (hq : q.Prime) (L : List (ℕ × ℕ))
    (hL : ∀ r ∈ L, r.1.Prime) (hd : q ∣ (L.map fun r => r.1 ^ r.2).prod) :
    ∃ r ∈ L, r.1 = q := by
  induction L with
  | nil => simp [hq.not_dvd_one] at hd
  | cons r L ih =>
      simp only [List.map_cons, List.prod_cons] at hd
      rcases hq.dvd_mul.mp hd with hd | hd
      · exact ⟨r, List.mem_cons_self, ((hL r List.mem_cons_self).dvd_iff_eq hq.ne_one).mp
          (hq.dvd_of_dvd_pow hd)⟩
      · obtain ⟨s, hs, he⟩ := ih (fun s hs => hL s (List.mem_cons_of_mem _ hs)) hd
        exact ⟨s, List.mem_cons_of_mem _ hs, he⟩

private theorem certifiedPrime (p a : ℕ) (L : List (ℕ × ℕ))
    (hp : 2 ≤ p) (hbound : p ≤ 2^128)
    (hprod : (L.map fun r => r.1 ^ r.2).prod = p-1)
    (hL : ∀ r ∈ L, r.1.Prime)
    (ha : modPower p a 128 (p-1) = 1)
    (hcheck : L.all (fun r => modPower p a 128 ((p-1)/r.1) != 1) = true) : p.Prime := by
  let : NeZero p := ⟨by omega⟩
  have hbase : p-1 < 2^128 := by omega
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [← cast_modPower p a 128 _ hbase, ha, Nat.cast_one]
  intro q hq hdiv
  rw [← hprod] at hdiv
  obtain ⟨r, hr, he⟩ := primeInFactors hq L hL hdiv
  have hneq := (List.all_eq_true.mp hcheck) r hr
  simp only [bne_iff_ne, he] at hneq
  have hsmall : (p-1)/q < 2^128 := (Nat.div_le_self ..).trans_lt hbase
  intro h
  have heq := (cast_modPower p a 128 ((p-1)/q) hsmall).trans h
  have hlt (e : ℕ) : modPower p a 128 e < p := by
    unfold modPower
    split
    · omega
    · exact Nat.mod_lt _ (by omega)
  have := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < p)] at this
  exact hneq this

private theorem prime_2 : Nat.Prime 2 := by decide +kernel

private theorem prime_3 : Nat.Prime 3 := by decide +kernel

private theorem prime_5 : Nat.Prime 5 := by decide +kernel

private theorem prime_7 : Nat.Prime 7 := by decide +kernel

private theorem prime_11 : Nat.Prime 11 := by decide +kernel

private theorem prime_13 : Nat.Prime 13 := by decide +kernel

private theorem prime_17 : Nat.Prime 17 := by decide +kernel

private theorem prime_19 : Nat.Prime 19 := by decide +kernel

private theorem prime_23 : Nat.Prime 23 := by decide +kernel

private theorem prime_29 : Nat.Prime 29 := by decide +kernel

private theorem prime_31 : Nat.Prime 31 := by decide +kernel

private theorem prime_37 : Nat.Prime 37 := by decide +kernel

private theorem prime_41 : Nat.Prime 41 := by decide +kernel

private theorem prime_43 : Nat.Prime 43 := by decide +kernel

private theorem prime_47 : Nat.Prime 47 := by decide +kernel

private theorem prime_53 : Nat.Prime 53 := by decide +kernel

private theorem prime_59 : Nat.Prime 59 := by decide +kernel

private theorem prime_61 : Nat.Prime 61 := by decide +kernel

private theorem prime_67 : Nat.Prime 67 := by decide +kernel

private theorem prime_71 : Nat.Prime 71 := by decide +kernel

private theorem prime_73 : Nat.Prime 73 := by decide +kernel

private theorem prime_79 : Nat.Prime 79 := by decide +kernel

private theorem prime_83 : Nat.Prime 83 := by decide +kernel

private theorem prime_89 : Nat.Prime 89 := by decide +kernel

private theorem prime_97 : Nat.Prime 97 := by decide +kernel

private theorem prime_101 : Nat.Prime 101 := by decide +kernel

private theorem prime_103 : Nat.Prime 103 := by decide +kernel

private theorem prime_107 : Nat.Prime 107 := by decide +kernel

private theorem prime_109 : Nat.Prime 109 := by decide +kernel

private theorem prime_113 : Nat.Prime 113 := by decide +kernel

private theorem prime_127 : Nat.Prime 127 := by decide +kernel

private theorem prime_131 : Nat.Prime 131 := by decide +kernel

private theorem prime_137 : Nat.Prime 137 := by decide +kernel

private theorem prime_149 : Nat.Prime 149 := by decide +kernel

private theorem prime_157 : Nat.Prime 157 := by decide +kernel

private theorem prime_163 : Nat.Prime 163 := by decide +kernel

private theorem prime_167 : Nat.Prime 167 := by decide +kernel

private theorem prime_173 : Nat.Prime 173 := by decide +kernel

private theorem prime_181 : Nat.Prime 181 := by decide +kernel

private theorem prime_191 : Nat.Prime 191 := by decide +kernel

private theorem prime_193 : Nat.Prime 193 := by decide +kernel

private theorem prime_199 : Nat.Prime 199 := by decide +kernel

private theorem prime_211 : Nat.Prime 211 := by decide +kernel

private theorem prime_223 : Nat.Prime 223 := by decide +kernel

private theorem prime_227 : Nat.Prime 227 := by decide +kernel

private theorem prime_229 : Nat.Prime 229 := by decide +kernel

private theorem prime_233 : Nat.Prime 233 := by decide +kernel

private theorem prime_239 : Nat.Prime 239 := by decide +kernel

private theorem prime_241 : Nat.Prime 241 := by decide +kernel

private theorem prime_263 : Nat.Prime 263 := by decide +kernel

private theorem prime_271 : Nat.Prime 271 := by decide +kernel

private theorem prime_277 : Nat.Prime 277 := by decide +kernel

private theorem prime_283 : Nat.Prime 283 := by decide +kernel

private theorem prime_313 : Nat.Prime 313 := by decide +kernel

private theorem prime_317 : Nat.Prime 317 := by decide +kernel

private theorem prime_331 : Nat.Prime 331 := by decide +kernel

private theorem prime_337 : Nat.Prime 337 := by decide +kernel

private theorem prime_349 : Nat.Prime 349 := by decide +kernel

private theorem prime_353 : Nat.Prime 353 := by decide +kernel

private theorem prime_367 : Nat.Prime 367 := by decide +kernel

private theorem prime_373 : Nat.Prime 373 := by decide +kernel

private theorem prime_379 : Nat.Prime 379 := by decide +kernel

private theorem prime_397 : Nat.Prime 397 := by decide +kernel

private theorem prime_401 : Nat.Prime 401 := by decide +kernel

private theorem prime_409 : Nat.Prime 409 := by decide +kernel

private theorem prime_419 : Nat.Prime 419 := by decide +kernel

private theorem prime_421 : Nat.Prime 421 := by decide +kernel

private theorem prime_431 : Nat.Prime 431 := by decide +kernel

private theorem prime_449 : Nat.Prime 449 := by decide +kernel

private theorem prime_457 : Nat.Prime 457 := by decide +kernel

private theorem prime_461 : Nat.Prime 461 := by decide +kernel

private theorem prime_467 : Nat.Prime 467 := by decide +kernel

private theorem prime_479 : Nat.Prime 479 := by decide +kernel

private theorem prime_487 : Nat.Prime 487 := by decide +kernel

private theorem prime_499 : Nat.Prime 499 := by decide +kernel

private theorem prime_503 : Nat.Prime 503 := by decide +kernel

private theorem prime_509 : Nat.Prime 509 := by decide +kernel

private theorem prime_521 : Nat.Prime 521 := by decide +kernel

private theorem prime_547 : Nat.Prime 547 := by decide +kernel

private theorem prime_569 : Nat.Prime 569 := by decide +kernel

private theorem prime_571 : Nat.Prime 571 := by decide +kernel

private theorem prime_601 : Nat.Prime 601 := by decide +kernel

private theorem prime_613 : Nat.Prime 613 := by decide +kernel

private theorem prime_619 : Nat.Prime 619 := by decide +kernel

private theorem prime_641 : Nat.Prime 641 := by decide +kernel

private theorem prime_677 : Nat.Prime 677 := by decide +kernel

private theorem prime_683 : Nat.Prime 683 := by decide +kernel

private theorem prime_727 : Nat.Prime 727 := by decide +kernel

private theorem prime_739 : Nat.Prime 739 := by decide +kernel

private theorem prime_751 : Nat.Prime 751 := by decide +kernel

private theorem prime_757 : Nat.Prime 757 := by decide +kernel

private theorem prime_823 : Nat.Prime 823 := by decide +kernel

private theorem prime_839 : Nat.Prime 839 := by decide +kernel

private theorem prime_853 : Nat.Prime 853 := by decide +kernel

private theorem prime_881 : Nat.Prime 881 := by decide +kernel

private theorem prime_907 : Nat.Prime 907 := by decide +kernel

private theorem prime_919 : Nat.Prime 919 := by decide +kernel

private theorem prime_947 : Nat.Prime 947 := by decide +kernel

private theorem prime_953 : Nat.Prime 953 := by decide +kernel

private theorem prime_967 : Nat.Prime 967 := by decide +kernel

private theorem prime_971 : Nat.Prime 971 := by decide +kernel

private theorem prime_983 : Nat.Prime 983 := by decide +kernel

private theorem prime_1019 : Nat.Prime 1019 := by
  refine certifiedPrime 1019 2 [(2, 1), (509, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_509]

private theorem prime_1021 : Nat.Prime 1021 := by
  refine certifiedPrime 1021 10 [(2, 2), (3, 1), (5, 1), (17, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_17]

private theorem prime_1049 : Nat.Prime 1049 := by
  refine certifiedPrime 1049 3 [(2, 3), (131, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_131]

private theorem prime_1063 : Nat.Prime 1063 := by
  refine certifiedPrime 1063 3 [(2, 1), (3, 2), (59, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_59]

private theorem prime_1087 : Nat.Prime 1087 := by
  refine certifiedPrime 1087 3 [(2, 1), (3, 1), (181, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_181]

private theorem prime_1109 : Nat.Prime 1109 := by
  refine certifiedPrime 1109 2 [(2, 2), (277, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_277]

private theorem prime_1151 : Nat.Prime 1151 := by
  refine certifiedPrime 1151 17 [(2, 1), (5, 2), (23, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_23]

private theorem prime_1153 : Nat.Prime 1153 := by
  refine certifiedPrime 1153 5 [(2, 7), (3, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3]

private theorem prime_1171 : Nat.Prime 1171 := by
  refine certifiedPrime 1171 2 [(2, 1), (3, 2), (5, 1), (13, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_13]

private theorem prime_1237 : Nat.Prime 1237 := by
  refine certifiedPrime 1237 2 [(2, 2), (3, 1), (103, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_103]

private theorem prime_1249 : Nat.Prime 1249 := by
  refine certifiedPrime 1249 7 [(2, 5), (3, 1), (13, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_13]

private theorem prime_1301 : Nat.Prime 1301 := by
  refine certifiedPrime 1301 2 [(2, 2), (5, 2), (13, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_13]

private theorem prime_1367 : Nat.Prime 1367 := by
  refine certifiedPrime 1367 5 [(2, 1), (683, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_683]

private theorem prime_1427 : Nat.Prime 1427 := by
  refine certifiedPrime 1427 2 [(2, 1), (23, 1), (31, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_23, prime_31]

private theorem prime_1429 : Nat.Prime 1429 := by
  refine certifiedPrime 1429 6 [(2, 2), (3, 1), (7, 1), (17, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_7, prime_17]

private theorem prime_1453 : Nat.Prime 1453 := by
  refine certifiedPrime 1453 2 [(2, 2), (3, 1), (11, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_11]

private theorem prime_1459 : Nat.Prime 1459 := by
  refine certifiedPrime 1459 3 [(2, 1), (3, 6)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3]

private theorem prime_1583 : Nat.Prime 1583 := by
  refine certifiedPrime 1583 5 [(2, 1), (7, 1), (113, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_7, prime_113]

private theorem prime_1783 : Nat.Prime 1783 := by
  refine certifiedPrime 1783 10 [(2, 1), (3, 4), (11, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_11]

private theorem prime_1787 : Nat.Prime 1787 := by
  refine certifiedPrime 1787 2 [(2, 1), (19, 1), (47, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_19, prime_47]

private theorem prime_1847 : Nat.Prime 1847 := by
  refine certifiedPrime 1847 5 [(2, 1), (13, 1), (71, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_13, prime_71]

private theorem prime_1871 : Nat.Prime 1871 := by
  refine certifiedPrime 1871 14 [(2, 1), (5, 1), (11, 1), (17, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_11, prime_17]

private theorem prime_1901 : Nat.Prime 1901 := by
  refine certifiedPrime 1901 2 [(2, 2), (5, 2), (19, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_19]

private theorem prime_1907 : Nat.Prime 1907 := by
  refine certifiedPrime 1907 2 [(2, 1), (953, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_953]

private theorem prime_1949 : Nat.Prime 1949 := by
  refine certifiedPrime 1949 2 [(2, 2), (487, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_487]

private theorem prime_1999 : Nat.Prime 1999 := by
  refine certifiedPrime 1999 3 [(2, 1), (3, 3), (37, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_37]

private theorem prime_2039 : Nat.Prime 2039 := by
  refine certifiedPrime 2039 7 [(2, 1), (1019, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_1019]

private theorem prime_2099 : Nat.Prime 2099 := by
  refine certifiedPrime 2099 2 [(2, 1), (1049, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_1049]

private theorem prime_2137 : Nat.Prime 2137 := by
  refine certifiedPrime 2137 10 [(2, 3), (3, 1), (89, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_89]

private theorem prime_2351 : Nat.Prime 2351 := by
  refine certifiedPrime 2351 13 [(2, 1), (5, 2), (47, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_47]

private theorem prime_2621 : Nat.Prime 2621 := by
  refine certifiedPrime 2621 2 [(2, 2), (5, 1), (131, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_131]

private theorem prime_2657 : Nat.Prime 2657 := by
  refine certifiedPrime 2657 3 [(2, 5), (83, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_83]

private theorem prime_2677 : Nat.Prime 2677 := by
  refine certifiedPrime 2677 2 [(2, 2), (3, 1), (223, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_223]

private theorem prime_2683 : Nat.Prime 2683 := by
  refine certifiedPrime 2683 2 [(2, 1), (3, 2), (149, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_149]

private theorem prime_2711 : Nat.Prime 2711 := by
  refine certifiedPrime 2711 7 [(2, 1), (5, 1), (271, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_271]

private theorem prime_2803 : Nat.Prime 2803 := by
  refine certifiedPrime 2803 2 [(2, 1), (3, 1), (467, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_467]

private theorem prime_2909 : Nat.Prime 2909 := by
  refine certifiedPrime 2909 2 [(2, 2), (727, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_727]

private theorem prime_2957 : Nat.Prime 2957 := by
  refine certifiedPrime 2957 2 [(2, 2), (739, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_739]

private theorem prime_2971 : Nat.Prime 2971 := by
  refine certifiedPrime 2971 10 [(2, 1), (3, 3), (5, 1), (11, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_11]

private theorem prime_3167 : Nat.Prime 3167 := by
  refine certifiedPrime 3167 5 [(2, 1), (1583, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_1583]

private theorem prime_3359 : Nat.Prime 3359 := by
  refine certifiedPrime 3359 11 [(2, 1), (23, 1), (73, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_23, prime_73]

private theorem prime_3407 : Nat.Prime 3407 := by
  refine certifiedPrime 3407 5 [(2, 1), (13, 1), (131, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_13, prime_131]

private theorem prime_3607 : Nat.Prime 3607 := by
  refine certifiedPrime 3607 5 [(2, 1), (3, 1), (601, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_601]

private theorem prime_3709 : Nat.Prime 3709 := by
  refine certifiedPrime 3709 2 [(2, 2), (3, 2), (103, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_103]

private theorem prime_3823 : Nat.Prime 3823 := by
  refine certifiedPrime 3823 3 [(2, 1), (3, 1), (7, 2), (13, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_7, prime_13]

private theorem prime_3881 : Nat.Prime 3881 := by
  refine certifiedPrime 3881 13 [(2, 3), (5, 1), (97, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_97]

private theorem prime_4073 : Nat.Prime 4073 := by
  refine certifiedPrime 4073 3 [(2, 3), (509, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_509]

private theorem prime_4129 : Nat.Prime 4129 := by
  refine certifiedPrime 4129 13 [(2, 5), (3, 1), (43, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_43]

private theorem prime_4159 : Nat.Prime 4159 := by
  refine certifiedPrime 4159 3 [(2, 1), (3, 3), (7, 1), (11, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_7, prime_11]

private theorem prime_4349 : Nat.Prime 4349 := by
  refine certifiedPrime 4349 2 [(2, 2), (1087, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_1087]

private theorem prime_4561 : Nat.Prime 4561 := by
  refine certifiedPrime 4561 11 [(2, 4), (3, 1), (5, 1), (19, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_19]

private theorem prime_4643 : Nat.Prime 4643 := by
  refine certifiedPrime 4643 5 [(2, 1), (11, 1), (211, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_11, prime_211]

private theorem prime_5101 : Nat.Prime 5101 := by
  refine certifiedPrime 5101 6 [(2, 2), (3, 1), (5, 2), (17, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_17]

private theorem prime_5113 : Nat.Prime 5113 := by
  refine certifiedPrime 5113 19 [(2, 3), (3, 2), (71, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_71]

private theorem prime_5407 : Nat.Prime 5407 := by
  refine certifiedPrime 5407 3 [(2, 1), (3, 1), (17, 1), (53, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_17, prime_53]

private theorem prime_5443 : Nat.Prime 5443 := by
  refine certifiedPrime 5443 2 [(2, 1), (3, 1), (907, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_907]

private theorem prime_5683 : Nat.Prime 5683 := by
  refine certifiedPrime 5683 2 [(2, 1), (3, 1), (947, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_947]

private theorem prime_5717 : Nat.Prime 5717 := by
  refine certifiedPrime 5717 2 [(2, 2), (1429, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_1429]

private theorem prime_5981 : Nat.Prime 5981 := by
  refine certifiedPrime 5981 3 [(2, 2), (5, 1), (13, 1), (23, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_13, prime_23]

private theorem prime_6113 : Nat.Prime 6113 := by
  refine certifiedPrime 6113 3 [(2, 5), (191, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_191]

private theorem prime_6719 : Nat.Prime 6719 := by
  refine certifiedPrime 6719 11 [(2, 1), (3359, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3359]

private theorem prime_6829 : Nat.Prime 6829 := by
  refine certifiedPrime 6829 2 [(2, 2), (3, 1), (569, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_569]

private theorem prime_6869 : Nat.Prime 6869 := by
  refine certifiedPrime 6869 2 [(2, 2), (17, 1), (101, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_17, prime_101]

private theorem prime_7753 : Nat.Prime 7753 := by
  refine certifiedPrime 7753 10 [(2, 3), (3, 1), (17, 1), (19, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_17, prime_19]

private theorem prime_8147 : Nat.Prime 8147 := by
  refine certifiedPrime 8147 2 [(2, 1), (4073, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_4073]

private theorem prime_8231 : Nat.Prime 8231 := by
  refine certifiedPrime 8231 11 [(2, 1), (5, 1), (823, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_823]

private theorem prime_8501 : Nat.Prime 8501 := by
  refine certifiedPrime 8501 7 [(2, 2), (5, 3), (17, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_17]

private theorem prime_8699 : Nat.Prime 8699 := by
  refine certifiedPrime 8699 2 [(2, 1), (4349, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_4349]

private theorem prime_8719 : Nat.Prime 8719 := by
  refine certifiedPrime 8719 3 [(2, 1), (3, 1), (1453, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_1453]

private theorem prime_9137 : Nat.Prime 9137 := by
  refine certifiedPrime 9137 3 [(2, 4), (571, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_571]

private theorem prime_9281 : Nat.Prime 9281 := by
  refine certifiedPrime 9281 3 [(2, 6), (5, 1), (29, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_29]

private theorem prime_9719 : Nat.Prime 9719 := by
  refine certifiedPrime 9719 17 [(2, 1), (43, 1), (113, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_43, prime_113]

private theorem prime_9817 : Nat.Prime 9817 := by
  refine certifiedPrime 9817 5 [(2, 3), (3, 1), (409, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_409]

private theorem prime_10247 : Nat.Prime 10247 := by
  refine certifiedPrime 10247 5 [(2, 1), (47, 1), (109, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_47, prime_109]

private theorem prime_10369 : Nat.Prime 10369 := by
  refine certifiedPrime 10369 13 [(2, 7), (3, 4)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3]

private theorem prime_10657 : Nat.Prime 10657 := by
  refine certifiedPrime 10657 7 [(2, 5), (3, 2), (37, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_37]

private theorem prime_11909 : Nat.Prime 11909 := by
  refine certifiedPrime 11909 2 [(2, 2), (13, 1), (229, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_13, prime_229]

private theorem prime_12101 : Nat.Prime 12101 := by
  refine certifiedPrime 12101 3 [(2, 2), (5, 2), (11, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_11]

private theorem prime_12277 : Nat.Prime 12277 := by
  refine certifiedPrime 12277 2 [(2, 2), (3, 2), (11, 1), (31, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_11, prime_31]

private theorem prime_12421 : Nat.Prime 12421 := by
  refine certifiedPrime 12421 7 [(2, 2), (3, 3), (5, 1), (23, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_23]

private theorem prime_12637 : Nat.Prime 12637 := by
  refine certifiedPrime 12637 2 [(2, 2), (3, 5), (13, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_13]

private theorem prime_12823 : Nat.Prime 12823 := by
  refine certifiedPrime 12823 3 [(2, 1), (3, 1), (2137, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_2137]

private theorem prime_14753 : Nat.Prime 14753 := by
  refine certifiedPrime 14753 3 [(2, 5), (461, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_461]

private theorem prime_15991 : Nat.Prime 15991 := by
  refine certifiedPrime 15991 12 [(2, 1), (3, 1), (5, 1), (13, 1), (41, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_13, prime_41]

private theorem prime_16267 : Nat.Prime 16267 := by
  refine certifiedPrime 16267 3 [(2, 1), (3, 1), (2711, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_2711]

private theorem prime_17957 : Nat.Prime 17957 := by
  refine certifiedPrime 17957 2 [(2, 2), (67, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_67]

private theorem prime_18233 : Nat.Prime 18233 := by
  refine certifiedPrime 18233 3 [(2, 3), (43, 1), (53, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_43, prime_53]

private theorem prime_18307 : Nat.Prime 18307 := by
  refine certifiedPrime 18307 11 [(2, 1), (3, 4), (113, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_113]

private theorem prime_18793 : Nat.Prime 18793 := by
  refine certifiedPrime 18793 5 [(2, 3), (3, 4), (29, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_29]

private theorem prime_19489 : Nat.Prime 19489 := by
  refine certifiedPrime 19489 19 [(2, 5), (3, 1), (7, 1), (29, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_7, prime_29]

private theorem prime_19559 : Nat.Prime 19559 := by
  refine certifiedPrime 19559 13 [(2, 1), (7, 1), (11, 1), (127, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_7, prime_11, prime_127]

private theorem prime_19963 : Nat.Prime 19963 := by
  refine certifiedPrime 19963 2 [(2, 1), (3, 2), (1109, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_1109]

private theorem prime_20201 : Nat.Prime 20201 := by
  refine certifiedPrime 20201 6 [(2, 3), (5, 2), (101, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_101]

private theorem prime_20411 : Nat.Prime 20411 := by
  refine certifiedPrime 20411 6 [(2, 1), (5, 1), (13, 1), (157, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_13, prime_157]

private theorem prime_21011 : Nat.Prime 21011 := by
  refine certifiedPrime 21011 2 [(2, 1), (5, 1), (11, 1), (191, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_11, prime_191]

private theorem prime_21341 : Nat.Prime 21341 := by
  refine certifiedPrime 21341 2 [(2, 2), (5, 1), (11, 1), (97, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_11, prime_97]

private theorem prime_21557 : Nat.Prime 21557 := by
  refine certifiedPrime 21557 2 [(2, 2), (17, 1), (317, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_17, prime_317]

private theorem prime_23977 : Nat.Prime 23977 := by
  refine certifiedPrime 23977 5 [(2, 3), (3, 4), (37, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_37]

private theorem prime_26713 : Nat.Prime 26713 := by
  refine certifiedPrime 26713 10 [(2, 3), (3, 2), (7, 1), (53, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_7, prime_53]

private theorem prime_29221 : Nat.Prime 29221 := by
  refine certifiedPrime 29221 2 [(2, 2), (3, 1), (5, 1), (487, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_487]

private theorem prime_29387 : Nat.Prime 29387 := by
  refine certifiedPrime 29387 2 [(2, 1), (7, 1), (2099, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_7, prime_2099]

private theorem prime_31013 : Nat.Prime 31013 := by
  refine certifiedPrime 31013 2 [(2, 2), (7753, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_7753]

private theorem prime_31189 : Nat.Prime 31189 := by
  refine certifiedPrime 31189 13 [(2, 2), (3, 1), (23, 1), (113, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_23, prime_113]

private theorem prime_32443 : Nat.Prime 32443 := by
  refine certifiedPrime 32443 2 [(2, 1), (3, 1), (5407, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5407]

private theorem prime_34327 : Nat.Prime 34327 := by
  refine certifiedPrime 34327 5 [(2, 1), (3, 2), (1907, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_1907]

private theorem prime_39119 : Nat.Prime 39119 := by
  refine certifiedPrime 39119 11 [(2, 1), (19559, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_19559]

private theorem prime_39509 : Nat.Prime 39509 := by
  refine certifiedPrime 39509 3 [(2, 2), (7, 1), (17, 1), (83, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_7, prime_17, prime_83]

private theorem prime_42683 : Nat.Prime 42683 := by
  refine certifiedPrime 42683 2 [(2, 1), (21341, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_21341]

private theorem prime_43019 : Nat.Prime 43019 := by
  refine certifiedPrime 43019 2 [(2, 1), (137, 1), (157, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_137, prime_157]

private theorem prime_53381 : Nat.Prime 53381 := by
  refine certifiedPrime 53381 2 [(2, 2), (5, 1), (17, 1), (157, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_17, prime_157]

private theorem prime_53611 : Nat.Prime 53611 := by
  refine certifiedPrime 53611 10 [(2, 1), (3, 1), (5, 1), (1787, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_1787]

private theorem prime_55147 : Nat.Prime 55147 := by
  refine certifiedPrime 55147 5 [(2, 1), (3, 1), (7, 1), (13, 1), (101, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_7, prime_13, prime_101]

private theorem prime_58207 : Nat.Prime 58207 := by
  refine certifiedPrime 58207 5 [(2, 1), (3, 1), (89, 1), (109, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_89, prime_109]

private theorem prime_59141 : Nat.Prime 59141 := by
  refine certifiedPrime 59141 3 [(2, 2), (5, 1), (2957, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_2957]

private theorem prime_62869 : Nat.Prime 62869 := by
  refine certifiedPrime 62869 2 [(2, 2), (3, 1), (13, 2), (31, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_13, prime_31]

private theorem prime_65647 : Nat.Prime 65647 := by
  refine certifiedPrime 65647 3 [(2, 1), (3, 2), (7, 1), (521, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_7, prime_521]

private theorem prime_75583 : Nat.Prime 75583 := by
  refine certifiedPrime 75583 5 [(2, 1), (3, 2), (13, 1), (17, 1), (19, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_13, prime_17, prime_19]

private theorem prime_76039 : Nat.Prime 76039 := by
  refine certifiedPrime 76039 12 [(2, 1), (3, 1), (19, 1), (23, 1), (29, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_19, prime_23, prime_29]

private theorem prime_78901 : Nat.Prime 78901 := by
  refine certifiedPrime 78901 10 [(2, 2), (3, 1), (5, 2), (263, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_263]

private theorem prime_79601 : Nat.Prime 79601 := by
  refine certifiedPrime 79601 3 [(2, 4), (5, 2), (199, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_199]

private theorem prime_79841 : Nat.Prime 79841 := by
  refine certifiedPrime 79841 3 [(2, 5), (5, 1), (499, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_499]

private theorem prime_82883 : Nat.Prime 82883 := by
  refine certifiedPrime 82883 2 [(2, 1), (29, 1), (1429, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_29, prime_1429]

private theorem prime_92269 : Nat.Prime 92269 := by
  refine certifiedPrime 92269 10 [(2, 2), (3, 2), (11, 1), (233, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_11, prime_233]

private theorem prime_93563 : Nat.Prime 93563 := by
  refine certifiedPrime 93563 5 [(2, 1), (7, 1), (41, 1), (163, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_7, prime_41, prime_163]

private theorem prime_95203 : Nat.Prime 95203 := by
  refine certifiedPrime 95203 2 [(2, 1), (3, 3), (41, 1), (43, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_41, prime_43]

private theorem prime_100267 : Nat.Prime 100267 := by
  refine certifiedPrime 100267 5 [(2, 1), (3, 1), (17, 1), (983, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_17, prime_983]

private theorem prime_112121 : Nat.Prime 112121 := by
  refine certifiedPrime 112121 3 [(2, 3), (5, 1), (2803, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_2803]

private theorem prime_115613 : Nat.Prime 115613 := by
  refine certifiedPrime 115613 2 [(2, 2), (7, 1), (4129, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_7, prime_4129]

private theorem prime_122653 : Nat.Prime 122653 := by
  refine certifiedPrime 122653 5 [(2, 2), (3, 2), (3407, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_3407]

private theorem prime_135899 : Nat.Prime 135899 := by
  refine certifiedPrime 135899 2 [(2, 1), (7, 1), (17, 1), (571, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_7, prime_17, prime_571]

private theorem prime_144413 : Nat.Prime 144413 := by
  refine certifiedPrime 144413 2 [(2, 2), (79, 1), (457, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_79, prime_457]

private theorem prime_153877 : Nat.Prime 153877 := by
  refine certifiedPrime 153877 2 [(2, 2), (3, 1), (12823, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_12823]

private theorem prime_154493 : Nat.Prime 154493 := by
  refine certifiedPrime 154493 2 [(2, 2), (13, 1), (2971, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_13, prime_2971]

private theorem prime_163673 : Nat.Prime 163673 := by
  refine certifiedPrime 163673 3 [(2, 3), (41, 1), (499, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_41, prime_499]

private theorem prime_194659 : Nat.Prime 194659 := by
  refine certifiedPrime 194659 3 [(2, 1), (3, 1), (32443, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_32443]

private theorem prime_194891 : Nat.Prime 194891 := by
  refine certifiedPrime 194891 2 [(2, 1), (5, 1), (19489, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_19489]

private theorem prime_197371 : Nat.Prime 197371 := by
  refine certifiedPrime 197371 2 [(2, 1), (3, 3), (5, 1), (17, 1), (43, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_17, prime_43]

private theorem prime_199603 : Nat.Prime 199603 := by
  refine certifiedPrime 199603 3 [(2, 1), (3, 2), (13, 1), (853, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_13, prime_853]

private theorem prime_202577 : Nat.Prime 202577 := by
  refine certifiedPrime 202577 3 [(2, 4), (11, 1), (1151, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_11, prime_1151]

private theorem prime_231589 : Nat.Prime 231589 := by
  refine certifiedPrime 231589 2 [(2, 2), (3, 2), (7, 1), (919, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_7, prime_919]

private theorem prime_251477 : Nat.Prime 251477 := by
  refine certifiedPrime 251477 2 [(2, 2), (62869, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_62869]

private theorem prime_312841 : Nat.Prime 312841 := by
  refine certifiedPrime 312841 29 [(2, 3), (3, 2), (5, 1), (11, 1), (79, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_11, prime_79]

private theorem prime_327347 : Nat.Prime 327347 := by
  refine certifiedPrime 327347 2 [(2, 1), (163673, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_163673]

private theorem prime_330247 : Nat.Prime 330247 := by
  refine certifiedPrime 330247 5 [(2, 1), (3, 2), (7, 1), (2621, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_7, prime_2621]

private theorem prime_333233 : Nat.Prime 333233 := by
  refine certifiedPrime 333233 3 [(2, 4), (59, 1), (353, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_59, prime_353]

private theorem prime_354847 : Nat.Prime 354847 := by
  refine certifiedPrime 354847 3 [(2, 1), (3, 1), (59141, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_59141]

private theorem prime_404389 : Nat.Prime 404389 := by
  refine certifiedPrime 404389 7 [(2, 2), (3, 2), (47, 1), (239, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_47, prime_239]

private theorem prime_549449 : Nat.Prime 549449 := by
  refine certifiedPrime 549449 3 [(2, 3), (173, 1), (397, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_173, prime_397]

private theorem prime_735919 : Nat.Prime 735919 := by
  refine certifiedPrime 735919 17 [(2, 1), (3, 1), (122653, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_122653]

private theorem prime_775987 : Nat.Prime 775987 := by
  refine certifiedPrime 775987 2 [(2, 1), (3, 1), (283, 1), (457, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_283, prime_457]

private theorem prime_1082579 : Nat.Prime 1082579 := by
  refine certifiedPrime 1082579 2 [(2, 1), (7, 1), (53, 1), (1459, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_7, prime_53, prime_1459]

private theorem prime_1129217 : Nat.Prime 1129217 := by
  refine certifiedPrime 1129217 3 [(2, 8), (11, 1), (401, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_11, prime_401]

private theorem prime_1216619 : Nat.Prime 1216619 := by
  refine certifiedPrime 1216619 2 [(2, 1), (13, 1), (73, 1), (641, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_13, prime_73, prime_641]

private theorem prime_1230881 : Nat.Prime 1230881 := by
  refine certifiedPrime 1230881 3 [(2, 5), (5, 1), (7, 2), (157, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_7, prime_157]

private theorem prime_1419389 : Nat.Prime 1419389 := by
  refine certifiedPrime 1419389 2 [(2, 2), (354847, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_354847]

private theorem prime_1822703 : Nat.Prime 1822703 := by
  refine certifiedPrime 1822703 5 [(2, 1), (7, 3), (2657, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_7, prime_2657]

private theorem prime_1964719 : Nat.Prime 1964719 := by
  refine certifiedPrime 1964719 3 [(2, 1), (3, 2), (7, 1), (31, 1), (503, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_7, prime_31, prime_503]

private theorem prime_2051593 : Nat.Prime 2051593 := by
  refine certifiedPrime 2051593 13 [(2, 3), (3, 1), (73, 1), (1171, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_73, prime_1171]

private theorem prime_2165159 : Nat.Prime 2165159 := by
  refine certifiedPrime 2165159 17 [(2, 1), (1082579, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_1082579]

private theorem prime_3083803 : Nat.Prime 3083803 := by
  refine certifiedPrime 3083803 3 [(2, 1), (3, 1), (29, 1), (37, 1), (479, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_29, prime_37, prime_479]

private theorem prime_3088307 : Nat.Prime 3088307 := by
  refine certifiedPrime 3088307 2 [(2, 1), (13, 2), (9137, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_13, prime_9137]

private theorem prime_3103949 : Nat.Prime 3103949 := by
  refine certifiedPrime 3103949 2 [(2, 2), (775987, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_775987]

private theorem prime_3193627 : Nat.Prime 3193627 := by
  refine certifiedPrime 3193627 2 [(2, 1), (3, 1), (373, 1), (1427, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_373, prime_1427]

private theorem prime_4303969 : Nat.Prime 4303969 := by
  refine certifiedPrime 4303969 11 [(2, 5), (3, 1), (107, 1), (419, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_107, prime_419]

private theorem prime_4708853 : Nat.Prime 4708853 := by
  refine certifiedPrime 4708853 2 [(2, 2), (1021, 1), (1153, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_1021, prime_1153]

private theorem prime_4877731 : Nat.Prime 4877731 := by
  refine certifiedPrime 4877731 3 [(2, 1), (3, 2), (5, 1), (11, 1), (13, 1), (379, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_11, prime_13, prime_379]

private theorem prime_4901581 : Nat.Prime 4901581 := by
  refine certifiedPrime 4901581 2 [(2, 2), (3, 3), (5, 1), (29, 1), (313, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_29, prime_313]

private theorem prime_5183819 : Nat.Prime 5183819 := by
  refine certifiedPrime 5183819 2 [(2, 1), (47, 1), (55147, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_47, prime_55147]

private theorem prime_5299477 : Nat.Prime 5299477 := by
  refine certifiedPrime 5299477 5 [(2, 2), (3, 1), (7, 1), (13, 1), (23, 1), (211, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_7, prime_13, prime_23, prime_211]

private theorem prime_6088337 : Nat.Prime 6088337 := by
  refine certifiedPrime 6088337 3 [(2, 4), (41, 1), (9281, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_41, prime_9281]

private theorem prime_8913103 : Nat.Prime 8913103 := by
  refine certifiedPrime 8913103 11 [(2, 1), (3, 1), (11, 2), (12277, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_11, prime_12277]

private theorem prime_10345649 : Nat.Prime 10345649 := by
  refine certifiedPrime 10345649 3 [(2, 4), (241, 1), (2683, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_241, prime_2683]

private theorem prime_10367639 : Nat.Prime 10367639 := by
  refine certifiedPrime 10367639 7 [(2, 1), (5183819, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5183819]

private theorem prime_10757471 : Nat.Prime 10757471 := by
  refine certifiedPrime 10757471 7 [(2, 1), (5, 1), (59, 1), (18233, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_59, prime_18233]

private theorem prime_12388153 : Nat.Prime 12388153 := by
  refine certifiedPrime 12388153 13 [(2, 3), (3, 1), (7, 1), (19, 1), (3881, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_7, prime_19, prime_3881]

private theorem prime_13179883 : Nat.Prime 13179883 := by
  refine certifiedPrime 13179883 2 [(2, 1), (3, 1), (19, 1), (115613, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_19, prime_115613]

private theorem prime_19525001 : Nat.Prime 19525001 := by
  refine certifiedPrime 19525001 3 [(2, 3), (5, 5), (11, 1), (71, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_11, prime_71]

private theorem prime_20605733 : Nat.Prime 20605733 := by
  refine certifiedPrime 20605733 3 [(2, 2), (7, 1), (735919, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_7, prime_735919]

private theorem prime_23043151 : Nat.Prime 23043151 := by
  refine certifiedPrime 23043151 6 [(2, 1), (3, 3), (5, 2), (13, 2), (101, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_13, prime_101]

private theorem prime_23067251 : Nat.Prime 23067251 := by
  refine certifiedPrime 23067251 2 [(2, 1), (5, 3), (92269, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_92269]

private theorem prime_25262011 : Nat.Prime 25262011 := by
  refine certifiedPrime 25262011 2 [(2, 1), (3, 3), (5, 1), (93563, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_93563]

private theorem prime_25434173 : Nat.Prime 25434173 := by
  refine certifiedPrime 25434173 2 [(2, 2), (431, 1), (14753, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_431, prime_14753]

private theorem prime_28253119 : Nat.Prime 28253119 := by
  refine certifiedPrime 28253119 3 [(2, 1), (3, 1), (4708853, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_4708853]

private theorem prime_40865117 : Nat.Prime 40865117 := by
  refine certifiedPrime 40865117 2 [(2, 2), (1787, 1), (5717, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_1787, prime_5717]

private theorem prime_41058821 : Nat.Prime 41058821 := by
  refine certifiedPrime 41058821 3 [(2, 2), (5, 1), (11, 1), (193, 1), (967, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_11, prime_193, prime_967]

private theorem prime_41381911 : Nat.Prime 41381911 := by
  refine certifiedPrime 41381911 6 [(2, 1), (3, 2), (5, 1), (17, 2), (37, 1), (43, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_17, prime_37, prime_43]

private theorem prime_49130831 : Nat.Prime 49130831 := by
  refine certifiedPrime 49130831 7 [(2, 1), (5, 1), (7, 2), (100267, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_7, prime_100267]

private theorem prime_51963817 : Nat.Prime 51963817 := by
  refine certifiedPrime 51963817 7 [(2, 3), (3, 1), (2165159, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_2165159]

private theorem prime_54202417 : Nat.Prime 54202417 := by
  refine certifiedPrime 54202417 5 [(2, 4), (3, 1), (1129217, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_1129217]

private theorem prime_67843667 : Nat.Prime 67843667 := by
  refine certifiedPrime 67843667 2 [(2, 1), (11, 1), (3083803, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_11, prime_3083803]

private theorem prime_73013179 : Nat.Prime 73013179 := by
  refine certifiedPrime 73013179 2 [(2, 1), (3, 1), (7, 1), (23, 1), (75583, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_7, prime_23, prime_75583]

private theorem prime_76052813 : Nat.Prime 76052813 := by
  refine certifiedPrime 76052813 2 [(2, 2), (11, 1), (23, 1), (223, 1), (337, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_11, prime_23, prime_223, prime_337]

private theorem prime_77631251 : Nat.Prime 77631251 := by
  refine certifiedPrime 77631251 10 [(2, 1), (5, 5), (12421, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_12421]

private theorem prime_77987561 : Nat.Prime 77987561 := by
  refine certifiedPrime 77987561 3 [(2, 3), (5, 1), (7, 1), (223, 1), (1249, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_7, prime_223, prime_1249]

private theorem prime_93118471 : Nat.Prime 93118471 := by
  refine certifiedPrime 93118471 3 [(2, 1), (3, 1), (5, 1), (3103949, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_3103949]

private theorem prime_153895103 : Nat.Prime 153895103 := by
  refine certifiedPrime 153895103 5 [(2, 1), (233, 1), (330247, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_233, prime_330247]

private theorem prime_169080529 : Nat.Prime 169080529 := by
  refine certifiedPrime 169080529 13 [(2, 4), (3, 1), (37, 1), (95203, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_37, prime_95203]

private theorem prime_189924991 : Nat.Prime 189924991 := by
  refine certifiedPrime 189924991 3 [(2, 1), (3, 1), (5, 1), (1999, 1), (3167, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_1999, prime_3167]

private theorem prime_204391937 : Nat.Prime 204391937 := by
  refine certifiedPrime 204391937 3 [(2, 9), (7, 2), (8147, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_7, prime_8147]

private theorem prime_311525761 : Nat.Prime 311525761 := by
  refine certifiedPrime 311525761 11 [(2, 7), (3, 1), (5, 1), (7, 1), (13, 1), (1783, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_7, prime_13, prime_1783]

private theorem prime_445402333 : Nat.Prime 445402333 := by
  refine certifiedPrime 445402333 2 [(2, 2), (3, 2), (19, 1), (67, 1), (9719, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_19, prime_67, prime_9719]

private theorem prime_678074857 : Nat.Prime 678074857 := by
  refine certifiedPrime 678074857 5 [(2, 3), (3, 1), (28253119, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_28253119]

private theorem prime_744874399 : Nat.Prime 744874399 := by
  refine certifiedPrime 744874399 6 [(2, 1), (3, 2), (41381911, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_41381911]

private theorem prime_960079541 : Nat.Prime 960079541 := by
  refine certifiedPrime 960079541 2 [(2, 2), (5, 1), (7, 2), (211, 1), (4643, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_7, prime_211, prime_4643]

private theorem prime_1107228049 : Nat.Prime 1107228049 := by
  refine certifiedPrime 1107228049 13 [(2, 4), (3, 1), (23067251, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_23067251]

private theorem prime_1245553961 : Nat.Prime 1245553961 := by
  refine certifiedPrime 1245553961 12 [(2, 3), (5, 1), (7, 1), (17, 1), (23, 1), (31, 1), (367, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_7, prime_17, prime_23, prime_31, prime_367]

private theorem prime_1621639963 : Nat.Prime 1621639963 := by
  refine certifiedPrime 1621639963 5 [(2, 1), (3, 2), (17, 1), (5299477, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_17, prime_5299477]

private theorem prime_1920159083 : Nat.Prime 1920159083 := by
  refine certifiedPrime 1920159083 2 [(2, 1), (960079541, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_960079541]

private theorem prime_2676613729 : Nat.Prime 2676613729 := by
  refine certifiedPrime 2676613729 7 [(2, 5), (3, 1), (4561, 1), (6113, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_4561, prime_6113]

private theorem prime_4981517113 : Nat.Prime 4981517113 := by
  refine certifiedPrime 4981517113 15 [(2, 3), (3, 1), (11, 1), (13, 1), (349, 1), (4159, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_11, prime_13, prime_349, prime_4159]

private theorem prime_7224935147 : Nat.Prime 7224935147 := by
  refine certifiedPrime 7224935147 2 [(2, 1), (11, 1), (13, 1), (25262011, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_11, prime_13, prime_25262011]

private theorem prime_9498113381 : Nat.Prime 9498113381 := by
  refine certifiedPrime 9498113381 2 [(2, 2), (5, 1), (7, 1), (67843667, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_7, prime_67843667]

private theorem prime_9510140749 : Nat.Prime 9510140749 := by
  refine certifiedPrime 9510140749 2 [(2, 2), (3, 1), (17, 1), (199, 1), (317, 1), (739, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_17, prime_199, prime_317, prime_739]

private theorem prime_11496246197 : Nat.Prime 11496246197 := by
  refine certifiedPrime 11496246197 2 [(2, 2), (113, 1), (25434173, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_113, prime_25434173]

private theorem prime_12726278729 : Nat.Prime 12726278729 := by
  refine certifiedPrime 12726278729 3 [(2, 3), (6869, 1), (231589, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_6869, prime_231589]

private theorem prime_19925868821 : Nat.Prime 19925868821 := by
  refine certifiedPrime 19925868821 2 [(2, 2), (5, 1), (11, 1), (13, 1), (349, 1), (19963, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_11, prime_13, prime_349, prime_19963]

private theorem prime_27945826877 : Nat.Prime 27945826877 := by
  refine certifiedPrime 27945826877 3 [(2, 2), (11, 1), (79, 1), (97, 1), (82883, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_11, prime_79, prime_97, prime_82883]

private theorem prime_32218990967 : Nat.Prime 32218990967 := by
  refine certifiedPrime 32218990967 5 [(2, 1), (173, 1), (93118471, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_173, prime_93118471]

private theorem prime_38040562997 : Nat.Prime 38040562997 := by
  refine certifiedPrime 38040562997 2 [(2, 2), (9510140749, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_9510140749]

private theorem prime_41902050353 : Nat.Prime 41902050353 := by
  refine certifiedPrime 41902050353 5 [(2, 4), (29, 1), (271, 1), (333233, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_29, prime_271, prime_333233]

private theorem prime_55812624011 : Nat.Prime 55812624011 := by
  refine certifiedPrime 55812624011 2 [(2, 1), (5, 1), (11, 1), (13, 1), (17, 1), (619, 1), (3709, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_11, prime_13, prime_17, prime_619, prime_3709]

private theorem prime_63502363319 : Nat.Prime 63502363319 := by
  refine certifiedPrime 63502363319 13 [(2, 1), (409, 1), (77631251, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_409, prime_77631251]

private theorem prime_69412794481 : Nat.Prime 69412794481 := by
  refine certifiedPrime 69412794481 17 [(2, 4), (3, 5), (5, 1), (1063, 1), (3359, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_1063, prime_3359]

private theorem prime_71226225017 : Nat.Prime 71226225017 := by
  refine certifiedPrime 71226225017 3 [(2, 3), (23, 1), (17957, 1), (21557, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_23, prime_17957, prime_21557]

private theorem prime_79684711261 : Nat.Prime 79684711261 := by
  refine certifiedPrime 79684711261 10 [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (43, 1), (211, 1), (1901, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_7, prime_11, prime_43, prime_211, prime_1901]

private theorem prime_94017046373 : Nat.Prime 94017046373 := by
  refine certifiedPrime 94017046373 2 [(2, 2), (41, 1), (5113, 1), (112121, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_41, prime_5113, prime_112121]

private theorem prime_130048832647 : Nat.Prime 130048832647 := by
  refine certifiedPrime 130048832647 5 [(2, 1), (3, 2), (7224935147, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_7224935147]

private theorem prime_318736449781 : Nat.Prime 318736449781 := by
  refine certifiedPrime 318736449781 14 [(2, 2), (3, 1), (5, 1), (7, 1), (19, 1), (1901, 1), (21011, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_7, prime_19, prime_1901, prime_21011]

private theorem prime_393293682673 : Nat.Prime 393293682673 := by
  refine certifiedPrime 393293682673 10 [(2, 4), (3, 1), (11, 1), (744874399, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_11, prime_744874399]

private theorem prime_1164785196749 : Nat.Prime 1164785196749 := by
  refine certifiedPrime 1164785196749 2 [(2, 2), (12637, 1), (23043151, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_12637, prime_23043151]

private theorem prime_1274925040313 : Nat.Prime 1274925040313 := by
  refine certifiedPrime 1274925040313 3 [(2, 3), (7, 1), (11, 1), (10369, 1), (199603, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_7, prime_11, prime_10369, prime_199603]

private theorem prime_1944776758387 : Nat.Prime 1944776758387 := by
  refine certifiedPrime 1944776758387 2 [(2, 1), (3, 1), (7, 1), (11, 1), (19, 1), (881, 1), (251477, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_7, prime_11, prime_19, prime_881, prime_251477]

private theorem prime_3348757440671 : Nat.Prime 3348757440671 := by
  refine certifiedPrime 3348757440671 11 [(2, 1), (5, 1), (31, 1), (26713, 1), (404389, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_31, prime_26713, prime_404389]

private theorem prime_5099665031161 : Nat.Prime 5099665031161 := by
  refine certifiedPrime 5099665031161 19 [(2, 3), (3, 1), (5, 1), (7, 1), (76039, 1), (79841, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_7, prime_76039, prime_79841]

private theorem prime_10649464655981 : Nat.Prime 10649464655981 := by
  refine certifiedPrime 10649464655981 2 [(2, 2), (5, 1), (10247, 1), (51963817, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_10247, prime_51963817]

private theorem prime_13604907718277 : Nat.Prime 13604907718277 := by
  refine certifiedPrime 13604907718277 2 [(2, 2), (7, 2), (69412794481, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_7, prime_69412794481]

private theorem prime_20398513217513 : Nat.Prime 20398513217513 := by
  refine certifiedPrime 20398513217513 3 [(2, 3), (97, 1), (8231, 1), (3193627, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_97, prime_8231, prime_3193627]

private theorem prime_74546252591869 : Nat.Prime 74546252591869 := by
  refine certifiedPrime 74546252591869 2 [(2, 2), (3, 2), (37, 1), (331, 1), (169080529, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_37, prime_331, prime_169080529]

private theorem prime_81593988997513 : Nat.Prime 81593988997513 := by
  refine certifiedPrime 81593988997513 5 [(2, 3), (3, 1), (47, 1), (373, 1), (1427, 1), (135899, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_47, prime_373, prime_1427, prime_135899]

private theorem prime_326375726049001 : Nat.Prime 326375726049001 := by
  refine certifiedPrime 326375726049001 7 [(2, 3), (3, 2), (5, 3), (29, 1), (881, 1), (1419389, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_29, prime_881, prime_1419389]

private theorem prime_389120864593007 : Nat.Prime 389120864593007 := by
  refine certifiedPrime 389120864593007 10 [(2, 1), (7, 1), (13, 1), (17, 1), (29221, 1), (4303969, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_7, prime_13, prime_17, prime_29221, prime_4303969]

private theorem prime_857281904806499 : Nat.Prime 857281904806499 := by
  refine certifiedPrime 857281904806499 2 [(2, 1), (31, 1), (41, 1), (89, 1), (1847, 1), (2051593, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_31, prime_41, prime_89, prime_1847, prime_2051593]

private theorem prime_1305502750902001 : Nat.Prime 1305502750902001 := by
  refine certifiedPrime 1305502750902001 17 [(2, 4), (3, 1), (5, 3), (7, 1), (29, 1), (881, 1), (1216619, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_7, prime_29, prime_881, prime_1216619]

private theorem prime_5222010288236041 : Nat.Prime 5222010288236041 := by
  refine certifiedPrime 5222010288236041 17 [(2, 3), (3, 2), (5, 1), (13, 2), (23, 1), (449, 1), (1237, 1), (6719, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_13, prime_23, prime_449, prime_1237, prime_6719]

private theorem prime_20888038495848481 : Nat.Prime 20888038495848481 := by
  refine certifiedPrime 20888038495848481 14 [(2, 5), (3, 1), (5, 1), (11, 1), (19, 1), (41, 1), (61, 1), (73, 1), (167, 1), (6829, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_11, prime_19, prime_41, prime_61, prime_73, prime_167, prime_6829]

private theorem prime_23725855960049281 : Nat.Prime 23725855960049281 := by
  refine certifiedPrime 23725855960049281 14 [(2, 7), (3, 1), (5, 1), (971, 1), (12726278729, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_971, prime_12726278729]

private theorem prime_83552138040821101 : Nat.Prime 83552138040821101 := by
  refine certifiedPrime 83552138040821101 10 [(2, 2), (3, 1), (5, 2), (7, 1), (19, 1), (194659, 1), (10757471, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_7, prime_19, prime_194659, prime_10757471]

private theorem prime_334208512102463501 : Nat.Prime 334208512102463501 := by
  refine certifiedPrime 334208512102463501 3 [(2, 2), (5, 3), (61, 1), (53611, 1), (204391937, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_61, prime_53611, prime_204391937]

private theorem prime_1336834036963905541 : Nat.Prime 1336834036963905541 := by
  refine certifiedPrime 1336834036963905541 7 [(2, 2), (3, 1), (5, 1), (839, 1), (5683, 1), (23977, 1), (194891, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_839, prime_5683, prime_23977, prime_194891]

private theorem prime_5347336079179931761 : Nat.Prime 5347336079179931761 := by
  refine certifiedPrime 5347336079179931761 13 [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (17, 1), (23, 1), (107, 1), (227, 1), (953, 1), (10657, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_7, prime_11, prime_17, prime_23, prime_107, prime_227, prime_953, prime_10657]

private theorem prime_21389344297098101281 : Nat.Prime 21389344297098101281 := by
  refine certifiedPrime 21389344297098101281 31 [(2, 5), (3, 2), (5, 1), (11, 1), (17, 1), (43, 1), (107, 1), (227, 1), (76052813, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_11, prime_17, prime_43, prime_107, prime_227, prime_76052813]

private theorem prime_85557376809040974241 : Nat.Prime 85557376809040974241 := by
  refine certifiedPrime 85557376809040974241 19 [(2, 5), (3, 1), (5, 1), (13, 1), (409, 1), (479, 1), (547, 1), (1949, 1), (65647, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_13, prime_409, prime_479, prime_547, prime_1949, prime_65647]

private theorem prime_342229505744920344361 : Nat.Prime 342229505744920344361 := by
  refine certifiedPrime 342229505744920344361 7 [(2, 3), (3, 1), (5, 1), (79, 1), (101, 1), (167, 1), (9817, 1), (11909, 1), (18307, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_79, prime_101, prime_167, prime_9817, prime_11909, prime_18307]

private theorem prime_1368918020729734968121 : Nat.Prime 1368918020729734968121 := by
  refine certifiedPrime 1368918020729734968121 7 [(2, 3), (3, 1), (5, 1), (613, 1), (757, 1), (8501, 1), (18793, 1), (153877, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_613, prime_757, prime_8501, prime_18793, prime_153877]

private theorem prime_5475672070675045470841 : Nat.Prime 5475672070675045470841 := by
  refine certifiedPrime 5475672070675045470841 38 [(2, 3), (3, 1), (5, 1), (7, 1), (17, 1), (1367, 1), (1822703, 1), (153895103, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_7, prime_17, prime_1367, prime_1822703, prime_153895103]

private theorem prime_21902688282490884543281 : Nat.Prime 21902688282490884543281 := by
  refine certifiedPrime 21902688282490884543281 3 [(2, 4), (5, 1), (17, 1), (19, 1), (29, 1), (153895103, 1), (189924991, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_17, prime_19, prime_29, prime_153895103, prime_189924991]

private theorem prime_87610753112801156287321 : Nat.Prime 87610753112801156287321 := by
  refine certifiedPrime 87610753112801156287321 7 [(2, 3), (3, 1), (5, 1), (71, 1), (1871, 1), (3607, 1), (31013, 1), (49130831, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_71, prime_1871, prime_3607, prime_31013, prime_49130831]

private theorem prime_350443012406833589057861 : Nat.Prime 350443012406833589057861 := by
  refine certifiedPrime 350443012406833589057861 2 [(2, 2), (5, 1), (109, 1), (2039, 1), (41058821, 1), (1920159083, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_109, prime_2039, prime_41058821, prime_1920159083]

private theorem prime_1401772049612264947748081 : Nat.Prime 1401772049612264947748081 := by
  refine certifiedPrime 1401772049612264947748081 3 [(2, 4), (5, 1), (17, 1), (31189, 1), (34327, 1), (197371, 1), (4877731, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_17, prime_31189, prime_34327, prime_197371, prime_4877731]

private theorem prime_5607088198238088072227813 : Nat.Prime 5607088198238088072227813 := by
  refine certifiedPrime 5607088198238088072227813 2 [(2, 2), (29, 1), (71, 1), (29387, 1), (58207, 1), (202577, 1), (1964719, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_29, prime_71, prime_29387, prime_58207, prime_202577, prime_1964719]

private theorem prime_22428352792892074654979141 : Nat.Prime 22428352792892074654979141 := by
  refine certifiedPrime 22428352792892074654979141 7 [(2, 2), (5, 1), (31, 1), (26713, 1), (404389, 1), (3348757440671, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_31, prime_26713, prime_404389, prime_3348757440671]

private theorem prime_89713411171019102399647441 : Nat.Prime 89713411171019102399647441 := by
  refine certifiedPrime 89713411171019102399647441 19 [(2, 4), (3, 1), (5, 1), (11, 1), (1367, 1), (445402333, 1), (55812624011, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_11, prime_1367, prime_445402333, prime_55812624011]

private theorem prime_358853644684049619539064481 : Nat.Prime 358853644684049619539064481 := by
  refine certifiedPrime 358853644684049619539064481 7 [(2, 5), (3, 1), (5, 1), (103, 1), (55812624011, 1), (130048832647, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_103, prime_55812624011, prime_130048832647]

private theorem prime_1435414578730465405417853513 : Nat.Prime 1435414578730465405417853513 := by
  refine certifiedPrime 1435414578730465405417853513 3 [(2, 3), (23, 1), (37, 1), (3823, 1), (5443, 1), (8699, 1), (1164785196749, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_23, prime_37, prime_3823, prime_5443, prime_8699, prime_1164785196749]

private theorem prime_5741658314920682859052304101 : Nat.Prime 5741658314920682859052304101 := by
  refine certifiedPrime 5741658314920682859052304101 2 [(2, 2), (3, 2), (5, 2), (17, 1), (43, 1), (6719, 1), (20411, 1), (3088307, 1), (20605733, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_17, prime_43, prime_6719, prime_20411, prime_3088307, prime_20605733]

private theorem prime_22966633259662799631922453513 : Nat.Prime 22966633259662799631922453513 := by
  refine certifiedPrime 22966633259662799631922453513 11 [(2, 3), (3, 3), (7, 1), (39509, 1), (43019, 1), (13179883, 1), (678074857, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_7, prime_39509, prime_43019, prime_13179883, prime_678074857]

private theorem prime_91866533038640482503879729113 : Nat.Prime 91866533038640482503879729113 := by
  refine certifiedPrime 91866533038640482503879729113 3 [(2, 3), (7, 1), (19, 1), (283, 1), (499, 1), (154493, 1), (54202417, 1), (73013179, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_7, prime_19, prime_283, prime_499, prime_154493, prime_54202417, prime_73013179]

private theorem prime_367466132154357039640270126981 : Nat.Prime 367466132154357039640270126981 := by
  refine certifiedPrime 367466132154357039640270126981 11 [(2, 2), (3, 1), (5, 1), (7, 1), (2909, 1), (5981, 1), (12101, 1), (15991, 1), (42683, 1), (6088337, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_7, prime_2909, prime_5981, prime_12101, prime_15991, prime_42683, prime_6088337]

private theorem prime_1469864528617320141041074887001 : Nat.Prime 1469864528617320141041074887001 := by
  refine certifiedPrime 1469864528617320141041074887001 7 [(2, 3), (3, 3), (5, 3), (63502363319, 1), (857281904806499, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_63502363319, prime_857281904806499]

private theorem prime_5879458114469201694229057350313 : Nat.Prime 5879458114469201694229057350313 := by
  refine certifiedPrime 5879458114469201694229057350313 5 [(2, 3), (3, 1), (23, 1), (53381, 1), (2676613729, 1), (74546252591869, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_23, prime_53381, prime_2676613729, prime_74546252591869]

private theorem prime_23517832457875606582249500325313 : Nat.Prime 23517832457875606582249500325313 := by
  refine certifiedPrime 23517832457875606582249500325313 3 [(2, 6), (131, 1), (8719, 1), (78901, 1), (10367639, 1), (393293682673, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_131, prime_8719, prime_78901, prime_10367639, prime_393293682673]

private theorem prime_94071329831502138282277986326921 : Nat.Prime 94071329831502138282277986326921 := by
  refine certifiedPrime 94071329831502138282277986326921 3 [(2, 3), (5, 1), (7, 1), (23, 1), (144413, 1), (9498113381, 1), (10649464655981, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_7, prime_23, prime_144413, prime_9498113381, prime_10649464655981]

private theorem prime_376285319326008361097965268658301 : Nat.Prime 376285319326008361097965268658301 := by
  refine certifiedPrime 376285319326008361097965268658301 6 [(2, 2), (3, 1), (5, 2), (19, 1), (29, 1), (181, 1), (677, 1), (16267, 1), (40865117, 1), (27945826877, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_19, prime_29, prime_181, prime_677, prime_16267, prime_40865117, prime_27945826877]

private theorem prime_1505141277304030317027472340631013 : Nat.Prime 1505141277304030317027472340631013 := by
  refine certifiedPrime 1505141277304030317027472340631013 2 [(2, 2), (3, 1), (61, 1), (2351, 1), (39119, 1), (11496246197, 1), (1944776758387, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_61, prime_2351, prime_39119, prime_11496246197, prime_1944776758387]

private theorem prime_6020565109216108648920250611300313 : Nat.Prime 6020565109216108648920250611300313 := by
  refine certifiedPrime 6020565109216108648920250611300313 7 [(2, 3), (3, 1), (47, 1), (12388153, 1), (1107228049, 1), (389120864593007, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_47, prime_12388153, prime_1107228049, prime_389120864593007]

private theorem prime_24082260436864419013725100682831321 : Nat.Prime 24082260436864419013725100682831321 := by
  refine certifiedPrime 24082260436864419013725100682831321 3 [(2, 3), (5, 1), (11, 1), (13, 1), (29, 1), (113, 1), (137, 1), (239, 1), (751, 1), (1621639963, 1), (32218990967, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_11, prime_13, prime_29, prime_113, prime_137, prime_239, prime_751, prime_1621639963, prime_32218990967]

private theorem prime_96329041747457658936695327555767481 : Nat.Prime 96329041747457658936695327555767481 := by
  refine certifiedPrime 96329041747457658936695327555767481 6 [(2, 3), (5, 1), (7, 1), (17, 1), (1151, 1), (2677, 1), (8913103, 1), (10345649, 1), (71226225017, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_7, prime_17, prime_1151, prime_2677, prime_8913103, prime_10345649, prime_71226225017]

private theorem prime_385316166989830624334644593439365313 : Nat.Prime 385316166989830624334644593439365313 := by
  refine certifiedPrime 385316166989830624334644593439365313 5 [(2, 6), (3, 1), (7, 1), (327347, 1), (549449, 1), (38040562997, 1), (41902050353, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_7, prime_327347, prime_549449, prime_38040562997, prime_41902050353]

private theorem prime_1541264667959322495582865032713814401 : Nat.Prime 1541264667959322495582865032713814401 := by
  refine certifiedPrime 1541264667959322495582865032713814401 3 [(2, 7), (5, 2), (29, 1), (89, 1), (327347, 1), (41902050353, 1), (13604907718277, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_5, prime_29, prime_89, prime_327347, prime_41902050353, prime_13604907718277]

private theorem prime_6165058671837289599585951783340250461 : Nat.Prime 6165058671837289599585951783340250461 := by
  refine certifiedPrime 6165058671837289599585951783340250461 6 [(2, 2), (3, 3), (5, 1), (17, 1), (37, 1), (79, 1), (103, 1), (94017046373, 1), (23725855960049281, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  simp [prime_2, prime_3, prime_5, prime_17, prime_37, prime_79, prime_103, prime_94017046373, prime_23725855960049281]

private def Covered (a b : ℕ) : Prop :=
  ∀ n : ℕ, a ≤ n → n < b →
    ∃ x y : ℕ, n < x ∧ n < y ∧ Nat.Prime (x ^ 2 + y ^ 2) ∧
      x ^ 2 + y ^ 2 ≤ 2 * (2 * n + 1) ^ 2

private theorem coverInterval {a t : ℕ} (ht : t ≤ 2 * a)
    (hp : Nat.Prime (t ^ 2 + (t + 1) ^ 2)) : Covered a t := by
  intro n han hnt
  refine ⟨t, t + 1, hnt, by omega, hp, ?_⟩
  have h₁ := Nat.pow_le_pow_left (by omega : t ≤ 2 * n + 1) 2
  have h₂ := Nat.pow_le_pow_left (by omega : t + 1 ≤ 2 * n + 1) 2
  omega

private theorem joinIntervals {a b c : ℕ} (hab : Covered a b) (hbc : Covered b c) :
    Covered a c := by
  intro n han hnc
  by_cases hnb : n < b
  · exact hab n han hnb
  · exact hbc n (by omega) hnc

end A263979Prime

open A263979Prime

theorem OMA.solution : OMA.R_oeis_a263979_R1.H1 := by
  have h1 : Covered 1 2 := coverInterval (a := 1) (t := 2) (by decide) prime_13
  have h2 : Covered 1 4 := joinIntervals h1
    (coverInterval (a := 2) (t := 4) (by decide) prime_41)
  have h3 : Covered 1 7 := joinIntervals h2
    (coverInterval (a := 4) (t := 7) (by decide) prime_113)
  have h4 : Covered 1 14 := joinIntervals h3
    (coverInterval (a := 7) (t := 14) (by decide) prime_421)
  have h5 : Covered 1 25 := joinIntervals h4
    (coverInterval (a := 14) (t := 25) (by decide) prime_1301)
  have h6 : Covered 1 50 := joinIntervals h5
    (coverInterval (a := 25) (t := 50) (by decide) prime_5101)
  have h7 : Covered 1 100 := joinIntervals h6
    (coverInterval (a := 50) (t := 100) (by decide) prime_20201)
  have h8 : Covered 1 199 := joinIntervals h7
    (coverInterval (a := 100) (t := 199) (by decide) prime_79601)
  have h9 : Covered 1 395 := joinIntervals h8
    (coverInterval (a := 199) (t := 395) (by decide) prime_312841)
  have h10 : Covered 1 784 := joinIntervals h9
    (coverInterval (a := 395) (t := 784) (by decide) prime_1230881)
  have h11 : Covered 1 1565 := joinIntervals h10
    (coverInterval (a := 784) (t := 1565) (by decide) prime_4901581)
  have h12 : Covered 1 3124 := joinIntervals h11
    (coverInterval (a := 1565) (t := 3124) (by decide) prime_19525001)
  have h13 : Covered 1 6244 := joinIntervals h12
    (coverInterval (a := 3124) (t := 6244) (by decide) prime_77987561)
  have h14 : Covered 1 12480 := joinIntervals h13
    (coverInterval (a := 6244) (t := 12480) (by decide) prime_311525761)
  have h15 : Covered 1 24955 := joinIntervals h14
    (coverInterval (a := 12480) (t := 24955) (by decide) prime_1245553961)
  have h16 : Covered 1 49907 := joinIntervals h15
    (coverInterval (a := 24955) (t := 49907) (by decide) prime_4981517113)
  have h17 : Covered 1 99814 := joinIntervals h16
    (coverInterval (a := 49907) (t := 99814) (by decide) prime_19925868821)
  have h18 : Covered 1 199605 := joinIntervals h17
    (coverInterval (a := 99814) (t := 199605) (by decide) prime_79684711261)
  have h19 : Covered 1 399209 := joinIntervals h18
    (coverInterval (a := 199605) (t := 399209) (by decide) prime_318736449781)
  have h20 : Covered 1 798412 := joinIntervals h19
    (coverInterval (a := 399209) (t := 798412) (by decide) prime_1274925040313)
  have h21 : Covered 1 1596819 := joinIntervals h20
    (coverInterval (a := 798412) (t := 1596819) (by decide) prime_5099665031161)
  have h22 : Covered 1 3193627 := joinIntervals h21
    (coverInterval (a := 1596819) (t := 3193627) (by decide) prime_20398513217513)
  have h23 : Covered 1 6387252 := joinIntervals h22
    (coverInterval (a := 3193627) (t := 6387252) (by decide) prime_81593988997513)
  have h24 : Covered 1 12774500 := joinIntervals h23
    (coverInterval (a := 6387252) (t := 12774500) (by decide) prime_326375726049001)
  have h25 : Covered 1 25548999 := joinIntervals h24
    (coverInterval (a := 12774500) (t := 25548999) (by decide) prime_1305502750902001)
  have h26 : Covered 1 51097995 := joinIntervals h25
    (coverInterval (a := 25548999) (t := 51097995) (by decide) prime_5222010288236041)
  have h27 : Covered 1 102195984 := joinIntervals h26
    (coverInterval (a := 51097995) (t := 102195984) (by decide) prime_20888038495848481)
  have h28 : Covered 1 204391949 := joinIntervals h27
    (coverInterval (a := 102195984) (t := 204391949) (by decide) prime_83552138040821101)
  have h29 : Covered 1 408783874 := joinIntervals h28
    (coverInterval (a := 204391949) (t := 408783874) (by decide) prime_334208512102463501)
  have h30 : Covered 1 817567745 := joinIntervals h29
    (coverInterval (a := 408783874) (t := 817567745) (by decide) prime_1336834036963905541)
  have h31 : Covered 1 1635135480 := joinIntervals h30
    (coverInterval (a := 817567745) (t := 1635135480) (by decide) prime_5347336079179931761)
  have h32 : Covered 1 3270270959 := joinIntervals h31
    (coverInterval (a := 1635135480) (t := 3270270959) (by decide) prime_21389344297098101281)
  have h33 : Covered 1 6540541904 := joinIntervals h32
    (coverInterval (a := 3270270959) (t := 6540541904) (by decide) prime_85557376809040974241)
  have h34 : Covered 1 13081083780 := joinIntervals h33
    (coverInterval (a := 6540541904) (t := 13081083780) (by decide) prime_342229505744920344361)
  have h35 : Covered 1 26162167539 := joinIntervals h34
    (coverInterval (a := 13081083780) (t := 26162167539) (by decide) prime_1368918020729734968121)
  have h36 : Covered 1 52324335020 := joinIntervals h35
    (coverInterval (a := 26162167539) (t := 52324335020) (by decide) prime_5475672070675045470841)
  have h37 : Covered 1 104648670040 := joinIntervals h36
    (coverInterval (a := 52324335020) (t := 104648670040) (by decide) prime_21902688282490884543281)
  have h38 : Covered 1 209297340060 := joinIntervals h37
    (coverInterval (a := 104648670040) (t := 209297340060) (by decide) prime_87610753112801156287321)
  have h39 : Covered 1 418594680094 := joinIntervals h38
    (coverInterval (a := 209297340060) (t := 418594680094) (by decide) prime_350443012406833589057861)
  have h40 : Covered 1 837189360184 := joinIntervals h39
    (coverInterval (a := 418594680094) (t := 837189360184) (by decide) prime_1401772049612264947748081)
  have h41 : Covered 1 1674378720337 := joinIntervals h40
    (coverInterval (a := 837189360184) (t := 1674378720337) (by decide) prime_5607088198238088072227813)
  have h42 : Covered 1 3348757440670 := joinIntervals h41
    (coverInterval (a := 1674378720337) (t := 3348757440670) (by decide) prime_22428352792892074654979141)
  have h43 : Covered 1 6697514881320 := joinIntervals h42
    (coverInterval (a := 3348757440670) (t := 6697514881320) (by decide) prime_89713411171019102399647441)
  have h44 : Covered 1 13395029762640 := joinIntervals h43
    (coverInterval (a := 6697514881320) (t := 13395029762640) (by decide) prime_358853644684049619539064481)
  have h45 : Covered 1 26790059525227 := joinIntervals h44
    (coverInterval (a := 13395029762640) (t := 26790059525227) (by decide) prime_1435414578730465405417853513)
  have h46 : Covered 1 53580119050449 := joinIntervals h45
    (coverInterval (a := 26790059525227) (t := 53580119050449) (by decide) prime_5741658314920682859052304101)
  have h47 : Covered 1 107160238100852 := joinIntervals h46
    (coverInterval (a := 53580119050449) (t := 107160238100852) (by decide) prime_22966633259662799631922453513)
  have h48 : Covered 1 214320476201692 := joinIntervals h47
    (coverInterval (a := 107160238100852) (t := 214320476201692) (by decide) prime_91866533038640482503879729113)
  have h49 : Covered 1 428640952403265 := joinIntervals h48
    (coverInterval (a := 214320476201692) (t := 428640952403265) (by decide) prime_367466132154357039640270126981)
  have h50 : Covered 1 857281904806499 := joinIntervals h49
    (coverInterval (a := 428640952403265) (t := 857281904806499) (by decide) prime_1469864528617320141041074887001)
  have h51 : Covered 1 1714563809612987 := joinIntervals h50
    (coverInterval (a := 857281904806499) (t := 1714563809612987) (by decide) prime_5879458114469201694229057350313)
  have h52 : Covered 1 3429127619225887 := joinIntervals h51
    (coverInterval (a := 1714563809612987) (t := 3429127619225887) (by decide) prime_23517832457875606582249500325313)
  have h53 : Covered 1 6858255238451764 := joinIntervals h52
    (coverInterval (a := 3429127619225887) (t := 6858255238451764) (by decide) prime_94071329831502138282277986326921)
  have h54 : Covered 1 13716510476903525 := joinIntervals h53
    (coverInterval (a := 6858255238451764) (t := 13716510476903525) (by decide) prime_376285319326008361097965268658301)
  have h55 : Covered 1 27433020953807022 := joinIntervals h54
    (coverInterval (a := 13716510476903525) (t := 27433020953807022) (by decide) prime_1505141277304030317027472340631013)
  have h56 : Covered 1 54866041907613987 := joinIntervals h55
    (coverInterval (a := 27433020953807022) (t := 54866041907613987) (by decide) prime_6020565109216108648920250611300313)
  have h57 : Covered 1 109732083815227939 := joinIntervals h56
    (coverInterval (a := 54866041907613987) (t := 109732083815227939) (by decide) prime_24082260436864419013725100682831321)
  have h58 : Covered 1 219464167630455859 := joinIntervals h57
    (coverInterval (a := 109732083815227939) (t := 219464167630455859) (by decide) prime_96329041747457658936695327555767481)
  have h59 : Covered 1 438928335260911712 := joinIntervals h58
    (coverInterval (a := 219464167630455859) (t := 438928335260911712) (by decide) prime_385316166989830624334644593439365313)
  have h60 : Covered 1 877856670521823424 := joinIntervals h59
    (coverInterval (a := 438928335260911712) (t := 877856670521823424) (by decide) prime_1541264667959322495582865032713814401)
  have h61 : Covered 1 1755713341043646794 := joinIntervals h60
    (coverInterval (a := 877856670521823424) (t := 1755713341043646794) (by decide) prime_6165058671837289599585951783340250461)
  intro n hn
  by_cases hn0 : n = 0
  · subst n
    exact ⟨1, 1, by decide, by decide, prime_2, by decide⟩
  exact h61 n (by omega) (by omega)