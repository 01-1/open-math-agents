import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R3_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H1.R3.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H1.R3.H2.R1
-- Credit: @ChristFollower873461

/-!
# Unitary perfect numbers with at most thirteen factors of two

Write a unitary perfect number as `n = 2 ^ a * q₁ ⋯ q_k` with its odd unitary prime-power parts
`q_i`. They are pairwise coprime prime powers, at least `3`, and
`(∏ (1 + q_i)) * (2 ^ a + 1) = (2 * 2 ^ a) * ∏ q_i`.
For `a < 5` the classification is in the reduction of the problem. For `5 ≤ a ≤ 13` a certified
kernel enumeration of the sorted odd parts, with the power of two fixed first, shows that the only
solution is `87360`. The enumeration uses: the 2-adic budget (every `1 + q_i` is even, so with `r`
parts left the reduced denominator of the running ratio times `2 ^ r` must be odd); the
coprimality of the reduced denominator of the running ratio to the chosen parts; the linear
equation for the last part; and a demand rule: the reduced denominator `d` divides the product of
the `r` remaining prime-power parts, so at most `r` primes divide `d`, and when `r` primes below
`10000` divide `d` every remaining part is a power of one of them.

The fuel loop and the reduced-denominator lemma follow the certified search in the merged proof
of the step Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R2.H1 (pull request 52887).
-/

namespace OMA.W9Exp2

theorem stop_false (k N D q x : ℕ) (hq : 1 ≤ q) (hqx : q ≤ x)
    (hx : N * x ^ k ≤ (x + 1) ^ k * D) : Nat.blt ((q + 1) ^ k * D) (N * q ^ k) = false := by
  cases hh : Nat.blt ((q + 1) ^ k * D) (N * q ^ k)
  · rfl
  · exfalso
    rw [Nat.blt_eq] at hh
    have h1 : (x + 1) ^ k * q ^ k ≤ (q + 1) ^ k * x ^ k := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left (by nlinarith) k
    have hxk : 0 < x ^ k := Nat.pow_pos (by omega)
    have e1 : N * x ^ k * q ^ k ≤ (x + 1) ^ k * D * q ^ k := Nat.mul_le_mul_right _ hx
    have e2 : (x + 1) ^ k * D * q ^ k ≤ (q + 1) ^ k * D * x ^ k := by
      calc (x + 1) ^ k * D * q ^ k = ((x + 1) ^ k * q ^ k) * D := by ring
        _ ≤ ((q + 1) ^ k * x ^ k) * D := Nat.mul_le_mul_right _ h1
        _ = (q + 1) ^ k * D * x ^ k := by ring
    have e3 : (q + 1) ^ k * D * x ^ k < N * q ^ k * x ^ k :=
      Nat.mul_lt_mul_of_pos_right hh hxk
    have e4 : N * x ^ k * q ^ k = N * q ^ k * x ^ k := by ring
    omega

/-- Loop over `q = top - n` for `n = fuel - 1, ..., 0`, so `q` increases by one each step: stops
with `true` once `(q + 1) ^ k * D < N * q ^ k`, otherwise requires `f q`. The current `q` is
computed from the fuel counter, which keeps every step of the kernel evaluation small. -/
def lpT (k N D : ℕ) (f : ℕ → Bool) (top : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) false
    (fun n ih => cond (Nat.blt ((top - n + 1) ^ k * D) (N * (top - n) ^ k)) true
      (f (top - n) && ih))

theorem lpT_succ (k N D : ℕ) (f : ℕ → Bool) (top n : ℕ) :
    lpT k N D f top (n + 1) =
      cond (Nat.blt ((top - n + 1) ^ k * D) (N * (top - n) ^ k)) true
        (f (top - n) && lpT k N D f top n) := rfl

theorem lpT_sound (k N D : ℕ) (f : ℕ → Bool) (top : ℕ) : ∀ fuel,
    lpT k N D f top fuel = true → fuel ≤ top →
    ∀ x, top + 1 - fuel ≤ x → N * x ^ k ≤ (x + 1) ^ k * D → f x = true := by
  intro fuel
  induction fuel with
  | zero => intro h; exact absurd h (by simp [lpT])
  | succ n ih =>
    intro h hle x hqx hx
    rw [lpT_succ] at h
    have hq1 : 1 ≤ top - n := by omega
    have hqx' : top - n ≤ x := by omega
    rw [stop_false k N D (top - n) x hq1 hqx' hx, cond_false, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hqx' with heq | hlt
    · rw [← heq]
      exact h.1
    · exact ih h.2 (by omega) x (by omega) hx

/-- Loop over `q = m, m + 1, ...` with fuel. -/
def lp (k N D : ℕ) (f : ℕ → Bool) (fuel : ℕ) (m : ℕ) : Bool :=
  lpT k N D f (m + fuel - 1) fuel

theorem lp_sound (k N D : ℕ) (f : ℕ → Bool) : ∀ fuel q,
    lp k N D f fuel q = true → 1 ≤ q →
    ∀ x, q ≤ x → N * x ^ k ≤ (x + 1) ^ k * D → f x = true := by
  intro fuel q h hq x hqx hx
  unfold lp at h
  exact lpT_sound k N D f (q + fuel - 1) fuel h (by omega) x (by omega) hx

theorem blt_true {a b : ℕ} (h : a < b) : Nat.blt a b = true := by
  rw [Nat.blt_eq]; exact h

/-- If `R1 * D = N * R0`, the reduced denominator `D / gcd D N` divides `R0`. -/
theorem red_dvd (D N R0 R1 : ℕ) (hD : 0 < D) (h : R1 * D = N * R0) :
    D / Nat.gcd D N ∣ R0 := by
  have hg : 0 < Nat.gcd D N := Nat.gcd_pos_of_pos_left N hD
  have h1 : Nat.Coprime (D / Nat.gcd D N) (N / Nat.gcd D N) := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left D N
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right D N
  have hda : D / Nat.gcd D N = a :=
    Nat.div_eq_of_eq_mul_left hg (by rw [Nat.mul_comm]; exact ha)
  have hdb : N / Nat.gcd D N = b :=
    Nat.div_eq_of_eq_mul_left hg (by rw [Nat.mul_comm]; exact hb)
  rw [hda, hdb] at h1
  rw [hda]
  have h2 : Nat.gcd D N * (b * R0) = Nat.gcd D N * (a * R1) := by
    calc Nat.gcd D N * (b * R0) = (Nat.gcd D N * b) * R0 := by ring
      _ = N * R0 := by rw [← hb]
      _ = R1 * D := h.symm
      _ = R1 * (Nat.gcd D N * a) := by rw [← ha]
      _ = Nat.gcd D N * (a * R1) := by ring
  have h3 : b * R0 = a * R1 := Nat.eq_of_mul_eq_mul_left hg h2
  have h4 : a ∣ b * R0 := ⟨R1, h3⟩
  exact h1.dvd_of_dvd_mul_left h4

/-- Last part `e = D / (N - D)`, from the linear equation `(1 + e) D = N e`: fails only if it is
at least `m`, coprime to `P`, and the full product `P * e` is not `X`. -/
def last (X P m N D : ℕ) : Bool :=
  cond (Nat.blt D N && Nat.beq (D % (N - D)) 0 && Nat.ble m (D / (N - D)) &&
      Nat.beq (Nat.gcd (D / (N - D)) P) 1)
    (Nat.beq (P * (D / (N - D))) X) true

theorem last_sound (X P m N D : ℕ) (hL : last X P m N D = true) (hD : 0 < D) (e : ℕ)
    (hme : m ≤ e) (h : (1 + e) * D = N * e) (hc : Nat.Coprime e P) : P * e = X := by
  have hND : D < N := by nlinarith
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hND
  have hs : D + s + 1 - D = s + 1 := by omega
  have hDe : D = (s + 1) * e := by nlinarith
  have hdiv : D / (s + 1) = e := by rw [hDe]; exact Nat.mul_div_cancel_left e (by omega)
  have hmod : D % (s + 1) = 0 := by rw [hDe]; exact Nat.mul_mod_right _ _
  have hc' : Nat.gcd e P = 1 := hc
  unfold last at hL
  rw [hs, hdiv, hmod, blt_true hND, Nat.ble_eq_true_of_le hme, hc'] at hL
  have hfin : Nat.beq (P * e) X = true := by simpa using hL
  exact Nat.eq_of_beq_eq_true hfin

/-- Loop over `q, s * q, s ^ 2 * q, ...` with fuel: stops with `true` once
`(q + 1) ^ k * D < N * q ^ k`, otherwise requires `f q`. -/
def gl (k N D s : ℕ) (f : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih q => cond (Nat.blt ((q + 1) ^ k * D) (N * q ^ k)) true (f q && ih (s * q))) fuel

theorem gl_succ (k N D s : ℕ) (f : ℕ → Bool) (fuel q : ℕ) :
    gl k N D s f (fuel + 1) q =
      cond (Nat.blt ((q + 1) ^ k * D) (N * q ^ k)) true (f q && gl k N D s f fuel (s * q)) := rfl

theorem gl_sound (k N D s : ℕ) (f : ℕ → Bool) (hs : 1 ≤ s) : ∀ fuel q,
    gl k N D s f fuel q = true → 1 ≤ q →
    ∀ j, N * (q * s ^ j) ^ k ≤ (q * s ^ j + 1) ^ k * D → f (q * s ^ j) = true := by
  intro fuel
  induction fuel with
  | zero => intro q h; exact absurd h (by simp [gl])
  | succ fuel ih =>
    intro q h hq j hx
    rw [gl_succ] at h
    have hqx : q ≤ q * s ^ j := Nat.le_mul_of_pos_right q (Nat.pow_pos (by omega))
    rw [stop_false k N D q (q * s ^ j) hq hqx hx, cond_false, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have e : s * q * s ^ j = q * s ^ (j + 1) := by ring
      have h2 := ih (s * q) h.2 (Nat.mul_pos (by omega) (by omega)) j (by rw [e]; exact hx)
      rw [e] at h2
      exact h2

/-- Trial-division primality test for numbers below `10000`. -/
def isP (p : ℕ) : Bool :=
  Nat.ble 2 p && Nat.blt p 10000 &&
    (List.range 100).all (fun m => Nat.blt m 2 || Nat.blt p (m * m) || !(Nat.beq (p % m) 0))

theorem isP_sound (p : ℕ) (h : isP p = true) : p.Prime := by
  unfold isP at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h2, hlt⟩, hall⟩ := h
  have h2' : 2 ≤ p := Nat.le_of_ble_eq_true h2
  have hlt' : p < 10000 := by
    rw [Nat.blt_eq] at hlt
    exact hlt
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2', fun m hm2 hms hdvd => ?_⟩
  have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
  have hm100 : m < 100 := by
    by_contra hc
    have hc' : 100 ≤ m := by omega
    have hsq := Nat.mul_le_mul hc' hc'
    omega
  have hchk := hall m (List.mem_range.mpr hm100)
  have hb1 : Nat.blt m 2 = false := by
    cases hh : Nat.blt m 2
    · rfl
    · rw [Nat.blt_eq] at hh; omega
  have hb2 : Nat.blt p (m * m) = false := by
    cases hh : Nat.blt p (m * m)
    · rfl
    · rw [Nat.blt_eq] at hh; omega
  have hmod : p % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [hb1, hb2, hmod] at hchk
  simp at hchk

/-- The odd primes below `10000`. -/
def PL : List ℕ := [
    3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
    71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
    163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
    263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
    373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467,
    479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599,
    601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709,
    719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829,
    839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967,
    971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087,
    1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217,
    1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327,
    1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483,
    1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607,
    1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741,
    1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879,
    1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027,
    2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153,
    2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309,
    2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437,
    2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609,
    2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719,
    2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857,
    2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019,
    3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187,
    3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329,
    3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469,
    3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613,
    3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761,
    3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911,
    3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051,
    4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217,
    4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357,
    4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517,
    4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663,
    4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817,
    4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987,
    4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119,
    5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303,
    5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449,
    5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623,
    5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749,
    5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881,
    5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079,
    6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229,
    6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361,
    6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553,
    6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703,
    6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863,
    6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001,
    7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193,
    7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351,
    7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537,
    7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673,
    7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841,
    7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011,
    8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179,
    8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329,
    8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527,
    8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681,
    8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821,
    8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999,
    9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157,
    9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319,
    9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461,
    9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629,
    9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787,
    9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931,
    9941, 9949, 9967, 9973]

theorem PL_isP : PL.all isP = true := by decide +kernel

/-- Strictly increasing above `lo`. -/
def incrFrom (lo : ℕ) : List ℕ → Bool
  | [] => true
  | a :: l => Nat.blt lo a && incrFrom a l

theorem incrFrom_spec : ∀ (l : List ℕ) (lo : ℕ), incrFrom lo l = true →
    (∀ x ∈ l, lo < x) ∧ l.Nodup := by
  intro l
  induction l with
  | nil =>
    intro lo _
    exact ⟨fun x hx => by simp at hx, List.nodup_nil⟩
  | cons a l ih =>
    intro lo h
    simp only [incrFrom, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hlo : lo < a := by
      rw [Nat.blt_eq] at h1
      exact h1
    obtain ⟨hall, hnd⟩ := ih a h2
    refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨fun hmem => ?_, hnd⟩⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hlo
      · exact lt_trans hlo (hall x hx')
    · exact lt_irrefl a (hall a hmem)

theorem PL_incr : incrFrom 0 PL = true := by decide +kernel

theorem PL_nodup : PL.Nodup := (incrFrom_spec PL 0 PL_incr).2

/-- The odd primes below `10000` dividing `d`. -/
def units (d : ℕ) : List ℕ := PL.filter (fun p => Nat.beq (d % p) 0)

theorem units_spec (d p : ℕ) (hp : p ∈ units d) : p.Prime ∧ p ∣ d := by
  unfold units at hp
  rw [List.mem_filter] at hp
  obtain ⟨hmem, hb⟩ := hp
  have hall := PL_isP
  rw [List.all_eq_true] at hall
  exact ⟨isP_sound p (hall p hmem), Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)⟩

theorem units_nodup (d : ℕ) : (units d).Nodup :=
  List.Nodup.filter _ PL_nodup

theorem card_primeFactors_prod (S : Finset ℕ) (hpp : ∀ x ∈ S, IsPrimePow x)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y) :
    (∏ x ∈ S, x).primeFactors.card = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcop : Nat.Coprime a (∏ x ∈ s, x) :=
      Nat.coprime_prod_right_iff.mpr (fun y hy =>
        hpair a (Finset.mem_insert_self a s) y (Finset.mem_insert_of_mem hy)
          (fun h => ha (h ▸ hy)))
    have ih' := ih (fun x hx => hpp x (Finset.mem_insert_of_mem hx))
      (fun x hx y hy hxy =>
        hpair x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
    obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff a).mp (hpp a (Finset.mem_insert_self a s))
    have ha1 : a.primeFactors.card = 1 := by
      rw [← hpk, Nat.primeFactors_prime_pow hk.ne' hp, Finset.card_singleton]
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.Coprime.primeFactors_mul hcop,
      Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hcop), ih', ha1]
    omega

/-- The demand rule: distinct primes dividing a divisor `d` of the product of `S.card` pairwise
coprime prime powers are at most `S.card` many, and if there are `S.card` of them every part is
a power of one of them. -/
theorem demand (S : Finset ℕ) (hpp : ∀ x ∈ S, IsPrimePow x)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y) (hpos : ∀ x ∈ S, 0 < x)
    (d : ℕ) (hd : d ∣ ∏ x ∈ S, x) (L : List ℕ) (hL : L.Nodup)
    (hLp : ∀ p ∈ L, p.Prime ∧ p ∣ d) :
    L.length ≤ S.card ∧ (L.length = S.card → ∀ x ∈ S, ∃ p ∈ L, ∃ k : ℕ, x = p ^ k) := by
  classical
  have hprod0 : (∏ x ∈ S, x) ≠ 0 := (Finset.prod_pos hpos).ne'
  have hsub : L.toFinset ⊆ (∏ x ∈ S, x).primeFactors := by
    intro p hp
    rw [List.mem_toFinset] at hp
    exact Nat.mem_primeFactors.mpr ⟨(hLp p hp).1, (hLp p hp).2.trans hd, hprod0⟩
  have hcardL : L.toFinset.card = L.length := List.toFinset_card_of_nodup hL
  have hcard := card_primeFactors_prod S hpp hpair
  have hle : L.toFinset.card ≤ (∏ x ∈ S, x).primeFactors.card := Finset.card_le_card hsub
  refine ⟨by omega, fun heq x hx => ?_⟩
  have hEq : L.toFinset = (∏ x ∈ S, x).primeFactors :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff x).mp (hpp x hx)
  have hpx : p ∣ x := by
    rw [← hpk]
    exact dvd_pow_self p hk.ne'
  have hpmem : p ∈ (∏ y ∈ S, y).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpx.trans (Finset.dvd_prod_of_mem (fun y => y) hx), hprod0⟩
  rw [← hEq, List.mem_toFinset] at hpmem
  exact ⟨p, hpmem, k, hpk.symm⟩

/-- The search with `r` odd prime-power parts left, all at least `m` and coprime to `P`, whose
shifted product over their product must equal `N / D`. It returns `true` when every solution has
full product `X`. -/
def srch (X : ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
    (fun P _ N D => cond (Nat.beq N D) (Nat.beq P X) true)
    (fun r ih P m N D =>
      cond (Nat.ble N D) true
        (cond (Nat.beq (D * 2 ^ (r + 1) / Nat.gcd (D * 2 ^ (r + 1)) N % 2) 0) true
          (cond (Nat.beq r 0) (last X P m N D)
            (cond (Nat.ble (r + 1) 5)
              (cond (Nat.blt (r + 1) (units (D / Nat.gcd D N)).length) true
                (cond (Nat.beq (units (D / Nat.gcd D N)).length (r + 1))
                  ((units (D / Nat.gcd D N)).all (fun s =>
                    gl (r + 1) N D s (fun q =>
                      cond (Nat.ble m q && (Nat.beq (Nat.gcd q P) 1 &&
                          Nat.beq (Nat.gcd (D * (q + 1) / Nat.gcd (D * (q + 1)) (N * q)) (P * q)) 1))
                        (ih (P * q) (q + 1) (N * q) (D * (q + 1))) true) 400 s))
                  (lp (r + 1) N D (fun q =>
                    cond (Nat.beq (Nat.gcd q P) 1 &&
                        Nat.beq (Nat.gcd (D * (q + 1) / Nat.gcd (D * (q + 1)) (N * q)) (P * q)) 1)
                      (ih (P * q) (q + 1) (N * q) (D * (q + 1))) true) 40000 m)))
              (lp (r + 1) N D (fun q =>
                cond (Nat.beq (Nat.gcd q P) 1 &&
                    Nat.beq (Nat.gcd (D * (q + 1) / Nat.gcd (D * (q + 1)) (N * q)) (P * q)) 1)
                  (ih (P * q) (q + 1) (N * q) (D * (q + 1))) true) 40000 m))))) r

theorem srch_zero (X P m N D : ℕ) :
    srch X 0 P m N D = cond (Nat.beq N D) (Nat.beq P X) true := rfl

theorem srch_succ (X r P m N D : ℕ) :
    srch X (r + 1) P m N D =
      cond (Nat.ble N D) true
        (cond (Nat.beq (D * 2 ^ (r + 1) / Nat.gcd (D * 2 ^ (r + 1)) N % 2) 0) true
          (cond (Nat.beq r 0) (last X P m N D)
            (cond (Nat.ble (r + 1) 5)
              (cond (Nat.blt (r + 1) (units (D / Nat.gcd D N)).length) true
                (cond (Nat.beq (units (D / Nat.gcd D N)).length (r + 1))
                  ((units (D / Nat.gcd D N)).all (fun s =>
                    gl (r + 1) N D s (fun q =>
                      cond (Nat.ble m q && (Nat.beq (Nat.gcd q P) 1 &&
                          Nat.beq (Nat.gcd (D * (q + 1) / Nat.gcd (D * (q + 1)) (N * q)) (P * q)) 1))
                        (srch X r (P * q) (q + 1) (N * q) (D * (q + 1))) true) 400 s))
                  (lp (r + 1) N D (fun q =>
                    cond (Nat.beq (Nat.gcd q P) 1 &&
                        Nat.beq (Nat.gcd (D * (q + 1) / Nat.gcd (D * (q + 1)) (N * q)) (P * q)) 1)
                      (srch X r (P * q) (q + 1) (N * q) (D * (q + 1))) true) 40000 m)))
              (lp (r + 1) N D (fun q =>
                cond (Nat.beq (Nat.gcd q P) 1 &&
                    Nat.beq (Nat.gcd (D * (q + 1) / Nat.gcd (D * (q + 1)) (N * q)) (P * q)) 1)
                  (srch X r (P * q) (q + 1) (N * q) (D * (q + 1))) true) 40000 m)))) := rfl

theorem ratio_le (S : Finset ℕ) (x : ℕ) (hx : ∀ y ∈ S, x ≤ y) :
    (∏ y ∈ S, (1 + y)) * x ^ S.card ≤ (1 + x) ^ S.card * ∏ y ∈ S, y := by
  have h : ∀ y ∈ S, (1 + y) * x ≤ (1 + x) * y := fun y hy => by nlinarith [hx y hy]
  calc (∏ y ∈ S, (1 + y)) * x ^ S.card = ∏ y ∈ S, ((1 + y) * x) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ ∏ y ∈ S, ((1 + x) * y) := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) h
    _ = (1 + x) ^ S.card * ∏ y ∈ S, y := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]

theorem srch_sound (X : ℕ) : ∀ (r P m N D : ℕ), srch X r P m N D = true → 0 < D → 1 ≤ m →
    ∀ S : Finset ℕ, S.card = r → (∀ x ∈ S, m ≤ x) → (∀ x ∈ S, x % 2 = 1) →
      (∀ x ∈ S, Nat.Coprime x P) → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y) →
      (∀ x ∈ S, IsPrimePow x) →
      (∏ x ∈ S, (1 + x)) * D = N * ∏ x ∈ S, x → P * ∏ x ∈ S, x = X := by
  intro r
  induction r with
  | zero =>
    intro P m N D h hD hm S hcard _ _ _ _ _ heq
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    simp only [Finset.prod_empty, one_mul, mul_one] at heq ⊢
    rw [srch_zero, ← heq] at h
    have hb : Nat.beq D D = true := Nat.beq_refl D
    rw [hb, cond_true] at h
    exact Nat.eq_of_beq_eq_true h
  | succ r ih =>
    intro P m N D h hD hm S hcard hmS hodd hcopP hpair hpp heq
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hposS : ∀ x ∈ S, 0 < x := fun x hx => by
      have := hmS x hx
      omega
    have hprod_pos : 0 < ∏ x ∈ S, x := Finset.prod_pos hposS
    have hND : D < N := by
      by_contra hcon
      have hle : N ≤ D := by omega
      have h1 : ∏ x ∈ S, x < ∏ x ∈ S, (1 + x) :=
        Finset.prod_lt_prod_of_nonempty hposS (fun x _ => by omega) hne
      have h2 : N * ∏ x ∈ S, x ≤ D * ∏ x ∈ S, x := Nat.mul_le_mul_right _ hle
      have h3 : D * ∏ x ∈ S, x < D * ∏ x ∈ S, (1 + x) := Nat.mul_lt_mul_of_pos_left h1 hD
      have h4 : (∏ x ∈ S, (1 + x)) * D = D * ∏ x ∈ S, (1 + x) := Nat.mul_comm _ _
      omega
    rw [srch_succ] at h
    have hble : Nat.ble N D = false := by
      cases hh : Nat.ble N D
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hh) (by omega)
    rw [hble, cond_false] at h
    have h2pow : 2 ^ (r + 1) ∣ ∏ x ∈ S, (1 + x) := by
      have h2c : ∏ _x ∈ S, 2 ∣ ∏ x ∈ S, (1 + x) :=
        Finset.prod_dvd_prod_of_dvd _ _ (fun x hx => by
          have := hodd x hx
          omega)
      rwa [Finset.prod_const, hcard] at h2c
    obtain ⟨M, hM⟩ := h2pow
    have hoddprod : (∏ x ∈ S, x) % 2 = 1 :=
      Finset.prod_induction (fun x => x) (fun n => n % 2 = 1)
        (fun a b (ha : a % 2 = 1) (hb : b % 2 = 1) => show (a * b) % 2 = 1 by
          rw [Nat.mul_mod, ha, hb])
        (show 1 % 2 = 1 by rfl) (fun x hx => hodd x hx)
    have hV : D * 2 ^ (r + 1) / Nat.gcd (D * 2 ^ (r + 1)) N ∣ ∏ x ∈ S, x :=
      red_dvd (D * 2 ^ (r + 1)) N (∏ x ∈ S, x) M (Nat.mul_pos hD (by positivity)) (by
        rw [← heq, hM]
        ring)
    have hVodd : D * 2 ^ (r + 1) / Nat.gcd (D * 2 ^ (r + 1)) N % 2 = 1 := by
      obtain ⟨c, hc⟩ := hV
      rw [hc, Nat.mul_mod] at hoddprod
      rcases Nat.mod_two_eq_zero_or_one (D * 2 ^ (r + 1) / Nat.gcd (D * 2 ^ (r + 1)) N) with
        h0 | h1
      · rw [h0] at hoddprod
        simp at hoddprod
      · exact h1
    have hbV : Nat.beq (D * 2 ^ (r + 1) / Nat.gcd (D * 2 ^ (r + 1)) N % 2) 0 = false := by
      rw [hVodd]
      rfl
    rw [hbV, cond_false] at h
    obtain ⟨x, hxS, hxmin⟩ : ∃ x ∈ S, ∀ y ∈ S, x ≤ y :=
      ⟨S.min' hne, Finset.min'_mem S hne, fun y hy => Finset.min'_le S y hy⟩
    have hsplit1 : (1 + x) * ∏ y ∈ S.erase x, (1 + y) = ∏ y ∈ S, (1 + y) :=
      Finset.mul_prod_erase S (fun y => 1 + y) hxS
    have hsplit2 : x * ∏ y ∈ S.erase x, y = ∏ y ∈ S, y :=
      Finset.mul_prod_erase S (fun y => y) hxS
    have hcardE : (S.erase x).card = r := by
      rw [Finset.card_erase_of_mem hxS, hcard]
      omega
    have hxm : m ≤ x := hmS x hxS
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · subst hr0
      have hSx : S.erase x = ∅ := Finset.card_eq_zero.mp hcardE
      rw [hSx, Finset.prod_empty, mul_one] at hsplit1 hsplit2
      rw [← hsplit1, ← hsplit2] at heq
      rw [← hsplit2]
      have hb0 : Nat.beq 0 0 = true := rfl
      rw [hb0, cond_true] at h
      exact last_sound X P m N D h hD x hxm heq (hcopP x hxS)
    · have hb0 : Nat.beq r 0 = false := by
        cases hh : Nat.beq r 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hh) (by omega)
      rw [hb0, cond_false] at h
      have hratio := ratio_le S x hxmin
      rw [hcard] at hratio
      have hbound : N * x ^ (r + 1) ≤ (x + 1) ^ (r + 1) * D := by
        refine Nat.le_of_mul_le_mul_right (c := ∏ y ∈ S, y) ?_ hprod_pos
        calc N * x ^ (r + 1) * ∏ y ∈ S, y = (N * ∏ y ∈ S, y) * x ^ (r + 1) := by ring
          _ = (∏ y ∈ S, (1 + y)) * D * x ^ (r + 1) := by rw [heq]
          _ = (∏ y ∈ S, (1 + y)) * x ^ (r + 1) * D := by ring
          _ ≤ (1 + x) ^ (r + 1) * (∏ y ∈ S, y) * D := Nat.mul_le_mul_right _ hratio
          _ = (x + 1) ^ (r + 1) * D * ∏ y ∈ S, y := by ring
      have hc1 : Nat.gcd x P = 1 := hcopP x hxS
      have heq' : (∏ y ∈ S.erase x, (1 + y)) * (D * (x + 1)) =
          (N * x) * ∏ y ∈ S.erase x, y := by
        have h' := heq
        rw [← hsplit1, ← hsplit2] at h'
        calc (∏ y ∈ S.erase x, (1 + y)) * (D * (x + 1))
            = (1 + x) * (∏ y ∈ S.erase x, (1 + y)) * D := by ring
          _ = N * (x * ∏ y ∈ S.erase x, y) := h'
          _ = (N * x) * ∏ y ∈ S.erase x, y := by ring
      have hcopE : Nat.Coprime (∏ y ∈ S.erase x, y) (P * x) :=
        Nat.coprime_prod_left_iff.mpr (fun y hy =>
          Nat.Coprime.mul_right (hcopP y (Finset.mem_of_mem_erase hy))
            (hpair y (Finset.mem_of_mem_erase hy) x hxS (Finset.ne_of_mem_erase hy)))
      have hval : Nat.gcd (D * (x + 1) / Nat.gcd (D * (x + 1)) (N * x)) (P * x) = 1 :=
        Nat.Coprime.coprime_dvd_left
          (red_dvd (D * (x + 1)) (N * x) _ _ (Nat.mul_pos hD (by omega)) heq') hcopE
      have hdS : D / Nat.gcd D N ∣ ∏ y ∈ S, y := red_dvd D N _ _ hD heq
      obtain ⟨hlen, hfull⟩ := demand S hpp hpair hposS (D / Nat.gcd D N) hdS
        (units (D / Nat.gcd D N)) (units_nodup _) (fun p hp => units_spec _ p hp)
      rw [hcard] at hlen hfull
      have hf : srch X r (P * x) (x + 1) (N * x) (D * (x + 1)) = true := by
        cases hlev : Nat.ble (r + 1) 5
        · rw [hlev, cond_false] at h
          have hf := lp_sound (r + 1) N D _ 40000 m h hm x hxm hbound
          simp only [hc1, hval, Nat.beq_refl, Bool.and_self, cond_true] at hf
          exact hf
        · rw [hlev, cond_true] at h
          have hblt : Nat.blt (r + 1) (units (D / Nat.gcd D N)).length = false := by
            cases hh : Nat.blt (r + 1) (units (D / Nat.gcd D N)).length
            · rfl
            · rw [Nat.blt_eq] at hh; omega
          rw [hblt, cond_false] at h
          cases hbeq : Nat.beq (units (D / Nat.gcd D N)).length (r + 1)
          · rw [hbeq, cond_false] at h
            have hf := lp_sound (r + 1) N D _ 40000 m h hm x hxm hbound
            simp only [hc1, hval, Nat.beq_refl, Bool.and_self, cond_true] at hf
            exact hf
          · rw [hbeq, cond_true, List.all_eq_true] at h
            obtain ⟨p, hpL, k, hxk⟩ := hfull (Nat.eq_of_beq_eq_true hbeq) x hxS
            have hk : k ≠ 0 := by
              rintro rfl
              have h1 := hpp x hxS
              rw [hxk, pow_zero] at h1
              exact not_isPrimePow_one h1
            obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero hk
            have hp1 : 1 ≤ p := (units_spec _ p hpL).1.one_lt.le
            have hx' : x = p * p ^ j := by rw [hxk, pow_succ']
            have hbound' : N * (p * p ^ j) ^ (r + 1) ≤ (p * p ^ j + 1) ^ (r + 1) * D := by
              rw [← hx']
              exact hbound
            have hcf := gl_sound (r + 1) N D p _ hp1 400 p (h p hpL) hp1 j hbound'
            rw [← hx'] at hcf
            have hmx : Nat.ble m x = true := Nat.ble_eq_true_of_le hxm
            simp only [hmx, hc1, hval, Nat.beq_refl, Bool.and_self, cond_true] at hcf
            exact hcf
      have hres := ih (P * x) (x + 1) (N * x) (D * (x + 1)) hf (Nat.mul_pos hD (by omega))
        (by omega) (S.erase x) hcardE
        (fun y hy => by
          have hyS := Finset.mem_of_mem_erase hy
          have hyx : y ≠ x := Finset.ne_of_mem_erase hy
          have := hxmin y hyS
          omega)
        (fun y hy => hodd y (Finset.mem_of_mem_erase hy))
        (fun y hy => Nat.Coprime.mul_right (hcopP y (Finset.mem_of_mem_erase hy))
          (hpair y (Finset.mem_of_mem_erase hy) x hxS (Finset.ne_of_mem_erase hy)))
        (fun y hy z hz hyz =>
          hpair y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) hyz)
        (fun y hy => hpp y (Finset.mem_of_mem_erase hy))
        heq'
      rw [← hsplit2, ← mul_assoc]
      exact hres

set_option maxHeartbeats 0 in
/-- The certified enumeration: for `5 ≤ a ≤ 13` and at most `a + 1` odd parts, every solution
has full product `87360`. -/
theorem tab : ∀ a < 14, ∀ k < a + 2, 5 ≤ a →
    srch 87360 k (2 ^ a) 3 (2 * 2 ^ a) (2 ^ a + 1) = true := by
  decide +kernel

theorem part_cop (n p q : ℕ) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q) :
    Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
  Nat.Coprime.pow _ _
    ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hq).1).mpr hne)

theorem part_ge (n p : ℕ) (hp : p ∈ n.primeFactors) : p ≤ p ^ n.factorization p := by
  have hpp := (Nat.mem_primeFactors.mp hp).1
  have hpos : 0 < n.factorization p :=
    hpp.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2 (Nat.mem_primeFactors.mp hp).2.1
  exact Nat.le_self_pow (by omega) p

theorem classify (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2 ≤ 13) :
    n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360 := by
  by_cases h5 : n.factorization 2 < 5
  · rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn h5 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · right; right; right
    have hn0 : n ≠ 0 := hn.2.ne'
    have h2n : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn0⟩
    have hform : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0]
      exact (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
    have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn0
    have hf1 : (1 + 2 ^ n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
      Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2n
    have hf2 : 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p =
        ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2n
    have hinj : Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors : Set ℕ) := by
      intro p hp q hq hpq
      by_contra hne
      have hcop := part_cop n p q hp hq hne
      simp only at hpq
      rw [hpq, Nat.coprime_self] at hcop
      have h1 := part_ge n q hq
      have h2 := (Nat.mem_primeFactors.mp hq).1.two_le
      omega
    have hinjO : Set.InjOn (fun p => p ^ n.factorization p)
        ((n.primeFactors.erase 2 : Finset ℕ) : Set ℕ) :=
      hinj.mono (Finset.coe_subset.mpr (Finset.erase_subset 2 _))
    have hQ1 : ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), (1 + q) =
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
      rw [Finset.prod_image hinjO]
    have hQ2 : ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), q =
        ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
      rw [Finset.prod_image hinjO]
    have heqQ : (∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), (1 + q)) *
        (2 ^ n.factorization 2 + 1) =
        (2 * 2 ^ n.factorization 2) *
          ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), q := by
      rw [hQ1, hQ2]
      calc (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) *
            (2 ^ n.factorization 2 + 1)
          = (1 + 2 ^ n.factorization 2) *
            ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by ring
        _ = 2 * n := by rw [hf1, hform]
        _ = 2 * (2 ^ n.factorization 2 *
            ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) := by rw [hf2, hself]
        _ = (2 * 2 ^ n.factorization 2) *
            ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by ring
    have hmemQ : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
        ∃ p, p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ^ n.factorization p = q := by
      intro q hq
      obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp hq
      exact ⟨p, Finset.mem_of_mem_erase hp, Finset.ne_of_mem_erase hp, hpq⟩
    have hQodd : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
        q % 2 = 1 := by
      intro q hq
      obtain ⟨p, hp, hp2, rfl⟩ := hmemQ q hq
      have hp1 : p % 2 = 1 := by
        rcases (Nat.mem_primeFactors.mp hp).1.eq_two_or_odd with h | h
        · exact absurd h hp2
        · exact h
      rw [Nat.pow_mod, hp1, one_pow]
      norm_num
    have hQge : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
        3 ≤ q := by
      intro q hq
      obtain ⟨p, hp, hp2, rfl⟩ := hmemQ q hq
      have h1 := part_ge n p hp
      have h2 := (Nat.mem_primeFactors.mp hp).1.two_le
      omega
    have hQcop : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
        Nat.Coprime q (2 ^ n.factorization 2) := by
      intro q hq
      obtain ⟨p, hp, hp2, rfl⟩ := hmemQ q hq
      exact Nat.Coprime.pow _ _
        ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1 Nat.prime_two).mpr hp2)
    have hQpair : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
        ∀ q' ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
        q ≠ q' → Nat.Coprime q q' := by
      intro q hq q' hq' hne
      obtain ⟨p, hp, _, rfl⟩ := hmemQ q hq
      obtain ⟨p', hp', _, rfl⟩ := hmemQ q' hq'
      exact part_cop n p p' hp hp' (fun h => hne (by rw [h]))
    have hoddprod : (∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), q)
        % 2 = 1 :=
      Finset.prod_induction (fun x => x) (fun n => n % 2 = 1)
        (fun a b (ha : a % 2 = 1) (hb : b % 2 = 1) => show (a * b) % 2 = 1 by
          rw [Nat.mul_mod, ha, hb])
        (show 1 % 2 = 1 by rfl) (fun x hx => hQodd x hx)
    have hcard : ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)).card ≤
        n.factorization 2 + 1 := by
      have h2c : 2 ^ ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)).card ∣
          ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), (1 + q) := by
        have h2d : ∏ _q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), 2 ∣
            ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), (1 + q) :=
          Finset.prod_dvd_prod_of_dvd _ _ (fun q hq => by
            have := hQodd q hq
            omega)
        rwa [Finset.prod_const] at h2d
      have h3 : 2 ^ ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)).card ∣
          2 ^ (n.factorization 2 + 1) *
            ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), q := by
        have h4 := Dvd.dvd.mul_right h2c (2 ^ n.factorization 2 + 1)
        rw [heqQ] at h4
        rwa [show 2 * 2 ^ n.factorization 2 = 2 ^ (n.factorization 2 + 1) by ring] at h4
      have hcop2 : Nat.Coprime
          (2 ^ ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)).card)
          (∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), q) := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      have h5 := hcop2.dvd_of_dvd_mul_right h3
      exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h5
    have hQpp : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
        IsPrimePow q := by
      intro q hq
      obtain ⟨p, hp, _, rfl⟩ := hmemQ q hq
      have hpp' := (Nat.mem_primeFactors.mp hp).1
      exact (isPrimePow_nat_iff _).mpr ⟨p, n.factorization p, hpp',
        hpp'.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2
          (Nat.mem_primeFactors.mp hp).2.1, rfl⟩
    have htab := tab (n.factorization 2) (by omega)
      ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)).card (by omega) (by omega)
    have hres := srch_sound 87360 _ _ _ _ _ htab (by positivity) (by norm_num)
      ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)) rfl hQge hQodd hQcop
      hQpair hQpp heqQ
    rw [hQ2, hf2, hself] at hres
    exact hres

end OMA.W9Exp2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R3_H2_R1.H1 :=
  fun n hn ha => OMA.W9Exp2.classify n hn ha
