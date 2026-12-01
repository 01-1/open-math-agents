import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315R1H1R1H2R1H1R1H3R1H2

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

private def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

private lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

private lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]

private lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh

private def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

private def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

private lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

private lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

private lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega

private lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

private lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

private lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

private def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
private def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

private lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

private lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

private lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

private def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))

private lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx

private def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false

private lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb

private lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this

private def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true

private lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))

private lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)

private lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]

private lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)

private lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct

private lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct

private def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3

private lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)

private def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))

private def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

private lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))

private lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h

private def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)

private def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)

private def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)

private lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb

private lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩

private lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)

private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

private lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]

private lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy

private lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz

private lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]

private lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]

private lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]

private lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring

private lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]

private lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega

private lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega

private lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz

private def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))

private lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩

private lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩

private def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3

private def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

private lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]

private lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf

private lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


private lemma closed_to_goal {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 104 ∨ x.val = 108 ∨ x.val = 111 ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < 111) ∨ x.val = 134)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro r hr108 hr111 hmid hb134 hr104 h3 h15
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hd109 : d < 109 := by omega
        apply hno
        refine ⟨⟨d, hd109⟩, hd, fun t => ?_⟩
        have ht2 : t.val < 2 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht2)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 2 * d := Nat.mul_lt_mul_of_pos_right ht2 hd
          omega
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have hmul : (2 - t.val) * d = 2 * d - t.val * d := Nat.sub_mul 2 t.val d
          have htle : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      have hne217 : a + 14 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hlt217 : a + 14 * d < 217 := by omega
      apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
      intro t
      have ht : t.val ≤ 14 := by omega
      have hct := hap t ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h104 | h108 | h111 | h217
    · dsimp only at h104; subst h104; exact hr104
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at h111; subst h111; exact hr111
    · dsimp only at h217; subst h217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | h134
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at h134; subst h134; exact hb134

private def rootR : Nat := 0x2000000000000000000000000009100000000000000000000000000
private def rootB : Nat := 0x4000006000000000000000000000000000

private def p512 : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.lor x (Nat.shiftLeft (p512 xs) 512)

private lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk

private lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 104 ∨ x.val = 108 ∨ x.val = 111 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → (108 < x.val ∧ x.val < 111) ∨ x.val = 134 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem sub_0 : ClosedState 218 (0x2000000000000000002400000009100000010000000000000000000, 0x4000006000000200000000000000000000) :=
  (br 130
   (chk 7 3 2 2 5 13 (p512 [
  0xc55a7e6354b2c5072feb7d0c658d755cde42f511f03ebd3d67e3cd1f44c78d4ea281cf45d91629556177132ad1b42e7ee914a5bd7d1deaa659792960e47e7af9,
  0x5b91a7f98b219bb8c96a6e50ea31325abd8ab3ccbdc288d3c47754c9dc4ccba8c7
   ]) (by decide +kernel))
   (br 137
    (chk 7 3 2 2 4 18 (p512 [
  0x3350ff908ff2dde24b462a5d41888eb39e16a52226294a87cf44f57b32dfe3fd9e282f139ce985c546793d2829ea72bb32dfe2def340865ce49eb053a2ede2f5,
  0x9e163f5fec51112577933dfa759d28384899afd3ad074697e41dce256a591afd39dfe1f4bcbfce939de34515e27541328ff2891fc2866d44bd2766212eff42dd,
  0x7d1ce83962679e67eab4cd1fa1f4f341c79b9e221fab73
    ]) (by decide +kernel))
    (chk 9 3 2 2 4 19 (p512 [
  0xf070ab8f97e2fe5683881cac74b5c40e566be450741852a4246aac81ac44f95ebd778ff3c5075d8ab156833bc3a6fe77adc77ac5c63a4789d2ff22a74ac5970b,
  0x7653bd4458e3559e3157fb2c4f9de1ea5e94b911fa778655e94a7b079334ea7aa7df23a4f52945d92274a359e176a71c69f28a7aa2c977f8bf121749f2b346dc,
  0x5bc0d160d6222f390adce92c441a625bafd56ef106256cd14e9bcf477abd56116cd3d47aabd622c4cd273154453e0b378bd47ac0d11679392072b14ae93c4589,
  0x7a85794eeb2426695e33d62ab4ac614a9559c73d7fcdc2fc9f13ab14bc97a368a9159eb8df2234971ac43d4e4f9ec837984b906f381863bcd4738cb11c679cbc,
  0x741176558a913a839eb5d432969fcadfe2fc304bf4e94aa714e2ad7e3ca0df2f5097c6c8fa36b33f5f212e739064592195c45e619a7ebcc889e71f559397591b,
  0xe18af316ef93a49abc467a6a6299a88bf47c94a629fa2949d748e397bfd4f31176759032c474a955621eb32c53a4e4818a7486deab29f1b798bb156aec845da9,
  0xa2f115588a431553cac558ab33d623167a668913356e3ad5e2acf13a5151621d62595d565292b2ed6ef926a529e27ebcc1ecb387b9c57c454f1f256789fe2ada,
  0xfe7382ad4e156a7a0bfe7ae92f29e8eb88945818e95292140c79a073d3a49ebfcabcd47c91571aa6789d24f5fe71bf90320688be47fa2211b2f314bfbcbf44f6,
  0xf13e4ff0bb7f9e678a22a71fe788ff7ca0c7e9
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_1 : ClosedState 218 (0x2000000000000000002400000009100000000000000000000000000, 0x4000006000000210000000000000000000) :=
  (br 78
   (chk 9 5 3 3 4 18 (p512 [
  0x3ba4f1196b1116bd0a565abdfe2cceb27a8f94a2958e468a53ad4ef3888e91d278a953511179a35ce256a71dcaf11acb1d665a5d9e16239d7aaf22cc733e1713,
  0xf89ca34b133e0653ccb4ac29556ef1de7599a528ef58835a9cc546bce2254539594a50f246c44f119aff23f037ccf44b9e27aa6e529593c47aa954e6b98e29c5,
  0x295d30b7788b1e74113167ba4f97a8cd3d45c9eabf0e93f616598b5445397c87779a064ab1272788f130f53679ce2d40857a65ba4679563a54af50ab2f5d2b17,
  0x622f33f5722cc7988b5697eab1663cd1655cec5153f7199ea3cac7ca0f1b0d72fe127cbae6e19aab294652fcb56586b95e7b32c5f95a6baac46a227ea2ce92aa,
  0xf5e6de4d63e4aea21fa88df52d98aadf23e4e9111425d68d738b79d62ad163baf4cb85afcaa93f515398c85d4668625c8d8f856d16563f52b4666a5a8a689723,
  0x155846a94ad31cbd23683acc2ad4e8f9673f0ff84a0f2b67895c1e220cebd2b414abd4198a3f64a9f32e161570b7792b73ba47ea12928fd21e81925888a1c94e,
  0xf9d65783fcd6a73bc4ba4a7a9de67c0ceb4588b2568190f7ea222d5f2bd16aa521287a7c6bc6d6644488bf475bfdc63c4a54251165cbc2f5d66b98e65852cfd7,
  0xc41accf46d6635caf4955685862a0dd74315638937594d75452b798f3738f339d5a1255491a93b22f3262eb88881c1c9ac7c77cc5f2cd06baf4a553853ae4ef4,
  0x1d71f3d50705c9ecc5539ea4650719b3daf4cf598972350b55d3c5c9e6639fe3fd71a7cac4f9566b8679e678acd721726baf4c553c
   ]) (by decide +kernel))
   (br 84
    (chk 9 3 2 2 4 17 (p512 [
  0xbc656e5554d545253a56241e42162cb3cc7f88d4899aa74f88f9eb4d1e6acc94e952865bd4af334659fe799d25ac65511e65ac943ce33371e23cea2a54855705,
  0x35fa4c52524ab516641962fd464f1798b7a3f113a422c832e5df0b19b03529032c5ea49cc72fed70c7419972b19f377faac25c8b4685abc489a4a78d450318e9,
  0xd14e946ab4272b733ecafd29a74a95164849ca62bb40cb7a66a51214c5e665a7dea3f4f50f579a5675a5cb558bfc23616819d666822e164badc4899a47d4385a,
  0x3c5761d28d2d5136788b58c2c9f896cade645a36859d68388b47d0b7890774b9c26321a6a263891332cbb568b7358cb15abb748b716eaf27cf34fdfa16e9a89e,
  0x48d3b90f40d2e3a516cf0798eea725d1a3d516b111667865c94ef8786b962909338dbcccf888b97a8e983a7c1ecb322c97799d622725789d2839334dcb97aa94,
  0x2cccafd222458bb29c5dc7d518987aa348b2ccf19085b11335a2c834bbcc24
    ]) (by decide +kernel))
    (br 85
     (br 95
      (chk 6 2 1 1 5 12 (p512 [
  0xa8d2561ad815e9824096229d3717aef2072b4689135c8d2bd12f919a5e8b93ad163f45b9d677a4ebd48c2c8fa6e7e99a8c866c95193a52233466a454f051f2f5,
  0x3f4cd1fa5557
      ]) (by decide +kernel))
      (br 119
       (chk 6 3 2 2 4 12 (p512 [
  0x6b9eaf317a469eaf90f3889157c9ac3d88d2047ea6a7a9e4af4b8ad2053e31d16b10a5234a1a06f52b5e7213a448895a96425e863a35630b
       ]) (by decide +kernel))
       (br 82
        (chk 7 3 2 1 5 14 (p512 [
  0xd32dfe88ba44499e2a2b3928731ed4e1e2748850640cf92246d9e92e22c8150ce91ae74a0c893051b0511a11b217ac9c959d67192bc88e96589aa0ae9929730b,
  0x97244eb1e64e4f34892e7fadc7c9c68fa34234c10b329c634591a5d7a99a3ccff95c8465a3e848cf4f44f67e95adc90af6959828
        ]) (by decide +kernel))
        (chk 9 4 3 2 5 19 (p512 [
  0x2a86ff2122d5c653bae6e334cf3a5962dc1e54e6596a116a758a34757a8cd2d4718f359cdc3363e2128d749ea5aa9c4dc35d7a66d2d3b2d54f191195ab2e0a97,
  0x66a04ad58a4274d141e55a7ea4274cd4ca116ad484e9224ea33cff26a7f97a3a5fa40cd6a78a8ff3e4959f2819ac468c6b15a8b71aec5bcce91c653a56c598bc,
  0x4691248c24f57588d27d331c6659ae98e1420c9174a62eb19e578e64fd0cc2a86a77fcdc1fab92b4c1468fd4452108d7ea2290a9c408f2748ad589c44adfa7c8,
  0x465553a4668ea46c7c2cd6e6694ee324a23292acd9a3a91a2cc8d3a50743828797aa44829274cd1f24263e0cb3159b2a7b2b798a3c24e94c44156af58d93d0ad,
  0x4cd59a2ca79f24697a3fd033f65631ca78f9314945bc2c29eaaf9454a19f28acacff4659a1febd0ad9aa4af92829ca57159e86394e85b343c96f1ac8d41ab5d2,
  0x91fe928a2a32ff4557a669f2494f3465fa3348d82d0c668b2296ff456872b1253d56244cc54e2c47cbaccd2864167a43f2ec3bfc2c61629e0b47718fd0ca8aae,
  0xc490a067fa9a53503a09f21ae72b57aa342f4f953a4e1e58e35d1f176b138c7f9f33d484789fa7fa7a3fdf32b14ee946ab4a394731d7f3d4b9468f93d439ae6e,
  0x40d4f0516a60b2e3223e789fe71ad42a6d7a68e260c147ccd67a0c14194ebd31cb17482c616fd3e4424fd5ca5abf94ef32b30329a9e85b1cd4ba1bfe564ad1f2,
  0x7c8fd154494834d632959252c55538ad5023ccfd42d2744893a047b18dea9f1795c9963cc5c9e6759ed4e1facd52c9f18e5d96ac8a9c3996a830b57185d96b5d,
  0x3ccf53ac7c9e4748f209eb749cfd398fd3daf482a22
        ]) (by decide +kernel))
       )
      )
     )
     (br 79
      (chk 9 4 2 2 4 19 (p512 [
  0xb11a335f2ff2c5973716a8885b95e259e4cd111579adc6335110af719d658d4f2b418f31d679a5c912bcf614e9dbcceb458cd2b52f2c5962dcb13acd732e16ef,
  0x382c5f2234c545b8c1e46f8296ab30e784cd63622c3f51155eca4467af320e3ccb6b39591b41c3182d9cca74087939d223cd2e67acc8b9d882be4469e23c59f1,
  0x71a5dfa38d3950d1a46e4e2f4e320acb08d65b3ea633cff32c49d96f539e4218b452e4fd12ecb9587f9d2e34ae164947d1ea7c97a8d1fe5cad577071537f98a6,
  0xa3288a9dd63acb53c4e79591b4251121288a0dae20a75b8d2b85c9446a0a538f546c7abc59e3d4f114b0525e82cf4cd7c8e915aeb464e34b88b58b2c538bd43c,
  0xaf12227fb9d4e20d192d4f12ee172b0d61e6b954cf15991643ef60c52de0a87b8c27ea782a1e33cf9a3ace36414c2a8659bcca1b9e761092bdc7053c4b55d884,
  0x89e71b4ec5ab5ceb7aa9c33d066b8b917f418469d4a55cc24639c71179863c45ce2bcc71063f5c6b93ad7f2edfe3e51154cf50eb4696af31065a9d6ff1d67ea2,
  0x58cdfc889e2b938b5c4188d45a6a4888dc1475bfce70a5315fe82cf5d235cb94d4a588d2d576ff276e716a8899aeb11a669d6918c88b244229e475ad4899885,
  0xbe2fe5ccfd474beba31e6b19216879fe7ecc4425d23ccf53f49a9cf191e27ecc5723cd06b31e63c5d63ae167a878baefe1358ca62f33c572234c53d43d6863a5,
  0x5b8af5c9763ad073d0ebaaa
      ]) (by decide +kernel))
      (br 75
       (chk 9 5 2 2 4 21 (p512 [
  0x6314793fd0918a52abdd6222c52dd1981b9cbd93b4dc87a6eeb53d03538f14de3e3d4a51e6758471c4b7359d28347e564aceb89b3c828f10f135a34a53a59ecb,
  0x5ba3622f358829deaf315f2dde71189875a26ff2ddd226f3b52cc13a60a22cb7414833ae06a50a52de268f884af4b52954e4d4651ccb915a789f2b71c4b53156,
  0xf33e5eab11e62a2fd485195896e2ccf31e659ac47fa9e9ec4e9622cb1121bfa7ab328b0311a2cd62e39dc149588b31de63e5d62233b3fd2b14eeb12b849ea18e,
  0x22e06b70e29c8b3409d2568f92123bab4e9446aa3fcbd9a8424cd1a5c6819d66bab4af1d6bf0f341e6e44626b33a879c456a1bcb340d3d16675c44ff8a85b96a,
  0x2a6a28b95997f0305fc8d459d6f353bfc22df235a565bd1f28a90a2622c6b234eaad3d495ad5e63d9213a4fd2d513718e30d645accf52d43cce35996b119d8bf,
  0xf135a6e16b11097d0c6732bf50953bcc788de4bde61bd66f9
       ]) (by decide +kernel))
       (br 72
        (chk 8 3 2 1 4 13 (p512 [
  0xa314cb2dcb342ce7748b7166e942de25048ab9c319fef116ea899e6099663a362652c7b0e9acbc4899ea99a3ef311a8fc0c29a92adcc58db8c84cec78c2e0aa5,
  0xb74697a8b3ac3497ab373ab4848978753c8ff8992f4f66abd3d5e2176fd00f19cff7e91f7c93d78af4f5828eb5f8788bf44dd6bd315ceaf0a746879a2ae72359,
  0xb30bec52ecc18288d2fdeab7116cf18e59a363cdf2106458de795e8679ac7925e5bc249abe45bba51a3cc7eaf45d17a5b8657e9d28d8c87faf5153e52578829c,
  0x3acc50b31fec53191a212c57987ebce761f2
        ]) (by decide +kernel))
        (chk 9 5 2 2 4 19 (p512 [
  0x90ce65a0ab512f3a5ce485e21cd3b82a2620ae93d4f338d8a9aa2d6638ccd2cc85966e722675966f11f277b2c629c65b99685c1439d8a1e2e38596e77a2d5ea5,
  0x959eac52dc41bbd4f031628999a44de2828f32aaff11a9ac6c78cad4ee31de63c2c3cd8a789deeb4587c9fe8d0889d233cce8b23e50ceeb52b51aa720d96334e,
  0xb7668e31d61deeb3cd4b418f6a75a8335e685a0c3ad2b0eb6ba3e7b5aa9d1a18a9aa9c11af1444c54d54f132262354ef50e73c54f2b11b20d4eef0ff418ee20e,
  0x8d2749d6bd44835bac5c9ea2f5d62e60674a2c758eb3d56acb468b556b3c0e9258e941a057a1fe5c99a5aadccf4485ed6aeb08cd54c5759fe8b15a62a0d1ae70,
  0xd3caf4691ec813f4f53c512103589ec2dcee31aec278ba1a4aa8298a172b77aa2c6bb1d1a1d65c8c68b11ab510545912ff0b93d473458890d68d95add06f305c,
  0xd0c5334e6899ea8b08d5db8e0ab72565cd074ad76a1a0617a09d1a9588d1cd16bb50d035b9050f53d8cd35e0ac1a34bd58bfc5687fadcb13d45ebc458c14f206,
  0x11a4497efd3acef1124687374a0678c148797e334d746a3e5abe43c87cad4653d47e9d27ac151ab1081a268b2edfa748891ae4699a33516bd7c8cd2127aaec8
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_2 : ClosedState 218 (0x2000000000000000000420000009100000000000000000000000000, 0x2004000006080000000000000000000000000) :=
  (br 133
   (chk 9 3 2 1 5 18 (p512 [
  0x9c77798f1948f14ca8d361e71114663b9c31cb79c8a3569d222eb79f9d6f1468f3264e7305534a44b68616e63cee7ef128273c543c55734a2e9f89b60cce0aa5,
  0x167493a3bcc7099969e6892749122e62114ad2d5d639e2af1519171dc8939cff35cc70af39cc73e9d2f12228332d261d237bc4949e6b5334c1051335cec732c3,
  0x46a7e41e82fd4ce0a17e5ad052d8aac409123a0c3547de25a8748f6f1718b71e27b22ce7578e339d8e6585e95e9d31c116228aad42f4b79694b4cd43449223bd,
  0xbf4eb1fe638ff2762274b9d8a4b45b94196cfd294cc79b060a54e6a1054d8f1378f15fadc75926e70f14156e73a8e2a9932a7f8933fe6a9289331cb97e9d2276,
  0xc7eafe2a1feb727695927153ac78a35ce9b1115f98e2fcaf3ac88a8d2638ca32d4bf16a4697f111fb3517e8b3fc53d7e469e25aa4d7a9d1e239cbf2dcfe6b85b,
  0xa2fc5dd064fd7eabadcc715e4598ee78aa8c315054696a314b54150631471d9d2b378f12e57e20a79b14b538d82315293cd2517e7896a75988b50eb051e25a9b,
  0x5e5ba72e754a447899a8295a41caf3ac24e0e75a2c92a0a9a9d6915e8bf1cf251e2b55b8b515ee32e420dc65cadcc79f894b9ca98ae71c1c8931d3f18e71add1,
  0x8a985e22f4e34a5feaf1fe52d263cc579fe9320a8b9f875abcc716ab773aa48a98e262b72f632788e32b49a8f1759c68faf44d57a7395a935790146531494639,
  0x7716a1d4b598a2ab735ccb20e4a62e2b94b5b9ce27e
   ]) (by decide +kernel))
   (br 88
    (chk 8 4 2 1 4 14 (p512 [
  0xecb51b4993d5c47981a9e4752347d7e8f33f533510fd266a25ee665ad067e1c4990814dcf24b892d452979b347d3d5665062a504a0a34970da504f537c954b05,
  0x9bfc49459bd48d2961e2caa551438c3d3946487bf52e274932364e9d69b1d6a714e9714a4b9d6f55abcca28f5464fd4b8ff5a97f170e3b59297f8f623494aa27,
  0x93282bd294eb0cd5ba6a49bf5070bb8a8e34b91a26a4bba4fd13f7e9d3458c8f55a8f5444466beb89333f0b74b96b311ea5ac553638c88ad4994
    ]) (by decide +kernel))
    (br 82
     (br 130
      (chk 8 3 2 2 5 15 (p512 [
  0x8ab2f32a2e792a6c6396e38cf39fa0e2dd3f41d4627f0327ea3c4871addd218ef36082dca340ba5368d27e8a83ce7f51283154c98238e4b3d09338d6a57952cb,
  0x9cb31ce449025b9d8432bd1554d031c73f41cf64bc9fbcc54b9cb745a8c29cc714f152cc5496e1b5674f2253212e45adca92cdd225ca731c83608b522c8311ba,
  0xee9f879b15c629c9781a2c5386296f6b718b781a0c1fe768d8431fd172f4b73b917a9acc3ce768d8ffa9879accfe0c73ba769faa6b32bd0754a4c799523cc213,
  0x9dadcf30
      ]) (by decide +kernel))
      (chk 9 3 2 2 4 18 (p512 [
  0x60f13351179a7e60a2ce31ed6e22266bcd8e2d4f12b4789cec7498a731c79bd5111ce79a72cd1e273ba5363d50f3a5964e4ad106e71e65b8f39f9d71141d468d,
  0xcc7d14b0d2408d6863ebfd011fe6393c45ba49c8f6279d25bacd361665d26c6395eff3d4bd499174ec9b2769793a96bccf551bc487a06739d62224f1163dbade,
  0x29de67f8ff3ea6c29d1f79adc839e6ef88ad42a5662ccb72a43fa5254c857159de616e73a2c912a25ba5a10ce3b28b33adce5d809ea4ac3f95227a2d3f1edfe3,
  0xfe54583013bd3a25ca71365395eff07f39ca92ea77011363f89b73c54ef2f52624cb739c3f96ec1125254e62e1e675ddd5d3fc809fe988f32767a92cd43a91b,
  0xd6e3d51108b2b58e4459b2d5f5e61e65b8e341ceb889de8a9eb2d51a5c9f95e46d073fdce4dd251f51b1469b14653a5c4492eff7a84dbccb739c5d808ff1fe7f,
  0xd1467f16641e02519d2a91d6116c72bca380cb4264a23ac54639d253a6d26e70571ed4e6383120653a7b152bce9738af4b62e0a757e829695ee7888e74b48b38,
  0xa440d6640d15b3a67013fe825bceb18e594892dd667595f01167159688a9725495a5b9fc5ba77332231f5192d25a1fd470120640a367fc545bba536404a0c453,
  0x38c5ba6c5b94ef30cd6ac5396f013a4538f39caba14e8b2bd6e20e863cceba8e44ca4cd074550f3
      ]) (by decide +kernel))
     )
     (br 76
      (chk 9 3 2 1 5 16 (p512 [
  0x467ea318e7f9c652d3b2cc8e4fcc144a5de62fe518dec51dccd14659b9c12d6728d8a66bcc639828d4d8bd27eff22aa9a2e3c67e49282544c59f92ee32367b05,
  0x62a1dcf5235825fc2446d3298e8d23eb2bd4cd0e38b8b724d6da08f1566a27faf67e574459273f06a1f43ba457a2ddeab31ea19b415467ea90ee46a9c969415,
  0x54789824b8c12dc8d1d6608b3236423fe830f7997ef5141204f13f57a628e70fa48aa68d9e2bd25ef5bb89dba4ff28a8bb9e0e2f4cd2baa198a40ca354ef3414,
  0x1857e9ce889853ad2ef30f347e7e3cd82b796d1425d3f0bfc2a62bd7e9d2809ff350f1bdabe4d8ad46e7a41cbd51873d04f12f4788f15ed4c5e89b739c73d7fc,
  0xebf11659b9c4c5ce9b25a63a36f38889b1fb0f4f5fec50c2bf57a2cc4695b013ac469fe4d99a75c45ce404808ad2f5fe4ee2f3f3ade21fb17202c2982759e2e7,
  0x3ad5af11e280b9d113344c5e65f9ce1222751a63b9e022cc5b9d
      ]) (by decide +kernel))
      (br 73
       (chk 9 5 2 2 5 18 (p512 [
  0x396a56acc5451b31dfe81cc50518a5a8ff56a371523536e712e5f875a5cbf3fd5e1fabf518af5a8b578840c04ff1662d5d7111828d18a809d6818c588c1dce9d,
  0x9a8b3ad123accd19d2d1d6af1d63ad9a8b549034143aceac51f5223c5074a5033fd5a2b30316e63aa4af2b47fcd63622278ad4819465fc1cc12dcc7468a740c6,
  0x1e2835796abb11a2be0a78a2c6695f1b7f8718e38292e5fbf515272f11e238d5eff48af49490540537445027f8989e34b5b851503013fe6a1ecfe0af6299b4b1,
  0x40874c150341e3641e524ec8b2764591979bf5153a4505fa74c1482c6d073ae6e2bc493a4fd788232817e9e33940cb516b052663a505409c6898b866a9caf232,
  0x5220d29754897569e2b319a2452d2fd8a2fe4a4456b310f53c56a4b8b53049131ccd82c544ed074560a88875a6683c44799d30512f8297e5bd4c4190557946e3,
  0xc52d368d91b22cdb370a3828ea8bafc38cc762ace799112a7514f6962b5032fd16971fe2d441a6c97799057487fd7c751225ac053d7ab04414bf6287e8ee9ec1,
  0x11b45c45d055da0c485fe798889e663a0c33b29059ed2
       ]) (by decide +kernel))
       (br 78
        (chk 6 3 2 2 4 11 (p512 [
  0x222eb2e445afcc716aa32229b0a3839d6818a70b33790228d22fd79828e7695bf4f18b88c96af3888b517e4ba62fd39d199a8a2a2d1b2bdfebd
        ]) (by decide +kernel))
        (chk 9 5 2 2 4 17 (p512 [
  0x2e76a72228286d79a06a92b49b90208371c14f663a8c7f84d829e64dc815187fa0a9b3d89b1edc645a5d6e0f6b72f473a447f9012bea2c151f7990574a6d828d,
  0x38eb4889ba5c81bad0751879c05110b580afc5aa0688a8c45888bad4e51488ad5470731dce3a4fd2067ec4482972ff0e35a97247d4336bcc7f8e35160a444bf5,
  0xe73ac73915788f1456822e4f18cab44e5025c905788fd9a94b15aeb20af3418f6970b97e8a197efd9fa62789d64162a564e32ee0ea348af43fd3b222eb177075,
  0x4b32dc7d458793d87556bcd2e1f420e43409727ecb43ad02792b29aab48b9e63f6773f20679883889e24bc7941d1582a2d460e39fa2afd3bd070fd829e2ff20a,
  0xd0241c3f4e7408b771c1482bcc5b8eb5fc4439d165d9d2ff448eb1d707253030fd599d711040add670508fadceb304e759c5cff28a8298202135adceb3050622,
  0x313f64d03cb86b719d48126c3fd3733958e73fcb92d4668fa628e74163ea30ff5aa22e33d8f339d0545a5c719e64142de0a83096e70f2259cf1915e75bc475af,
  0xe29b1ad6a16af37a8f1444ff27e98a5288c7c2b6fe8896a6b1054dd293d63e3facc26cc18f8fef3079cfc5acc4914db8cea3146299a912e5020799ae9681e5ce,
  0x6f8797f4f6325f9ce2fe9ec14e7579534f54e5183f94f050ff3ce0a5fcfc40dce7fc5479cc59a20c40afc5f8b3829f4f17a90f4648a9755a9127e26ccd8a8719,
  0x1fe792529dc54405123e9119887d4e62a755a8f339d724546d1667d56a6c5f83a8d298822d890539e5ea92059a608bb28d8a1bce720ca956a2c30a7a418833cc,
  0x1e4af9ce3c91f39d314ce966b16a335ce204f1829ec1a56a7aa2abb20a799fe414b3669eaa703ac146939c51afc749e58a3c5111337f9c67d
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_3 : ClosedState 218 (0x2000000000000000000402000009100000000000000000000000000, 0x2024000006000000000000000000000000000) :=
  (br 81
   (chk 9 4 2 2 4 22 (p512 [
  0xd5e3174ecc4418838a99e808b111b5133d5910649e82acba501828e91d2bd414cf8c8a9bacfd2ca5a9ec5796a935f93917a5a9d62bcbd41ca50149490ae5cf07,
  0x4a891fa78a4455a663e2d4cf0b947de27788fbc5e6a51ce991deb14d8b533d962d42659a62adc4599a5c8f145522bd5f8b11e6c715ccf51c8f91f3baf41e6a54,
  0x192d572928f144441973673a43797a4544340cb92251731d56a5334c50b9889e2b5779ce2e474d1cef1de9a96a8a9d31731ce7478a53ac7d3bc314d21def1445,
  0xd04f3759432b4eb3f49d2f4a19e6b56788299ea53acc1a865764e9cc7c7599e9b73844bbc40d095ebad7f251faa38733aecea191750d47112488f322d4aab19b,
  0x880c145ecd44ce0a66ba49aa7474b14b59f85fb9c84ac4c57582dcd62b4b580c7c82a6ccb67c64212e93ce0a445270c57491f38de705282999deb521319a6881,
  0xcd12b90a0acea52d50550e2e40c4f2f4ae8f559053c4e93ae9622478972b72f4eb5f867af4b70a54158e14af131cee4262f0113615b019fae5cf1f2022e56a82,
  0xdcb131c314cd5b962e98a90123ce33bcb1758a531ce726a4b6768f32d9f4311a2bccf5a8a516ab122e94b3cde19e759224eab415d115a97663a243895288adc3,
  0xf152c799c70539d4a136f12ad3f67d3c829565a8e33f482ba484bbe7e23c789c6b716e73aac7889fa52b755bbc3bde232d094fe0ae9529356143c8f15051252a,
  0x1273c4b51c63bcbf40932a6899504b53c54ab713f71c14eb39ccf0bf26edea99c616b112a48f4488d3169a16e
   ]) (by decide +kernel))
   (br 73
    (chk 9 3 2 1 4 18 (p512 [
  0xf1564893a5acc57a13155b34c52bc60a74b509d9896a3daf632225193f4b513a5ab9e0e2bcb72ac9d0f6112ab98af47e9cf07928cb1949d0ee6baf44dad562bf,
  0x6d0520a8391a5a9bd2d589212c4fd3a5fe3a5057892d4245898282aac9f8cb2c829ce45d06658f11ce78cfcc180874a0ce79883c56a48a6cab77845e2a44a12e,
  0x43738b539d0142473ba4799d239d83055285a8f652d0474c151958c948098a778835d87ea0c379fab14060a4b474a0ab18c8c516a615fcb9c851173c1c749fa2,
  0xa124d582e92aacd5e901334e33bd6a3ac56aacb5588a7a6cd74253f38c80d360b1917a53d1b9895a449821d2c13ae32106b72ac23d7ac18284dbcceb3bd6a263,
  0xa7c8431662e933536e71ae8a90653ce311a8929e4c8b5265c63cd1f3f1ae73b042be866b8ab71a9603050e374877adca7b9d9a20cef1ce55b355a35c4c67299,
  0x366c047e9272de02295df2d14329696aaa529d6cd16ea5c86021394c59a90bbe2ab51c6454a506d2256e5297b2116e47d2e8616eef38cab1d6a19df2152e62f1,
  0x8abbc2f4cd45474a96221acc42954
    ]) (by decide +kernel))
    (br 88
     (chk 8 3 2 2 4 16 (p512 [
  0xb252469c4cb74a0619e7179c14a399a8296a2b5052d59e3ccef45c479162e54b46e82ab17abf2d6623f47383c943bdd288888996ef5a854b2e0a11179ad64aa5,
  0xf8eb5f8731d231dfa759deab2fe6335206839fe2acf377996b51325a899903a1916ef3a61e19a5a85a97e5340c99a1a0eef3f68217e5b150cf6588d83a822649,
  0x6cfd266a6b2cb923e759de18eab98c3d4b13b8495d5e99b190fd99afc5597e266ef7489d23c55ba55a6699455a8687919b692d3a4eb6793338c3ae328f9deab9,
  0xad2
     ]) (by decide +kernel))
     (br 130
      (chk 9 4 3 2 5 21 (p512 [
  0x454192a028915e71a0d0752a448a91246ce71222dcab4da341dd534d9aea5808f10eef38f91f1566d40c57a25153890147ca1ca5217184fb8e0e3a4cd2359699,
  0x1a739e271c055620c20dfa78af533579014943290146cfc8941ccf3155254cab0e74f19a5ea2ae31ce5ea3c71c1d3e24ae314338c55bce4a314c1176028f1335,
  0x8f9e34d3f4e946829906cb23d3e2acaf295074586f2ac80a4a74a94cf4daa43a8c51b47d1d4cd949672fd55999431f5019d85ec948d23ee911a668e9a3afb191,
  0x31c3a5ae51dc68b16e998cd4cea2a0a245b98267a7e4a8394310644aace365860c0465a3ee9153576b255ec6a3a7640e821dce999c9536a50ab32c5599689528,
  0x267c956a16f255e8b58c8bd39e0e09b6099ea0c045dc1c99c64cb46a7c38c5592d71d0c6b9c75580879912ab8f8a183fa0461202949b56a49d535e8612e95eab,
  0x5ab34d71e61ce81578e335d7a46a3c5b8fa8a85a90230add120c174a3e1c4c180adc74b9d1a3cd9e9b14d9299a304cf18
      ]) (by decide +kernel))
      (br 95
       (chk 7 4 2 2 4 13 (p512 [
  0x95e89b314b52f4eb29ee78a82ae6295addfb03057af4994191e39c4552246af452d6e9abf4445355ea75565d9962e55346c2244d4951b6698a91304b53c53733,
  0x45564c8e92f43bd324896a3e98a9b5b89924e4e99aab18a4ea6dce1de75aac809de204b94d982b720e80b9d1a832126296a4445c92b889573f42517738e73bc9,
  0x9aa2c23536e71de4dadc4ea521c4ef22444c
       ]) (by decide +kernel))
       (br 165
        (chk 7 3 2 2 3 15 (p512 [
  0x620c295d2b735c5f4912bd6e389312d5353cbfc5bb1ccbb9c405ce7ec0d3624a8917662bacc113580b3c78cc51f430ab5764a136fd40606a9c7c758cd5a9cf07,
  0x711978a0ce740c5a9173fe32a9a0616f5aa3263a12f33f492a66e9b387990152dde9e5cc2dcab87bf52d2d51998b5c8096a8c9d27e844bf66201ebea528343dd,
  0x33cb
        ]) (by decide +kernel))
        (br 144
         (chk 9 4 3 2 4 15 (p512 [
  0x1a569833f5a8e7629ac28b36021e6a525277ad479b9d1518e39cff9fa2af11d256b3e563a4559e6f11d22dcc778a94cd4b42e59ae70e741b143fde273ad6629b,
  0x1cab3cdde3bce9334ad4547f94af10de79b9e5628f551c677bc477cb4e798a0e4b44ade296a955518ec58090f33cf165a643495e5d8e2659d62d4e753cf11e21,
  0x84a25569f0d7799d63ad5620e3bde265a94cd405124ac7895b0144473c1d1a2accb0af41a7c3bd6e8d7492d1e6e70b94193b35de675a945bab480c0cc545aa43,
  0xd5673a0c83a821de80aae5a3bde28957a94838455c6832ed6a1e6ef1e671997318786395ee30deef32de2075bcc6f3fcea5e8bd2e4c145ab440596759c677a34,
  0x1659599677ba43a501558ab156f37787faac79bbcd795a0e2126b85d77aaceb0d795a624ad3177bcd1208a7895a74aac50d553a55643de6ef41d1a3a5960a1ad,
  0xb50f156aaa66c042b56a426ab2b
         ]) (by decide +kernel))
         (chk 9 5 2 2 4 19 (p512 [
  0xbc59528a1bbe3e4fcfd2947594af14666abd156788ff1e3674d91950cfdc889b1e2a1a66a5315de266a53144cd0743466da4e4fd92adc50cab41a0e92b9e82e9,
  0x75aad7a4dcd471b14cb46826377aaaf4cf27c22ddeb71c60d5566793e112ef106e35bbc44ad06e71434ad06928ff6099a62a6ccb529293c46595e5d9aeab15e3,
  0x5e95a9aa2af14f8988dab72749aaf42f4d738d4f1374332e628fc3c418f14da6683b9d32334fd13e95aee84af48c9ce38b0475aee4fd333f4ef5356f55232182,
  0x3fcaf1ae4d871a5647a0cef39cd2ad2a6bd1ce5eaa62b59e2aabd88a7556334bd3145e95aab182678b733c6f22eab988ad1df199ca4e1de739dc3ca1a5683b9c,
  0x99e13acf2f686334bd067d0dfe2f51e4893aad2a63233cbd1022f49d16ea93ad55154d5e226c20cef5690f54ce33c522b72327895ebd1e267a74f2314f17389b,
  0xf2943cd4a3ac3c2ad032d5b9254ad0922a52a86a7c0ceb7385bbf4e713147efe65c45323f50f29488a1e2dc9f2e556f321295b9d1a0ef5bcfd313ae329b1555b,
  0xac739569f2de2a494a53ae022de32910eb9293f959252e6622aef33ae5a3fd077389abfd013bceb8ca2c579561572b41d062ddde43d96990a5315ae495152d4e,
  0x114c5194199639cab0ad3aa0c814f8ab39d5e9d2522d53f29a3f60239e32830f671202eb558aaa0ccb314b91ad3e2f4e783a346591543ccb4f96e8915a1d61e4,
  0x13125677c543fd4a3c9ec71cfc8c997070d755bac7996e3adce2e5153ad563ae1e811
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_4 : ClosedState 218 (0x2000000000000000000400000009100000000000000000000000000, 0x2026000006000000000000000000000000000) :=
  (br 130
   (br 129
    (chk 9 4 2 2 5 20 (p512 [
  0x9534b6946a99574fd67949c7411c73392829582a6d44a69ea738a57cc945457ae39e94f6154d29aa7bcc5993fa7985a1b9c55a8a71b0a7394f35ce39fa9e333b,
  0xd2d662dce29e3e45d7d31d2938cf392929514e74fcff38e7a0e72faad4f26c47ce729d225ab045eb3e6719189306a229e8230686554c29f254eba2f6aa685832,
  0x4cd414a716ff46dc62dc44af4f529a94ad45aac4a92a233e5246cb52ade6719597c8f5504f94491b73a964a25ea68fb51505291465ab8c45d4b1f14a54c95973,
  0x16f4115954652f50cefd54c943fc5f98333536a2c6899948849eaab11a5aa6c3e54707ef355a8a63d4747a9e3e0b750ce29113297a942ad6e8d282545099fa9a,
  0xeab16a314b55b8a8bccf95295158a6c559facb9985baf5853045894e7754cf51cea99c679ad48baa6739c6a522ea696aab94b2f4ab9f94aa3a093f6345298b51,
  0x4af43aad52635c8d99d171cec51f2849cea7a6cbd9366596a73cbc4188baace74bd53a8d0d4a5448fca494aa3531fae3596b25dd4f286949c64a5512a289bba9,
  0xfe52d33aa894aaccfa19faf965c7c53a1245d6226cc5be8cd50c6287345a5e44a9c6291644a8c628c78f9c65aa6d6e1e4b1936a7b0aa6a44890eac50cf116a29,
  0x9b2527fb2e5e5b4cb3fc5296aab99d0c2cc73558b54d8bc99e5baab51998cf31d5309ba298ea9d447ad041327355a963047a9ccb54dca463aa65565284cbd4e0,
  0x5444bd1d4d0a92d6ea5f89360ccd414fc389752667e908
    ]) (by decide +kernel))
    (br 153
     (chk 9 3 2 2 5 18 (p512 [
  0xd8a723c47aa556f30e946d52cb0cb8fa8c55a3662b8c2d4832ac30952677992f43dc63e5538da6d4b250bd26de66588f94e4bd36f332d829f93b19b174bdc719,
  0x4aab71cf48d8ab1b5529385bc6d5e27eceb16a9c6d0f47d364fc4be7eb7304e7628f31518da3f3f66858c6d5139c8f8e3a8a525d63691252cd5e8a71378da5e9,
  0xf1515662e9bc6d9626e79a36b709bc7cf328b1b5b8ba9123eaf1534d976ff09b4b93f46c975455f5151a29e1e43d1732d06a516e2e93f7f88357901146832bd,
  0x8fb8ca18e99faa6156c11e2cf0bd78945809eaf926ea196b4de3e7acfde62c42368d2d60246dd3431e71f5d8830f98fa9ef3519371ea7495e8f14a5aaacaca6f,
  0x1bb8cb4bd0e02879452354345d2114e5796225b4db89654b68a9b162cb9b93704f46cfcd5a7c7ea870f1aba1c5d5654445d56cb29a5accbaccdc558f1659e741,
  0xd3a46694a2959f1f28a3d4f93f55e23583378b8bf11a9f404e933c7aa763c68e879d28baac3d62e90cde36cb22e8d92f13257a94cd1fe979895a95f4f13616b9,
  0x794de3ea3286b398250e02a7977026b78faad36f312746c7cc5e027489b29e1e2d54b0b78797aa78f8f52c57ebb03ba389b29c3b26e7767a5e157434bd3e514f,
  0x94a3649d562ae6ef5538ab2dcb38f69da9c778f88d9ea9ba9d4333d1f23ea5a8c5b4f527d6a4fd7aab478cf50c8d84725d373154f010d64dd9e514c14dd4f1f0,
  0x50d373a4f52aaa1a6e4ddea74a6c78a6e2d5ea74a3c5ea027aaa6bf20287a5a9f94d2352116e2e98aa1a94528c546a44aca76
     ]) (by decide +kernel))
     (br 157
      (chk 9 4 2 2 4 19 (p512 [
  0x310f47efe5d51f6251a24e4ea5538a0a433718259c047c937879fb1f0e73f63e80a9c9bb8c8fc652e17b93dac458ba9296260a9478929514f1939458fd9e7af3,
  0x514053e4057727478b710cbb8790f0e7b5be47e8fd4d8f647cfc1760292a94a29fb4d24ec18f8e7212bd4848d1621756a5ebe4a58b52356eb5d342ccb53e64e9,
  0x2114d6b98e9f89ba8d664fd8b2f718b5334f526e4853750602d716e59d219bb8cb7c95122cc71b5cf11014a56e7ca431b2ece74d8a8b1c63cfce7232519ae639,
  0xa0307122849e22dcc5528ab65c5d2ee324e13341545023f51b49c9fd064a2532746dea8c84b4c19b9e2596529309f3c45997a6f49cbc90c6dae53d5531cf94dd,
  0xea991548a1266c5d562dca1c5d1b2372950455a123791f2ad3646be48d8bcc5d1f45682a8bc45796a9284fc5d675b95701528b52954750c78a7eb709f5899652,
  0x1334c524a9bad53d27e7ca345057aa8a027c8f95a8bd2ed1b074f878a035159d5318b093345e9f2911222451a6299a998b8bd16e35c776f50ca1d1c5a9325eac,
  0x353e5d52527a4992753aac4da4ee92368fbe460a1e4054141cf97aa3e305d28d52b2c63a5e536422dd019f8c703ed9e6e929259fade3e3f5193e46bac60e5052,
  0x5eaec9b2adf273a9c3e4e90fa46c1d261f4bb2a45a99a9319a990f57ca362e19b15304f918ed3a8f1b1524c8f95a9473051f46c5d562c441d627c932cd15660a,
  0xe2a90bc4e7c68e73e6121e4f53a4749f2ab2ed634328e4996e9e8f93d50f51ce94fd5635c5f5d9534fc49a8e9eacc62aee4a9b1562adea5d874956b39fa422d4,
  0xa8cf45494d9eaad072ed2514d93a9e4dd4f55a4a49576f90bfaaa9e2ab2759cfc7ac84838bd3e50992a0235d4f558d75dd4c51cb3b685b6a31748454
      ]) (by decide +kernel))
      (br 141
       (chk 9 4 2 2 5 19 (p512 [
  0xe564e917f50e8e7fa2e5ce5f53658e924b3f739513d50112535b5caca13371666b9364698a8f798a6aa3010a53c56e62971b98aa926b745cc59ba86a8cfdc73d,
  0xdaab2a22949b789e6b5314cd54c94ac81cad5274bea22add2504c52a2f53c450cc5749eb291672fa98bd0a574a027aa3cb714ba197ebb16a5e8a52a48d74aae7,
  0x54686a0d64c5a98799cec52c424c89a0a52b50b17a9e267d4cacbe4639566094f2835f5a85ad1d297c8f1286a8aaea6a54d8e92ccf326e8b96ef10f13ccaa3cc,
  0x67e7ca7d6a5052754479a52a0ad4cd5883a4b1599c651d557cd0d7b185a1a7e7cc9c19eab5993f538cf2ad1649d3e1fcab44adcc552874d04528b578d442ef47,
  0xc7ca6e8bd1e86e306f499961cebd204753d4c13153e3355639d551e673b14f52827389f79af67e15eb7d65f20bb9fa9c2cd273e47f4797b4fd26ab17a20493d0,
  0x53a474c55973730a294b129ab3554999ba529783bcdd4d41e423a43e92658d66b73162e244a541d4f4a42cd555b8f36285ba6caf5c6bf379f8b8cdc4fdab9bc5,
  0xd26ba94b57888b11eaa98957ee257e422cc8b35e7f0179927166b724ef3147a1a4ef527eb8ba474a42739ea5faa55619e0b53c99b5f315e63e4f355c0536242f,
  0xf525ae958e8e28f210e9a0ab3532a283b16a19d3291e27ac9e9e1ea55d1ccf3fcf13a47a9e266c9eaa4847c9674f3a65ecb28e294b58085297b177481be9a4c9,
  0x4f0c57492d1f2f5559531f25bc9d2112d49c8ebb28e5b9f254c9f2828aaccd7938f99faae021f2565555597727505074a4e724ee953d0c28b5393a5a2aca8ab2,
  0x73166a9866acd539fa82d70beb19273d4f959c1c53a7e093732a72d4855625ea74b4a3aaca5bccb78b73cd673f7a8b52a69f24e0f
       ]) (by decide +kernel))
       (chk 9 3 2 2 5 19 (p512 [
  0x195d66e864a53d2529ea833724e968cb019faac3d65a93aec4fd565450f4d8a8a248f1eabb3069bb1c9411d76558bda1e7eaac7ea6ed6a70bb96afe929ee3ef3,
  0x37599773d44de0321538a6bfd298cd2c3c69ea19fe9b0c771a127f9434d94ebb9783f4c5304b51ce6f6b5ecc5af62dcb5306ae0dd22710b34b66eab89ba9eb3b,
  0x5942460d4af12a2c727e789ac5993f3c56a2c68cd957a27f514f54aab2ecaa94b9ea82616862534b2a343aec3e4a59cc71624953e2d54610f94c950151494a43,
  0x60224f0143e6e718a2b8e5367212544ff0a548aacbb0bb47bd64f3f9e8a5a12cf304a1a8a404b6304b5559761fea70cf4f9525b0b353aec5a9ae46aaecf278c9,
  0x63fd36f50bcc252143ed6e39b93f1365ac04599453fcd66093f27cb509ab355c9cbb43cb29fe4de4e5d8ff43c7ca34b7926a555bd68626e5160327052a656330,
  0x862a7fa0f0fa1b8c1af3f514a58c75145b13260aae034f938992444c9823054eab0fe2d4c5a5ac6ff1fe25ad723d562ceaa98ac127e62982aca6493d3696266c,
  0xec166b7b5a8eab32d0727c4fd459b91e9e9215da4a4259717083d8d3f9b9295353f97bfc5ad475599658d3f7f8cb8b87fa6e5e4bd1683a9451d565dabe8b8fd4,
  0x8490fa0ac4212d1c7dfaab9b862aa2ff4064247c939490143d1747d51978cb45d0f4a494cbd1f1e287d467a20f411568fa6c87b142ae3e83d4462c5e4a62d252,
  0x9099ed5ea69b9373e68b1722a608a89828cad4af67915588af2a499304e9424a7528a3ba4f59b9a34dca5454c1948b52c65eff0fd5463e2d4c53e437af45e51f,
  0xb1a42a08cf78d1d5f13e78cbc9287c9fb5115193
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 115
    (br 131
     (chk 8 2 1 1 4 15 (p512 [
  0xa97b454a51a27f435b55f465159b884a32bd544a8a942e54aa9101a19529914e2f4b594a422d6728d81a8c3f98a4dd0350d1b909d222a84c0d7e0a6eb2fd4693,
  0x2271748b51294b9129bb1642404bf3a552b317e243151d22f54e57a941dd1159a649f628cd3ae3240cb3404bf3a5521558197ea733d1a8b16f4a686445528c85,
  0x106a91328884697a831cd7ea58bd17aa5a648d90a9c29506af0af3fe42a5a5c419211ccb553a7c62888a65435fa321
     ]) (by decide +kernel))
     (br 143
      (chk 7 5 2 2 4 17 (p512 [
  0x499a4e1639aa4eb5146a5808a7ace9f936ab18a5ad8ba7a82aa8cda2cf43ad27b1a664dcb96689bd8d332754aa3798ccae657111255e9665142ea94ada1a3309,
  0x9f2f295d64d459d14a74cde62e4ad1363d922a514a9faac1bd4a24aa5234ad5a9565fbad470126a7c8f9a5a6650c713cd9a74c3c979f217e97c04f91672775c5,
  0xb35442457ea2a5e1569ba5aa0ad52511a5aafc599
      ]) (by decide +kernel))
      (br 146
       (chk 9 3 2 2 5 19 (p512 [
  0x31f2bf8ba8c212a524e5e888cd2055905a9a48153adc84946a519a5f83b8de9da594f262c72fe5e93818bf1f2758cd9b97f094ae361a4ab314b5212cd3a61e9b,
  0xa54a3e503206b32033720281a87671038dafe2e932324c54e7c95933cbd24c49a224097b19212669125a94ab70b79d9fe06297371665fa22eb4ce4e3e5032774,
  0x95adc2f556bf818eb50c75d957b93840d56a787a373310140d8a18ab31e6cd2bd6a426363acaf2ac3595eb52131b4e8eb2068494e93cbccd568c51e684b351b3,
  0x4259a16ab9334a1a4eeb1f288cae7a14e66c250f8d9d29f17d2d5662753753853a6f5520695c45313ad9a74a9475a7e2dcc588a32978bd27a8c99aab33c62b1c,
  0x55bbe47545ab45a879a06630f27f0de46e8ef93a57a2b4cd2367c99a74dfc4d57b3d33c8493d9a90916aaae06b32716695a071155a74759663e57a3acaf5a92b,
  0x95a8eb668f943d038da3c5b8892467e212f33c50387a6e2cc5ebcd0f97862a227ca53033c65632266c250f8da9c75a36af055d2cf26685987f46556793351e06,
  0x84a32bf3347c9720fe7
       ]) (by decide +kernel))
       (br 81
        (chk 7 3 2 1 3 15 (p512 [
  0xb4e8b52966613a55ad51a26c8d28a52d0cb356c0c4ecab20e6e127371e29bd0dd72726e50d9f5de071715a5e93f2cc81af4eb3345997a55a284697af39ac64e9,
  0xb326d3727e9d8aa2e4c726d4f23d4a2949
        ]) (by decide +kernel))
        (chk 9 4 2 2 4 23 (p512 [
  0x149ea96f98183375bfe569bcc446884bae6a4042cdd73529d2b5565e7488d174206a29aaab2f2665fa5f113a58a4ac6d4c4eb6693528a29d83093fd2b3a57b19,
  0x2a8bbe464e429e99a53c9b9fc44ff959d24cc9ebcceb3c5173a637371fe40c2caad304c781a2218ea0c0d076d1f279abe8a8f994a9c52a06b925b173c4afaaa3,
  0x8b9e23c51b8acace95fcf45653d5293b4f65e2ad3b25e914249b3c8ac98b212429e8ab2ce4e3fe5e79266bf75890897ab49925ec53cbccbf19e79c5c9ea5e5fa,
  0xaf7fc445e94ab3046b354a9a9e2f916ea19e6679031e681a950620288a66b5236a55385a94b01445665fce962cfc7ca02789558dc56562068d454444f981a36,
  0xf4bd6717959d209b7f8bfa965fa2ef93a656ab3acb98dd0c789033ad172a41729b2a606939ff4f13540cd63c87324c75a6d6a4848f52d0e022d4529830145d03,
  0x65392775a060a79d937032af27908538c752d3b3ae067fa6cc19d61e52240d4eb3978a3d54aad14c59e24fcc53aca5908f318ea2ace5f0114e9789b52e06ff0b,
  0x6697c062e484cd26c1ce8e4fde71b0a52425ab3f2662d1b9fae481a7ea5be6221f30313514f730c3557cb342bcc57590160c843e54e63cbdff2b3a42d4c593a6,
  0x5552c33eaaa5b1c8a93f32abfbe4cf456e6314f9a5d154112f2fe7ec9ae6065149985f936454e36d159aaa9e06f98d94b0b590bcd1546e4e5b4bf2cc8314b33d,
  0x40c4fc75ccca29733b27f7381afc3e54e2fcb922a5ca6c5f98a54ccd414fc5c99e5f91655cee06939ff4f29e75853bc65e26e424bd4a1646786b2fdf3
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 140
     (br 129
      (chk 8 4 2 1 3 16 (p512 [
  0x6cf1fa4e8c5639fe2f44dad4c517a496127fa02799e88baf4ff669250a75a8b592c44fd5891133c4696a559e4719568b16a55a743acf39dc254616e77c457e93,
  0x952b3be12244494731712e9299b1122f0951af4246aa7f84b9d4b579911758ad3f43a88d3fde7453ad2512eb5589331673b22c7f95aeb9e892ae2fd424eb2d54,
  0xdc195722e5626687924aab20e2e4fc32a9c66add1a5f8b9334bf2044c5e62e5563cd665fa3c7d16a6093a334b541d4e5fa3432a4a6293fa2a2c4f5fe97888b94,
  0x5a9dea327e988b5336224fe12ff172535455aa12568cd4c53f14e79ad5feb108facd315698a235465a85598a314e33f51a9b2e446b36225bd3d28a5aac4cd7fa,
  0x5ac929115acf4
      ]) (by decide +kernel))
      (br 131
       (chk 4 3 1 1 1 6 0x19a5abac8b9febd32ccf (by decide +kernel))
       (br 127
        (chk 8 4 3 2 5 18 (p512 [
  0x19d73753ec626e9aa2e2d9e52f2c6863ace34d858bcc6696aeb0e33ad063ace31e6a199cd747c5c799d727558eb5d8ab33c9f1d258c9d2f0cf306865ac5d9693,
  0xdceb978ab26e4e8f3569d5352d5629b19e5a99a4c4b55889133cb15691116274b3c33ce9959c6ab156c146931304b14fb2c1d73713529d3f2f262b149de622c7,
  0x4191abd0b964539669313057aab1564babc579725ea7dc68b1d63ac5ecadd2798e33ae7a26a79b8e5e13e75b8cf358aec759c6315d23acf395867d2e6e1ec71a,
  0x50c53b34b558847aac5aa6a71a56a74fbac75a8e19aab3ac67bcc669d67996ab19585a98a58bcceb979ec33e5698a6e0eacf588cf9e860a6a9f31cb1978cd758,
  0x53af4b727c5b3cd2c3589aa9e6260aad2f13e4256e66a5e58951988b503ad0d9a4e8da5acfc4e96b3130556e316a4188f26eb538c88b3556
        ]) (by decide +kernel))
        (chk 9 3 2 2 5 17 (p512 [
  0x3e9fcec97d0dd70145c5c9e30f5a93b49d2f52d0f0f62b5375d0b588cd4136fda19118faec545fa8bb2ceb99935444b50b588ac484cbc97a1288bac80c5e56cf,
  0xce12bd0a8a8b177e884aa2514d65dc9c599558f92e97cec5bd0c2dd112230fa5a5f5d21e8889dc255b357992f3a497a2e87a34b120279a4dd647d3724e4dd1f1,
  0xe965dacdfaf338ce98b846a66e325a9e8a35bd334f572f38893152c9796288a2e5fca7629112e4c598bf4c14fe5624aa28b720545bb9374bc9745d45a694560b,
  0x4948d1319a92659ab4c51d660a1eb597893127454945592e24d5a26c7da6a62fd0ab8f8eb49e8a9bad562f30ea2452735c2decea32c44097258cbdfa9a8fd05b,
  0x4712229f2dd6a31d8a2ccab24cb72026296e5a9fa2d5023ad1b174cc6296a534eb55c7d4649c55977092dc3066a8d182889de9aa2e3ae1eb51d660a2287b167a,
  0x62b8d0f0ea8898e5c91a5546549480cd55a15
        ]) (by decide +kernel))
       )
      )
     )
     (br 95
      (chk 9 4 2 1 4 15 (p512 [
  0xd15efd253151965d95eb55890327aa2b343d5568d2d4a35b89d12eb723eab41c4c8b54996e24a8abe4e93c49ac3d571b4ccc896a8791f41c737ec0c7ea8d7b17,
  0x77af4b57ca671b5b89d956b72f52f24b4b26277d042d56e2acbd1f4af779d31b2ec5ab2c5ec1d27111965152240c894ad3a132f53f51a1cc819968d0cb499667,
  0x1f0fe8fd2d46b716a2cd7a51a6643cef5553722b3b236819037ea2b5f2a6496069ba3e938ef958fd9992b425038daf556097a9d3699a9657e5629e7703136558,
  0x94f55d2e0693087c544952219652bd065949f48fa02398997aa3439a9745818aac55450b32ae5692af47d132f51267a95581a363618c39a6cbd57d0f5a92f5ad,
  0xe8da12959fa9d9a875304f524e8da075f1faa78fd276609cd4f25cd41c5ea8146aac51cb32bcbd16666c252f1ea5597b1513a46c06360a755ced2f25e495627e,
  0x43cb32f4a304ebbe5693859d8d43455038d90f40c7a8427795c81a3e959278d9bc47d9a8aa06a6405031014ad6651a066f9d95124466a3
      ]) (by decide +kernel))
      (br 150
       (br 131
        (chk 6 3 2 1 3 11 (p512 [
  0x70f071a8d1a778a3a2eb1498f619b2b38ca32ed3eb513e5c877a5246c5dd61de2bd263dbe51126e41a2275a2eb6a7d6a46ce387af4296362ea9b96295bd56acf,
  0x71ac49d8a365a942963
        ]) (by decide +kernel))
        (br 149
         (chk 8 3 1 1 4 18 (p512 [
  0x2a3eaa8e3908f27abcd56236f33bc79a7e90c04e33d466c5466963175aadc47e028891552c3ae43018da122c5215141e66e63a5cf17983d545a8a4ef93a62ecf,
  0xca1224e7791a9896af966945535154c4a2a6a8a9ea7ea5c46aea3ead5624d5d31709da949b3d5e64263e38e2a0f57cacca5bce2e3f466be490c44a59de7ac6c5,
  0x90aac5296a97888f57e8a519a9fa8a5298e60aae12f32667ea123ad315559a42642bd1d6e908aaacf58da3e514fd444f514aa29fa7aa5c99ad5e6b116d4dd717,
  0x46cab0eb5a93755b345298e46856a954d559574dc4dc97bf91aa563e421e3272669aaacc7a591b4cc59a942d4c74d59a2d4cd
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 18 (p512 [
  0x31767c96a8aaf42acbb79c3e6621f4349cf325e176a32cf2f75c04b96791711799a86ab0978b9569aa86a522e1ee66a1a64938f94566687ac659a86a9b3d971f,
  0x86e37c8a52868baac9b14a4fd565454d5052f0126e759765e5412d6cd80a8c9fa8a1dd179bac42033575951a1cbde61deeb45501156bb1d655a6e4dceb2ee2ef,
  0xf1456362a2f313a4c866a36b7544b1529332dd511fc5bac4cd5abe5158b8cf194c57ecc4559fa2ac5462e55a8c93d2d43156a8a6a176ef4dc38ac52fa9884ade,
  0xf384cd4a6a4274bbd563d5fa15e5a956ef3f44d5d254b3d97171624dccd558f92c52179877be4c55e8999eaf35b865a6ef56784c85bad59af9484e90ef7cc44,
  0xe58a8aac97a3be23211f23e4a5c46dea3a2b359bc6c3bce32cdf2234b11466b95e1cd392d526bd236cf3cdd6426961c6ef4856d9d8f33e50916266a12749535f,
  0x2cbd855c52753c669274faaa3356e29ecd55be44bd215a94352b3e0219a809622c55678be62a2a6cd4be223bd3905554d80a1ecd564e32c4f57cdc44ca1e4059,
  0x2cb35897632dde3049b93758bd4cd276ef1772cd517a9df21798305e6e332e221647d5c53926675ba4b3147183513e5713a5397ad0d9f0f099aa2a3d0df27485,
  0xf3809de27ec1a83013d47a94b3354180a22eb0bda9a86ef55827cab75937182a538cab79875aa34b4bd9e53e825bc044dd017ca225c4bd77c556b2728618e9bb,
  0x50c2958e31cb6acd2ea79354fd21182a533d6b0109aa5e
         ]) (by decide +kernel))
        )
       )
       (br 160
        (br 121
         (chk 9 5 2 2 4 16 (p512 [
  0xb5364e33511274bd2b63e0eb4f96f0113a9992553e7f0329a759ea81877c456206b9fa256e5ec7d6a166b5195e223f3f26efd40d3116759d2c8f9fabb3ae2ea3,
  0x8a46a64f22e4b3236425353113a46c3cff588ef4acb33ac1d68d5e88a4acef5acd453e972519a87b162227492ab4cd0c6a7d1a59ad60221e35ad52578cf4222e,
  0xb91d6a6a4eb513f3aeea4c9fa7fa1e8d7aac42653a5697af1155889552e5115e54540e5677a864fc50d825891ab57ac8416a46c0d275589f12740ceb55a1e8d1,
  0x47aacaebb9321b4b34ad6f1f23e62cc42d60693a1e8fc9622cd26e46d0faa94d0f64b9d695d556a4fd1f928aacad434c4ef27e81c949895192c3dfa26c63c3c,
  0x97a5bad49f8b340e4a71a6238cb34961e4dd4f29b1f1d66514d3f5273ad545b86540c94515728d0fe4f8895b89f25d0246ad6021669acdd2b09bcfceb80ad50f,
  0x1011fa88c9493bd48094e7aa344ae8698cccb7888ace4a99a630f07fc8a029282367f014f
         ]) (by decide +kernel))
         (chk 9 3 2 2 4 18 (p512 [
  0xaccb74a430f3c422aa6d0d33719d613546b04af445d21c7335ce424ac99baccb9eaac5a8e9758749fae3998b595855b2ccd2d686b1286959fa4856a58ade6eff,
  0x56c54c5295c6b79e8c72d49e9ea4456a19d1b558b58aa0ecb1ea3a46698f3349d3f27f2b5586bcc4e9196f5878a54545abd652a71ea98a0e8aae562405114843,
  0xb50e33a6c61e4e9a18cb35d2140e36286f5404e93ad1b8b94b46c8dcc52195852c04f51eb2b938e9256bb3ac4fa56e32570399aac16b2b46d1553d7681826cb5,
  0x88338d0395d3c9998275895c059a26cfd19660a35d21d695b34f593d0c46d734cd117497331558749c7313d5011ea3c99a748f55acad6e1d6c52e47aa02889c6,
  0xdfa838eb2d493156162ab2dca377c0c95a6e262cd87bf622bd111809039083054e65ba521879e24cca59d2334e938c66c0521a68cd484e99f8bb4cd0354cac7a,
  0xb128d0122a4c44781ad4c513181a56fd14ae33a41c7314ddd2a5a0627f0318b2b4d
         ]) (by decide +kernel))
        )
        (br 120
         (chk 9 3 2 2 4 16 (p512 [
  0x36a718c5454ef32a2bb485062629e9e4e9478754d49a9e441ba556ff26a2ece3979d2fd958fd2a25ca6e57a8d4b1e4e926a3a9d30f0b79eaba28e6297c563ebd,
  0xb8791c65c9de33e7a3e453b3cb7a19173bce99bc3e362e29ebe449e7a97a2e98bbe2a11a94a6233c3fa6aa79bbac99aedfe4546b52d3d28a9a8bb263353c89eb,
  0x973f50f0f22ecab75bfc51be55a31c7b22cb72567789e3ec843ce024053a45a8ce952a342cc913c8a72edd27c9de2ed2f3a41bdde9aa969dcdc3cd3b52a6b318,
  0x9e68797480a6a32a7efd16ef554827d970f4ac80c6c195fa87bcc4cc3ca5f4d4fdea07b514853f25eb53f656ff5c9013e4ff0cf0d6b579ae53a24c9ea5e518f2,
  0x65352526d4a4ca8d3d808f50d6759972f1e4e97fa744f946147455b8bb515560d64793ecf28cb77a8808cf4dcef2ecbc6792b1f5fe87c843ae02a35a83fd9e5b,
  0x7495f226a97a2e8f916f32bc47d1757916f951a9432c678f3599027c9e48dba61e3d52514a7ea8c95ba498a4aa1a4e4965e87ad452ae62e494b91725295b2f15,
  0x429f5a8ff0695995e978eb51a65ea7d2423a52f3ad9e4ac595e60ba93bce567ac84eb3a5fe53cf559495a2e8a9feb2a9f4d28675cd424cb522de675cbe022d4b,
  0x42484498baff349f21d4909f234a2a6b0af455f2a34485796e7fbe4f315e80a2aa340ad44f62a485451765986ba2a65e61d4931025199e4c5157ca1e7f90143e,
  0x13663976754c8eb2ccfd28e8af3256484bb2628aa656e7c8eb32d3e3a4389965cd550120290c55562ace92dd010cb75a2a99a2bfc33cd67f92b46c80a9af333e,
  0xfd5952521e8aa4b2f0ab2dc938acf42ae2a32922a329a7e8ca27c87c84931732f3a90f
         ]) (by decide +kernel))
         (br 135
          (br 91
           (chk 7 3 1 1 3 12 (p512 [
  0x24c426d6a46bd5099e877be509a1867a6c7a9de79aacb39b8ef3d64b1b11f4da4a7789b04f4da4a9da967914e7fac5e620caeba455c7c7ec94ef5d85dbe63733,
  0x8a4a90bbc989854c6862869b2cd6253d371565d8f3315ddde2ec66aac5d8cd55e7c9b8f943166b1a58ab26c9ea2ea194b989e45396ab133e4af3276444f52d66,
  0x1472cc83242296ff4a662d7059be5564dc7c2c59e88c9426cab9
           ]) (by decide +kernel))
           (br 79
            (chk 8 3 2 2 5 19 (p512 [
  0x61e4e315acb236bb77ccc3a511aa90745c99aa226d2f1a56650dd6f33c911223550f2679629d21267ab4555111ede675b3556286a7bcd394c433ceb79c456b25,
  0x34a51565ebac29cc666a423d67b1b778bb3d4eb83867bd5078a96371ad497a7a1f343162bbd3ea29ba721565d996b1988fd294b5315150f37e9ff3714a8acf5c,
  0xeb07b4bde67fd566a54d434c62a3fcf345ceb4187b3fd2e3acb31fa45262659d458dff155593d41ca53cd1ae31214bcc9ae68653a62162f33e69e14e67bce6e3,
  0x3ac7d196ab8d9213a43c93790bcc7cc6c55bad1af505eaad377c8f64b88d528790b155be5d62c59660d174dc7994b3d8dbbc0b34c4f2f98d9d7071e67faca3fc,
  0x14309ba1a6e106cb5298aff33c8aa76fd0f3a18f34b8de759561e7213acb11d679aaeaa2cc3d9d69d2ecf2a983e9e475aae76
            ]) (by decide +kernel))
            (br 77
             (chk 8 4 2 1 4 15 (p512 [
  0x65d9960de5d9dca726e97589661fe7ed5499a433d2a6559392adfe7e98e9da665da37432cdd23f4379d6a3bd499a871516263aa7351d284a963e1eaa52c64acf,
  0xe6379fef51fae33a52558cbc2a71f2b4a55587114aab2ec75a9c53cbde62ac5695679156b1196558f2e97f8ff4442c5ea7e99a2ae3ef93051a990a59094e275d,
  0xe647c609f33d1d67cb3475c846098ee9559771ae559f2ff08155976f31ea7ec0c3e4fd55a071158a34659de35cde819370f6a72ede73b11a7492e8899a7c829d,
  0x38c9ba86f33364217db3d0d3374aac35cefaf87954c9e9af4b46c71cdc3d6065cd0c38d568d977337f88fd5c7b1574baacff2eca71d61fd4e5dad5e6b1129749,
  0x14ef34a460996e9334f92a69b8f57f8ad424f515af99e91f0919baaef34959a
             ]) (by decide +kernel))
             (br 69
              (chk 8 3 2 2 4 13 (p512 [
  0x49b9119293d8a8e93e4719e6fd1fb5124b35aa8ef1355e9627cbcc3f5214257a7c962ff2621ddfa74a2a99569ea38c4b94e5c932f50a675468772ecc729d8a79,
  0xccb33e4cf25e799c62ccf338ca35558a5c5889b9e735316227e83e54af37781659e75c845d8f37794eb17a91b40e0e2f4a530450d4e32d0683b3c2ad7b1174a3,
  0xfe4f0eb3fe86a9a9671ba43e55a7a8ad3d4bd38c5693a399ea51aa853bfd093bc549df1b1fae3748f31ae749522a4d73a4ca77a94989d2bd90aac7f99e659c63,
  0x1f4ad1e66799459907679
              ]) (by decide +kernel))
              (br 75
               (chk 7 2 1 1 4 16 (p512 [
  0xf1d61cde63ae231f286d73c8bd29e8493ab177884bbcb335e421febd748cfc5d034848bcf4444be7fbcdc6ab08d52b2c3ad4e424772063b9e63e57cb174996cf,
  0xf317a4dd113d5e6206ff12d4e6bbac99a9e52de66ba5e7b1373bc59c7de62ce2f3b079a86f93f5098f8274d77ca2284c7c2d4ce4ebd5622cc8
               ]) (by decide +kernel))
               (br 71
                (chk 8 4 2 2 5 12 (p512 [
  0xc4a5d6267514e5ea0b155bd6862ac6592750dc6eb3e488a73159e8b107f2a562a58e374aac3cc5aac60631a9e624cd39196b3a2e5ccc435ce38b8b1a9cf576ff,
  0xc49aa73272971722e2bd0c589096685745ca74a44650e3f37558f93d4b10993d8b558a9c8b8f5b1aa22cd118daac539c61fc9155c24849f28884b44562bb9ebc,
  0xe4e90cb58a6e176b1162ab779331567f9887e9deab2cce938d7b171d63e44ca761a4de79598529eb4b4193338ca51622b95275a9c773d8991325496ab15d83fa,
  0x1152065dbf42b903a98b552dea50cb30d7baa973b989de1df153d4a59eb
                ]) (by decide +kernel))
                (chk 9 4 3 2 6 19 (p512 [
  0xc952b33d85dbe42cd62528d746bd4468a950ca57f9fae90ae40ea6bb83da9ccb1fae967c7c659766ba8660b8c9ebbc566aa3d68610ca75986729ccd8fbcd5699,
  0xad0633d962f4659c63cca733cb13c9fc29ccf3c98254a0d7626e56522409dc81881b3cf98b9e683598832c46599a3ac7f9e6e33d4f233cf341a9c798f51c4d73,
  0x66a12555d2e30bd7ca6274bbd5608d74aad5220c1755a4e883a5902235d2668e91cc837faad4e1273bcca46be49ca1283853b04c57fba52f52a44799021e667b,
  0x9317fa221ae5f071234e66bcf4e93ca25569d23e424b333d155e8aa8f51d59e791953a1ea2054733d66669e4cb0ea46860b2dfee91e68198e659d31f1273f4f3,
  0x91d31133cc14196b311067aa4a5a8cd2c51a494db3d1034f53b46cb13f9de3882cd627f1c5d6174445e67f9d2989f27f0ca419c59a2047b399ae3351a790a567,
  0x67b2359e795387aaccad222cd0cf2a4ef9b88bd6539a1ba4598f51ccfe4697942511668f574c7c8ba22445556687aa2eb320563250a745d66568b329ccdaa8e,
  0xa4cd0aa5a8ab4694f1b54552891e6678a55a89da363da125cbcd170f63a636cf3c875a6e5c8fa2f6367f1cc7758871ba433dd6799968d19eb50eb1cde67c9fe1,
  0x3f48d3d8b51e5e72f262748cd3a54a196f567bfd4e0ba88a9c4c57a49d4a2d51a77c843051a424b352ba45e8b54688da948d35cef9087fd0cef74cf5561fa7fb,
  0xc263e33467d54e33bdfa0f2cf3e5391d721295ea3ac678f6753d4a5286c174aac55ab2948a733cab8daa2a90cd3f9532e5062f45c9e45d11a304b59085d3cb3c,
  0xf347cf6419761dc7b23ef37588fad59e83a9c8883dac5f2528a5444c17185694e54eee67be452
                ]) (by decide +kernel))
               )
              )
             )
            )
           )
          )
          (br 155
           (br 90
            (chk 8 3 2 2 5 16 (p512 [
  0x34e44f4cdaa911a2c062a4ac8aa6644515959c692be56248458a2a9cbe5eb1b1d638caf2cc93be47fb2d9a679831d69350ce35887a9f33b3ad4638ccf2f64307,
  0x7ea324a9e98a49d1fa2ccc5e63f3913f33e572179866a8a51a432726d3959c449799a2b25553d90bccf915b45808a2a7a62a62cd26a7c9e4b7a6721889554bce,
  0x45d672b4f8833bca71469b4ec9f9f32b242aca7a4da765e6563fe5ee35b89d96c92a4e4fd8d454f297bac305e6759572b67c049c9fe2c6cd60545156b12c647e,
  0x25e4be2ae33d662ff1275164a7f9821fe2eb34a308d3cb04f92567f8cd7c879468f951ab495c95564ccff1fe9faad3b1fe9b1fe1feab908ff99b8c5396771927,
  0x49ceb24ecd2c5294e49c9e62db394cdde266f5469154cd4b5b84ece53f989433ae8b1719a5888ab34b1948a9b34f93d6722accb0c12733f79bd642
            ]) (by decide +kernel))
            (chk 9 5 2 2 4 17 (p512 [
  0xacad9a4548bc95312de84bcceb588b9455de3cc84af492a7493a229a9d6cd0f33ae12b19e857e0288bcc2dd4aef212bd908cf3bd117493313a2ec04b7455eb1b,
  0x3210b23c8bac17993f38d3d27a94c24a9181939370159867c25151eaacccc3cd1e59d162f2b1f280a8e424afa4f3f4d4eb16e46a4e1cc9fa191ef91f23291aa,
  0x8baaa334b12353f4365bfc1f267a0dfe3f4cd1f39b404acbbdc65545baaaf92be7ecfc88a024f5014ce9a4954b4f67e7924aaa93d516127e92938dfeb11c699a,
  0xa6aa72029b0796099a8f26a71cc5d619ab3c04f52123c8c246b562e4af66b8c11626a8d9faf5d2272e966bac19aa726cb9718e998a2a7aac6860b1336fa4694b,
  0xa8d11ab17e8cd1948d0af7ea12cf65c5c9fa2e58b464f5364f9013d438d4a9a9ead714b60a9a52e7e58d547a9628f0bd58a4331799354cc9aa4e57a0c99a0274,
  0x9f363bf171179c7cc8a6a549ea0bd5194558be5c6296a29947909f1ccef84cd490bd5e63352123e47dd64251f71d143cccf84cd490bd51a28a9ab3484a8c28e8,
  0x4480aaa77cf4e32af2984bcccb13f122c180bac2b49d295c6758e33aca9a77714e62a80849f0ab791551d27a996b99b8e22405096788d1957129c554ae4fcb75,
  0xf913f639215b8ad5e48d19522166795385299af95343bd014997b3f14ac109c9659a9d888a72ccc12
            ]) (by decide +kernel))
           )
           (chk 9 4 2 2 4 18 (p512 [
  0x532ca8996ff24b1b98899c0467a2f43136b749e3ef924223527a9ade24cb150dfe46c41a734327246ea2406868d11b2ee0292c9df22c5d649c818be92be57b07,
  0xdaaacd47fa6c3c87d4dade563fd571627fa5c3ce56b720327a7929514928ff4962e28b014964e147014ba3c4a64e9aacc2dc9781a029b1fe4ba2e8db2e8616f2,
  0xff1e62960281bd44455153bac63607299fcac819430794bcb153bfdeb310ab80846c05ea5b97b1f0976589b2dd27928a8a34a296654d45b3c9c658fe9716780a,
  0x7f8f3484a89434fce2ff58841b5c3ce9ea1bfd6ef529a48465b0497a534d7f8a53042cc9767bcc7f92f528ff54ccf4fbae022cc9727b4d12725d337fbae22404,
  0x462e4e124cd998b95152fac8c5c9cb3ccea25dd3f516434379c04a1952909253060250d4f14a609d7015584ba2f430ba2e4ab46c059e49d1b0a56b997210bb2f,
  0x12753bcc28c794792726ccb4bdfe28b274fd171fe60956ba94a2cf5192b5c5be7e3f982304a553d3c14666a94ab6ba225c4a7a7cf
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_5 : ClosedState 218 (0x2000000000000000002000080009100002000000000000000000000, 0x404000006000000000000000000000000000) :=
  (br 155
   (chk 8 4 2 1 4 17 (p512 [
  0xea35070513fc29d638c838b8a8a44f38298b81ccc1cdae19c8335c861524322c2195725d16af19699718a945c5b55e669f1fa4f60a14428c64f5c29354fe86a7,
  0xb056ac62acf19a514695054d4e62a45527ad91567cf44c97a5899620c2d916e35088bd6ccf32e864d662fd0996b8997981cc9f7b22eb6678adaf4af33c5a9965,
  0x2325ecd4a0a2f1522e1a62a84c8439943234a9464832dd16426562c6cd4862f5
   ]) (by decide +kernel))
   (br 149
    (chk 7 5 3 3 4 12 (p512 [
  0x77e9eb431fa1fb8913257ac4749ea66d066a56c8338e8a1fb35297392629ad7c9cca67b1718e0b7418da4c97dfa9494a2531743dea3d56a1ea90a325aa5562a9,
  0x34e585aea6d7d7f10f9ad3c336bea7b1d3f1ae2bd3d5159a1625958ea
    ]) (by decide +kernel))
    (chk 9 3 2 2 5 19 (p512 [
  0xea718d69f8bddc5453e9e917651174b99e3695d45ac60a212a7ae42f29e6385efb23675841abe2653e58d55397489f71a9c4b864c47418ce43ba4e353b5e7f43,
  0xe50f5849cbe48d95f3d0737dac62a38c425d27cb35158b8af0ce93a7c8724efb16a5bb5dea64c63106718bc98a3274a9dfa22c6bc5c608c15aa7c4196a579821,
  0x1954d3c74a329e93e34e6327eee3c616588c1055659f72729e6badc3693aa97a885cd4ad9c68ccf453d2dfb310e92c612578a7788588a54195f0911b9abe59a4,
  0x21e2353f3540d5f7a90310579a9b3527e71abeb716f4ed1a9aa43519e8d78593d29b353cc368977db16659d2455e36f8c8bfa364a67b053c446e4294bd43ee0b,
  0xf53b0ee31d2b74595f818b74d5393f471c5d0343df214253e2ceb058b465f4abec2bf8b718bd255f654b5cc3b16afa66d1b2ee99fcf413382905d899c82dbd1a,
  0x915ba893ae30f54a515a096246951829398cb5e2e3d4554d6cb08efb2328b9f6a11f665ba49392753a2e832b62762e57b0ee31528c9514662ed74f99712efb15,
  0xa23841a35d2e318e8193ecb22a669fa40d9632e8b27d2771a854e2769fd355122b4155c8a9d28295f22b3fc2d55af190a7359d261d77718977d95f6b8a12b53,
  0x3f6aab90412f85e74a54414fdbf88ea1718b2d15394d4bba4e9fd54948c727d179aa723f53545682cb1164f9058b8b997d910be7ee341858c8d3c55f9aba46b2,
  0xb18e615af3f2fe4fd910afbd93f7f20b97c29d72702f20a66a558e4384fe153f2a482a7ebb939153f49a962246b7392064a92246ab411d5e78a7d964e48a909,
  0x1053d46ba1275a0b352ef
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_6 : ClosedState 218 (0x2000000000000000002000000009100002000000000000000000000, 0x404080006000000000000000000000000000) :=
  (br 133
   (br 147
    (chk 5 2 1 1 4 8 0x455052c73f2429aa52454fd1fb415885fc84fd5ed553926a75858d65217d86bdecb932dc731 (by decide +kernel))
    (br 126
     (chk 7 3 2 2 4 14 (p512 [
  0xe7ca9a7d90f9a86d5353515c8f9ccababa96a6aafa1896c7c43d0e7e15cc727eb795c24a58aaa969ac7d47496c645947a882b906a3a1c7384955495352c57331,
  0xab8fb31e7288c7c65a3e82c9447d6eabcac9c831eaac2ce505545118f91f9284c8dab13e686495d35923
     ]) (by decide +kernel))
     (chk 9 5 2 2 5 21 (p512 [
  0x9ba4819de33c44aba86989118fbe47c8b0c94834acfb848895294b989e32d0fb84cd57a21c15ddeeb35d6a4242668728df32533c31df29496a6793278cb55a9d,
  0x7eabb34aca62b51f71548490a2af1052a1cd77d9d698c243791f3e561534e62f9de78cae5a2f4aba9651be475a2aef92ab42c4c72fcc2cb5f2aaa9a928bf1069,
  0x40d6ecd19ab50ce6b95e96af43c65b2195a941f6994cc834adf255d335e8fb6143ed9a519d24c93326562334e935d4b4f1f6749630923684a32eb8a9332c48fa,
  0x834e50f3f25a4b60b477d8d73349a9f267a54892d492a6a369e2bd139266aa829e284cb45eae63e3a42250eb5334a59f628d4b7ca42849e32d1ae7c98f35988,
  0xa92cb4879e3355e8b71aeef3e435d0f351f62ddf290cb56b3117a818d77c9d63e49ac15c651c2550650b5dde0e98aa5aef4148aa0a7cc947c9d241c2686266d7,
  0x2a2359335571d6414fb6b8af470d74fcaf778d72ee3e35cf92bdf6874a887254a3659154148fa8e6ba2aeb44972b52c258a4a5b9252565a20d333a452d213c52,
  0xae579d7099a8f91f277afd0533417e35a1cd75786735d0635e66950913352a5c84d544e9438ce9f17e77a8e4abd1ae3accd3c95207436b5ceb25aef468eb5188,
  0x3ae8ebba557e11684a556227cf13ae422fcfb518b0bec90a530935e0a212fb082bc946aac7c0e6c5a548d6b96f2b968d743d573028fbac6b9de74aae78d3c74a,
  0xcd52d95be465896d6ccb20df692a0629a36a1d5731ca39f274b5d2a43c910ea830917d94241a3271b3451df68c9d2d746c1412b4d505f671a06758ef3e4eb424,
  0x54c94509153a8b995beceb1ae9698e15caf099aacb63e4e4ab
     ]) (by decide +kernel))
    )
   )
   (br 130
    (br 140
     (chk 7 3 2 1 3 14 (p512 [
  0xe26f0990933243455c52928e5dcfdf68d9458bc9c27d914199620c9f10640af5faaf0489ed0618efd2c4f336845e8a8493e7dbf55e3f4f31f67eb1d3746e4e95,
  0xf2c46d1654893e49562d70f65881a46dbba44d72ee837d93ecd14e5d9e66b9f6658d74254226a81a6f09334fb419633ec9f99a343cd1b3edaea2ad4c2952a1a6,
  0xb2a0c9
     ]) (by decide +kernel))
     (br 161
      (chk 8 3 2 2 4 18 (p512 [
  0x52aee92a6f9878f53a43d67ab51ea7ea34bd8ba0c7a9d2939272a57dbb8418d728ccd516fab70ad277c8c10da7896f974685863ef93a62a2a4f949c5aa35f6a5,
  0xdc8749d3e6b97649d3717635962f5196f18d9574fe3e242f54946bbc62eaf08645a9627d353e53f9289f2bc5d9b4c14dc1cd37b7d1c9bb3df6424f12424f9e2f,
  0xf21266bed166d16a7496e599422552212ad732cb32d5ea2dcb39397af119a3d4c1254cd4f8cd244d72dd4635c53b352e1f671b349545871334a7254e69913f4,
  0x285f290bcc1a8bd4b99e952b2a6a42a2a8f170a74fcf32a50e488c62f4b5244b7534492c4a1398f93d4914252a3e5290f32db8cc9bec59bd52e3d4539eaf31c7,
  0x9296a66a430f162
      ]) (by decide +kernel))
      (chk 9 3 2 2 5 18 (p512 [
  0x4a6696a6af5514235124aced4a1bc8d11a8916246a2c7aa7c284e9219c6833f66e4a4bf4dd211324a6367ebee4e54cb109788becf513e338c71b1ea78c5d5ea9,
  0x4329ce34189979cd43ed5e668cd79bf53e1e66718e4fbecbf93cdc2cd1f929211e699445f67e88d27a4957e7da3f7b2528d86721c9746cd46169f2d7a87da0c9,
  0xaa9ae244a78da6446bce6a142831b420d7a468da9120679858ea284e15557d909718692c64acd10948850c5e8eaf08d3e51748cedfa4253d12a508af3353233c,
  0x8f540f124f5334b5f2b752c94308309475535ef6a88d73d67a1f68fb34d717b090e64b8d7425d21070345c94ded217a89771add1a19e9106388b5535df67ca0c,
  0xea5cb6129e917424cd9d874a0635df2bd5b9ea2bd1f1ae8b8e27e9433d534588913ccbacd13b425fa79af47e9ea6b9d66a0e2d73343e546b75a8f53c4f91ea81,
  0xa8f957e2438d1f6b95f515b8f910e4ba3446a951735a4ca1e418c6d722a99a3687cee6a3ed174edfa1e6f933cb53c47ca3694a7e56d76a3a66fb93cf4b18f327,
  0x7c9c999092be7e244969b43cea284a22b0b34555094ed2a65abe3e93bf42445dbc4836b87ad84749c69fd948dddc50a7e6090346c8db5d454ed4a2949d9ea8d5,
  0xad88baecc74a94a991632ed2aaf32c235e6a78f8d74254d3d43ecf338e9e2a3338fb3435df6bdaacd4625772f479468bd5891b1e68da7cb31454fcd6a3becb7a,
  0x1575846bcb5092b64a99635eaa8fa12fb16619b891337c8f663d6c4a61e4a5e6a78fadc2cde61e77f32ca6ac225efe65a35f61772d2f479aaebfccc1ae8d
      ]) (by decide +kernel))
     )
    )
    (br 103
     (chk 8 4 2 2 3 14 (p512 [
  0xa1624d51a2c52af54c84c96317464255629d5784fd345d162af49c3ed5e9d88bf493858cd49f879d67da221d7093ee2a7888fac535494255630f26afb445fb2d,
  0x51391b5037a8a384843e6af54e9357895b251ea4e8f5275094589d2048b3c86594e7dae4f54686725c469631723ea189152d3d8b93d8aae48bc9c9ba2e87c266,
  0xfb9a8a1cf563210a6a36122c68d4f48b2d6062c4fb40d3b290ad7d9ea2dc8494a5ba1ead3d5d21cca6abd3f1d65a9ea790da7aa2e42464fb1d6529e3354467b1,
  0xb12ed1a4ecd48ba1e4264e2d56f3111a4f4
     ]) (by decide +kernel))
     (br 136
      (chk 9 4 2 2 5 15 (p512 [
  0xc68a9893e938b154ca99633147d7a9515327d7a9ec557213a5cd5498a5a4c54daaa5462e3e47cfb9ba63458490924f552565d8bf398977194577c7c9bbed5efd,
  0xcc94c2aca93a622548fa5659c545396654d16c63ccb12fc4f68b310a79bacd164ad194f445672959e71f1025492eb39f89da344688d16566bccbd32d141f68d2,
  0x4b2d64f2d075d552b7c9ae7992b35cf32f54a17289095ba606799817ca945c84d448f345a8d6e3344e895af93e5b9634586b9de872252d27d6af3549033accd8,
  0xafc2a737749df031f3095b8ef93c54668f3959d67487194badbe4b93a56e4c4b5548c2a544f9e7452627d96e79ad5152e47d9e61f2a09557a8aa95de2b2cd3bd,
  0x57d272dc47ceb1c75f54a4e5bbcc2cb3146de73927cf90a5255f674941514b525687a8ae95b9522c4b78ccf49e85ca8a41cf451afc4aa957a584669aea7cf45e
      ]) (by decide +kernel))
      (br 126
       (chk 8 4 3 2 5 17 (p512 [
  0xe3352b2fc83a19274f44f5431738d092765fa12425c677c7df2af12a9590f98a2e9ea5a50ca197659c251f167179a89bb5a58c2539a69433bc2756677c5e82f5,
  0xe392be56f0921e77a2e2cc275def38c91517a798f35cbbd0917a4ea7f19a1884bce6e1df55515094d499212f99889bc253d7dc9c959252c52d2a6c2a2b4d4d63,
  0x357da562335751d2b12e2fbf9654c443cd52b5392b4fd0f2aa21dc71f7c94d2567ca3345257358b8ad9c68ca56f316620cb35e9f3172ee46962fb9b917595250,
  0x799352a2972a4a10912ba7d662cc5f966a1af4f99fc5c929de96858a569a5153b9a9252549ca6233545b8ddd6514646525a290f4654d98ac443f12b2cd5e6b91,
  0x1311c68fc3d3922a4c5614f5154e6c6a89039f91543e56f94645467a2c6a2afd7a4d53d
       ]) (by decide +kernel))
       (br 129
        (chk 7 3 2 2 3 11 (p512 [
  0x19498b20d732123362a3d5599ec7c439465fc944263e9baa33119a5f8669093ca9d1fb1cad6ef91f2a291f2cc47d6ef97a8599531f1ad1992823e739bbe62b17,
  0x242a54a4b516ab11024c94ab714a4c9622c53a90aa48d8a146e428d2ca4de32334a746c243d55
        ]) (by decide +kernel))
        (br 135
         (chk 8 5 2 2 4 19 (p512 [
  0xf2724ccc494cad9a4c6964cc973344b99b431e67a132cd2f57e10e49d66f527a59c7c43a9de619af91f3150f37aa425a8f58a9d33d1772b8b884a827abce4ab7,
  0xd66a2cc778ef9cbe4e99e8f13e53d3d6561ea7ccf6871714f47c7a9e34311f7aaa4ef79c944d55749c9ea6a3be82276cd4f6722c64f437cc54c0a6650c8aa5b1,
  0xcd56ad459a829a89ab8c7abbc59a72a998846e6250966f53c67a49c84b8c8329c49c977a97aefa1931334c5af6598a798bd4f18fbccac8bd3e5dea89523c4cd3,
  0x3d663391317ac6c1de6589700687bfbd5652b4bd1ea4baae9da4e84a5466a965a0e2872649f19c972568fb366a334ad4d49399a9998d0c7a9592c65a21d82256,
  0x98cd4305eb2d1559aa4e815447a99a545274a67a334f5958ef
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 16 (p512 [
  0x6f5335e67c89ad7d1f96c5d1a11a66a9a1eb4b294cd1aea3928bd3d68a125a5acce34ae5af30a5cb45ed15f229af52b51b1719a7c9ea516423e57f1b3a56f09,
  0x4b1535191ea66aba60d5953e6aa893598be47c9e6bd0f5162ac955e68bcb64e33427d2b5c976a6bd45e5457d9652c6572d28a12abf25acd3894a6095a5ebe41,
  0x5aab98227489244669d565115ae99b8925a275ea595255652166bcc4955a46d9a182f52bccd4e85699af915a66a0de68bcd4e25e852d2b4d64af38c89aa04a56,
  0xc7ad0e963bcb75fc94316a2e352b8aaa2948cd19b292f4a0a572d7992d17aa545466d16724553122b395453fa18674af8f9aeef14a56adc38ace4b3d8bbe4565,
  0xd2b5de47cc1a1a7f399e8cd14347d9a56c54aba732d0afd5e5a9ca52b0cac9c95b5b9de4ca8b31131244e31acaf25b1f77ab621d6e15e78c7d294ac5e96a56ad,
  0xee6ac8b344b5de9aafc8d91ba7aaea1c9d2a2f4ad1374fdf68fb3420c91668915eafd4617f3714a66a57351de75c9c77adc282a7b5ddf2530ab494a5a657430b,
  0x928bd2225c4be7c18df695cd59109f266c2aba87272dd9a50d2724f91093b355a50967832fd62514f511f3
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_7 : ClosedState 218 (0x2000000000000000002000400009100000000000000000000000000, 0x404000006000002000000000000000000000) :=
  (br 76
   (br 137
    (chk 8 3 2 2 4 16 (p512 [
  0xd17afd9a8f12523c5e63b9ea2a9112f3fea28aa5a948fd50d4ba98f34bd299ac3c9e89178a22948bb96810a1cf51d4108eaa51c69187a2ca1aa658893bedaf0b,
  0xe2211d479b1d7665879aecd771a34aba0e3c5ae5ecb31e288cfc94cd5e620ebb35cea7b1f67f8a75bc7fd6cfb4d45395260a35e629ca35d87731d6e832c2a98b,
  0x2c4b717a5ba8c31e5a789fe28df6d706b0d6b31fabb3483d589112c52f1fe71d467e2ecfb9abcc3f4d7599965d9d429d8e195ae1
    ]) (by decide +kernel))
    (br 127
     (chk 7 3 2 1 4 16 (p512 [
  0x7434dd0316213d4aaec549ed3e31d2e2ed5efb1c62dd075d8f5294f6818c72edf6831764392e9b89eaeccd71929838bb2dd068b25274a0e43dc6818a752906cb,
  0x5eaecd790c1c7987992aaaa1f514a5c617cc2a9ca8a55af3d13e8bab
     ]) (by decide +kernel))
     (chk 9 3 2 1 4 18 (p512 [
  0xb8a32cd2e38d3e38d1f9abec5b98af57984faf4a92cd061e6a3bd46397e5b9c6cd17a46d6e38cf579a444896eaf19a7a94679a7d161ea668cd3d5629f2959737,
  0x18f532c418c57da3e2cc83539cc8d9f63e5179da8a54b8d4b3d09728cde2d8a714e3bace362cca37d8d72453b3347ba8c579aeb31665b4f8d719a6b9cd1f0e63,
  0x7487d7a9ce3623ed72bc42bd4f37895332c9a927388b73a5062f54e7324e7abc453996af9491b3ccb75744698a4acfc8dd3c8dcec58c3c5e8bd9d9226b96eaf7,
  0x2cca2aa2969297c8f725ea39ad6c95252bb1ea13cb39d976a78f8fb1ea5d9c67dd6ca59f683176951aea7a1bcc468bb578f53a51f488bd538af445453d4888bd,
  0x487a9e5235c5b8f6f513e2f55e7aa5451a1e458974f966711ea50dc651a9ce6b126a2cca7948a8927a2c849398f354a496859dfe7e38ca9254bd9ad3df61e2a3,
  0xbb8d4e42d96a520e53a3e8783ea34cd29dae22290b3466a0f451ee7e8bb35e6a90cedc63e5211ae5d8d74fbec96ba6364b44699b213a5ea334cb196af11a66bd,
  0x5ccd5390b18e9491a97a175b2065da9ce35b9971f07cadcc5598f935df62ccb77182de3e74acce317afb2f90b334d725cb70635996ef941851af52a106bd5345,
  0x85ca60ebd236b72361e285a1c9f5e88112946cbbad8e2b77a91723640a16bd74996484e93e4b77192d276a2a4e4d485438d785af5f7430bb244a35795b59894b,
  0xfb0b3a7cb51515e2250a58e6a4446ba4f212c28dd446b95f292524bd1b6ba7666cd6aa1e290a9e7ccb5551534864e7ed145154f54e4e54d8a
     ]) (by decide +kernel))
    )
   )
   (br 79
    (br 155
     (chk 8 3 2 2 4 16 (p512 [
  0x63e4f73cd9a3ec433dc79a9d079d93b3eccb3c4a37a9450fa23aaab1bed3b28ccb1ee65c6cb728e67ac6b89f3075795b2dc849e3713cc659e6a71e6f758dfe8b,
  0x6d633ee4e41caf1825495ea57fb2c57a367996e41d4e0c52bc897d8bc4341d463ed5527a88c6c25a9c5b59846be4b1043589fe719bd973b0a52f5f67b9467999,
  0xf73998ea30af71bfc6b94e3b8f9578af42444a9acf334224b63159aa6bdca699a495ee97a9c29e7e8bcf5671b22aab94a1f29529612234f17a88c952b1669214,
  0x1cc7e98a93acce31115ea9a408fa17ae34ceaa19e7b9cec6af084a427371b5c41b1c7b8b55bcaf2c4c551c57e1257922
     ]) (by decide +kernel))
     (br 83
      (chk 8 3 2 2 4 14 (p512 [
  0xc3d5e67196e266629071911b6ba125dc957a494f515993a86bb14a7c8f222b8c3fdc7159e9073c42ea448120d6642493a133b21241a2dfa18c5a94241acd9a73,
  0x94cd92b1c208f76687b52891294f54084698c7b63a0f3b0cb7a9c62c2e332e7a3a4e35d87b20cc132e322ed1983bfc38a4e31ce3af98a788494c7a5bcce341b5,
  0x2121968d9390f4d122fd0e99ea0e5e9faf10f220906e321e7bb347985dc9e0e2
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 18 (p512 [
  0xdc5d963e5533d60e4d4b74ec3a62e3ccb39f8f34ac6c71d4c7ca5b0b28dae33cb71966bcf4fd1fb61545e23144ab2c58b5c969427ecec79b345b9526ba0d8f25,
  0xea51a55ae2bc57b8cf13d42bd62ff65cf42dcbb7e89515ea59689522e6f2d6763dd9a4eccd29eaf3142bd9a848c52bcde4ed6ae30f58bd4c83598e343d1b1ea9,
  0x8dc643e51b7d9d327a285fd5ee30a52befeb39d8e946dea3d4a2b8de21dcbb56c2eeb62ed2a3ed06e37f92757c8d1fe3c4ff49eb6a5a0c7f878a22c5235c63cd,
  0x3fc57c5e0e254cf1748d6588556cf7669551ddae196811cce3598731aee342cb32669aa4ecf31c71a16b728a3fcd79aa66f341c645295e8c91b1f68db8c7da2e,
  0xea98e6af3a48baa639a946b9e293af4389faa1be499bfe0e8308e254718d860d7e8a2edfe304bd176ff49d221469557863ac4b7176c5bfc12e952eefeaf71927,
  0x70e357a0ea57fb2c3f48d49ca51ecf317a12ebda78ee73a28a9638c71adfe1c4c11f67354ca7bfc65bc5ea2f4ff081519965156743748af1aea3d3cc7718f122,
  0x145dbc4c751896c1c7b0de409e2a37aa545193349ee2a393315e52a051b236aa15e66be431df7214460e49c8d3c5ea3ec3a4fb968e93ecaf9aa04e3a18f562d0,
  0x7c93349e4288c1ce35b236aa85acb60e4d6861123e52e839ad5e42cfd6389382ea388e236aafb0f248c1c83bfd76315353f5272366399f4f2bf437982ecb57dd,
  0x46a16938c53fc8d2bab77a85e9e6c5102ab9fef516e62ba6864cc46a4e62cb46291b118387a9fe42d273c88b3051a4b92751cffaabec4594657cc5748a37ad0c,
  0x26ad7515c659a4251bec51909749eb430fb518fb59d54a2a8e54cf9a7911aac1c7997a22cc1
      ]) (by decide +kernel))
     )
    )
    (br 82
     (chk 9 4 2 2 5 19 (p512 [
  0x316a1d88b41c0e4a4d56f47cf133c56de6749f6d78988d3e596a318ea395535d06212a3a44d743c5e93f5b9168371a061dd964a4fb3c42f5f649e0e9144d470b,
  0xf647deaf335e6e1bc8d3e43ddf6ada2c79d2c205f6789d29e9ec4695307418fb24e832449d99ea935caf4a88b41d4b4ec2dc5c8f96a6b92d7887b3e48b4dd06f,
  0x5f12f431164baa43fdea71cd47fc9e1e22caf24e46a04e325cff41b2c5b8598ef1f4f4f5485e619497235221dcb33d462b5c7b9169141cbe2ccfb1092673f22d,
  0x2dc8b8f15b91662c6c831f258a5f4b1f33ba18408f6628e6831943dca779a2c96a866a19c45b3c639ee898831d56ea99ec5a8df2f2c552b311667a4e12e6098f,
  0x9691dd155152d1c73d7c87192263a848b9791711248bcc3a9064888313dbb8def3c4913a99ec3ccb7459232f629131bd3d14e29dea29e0f1b2aa79bec53cee4e,
  0xc3690620c911c6ff222a91f327579353149aa5ca963becb98f3234b7459f64948b3ed0622c8354c0c819ea8fa26a28e39e8a29dccd444369073dc48f722c6558,
  0x39ec0b68d3e69668cf6831135b8cd4258e2de7a13558deca93151629c9a87b5b98b0926ad78d8aaa368b57844e7e63add353e4a70a72dde68b8c729d22739db8,
  0x5092e468b74d626a711f0cac516a8d5
     ]) (by decide +kernel))
     (br 81
      (chk 8 3 2 2 4 15 (p512 [
  0x3b14cf9487735c6797aa726efb06b1de666b94eb13985ba8a94c4d2533d277896f17a599f26b8b31e2bd2dd3f35d2c469f2bda2c1cc813792efb1e2669ed06f3,
  0xcc46b1c31d0e3592e154dc9090e8baa7076b95eb11667d91353cfb0a8cd3d66629cd719a6bc94fb1f73344d8e6286f3ed5b25cad9ee678ac5eb1458cce6e29c6,
  0xeabb0f73ed074892d0e69b8f6fb4189b9ce4a19a7ac7c5e9eb2528a78d0d375bbe445d8a5a9ea16641c0e529bb5c21e268b98e08e850a89491af583896ca6661,
  0x1bd3721cbba86669cdf63dccf1f67bca4c7226f185a4408740c4d7a42d6e234a91131cd27a2af445e2653addfa11a8725491122b77887718c877d88d11346add,
  0x40d0b1295bbdc92bc485ba422e12fb03dc0d0b7e8b77a8cd7dd5422d075e96e54e2e53c8b4ecbd1169dd1e068983b21529
      ]) (by decide +kernel))
      (br 83
       (chk 8 3 2 2 4 16 (p512 [
  0xc349ea3d4ee20497598659edc638cb38d8873d47f9ea4699c594582dcdaaf9ec5baccaf6b84b1eab30f7399ae469ea549ec1e4a139a267aa2c208f671a1de6b1,
  0x3681acc226f1458d750e7ebb9783ddecb31772f106234836bcfdc6175372347bc648c91ae3908bd35cf52869b8c699ca51508d7ad1446a4e7acf45e99a8b7cad,
  0x26f3109494f545844abc2d4d22d4bd97a056646d093d51f8187a9666965b3c3c4791e35d5d88cbfc8145889dec3fe268fcfc419e250acc21d7681a2cf64dc9ba,
  0xb5cf6164d719a899ae8d226f14388d2bd3f22d06e3107031e244906b31fe35e7a28662bfcd71ae7b18a1c5ae88a346bcbe322d48b20c8992a3e2564e604d7426,
  0x8111af93f49a98a899f27e9ec9e9fa89a0eff0af3dbc445a7613554cc69f
       ]) (by decide +kernel))
       (chk 9 4 2 2 6 18 (p512 [
  0x1cf6bb32c41d760fabb5896e8b7f8692845452d2c467a547ac95768716267a2c5a98e599ec2cd624a99e977988d244489fe57a16e340c35bcc3aacc46a2d06a9,
  0x1cb315e59a5c2cd2e24a2d620753e9ecaf21c1f5768d21e9710f599768b5b8852cc8b23238d1a226bb7a87b669293c516b748858c6bad8fb38e7a2dca9a7f134,
  0x5ba2e060817ea327894b5bacc8d31ca12325b81c4ca5eb34f5598852ccbd3b92ab17984a942f316a3ccaf34a0d9e15eaaa0d0f285969710e252bb2ce2693871a,
  0xcf389adcbf46a443d846c24cd6ba1e1ed475b8b70b12f6b635d2c1fab11a4de43d6f3b3ed664ccb32dce3418bf2cc59c3cbd20c3d61e89add1617a5b9eab3166,
  0xaed0e1e2bd1f72f1f50b45b3cb987d45e2644e3e42e86b72162ecb33c4378968b0e24a8d644a1c3f4de85a0d7ae35788308bb8cf550cc741a3e2fa6e1fa3bae,
  0xd885b3cf918d06af45a542a33d4641dd71109d42a93d4a4faf50f6c55b92a176fb06f21c5d7d87b50c6f45c677e8fb7fa0489a169ba0ef1166388599f6814186,
  0xd67daaa3c61620e448ce60aecfb1e27db3c631bd4b5ea0d5e1e6508de8797e1cca15d8f310746aec6f7f98b7a879a1c43aecbf41e26b11c617e8721667c1cff5,
  0x4688789ac516f30be11a8588138d078987b236127a8b5235febb588e31422c4cf7d9217a9073d49da26bd42de217a877c8630b68745dfebb07337b5c5d8bb348,
  0x4381b50746a067aac50b315170f089c2d6a4698e4a53f3fc9fa2f1331c2ee26a7a6e306bb9eb8c4550ab340d6e66a0c44e969da36195662c5762ccf623492a32,
  0x551c6872341cd1a579ea8b22610c733d95b4ddc6819661fa44dc6599ea7b42889aed1a35d0eb707aa2caf5db3c1fa1ed6e855999e
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_8 : ClosedState 218 (0x2000000000000000002000000009100000000000000000000000000, 0x404400006000002000000000000000000000) :=
  (br 138
   (br 76
    (chk 9 4 2 2 5 18 (p512 [
  0x1abefb3f59e142b733cb08fb7126b2b16e6797b391fa39e7295ac49599641a9457a6a7494a911963583492abb418953a4bb2dd2f45ab43f4fb4a67278a8e1713,
  0xfce949c2f4a51f52b21aa84396e7fb36864a4cb31ce36065628eef75c2c4e5f65b87b0f250962bb3ec7d9fa50a865ba2c17b3f5dab62dd168314acb7f9293fca,
  0x38becf52dd163eca10e34393f276593f24265bd49f89727e7a66bec719fa5ba2d063ed3715f9f141aa9e287a733d0a5659d72f1f6b1a1bfc4f9c638d9a39dfe3,
  0x5b94a17ecd3ac90ab69e9d28dc9df62cc94a22334eb1adf6c5958b7788b32de3ee715e9f8eb9ba1e2b69bd853915ecd24eb10875da6f3d7d87dcf4b17a8bb13d,
  0xcef3ad27888cd4f5033f4399faaf8bac41f5625b8b72c4792372d5770626f4125b39979459ebd48f94a7a8bd15e9ed0cf57da2247e064e43ee7a97abc917eb3c,
  0x15e87199af91d30352c5c9e91b66a4e245f643cfb8887eb34f114278abe2e3ec336567dbe5d69f0a37d92e3347dc6d2f4ddd623639e0d2f57a7a3ae8a47caf3e,
  0xecf628d6e28ca52df3ecd19651877af5d646ceb57a4f2f091294b7938a59d8fb66cf462851adc51b159a93871976bd2dd5e25ebd49dd71115e66887cf48dafd2,
  0x2f45ea3e3
    ]) (by decide +kernel))
    (br 81
     (chk 9 3 2 2 4 16 (p512 [
  0x77d85c8ca13916ad58893a1274bed2518e78b2d3e32cc197a9492a51d2739e9efb1e29cc4d4a534cf1625bae43e6ae3e56f290f933d0e5b976f110e39b1e870b,
  0xc47dca632334a5284e93acf93c64e334195f67598ead1d2759f29f27e7cce4f19ab9c949de8ca265d85cafc5cc64f11393e98b135e8fd32d9e27e939f2a3a1ce,
  0x7cceccb5290332c359de970baa158884aed3b11f59af4cba1c5c849ea7e91940cf53f4b74b8eb16f035093712efd3d49f9eb39899e2cf1f2818cd3ecf12067da,
  0xbee6e63a7c819d67d9030fd7d9debd1de3bd7a4f5f2a517a93bad062f4eb5d890bed251d67dbe4b74fc449e89eaed3b40d6e3f4f916b253bcf15e888bbcd717a,
  0x12ecd2529784392ecd37ab47da5ebb19a3bcfb94a6e78af481adca28b357a5a1d6ef50cb778cf493a6a9ca8610d094b96e5a9e2a51de7d8ef3985e95b3d7889e
     ]) (by decide +kernel))
     (br 79
      (chk 9 3 2 2 5 21 (p512 [
  0x90bd8c9eaff53aec7e93551d9e4f5f22c64e494fb33cf115ae919af58d86696af9142fd3c52112eb18b96333c5ebc4f53e61e4f42967a73424812c457c85ceb3,
  0x2ce38c89398efb32e4216e93bfd1714246df6afa2eb11fb111c65e8a14abe67a38ca3a4efb1f671a8438df6b5a187d9d74719ec72dc509c717958fd10f9e9faf,
  0x627485b9ae20cfb7faf45b9ae849fea51fef9719254647d85ec729e7cd1d961d2839385cad51924297abccf75c2c7a941554637d87eb3cb7749c653e5e08eb13,
  0x3d59e8b0837c8c1a7af933c7da94cd9a855142b14464e11b56bacf52c4cd7787dbfe32cb13d5edfe2847199a7fbe596678e94f5f643caab2cfb88bf4aa8d7a79,
  0xc2d5d671cd49eaddf214eeb31d1b7387da32e31217d8fb75a0dfe7b17a669c63ed8e464fb7396e05e9b8b163bec18d1957b8cb77f8ef2dceb888b14f4a1baca5,
  0x8b5e5a3a6123c50f444f91f2cd11157c848cbfce941bac10e9babc41cfc75a94b77f9432dc75cbdf22dcef88b8c4f4b13a54e6b9113e5c71b1217d86b95eeb38,
  0x3bc56897444a53d6423d67acf28449d5e4098ee726aa6a722967a63902ff16150d7af91ae3e4ff5387
      ]) (by decide +kernel))
      (br 103
       (chk 8 4 2 2 3 16 (p512 [
  0xab9cf114acb978fb2bd2f2c4a716297c0c7eb2d2e12eb116252b2c8305dbed5e529967ac8432922a74a94d50cb7222fd3d459a943ed195e94b359e841c2d428b,
  0x6b332d4a2c45ba94b55091b0ad43b2d2aa725247ca70ea508e775a0ccb9a9092525e8bd73a0ccb8c96e2bccb7ea5c1e57a748e726a5b9eb211e2e9528a74889,
  0x5a0af7d9d66590e9ea0c732dd4a910b51665ba942cd4a5acd50658a844187aad44758a2250971204a50fb9fa5e95c647a9fa7dce434a1652963211fb1157a541,
  0x65d4d3f2dc27a78af5062e53d4bd
       ]) (by decide +kernel))
       (br 115
        (chk 7 7 4 4 0 12 (p512 [
  0x17d9352768ca6aad848bd938733c55e2dc62a6a93cec95c5c3a5134098e2f25f1f52acc9b8ad8d8bf958253035e90e7fb14b115b19758528f93c46312dbd66a7,
  0x12b0e64baf42673542d1957962eb31c2269125d5e21c9fa9f0b51d4a2b4754d495abcbf588bd42cb1162bf758b181a2c9597eb70b
        ]) (by decide +kernel))
        (chk 9 3 2 2 4 16 (p512 [
  0x15b82bd96668e68718e57a2c27e57ae4eb15f09438872bd169558897a84f11de95abcc71cc63a2ce92aa95a8e35d2757bed0308b899deeb19a589f67fb2d4b0b,
  0xe75a9c53a5c3f5424b94e5b89744c8cbee7225576342f587a2dfeb112f488d717e4652789a1cff0ef335065a97e955791319af90bb89abc424b53e48131652a,
  0x879f653acd2e2dceb257452ee7a3bc2bdfa5aa4e952dc659f6a507dbf5165b90359a5e2217e758bd5da1c972567a972ad97ab38b85d9f66b95a6394a872dc4a9,
  0xadc4596ec527a5b84abbce93371240cfb62a5d2788a948f9f626a852b4fd508bf1faa13ec50a95161faa9a1c439ec5f9428b4a8ef116409619aa86eb3f5032dc,
  0x4971f42bd8a93bec65a42f51c69ba5e7ad0c7d8e36296e65c4c38cfb19653a3753318e39f93b5ba062dd173d7f8cb27a849feaf1d2b71f2b38b93d106bd1665a,
  0xe54e88aecb1a369d9ff0345adc7196632ceb77850ab66a939431bcb720d39166758ef49cb7c18cb3ed39c8d859a2542547a50d147d8fb4a9425ba5ee39e875a8,
  0xd5f22bd7a1ec95a36f953a222560f2fd8897f4ddf297172489e2a712e94a85663c4e346431e27291125a942224a19ebe450a4317213115d829e36f91fe11c78b,
  0x4f111f2978794a8693e52f0877d92f8ca555e2ec873c44be328b2254e18afb4b8d726eaf25c5da9e26ff0fd5992a5f976242bb2fc97439ff1722625e43a84972,
  0x2f334bf2cc8d90e718fd1ed16a71229796a6697e3f4bf3791b38cfd3da544e52f758b37ea86970ef2fcc5538eb3f52e2ccc5458bb3ace30f93f61ea7106b543a,
  0xaf3c43ea1f
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
   (br 150
    (br 103
     (chk 8 3 2 1 5 16 (p512 [
  0xcdee639ce97c4d0b1eb0fa18f32fe79bf474af4162fd3d56fbc96f54eb309a791722e4ba5ea9a16fd15e5c90b78af47ac3e3e3a47bd4cf11e2bd584ad9596b35,
  0x91f55447eaafd50e7e4a5214fd6b0b2a6a18f14257a569435a8b5548b331cb92ed6e424f185cac638f72ec7ace4a9cbc5d95a5155148706172fd5ed86260832,
  0x7aa68bb2cc92a9abd1e25468a44d2a990f2cb8ba225f45c9ea57a2c7bacc898b3a7cec799674b9fbf45663e4199649509898899f63ee224c5e2bdae887a95559,
  0x3c45190f4e93e6359a0f271e62a6f5444e95d845bd56621ef58f9e2b721ea895189a3e44e8725089bccfb5aaa44aa1e4baae496ca24b0917651966acaca92c4d,
  0x20ef117683a1e4fd5353686f52b4bc94da1ad42f62709326849537a884a9af5658f5
     ]) (by decide +kernel))
     (br 115
      (chk 8 3 1 1 5 14 (p512 [
  0x27cc94a286b5ba521f7614c4e99389f4950f8589f0bd2bdf627cc73ceb6831f67b1f68b668d2e15551c52517a94c2c8d29685add5a15ae91d2bc8fb57af66b09,
  0xa547519d679c84276a315b0b899f29590b838eb62bc44448b6296a41cb55c883af48bbe51157911223134bc838b77caf488ad483a232152acc7baa2a1a16839e,
  0x12b3ec7b12b20d9b0b2d527216eb16a838f793a8ca1a6a26a8b1e6a3ad9432fcaf49d354a90f41c8ba0ebd41be4419d2446563
      ]) (by decide +kernel))
      (br 133
       (chk 8 3 2 2 4 15 (p512 [
  0x1234c553440af56e4ac929f65ea570917a83c9d3e26a5e96e40c4d32fd17952d43092106af28d0f1327c83c9c8fa26908eb5dcc57a4c51f02a9391398b156ef1,
  0xf29d0bb7cc6ce35e8f938d212ed093dd6e3357119abd04ea1d6b1110e5ec2562334952c44e98ef94ca7c2b4f94fc99cd5254389d176a315a46a1e5f976875e8a,
  0x5a49442652bd5da8c51846942e32525da8df22d5eeb71f67b8bb28d31438f75b955589d61628b28cbf2dc988fb5292abd7ca64639c66155143c8d1467d8eb849,
  0x4ad6a92abc45947425392b48389d759167b57af46592b25487578fb12abf2bd16b116a21d7a54aec948f956c69424439f2849ed7a494a5234bd14a7594258c25,
  0x129083
       ]) (by decide +kernel))
       (br 91
        (chk 8 4 2 2 4 15 (p512 [
  0x608d88a52c53e525848c52d4a13c636e303e9fa7abce263d4d7878f53ce3e35e363c438e8a5a94278c4c94a3678bd49f13e50abe2e1ea8fa8d0f15a79a8612bb,
  0x951324afd3a4f1252f559cec3f5094457a22f457c98e2cc8b22e7303ba3ab6c779cac87845deaf9445671b1fa549622948d45d139d9f235c74963114851f44e5,
  0xcc8f90290859c4cf9949e2f327a24ab388a428f8409e2f30812c652f50f779a2c7b898789723cd163dc4cf57e9255554727c59ae6134b1131de879e2a3a2de64,
  0x35c4588997ef73f62244cb935cf58ba
        ]) (by decide +kernel))
        (br 88
         (chk 8 3 2 2 5 15 (p512 [
  0xecc53d5a8afaa24caec5fa5ca8a4e44d1f798ad5ea8d1a32c5f96650850be4cb4ad145797e5cc945dbd5fa3d446c9d5113afd5484abf4f747c426268727e6b17,
  0x54f51674595bccaaa624aca920f27889ea27ea324ebd4e62617665be4f33d61e3d5432f642235d2b51f21e69d13abf2b4bd43dfaa8a2254c942f57e335422f45,
  0xf68fa861f646d0d51ad88f9c6bb4a852c2511111aaa12bd2c2f5ae8f514d84a1f4354511909fa42425e8a3694a25ca53d4a138ebf1309f5e98e959f8a52127ed,
  0x668cd19695c3d1b9a8bd27c2f61266cae8a2b54a57d3543c2eeb66591b4c61e997a8bf32ca2b5a9aa1c5092eaf2643ad3a235c6bd132f51325e95b1b4abe47a9,
  0x1552ab275149f0e32ed2afd08d
         ]) (by decide +kernel))
         (br 76
          (chk 8 3 2 2 4 14 (p512 [
  0x157b3111b799f2a2cf441966659772b4f8bb2f489857d157afd43e6b171297a86695543545f21debd1f2a11ea7ca5e2e14265bd4bd87831cb362bec62a5e22a5,
  0xf145578639457a8fa5e97713799072edf2fd127a2a427498a7e87c95ebb106a3438227453157a63a8c1a4f97a9aeb31f26390ebb79862af4f50f5878f77c9453,
  0x9391a2052b5511b453157a0bf46952953159b110812758aa294f17654a34b325c3147d59976f51eef179c4c255f223689accc7445e620f1b54c7cb1d3e2cdd30,
  0x2bc3c52a9493a32af4f5152204
          ]) (by decide +kernel))
          (chk 9 5 3 3 4 19 (p512 [
  0xcc9c47dea7ccd47a9e234a5ea95988b1ec7dacca30834953a3ee52bd226669468d14638c6097af97d8a32ccb99d997270cd4bd5a60895ab5f2614fb5ecd612a5,
  0x5ccd0a320c9f7d92e4c4d73cc519ae8d5abbc6b8518f320ddefb43d7ac50fb628a35aaa435d6a2d5074f95f27888f73ec44df687bcc62917789ea4f50f41d117,
  0x77a565ec3d1b1fa749e27aa1f179aa7c6399632d5e32cef4b91f2b525518629297a98ef3898a30ad2d4cd6598e518c12b51a2b271bed1b93be60e13e63be61e3,
  0x9d2e5463e5ae5d8f33e4d7598f93bce971cf4789c646859b5ceb798c535caf5e871af5772b12b7a9fa98a7a92b2e2e3d47da04bd1ae63cac5bdea719f6f91f2,
  0x8938c6a8abc65b343cdaeafa4f118d9112ec5d98ef91c6bd0f3719027cace1e2eca31c65daa2f92cc14577af52a2f58a7a8f95a953310f343e227e9f27894325,
  0xb8cd4ad8a989d677bcc6296aa90b57c9ee79c9c165f6959e67cbf6223ecc12cd253347e9453d51a7da4ef90f77d88d4198512e954ea4a25572bd08d7e95aa184,
  0x6b52d2ef31663ad097990ead10f3b1113f62684aee2ea31ee3de76a5945939256b99a4958e335ea2b6a3a0eef57c778fb2ce7a92bdc2c83ed7b4538dde63be46,
  0xcc2bcf111a87c5c814450e798f65aaec7b9fa25c75a268712ef3888fb3bd212b60e0de43c4d763a4ad097c2bcd354943ed0e3baee121d7390b53367ca7a8d378,
  0x832d50f1fa97234950af7d9c68713a28eeb38d0706f71c9cfd578b54948b1ec9759be47c88320497599c7171066b8fd4b8d2458fa56b
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 154
     (br 124
      (chk 8 3 1 1 3 16 (p512 [
  0x94c925998b524ea331c5ac954a1c7251af2b3ec6592b669825d96a92e553f0b216739372be579fe9d43dea5a8e714e5f9ea849f7311965f96653d0c53cdd9b1b,
  0x82a731d4a254214c73d8e6a725c2959675a2d623d454dea9933466a956629dce14e0634cb2cbb95bfcef166f131d3e257634c56a274fd5fc3c7e99a4c456b352,
  0x97df55d1665d8a15790efd17f25196988612844b236563048d7aa4a9f162e711a92a947a9437d97e7395b528aa9ea972fca5958bf46b34669ea1
      ]) (by decide +kernel))
      (br 126
       (chk 9 3 2 2 5 16 (p512 [
  0x633cc721293962639fecb4ace3176bd4f8873dcbb9eeb133cc2bc4928ea4aa855e2bc99286bd1321ed7a67c4c5799ecb1626399f1f51858a1c4597a9d31d7f0b,
  0xed46588af658b108346a1ecb678b147c7abcc5733c3ce569d9969f5988fa7a959ad4332c8fbc4b319e59a0c79966a12fd771719e17a54916cf2c47d8cf41a657,
  0x3a55d2e38c92af4539ea813bd3e3c4873d4cd4c8bd116e331c4ae12a8aec3c942cb7f8bb106b30b159a62cb16fc3d0cc19e2a9c7d9e5fc3c141798f3a5af49f4,
  0xa0d7a176511c6970cb2ed624192ea17f89b98e9f30a63a74516b2b79135396f9ba347d8bd4194665a5d9e29e9baaafb3fcbf2855f09166234735391fab873245,
  0xd429918e31cbb14e5da84975888317cbb5ebfc2f922235964ca727d96654ca329c5c97a97418fb5db3c2ed421ee9bbed9eaf1425d9f6144bb468a72ec4f945b2,
  0x13108d5ca82489668307da4566668fb2cd8e2f4c75388b5d8cd21
       ]) (by decide +kernel))
       (chk 9 5 2 2 5 16 (p512 [
  0x76289d0958ca6e318795a44b9ee59a2f19233135687bc6582216ad4bd5795af46b97a4f895624ad8cb34718b11c5f662d54509ce859c633ce775c9431bd55f09,
  0x731eca1538fb598f7518eb1ed3131dfea542c3ad763acbb4189f20c8d13a39a36857985da7c7da8cbf85879c3cbf9288d3fce94966ebd1515657a948832cd4b1,
  0x2a8b327c679666b2fc59a9cc63ec55938d7143536f274a9cbf232749f6a34686b9d65f98ce99294d33d175d8d72ed131f6a34acbf85a0d7a3045bd163d90e20c,
  0x494739422748d7a99a15a6698d66835286300abcd4e7d97e8b12f43d4e469ec5885629de667aec4ba32468a76797ea311a28cbb5897f172ca4a852ee35b18365,
  0x8cc5274e91acf7ac3c2cd621c45da342c4b92ccfb2aa71197274e8b12ec589774d31a9d46b3dea30a2b6be28dce85ac4f309f2c6aa7aa359a19651b3c569e6cd,
  0x299a8cca5464ace72627f8914c52b94a4255d76bd78c2ca5931908a533ca1cbe4a18b214967a4c4c1262bb24a49e7a4688d5d852ae51b59bcc388ff5894a3c47,
  0x9f29cf17ab2dff1b2567192929458a564eb3dea1d69b9ae749ea831eacb196e308332cd77a97abb7fc5c4ca3262a4a1c6679968319a993153e2c4bd5f84c57a6,
  0xc533c5299ae7908bd33e4a17659982f32c4469769cb3c5867a668cd798f749ca9b3c992c53b2919f257ac4c739e61ce63bec33a7ed70f35398e6baec3c5d7430,
  0x14533c7b9e662bc45393d5d92e7d9ce67962131275e62350629d763ec974faf4e778bfc272ff3ed7a5893967853af4
       ]) (by decide +kernel))
      )
     )
     (br 158
      (br 124
       (chk 6 3 2 2 1 11 (p512 [
  0xf2ccbfa6f3f31aaf8bbd42edfe5162e819290b7bea83170e70366cc411b2b2ab0f4a9c68fa065551f98bf44e9335149d669c71116e2dc7e96ebf39e2e77a2325,
  0x4ec3c8d21e8baca851df450b
       ]) (by decide +kernel))
       (chk 9 3 2 2 5 18 (p512 [
  0xc565316328bbfe822aa87ae45ca54cd1765999b452824699a991765399a5998a9f08343c7b4ad0a17285314af3993b1e4af71adc44d0a2c44c9e4834ab3e22fd,
  0xa56278c943162e5449704bac6b98ca7eaca1f652aa4a9eb4d26e14eb93d51a878f53c90f28d2ecf145284558cbfd622dc89a64b1334f51424ec942c555878b72,
  0x87bcd3e232b547d9e12acd2d46297462a95ce45ce32522744ec3d2b4e57a4ad3b73c0ccf7488b28c4fbccef2a5ea3bd1939d3f146599cf031e6a0bd428dae7ab,
  0xd5e29ce3898af5dd1435de65aa321771b19a731469d4688d3cd7a16e51b5e073962c44629123354643c8913ab0a82215e81cd6e5e95259ad54a2d44cd6a758c5,
  0x595adde64c4cd39d132273f19a2ccfb4f9ae3ed771b1763bec6731e68dc3ce31ce7d8e3898cd2d5419dc84819ce7d8b72cde64ec9da354a2dcbd17a2c2bd7da7,
  0x2c850f5047985ea9cb73cdfe7dca51a234cf7abc459a1e659d673865a6ee935d062dce7958e340c52a06b739dee4648cb5d2b10695b9df627c28ab989a3e2d4a,
  0xec4fca1a2c7b799f649d963ecb15788b4ad3f10e57c5d76ff23eaf92b57d4316f5349e265154727ebb8bb3e52f528294a32242bb3ac73ca5fe4e5e63fc7fcfca,
  0x8b2133caa830516f3a08535431b3ed4511b52a061eeb729c8ba96821972757ca958bfc58a8a4eb3e6222c5896e45a8c58accb1a36a71895956e62a946653b133,
  0xe32ec7f9f63fd6aa2b342ddfe738e72f58a8d2c42326baf4b732dfe879f628cfb738fb132a0a528d91a819f6ff22eeb1d68b9ce45d0fa0a95
       ]) (by decide +kernel))
      )
      (br 126
       (br 160
        (chk 8 4 3 2 6 17 (p512 [
  0x518b656692b162fb1f2b3227791455e962b2c6462a555e3e4b749d0b4eeab1115119abda2f8b1b54240e165f8cd1135fa7666a1f1717f0b5e8a12f50b2ddf325,
  0x9a32a68adc4e8a7a95343d07089dc4f3a28f2b1535fe2f5f2334f93feaa44cb73fcb1a5eacd56173118ab2a725d8f31f6468fb3cd612a6e3a39192353e2c6734,
  0x8a1dc6725d3b7999a155359d2598cd45d425fd15621e6bd2c44195e74bfc515fe4897b6522ec51c695a0679d556e26e6592e8387749d62ff163a2c5d3f191ee9,
  0x44cb15995741d2b56c8bacc5c562a1bc9f674d145652240a1e4b8a6a4532c510793ab25b887b35457c858d0d3741dfe79d54898ad91b132ed0327de6f512744e,
  0x6695e7fa0e4887db355913a07610aa93de47f917
        ]) (by decide +kernel))
        (br 136
         (chk 8 4 3 2 5 18 (p512 [
  0xbaaa6465a1e53cf74bc4bd455fd2ab97d895335178c8577794555477aab195793b3eca9a129f90949e7638d16bd55ccb27ea79b965425552e48ca5eaaabe569f,
  0x5e5d906952a5f687836becaf0d6a313a8332d2ecf0f32c5f628e3e28a5122c79989650e346d153128aae8e398a56cd262514959c976878985de155e0cb394acb,
  0xaea7a769389542d6222ccb2ec58bed0f2b283b18833ccb30ce41adca2a72b12772b9f846ae47da3e95a62b184858b8c43bec7dc2c71a165bcbd5f55081accaf1,
  0xd2e46ce57a1e629ccd99c7c2cc9a1dcea972fd6216e8b11aa708d84a8d77450cd21d4e19a5c9f2f32ed4623287579312fc46d343ccbb16cbf8f96998d1562952,
  0x7d5898a234214cd5ba12859f4c5a6d94bd0be90ab29952e5f91a1e73f19a89a2caf548a36288d3ec3e4ca970832e5463151f5395f47097ae4cd2b
         ]) (by decide +kernel))
         (br 76
          (chk 7 5 2 2 4 12 (p512 [
  0xeff095a28ea30aacacb453157b130b383bd44b9e66687f99b071ff0f7c87ac3eb2a68fb1eb0f13a7fc0d9e2b278af6263fccd0e3669ff5b12b7fa54acc4e1731,
  0xf73bd373ec3ece385a1e8bb347892e67850b8c9d3c6164ae2eaf1de50e2e818cf40d0faacec286aa335c621e83d565641e6
          ]) (by decide +kernel))
          (br 124
           (chk 8 4 2 1 5 14 (p512 [
  0xe8a2555f516ab0711765cdcb28afc1d0faacae723fccd1430957443d9a7fa5f55988871767331cf1928e310aa129621542514854bc1c98c3c25cf1a2c5d669f,
  0xefb0a4b1740e734519a7f850ac4f3254bd84a06ae851b1c65cdc779629d9e65ed2c85a1f2f2c759aa92f2fc56add4b2f64b311c6658bb2dd1a2eccb2554243c5,
  0xb712aae8855bac2a184c948b97a5b879cdc50c943995e2bd4baaa4b2b1763ccbf2365692af45ea6e49555284af95ade12818ff3347892ebd26e3c4a1235272dc,
  0x12f551fe95053bfcafaa8ff2bd2abd1feb71622f50b1ec8731c
           ]) (by decide +kernel))
           (chk 9 5 3 3 4 20 (p512 [
  0x5aedfe23e5998b852c3095e45fc9452d0351862a7cb159909273595dd362e0bb28d1a7898b6525666a3f4d09daab0a17e39d54c53c69b3119a28d7e89c9616bd,
  0x2697aaa1f6a6d1555a99534be07310812761f25678a72264ad13539ad310a7b29718992a66a0c4f841c65395395ee30da14f2b41c0caa98a84a6244d064c6a69,
  0x98a7266d5412a1253a552e226a7cfca7cbcaca7f3703ecb332d154db2b0a5152aaa9715567e5c607191668f907578bb9395b50d079d89528a4aa049d89ce4a2a,
  0xcc509172f18788b0d63da9c48aec28a8d1a28ca70e62dca7359197d9676511a3be1e8ca7d065bc672447553539084ae55a44d09147654bcca3a8753999b45276,
  0x69b0b056a5ca133b09a2ac214e5da343352e60446cad3f509d67225ea1aba81c6539a8bfc27cde49cbb339191ccee262852549586f2de269178a061664588b71,
  0xace69a424539eaaacc4fbac8a687b43c64cd19a8c94559612751595ca26952aaa1bd4599ea66a3e81895556b3314bbcc2fe4a4e58342525aa9311f66692b98d5,
  0x99ea1774584a3487a32b29e427df651a26972564acb340c75a8863a6ea192892c4cb99c86b1f4a18fb8b57d33a289545c3c92ab92124acc4f513f28cae99d144,
  0x56a7457a5422d2a538bb28d198
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 146
        (chk 9 4 2 2 5 21 (p512 [
  0xc6061e2d72be2ead26ef55b8af2ecb727ca325247c8fa8cbb27ce375ad45b87b28cb75eafe1617638d746b89ccc4f5bec5cc0aba4e451bad6a28cb55fc2e86f9,
  0x724c509a68a94ea95e6f52228fa6228d7e4c4bf1c651ac4989e2a54e93f3deba163172f55a1315e95a8bad48ba853e1ae146bf3dce7399c6bd0e73b83e1ccd74,
  0x1c6b78b8a373ba56a21673c0caea5258acaa699af318aeb19ae950a942b50f8999e152b52b45bd054d52bc458895a134d5b8a133c5a8a12d59a252ef2a53ab11,
  0x145554fd5340d0b079b150b66c444e94622c2f66eb728d0b81ba442ecaa98a37498b437385e9468f96eef146e71aef71063d8ef8fbcc79acc5e8391c6b72c616,
  0xd7a75842dee46dde8baf5d235ccd2f4a9a6e166f73ad9a4cd7a3acf32cd3ab50e32ccc5799d277c3c79857b150b4e9d6e788a7c62a162cd6e8b8eb6788b425e6,
  0x74647bc2d5ab110b84873bcceb444e9418b72325ea169512f42d7aa321698abe9d5a8a11ce79ca47ba175956b3c2cd5a39d6553495275ee20d0f3153f4ac59bd,
  0x371e6735e95594a8c95abca18488b2cc7556adc22657aaab54a99a3ccbb39d4615eb54accd19b0f4e8f70bb28d6ad7748f339d0f1e685946bd256122cc21d42b,
  0x759e683232bb888333a62e2eca3976e939ca9a070985a8c244a194851af5ce8b85ca1e7b91344a9c1aecd81a16779eea3888739eebd31439d655ebcc3cd0354d,
  0x39c599cf0342c5a97e17ef7a0a5e3acd72fdde35d8a858bf3bceb57c44ad1ee7984ebcd4d8c873abcbb85c2439e322bcbb85a44739d21de
        ]) (by decide +kernel))
        (chk 9 4 2 1 4 16 (p512 [
  0xab1b21e84d756f31212176b1a288d12f6511b4523684a8ab2adcaf9aeb48bf46d07a2aca99668cd1c4ef0ef1c563454eca45296e14ab52ecb199ab798ce5f2f5,
  0x5f595555d97d212ac9d27b9feb713741ef72712783d0e9a2268baab4327675c9ca1aab7d4eb3e5215f46df49d25f4323628e0e8b93328a99d2d2f51d65939372,
  0x2c309668531630940d3b6527e45a3623469146a522eb1849f74d090a368b050c86faa6a9de67d8b165890becb12dd5e46d174fc74d3576ff22681891af8f3a19,
  0x4cd5145b8b750efa8d0cda2aaaaeac642f3a08cd2568fa3490d049099a3d92158c2453efa998a7c25033356e9c91319a59a86973ed33452129fa062731358d3f,
  0x487c845351a26ea2b34b908d5c9139bd9642236b729b092129743cfb98bcccea8ab099daaa6274bfd622945bb345ddf42ed6e4e98a58cc487a2e1df0343d6230,
  0x18f78bbbd512de6216a83cc656f908b33dfe1e6285077f9f65a8fb788953de373121298a9a4251a43c5cc851b534fb44d0979a2f595285da568d26e5754d93cc,
  0xd6739f7317985bb2e93d6c8bcdc2bdce79b143ecb73aebb19166575e675a0e3cdf63ed6b319c87bc644badc8d39c46bcceb4fc442f4bf7da4e5b881c1e522d45,
  0x7a11345947411472990b9c2ccaf8ca4e3a56e3adce57d27206b71f675b9d061667dc4c5998b37166b716e59c7cb7abe3ece39b91ba796346eb62dcb38fe147b9,
  0xcb2f5192dc206a33ed
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_9 : ClosedState 218 (0x2000000000000000000020400009100000000000000000000000000, 0x2404000006000000000000000000000000000) :=
  (br 69
   (br 133
    (chk 7 2 1 1 3 14 (p512 [
  0xe9f98e2c4fd2f62a3f60ebb25a31e7e41d2f5dbc45b92d4d53f305e62f576830b72958e2f4a5408e939e2a7e879af5c64552f78a444fd0714a5bb1d5338e5b01,
  0x4bca52dc97a869a8c7609129f8c11c73f4d65a31dfaf32a
    ]) (by decide +kernel))
    (chk 9 4 2 2 5 20 (p512 [
  0x6cfc5065e94a5a997992d46d254a515136b31ea5916f36a7a59e5aa50fe439ea23536a125a9ea2a92a374314a83907294b23aa2a7d1664ba2a38cf54ccd61eb1,
  0xec6350135c822ecda78a14f6b72767f9663f4bd8aa0e4553f2dd2db883131649529528bd4bc241c75fa7aca4bcb494a8a31e4a25dfb6724a96a362dc92c45413,
  0x2f3ce7e4dd291fe409fc28b5e064bd2d26e969ce74926c114e3cd0f4d82f51a946094b032b649a1e97468d714e51a34cd1f50127e29d7640566819293fd0387c,
  0x4a44098e4d9770f978c5a97374be3243ca5a7ae7928d73c49da1e80b9c949e2ac9eb419693725a78c044065ebb26c92a32f3b391b494ff0a53d47d334ff80923,
  0x660ca424c7b599371b798a527afd40c79ca5354547991a80a7a73c6d222bc598ce43bcd76304bd1665dbcc41d764b97e7b1e65d97a87166e787a64788cd2f5ce,
  0x949759af46297ae332e6b0f07e9e2873fcf35386f1ecb348843a0eaf49aec439fe22a314a52349759e5ae7809354f45ebc418e49a791227ea528ca980cb43c56,
  0xcf328d7a8d081a949b5389b63894af4cb31dfe35c59b9ca93fcf640cc12fcc70c752a6d0e0a75998ea517a59a5c31e4a2965367798a714e305365492d59a942,
  0xfb24ae7799fe1464ba3292bcd7a830fa668ff1fecd39c739b4929ae404f366a7b3b1cf075287b2cc1dd46f32fd7a91236254fb26ccb6095228ca714678c05ce4,
  0xd3559e5a9eb9d4b01182598a10c8a7e9ab1e5a9eb041ed265392f5dd353f936b3096a4c7f59aa54a3156726e8d93746eeeb323659b0451cfc3f56652a5d7af30,
  0x1f6439fe4dd2946cffc6ae2bd12a18257cbc25
    ]) (by decide +kernel))
   )
   (br 158
    (chk 8 4 2 2 4 13 (p512 [
  0xda8a87bcc8bbfc9ac2480abc8495e8da449692d4da1257a0d4a5858d5fc992c43c4ff4bd6e58b5c3dc04afa0235cbb3dbcc809aec5a5c7991b62e0284a967ee3,
  0x44e72662a4b569469512459d27697d857a2fcb31330f0b35daf6a62cc494995d96679adc595e67fa5ebd54e7ef11fe63d034bd6e3cc80adc99314cb4552e236b,
  0x367d95346517a889b1335acd5038d9413f452c05962f4cf26b175d87732cfb45c8aa2ebb579512ecd71335da5ef53f42ee5ef39fbfc2dc7d265661672d5eeb61,
  0x64d8525f5b15f611cf532dd0316e798f34be6aa9cfc405
    ]) (by decide +kernel))
    (br 135
     (chk 9 3 2 1 4 20 (p512 [
  0xb2fd0e3fc39e9e5aa6ca79365aacc94b2d2e1ec539e667a6c3da52b33fd06202a525cf371863a6c7ea445aa1d4312abd1823057a65a2a990f54259e8aac57735,
  0x431dfa96b3c59ac44bd33546ba96a9537250a5659828a8fd14a5ea44c517a7ea6566266cf22a46a5a5ab9c29d0267bcc67a66ff22a59bf5362f57e19e639fa9,
  0x67968b74252d2fc74a36b3282a525b15589374cc23b1d1b2969bca4a1c559e9b07b25ae7564f32dd53a08cf0f76738c97b2e6646cac96ebb40c5dbcccba195b3,
  0xa9d045dd5bae9675749bace79ddd5b3065e8d90914a5b8a899d09ae9f457d4a5b9cea9852d4509aea3473b365219b753f5293062a4dc73976c738c2656753103,
  0xcf3588599edce49d2f0e32eeb6286e92536d6457a7ed444a51f59a866162b752da739e62eccb638f371cb6ba0a5539667b52cbd2dce70ff3b8185d94a3dcecff,
  0xfe5b598815dd74cb9d863aecb35bcb4aeaa654e9e8fab632e6652ccb9b937177535c567197330975990665b1e5a71d643fd4a5d96b564cd122bd798529668acb,
  0x17a8d2fcb73dd451b20d4b2a2bb998b319ecb9b8b729c7f206ae9ec84aa6bb175c2bcc84b2e77290bba98b346e6e1ec5da86cf39e662c4b339c0
     ]) (by decide +kernel))
     (br 72
      (chk 9 4 3 2 4 16 (p512 [
  0xd90a6398a60d050946a94bd8e799a9e304e784852b0480ccc52c24305e699d3cffae88d966f366854b3dfa3cc57946739e61544739cf3d397451d3c57bfd7b35,
  0xec94a5eaf7f9151fa79a8cd70ee43a0e6babdc6bd15d2e8fb2f682334bd8a8f19281ee9e66d745ba4e7891b668e35ec9466d15e61c7418085d10a78a36f30a39,
  0x4badcff469ce24ef3669337e8b32ec599e28dbccb3b9e524062a9917f92a2a9ba8aa78bb4eca32cdf628aa321699798b325cb759dce2cc9491c5d1664bbcde22,
  0xb3d76669ae33c99a6f711828119a99a3681ca45b902c49ce808a160d163227ef325ebb18228af35b8c173d74fd84850bccfd0c599a3e7b1e697236c1a0a34182,
  0x56ec52542bd2a5046149c59a9e812a22ea12852a56efd2521672939c63a54f53a85da54fd175027d1371363299cff2043f45da0a4a791e681c6d6ecd127ae8ae,
  0xb7202159b4c95270f323a9e93a0
      ]) (by decide +kernel))
      (br 65
       (chk 9 3 2 2 5 18 (p512 [
  0x38f32de527b1464dbed4a8d0fd265767da027383badcaf28c5daa45d85b748ea739671dde6819492716e5f9472d0ee51bcc9f8af1f57abb7884f54c96cfdc70b,
  0xc677968bd39e2e39e121ec7a9fe93aec7fa2f011fe4c946bd05e638a32de4e9abce7e35ce7838a32dcc707d5097abb40453ad59e31ca11958233ca70c194a6c8,
  0x7a99a60ca42ce5a7b79a64679fe79873c052954d4135c99bfc315ceb7a05f64a5250f340533628f354dbc79a028541cf64953f4dd354a47b25aa9a6b014da941,
  0xaf4d22cd671462875d3e90efb7393f16c3b99ea34d8813fc719e2bd076e73dbcc5996e3d8a7066b73ec7b6ba0215226d8b2d73834cfce7304a59361a67e9acb4,
  0x4a9968e33c4f62a663cb45abed9e8bc045062a6797a4ccd72f6522dccf9b84baf66aff09b33ca34ab9c145969e235e965ecfd35359f625ab52cc4652e4492a53,
  0x952963f56b3dadcfb54c3c55e518952d4bd18354d02639a59e38cf54a43d67e60c5d6e1dc94b3d533daec22
       ]) (by decide +kernel))
       (br 121
        (chk 9 4 2 1 5 19 (p512 [
  0xa5a871d04a2a6f5f50e7e38cb39a865504e34492d4a42c6529f9c64fd2f23d942f52da29c6894d6122b66708f2d2c2b88bda0cfde2596324bc2f65a97cfdfa97,
  0xdabb1765492f92aa22de82f114a4c93678d145d9ec7ebfd0e214446ea4c8b39aa4aa533c3b909528afcb45b44b8c5d91f5baae3ed8e71d147dcdd473f13750ec,
  0x5ed94b12dc6096e8d26a55cb7969fb752a288aae46a64f1a28c53d47f98e66aa459a844dc96a353654a1649adc59af47d9362ecf62367928566b1a083c96c6f0,
  0x4494b2dc6f297371aef1499374d8d73d95918e5dc2501718c12ec7b35ccf16a3dacc9ba6e6a0893ba845994a5098a31ce3a89e29326ca8add11928c19dd5726e,
  0x6cf9acdc949414a4f12955ba89292ed1938cc74de123f4b518e5ad3c969fa5e90433cbd598b31054b5f0de46a666a59441ae8933fc8da4e4ca345a97b2d60d14,
  0xc2494c9ece53d093fe6b4309da649b5999e1374f2d5822cd855b4b55965226e323f682282fb084ca5413c4b6932dca72a215a6ece39c9911a738b3c9b048d93,
  0x714e5992d26cb53f4a7d7d9e53d1b3fc96904598c146a5ac529e939ce7fd7d4a1ae529cea728cb35e893af48d14f529672d3f5333515b59ad27f84a696f119a6,
  0x8253d5731d6118f85161a7aaf093c6522136925e42936b3929fb3b24eafa5e5ed293fd834106097642c267624e63a5e49e52b3252c1a094b50497ca47ebc64b6,
  0x56c78a52b0d3cb52d24d94f3c5663d91155d
        ]) (by decide +kernel))
        (br 70
         (chk 8 3 1 1 4 15 (p512 [
  0xf25dc7011627f84ca233f448fd2159e608f1314771e2e730499102cf38e029b146789fe7d881bfd26267414d43059f2d266cd13333460cb5119f9418bade02a5,
  0x3c678ca877d80b5459fadc7d4a5e23c5331a4b09e2589332d7a8694a4f13f4d4cbc7dccdfebb0f540a367f9373fdce789321543b8bb3fc81a0bd4e75b86b9333,
  0x112a71fc8741c971acc70c66396e3053f818fd85a4cfb1370bd1220e7b5892ea30e35b887678bd63c932fe0e162933
         ]) (by decide +kernel))
         (chk 9 4 2 1 4 20 (p512 [
  0x453ba99372a35367a7e2cc38e7685cfd6f2d16131c19b3d514fc28ade5a7d56488a361825996ae72de5a38d9a1e32d3347fb8e7f452de31c812d5ce71cd602a5,
  0xcb452d46d099639e2c5968b5264653c45ae541c4b73fcf15ad1519564fae710a3fa82539172dc42bc5660c6e93c52624e167d857bec78add4632ce3544498f65,
  0x2558e5ba3678cb446c7d564e35e99b2907b08e851fc975ecd532d7096d9d3749860cb52a0954098f2d7a82056a549414ccb4a88511754596b8cf15bc04b6857a,
  0xa4cbb1c624cff3ca9c10ebb29c9325b157486d1edf6b14a9373a4f107b7dac495518933fc71ad49508949af52e1e28dcbc5ec7c4994658c9c334bd93a377f1f6,
  0xa82598b338d0a4387d33487588fb06c3eaca2fc36b10fe565095b8faa126e7196e50a245fa152616e7b16231542429e2930cd16abda0a24215c65da1d4e0f230,
  0x5a94bd4fd508f13fcf371a592d24e94d7451c5c538475884db14bd1e683715febe0fa7b1fc2fa148a90aa325a224e34a58a2d4f53ea6c8aab644a64deb718aa8,
  0xcde2932e2ae9fa1f4fd8a85b4fa7eccd35678b51fc838be9329d7aff10e41dfe3f6164b4fd8b9271e23ca1c2d9fc8b9bd7a991513fe7e678f53c4fd1632d27e2,
  0xbc7e8bd579c6789ea38cf133d0e7b12a5a8e94553f24e8ba5269a99073da5e4b4205fa7da547ea14f522a41efe1896a7d5883ec6c8720449e16fb3f57a41c772,
  0x7f3ec28d2b713f49abd42052aaf18e50a6c78821a05111b5622d59e454cf4d92f538cf3d4b522af127efb51a1c2d62a5982c4faf52d59e2e27d5e9
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_10 : ClosedState 218 (0x2000000000000000000000400009100000000000000000000000000, 0x2424000006000000000000000000000000000) :=
  (br 133
   (br 140
    (chk 8 3 2 2 5 17 (p512 [
  0xb98b1513e55af507499151f5090bd2fa02329569316e5eb8d5e9119ea08cf35ccd9a8e73ee7e3ee6635ca6b3495be93521290cfdc627e83b9ca79ee83b5e5283,
  0x553e284a317b252ac711461b4d240a56122ac4da3e51df67bcfc51c1c2fcbd9aa52a0a9b1566909284ab2a466af50771871424849ce6b9e67b1094690ac118e5,
  0xaf47cec0bd38c54c16b99b2914232ca18a95226cb127ca19f85b90e6ba6ca6a3d6a13f36a2b094a90935c8aa54bf5e86d2024fa133f33cc146aac5098a5e8f74,
  0xa7e6ad72069f9e74f06d4aafa27cc738d9a22ae31426691a8394f49ac4306428aa7dae07d4fb5d09254a35e9354fc9fc6cb7404e75788d2f45e8c59ab5c9f9c6,
  0x73cd4e331d011c638d5e38d43798bd2357618e90beccb495434bc51ce79aa4aa6a5f1b4fc242f60e60a8627cb740463b0515979152f45897a8a
    ]) (by decide +kernel))
    (br 65
     (chk 8 4 2 2 4 19 (p512 [
  0x75292150c71a4acd13e479e32745c71a5a7d57c044a59a609962d4cd3053e07d49922af294789c7790b20ee4e42a3c96a422964e66a7d7a4cccb2ed9e4a5cf07,
  0x31aea39ce6785ba6ccd3b855c84449f2cd1416bc9d3e2ecb7242cd45892be62e15654e4ecd9f93526aa0c9c5bb35221c70f484929c69f8b790b3466aa6789972,
  0x50e2e39d16af9293f27f2d4cdf68f3c43cd671e65dacf439faaa7b8bb92a1e1ee92aae74d0dae244d714abbab7554b64e3cd9b2928e0f352912a09097cd1e4ae,
  0x51c6599a5eaab277d852c950f49d52ab0a516a52b5d2719e7e8d7294cb2fcb57c90973d4c9aa5a2acbb32cbf93a1361151a98a9a9452a7cbb6b97ebd0d7218d7,
  0xbf738ea7e927678a52d5f32519afb212304a533c849ce9399a7e8bb0745ed55f3530f921299d74da33dfa7592884a9f2135d2d
     ]) (by decide +kernel))
     (br 72
      (chk 9 4 2 2 4 16 (p512 [
  0xfccc3e666957dc5413ebd719769989f304e647d2718e49ca5536a68bc94cd19a93ab249eaa5dca546494a524a2bd7e46af4e7498e7334a524eadd054d33e2b07,
  0x3f71abd7a35c8fd74848dac517e4695b8faf4fa3e59a2dcaf2f45b927674cc628f15ea3c929c67d88f85f5b4699aa152ca456e9a9489da874f126556b72716db,
  0x78a06a38f8b71127c8ab52c94fb1f29da7f1f23647d2555c879dabdc74113f5b8b3c24e92aa62a6617e54d6e3f5d4693f26a8f1f29399ea31469917ea18c5499,
  0x9ce5faf51e1aef33e69a35ccd4d86f2acbf0f94fd538da674d5746b93649de678a36022554f7d860a9aab2948d9ce78d0c5ea9a5b8ab669aef31af03112579f2,
  0xcc13ec536b71f1ae93c051a1e2950babf2bdfa47cfb3e48fa4a73afcc56685595e51c7cbf3ec6794b550d72fe4b093c57b3517a6094a6685ebe4c15f8ab1ae52,
  0x503984a02a5a69b45f99e2dd8b4298afd2367187b14a7bdd6a2cd15384aaa2a62f103752bea217f613e5819da5ebd079c051b3e551a791ba1ccc478af4a97e33,
  0xbb14aaf0815b8cf4a90a24d031c72f2a671d0d4a33cc
      ]) (by decide +kernel))
      (br 128
       (chk 8 3 1 1 4 14 (p512 [
  0xb9568d0e35b9f74d52d04968f913f5a92a6d13f5a92b2d13f9699a4aa95561254b6c6999ce362953b50de22d44fe42ab16ab7718e713b9093f8f91f93cb4faaf,
  0x8a304b543e5aa59dcd41765ba35f283a9a2a4719f244a7cab66844ad4a90b787a4aa6a36d74d85b936558d2f938c5598a59c8fcfd6e1277c9cf255acb428ce35,
  0xc51254b56aa325acb31226d82ab156929ae718d738e5ab79d92522447ea24eece35d6932ea65a67f2d93a94a8996bc92d08d295564fa6493b15ae15662b5ca69,
  0x15244bccf94fb347196a236b74f8b5558969127ca4ab52a59a9b06d798b3bce4a5e5515850796831e432f1f2a994754edb2d12d5a98eab11e55a4dae1f32d484,
  0x12d1265f98e46aacb512d46d6e2d5569f1522fd56
       ]) (by decide +kernel))
       (br 131
        (chk 7 3 2 1 4 11 (p512 [
  0xa4efb39c5a91a3e5826f4a85e96b2d49c456769386f39d26af38866ced3349cfb24e4b5f271a959628c5aa9a7e8669fa591cd626f0de51a4e9991c66b9e4a9f,
  0x189dabcde38d7a45b5c5d91b38dae38d9a1c6d75e9cf4728c2ed4f3dd6222e20af4254fa58aec75579ce9322a668af0de63a4d436b946a511b2c4c196a4e2ec9,
  0x4ed330e67
        ]) (by decide +kernel))
        (br 146
         (chk 9 5 3 3 5 18 (p512 [
  0x5e5a8dbe45ea8efd7184dadcab39d2d162559c74d11229e719cd2a3496af90e762a95262ac4a94acb51abc4a59aa5a1e27cfd19b0f658bb49ccd5f8cb2268733,
  0xe34598ef3081226ea9f156a89751b5692adf246deed721e6b9c679b165aa50d66584aaec9f35ea60eebb27cd7a18bb4794d2a68d8da951aeb53353646cd714a3,
  0x508b7738cb2846133d5743504908e9a6aba2af21a18f338e5ea0d1cda0a139cc74d9ae71adca9628ab24c7199a6b8d71ae7720dd4879e63b99e6d3157a26cc78,
  0x9e673b1444b34449827cad65a9b16e558719968510a931c66b8b539d4106f408c29b20dd59a1f25ba6cc72ac6647b47d3663bcc31de6a69c72f43c879ae48529,
  0x4608c724eab27d2b4d6b8f717a5ba9a8966e2c3356e60a1247ce34845ec24c144b1467aea62855a54c5156215f260b5cda3dc236a99454d62a259a304849b47b,
  0x611309112ab2caaabd2d484b3442a9a559126096a2dc44b3466ad54216ad71aea147858be4c1121588c755c252a225526d08f5e8bb31cc11b52a12aab1bc4fb0,
  0x2255
         ]) (by decide +kernel))
         (chk 9 5 3 3 4 19 (p512 [
  0xf4b494a9f2f47c84d1df62acc3956d712f6b98efb055b5d2a9f9971f0909e69532e3e969f7479d94f4ec1bd2b1f1774bd2b4312f7da369f03aa54cb8fd1d5ee3,
  0x4766a1249d9e2870fad90f52b2cac8adbce4284d3428ecd659ae9394735d2a56eb3418fd549aa2a2ae523161209b2adaef95342d4ab6ba5484cfe3e3e53518f3,
  0x50652254cb52c9ca0ae74722a579299389f485274a54b3326693cbdf62f53513579cfccf15979935276a533ce6448679cc79a24a338d6c4cab22f4d790a12951,
  0x3cca316a588559b4c584a6c505357c98267946af063b2ce6819ae79879ced2d4253657946a58fa5497a524bd296ba120c756e133f22a798be65ca42ad964558e,
  0xf2ae86d70f923f5331e6a9692da1d1df633d1524e909331af21a198efb4f9c4788d72f63697a664fd3313f39e872131df6938acaecc740c558fb28f2d39a0709,
  0x34b5334da78a6caf19a47aa45593639a644da8c5f91e2c4b5252909b4f14d8f3548cd252449cd3251d6c50d0387b2e3e315433351f29f270ab79aa6399152d4a,
  0xd8cd2249b0b7225362adae26e76f32f855b35462ac7da1e43d576333c55aa7430e98795e7da9487c0c51d8e2eea653212a365c7c26cb1264ab225ae8788f16a2,
  0x3c35e5230679d864e90aac4f87db5ccd2fd565193621ea513e5d9358b9ef3b33597430f31e6d71acbf5590f2ce3b9129d9aef31fa306ea3cc773f4da629e2734,
  0x2b66bca4a388b2fa
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
   (br 153
    (br 147
     (chk 8 3 2 2 4 14 (p512 [
  0xa4dcfd87a3e78820e6e66b1c92932a693c20d827ca7de645c8fbccfd117a69829ebd480abcff5d84fafec13e4465214facf4323e4553d47d3731d349bbf5f6ab,
  0x7d96fb067d748399eafd8cf24d53d27a911065f9023291e7ab04a197e3e60e8f9f6afa2880a2afb17b077f8fb20e1deb63fd4ebd94925305173fd01a9aeca39f,
  0xef37083539ad3b0af7ea8e7ba1e1eb0f1ea7ba2f4d3f44fa1e78cf59ecb15e26aaf8aa0e4d63e242f32be6e3cd2f146528a341af6524dd157f8798f2a36389ba,
  0xb39
     ]) (by decide +kernel))
     (br 127
      (chk 8 3 2 2 5 19 (p512 [
  0xa7c27c837191f1755cdc7dac6879532a64fabd3f136808c5a6a86fb40e2a3d4fb0b7559e73f54e364bd152c6a9a7e97b8cfb5d82dcbd55a76e346c36aee2f3d,
  0xde0615246a4c23d2641abdf633c57b8cfd40c508fa8193f455c63cdf72143c5b95e2bdf67aca5368b94d5051140c306069fa23290e3819559fa0321222809479,
  0xc75512257951418a5a34832f4c518b555d841aec62d554f719157ec1c8a85bd045b9415aa0f15719e697a5251d5d4fdf64d4cf26c4fdf6539ea80a2eab8dd0c2,
  0xa6b153ce02879ea156499c65bc064231cf320251e42ab8dd3c46d15a78639cf414a46387d4a537157d8558bb1f4cd63bec31df681d3e425b515294cd4bd0f3ed,
  0x5353514d63c852f1571b1795b8ab479f6e309f9837158cc518e3068f294be224d4718fba2
      ]) (by decide +kernel))
      (br 157
       (chk 8 4 2 1 4 16 (p512 [
  0xaa02a59cefb26c71bdc7da36a5c1c52e0e8db2d3e2dcfb0e77dcd4f741d4b488b7297073f52f5d8f717e1c6bd48a022ed568724a80ade3e3e5471f2bb46e2eaf,
  0xe4c70ab5491a83bd4fb26c58a953e31e4062ea3aac29a7e1ecb21e79a3e2a492d1c9b21e8bcd5625348faa48baceadcd556bb1365599659cf741c55c6e02135a,
  0xf33d65239cf55f8799225f9c479bd49f11a47d2154982a526d8e4451927aa09418aa8e948718ca4466a8ea6c049f55bec7dace8b89b0f538d1b8ba9ea3aae023,
  0x45d1f52892ab6a545519afb8c8ca8e47d010b580a4a8f97aa571a1eab13614cbfa7a914055631d3f28e5baae9e5fdc683c6ca39228091547c8f97b454854a7a8,
  0x929eaa743c9f8cd7389b78c7c1832546487d4e9f031e66394e41d1540d29
       ]) (by decide +kernel))
       (br 162
        (chk 8 3 2 2 5 16 (p512 [
  0xf2aa40d1b3f51525e8e38e2eab1ceb11177e9ce7ba7c41e8e2ad224f89f8daf59a79c6427ef329e365551b8c84b53655bcd1b8f8f90a18da3ee345c8faed5eb7,
  0x5a67d0d5613e5dd0c488c6389e6cd5e917304b13cc7a9c6489768ba02af9ec6c2bf552d59e38ccb46cb540471996f7a3841af47d28dce28efd39e2e2fc54a34a,
  0x9ea027cabd768190171c5c9a8b55799a2bd4a50c49afccd16c2d53f3758874db43296b2d67935739294d454b35e6129a88fbb6b34b69f29ba2f2d12279cd466a,
  0x111a7cd47ec1d474bce78a8678c655a544f6a2a0a45018fabc33ea2a18a0bcd2f33d43408bb3ccf79abd411a7caaca53de022be8e2a53526b1f50c54cf47aa86,
  0x7dd3d3741edb2d156528a8a86ab80aab1f28240c87154a4b6a6a3ed017b8fb97a0e94911294889269b
        ]) (by decide +kernel))
        (br 122
         (chk 9 4 2 1 5 15 (p512 [
  0x71825286b2f887d4d36c7286ad97f170c1295179699b211772bcbf8b9e73d8daac1f73750de63cccda38a3c1d7633ca7bed5609358d1c5dbcc7caae3641e4b29,
  0xe6a914133e07438f96719e9aaa6a7bed03136c11e69691a80a9466d1e4226aa0c04a0a433728690c0c2a51e4197ebb2868091f2fd7650e073d8b94d0cd92a9d3,
  0x25638a724a31de69f54d1713e798f949a6a41cbf3dac63629a8d26de2bb1533ce7a668cf18ef317ebb968cd555012a679a3454df6528c1798f366cd452a9a405,
  0xa8e87d4c66a3e8bcde82b11364689aabca72d5254f88f1219ba1e9ea9de61969308d63bcc4f893659e69b58c6c2c4cf8b9f611783a035b0adcd59f1f0da9a937,
  0xcc131c9f89b6098ecf146999bbcc4da5e18f0f485960e6f37d8c12be2e9f15396a4a47c495964daa70f21e4fa0717a8879d554732c32e8eaacde4247d5f4d47d,
  0x87a6c8d04aa873d1f4e243d033ed1a12287b0536cf0fb9092129
         ]) (by decide +kernel))
         (chk 8 4 2 2 4 15 (p512 [
  0x32deb23ec3ed264fbe4b711f495219ba1ef34d9372a31f4045b8b731d3f8f9515b66e3ed1fa18add05290e321aad64798c77d8f38fd3c9fc648f91e73c95571b,
  0x1e5f9435465a2d4f257bec65c3c71c5e025353f14a809231f15996c3e4aab10127d965e9ce7d9357996e0e6719f7471ee7c88671cbc54bccb7a78cb24cfb39cf,
  0x6e6389b4947b81adc7993f25d371f239d47446c7150f354eb3217da2e1c75339c7390e073634d942a7bcc2f54f454f2918f8b7d1d5547d17147445f74f8c89b1,
  0x1ef254a4754047dc86b232ec6930fb38d03a3a02798e315365bdcf31e665c7ec72f20671ac717080bcc879e69b2f46b7190743cf9658f352c7cb2e6e9f09fc7e,
  0xc72bdf68343c90a3e47c53cee3f9ba522a5374850343d8ef31064b48ac6525a38fb31de63ce02
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 129
     (br 146
      (chk 9 4 2 2 5 18 (p512 [
  0xbaa6c5166a90b16ba6c2dd362de860db293e52179ad435d364889b1ed6e2dd8aa123690b9d4a3146baf4cd2127397b65aa87c9c67e8cd294e33f6aa6d685573b,
  0x7b19314b2bf48c9c75f9f9437c8f91fab2a7a790f74a502a121235d66bd162b714e5ba244d9665fd6f3f7987b504a09c6d73cc59af52224495335ce1aeb31e66,
  0xbdb14af8da334a735d6e62c6d7a1ae424da38ef69b21e6b9e74b32ca9a2e7395939d2979c6c67a2e79841bcc9b84aae7aa51662cd5f50d621b4c11ed6e2dab71,
  0xa843daac424da6299a425e6aaa4448a2e9ba82aaa0e9a38c589f252e7e47e86f354c9ba37176b8e72ac73a82830ab35d29a5d0c9b9295055629c8335d16b71ae,
  0x70935d7a910b725ec550de60bab748943286a9c7cf77a823eb7dde6e57d2f9f94b2ae86f311b79aaa3ce523de8291137bbad24267e836691b25e6f0395894e3d,
  0x9aac83668cd6288d92af5314a7b34668b72156662c7de6254cd3f6aa2c694b34c133e1e1ec71a968d8f685315ae3cc8328c7e96647b16419473f224558b32ade,
  0xb8ab2dd422ace72dce335d3629d3d2ace76093d67c3c4a879aa4a1073aad4281668c5305ae6782cde7590f6a091f4667ecd5ed5420417e9b2a56e857a89b282a,
  0x5e84155cde3e1674b2a28fca4c7978a7acc62c248f8c5a68d7a0abf1b23e8d89b84aae7e2cd2908b9ba3290d2c4a97a8ca42a799b8faae86f31112b2f5479166,
  0x1b4cd22d4b1024798e2ce371754c3353d63e9e46c8b156a097f8db34c5a369b05eade12f9136669eaa68b72f4b355a266e2accf20446d6e
      ]) (by decide +kernel))
      (br 65
       (chk 7 3 1 1 4 14 (p512 [
  0x616684982ab52d7a2ac9b46c64609c64dc9ba96ff336530f156a591952cb5a965ad4b7faa6d70ffb59f6a5d1ca398a39e333d3ce533f060bd43fd5665c666f17,
  0x38d5752c5e9ce499ae3fd537199a74c54f50ab1fdce305ea71c84a585a967473ccc1558e7212ab52d2
       ]) (by decide +kernel))
       (br 72
        (chk 8 3 2 1 4 19 (p512 [
  0xb19a84a7ac5aaca5a36305ce305568d11b46860a355626cb3738e742a4cc59665198abd9b8ff1febd334c50a77392ea691a1368d6086b9fa7194eb7a0cde7719,
  0x551b9e82f66e6bc6df67a850dea9ecbe2e1b4aa9ae136b7294fb7a8f562e8b371ae4fd517a9ee2548d79a9e3f411ae3fc2f5aea2db51f13f7fa8aa79492a62d4,
  0x7ab354e26c8d2a4fd0a74693729df2b70f35ba525ea2ea9b14878e36ba138b2c238d176ba652f9e87dc254f21252d34cd8a89e99a52a668b1f0f98da52879fe4,
  0x99b295143ee1274c6e6e26ebd334e91d32f1d29bc6e861d32f9ec542f45b9569eba6530f0e3a2a7a1eb454f65f1727ebe97a7a8f916c7cadeab156f39b884d74,
  0x235472f473a5e234bda194f29296aa8f39b8e3978ab3152fa992f1ed534ccf44d94717a21260cec7da2d8a4d
        ]) (by decide +kernel))
        (chk 9 4 2 2 4 16 (p512 [
  0x88abc852945ea638ec7419b915182f545e763fccb1828bbd4b3162e39789bbd4485159b9fe3fdc72f0cba3c7e861826d2659335c445ff2f45c33dfe9dca67b0f,
  0x767da96aea3f3794858cdc7fa3635c73b04ff29a60a5e6f192c69fa365fe86a898a2549b9cdaf1f26e8fcbde73d28215679c841d2a5455fe7c9e729182f52ae8,
  0x7f88d114fd282f355d1c5596674b9c3cc88ca5213ed1f6baf6ab3716e6067626d163fe962ccb78d88dcdd178f88db14468826291947d2e23e963fd1f46542a72,
  0xc64bf9775cc8f2b2b1c6d365348d16e9091e59b35571f799291fa66d04f911f7c91b47d1aa50c1909632431b8fbcc3a4fd27645a36d75b9a32cd3b52de6304f3,
  0x11629b16e8b286d59465ed2e321215b9633b8ba4c90abe9da364ed1b8b9fe3ed263ed153a51f44652a56b84c9832118a888ee1368d39d822d4b757c84accc14b,
  0x9167193a5ce156e9334fd3d56e2968dd1c6096259cec7ca2caf8e98889b22d474105891ab74d819add16ff0b328cfe47c5c6698a3ec9b88a962dcb12ce421e4c,
  0xcc8ab8e3238cbd7d8d70b12dc8d6bd0cf329c7985e8b52f4e36d6545ea9dae66c665250e5f3b1967f8b32c4cb3fd4a234cd3f43ecf5a19528c9fa6d558ab4bd2,
  0x94a5f68f865c7cfb33d2a23ecb5b68609b2563e25686f579cbc504da2091f23e7db5d193d42dcbd6b9e76d388b6c64f547d4e50e5f3f14e35d827982f5aea1b,
  0x464719f67a8ff3d4cda1db451d437fb5ca3bcc6bafa5e846bcd4e65c7c6588dd05
        ]) (by decide +kernel))
       )
      )
     )
     (br 65
      (br 139
       (chk 6 4 2 1 5 10 (p512 [
  0xc3fea649c9f479519b93d3f68acf28e8090f424e99e9faab2424f60223e1e5f97660a34f913f199969ba124fc9edcc932429ea32ff42556212ab32d453fea6e3,
  0x2b
       ]) (by decide +kernel))
       (br 135
        (chk 7 3 2 2 5 14 (p512 [
  0x50f65393ea526ecf26ea398e629364dc94d3d9a4b55d7ad6c51e6ebe9e34392bcd532ec8092e838ff2f4c54254a3cc6b98e8b32c8aac6448d73fd7a65aae6ee3,
  0x24eab0b52ccab7ab3d5f3fc4dd56133372ce5a27cc72d4c1908730ce5990eab49cffa1855a5309244f
        ]) (by decide +kernel))
        (chk 9 5 3 2 4 19 (p512 [
  0x6212ffa9c9c469215e9f2969214b5ce4b44697a54c84fd4566e465839388aa42bd3e44948d283195e9f33f7192d4fd53214224529ceaa6bc845ea431949e8707,
  0xc518c873fe8e18cb33f8b350d262c2e73fd3e28e73acc49aacff2be1256c79c24c11fe9f2bcf790a95f611542557632cc455fe28b194859e3fd091ef2152d0d9,
  0x334af11ac10ea8917ab38489fb9c79d0cbb56e4256c60d145a91b29126b38caac559ceb2a4205f5593363157438a873abc57a125eaad1217aaf2ad3eff1662ac,
  0xc94538c12d567195585196660d4357b9c518e6798d64391e4997657af454859a8e6392cf3398f35151931d024649b98f093d51e9f17a4a880d8d6b5368ea18bd,
  0xf218093719b217a87ba124face3233c8f265110d7639e3250bd24566609eaa7358a5d3d554dd4327c66c846691a4b4c188c0428eb3348894f94a7c880acb37a1,
  0x32aaaf1f679a2c53a867d95e678415ba6c444af7da334b24258d5750e2a678f32d54b9faae5222b433ec8aa42a9ad596ff09f26abd2dd114866e35d8e7893727,
  0x9b5535c36a2ae35ec844f95e539c62bca75e95b22d4b5b85a97a52d6d1515357101219173f52d561b446af4b72ad9e2824f94f1525c5e96a2f4b54b956f38c89,
  0xd739e2a7aca42cd268082facc54966a3798b32bc968b5469ccc7678b56b8f30f5c9a7f3518e0ac73406a6a8a6c4ca2257aa467ade28e7f43558cf24c7d294265,
  0x17a2bcab4a8e726d4a3056738d1b090933ce8ebb9cecd13f7992627d56d71719a98aa1a9aa3947669af1514a6297a738932adae2ac93126
        ]) (by decide +kernel))
       )
      )
      (br 72
       (br 70
        (chk 9 3 2 2 5 17 (p512 [
  0xf1ecc50c193c04a75d86badcbd1299da365e9568f9ec8493e55a5dc628ce733e0f190e95fa0224f015da0e1097ca767f92eb70f98da944f97651af49baadc717,
  0xbd1b71c3cba94e2f5fa938a1152a726c508a9539375d368c1628fd157278f86d24e7b8ff49c9a1b4e35b5b4609ef017d86d28655bece917e5e9823058b358d89,
  0x9e89bb5d09a68fab713ebd14af971c6c5497a719762f4a53fe825051b38e3f0719a336829497a54e7a1cc9ad0d764f49b276669ea16e7b1f798529573747d074,
  0xda4caace22dcbf2ac6097ea9cf60224c7cafcb71f28fbcd4e28618ca99ccda304f94c9e2ab11f3e56e2dd56f34d9433cd3d3d43e63ea715397a3e7cc05762ec,
  0x5e64253d276549565ecddc63cd763dcf10997995678d0602314bb53c7c27cab3987b798a7bec55a7f3d0ab79862bed275b2f863bec7da4c5fa7a4caae6e1ae9f,
  0x13d146628a1368ab52beca98c61335b4dcc55193728d363f494a77853d4518ee55cdc1dd6e559c
        ]) (by decide +kernel))
        (br 94
         (chk 9 4 2 2 4 16 (p512 [
  0xae8a4bd1f4bd9de6102593cc9bc7c5193e276af27e7e35ca3839bc8fa761b62aab7187196649bece78da2e3ec66c6cff23e9782692a8b4ee3692976af3166b19,
  0xb37caae360cd1b581388feab5fc94b6ab624c459269f7f8ff0b32f9832728f1fa28369825992b272fec595f1f558bf92b274947fcbc5164f1f1667f8fd5586f2,
  0xbb93c1c1bcb79f93f1569dc7dfa5461e23c732ed2f2ac45927425570f38c2aca3a8951a0c7de60eeb733c932ec71abc6b99a7b8f95792a7913ee711e4d5e623c,
  0x9564a94741282334d79b92a977993d4549793d4567695334518d7334f255cdc5b9fa3f5574571c7c9b99d3c50f46e5251438ca45063671cde867e8bf23e7fbec,
  0xe360f18dcde2ee30e73c92e67840d6c954dc8f519353f435a3cc595f455589549d762dc6796e7927a9bab6ab2ec18c7355a563614a66b9d2f0f9939ae55cf459,
  0x34ac9c4a54112b0993ceca1a6a559ce28ce72ccab12651957099389f2bc499bce715eab8dcdcb088b24c9b92a818dcbc7f87fa1f371ff2f8a8af27a789f6a1cf,
  0x18a713e435cff334e21c4854acd48d9f21f329166669f31b14709ad857aaca
         ]) (by decide +kernel))
         (br 62
          (chk 7 2 1 1 4 11 (p512 [
  0xaf922a1fb2f4a47a97671c6d6e990811325496657a1345314aeca5f6e7062b9ccf94885114953167a255298c8c52550219b1f5b50f25e3d8b32ee1e8dcf532f3,
  0xde3f4ea38b1484a527b9c71b03caed2a7ab3c27d9a27df67192
          ]) (by decide +kernel))
          (chk 9 5 3 2 4 17 (p512 [
  0xa98aa284cb167b1f19e6296719799272649393749d6619c9749d374aaaccf7d8bb22a9d952b70a13c4bb928cf8f89f8cbcc67bec71a2aa099a5d9f6992fd0afd,
  0x155bb8c3f8732e8da1b5410fea1598e32ac97c5d6f1b528af2ccfb0f6f31a58b3d08a902a3c7d564648fa4ab39ef3b6291f66862a5e13566a12b333e1f2516e4,
  0x3f9cc8f2e8d21cd3278893a6a2a542789743cce35599eff0f139946bf26ec14a855c9c4551f55acc2dc979b64e2cd2f4a4c18788f2ae3ef315247c4f8f70923f,
  0x30473a7697855accb7949f213651adc59aae82156b39ab341eeee979f2334c59a871956b38f57cade834d1ce59d163e3047392712eab4aada6d4d4858cbcc0c6,
  0x43d54d66e4a495293fe9e4052538e6e2acb74a5f23d459957259ab363619e7ac9492a53271324d8f63d6ea0ab59e4b413c9358db361e5650f06752ca44a98b41,
  0xac7c2ed570fae8879f6ab6687f0fb0fea5599764aaac5dbfc4bd1f46e9ab72eb8c26f5f9383154d599475364f253683c64a855d541101bba8284a8e255f2b89b,
  0x2ae82a59ac7c2ae6e27ea1946bf156b393851967418fc545f836c9d1b1af3555c659afb0a1cfcb3966810f6a55b91525556296122ac9ba5e84bfc9d9526290a4,
  0x49a6556cd1664a8bb31cb3938952944caacfe33e32204314a952ca48c9758ad044d99e3190a5298b4d368b3136f954c3890a39cab9b8f9a1cd45592759946264,
  0xb4d4c529f31514a7b9f341464928f1092a02b378aad4a27cab4a9741e43cc9d6e5094a4d49fc949dc7c3d9ea598717c9049fa6e7aa2e7fa021c5f28c9b4a18e6,
  0xcf19ebb1ea7caac18b6f
          ]) (by decide +kernel))
         )
        )
       )
       (br 121
        (br 146
         (br 94
          (chk 7 2 1 1 4 12 (p512 [
  0x366909224e6ab11b5ba9e9a89aaccb711ed75a98a48447c2490a3ed7379213e4c54f428c7d2f9d89f28c9d86f8dace4e126479b441445355585b38cab22e86a5,
  0xb2368f0f22143c8aebe3687b16f751b67e57c6944b3446cd78499a7318a13ecd35c59cfe3619ab31f2ada7e763346b99b1b43d1737116c5aea8f823c8b3693eb,
  0x57d1f0a74592b1
          ]) (by decide +kernel))
          (chk 9 4 3 2 5 18 (p512 [
  0x70f54f5273c5670f5a8f91ea1edae4fd8e5da126d16a4dbc52a56c54d2d3750cbb9ce5d6429a9e31b3e45a8fe334d7369e31f08f739357c89ebe4c753c9d4aab,
  0x6ca58c587ca457c6d3496e1b55f5ab8e7aa523e8d8b11536748414263d3c5d4990e4595247cfcda18463c3cf63d5433c49fcb42093f369e31b069334d7369e32,
  0x31e432d2d335878544b69d8cb9960c202b335d3b2d8b353e36930659da8e4e284c51ce7a8cf97a768fa4e0f64746c3da869a6d5391f23e8793b22ce73728e9ac,
  0x9692d23dce565f23d4d726c638daaf98b0938e5e19a909ea9b06d599467b0895993f51ebca8ac6ada872d8f8459363dc244bd5da389b46d599b8e3a1b344d937,
  0xd7633d4326c8db5d6a4444dcb44da12509b4fd58a543345b9367aa253e678669b562a909ebb85b97780a8f3f368a11946f1524dc845ab1262cd59a2dca91629b,
  0xf1e28fbf49ba525b9e267c3d36a1176424b74d8cd1165da6e7e518cd1361b5f2b733d6a46d0939ccf33440a7c78a1c336822d4f69b50a244bd0f49c7ab3c8724,
  0x3ad451849acc7e9ed9a1fdea2d459926d74256e7386d678f91ec8d8f647b353e27c7a96af9334e62dc7aad4c53350e424f10d766a7a3e65b1b0f5336823d99f1,
  0xdacd39c7526a335667a99e2cdf25fc66d353d9f8b121c58a8c8f146cf8f88123ecd3c4f5978f533e1e4dcf12ecb127c6b9e27a9ce369f34118f239ae8790ea79,
  0xf646c564bd1b1c68da6c
          ]) (by decide +kernel))
         )
         (br 140
          (chk 8 5 3 3 4 14 (p512 [
  0xccab84a35361b4a0a9b3b49c50cdc2ee9a3698309137368c184a6d2b211ae848a72a4a131c6bb04609fe6bd7c84b151a234e718a60a975f9e8fb4bcff3157b35,
  0x6a4aa3e2cc9747cdaab9bd747f83ea1253dd6769ba4e29c7328469368a71c4fb13ea10fa60966d75a8b509f6092e850da53a34ad9f57a53541166a69f49b8da1,
  0x9e3fca6a7b0997a3e2ce4e49cff55cdc304c75164e21229d2e62909a6bfc6b94d848bb93b1e5e49c939f56d5165229e4fa6ca69828b1fe16e96afcbd1f167271,
  0x2f4ff12a538ffa8a7b094a4a699e12b4d63a52a2c9d1f1265391629cc4a6d
          ]) (by decide +kernel))
          (br 158
           (chk 8 4 2 1 4 15 (p512 [
  0xb9b84f1aebd55c93b167aaac88a4e559ea95528bb3f4f70ab6bd0c97a8f1b538fb27ea8bd4f1a28e346c26566589762ccbbb19eef90e6c126b4d14aa2d9e771f,
  0x5c2ae4ef5538f527e9aa5a7bc466e14ac54d61f2909b1ed1b7a8519564bb5ca0bd44d9eb430f91e33f6b9eb9168d2a0b79f91a58a6c4fd368dbd4939ea4cb16a,
  0x5aa7cbd24e7f94a7aa64f139e37350c53d5093c4ad9fe49ee6789c73f39e372f26e23cbfa86ab96a6a97a364b4ff71c3c29e9b7d9c64fce79aa4e0999ac6e222,
  0x18d5eb067fcdc559674fcab9bbd64e71c247d901aca9a13f7739c234f1bb9634d44422c43bb9cec59bc6c6098a7f8
           ]) (by decide +kernel))
           (br 161
            (chk 8 3 2 2 4 16 (p512 [
  0xe317214d49a9594d642f529b271673ba29272c2f553c90a4e7acecd7a0c7c4b66e2accf1663c56b2f3dd27908b51ccac9ea4fc8d55a77370f549e5a718f94f29,
  0xe84fa68f91665d957471772fae8bb38da3099294b64bd7658acc2daae422ccab16690b34a798af50e759cee6a2429aab6b1a6c9aa424b5216692193aac93aee7,
  0x51136ab2ce1e71a032d5144faee679370e33c6027dced774265e4261e0cafb4bdea1c678cbe8a29cfb2ecb33c64e4d4235eb0f2a2a3c9c9b9f74153557211327,
  0x4dc9b9
            ]) (by decide +kernel))
            (br 148
             (chk 8 4 2 2 5 16 (p512 [
  0x611a3696d23622fb43d162345b4cd29cdb6116d36a14234f95b98a997a93f1fe87adc3eeba96c9ca914247887be54a4fc8b31cc146a646096645e2c84d2d5737,
  0x8a8daea9c16b1f5998e29cb3bfd3b2772f1ee336cf1f4d82a64231e4e6d08d52b149098a469fe93a65f614ab328c3698a3ed1f58f0ab6a6e7e14ab322284a8e9,
  0x7a945507122354133557a88b335ca3629853c4993166b1f26d6c25cfa23eb123c973c56a2cce72dd8a13f8da4e2acc1aabec9395b96c7d1a710c52955924e6ba,
  0x1354fe3690bec468f5a791e4d9ae718a8cb455aaa3992d5653651b3451ec6acb5e3e3c52d9d9414ed552374f9793b8787da7e4d9c71b43c
             ]) (by decide +kernel))
             (br 143
              (chk 9 3 2 2 4 17 (p512 [
  0x659d3525e96b12f529eea112a32ad2712e4d67e59bd47ab044448773a6a3da5ea54c9e22a2b30875b9665d88d7a89b788cd3d6eb3f2ce59a7f4d1325eb067745,
  0x644dd325bbd67e4b49aa02b3b343366a96d642d4b7808cdadcfc49d2d55bd69e404314b34c96e608f19fd75752367ad343d92e9fac49b9aebd9dd044b6b626e3,
  0x370b352a3d4f3b1662ae02166ab6b90e18a2cc893e66e31602cd16656d7ad74b6b24b49adbc8f156a6cddea2ac772dca340451b5c5ad7b3235b66855a6cb76bd,
  0x33e6a314a32ed35938e3909273e58924f2125a405ae539eb7562d574d16ea88b338cf1aeaea2cc7e9ec739465d9aebd9a92754438dae51a94b7a68bd2cc4bacf,
  0x56b94f1b90cbc5e88d3e5ae7a8a539cf966873ad69ab345b96b93af6421cf013e47ad65219695b5d43e64e6b9eb352e72da3cfc5b8e34dea27c9fa88846a5ec5,
  0xceb35196cdc5465a5e87c91b5b1f3274dc59d1dae18a8d7a86297a4bd6cb366cd43ec4b5f2468eed711af5156cd9ad3c51eba0ef5b53ca8a6ef511badb366a13,
  0x5cca8a42ae9c6b317da8a22a382
              ]) (by decide +kernel))
              (chk 9 5 3 3 4 18 (p512 [
  0x26fb5cd3b9093f88a8c8da42166b2dadf631dea1664fbec8f3f90153aae4e08f212da9698a9aaa29b25a8f24e60d045389b4b89f2c4ab18b095992d52b8e1f37,
  0x661673b35d4629cb328d362027da9547bb85998f2d2f48d6085898ef567c865e2dc5a98a8f1dca724235cc54247729ea2b2bd4fb236c194e162cd295f6b31ea1,
  0x1668499e9b2668b3f8d89b594bd1f626d6e8d0f54d9af41155504da2dd32b116ec59e29f058a2d1a5ea9c718cda0a8e9aaadfe2cc849ea9b11659b5c6b94e1dd,
  0x5662dac1cb4bd608bd67c843151a13cc7315414f88d4c88d16a39b34d77d862a9cab1aec77a87daccc133d7b352127a8fb404f54d9114d5aea794f16678b5e82,
  0xf88aa2c4aa45299f35111468b39a93b548c12cd365dd4a999094118296a835f3c4334f5536a2a0a138513e4d9565a8a3bd4fb13e4995663d6d4a2d4cd0befb40,
  0xcd0636165bcd6c4d8872c57635d4571bec4c83957d51909f251c73c84f94d5f71baa8598fb406f71ba7a1f2f3367384da4ccf9f84ed1a9fad75f2be9d9c69b15,
  0xcd9a8d833603215050929a4268e52a02957d87ad845ea8aa09019fc6c8d94f1143e9f271ae1fe6bd2d47bc871db4ffd189f668d72cd673c67629a6ba8f214fc7,
  0x5fc8d3ec7b8b4db5512f49d9ea50e169e51d3f1524d9ae3359b80d553b9087318e62a34a39cebd9ac6c4eeba9ac3c485ae2
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
        )
        (br 161
         (br 135
          (chk 7 4 3 2 5 13 (p512 [
  0x297af114a469ae668a539966995599e31f1f495ce7fc6c8b99a45c8bc2484bf5621ae9bd6c59a5a9ada51510ea52022ecb384d1c4399a84c5d5616a80c55fee3,
  0xc69f9d89b9cd2751e2eab20216a809cd413064e97a2aff1f229468e5a9abe47a9425aac53e35c7898d3b4f4ad982bb5b9254b48bba4f9045a99417c9b4469f25,
  0x25d2713231a7ca5c5c4aa4ef13060e64a9364bbd527a384ba4f8f0
          ]) (by decide +kernel))
          (br 127
           (chk 7 3 2 1 4 13 (p512 [
  0xc2d5195596e5345588d9ec0449a7c4054a67a2a4568f3528f3765c5c116d733e6a93867c054754c24d3f354a596075528996099f351aeaaa4e49cfc9fc05571b,
  0xba529741c67b2c4aab69f982fb1f6659620bdbfb8e6e9fa0e1425e96ee3978fb0d29fa5e9a8bd4d5f6d794c54514cd8c8af84857a4c4caac2962a9fc05477dc9,
  0x10113b5896a5
           ]) (by decide +kernel))
           (br 139
            (chk 8 4 2 2 5 15 (p512 [
  0x251ad727684a948a9333d22acd71aac2eccf27e42849ee7e9f2565352dcf90b77a9ee9ec047aa6b6339e36424f726a6690f012edc61c678a033549c8fcf6e345,
  0xc9d27a921234f9808a322a4b9f2cd2353e8486524a908ca89304a0a4af91ea3d51a4a95e5ebc4e7044b5d7a2667ae90f53e478a36026ba96362345e89f5a9464,
  0x35a367ca7cd72ee12e31f249a2a2bd9e1537ab3ce32660214ab133c5fc9c52a1c25d9f0117ebba3857a54b112a7d3347ca64549fa7ca847ca5c6099e8d4fb2c8,
  0x406427d19e336be5fd1cb8a8e80973284bf398f547cf45ba12162f53e6965faec3989f0a12da6eb36b88d8a58096c9091535ec666cdc979d9013589fd7d7646c,
  0x839ea1f11ca0dc4334f25ac045eab6d70f1
            ]) (by decide +kernel))
            (chk 9 4 3 2 4 20 (p512 [
  0x9a7da6453bc66a3d4cd42643471615568e8f98fa9890a6ad749dea28ed77884fc9d377ccec7aa827cadd563346695e93d4c5156349d5e136af264cd55a7dcf1b,
  0x9c4f99a2cca789c57a9e47a7f7727e9f6b8bb3d5553c4bcb5c9f93d4c4d852b34bd33c823695e4c8e93ed5b6b94e938d749cbd789093347a94a669aeaf14a469,
  0x9b9ee908992135f26f7324f8f0999b9ef357c8f74dccb2d5621ae79284b69f9d860966f53dce32127a97649ce32ee8e67be4425c6598f967cfc719673b5b852c,
  0xa6a7b9e45da357a3ec5fac4bd26e16aa541df611a66cd5215e8b3424fb11e59bd52549df29fa385a92665a7cbb13ea597649a6e65c9c9b67859d1cb157cbd26a,
  0x28cd152993818a658099f219bb9c67a2a51ce91af2138a4e8c927484bb54d2a4852751e6e565372b28ca3f472a68ca3e7ccedc70716a35df63c9ea7b8d72ec7d,
  0x9a7f1f405c613e4fca558b5ccf4049d99e80aacbc84fcee42a38ab4fc759499f157dcdc2be0213347212a3aac5565ea3ca4aaa5f4515e62cddf68fc9c8092120,
  0xe351cd719a65c65090b14d5ae8094a4f99e4a632fb028ea6ab4bc18d0e5996e92cec6ba8a63e769796ebb1562aea65b8ab59d1dc71f1190ab28daea
            ]) (by decide +kernel))
           )
          )
         )
         (br 85
          (br 147
           (chk 7 3 2 1 4 13 (p512 [
  0xa528a52558e5793b59c4f1767ea373f18b31e0d934993b1ae9347d4631c8d1ce669ae931127c91a66a8c66c84499ae51a95321cd550a5369130127c54a6566fb,
  0xcdea8fc3cad9fe87a7c4eec6599453d53d3c4732772d80889112b34fdae27666c047a94e47b5ea62550911739aa653bd4ff5d8809eaa7d4c5e932b34fc6c3e51,
  0x4948b9e30147c2
           ]) (by decide +kernel))
           (chk 9 4 2 2 4 22 (p512 [
  0xb9772c537446429ea1eff11f78a1e7f92e2659a3c50f4b4da8d0da1b51a25d9b0917a224959daa6849093c51a5059a8707f2a5665e8b77c8d72dd0146a95c717,
  0xf1622cd3e4560268e1e2a6a6126808f5534cd2353219f6357cdc968bd334e73c66a2256e3d52d33553250afa996654cb34ccf63611547912b524a90b34955149,
  0xbc45398ead93d56daf9f2fefe152bface9f5309b2dce6658c72a566998d88b2647fa4a849fa4b6ce90d1c9298b53e122ef25255158f8991665ebf4e99bd4dc70,
  0xe026babc908fb58e026b8d759a64299ae59a7e6f1b18e4d4e9444fd599752769bcd4788f1a396e908da67accaa8d7234bd788da18e9b14ea39ceb6136addd459,
  0xb909f2b3a78677f9552824692180976494bb4058f4724aa724a7a9f2b711ae7498fb1f6bb19a909f70105aa7af12f5ae7da1251d9ab39f93f39cf53e47a87da4,
  0xcb60247d5b27c27de27d932b327a80a4a3a4669ae732cc6b9ceaf5d4b0c947abc66a23f25a88cf2cce754d4c336a626b53789cf21a3828e6713d4c789523d4f,
  0xa5f62ba57a7ee32a2848cd2f62a56e7e22c22c99ad9f6e332d27211826689916afb6b997297fcdc31ea64d466a5a468992548d5366b532ddae2a65396f3b0caa,
  0xaf1f1fa1fa3b565211322f4db536b9962bca6a7ed7404a38d7404999ac54849fa19b2d80c7c9d8a14caaa3684697a9f88935b5c8446896db53d2f48d545ae54c,
  0x7a9298489fa5acd2be0226a8495e735d8a3cecbb518b327659d8c11e9557aedc633509405ce4843f521ac91ab7a5490c9459a7e2ecb54a878a6cb33e4fd92d4d,
  0x4248d22a49abc46a8e6b9762ec2becf0135d113edc7211ea8c85ab8dae5dca49d94a
           ]) (by decide +kernel))
          )
          (br 81
           (chk 8 4 2 2 3 15 (p512 [
  0x1e2a83c9c59a0f190e69d9c7214f9271264a94aaf5d42be4e26f3b8fbe60212a6bc9d1f5d91f27c578a56b9f280b8cad8bd5de428fcdc205632924e6baee5efb,
  0x851926e5dc7ccd978cb167011620b63fadcb12ee7616e4fdccd6d72322ed53af98b093362ee30934dd6239d3f41c5866b1517a5998a4798e15f4551c6ba128f3,
  0x1fa42577173dc9284fbf4a54062e7bbe41fb259fa4215f3b3357a7c89f9f33b12ed740526494f94385b93724a8725dae5ecee3e2bcd72026bc
           ]) (by decide +kernel))
           (br 113
            (br 135
             (chk 6 3 1 1 3 8 (p512 [
  0x4de535b212789fe808b13fe7b1716a539634dcff0bb7fcf57a2a2ff19ab358cbc808a54d465cdd017fa362b68ba369bac6129f
             ]) (by decide +kernel))
             (br 139
              (chk 8 3 2 2 4 16 (p512 [
  0xd3fd96334ff54d4c5997a588f984a8a6684c9aeb72f4c70bd9125b6b8b780a4c62a0e6b99a20e62a7a9aa94cd25a129f9d83fd629f65cdc24259c05479d99697,
  0xb28e9fd7c4f97acd0b3589f22ee3f091019da6aff26a9283e67a8fa4ab36b89dbe47cc953580865c6c24c80a4ab34f636659bd3ea5162849fe4bd2566d739d8c,
  0x2660258a0f1b18e27ca12c8639ad1b3b13ea389f2848c98a2525a8d9de1c1425b27e76a3ab79
              ]) (by decide +kernel))
              (chk 9 3 2 2 5 17 (p512 [
  0x8caaac67dced7b192432528eb19533ed297f915a2cf67f2f0fd212bb3dcd7485622bd7a2351b22a90a7e49636d72ed6e4ecb7087b9a6ed71f65ccf65bd1e5f1f,
  0x373d4954a2dcff1157fd5459a3690bec2bd218da221f30151df7372228dcf68a5145e8bf211158da424551badc047d8fb7fac6555633ee7656d1b3dd6e1f6ff5,
  0x3627c7b5acbb1feb13e6a607b2d85b9bbfc58e7a9b9127baf4b12031b2cc8dbe6762cc5d8cd59af4f97d86bc6d2925b1116a88a370117a4d636fb16a50a227ba,
  0xe363fc449bcf1458893e51a9f5e8aac049fb5d094ec9f92e20321575299dbfd6f370bb2de2a2f5125743fe6e80c85192a3637b85eacd4d3342cc74af5af353e6,
  0x884c6c25b7f236367dced3e2228ca425292122df63e4b341d2116683cee36485329f588a715590c1caaa333f22aa57f88ca42ff1110a7217d8792d4cd2427cce,
  0x5dfe54e8f0746c236027badc9d8ff2be0e51d1b4ee32bd909219695f0f237cec31e769314a6ba12b72027c9e23c8bd669ae1bc75404d749c1e4b3f11ba395e6b,
  0xca330721219a969257c8cd5157a9f9aa421d47b9254d5f2536429f9d9013dd4724af95c56f1b1622be9d9f29f8d85bc641ff3b8aa36d727a7fa0ebb948fb0bb3,
  0x4545d9625e9f6236032129457a329e9772925a2692a4b5627faa6929577
              ]) (by decide +kernel))
             )
            )
            (br 125
             (chk 9 4 2 2 4 16 (p512 [
  0x7c4f9fe8bc1a4dae27cc513d7399ea53342bdce678cf7fa6c33e5a9f85993f271ce2a33caf2ce422cccf8da4c2428dd7cc5528b34d4c557867cbd1b54a2e0337,
  0xea15e5998b093d66a9fc6c2cd558daa67fcbc60d2616649c267624dff271522648d2c35d3e9273fd7b214f8bb88b3e4e6c1a7c96862af4b156e420c597a4e47a,
  0x950a2b9d666389365c046590132d66236b33998e9f252d752c9c5896a6590933d667f822e3694e0d2639cb0cd541546a618b095c4a5aa69dabc62a77150afa29,
  0x498b30b9d1cff498f559aec94b5d621295783291aa296a955da4cb35e9470e63e95ec99ae60cd738a4c8d94546d5b38acc3e9ae7fc047a92acb4f8931fecb126,
  0xd40622277012ee3f530f54c8934eccd808e73f6ab4516719408f515b54d26d72126baee5253418c822c53627d0965a362254d305765555e937fcbc2cc479ff01,
  0xca2a2a126d739e5228e8b08ca7d356ba0e136d741f069354dfe32cb38f8499ceff3e6033b04dd4ca9bde8e73859aa680d1cbb3294d6b859d1d0135c96a0253d2,
  0xa3539e8ff5cc5ea8eb335d6318a73132afa7e51e9a54cd76696619eff3357b550715e9ce35cff579152953f2cc934ccf66b1b19a142579ea0c6f54aaed0167c7,
  0x1534a52d19ab30f50faf9a3afa5e9ae39c738f53355251ccf4ddb473a8ea9d465a2ed014a42f68e4face7e0d73d6da35e52bda
             ]) (by decide +kernel))
             (br 141
              (chk 9 4 3 2 5 18 (p512 [
  0xe59a52bdce95899e4243a54ebfa3e29ce7530f54f43a93e92be54a4059e1fc7958a4d963d4d73e4cf126b71266396e6bcb4126b72c46d7a867d4c9378a35769b,
  0x5e7a9962f894bfd634ecb349ebf0715149d3d495ea579d2bf4991f24d6ebb25e4f93d788f1909ee24cf547c404fa66adc9b9ea9f16b257c826a7c399ea92be43,
  0x3e4de5f86f2fcd747ea6730fab3588cf15e67962b310941d66539cd3e47cc524a47cf25acd46bcfc41dfef115e83be57a2c50927a78892ac5ea1fe12cb24227d,
  0xc8f7f92f49dea24df2a58093533cff8784c89318d62f515e9508c8ff3b2bd667f8afcd5191fea9499bc529f2a1166f110760a353ecb0792055e5096649d172d4,
  0xed743d7a5b83995ebd848630c63f9bc4fb3c4fbdd015292f45d0f27c737a836a949907d4cbd5633d19e3e95e52893b3cff16317a68a920ea524d9a4f4af24e2b,
  0xf9533a44f2f64f2517a3e64a8aa0262dd3370fe5b99aa1968bd1078a97b2709980adcc516a579f2849c4fa2f4cf4fd4d1f521406329f13e3dcf153c4c94e54de,
  0x68c55e86baf4cd0bd334c5adcd47a91eaaa9a809e33f0f95e99b3b9294d41cbd17b250bd939aef114567a5ef70991e66a9fba66e1538092674d6c2d60e7116e3,
  0xcd24f017c9f44ed27314b752921548b74c9213c5ae58cb48c8998b96ebd202789ea9d86b8a54266e7f51d5b8b84ed6f01978e967c3c3d69e484939af0124f076,
  0x3dcd70de7badc203274d54a58be42c64a9a8472fc9799f0135dee35cf51b4cf788cd2d5f34d1aea6a0233cb745cd77b9e249c
              ]) (by decide +kernel))
              (chk 6 3 2 2 3 10 (p512 [
  0xed4e0e7b9532cca99677f17624ef559d1e2e22e45e6e94ace1eb11362cd622ea839f2932cc25d27174f88d0c6485eab52bc8fa6a4dbe4b3808749427cace1ea5,
  0x96c3d1720e930fd4a48fbe47
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_11 : ClosedState 218 (0x2000000000000000000002000009100000000000000000000000000, 0x2404400006000000000000000000000000000) :=
  (br 138
   (br 137
    (chk 9 3 2 2 4 16 (p512 [
  0xb29e9db9ca9ae63c8bda0941789cf715692939e562833f2824eea695b9cbd3f6721f6bd1de7d9cf392b64a6ca6598e0ba6596ee23eceb39e72ad17a78cae5a99,
  0xca949aefb9c8ef2ce6b93935d625ebec639fee71d6929ce77ad682262c8a5b29504a0abde24b4f195a947d9654d5fa6297e504fd4d531314bfb880d16c9398ef,
  0xaf1f72d1fa9c981335425a97f3fa08ad0bb31cb95690a4ad04bd1ce5fc1c2f576af25a73cad16b106395e49bed425853196859df64196f436b89abfd2d27e96a,
  0x7da5a102e759d2ba78fd1fabd9f9292f41f7655ea6a83a1b3c7397a9a8fb1f65dbbcd71cf2b5784ad5f353c8ff15a57cd67e50c63a4efb41e5a3fcb91764a9ae,
  0x849ad6723c49595878a0cfb05b3ed354388342526af1e2b756884d3d2750d3f0875aebc5dbecbf51af4574f15b98e4d4ff2dd7a2a651d3cb7146bd9ca56e720e,
  0xf11e245b5e831e2bf2fa6696a7fa043f4fb45884a0494a4a9aa443ea12955d
    ]) (by decide +kernel))
    (br 81
     (chk 9 3 2 2 4 19 (p512 [
  0xd505625e93f909671c647cfc9fa78f13ec3a5f73f1f72d1d309989212d4cb9288bc945e96e409f23e64a912ed7e1e452a22830792bcbb7dac420f36cf2fe0f27,
  0x1c23d295ebed062123e9314a60e426325564abd20e81a7ecd4893b51c58ba420d9a5abed039c863aca9aa94b14a43c57a58a530756947162ad132914db9ca094,
  0xe3c51116e8895c8f0eb2bc1e8e1f62f8f117d6e758a3af27b214938385f8baf47e9de669f6f919a579d655a65225dafc1c5e247884aacc77d88caf49919a75c,
  0xab4779f69f0ef56b1cb758c645c94a669314cc4fcb242bec7599ab50817896b2d1e240c65062d45e94a5a94732c7127c9356976fb5892d2bd9f070fda7a6284a,
  0x5570b9335de7eadc77a4297d1e9e2bcfd335313bc5ebac669d74753c3e65a3e55eb51315b8af58a864b4116e38c1ec9350d0efb28e479c65ba0677aad7a2f499,
  0xa5899a3e55a4e49799a9cbbd6a15af950c94b1875956efa185ad9d47147585117799aab28699b3efb0c6934bd779fa66adc558c7335f6b14be623574324c55ac,
  0x31425633f638889e53f17b4ceeaaa9d331a3bec31d399fa8e424eb2125baacc72720c5b3a1d4784a76fba185aadc1e25a99a8377866cfdf6bd2bab198cb44a94,
  0x3a4758ad74aacb2aaa2dcbd45cc45fe869d95550c5aaf4f99f9634cc3d9627ccfeee2762ab
     ]) (by decide +kernel))
     (br 76
      (chk 9 3 2 2 5 20 (p512 [
  0xfaf4ab9885e9cecd21e98ac5270ab66a0c5f99a339cecface93a4df6276a517a4c5de7cb342ad06bf0c7584e739ac65632c5f9ce831cccf0cd39ac475a4e0f2d,
  0x3cc732e0e2b6659deab21c338be77a2c2bd1655b8c60a0c8f0bd57996937d8f121e505e27f99f311de7c9e32b19e55982fb2567da82e74da941ccab758cd1e25,
  0x7f9f65d9d632e4ead12a66bf5560aecd49c39cf966aaceb2ed7e831566690f7485ebbcff0bd5b98e9abc48792a66d066231cb71f277aac5ebc65640dce24cf13,
  0x66a3ee8f2b3bd5a49c4ed9a93cac3e59a7fd0c87aaa68ccd9aa83317eaac24e7d90743d9ebb32d5a33cbd4f8cd49cff12198bc56e0ad95a6d073edce3a40f99e,
  0xa4c3153675867beec626ce91c6061ce660af7db345bab5262e6fb41cbace6b6e719631c8b0ea33a4df621ef939cfb959c61e2e90ae639cefb07324df72721e3e,
  0x15d99a3d890bfccd0d23cac516284674d995334f971bec5e96ebf1366596231ccf2dd4210258a6ccb3ad7f0304c522b741cb12ed7e37856922af0ff49d76b17d,
  0x244c3adcf94ac5b97a9f0de4c4f956890dcd7a734cc4ad361df213a4b196ea12567489b3ace978ade7f9e4e671c3c18e628795ebfc9
      ]) (by decide +kernel))
      (br 160
       (chk 9 3 2 2 6 17 (p512 [
  0xf0da83865ab4852f4439b4e635c9541d2615ecb2854afba191927eba845c3c5ed1cad36bbcff17ee70ef98a333381857ab6fb0812859a5fa4e57c947fa55fab1,
  0x7eef3fc2b60ee72769396741ce7a9bed262e4cd24c9fa94af1617d9de73c1c7793b5cc647797232d5a528efb3849bed9b3199846c8f5aa1e24d561ae5ba7bbcf,
  0x8435cb9b997e2f457afc7c98e93a84295f277972b5928d70adae99ab73f46b9de5faf6623bcbd8ccbc59d0758ce72de96aa74749df675819a5bc6c8f5a931559,
  0xbbc668b57c9ce7ec942adde78d0c7797b195bafc5b9ceae89aab489214429ce78a54935e8b5334bd9484992a7399a5ed54a697b074946bbac83a4a5bd0cef52c,
  0xc4d98f5553d1917b312c22f6aa98c9df6cd091499d6334488863ed4f49d31b08951de7dd0d4f4666a92af5565a9423347da0e334bdaaa444cdf678d1dce2225e,
  0xb49e6abd15a5ebe44d5f61f677af556305963fd3649d8ea516a63b9c5b9355a9422d4bd3f4e33ace7929293f45ca6ab0af4e7988b739c71a06bd8c9533bd473f,
  0x1111763c6c21565ab5cb
       ]) (by decide +kernel))
       (br 150
        (chk 8 4 2 2 6 22 (p512 [
  0xf10e4797a4a93e334c739d072d4e64c4cd498cd4c55afb30af90cd31cb57d9d6a599ac440a1238c7c8ef63da4b95864a2c7732fc71973254668617b1949de32f,
  0xbafca3a4e95898d1ea64952b24a4ed2733657537c9d6272f941ce72a683a7e93bed264d495a72f94c4eb25675d5c4c46d7dc3c59cc77dcfc4ee52959d707a18b,
  0xfb286929093e5564f8718caf49ab9d2623687a5245a32ef2ace75bb3433422d2a3e59a65912835587d8ef3c506bd39d262ac3eceb57a62bd9984dad44db14bd5,
  0xd09408defb3ad566598e56883bac95be4e74f8b51f671abce731c0811a4e6957d9d6ab529420bd558af5294263becef1477dbe516156fb15e639de95be536156,
  0x1769f16a7da32ab15640ae2f12f25e85ada6862ecbd2d6aa2d64af91e293a627c9d6cf262849d6e71c61539aa8e5d
        ]) (by decide +kernel))
        (br 115
         (chk 8 4 2 1 4 14 (p512 [
  0x12fe0e4a4b141d5a9326a2bccfbf8fb38a4a51c3ebc6c62aaa3911254b19894b2b1574f818e93ec7da073f494a3c6d2614acd314668cd2467f2910966cd5069b,
  0x59110e290af4c117aad2064c527cda2f2b5582ac8f22d7a62beceb4f8cd5b86692a8891eab5fa0c888cd48a8e1ff3349cbf51c9f13920c915547f66aadf63acb,
  0xbf071295f65f866bed273acff4aa4a10295afe060da5ea54e6ab1474ac48afe38d4df675895942bf81a2c485559f8cd9c8bd2b66a7
         ]) (by decide +kernel))
         (br 82
          (chk 8 3 2 2 4 17 (p512 [
  0xf1f6989d2ad18e7d1f29578a6c2f883a19de53cff4ec2f5573f439394853f838cd3a68e177579ae4f8e4c526ca39aeab999674fe4e2f52f3e44a9d2ab31de293,
  0xd2719cc5595e7496e834589a93134902bd3e52af11561cc98ab45591e67b19825d456b04fa33c6399ea1458833a46bac433cb14d47a9516a58b35f616ee921d0,
  0x7f99a779434aca1838cd59c9fa383a662286434351d0e7328e3a53e4790757a0d16fb262678eb2ac1b5573f15350d06af9092b97874aacb71f2e30877d9de2dd,
  0x20c13e591bd06959c70720e25577419c68712b27d0665c9d5e5a4888f99594d93a62cd0bd438a14a913213a55621c5702aa1c69ba8da33aac8f27c2f92a74b8c,
  0x872547599d21304e90ff20d9671a7c7c9de60adc988eb5898232dd28f0e95b98e1df213a5568b2d25089fa0e427496232cb131d1e
          ]) (by decide +kernel))
          (br 88
           (chk 8 4 3 2 4 17 (p512 [
  0xb368e6998fd5f87305bcec8550ce7551ae659fe50dd61b5334d99ec61356696b331f2a10fb3bccb99a7c1f2733f50399a3cf23ec9b1366d0a126d0e5bc0d170f,
  0xdccd0cd7dcd6661ae43d0c6b91e733bd7a3ad354a4759f69aa52cd2528d91b2acb6ad16a4a95a5faf43e9675e88556a3d27192622b509334a1bae9a2ad7b0309,
  0xff424335ded71ae9f16a669af39266839aead4983a4e650997632c299a4cb19269593bec51d314a52b7d8e93ac6695b2927335095d35297d95741dd673a196b2,
  0x9f88741cf22d45d9169528435d7645a0e41d2a8f10e9ba18a1aac652d4145565aa7c668b53355e84a841f5435da3c5091e790de3d93e9b051379423ca2ce610e,
  0xb52dc7e9ae932523ad7a4c5fb3310a2ac873349b
           ]) (by decide +kernel))
           (chk 9 4 2 1 5 18 (p512 [
  0x889557841972ab8787daacaf8cb34418d7336b65c843becd74a8cd49c843bde24c56b2f0f1499f6262a1beca3a2eef0953bd072b049cee9a77a371955afd7b35,
  0x213357a4a5f3277da4c5a92b66a5e788cd2b543103194c425693bed9af95587da52ad67878be4cf1d2fb7e8fb4c50f171205e27da22ab2b433d0f191e2b512a4,
  0xa67674bddebd8c83492250d02b71275f9314a85fc1d1990af4f9788cd4a49ca52f91ae94a768389520cef1c448ca556568a1ac22d21642bd0d7909f29f095263,
  0x262b0a121f655d846ba1487bae42bd24af91fe5b9f2cd4192f19a77e34fb1f7091fe4aa5e858ca7c9288118aa12ad6e3e4fd1f277aad7a0ad779feb72d23349f,
  0xa255fb1155925255294459e9b24e1f4aa8ff42af642749f20857da572112a97cc4f97892119aef38c8f2ea0ac5738cf25a98a3ee671125ef9878b50fb5ab3cb7,
  0x4fb55af57e445d28f0c5409727e8b93a4ef49466a069d9ff293e5438793178835dd2ad16a8d972cd206324acbf46d2519a3e48cab4f10e2b55b9ff2912a2dd9,
  0x647dc2499a564ae7292be43fcf9669d32955894a1249632bf1f692b34e91f2fd409252f4e94bd9e22ce91095e9d28357a44585566796a495f28884c5251e3472,
  0x32ab0f97f8b93e4eb559162e4f94455ecf17e7d9562de4a9c8789f28787c9f56ab733c81314cd94a849792f21ebd1a5190ad7ca856e1a5612629cdc45f812349,
  0x793c43ecf1398fb3c5192e50943abc7b0f235df23e498c24c71bdf63fc90a72b8ddd113e61e4c5e21022bae4fb426
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
   )
   (br 126
    (br 146
     (chk 7 5 2 2 4 13 (p512 [
  0x5a1eb13143e52651af45eade5abf13e38d5b878a3a8d352dd7e2aa50a7679a6ccd0875fc1d6215ed593617a9532ca339935a1be48799a939f3311474dac55741,
  0x7a24588ad2db311264c6fa35d3926cb75692b4ebe424df2bd5584a93af950cb45a55553c519ee62838b2aac2bd7a84d54b77c8af2aabb4ac81c3d6250c439569,
  0x47a6a79284e90e35593ebd09b589065eb3c6
     ]) (by decide +kernel))
     (br 150
      (chk 9 3 2 2 4 16 (p512 [
  0x494d50a26b123e7da1e5f947147115c9672c375848894e4f189af52b310bf5b9172273f2242767f0921e5fcc57a28cbf16e5b511b2a9ac72623e8f6acd4d32c5,
  0xacbf1395cc9cb0c263e4e5512567d9e37519e5fcd626bd2e2889720caab3cccf0ba44d9e2e53e2cf4d54f0aaac445589b44d765697e992228f9434cd721154d8,
  0x12658a38de953de5624e84a264cd624ccd484be59e172954d455e6a7cb3e7e2c4f11960ead16d888d7a1a4e35d275560e848b1840db6768491149eaa954d6562,
  0x5ccd48f93e7996e1627b224cf28f0f1629f9e72b40432d6232c7e1212ab133c5d9ae809014693aab11280a570f9d88941cabb3c4acf3469948fcd64f550736ba,
  0x1e233cb13e541b6cec49d091ed6223ed74ed0938df22e62254e27850f931cbf2c52a44d4d3e44eb3e125451319e2c4f18fd86b24fc46a3e9993aa184aa1e26cf,
  0xacadaab27c8896d588f94fc24b944ccf
      ]) (by decide +kernel))
      (chk 9 4 3 2 4 18 (p512 [
  0xddfe63cac7d87dbce62959422f57e2b563130895195e44d62565354c513788a32dcb15f9392b288d55354c5572717f179f85e9f72717a628bf2c6273145e0f41,
  0x88cb50cbf9a8e33ec87d6c558b163a6a20d6e2a6bf2677f56e232b07355556789fe334c73fc39b5d2b27162a39ee2669aac64ecb071cd64e5765f13988fb16e2,
  0x6247c4c93a0f1bdc9d2b44c95a3e899ed7b311438f96295be42ad6723e899ed7a58cfd7f350910c589d6d12555f253c43e567d92ba6a2493a1e49d7ef9257138,
  0x1e43295641a571123e899c69925eac853e3f7d25769ba8f34ca8638d2b41c3c2ee3e93972f11695f5465d99e2ee1e23ea32ede259c789731f12b2b2567b55af6,
  0x697c04fb21e1dd271755652a589cd7228cbd3ed5f1f17697aa657a6713679271965dc3cb10bb2c61eb0cad4b7c8b92bc71cbd333c479a5e2e51749de2cf3e67e,
  0x553387ac44c93a49ccb0bab14aaac5a4f14a9693c488d5485bd92b13a58ae55ba784aa9aab26512bd5f8b717a51d063cc3ca13c58b310af8fa66979e20a36593,
  0x1197d5451cff5f5273e55623f112f59e257113e53e4451f17663d553228e37d54a158a543c4850ab3c5f2b3d563e5564f59878f123e11e5c90e955d576556562,
  0x42ac44accd4aaae222149544c8f9365364e5d626c722695aed322143363e939d24465f5515588da57a10a4aa4ef92ce95d35e229652d27a3a561f54b3a6761f7,
  0xc4449d07aa92744d1a509274ad113aac5f633c8f91faaacb511f68f92b7c8aaa55129d8789fa6441e2693bc4a143d8b390dea3975256b23a52b93a261525db3c,
  0xa318f2b2bd0952d332aa93a3ebf2caaa8b9555652aa755e965a68a3a5e95
      ]) (by decide +kernel))
     )
    )
    (br 146
     (br 124
      (chk 9 4 2 2 5 15 (p512 [
  0x6cc42943549c9cd4d11a588fa1d272dd46ab5ed045796e09d5556257a4cb7126910d724527474acbe8d7a99114ad3a276522acaf47a0c49a8e3ad2741a8d7abf,
  0x3b1b40c26d76528a5a3cb6622d2b2cb54d05ec0a9aaf9392f1e49f16eb52b24a8f25b8870faac2ada55954d96b1b271c63ad5652a8d5a2daa51a45197651cebb,
  0x958f21b4391ee2d4a33df3265988f7194cb9c8b1079acbde361b47955ab5432d153a5a5e518a52da71ab32d46d3a5b69a2978159c2ae344ac9f5295f2d536761,
  0x27617b694cd114c52aa5d9ca196e998cb2be2e50d398f94b59e4ea31314a95935d395696a4dac5562ef5549c6757daca9675ce4a99539dda433edb310a3db446,
  0x4cfa9a363bce31467993ea511baaabe7647d2b46c1ca964e2a6a32ec2f54665a76a59889da94af4c54d4d88129a99a1c5364e67ab46ba3e47e628891747e734b,
  0x1392ac55cec57c1d2713949d471f2528f8ef4328e3bd1f52a4e83cc42ae9a5b55a2acb12bd3a9b1462f
      ]) (by decide +kernel))
      (br 88
       (chk 7 4 2 2 4 14 (p512 [
  0xac55a6de67b8f75acc62283b344246d238fe28cb5678b539c848cf818f308e7b33c83750935f9766d03974cce622fcef83af494919136e743cab678739b54aad,
  0xdcef98a7481a4e28e9d2ae96aad34558e6409414a4549b69a2274b40c4fcc50f49d3a256f396c451909b15ea1529561ed6d4b54d988b51e647dcea51695052d2,
  0xe31de94a0643d4b28e4fb
       ]) (by decide +kernel))
       (br 94
        (chk 8 5 3 3 4 15 (p512 [
  0xf190b51062762274abdd612da1a2cbba2e7396f03088a1caf45d3a48bbd564c4ab224989d43ddae41cefa3c449112d779ef09499111df4758d092c68ca4546bf,
  0x3dde839ee4c4d743ca198a988759deab59c89b9c4365306b499b4d3de132d22211e472dcb9559093a5064b6562bc0d55709244e73dd823a4425e6832d59e3be0,
  0x1f052da686a3a565d4cd4866a336530f848ef14752cb4d4e6a958f3998a5276530f0eb305de5b93b4ae063ce424c4b958e4f4188aac4ad2155a1e4c4a3a56ab4,
  0x4a93a478b7236bb4fc3c2dd267197641a062ed03879ce20cef2ed4654d27485813344f9770f88d04282a1a630f7191f47a564aca089d94c3c0d68294c6d39779,
  0x4e45bc0cf71de207533cd4a668bb94c45211035193516ef327d4747e12e7095a2d4a
        ]) (by decide +kernel))
        (chk 9 5 3 3 4 16 (p512 [
  0x3a96222bc2fc8148942b70cd2856ea56287ba94e715d558ab4d99a3354619ab739d2653c879e74b5354a19657a3ecf14a934c479aad3b115a8e33bc60b9d5b29,
  0xce654eefa2e4c729ab7a089da1ee7072a0d365a19e73e246915725eabc3eba668cdaa8779ef57968cf3ce575953612ad0ab529ce18ea584a324acf32dca6ae46,
  0x4669a256cd3165a2deb52a4b93153b117992b3dd351729892b819ef114642498a8c863c3ca3bdcc0c9e224450374a7441e76939214ad671e6ab88cb5cf410eb1,
  0xccb87c444c4395b95e1e6a162a9b0996a945a99a25ab5214cd408b53a90f156e93dc3bd6a509ee80d342d455a9b01285de7bcb54a13e2ae62116b1a06ab52cc5,
  0xb160218a66c9d0318a5acce222be129d73911156738ab84a0251c4cde763426224266acd1566685aaade667a761e0f35595e51c90a62732a65caa56a3cd8a3b,
  0x1dce9d4f94b1ee79d34969d6ab0af5c8f332cea409569d67c4428d3a2dcf33355388a3674953314a984daac87888aaadcaf84884a6d078db346296a26d071dc6,
  0xb498b34a91deb55b8f31e6eb13b3129e47dd65b9ce23ee76083aa9a349b49d4492d40ce798ad5563dd4f4c50f3ac890f76696ab71e6a7a0ee718a5a9d6448f34,
  0x2d46299aeb304cf20279840c
        ]) (by decide +kernel))
       )
      )
     )
     (br 150
      (br 85
       (chk 9 5 2 2 5 16 (p512 [
  0x319e7cd9c4d9f67397271b3423c9b7c9ce79a32b115388c856a3e424e83798f3849271c5172ddf2cd098a3cb988a129aac4f12127d9ce78c8439cef41afd7b2b,
  0x422b6122bd12a516eb51d7358f8452d43ecf3889e331212c113584982889119899b3f8caf44fd632c62231d352c452c25e616ea580841c3d5749d174cdf22e4e,
  0x557d89395a8da4c3cd672c52a2c56b11143bac24b399a254b3db6225d612a508343a4e8dd2c5952b211723ed213bd4af198840a12a6afa7ca5447aaa19cf378a,
  0x33c3ad9a5cc463243c66c5c66adc9ca954d49c518cd254e74d8cf3e5623e6971148662b52ce212872fe528d9214a53514af93c4878a3a7e87cee22909e29399b,
  0xc8fa4288cfd4b0112955d17179ac9d6cd8fa764edf62564e2356d1392b5f2cd0cd9c982a514a49df2aaaca9ad2e0251d3f4ed271ae6593bc1aaf55888a544642,
  0xcc2a82ab8cb2bd2a4c54a2b2c74fd53aac7c31d3b87a8e9388ba4ef92c6620e651be63f0929a2dd4a71c440b19a92a7b7dc6411caf2b4f34a81d98e56be4f322,
  0xa52549d887a1a6293be
       ]) (by decide +kernel))
       (br 88
        (chk 8 4 2 2 3 12 (p512 [
  0x353a32dc6b505fb5d2abd988138de5b9cd331274c56ae395be40f252ab57114b5514b310f641ba850a94f9578eb2755339c3d95a889f3752264a9d7351b57b09,
  0xad5479a6241d319c88d4d9075e4a9a37314ad555aa944d879916c721e8fd4df62f31f41c87a765db2c3ae3ea1a0e955a82bd2afb47ccd1d6b55e8a511f32e361,
  0x5b4cd3ac679d627d72988532ed351ea72952ce4ea36534eb41d9a95ab244d533ad1b98ad4c893e799d65f95346cac9c4cb5
        ]) (by decide +kernel))
        (br 76
         (chk 8 3 2 1 4 16 (p512 [
  0x99022b52b3cd4af189af41e6fb6ba4e6687bafce798841bec6696ef3958712a6c2acf2916e812629d89b144da9a39cb74d6da35cb728d4a27423b9c63ade2701,
  0x1852a74951df5313af914a779f695bc5060876d20e8f88335df687a965241d1b23e2fe763ed4d98bc6421de79cac3ee86938a58f8a595bc66a54c9d256bf2624,
  0x4c52718e5bc3c8d2fc4187a4f8af52a6a799315bc445b9762751b14a57bc47daaa52c44e61e67b1e6bb9990712757bec4aafd261f6f127cbb5
         ]) (by decide +kernel))
         (br 94
          (chk 9 4 2 2 4 18 (p512 [
  0x2aaa296123ee22b95196716a88a3227d114e4f34669653489ccdf6a31f2d74ecc41f244abd26758f6274f91278894d78d54518f183a863c633474188b87a56bf,
  0x16295e34b0d74aae42e49578c853e3e4f116e22c794fa734b1e3210b778c4d5a12b4114b4d0d243ccc779f44194b8f99a54ce393be5191cea9c24529c7111415,
  0x52ca4b915e9d1e63da8e26204a551e3e2bc8333c90aee5627cb71772b56ca3c7e1e4d4ad3063251c51d0c949e7130c18ca3c51c7dcf090f138d6e58471b343c9,
  0x95c9c6296a35cbb4aa563eccf2dd4a176ef3dcfb3cd463ed394ad3a2950714af31395298a830ad3cd4ab714a254b72955aaf4ac498af2b52abb78c4c314a5948,
  0x72b3ee76f11e6aaa0e759295dd1f0877dcede321242a6a5e2b5722bcd73349da8c579aeef3ccf788c64bc8a52d5798f93f2cf1f14a33ece9fc1de2888f93c4f7,
  0x45ade414afb2d6521f72947ea62bca53ae375525e27ccf2be761eed7146cd1ee4ead60e1f6cd2d65675c4418b4b2552983a363ccbcce5778f8ad8f78da530717,
  0x66c7ca5a1f93236669043ce873b08247dd7771f62d44ec3c9521f1ba18e395db
          ]) (by decide +kernel))
          (chk 9 4 2 1 4 17 (p512 [
  0xea525bc4c5d9e67c9d7333d9291eecb1ad4627c8fd6435996a322321399133dcf34a489c9ceb1d6f954c5c9d701419530e73dcba55d2b529d7111298fbe51ecf,
  0x5f3516f54c89bcd29ad90749eaa5c66295c456a09893b4b89bcd194a4bf1d694c1c5bcad9a465310f36395e4ea948fa2612e70ee09f88ae51b4a4f33e5762224,
  0x71be49d9ee799c6a595adc1e71349d174ed4a3c48d5697e22c9cca51720e9598380a22a557888a02a509b9dabd3e50444e22a0bcc56ca56e4e4baa662357e295,
  0xa4251a947cb3498a028889f4ed4d29636b511f3354a7c96a8cca6aa24e949c6b51de8fa128099aa5142468cd7ccfc5a90678a428ca13315687b1366696b1116a,
  0x246d0f80d0c125e2253115a92966c4d4a1de50936f90f14051ac5079c04f93c50e66946a58f8a998e5c9c67999b110e3534875abe47993e9cbc6624648929a88,
  0xb788c720eb79c651d11aaa562631749d465dad5f29f101226336324f91987c451a4fc78c651394850e37014647bca47cb8c4a623135a8e346d0f314f121e5a9e,
  0x22498935490123d5ac56391118a909f2ad106999de8bad453552f151bcc14646ab4bb6292b46e0219b0f236b516b2b88911236b542642305094c4eb2b6322b49,
  0x21cad43c56cc14be0287893a1e9dd4d0e4ad1f4c4a38b841ce50f94ad49a8b588a56909f22b480a
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 124
       (chk 6 4 2 2 3 12 (p512 [
  0x72c61e24eada08ef5acc4589f65a87315356ce679dd499559591d693d05461474157c7c27d962c55735d5649c7f956a9d055e66e532b24e46d2748a1e41a56bf,
  0x10f24e7faa687aaaa1bec93856a86c
       ]) (by decide +kernel))
       (br 128
        (chk 5 2 1 1 3 9 0x7b425271d68891ae726439d5a3c4adba92f44c9b10ee73c4a34e8e735e1ea5 (by decide +kernel))
        (br 120
         (chk 7 3 2 1 4 13 (p512 [
  0x3becb7a862958a5fced2717e71bac2fce95599e24551518eb5dcc652146a5244bf32a2ad4a2955f214645595e518cf4c632b98f85c95ecf4c4999ee5fca656bd,
  0x8c91ae710e51a4246a942ae62131a1a1c5195f27099528f6933ddf650cfb5f89da9ab90a1bfd3b7db3ca194d5c923318c84
         ]) (by decide +kernel))
         (chk 9 4 3 2 4 18 (p512 [
  0xfe3217d8caaca1ca553778a533c79b9d191ae9d89867bed1995a0c519625790620d4344dd6bf5e88ca34c28af7f89587a94146a57da62879d6bd1d651afd8b09,
  0x768cc4c1e45777a562942ae637d29a67a275314a6791b297d890bed1373dd450df68c8fb49894d0d19519191e4e789abc2433f51d4349df624efb748fb304cf3,
  0x73215627985caacbf2c6622ac73abcc72fcb19f8e90afaa8c7a39e62bccb4455649c8395bec98931ba9070f528fb4c5191f666ae43cc938ca1eef14a67cac499,
  0xd273acf7988b6a951924f31958a5157314663ecd19a39d4a14abd51a621958e60b143ecb198982bf0c57d97a8f9271195ea8c9b2d4cf7993349e57134ec448c8,
  0xb8796a73cc58a4acf71d61de7b3ad567b8eb4c946bd262499ee9f9d6b15f92f2e53b1726099f1915e55c7c297372b1672c55649d4633e5f31049952fb3ae323e,
  0x9a0c22c792f8fe3ad5e0f28704a75a548d4f9312bc9f478a5a42ab2154a2acef3ed46b95e88ca26a6b348d2f4798e743d0621e835e955a691aa516a529cec10b,
  0x3327d761e4b5578e34a5467723295855b04cfb68ab266fb52d4a157279889f52cbb2c61e8f14b87a7e9989ccfc7fcce52334d7908e393857e6e561768735d278,
  0x45906aba9656232fb14a58c4c739f71f9f83b84aa7d72f307358bde6221ec13ac3fdf675a264121e2aca33d95ecd079c3eea4cad2266373114620556a511a679,
  0x9eea31f6a5a8275aac7bafd7a2eea52873f1292adf7551ff47739292ece74651b67c8443857b5cf339e2675a322367bc64f33ad4ba68d728ca5282fb8f8fb2c6,
  0x11b0ab38d9a898f7a688d60a62bd2867f8bd9ca662527b9fe7b3067ee73ac57ac49c88298b3c44d5e4f9568c98a2d4498ad7d8ff3ad06af2327daec4f95a5d
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_12 : ClosedState 218 (0x2000000000000000000000000009100000000000000000000000000, 0x2406400006000000000000000000000000000) :=
  (br 127
   (br 155
    (br 85
     (chk 9 5 3 3 5 16 (p512 [
  0x14251951479c5cf595887e6ca91e7174566a27ef34ec58915659e65ba8471a7e4f9eb43938bd32c7aa32b122293d2ce9988a2c5d2719a81c5495c4474cc666fd,
  0xc5454f5014d5154ac9aa2a23c6f81926cb196819034acf3239215ba0c58a42d78bbd47490338d621b515a68cb35e2259515a089527d17515e6097aa939cd9531,
  0x888d7abc547da763ad4b11afb419553ed5ebd9ac842ce9ec9e829ca062bd3b2062890f40c8dc291549d06425049d988aac9e9a4f4839aa0205cc0caf66c56524,
  0xa32af5ecd47d8cb3ed2b4054a405d6595299f93f40ceb45d194068a5ac8cd1c5ba4f11127445c68cd044c9422b4bd1fdf645ca62a3ec57abe973ac38cebad8e3,
  0x6124ad174661e444b53e4eb93899132b1143349ae4f8b18c9f6cd07f66d34ad9d6aba9a4fe2e8ccf62a1d679c25191f671c5474a32b28eb7391a4fa0c38e2a84,
  0x13ec579673fa023893f2717a739d7192dd9a1f73f40c1e4af319334053e9fc9c49c65179e893267430e649a7f272ce73c6475cc4aba870358c548c92915f1746,
  0x2cb111014456b19111b2a32aaca475a7e4253f5296b272a24cc7f2970b17058bae327ca0699a5638d194462f451c688a0298a321c50
     ]) (by decide +kernel))
     (br 101
      (chk 8 3 1 1 4 17 (p512 [
  0x13044da0e89a84988af24e6a59e4efb136833c53315099719ea1f4b9418e91358ba4efd508a9c85f614ae32a6fb43c588e350d0c4295e7ca0e2a455e2456329f,
  0x9463538fe2265aa94a72328987f6794eb14d8fb2843e55a44d22cf1f68ba32b11367ea327dce5260f30f3c466a7afb08b40d6319478930c64d8af90a94cd418b,
  0xf28495a2850f2b5628c9651f68ba07293e5ea21e67ac527225fb3d2567587da1f113e5095284c97260c3d177a8cf20ca13c5fb350f23c4ad45912488a121e8b2,
  0x2d48d2c4f9256679228384e50f2654b410cd95ca48399e83909f2486624850f8bbd445e7287a3243cf99882c54f0f20cf167bf48895e939
      ]) (by decide +kernel))
      (br 154
       (chk 8 4 2 1 4 14 (p512 [
  0xb8a9facf27618b0143d3617a8b79899223693f6562d4c117a7ea347d95c95932b16787dc54fd0fd4dcac4ca7a4ec0495a7e808bd60a2d5e27641a968b4adaf13,
  0x582964e97a530929a94c5484afe8a8ad80c85f623258a53154ac71ac32114d41c5dd6af0b9798a71f6595e648a2c8caa646a0c759f6935e89ec652109390a62f,
  0x629b2021075b458a52f49f9593620c464f14ad7a7aa2c4f4e67a9fa9b79858c64a1c3dd625e66a9445af4459ce49a86eb8aa9c466b62c5362c45b9d88cc25119,
  0x62becf138c7d93278a2c908c1459cc485f6719161f6a525d7a830a945cac7d9e621ea5608a55a9
       ]) (by decide +kernel))
       (chk 9 5 3 3 5 19 (p512 [
  0xf4c157850bd55d4f59f291e7118984b9d68d04bab56240c56321623e5c71516e719e71122a2c4b3cc53f888a7ade822c59f190fa50849ade823cd2b88c4dfa9b,
  0x62a5316122124e95e953dc5c89e589ce29afb5a87d9c69562c562215a9cc553d0e31c6992c62a7a856c553d53856c54f14055f4108b8a9ea173153d54e15b154,
  0x623e42d5c675cbc814c438ceb9789929666951f62b6772114b292862d4e6498f5818ad75ac62a1e65b9632119eb68f55bc542962a90b1478963298785892a751,
  0x5bc0c2c6328790f4658a8491949c59d0763172a1a2c8ca7b098a91940422cb1b3a431552c62921a3cf68a425191214bd29628b18cc555e48494c64fb67bac60a,
  0x871a565b12b36a2ce60c68b27ed89532b39d0657c79b26830fd958a1b5c235af3b499e627e84a4c0bae6a5cad065b18b539068c931464977e9214c5ea35e2a8b,
  0xf2bc8a83b14d5e6bbed26223314fc53bd4cd1422f5fa3f62a1d4a52f55ee3126fb45c4c2c52e5094a39d22338b122a4549536c647e9ea528bd31c3c36a2ae745,
  0x952c541aea57190cfb2c3c88b34a0bd5e64451923283a034514e2357a41d3e508f327e1efd7184fc3cf929498becb78aa2c4ad9e1eacf7d94e29cb74fdc627ec,
  0x4fa0c7a8939d9c4254bd4852925309126165cf114192b20c8aa12bd39c9339b14334b18ad0c2833d889eaa957911242a1a631518af56bbec41e424459a5e8678,
  0xadc7e97aa74186345c80d6c8b97c3ea2e538a5808a1489ce76276fd3352b3d47312e484cd19a3ccad0646460a62d74444fcece349adc7ab3de65b22a455261ce,
  0xfd25521334315192d56e5554e0fa80cec63578b723290a22af41b8cf519b7e94e5359a1197e
       ]) (by decide +kernel))
      )
     )
    )
    (br 137
     (br 154
      (chk 8 4 2 2 4 18 (p512 [
  0xdc3dc7150bb7d8bb11ac12373125e32738cf25c60a342edf7531767dcbe225d49cc648ca1e5d9aefb39e2abd2864aebe99931679e63ccd74c88d286a725d7afd,
  0xda722e4b12bd3d948a8a7b2187b3c294b15680fe4da2d8e4999657a9449893afa66b1093a795e6ba5c5098933cb1cea64a190625d5e65b34bb9ce6bcf5f6133b,
  0x14bb43c26d8e27572569d23155e4860224260bd4ad3361e222a72bd6aa51c625c8d232399ca5643dea989d2b111a57880b14c752a622b488a02a72bd36e713d5,
  0x3
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 19 (p512 [
  0xf0b72eccb8c8a1b0a40c647f7d8fb3f4b71424b9ce7de661e8b1ce879392b54f4fe42486661f68b4fe62464f515b851fa933ec87d0e8214a7aa2d1b94a6d6315,
  0xb7314fb7394aad1965da1e80cf4788fb52d0ca9bf45755a242ad7d87b678b766ca44e6a63ee52bd4c83ed5a932ec499ea7ecfc265764b8bb499e47e8fb5d926a,
  0xab68a4652f5869f5d14aa19eacf9484a86f3f96a53aec4857650e528325e78aa615e577da4c7e8a7738e746ee22e65224c7d1bde250df68b5e85bb3487850a62,
  0xab5433d4cd19a810c526df671a065952f3c478a07315855a66a945684bab4833d4cd5b878ab4cd52866add029315e5c8b72ec2dd262e4fb5854aada08b8aae97,
  0xa62a8287a9446e23312867db3e5227f193ec7daa697b1490ae29492ef15ecf43ed5a66856a6ccb288fb18aad8087d93660b152611b4cdf6ad3368650d019e83e,
  0xf0f35a932529cec516297bf6227a9433ecb70fbadc448c9327392b52b14f118a4448d5b962fd20212721ad9fab4bd6821e658bd47a90f57e568bd6c2be7dad5e,
  0xbea7a5c31623314bd6e5dd9e4e4cf12e4ca623d56341878998f59ca65e2fd16e9c8f388931464978cd2448cd16736518aa2c45fabd2323ec739f75b4648c9f73,
  0x59df6788a519e528bbb3bed0345d2bb6a34cd0b59ca56af8af78a74798fb27295a5d072eeda2c4f35f53a66d06522946b50e02f526288b0ab2a5e28a88d044fc,
  0xa54a43ce2280d04b139c4855e4e6d2fb16e83963190f35c6228c9633f0bb7da1e0b79ca56a52fa43d175f56e8d3342651aaebcc79a56b2a8aaeac6820bb
      ]) (by decide +kernel))
     )
     (br 126
      (chk 9 5 2 2 4 18 (p512 [
  0xfc4ad62cb98e6c95862cc63287aa48a91a15f15589f34393855a724451223d2f2b2566593526b2b559d28ccf49aa2a74a3281d0e2f4122a106bd504cb8ca5707,
  0xdc799452aaa292f4f98ac4959434bd2e8d28a3b9474c6073f8c89509598a5ef538cad8cb38e7638e5e43d313d4bb99cf481c662a4549fa7a98b8c9fa2a13ae35,
  0x31176989524c62a79d3c8a92b32d397199e79d0e1f350a25b98ecb89523d314d55238c63931589f218eb132cf9a196e56cc512f3554cae1e25c4b8c798aac42a,
  0x3cc459033a52f4b8e341c6497bc44cde271aec286b127e32465c674aac5365ea99f2749193e4f1cd9193e54da1cad7b312568a8cd92eaacacf533d15151719e7,
  0xe072f2568a88ab8cf92f67ace48bd461f3304fa548752d2f0b72ee56f987955103bba5e9712e8313aab8c8852ab2b12e154854e92b192aaf95c56212f81a868b,
  0x6799553c458c66567a88ac64b89e695af438e334d3e6861f30f4667b27013e851d6ca978ca4e45519535c67c8f9465150f987a333d5d89ea32e38887cce4e350,
  0x1d45882acf3b2d0d2ecdaf47b13b7c87cc0c3e577539ca330f272536331730e1627cd54ad9c6853167a5949c9555899a974fe3311165235112c5c
      ]) (by decide +kernel))
      (br 138
       (br 161
        (chk 8 3 2 2 5 16 (p512 [
  0x70c29377559e6aa99072071975ab439a0632df66b85d7acf42bdf66b9eb5da0ac4bba320b69f0cb7a9c69b09aaf54e4da064c9625b9428b879e24b92725dd72f,
  0xd727c66408cb27cfe931ae399d649ccc989f294c9c998fa368d7399269b7d8f93ac6697a819ea999f27911939a67631193d59998a2e1e24e7f0fbb0a728cae4a,
  0x40e66989163ee3632ce32c2aeabd1746e4ea53e67a3d44c94a4c6068dcf56f411399aa522bc6d15a6692a4d529388fe8b2ceae88b25c9f35ce258d1b41cfe730,
  0x1f66ba668bddc8dd4ca992aa521e809e2993e67a28e6b8f99997afb13f1966cd475ca493893a9535aeafaa68cb16757a37271f6c50ab8dacf354659a15ecb117,
  0xf92334d43c75cc53929a0ff4d4edf29faa687a32cd1e23ece32949993aa61c6b71c65bc9ccb4e5f33d0bd8c8cb8b919
        ]) (by decide +kernel))
        (chk 9 3 2 2 6 19 (p512 [
  0xb16b586ceaf11b49ad6a6cfc7cb4e5a94a8b941264f95591945d6e29afb9fb8c8da322666371a9c7d95e2293e678fb38d0f1554acb13f45c9f498fb99ac64f3d,
  0x77171964fc506a649b07477d9af1b09fa0255b9df643cfb718fb2b67dab5365c53fa78fb484f12c4f95093f45d1b6bcce6a59d91404b393e41a6629b67286c6b,
  0xabca752b142d5c6404d740e66203752be2e40636b7071adce740f132f206b1c66822eafb2322bb875bee6406a655cbdb19197188b6bcec43875c3d1971cbd3f2,
  0xcfbafadb11988b5534a6c6473a0671ade7238ce713f8cd365e40ce73c5f2314628c52ae7ed70c5afb12b6ac70f2dc5b97a7cbc47db9e6632a52cec81ccc1ce90,
  0x719262f54dac4658b74853514af153c314b7669324fe9b4180814ab5a0b8c81bd662738cb3ac49d0f5eb8e332f10f18a78a334d9da2e9f87dc655f38cafd4c38,
  0xb33471585312f5f62768dbec75c0c51503569075ea4e32126bb5b9072bb6360c5e9075693e306fb39ce25ba4c57a0f339387393512e7399843aed26fb1ce2b52,
  0x808aaaf32c3ae9aae95aab242e7a0beeaa177213344853fa6a52a51454fe42f11333ae42b0d060e4fc4194d498c1a55774fdc68daf4818c8a38fb9ac86632713,
  0x7a40c6415aa5908ad27e7d8fb8daf4a6a0632b08cd1394fd933e52671cec3353f58df733a78eb14a3acfb5857aa9c8663352ce88a6a9092133413f4d9094db38,
  0x210af3acbb99a067199a7aca481a433111b80a6271adc6b86384aa94aba79294455f9da1efb0a57d95b9dc053190a6c489ce5b81c681d94e79da8f2146c73ca5,
  0x1410af7da0ea6a949f1f6aa82bd2641bed031334edf6bda685554afb2ece33d683
        ]) (by decide +kernel))
       )
       (br 154
        (br 94
         (chk 8 3 2 2 4 17 (p512 [
  0x99768d2c59f191f6a98fb3ae9633e861e7091c711938eb66cfb14749df655c24e73c43ce8673b37199583ed0f49d3e46c46663ace312b75a34579ae4ba7e2e83,
  0xece73c6a6595753148bbc6861f70f71cc4799c6234ab39ebe38cab5790f1574324c485e24ecfb56d2bb2a5ef34b862b8cf31e2595e662a5c73b06622ec538914,
  0xbb16a78a4c87b8d43426533d0ae6b92ea58bb12e75da471b04cf87a2e18252962ab2ed6a0977599efb849ce46ce743de32b2363f98a2d2fb3c5117982ee228db,
  0x938a5a77113c65214b0943e8624c5594a67c450fa7bec6ba4e748679d6fb38c2bcbb7dcbe22109b69d24252746d61adbeca721ee3908a3a42fb7391b3a5e23ec,
  0x1091ae2d65e7190f46d514ce42
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 18 (p512 [
  0xd33e3223431d56658c7a390f51e56f946463a525c858a96c77c9e260bd439dd649b163616a8f35cc123287a7c7a9834110955b8c7a9831b1318799acb33e2f43,
  0x834f14f4f5e7318792b3c487aec8324cf332c6b97665d062ef51ce9d8c7659f625e6599aa52c7063e66631d9e196f93d4c12d556315c639ceb2122ace9719d6c,
  0xc63cd01080a6d4afb284e94cb1451df2a68b13e5211f2cd276aa18e9d98865a947b51e7a2bc52a62ab788d8becd712ecd2748da5eae99b2b196ab9e68dcf4959,
  0x8f3638a53ad5e831ce3ae1e534f388a6e56256eb0849edd6498937da943ec5a9ecf179a7c498f6578a517df63dcc39ee9f79a6e3625f4f3ed764444455e87a95,
  0xc29e767da3641ba5d719232444f69ea624054a465d60f6295ae9f12e759274bc41c454aaf7d888a9442632f33ac79ccc569d679c3d36222529d67b1e684a1e88,
  0xac6df23e47c8e387e6d5b848b49d7412d5098bcac38e768d92944483a69094fc90a1e84aac2acaf39e222ad1afb4b843a52b112624c8256ce3af906ab0d67db2,
  0x7ee98d8e738d09949277ccf452d532994d16aeb4a8eb0654d0eb87a5e535c6da60454ccc54c9ec229c99d6d4d9e8eb4e4af32d271d665c3cb68a9a6653bc99ba,
  0xc3a1256a1f2111b106a52bc9784a66978c72ad332bdf35527e759323ccb539d334fd0f908e993838ccba0ba50f4262e32d092bc32caf52a
         ]) (by decide +kernel))
        )
        (br 158
         (chk 9 4 2 2 5 17 (p512 [
  0x5eab8bd045dab65795690996fb156f17aca42c4a732c32cbd87d0d5121eb7958cb4465e2951794857c250145e4e49d031164a96e45d2722ebb256b798c3deaf9,
  0x819c6b725caf41887bacbb538a72ec6f97af4539267595e7db9c3c57a0db114242dd1af19f871adc872bd2e71628f322f5f314ad9e665d0c8d9e7271033cc4e9,
  0xa5557aa28e340cb79086bc64718b3d8cf3ad8b52deef0f163a5adb2b10623656e788852b8e121e69593f3c4f64ba34418de6b8af7da945b90f4be22990f15b8,
  0xa0d711115ec64a11aeb5629ea2acadac4a532c529c6628a532deb2116d5496e5d4b5958bb1e6b525d8b1111a3cd5687897264a549deb0112e8896319a0c5c559,
  0xe294954595f119088d0b5191214bd4a7196e48576798e795c458a7885297f98a5ebbab6b795b90c3deb41065c856a4ac5496f0f4662238d394ad4d466e22565d,
  0x6528e29fa34fa54cae22c50afc85434bd27878ab25e2dea681cc69af514711b0f9589525697adc29dd6add7e2259e3212b52a328dc064e0fe93a948da34b716,
  0x631927e4ba0646d0390d3438e6278dc57a4c835e76fb40d334fc5d9d22dd6a988fb73c6c5b9ce5ec642ec634cdf671a072f1ce39cbb2bcb54194e1cf5b13eb51,
  0x248dc04589015b8a9ced472d533af8eb5347914e3ee9a1525bc3ce7add7e563ad1b8c91b4645bcbc7db2a16346a0dce58cae7f11048cac2eae987a13211f62b6,
  0x25e32b2a1eb8a36bd264959f629cb132d4a2567da16aa2ac7f23519a6c
         ]) (by decide +kernel))
         (chk 8 5 2 2 4 15 (p512 [
  0x514fd1afb9986597678907bea34cd8da072112b659265d92b24cf3162bba092178c5c958c6749e223c7332cf129b3128278cae2e33d4f908f93a5217daae52f5,
  0xf8da0e8bbe452ab64ce4ebe8ab2d4749ee6d5162f4124e909034cc55c9d1746d3ab1988d73ccbb15e4fd2b1d29d256bed556232caf97bec57bc47997678adc1,
  0x35b85129c975e93949d63191564be9a32cbb54ca1a674187865a8f0715d95aab0f24ea7a56306062c4935f60f4190a2e1e27d92a3ecb72ad331b2ba13a7dd2d,
  0x33a50d277d943a592729ce602838b741e5274c6c2f6a6718a924e365fe0641d473ce2280c844460283880cae83170a72be224ad1b25288cfc90a5c8da52eb559,
  0x4bd072ace73ec6392f24f5b
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
   (br 115
    (br 138
     (br 154
      (chk 9 3 2 2 5 19 (p512 [
  0x6efb89a2c58a124262611efb3e5269b56866ab693d1c55d0475a76cfa5e9bbe65a1565fd5bbaa26fb5e94712a42856aaccf588ab529372b52b3357afb9e9e31b,
  0x94512d9498f4f12d52c067225aa5958a9a961f1312a56d374091f4cd4a2bcbf499625d4c2c7d790f2917ca123e53e3e47dccd090a52c5f67ca4c26efb3e5262,
  0x5a541406c2a292794ab4beac228e56b34ebb694b2d15bbaaf4beab680ada5295323f6147cf5f7332a631c6258541a796a2cd3b26ee27585a9372054b2d1d53d8,
  0x8f31f18564d2d316d7377d856e6f6b55e4e8b93d7884a5f32b879731f33d4844f61e8bd5e0253d1f56c7da3ef9243019ccec9ea8a8ba4e256af2c27928f3f272,
  0x4bc4f657172320bd53d4d2925e58ace56a7c3c53eea6282ea73635d52d45c4ddf73111f2759855b3527a9848a0375047dd55a7896348bad471f163515531532a,
  0x48934c6b64aba521938912bc94d9c3f9639396395b3462a7e74a4e66cb5219b89bab635d9d21253755e822363afd4c5799ac3c9d3f5f480b12908af95cde7afb,
  0x2fd2d14ab3962758a3d4d636694f968a32c29
      ]) (by decide +kernel))
      (br 147
       (chk 7 3 1 1 4 14 (p512 [
  0x1a085ea4449ba456ac52194bec808a9c051b3c50fa090943e531307ca7f411f32925aa2a7e908b0a8af9484e227cff6b16ae97d892a6e8fbe5173ec80d75d6a3,
  0x51f2af153a08f14068e4acb347c528ff012a6f196bad3312654c9355c6c9fc249e98e2fc95a293d485633a67627cc72ccbf2366327a5f9fc5867a5fd7466cfd2,
  0x3e47ca02a
       ]) (by decide +kernel))
       (br 148
        (chk 8 3 2 2 4 14 (p512 [
  0x57c866a644ca8424d6657becf1628993ecf92067d9d23c56e1fd26752067cd955a4242b56e4c91c7342888ac49315b030be2ae5692ab71b163133c496c3d6a9b,
  0x135798e877db14504c5819e2518b328d7a7d91b09163d7a56bed5e75849ac4912f4a7162a328451d630766c642aa8c9432b142832270f0733a91e63902918195,
  0x8b48c0cf12562bf1381a1278c6c4c80fa65d61f4cd169668cd0fa6445c460643de225c98a9c4b56681c4c205d6af5e8eb44c4b4fa56a651115e90a26bd0eb4ed,
  0x16a1f441a4ca329d9a2f61220ca718e7d5685ec2455a76cd19a3e8cd44d5a
        ]) (by decide +kernel))
        (chk 9 3 2 2 5 17 (p512 [
  0x693d25a8d9e2ad529624b49ea64b187a6c96a065e93b4b49699a992f58b398989124acd26666a6289bec4c47594287cf4a38188dc4df63ad0a3ed2ab14063341,
  0x39908b0abcc799a5afb62866a63255b85798f3719b254b47cadd1f17eb19d6c541e3620eb30f13ed4a3ed32ad0a55c55aaec04296022f4cd2960626546b70315,
  0xdb5d69dcb4668989d73d9596d126a9bed039c8a99cc9e9d2934f8fb2daeb4c65b118d90f89a6c0ff377da1e96a624ee4a49490c1c934049095380a64599d627d,
  0x15375a1290a629d9214c53bafcdd192331f1d70f2569c9634268a2d49721c932555651d0f4e495409475697524b5f4651f035882d6db2b26e54e573947d250a9,
  0xcf19797358d530af2959b6d31458ca324d9a84a633727a6693d18f313ae562949531484b1d3d97866d7cc59fc0c2cdd6a78c598c3c7d96f1f88859c44a7a8f53,
  0x9424848b34ad0653a9622116a515aa72fd62809e2b717e8887d15b098196657be4668a59eaaa9c852cf6be40d6e4dd751670f9693f4ee4a8f8a540525212c747,
  0x4c53913d8189314afb6690e33466a1cb357c44968cdaa9039ea723ad2f1f62bd09a2a6e78a5ebdb2c64958fa388be53a26425314e6e24e4b3978a2a629
        ]) (by decide +kernel))
       )
      )
     )
     (br 154
      (br 137
       (chk 9 3 2 2 4 17 (p512 [
  0x629ca52cccd15e8da5217af3928fb3cd9aad075af54e63c3e124a52b3cc53966a7a5a1e74f4be7295b162218e59a432d5045fa348ca5e909d6930ebb8cde028b,
  0x8a1e0f7146758a246ae51b5ebce123155d14a46ae60218b2d46d1f494cd12921d8a5ace494cac21d8b0115f091f659a1ebd4e9ec4699a5e91b568974bd3b485f,
  0x214a4f7494b6a9e93867d3df67bc4672204a54dc2053a568a74689d529719bb16029318a5e8c52d5f62cd4f9592d166c5334798f73cd9a46d2962ce48da532b8,
  0x2a7ae52956a1f095e8ad3eccd314e93051a4943ecfe469370909b4ad8a84c454a2fc579025c66ea531e028319a84a4a3349b8c5b695d314a331e823154f11799,
  0x602a314a2fc4093aa52cd8a6792b2cc29d41baa56cd1015397e59b162229c46b1c81445d23a4a7848eb3dccd29e95c44e99292b33d5e9b04dd465393a17bd0ae,
  0x5ea44b52844ea144257a970973a57a528b12967aa707d893454dd7a234a7ae5534a452b3479c955a0fb8c98ead748b914ea0ad6225d53350
       ]) (by decide +kernel))
       (chk 9 3 2 2 4 18 (p512 [
  0xc7c5d4b395a42848f9406debe8b311ebd78d0e7659c7b19f25277199989b14346511424e6a708fa19369582c54e4a88f95b35f246612ab0f91dd4e55bce370f,
  0xae9e129a3a4e29d671ded6f30b159cac93d4e3e3ad195ad5308108753b1462cb5d701062a753d2f5d6464a598bc44ad9af9a18538b159cac59890acd7a3cdf28,
  0x75a4f2b464a5a6293c95e62c6f33a612788a52acc12b53d24af380c5c979364f49e8bda5a2e97c95197592926c5e8cd41a9c2f5e2979627cace562634b5ac7cc,
  0xa56f328e22136399f6eb3cc485d62b5666389eaccfb88a36a5628ba9665d5774cdd62958a93c065a31aa52669394152ab475a4e62a7a66c451b9292b5ec7c504,
  0x3bce62cd14a294a779b1622788b9cdc0e67b7d87b7cb3455a329e95e1f6f39b963ad97ebd0af2468e1d6bd3353f4384c6c4e52b6548da72cabe4f71362553d5c,
  0x66693726e95d2d21799ee14abd12652e4a80bcd534a613270bd9899e3cc95bad451d63ed6349ce9958f33de7a15efb9b8f9255734f5191f275bece9478fb3dc6,
  0x69e229e4bd219c9e69ebeca702be9e7b3353d7d9d23ce4ab50a54e883669e6c588ccc236025ea4a6694f2c63e4eb99a72cd3153119a2b6cda7a62f388cac92a5,
  0x3cd9a5c8f390a522961298c44bd08753c59a6de617af34064218a5ebcc80bee32146336be67bee232f28a3ac8d2b6026
       ]) (by decide +kernel))
      )
      (br 146
       (br 77
        (chk 7 3 2 2 3 12 (p512 [
  0x23ae024c456c7d5d4b56af9101554af98a66cfc75cbe0616703424f3878b78f94f3ad094b521898f327e758b723cc579b35010b944d2179a1e809d6b53e65711,
  0xba97bccaa955588d3293ad5b0914a56902f113a3361274874adc66a06525896f14aa781c3c47d2197a124251f9d91fa0c04638b70d22ccc73a92b6d08a9129e1,
  0x335292372b27e3a92f2569cd054a1d5630313f5b47b7993e2
        ]) (by decide +kernel))
        (chk 9 4 2 1 5 21 (p512 [
  0x2a9c5a98a9d2964b58a9e96ea5898f33ad072c23cd726696eb51e6c51f275a0eaf18e6695e2cc89972f31d56e2cd331cd013e64e2cdd633466c9cc755a965711,
  0x59ab4bd5b95b6353d38c268629c2ce0ef12f58b2918d8f97e4dd337996e8189391e56e3ef33ac75c659a16ef30b32d9164c606a52bd8a24c66a6241a8cb33146,
  0xc42f59e668ad839d6335d25a8ad788b32b52b3cc589132cd5a9797b091d284c7c47e1278c6c668b3849e30f5b8af334f18c85a99a7895b133e42f5f2609d61f2,
  0x682c552a4c84a7e679f219e74cbd171f274913518731dcbf49d0cfe2b4af13b4dcab46de70944c59ba50f93840cf3669f3093a56e1ee81a0f098c851a94afa0a,
  0x475884a2f59569c484a2e45c97c254a3ae8e56484a0d4728d5a28d6a7fa185691ba3a5f094056ef91d60f384a36912bc8bbad5a2ac609423bad4c710181a0e40,
  0xbcb3c7dd7010b344d8a51c1ca8916518b58098e4853b44d015bc0e82a514aac8a55655a0bd2b553ac87f52cacbf8b9378495b3ae364b4424c69ea368bab479af,
  0x3d272faad4f4b4851ced2fa18b32b51b47d2f3057751d6e26f5d44d1b93c248189d3de5ea3ba4544c543e0616a7f3160290c5eb209555966ad2d478946f71ee4,
  0x4ac5188343d9b032bca393b4bcc1a18f351d2f5b859bce4e5f45bab33b2ad0f12fb7ac34735a3abaecb0941c9797d32a5a4b56e40c4ae072f749074
        ]) (by decide +kernel))
       )
       (br 150
        (chk 9 3 2 2 4 23 (p512 [
  0x50eb4c880a2251528bf468eb668f15ea0c5055e679e6133452d42ba95667b2224058e20eaf75888a9474a32bd59a2c4c8b518a5abce227b9417494178a6e272b,
  0xb8639e64f9728d46479a4e75d944aace47a0e2c5f6a51e6758f33ad0158d365fa0e2a50f598ab1d2b3166bf93ad429466adcb379a0e41d3f7db162215e75b14b,
  0xd4a998fd058b012427891f0eb162b3a9c3df27990f8085fbacb90b72cdf262c3cf10b375a36879f3073a475a1f21a08c511f2fcaf295563cd062d566f93a5198,
  0xc3df29d82cecf3b21c7cace44e4e5bc4444d665ba670f1567cc7e8218e598b326d6da9c4d3f49cf30b731cf113b2dd4ab6d4d5d8989b3ae1e27ea5938758b72c,
  0x8bd42459d4645ae3133e533212fb0bd8ca7d0f9d8af22c90bacbf8dc1c4d9932dd6789956798bf44e660f344ccf832a7579385997ea7c9c9b2dca9a5f1f41c4a,
  0xa0b994c667e315219b858d9b3f0ad62bc509758a0dad5b43e264853f2a2eb2cc3ad8a849f2ada58a2a0c7dab43c643413e68651c629f29f232ad15eeb44d0f99,
  0xec249da82276a52529d92945ab57af126e4a9374be225abe44a96a3ad1a2f45ed0529486268c8f9465433ae121672134349eb62ad5349d2af93a61f1f1512cd5,
  0x45d273ce2623632c59c8b6bec3ed5e66c653f1143c79a26589110cafb50d4a9496526e97ab2fb3ac569065797f130f35ba4e7da94979e6749f68ba33451f7295,
  0x2ca97af49b334b114594a731324262921262a52548b9664b93667a425bad463b16268c9193dc5b94a55bcc2bdf689b15063ccb52cefb46457967
        ]) (by decide +kernel))
        (chk 9 4 2 2 4 24 (p512 [
  0xfcb33cc9ca5713ad8bea32798f340d198db367e47c5054a4da3c29de68bc6c79c4e631113181889a8b312633f13745e2666bcc79becaf889472dde32962a033d,
  0x45098c91f45d4517d514b54c60627e98adde7111e69fc840bd988f6b49d68581c6425e27099487d9e3411715790ea0c6452a26798f33ed9a3ecc12cd13c29452,
  0x81a953f1e623eb79fa6215ea90ab98add4b118d9171672c4fb528afbcd0f5ac44e99c87d95328e8b75a13113a49dcc41735f2de233f9094110f27d0a43c9f4ac,
  0x875dd4b54c6c29b8a9abb5f4de662f7614de7f2b2ba4ccbc5ba7e223e4e944e1e22695c4455be62e44c7b98944d6f113ac84cc63e2f53747d1743d133a64e22e,
  0xa98bcc9caf6f7147078fc4498a2651e0e23efb3ad13103839e7471d68395f3988c84ad89fc0d0710698af65241c98a374711f3ad317d91783ce441c0e2319098,
  0xb2cb312d2759673ef0a3ccfb98ce5038987dcc5d24f91744c99d1c9f838e93ed271e64bece3ce7e8ba945595ef922f079b85f956751279face18bbd96eab28f0,
  0x1414c498c5d39237073ed27272989398d8a54a51
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 139
     (br 154
      (chk 9 4 2 2 5 19 (p512 [
  0xe31c77a1d132cd2e35d2747c4b68ab08ba929ee2c4ab4beb6a6cac95c4c579e64e52b2fe2644e769726e78a669dc557a47d136791324aa1c3ca3a1e41cdd96fd,
  0x4346bc465ac6998cba18b159bd61e27ab332cad10f5da351380895c047bc2513256eb1e30f25a4ccb3879e2f597b3c9c855b5d272e45cc453e2569f227394c9e,
  0xe25d497da4156eb9bc262a3cc2bd823cc8359c64235e67495e3cd2b84a5c7bafe26bd22a4b45a93f11257097b895c4dea4b427c8d285ea5ec25119b9e212b5e9,
  0xde65fcdc5891aeb12e79a322c42cd5a60d16564ad772d848b92cca53acbb1e65988f1d6b34f8f3a18eb23295a7d77419432cd770987846e42e34ac9dc643caed,
  0x6224de0278a644a8eb5aa5a8c89524a95a669ead46bc653e256eb468eb0cda29d6335468d0e675a7d2e294e346dee50c8d4bc39a5c7bcad3b2fd1b12b13e6baa,
  0xac975c9664953d4b56b11464f12224bc0557411de6b9c6608a125ceb3050f408425d6a331d1b16ab316b2b52cbc608eb166c53d53ebb25a5bd1b4de1e11e62b3,
  0x914ad43091ae88c866e166c5788c555d2b257ad156516568cc265a46c3050e39a62ab2cd273ae1e9f24a2564bad4c7304c516a8c98ab3889ee3160243dea2343,
  0x4651f1d63357256a5cc730416acd558cd315465edeaa518a4ae22444c58c9ea848ab19a8c8
      ]) (by decide +kernel))
      (br 138
       (br 160
        (chk 8 4 2 2 4 17 (p512 [
  0xa2c71b56ccb47d9a23f8f296760952dcf2ab43e7a38c38e4e52a768d99af91df072369dc0d7b4320e8890f7c9253d4d78193b65bf47e8fd46d033ad275e9eab1,
  0x7f3d93a3e2ec2a6ef75976af8f1baa8d212fe0e38d3726ef987a06bd13d47df278893aa6ada8af97185995e93be53d8d859a36f92def581adc938b710af52d69,
  0xb53d42b4cd4f5d6558b5718cd8da948d8eb38ec699b029f2734512f758a55867a8dc9c28c6b7599a9e9ae4bcbf1
        ]) (by decide +kernel))
        (chk 9 5 2 2 5 19 (p512 [
  0x3dd628d077190941d0f5d9535de62ef2125997e87b144953d7cc9cb0bc57a256b30f53e55395909659e3276783d64a98da4b8cf56113717f1b28d337cadd632d,
  0xd699a3646d6e0ab2dea6cd156bf9593b2949f2dd4d92da471969ada66a9884b8d534cd6e2ae4f3d2568d95635d6e9dce5f2424535611f294a2283a5c84aac6bc,
  0xe24eceb16e80df4b52de9b979a9be45599e5d499d4d477cdc67a18b5350c74a62c19c93154cc1949475c529b1c3c6294719b2711f4cd2b778e393de5254a44bd,
  0x9396e7e8ad15e2c3634ae5e5f9fb4d15e2bdfb4528aa57c92f2fc9dcdd434fc5daea236bf4852fb0d357a2b4bd33d273d44bd9e2fd7a56d16522a6bd98bc4a3a,
  0x8a375895acd1b38ceb1c66ba56af9037e9de75d9c38d1b7796a81cf52155af47c8f9809ae2ad0124ab31ae59ac459cbe361457ea3674ac6b39592b2ad96bf236,
  0xe53455a72cd1565ba8df250d9f29065946b52b4ab4f449946cd16695addf26788d99616d6a24d56f9a183cb2d03285fa2568f9de75be4cf4bac47ca5659a069d,
  0xa881bf452ab5463045b8b7a9a8b2f10a7aa5e4acf45696ea3508cd1469f2ac5199ab75a91b4cd3f19a254a3b19fb4528b252366bce686f923646e86445facf1d,
  0xa316a66aacfd27c4ac59add9a14a8f95acb4
        ]) (by decide +kernel))
       )
       (br 85
        (br 126
         (chk 8 4 2 1 4 16 (p512 [
  0xf5dccc4b50259ccb274cd2dc5ba3543a28b79290915b7cd14f525aa29624ad042ddf3257985ca126695b451f325145536b68facc7c962bb5e95317a8925e232b,
  0x7d667c867c95ea2c5395c5115c8b3173253d6770316e5e8b71729ca3d2e40444d167e28b3f334f58183991e5cac5964f52d5d5f247cf520c2f4f18fa02893e4b,
  0x58a8f25a188f2cc9f966544b74fd9aa2973253d4479662f4f5a58b39ecb66e25a3a9e35925af559c7a8b94ba7e59d147aa873d1ea92a8a39b363ef30a0c95114,
  0xaf3d466be54108f234578dd6247d257cceca2a4e27eadbe4ac9627ca4e9faccef9296114b2c5eb2d1277cab325233459e8f55150151c7ca7aa8945
         ]) (by decide +kernel))
         (br 146
          (chk 9 5 3 3 5 20 (p512 [
  0xd5f4eb46d4349dea1e71187a7c0d566368cd35c735e96a2745aabd4335c8d9eb3726238e7b2d7c88f2cd392b60624e81bd4e96782f89d23d668cbcc81b3e1eb1,
  0x6eb57c99a33cb7404f9818eb4056f4ad0312a1cd0f5a8ea691ae7596a93be5e711056c9c5696a50d3a4b25a811ae9baaea1df5f256d3d0cd2c8e6f319b018894,
  0x7cb8c5eafd6e3cd528cc0c1d4a5798a29ea75a7a8729a7796e57a8c46d7abf7ca3274ca4809d233e522cd29a9a8213d3fd05533ad7b0f05bcb52725a56e4e3f9,
  0x6a8933a9525a9fa863ac9193ab4b49d693bd46bab2498455697d7aa7438c77cb4b73cccb43946a59ebe47c8f917a7cc7ca0cf46797b513f84324c5e9f2b347c,
  0x48dc04e347d3a236eb196a51d652c7d01568ad12dac8872554b5b938a32d45ea9449d0ead0c1acb8d1b4ac95afd6e534ad1ea529c69d9e665d6c676731fa1941,
  0xf129b5350423d6a2d5021652d3cd263ccd75286b9e72d3c63e808b530
          ]) (by decide +kernel))
          (chk 9 4 2 2 4 16 (p512 [
  0x6a65d56646c45234b34ca66f50a8be4b77ab3c4c4b6cdcb37aa3271850bbc3538ca09c68f4abcc959e612ef93cd2a3cce343879bd64217b3d4dd2b84a961f2d,
  0x9d2c44e9628d7a86b976ef49d2a8cbcc7cb2ce30ba982f97a9615157a88cac469c651c79af5de4f64e24ecd3d656a5848eb58c8d8cda9a664ad6af92dc418493,
  0x1f077ad6b52748d12a46962812ddea57c993cc8888d1fd025be5d1f1965bccd9a2f431a671b2d4cb578bd0b3408fe9db354b2b7c8f51820a641a557aef464102,
  0x2f52b6f332dde2549f515c73d09946a622369529af52b6b517e41d15de28c791eb1b4cd6e294952b2b535dc73711a4e8572bd6a4a94a534a0a6f5b54c28d2ddf,
  0xad4484abe9a42479c867b3794bd4ca9d6668cda292b2f498b34eb4a94a38c35cf546eb7270952957a56d6a5fbbca88ef8da6671adc798f5235276b97e6589518,
  0x3d03a0cf4a09415d49966a7a84d16622849b8992c67aa2d04a514acf9097b32c4194d7cad4a1a3e5d433d0d6d47cba95f3d7ca57413c4a8961265e63e59e19a5,
  0x51f2fd271f25f8af57ccf9bac48d92787a949390f296669ba063e4b5266baa07411f252a65e64252767c067a4cd0319a8da673733cf11f2998f9bea36266b7c,
  0x4e4692a2573712b4179911295c701080c7d31889f224e5bbe65617e57e36a195f0147e9611a38d1f88bcc5997ef92732b1c7313ae6e406334516252d1a5f9373,
  0x1292cd69234951e65b96a7595281c451917ae917aba846be54a74c2499a
          ]) (by decide +kernel))
         )
        )
        (br 126
         (chk 9 3 2 2 4 16 (p512 [
  0x11395e94258a8c25d7a879f3039d88897a3c4f359a0f131425f85eb15ae5364e3c6273321ef521e89a3250cec5156e102b751d7a23cc7889627acad763359741,
  0x78af5115992d2c45997e6baf4b713a58f549cc716223296a267ad14c74dd6e2bd7588ace562fcc71f2449e4a9cfc8999a7c9e66b8185e96e7aa5cf11515ec4ca,
  0xbcd0324ccb4b9f34517e8546c442ccd796a32a299a1e2992c44b9e2bd233118995924a8cb5ccd27af527a35e32879257896c1124ba0d6e3c50725d46264f112e,
  0x21c959f2b713d959726bc3c67c65061734533496858bce969d94b2772d9cc4c9c8b352d730311f44c9d67b2c56d8a65cad2e5854d4653d113589324fe145e88c,
  0x50733cf94290f3cdea8d1ae2f4f97991319e89d44f9314f33d57628af91f2f39585e92b58e8a3aa9af128a79a850f9ca029912a0e6b71665ba24f916f2b5f913,
  0xf8981ce5a9cd1525097963194b5663c5774d95af435cb1bcccb44e5a8c85e97265a272d17b194f70a2c444ca19697e8caec7cb2c5fa330311396a32f3a29192c,
  0xccf926e968727496c335f32b4b879accf94acbb8785d93b2b40d7eb123278927334d725a789ae9615ad72326b514b912f3b819193c5764bc9c9393cd2f2d494b,
  0x3c50f10a142ad5d54579925818851434595adc9597624a850f15da554212aa13c4854b8bb2161e9f26e9f9452bc4a8bb57cb5f28c88cb
         ]) (by decide +kernel))
         (br 158
          (chk 9 3 1 1 3 16 (p512 [
  0x37aa0225ca92d42ecf97a9d3511297a96b279691340d09404e98c9532e45996f2e5ea5acb42c5ea7597a88a5325878588fef52d5214947aadca94647ac066ecf,
  0x78bd3d4599fea238d6e2dccd1094969680c0cbb32d7e275371299396e2de6e4e93b5fbd5422cc3d5965f9665bcdc0ff2b598f55dd4c4ac65966a566ca61ef910,
  0x330114a58a9a25c9f2de8225c5092e9d14a589292dd2f09968b150420cc575a8c95a7e6e2cc96a4ab14c49908d5ca6f4187bd4719ea2f5453d4c109f65926af7,
  0xe5a6292b514eb4f8cd2cd132e4eba0ad4a59726b9d7190834b6125c9d65a99b0f17a2c4a52dd6a3ae1e4fc75d2d2b4fc9622f31196689f222a511152c9519799,
  0xcb3166bf84859b5c49a4abf426062242ecb396bac314b759c0ce38785ab5c44e96f72ed098caf45b8b32c5423361e28cb70a5508a54bb3652a68bd2545b8ef2d,
  0x13b1194f9065f96af743c2fdde7ba1f092369c9d228e95ba
          ]) (by decide +kernel))
          (br 150
           (br 103
            (chk 7 3 2 1 4 13 (p512 [
  0x9424f589c9c87a4e5792e8c8f91ea9f1bc7c9ea8f1f27aa5d963e41fd4a4ea84ad1f30f0a57aa22b51e319599131ea1eaf94456a8c9e254d7b4b27675c3d772b,
  0x1133d4a32ec2e60e494f589858bd47abe4f71eb134687ac4d1b5b8834ccf987d4412956c4dee759e31916aa924a3d5096593
            ]) (by decide +kernel))
            (br 121
             (chk 8 3 2 1 4 18 (p512 [
  0x15356e1c6a12642f4a59396eb37c8b72cd62106f5106264b759be511a09272dc7335c3f982a11335a9c711233094f8e30b13d626b327c849ea41b1c8cbad2f2b,
  0xa887c6dde0e3399af1b9b8b30d7113ac75c3c254ad7ca84f1928bd35c6bbae329f1667587ca1eef38e621f5192f4f1222b5898285f2f53acbd92889bd63ebb17,
  0xd71eac72dcb31eaeb9b8a2c44a6c24d73ae32444f92227cbac294b57cadc7caf46b94259ac64b4b1277ca2249d0f639ae2ccf53351143d6f1b078b5ce3ad9334,
  0x58a323e527494c504758a85091517aa129717af124f1146546eb08d5044694aa17aa1231c335325ed04eb424446f28d4b86b254f528451ad5622dde20c677ddc,
  0xa323cc72dc979ae5b90f7316a2d4cd35df27ba126f0f5446264fe1297078c4e827ca66830b54e92e4bd21334f9528c13153222727
             ]) (by decide +kernel))
             (chk 9 4 2 2 5 20 (p512 [
  0xbc8777b2ca32cc9594293c954a28431d1ba6cc4999665368b2b1deb792750c9487947374f8cb2632724cb6a94a0a8e5164e46a7d3212f2b49495aec8328d6ef5,
  0xef2553ba590621e261dd5ef12568f92b13ee34a56a579aef94249898a5aa3292c3d7a494c515ef12d56ebb06b5156fa8862e4e7f1262fa4e8da692bba9699284,
  0x598b338cb7a2cac8d8a35a97f257c913226a538ceb25612b112e1be56256b54193387892ab53e5b51f444c11855aac4992b49f46b2c8fa6238d3e5687595eef0,
  0x893d2df252d6e28a71be5eeb39582cde30743c07195c9d6663be471a2287ade369f2722271915a88a36f743d7a7582f66ee31d638e4e46d6f3111a71c7c2ddc6,
  0x6bd2dd4699052bc45a9def93dd092dd1119a7ca125ba223e52e6b9d82bd0977c1d0f49428ab5779ae59a4e28ce349cf192be519759111aef917a2f55eeb20e78,
  0x9a5d19077ad53925dd652c74ad69ca2684bacde8351af47b9c63dd5b52e227c8f94243152e50ace560cd59be50f8dadc14a9398a2bc83a0d0fab8dabd5984ba2,
  0x8c949c9ae3c96a62869504c5418b523c5a9e283a128ca74ad1396296a8ca5c5298a272c54b8835aa32935988dbe4f12269325d7e14af91de46c1c8390e89a665,
  0x2cc545663ad46b531cc12b4598a32cd6a7
             ]) (by decide +kernel))
            )
           )
           (chk 9 3 2 2 4 19 (p512 [
  0x3d97370d75195e24e36959969d11e669d3190f5a6a4266a8209496d2b32edaf941e6e74a32a1059a770346d136b9965dafc176f3294ef889417a8f567c3d6325,
  0x5656946659d7371f275af428b112f56a56c642cd6a5697b0f67895b2ccd2f47a9f2bb1ea3e546f31e65d97a931034457a799eb411267986bc0cf91f3392da563,
  0xf109d2f4274bd7996eb588c645a93135c7f4ed2756a0ea109d2de225057b0f4f9294443d64eb6a8675be48fa5680cbc7c9d69f20e544f93ad6a2bd073d53af12,
  0x41c2bd7a1eebd5364e46e8620c4e97b271fd43a59392be6e5356d4c48756be43e5c65dadc297273adf256cad9df4b4ad3788bcc1029d2947f2dc5bada52ab5f2,
  0x625eb34e92a4acbf7b95e519dee95e851976eb28651a06bf18e28c519fc28dde6364e9d5a8b34dd42a50a32bd6a4c4af2fd7a1ae2b6c6c9dee97bc4b556addf2,
  0xe522a08cf5a97f373c44e97e2dd611e648d3465d066e78d1662f50b52bd264494619ab53c4809e2274f175a572f14628e525095ab7798ef3dc4e9468cbcc2d56,
  0x3e4218a67bac3ade6a3a5667d3495a068f9727b8f31e667d0d1f3232ba28b72ec40d135bbce823e4cf32d2b13f7ca074d9bad48196e8dafc95bc6522d46b9293,
  0x2b0eb3125680afe82f905bc45312cc88a02bf7c9c675cdc8fa028d9019583de0289acca3a58a5a5701223219bbcc20651be4a3afe6e2d45ca6f411634514258b,
  0x11338dee8185facd6f1113950e025fa52253
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 148
      (br 138
       (chk 9 4 2 1 4 17 (p512 [
  0x3bec6756228d4aab33c528ab28dde93859cbf55bbd3b49ccf1ed5426a4eb50a9b15f61f75377cb45552d77cbd7a574bd35d450ab9bc252d0c5beaaa5aba56f11,
  0x562dd439cc4e6e3c43c6ba96a6d350fb529d6bd0e948433983317d9f2ad0f1659d72709acddf681c4c3e4f197a423ee26b587b3c2c5f64b66a3ae4e484eb5a8a,
  0x5a8bb9627f304e94be7212e7f0d29b56c4c2f632938a12d5623dc1e5a0ad9a8e2fb13b5697a83a4e7ac8458a423a52b2467684d9d2f0969633557d435c5f653e,
  0xa6e2625ea514a5a9fcb71212dd4a5aa5e6d0a3839f6bd2435d17622d463d9f2979f5e2257134bc535f6b111b7dab444df6bd8c84da36fb15ae915a74c642f4fa,
  0xb3b54d2f12d5368eb1a1cb1aacb7a1c9c2e8bd2b5627485295aa6916b1163213f8ad0a15696a2d57ab129f219a8f548437a7e286669727e874d95359c84cd456,
  0xf559d62f5e24d4b52f45ea6e7796ab75f9432fdf72b1d6294bf7d8bf2c6cd2b42fd5626d6f6d95c3c588bf5599a9796e3ac4edf67597e66aacb79b896ac4cd30,
  0x30c77d8bd2dd532ad7e2d4ab3bd9b1b1625590e3ec52aad1baf91b0bb35d636d3348199a8daac66a1e86163379acec4d96e3056a4957e2fe3677cbc33606d88e,
  0x4248b266a34fca9a664dd46ab2fc2dcb52ad622ad535f89151cb12d59a3066626eb7316a99f6a3a6e7f0
       ]) (by decide +kernel))
       (br 124
        (chk 8 4 2 2 4 16 (p512 [
  0xb2cccb14b2b4296b2dc5895acd0b6cdd0766a94a8a0e66a3e2fe4eb51de2ccb75ecf65a2c41e6998f8f32aba198931b69533cd699e8a999cbf46e56cd33e6b0f,
  0xcef52bccf96c6c96a3635cf3195f61f73d4b54a5e95a668711ae79a369d1628db34ad2f45e99aa555856a372d25acf514cd83c9cd89d63ad063cceb4b91a26ce,
  0x1af034ad3aaaafe1238c5f94a71a4cbd83c94989565fa0e84855b1d2f07350d1a3eafc6589331df6aa8b75fc0c23563077a87aa9ccb42507668a397eb13366a0,
  0x969f6a5156212a898b5f5472669a9ecdc2fe129fa822aaaba8a9deb0314396a77074d4296ea29af5297315b852adc9d2bc799966796e95ab44e97a47d6295aac,
  0x14d50cef2dd2b1eecd2f47a8e3
        ]) (by decide +kernel))
        (br 85
         (chk 8 4 2 1 5 15 (p512 [
  0xa9df0f4ad034dd2d8489ed4d3b0d72e63684a562fe1e555692ecb5a98a52e6674714a59d9c479669716246cdc1c50fa783895e6e26e5fd4dde2c5458ccb5f6bd,
  0x3e32f308d528b4c951f234becf43291a5897d9ecdc58cb5e68c895cf447a564ea7e8fc94468a2c95e65899e75c0d2d26a79bed6b1127a469d621f534ad3b9289,
  0x3ca89de95a8650cb19b9510b975a353d90a362c4719255998ecd3bcb48cd1eb2743d1a3d525103929b5633712e4854a4e93195bec2eef52c64e87cb6123ade24,
  0x7dc7d574949ba06234b78fa4e92c2481c645ac
         ]) (by decide +kernel))
         (br 135
          (chk 8 3 1 1 3 15 (p512 [
  0x7a12b78889dbecbd41c7dc24e967cb47d853a347b0b36698a3364b1118af119a99798f10a68c9e2b308d7da3278a5c78aec75a62595e64952178ad479ab59f35,
  0xacfb978c28c577c0d6e0b647a948d11b112d42cca75286923622c5464f11665b9622dca5889e32579879c24e93c59f3d1750aac5529623acb32ec5999a62bcc7,
  0x77abf034bceb109668875398e22684a9cb39786696a569a5415b8cd2d562f305cc653a2c55a5e9d2cf18a3
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 17 (p512 [
  0xb8a17a9132eaf5588f5284c549d6ef31d6aa9274d49d2c5e61625ca3576cf0a32ee8e4dd9e56a762db470fb56b3d2ebd968969d677cbc834ec95a8e7badd7f09,
  0x78589768d11aa6a6f1f4d4a7c4c5284149d755889b2948da4e9d24f4d28d7233d76f3166235659a9eac511b4ec872d22b2ad5353d46b3e6abd7d86383da8df64,
  0x13f9298a60bcd139bad462859b5c92cadd27bafc4656a4b859bcd397b9d32d5bc44928972b925368f528cb13354d4d51a234b315a7aac521978a50b179bd4eb6,
  0xd6a66859c4c33e6ab54bcb44dd3b35d192d58a26ab566cf4685454d48cac44ce6a58a6ea55ac95e640c11af362cf46697b25262162f33a64a9e8f724af38c93f,
  0x76b976206eb3dc53b5c6bc1d2714e3a9773b49a3440d6a5f9457d91916af73bc5aaed3996cbd7a5948d464b53346096616646a8c8752a325544dd2752acc9bcf,
  0x92ed073de5a4e4bf08b5fb5cbb0b554d063ad2e5f8ef26275a3735315f625d390f75f85fabeaf7d8818cb5cbb9da4c4d6565d8fb3dc959627bcd47f3db3c22ca,
  0x275aa0cada5e66cb14be5a297672cd2b5aa5c4ea7a2ce5a758b15ad042dcb94599e638cd5f6ce594eb33e6a3ad2113ab595cde260b75a92d7dc4de2f31ee51d3,
  0x3e9088b24d7d4f497c4d1f7dc0cb18b79098e504c55ec62c6d215a85d3bd352ce59d2da7a5e13b3d4b64efb2969689d19efb4b4da62ad43beee167277d92d53d,
  0x95e3ed3b54d3d8f8b593aec758b6d44b75acadeb131f62ed3709cbee869bdb52b9092b898bb47cf111aa382651af53a57656c865a4ad372a64a44cf149633072,
  0x286998979d972bd1ee5b44091b19294eb9aa4a2da9d4f4b68f72d07b29e9e93a0c5091a912a648acf372da2349916ab796
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 151
       (br 121
        (br 135
         (chk 8 4 2 1 3 15 (p512 [
  0x32d0b98485d539765a9592d4f1528bd49cfd1665299e5096b35408bd3d4f1a089f2743f6b33107729d8e9ba84b5588cf16653a12a528e9b99e5d94e5aac53725,
  0x3271d947cad6862cceb14e639676527c758f55ccfb4fa6c7cad66f3509aa6e6e8d8b19099bd751b26eb7cd4e35991b5d88b13589a32b338cf96388d98ef54664,
  0xf50318e29d372e5624c846ac499a096d8dc848c8f149df6538b3d462613e59bf5197188ddb4b929c7eb8c93c4e7a29c33612b919e9d3c4e33f536464e318e2f6,
  0x4242b4a75e963131c65dc9ca3840c4e824e6b22ee4f673e459a628d96584bd43f6b2a0a32938b15045c977273d6ce7cc
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 17 (p512 [
  0x7424719e250cd7315254b47d1fa92a468e2447d137ad982989befb655e8c5096c056a810d73ecada5d1b166c584af66a0fb5992e98df4aaab74711a75c068319,
  0x62c7142284972df35528fd5956235cb2a6a975ec4c3e4ca2c4f72517a4ed8ec5c9e132d017d02a3876952147d92e3aa4e21d2692afb657e8b91ae4ac9faabf4f,
  0x4b96f4e551528b331c4bbf4ad2d59e5ec4c63c6e6a565412b6c7273372b6f1496ba15b9c9fab4ab3352c44e98e2bf5b3ed6341282f11e2bd9f8f146e42142469,
  0x9f2509fa4ed1b7dacce316a788b34c8b367a06a38f8a5256a098b4ad777ece47dacf092d2a1a3633cfd5096b352829aa133189cdc166b58d8a7a954533cf51f6,
  0xd025bc5e90e52d9d2146e8b09166538b17e9de2c5366293d2d49e9ea516132b14e16653a853f358d9e218280c0c4dab280bec5894a18f5984a84f19090140c52,
  0xe933019a9f217a11b459abf42e4c59a99a90c051b7d87ac04bd2c6831f1218d890ac6830310144ec20c53d4b19fa573d8d9722e642404a8a8e6bc6e6a28f1b49,
  0x93acdf64f53ecd3d49aa82789352caa7a73455bc9acf46397af17e8f12a22e5e2bd2c6623c64b131fa11a7
         ]) (by decide +kernel))
        )
        (br 124
         (chk 9 3 2 2 4 19 (p512 [
  0xbaccb4a6e2fc9f1029b2edf6598fb6598f439693726f0350caf8b3264bd3eca5958b388a07531fa8abc67a19efb04fbd706af99e9db2c93ab6aaa7a9daee670f,
  0x1e2a49c59a06fd2767a996759e315a08fb35c9cd553719e8d8cd3f6aa46cc7988fd9bacc4062b439a8fb26a75d551b23646cb7294cf4ec5a99a52d56021f6999,
  0x2d508e351d3b49de224c669ea4453233566b709940c938aa5abd127355f95116b35424bf0b79b96a5fbd4bd98c6cae92b7e92b5553157481bf6722ea60a049db,
  0xbd88ad2a3a4f152765e8a3c051549cb7a9cb4888b722271a6cb38a9157aa5b3712a96867c7d2b8aaab355a833eda24cb733d5b3726a22a9aa4e6e5abd47aa6f,
  0x2a5a825fc0cf792cac968d63c4285c678cb5d65f9252cd314ccbf889ee7d94784c9c3f9965d93e334bd2ecce166cd3d4cb1ea9f33e6e4064e14e5ba7688c04f5,
  0xa17a80c0d7e2eceb4eccf78c9426aa9becbf5053a789c61c6ef50d3740c78afe2a3ecb340ccf4dc9f38cbf8885996b154442133781afd6e1c715425431c6b721,
  0x457f030a3cd5f60eb9ba7a7dbd4fd8f848a3f033be2a13abd1f675c7cf796c245896e18ead658cf759413de5a4b49b9d6295c71f16e80c0c8893e56a8e71a756,
  0x9a9d65ea744d65a65cdd6b111c6668a0af43bcdee333c4dcddd6a79ea404fd9dc54136f53ae2a7e93d28f117d84dc551f136b709b8a9d49bab56a204bd137014,
  0x12d12d4e98e870b57ab3cb709d1472cc9d4e66a0eab14db35f62f51f5f9452aa57ea6fb47c
         ]) (by decide +kernel))
         (chk 9 4 2 1 5 20 (p512 [
  0xe43aaf45ea55162cc9f225c6792a64d9661372b5ba5e1e10e49bed034ac89a5617aa34ac9b5cadd7e43c51a069725a8ccfc28d2e5649fae527aa8b98caf51afd,
  0xae173554d53e2bcb3959e57a18b391365bcb4bd35c999261d49f05f49a268b2cca35ebec599375bcac2e59e59937034b8cf20626ca72244da649594e9f598b12,
  0x466ab2d1d628d9a25dee25ceb21c8ddd4c58487593e8b38d722ed833509f7da3e718fb5d8b5b1a722e6ab4513f3167b035ea34598b7ae4a5cdcf24accf2cca31,
  0x3a56a1d24d967034057e4dc9716b3d494bf8c8a526c52a2e1eb70bb38d1343d099693b2e4e39e859254b72d44e9c6c51f69c84e92f5b13b3f629395a8bb28cc5,
  0x77d9c6f7496322373511649b5c59cac969665190e49c257e2cc35c4fb165a66854e8e9edb4a3ae44fcde6a2ee66fb878a3314bf4e50f81af480826ddf0344cbb,
  0xd432a6533a382c347bac6d4b9593f1d66ba646babeab351ae95b15f61ae554d71aeef9a8d727d8a2ce56fb0d7629def74b91b1ae35e67351ae4ea365ccb4126d,
  0x40d2d2021915cc6417545295f6879ef351674fe03279692d8aa06b51ae938a3a7cbb16a5d8d70ea792
         ]) (by decide +kernel))
        )
       )
       (br 154
        (br 137
         (chk 8 4 2 2 4 16 (p512 [
  0x28a580ad4b79c611ab946c60d3c8dced4e65d2f0f3d8fd3d45d8bb7a95a12a86fb0c738dfaa1262969eb0f1aed38d77da3235ceb4b8fb5c9314b50f7eaf682f3,
  0x9b59632bd0a728d0162a4266896ad4c588841ae4a928cc77aa951a2223051abd13ac49aefb05747d72969828ca5c7d8e3b2b127ea32a125a29c9735d7a172835,
  0x2cccf4ebec266867da630f242334eb968bd87a32971eaa12b8b96248329c93927c4bf4b52222ec977e99a2edea991767d982306222e5fa48432a8c8b4b8c125d,
  0x4dce34e4bb0fb6b976874ac514b13de5a3dcfb5e939272b2962fb2ed377eb3c424fd446d25e84b94a43926c72f4e31fb0f96a322e56a2f44c8cf5c8bd33e6e
         ]) (by decide +kernel))
         (br 138
          (chk 9 5 2 2 4 15 (p512 [
  0xc687c9d33b4969585423ad3354c9fa0ab449826f69586c695bed564f98902d56da61e47c9fa0b3426f474ecaf7da1e266b791fa9aac9fa0865bed0f50a967af9,
  0x3753ca9a8b795b676fb21e9dc7c46e6e8793726e7350c2d56da9c3c53a6f1b55cad9a32c87a4e4c93b8f8b0a549195b344adfa96ac57e26691071ac2fb43cb09,
  0x67c7c8f93b2c2a0c7d5a7edd5460aa1572b47ea6586365356d31a4c985586bf839bab4fd15b0f04ad37b496afbb6cb56221e9f14a50da34dd6d2669ba1f53559,
  0x1f68dcae5a5be1e27a5883b4056690926fb3a66ecf179658eb5a976504b55b480a12296d2a0cb55a1f65aab52da694332ccf7e8a1ccc4ecef3ae6f2713b3ad56,
  0xad2262bcaac3cad29f8784aac47d99a9f9b90f49d33a0bf446c49cdcb49478da764f66e632fac57d92b3ae5b090b17e96a51475ac5215e88fd851b9e8bd2d67e,
  0xeb928a98cdc3991e519411ed06ef1464a9c47596758875cc4a59e92d4c5462ed0f90a7c9ea3651d534c66e9321ea393d9b8eb4dd4735ce22958a98cec2694f3c,
  0x27b635153112b4c68
          ]) (by decide +kernel))
          (br 141
           (chk 9 5 2 2 4 15 (p512 [
  0xb51a31c79ab4bfaab342fd3a4ac9f668a156abdf23e59e334a3dd48ca1ec50d6a59691ec8da8e6c5a68e0f33d51e1e2ac59ac66e24d7e30462cf53746c457b09,
  0x3f4713ecf87a4af92ea628cd13a2e59b5f5d4ad3153e52da114ac514acd468acd7c4ecab5884f9ccf313a46a875924f4bafbd5750ab2fc9bdf4f2255751625fd,
  0x4452b0aaa9474c43cd571f27c29d375592751d3f2b6688fd64f119699a7247d9ac70f5334af371376692a53bcca187aa64f19ba66bb8cd63a7c3366e19af54fa,
  0xe6e5b4eb959414ac62abf37ad855d050f98b3466a623be7693d2c51eb6b09612644cb3533314b5a098dd6cf5e603e4995f474ec505195abcc232af5ab3cbf7bc,
  0xe6215e7629490a343166e99a7c3064298a65eb0f3dc9b93f17ead88f24d9a23c9f6b89f33d73471dc67a626b95f55cdd7a514b09f62e66ebd24e6b9662cd4d27,
  0xd72329085ecd
           ]) (by decide +kernel))
           (br 135
            (br 153
             (chk 7 3 2 1 3 13 (p512 [
  0xb35cf19599d305591e6b7aa6cd1f6d796be414afb88aee60af43ede61eac725b6f49cf17c863afaf32acbd6092d65ceca8896dfca77c996959479d8cb54e4ecf,
  0x12d445193c4939eac107a9fb1fa98c13352779a8e4f8f
             ]) (by decide +kernel))
             (chk 9 5 3 3 6 18 (p512 [
  0x65119e8f5465621ed1190acc788a7598f963c7e7616b7ca0cf195846bd4929eb653f459c9bc7dea98a56f9a18b12735f10643a3f592574b23f3d2dab53f6a6cf,
  0xba4e25c8c9ea8d2d6a5a4e9f9b9214f63e495572ad314256f1213cd064ca4f378891f12a63963375bc5dbf4ad2b2b57c82fb0ea384d94e8b31e6ef332c659f64,
  0xb31fabb28e5da4e8c93130642c724e62bc5e65bc7f47c7b11984a9cbb1ae2ccf39e85cbcede3acfba997353d2b3ed3e2cc5593efb4ae6f115ececa59475f5f6a,
  0x9b8b34f9e214aeb3361faef1be6e4aea678aae3e58c59aa666a655f31cf19384fd0cb330ab6a02a8d4c4fa036f9691f13f373f4b514ab929652d3e6694a2e642,
  0xcf193847ed76f04cb35e7370ef405569b8ab31d6f79d0e5a9589d2c55f2568fd6495d2c8fcf495ade8f9377db348f9f649ceb96ad45dbf6a6f909eacd4e7e8a7,
  0xecb5322cc3c64a75a5b6314e5c98e3be42424c15a4ebb79f614b313ade34b189b1c7cf6f3095334668c12d6c62ce86ab0b34ca94f179866d95514f459d2ca5ba,
  0x1a5665a5f4837a862d949f88a54b5a8623509be888d949f9bc844fa4af15291114a59983373acf1111334f150e827ec7c235ea8894a5699b211f62deab4ddea7,
  0x96a4e9f2f45a93a4457a3d519469435453eeb23e469e28c92d4657a4653e9709d4397a424f54ab05024b44da7c8d18e598e34fc444b55653a3e4b5274fa1c349,
  0xa6f097599b5945a92752d3e38d7ab323eeb8897b22c84a7c88af51a234bd2131926e31d1a334b33ad7b2d15659c7d2e2f5274b5212ac4da5a5ec44f5608cd296,
  0xeb13171bf42cd6ba394747ea6be8b34c66efb1254add62334752d7d28f377d898b8d6f7ea7c7eaca27c911c634b3521598be
             ]) (by decide +kernel))
            )
            (chk 9 4 3 2 5 19 (p512 [
  0xe9285c44fd72a7d1cbb35ce39993395bed7a51cd74b4c133ceb1d6212bd4947598f4b4a85e9c7097bcac5c8c50bd5992e67a7e1288cdc2667dae57a67c7de719,
  0x9b3b2cc55a4ae30a171d4c315f63f466cb5562cc66a945a4c74b5f24688d5c982ab2a220d6660a844f98259b166ef3083294c166d2d235e6bd0f579b3e4f091e,
  0x4695e5dc8db88a3d4cb1b4af43cd7ac508d7999e62c8531888cf2ac679e63cd56f92f4bf1f228ebda9a963cc77d4e5a3ec96a96f312d799f6bd33e6e5fc46561,
  0xaf49e9962d44e98755e5a7eb353d07ea7adb4b798a58cd7c8a7adaa5d1d7b2d7dcdc2c4bd96a4a4b4bd9bb3e571117a67c9b468f33346692a79da4a55c42953e,
  0xce347cfb1aecd1de7d9c69f09cb353d3f5f6d59822ccab96855c9ca7bec5998a5acb6c2a5bcc71866aacb5a0a7aa58a9d1ca9ad275ccdf61f79b1df2d1f6bf7e,
  0x271aae4e2ac6299a998fbcc3cdc62344ed5e52a7c4194ad73ccaa9af214c5f63ed410fb3ccaeab8faf42e5e615eb69362f4572c5732d7d8af2c63ecf9b86bae,
  0x15d471ed5b5588e7dbccf7a08eb5faf63e16a5ecb5250cb96c9c2e4af3d8f32ed7a7cc7d9e1625593efb1fb1f27e18ecd2d4b1e0e5a7ea620fc9f24a969fa59e,
  0x9e7485da7a7baf642928f3584fd314585e654df3250515e671aae825fcc64e38cfb1f73b18a19aab469327c89eae55b2652531682f316a9f87b295e62bd762ec,
  0x25b21cda347a89d4b525559ef4112d9997e579375696a4dd2d04179a76b52b54a254bf4c8b53d52d67be4294b92ad6a7e8f30f371b4a2d44fa7679af6c25dbee,
  0x5cbf462bec6293751a427b89914ef7
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 121
         (br 137
          (chk 9 3 2 2 5 17 (p512 [
  0xcae7a43c4c61e8cac45e8b12dcb95ac44f192887b1c7d8a2cb53a4694287a64b925a879d64b4fb10525c5896d153d2e521af932b127e2c49990a7a80cddeb41,
  0x873ac5ea551f4b84fdfa8d2f5e345095c6c59d162290ad65a30478a02992f44b6ae8fc447d96a78c844c8b58d97a90a325cbbc4292a7eac4ac937889277e8998,
  0xec2f45b966b58895d514ad8b17bcc459e6293cdc4697a5894f788a19bcac7da229ca6e95898bed433f7e9013c478af49fc44809fa788d75e8fd58a549097a404,
  0x54325588459bc50b3d4b1625c8a5284f159b5c12cb53d56216a62a8d4a8716611b11596322e4bd2961ea72622052d38e7e25a95cfd9e4b4fd6b90f4654e973dc,
  0x7114682567225e8a98bf4679fa13697a299a4454a4656b2d2425865a4c8afd84994aecaf52da2cd692cb31ab8a294ab39b8b938e5646daf3d13a7a9192051b2d,
  0x44b96a78878cb52b4c53d4850919e2e4fb849e225cf19f95d255e878cb53946466a7b8925a3bd2bad9e21e32d4ae7f650b55b9f62d54a12e6b98b2d146fb4673,
  0x86969593f167b2db47ed7ca5acec57d8c5296aba63678c8972cc3ed2b234b3b2a8ac2a432d5a8b757c8da973f13f5acad199ecdc5e95f1668cae52d1069d5ac9,
  0x46b15459685ea8b2d3167b191659fa9647d9a12b3f4ac2c4b75292acd28a52af65a12d5bdfb4b8ca5c8d9f69e8afa4277ab31b2be5891a9d9688d2058a5cad44,
  0x2c58eb5cb4a5a5aa2cc459ecb3925a4b531625779f887a7a0c52d2d7e9e46bcf431d6b96a368fabe8d0cfb29f6468b12f4
          ]) (by decide +kernel))
          (br 135
           (chk 9 4 3 2 4 19 (p512 [
  0x3a3293ae43d55d3be5a8fa33370c14c56f1b1f2f19e830aaac4572fd8188dc44b6866d748d4f4b9588eb2eab1266828dbd42c5094466e182f54458f2d3c6433b,
  0x847cbf6832d0f98da123344b942b113b3927327099cc697197e8aeb1d1b11b4dc7ed547de3df21eb3731ebb5923663a227c98b57cc559b365a33c5721d3347ca,
  0x26ebd84c848dbae2231c77a22b53147cab258b321333d27b711f658e16de55d851914cd76faf509f3bd9a13e778efbeaadea9b1eaeb494234a1df446b1dea8dc,
  0x909559363356ea5779632d5273acba95b0918e58a6ef526759213252cb19ae91b42477d95199088494a439314dd1b9ebbc295256686396ecd9996b5d2d727147,
  0xa52bd4bdac9e210946a4acd2d5274e6223ac162ab9e972272b956d1a63bd5193c4cda0c8423f372bea8c6d6626f6f46d1649cb68f6f5638adadcbb2e266af445,
  0x95bd0350c5766ef58fa3649c9e99a3149bba95bb4c44369ea2e6be58d6547cb1d1e62b12225c91f98a327587b7ac0c7ea22ef92d04235571edea8c97a50c46d9,
  0x148f91f56eb29baaab517d3ca324dd6a465d61e4b54e96526e9f2c4a555cf64b110954f5fa3e4b58fd56547559d638c7aaaaabb19553d70e60cc459c65119395,
  0x162b9aaabb314e63e8489ba13554e64e0baae5374a98b319984acc4c5137b18aabf6b275c7d1b9e94756c5b94b330a52e6b3372d238da59894f51e6ecd0a998b,
  0x988b18ca122b27eb8cf193a373d0f5988b51425aac4bd3f6ba4245eddc50aaa5aac6ce1a47e9c69baf4988cf2cd5bae8cf5bd37b3ac6cb251554dd4b5d66214f,
  0x1374e455662b2878d64a8d55394663e4c53993bf43d4f9
           ]) (by decide +kernel))
           (br 143
            (chk 9 5 3 3 5 18 (p512 [
  0x114d2753d7c97a2de22ab3c6823e450df3413f543250b18c855a5525809213dc1ed567dddd4a4fd5726ef9264fd4648cac68eac8cd3e43e53f66aac62a66832d,
  0x6f313e53909d2349955c04fb7a84c91aab2d4f90b562957114667b410ef9dab6294ad2de028193154434c05473f4a69dea3c4556788b7316bd56c7cc0d1b15b0,
  0xd8c9d2aaa2cfd56fd888fb1458ca62fd31490bd6761de315674edf628afd55c45210d78897b199ecdc2745eaccb711a4d85bdec95be9f6ab88a0619b5d23477a,
  0x3c556fd0b32ae9a98a022d44e94d55a368a3f67acd3d45587da3602588559d77346e62172b1316321f301203211f33126319a38c4cfd6728a2c4e32cc9b7d8a2,
  0xa59ae4255624ca6df61ae7b40c993e4de46542172598aaae63278cc42e62217a9d546333b1f62769cd3488bed7278d152e1315cc443a8b149d2a2734d49e8b19,
  0x1f71119e788bd0a35897
            ]) (by decide +kernel))
            (br 144
             (chk 8 3 2 2 4 14 (p512 [
  0x73dc2f466aac8d9569dad6575f13746d3b6bbbe232d11b4fdf69589516ebd24ea2a7a5e99ab5928ef17a5acacfb18f25968c11324aaacb51395ca35ea78a3341,
  0x35193c64a5e8f52d50127aa6bed9b3b11b4fdf60abafcdcb516ab79e8cd2945293b9e99a1e696b592c440ab5e8b11df3baccae122a31b808a523495a5cbd19b5,
  0xbd9392766c24f126e848b512b5ea362c66f09929e24dc212cd4f51b9bac5eb4716a7dada565032d51b588b10f558acb375
             ]) (by decide +kernel))
             (br 140
              (chk 8 3 2 2 4 16 (p512 [
  0xed03a6bf449d4d84af42c462a3497819f7119ecec7b94b3dc8d10a52d7a1ed1ad756c254ab2743a92ab19891a9b7e96a444b91ae58827d6ab926e22b33ae4b41,
  0x529a56e66988bd2b6a3ac6562c5339390349c49a44aab5c25eca4aa8a4de12b112e7dc469616e40cad3314599a5711ba90929f2b968fd13a96c44bd92842a4a3,
  0x620be5ba4e75a8b115a95a628c516a7bc449ba4f095ecb45a9095e8b1598509270f677aad7b094069a2aa9ea8ab55349b35c2ac9ba56b55c92b4dace22515d72,
  0xa6c888a6c9d5652c8d45af42ac8b88a9a84881acb1153536b19b96514b3df362554ba1d342cd274c5726bc444c49711a4ba144aa8f455c96584ac656fd1ae255,
  0x655316bc450911a559ae594a3a6288d2cf75e8b331c2a92a8891ab95887d8833ee62b29574bae44fb5c5c6daaa87d9eeb949d9f47998ab15645ae4bb93e46
              ]) (by decide +kernel))
              (br 141
               (chk 8 4 2 1 4 16 (p512 [
  0x2505323bcc51e4b69f277a34599d613a54accb7959de3e4b73bd4a25647b34eb0b6ef3ecc54dad47d8afdd65649c5ebbdae758a292acd3bd361f2cd52aae232d,
  0x2b0140ca696249cf54ad396693792d1c5bc45562acb711a254b53159b114968278cf43bd9a7b8939ee2dccfa3ad54d19aab7c8b7296ab3ec6b976628f95ba368,
  0x2989e34126ea799d5585998f5f29eada633f7d9c711062b36227a91158895c4501a586f1df4d0bb2d58b1116b017d9370da4adf631462bed4b09508ef3d5751,
  0x3ec7a9f7459bc24163254c4b491aa5962ab2d66f030f90f95fe57373c64a7da060b77cb34f740e734707cd3cef92a8a103c2c94405f2b59b9e33b055a3475c96,
  0x3347cc966eab3c44aa8a5447c96252d5955c948d
               ]) (by decide +kernel))
               (chk 9 5 2 2 6 17 (p512 [
  0x2cf429cef26cf207d3a166cd35c53a6e6e27e54a7c9b295720f2b326f3f16ea51ae35cf21ae7329e6e4fd72b51699b927a08b749e5abd0f652966c755c965711,
  0x59306a5d5466b149396518b276696557d5d3be9657d3b554b758d856b2d212759fa2acfd26d9a1375b91acd5284db350a2775f2ca3bd8bb0cb56a2cc6b96eb56,
  0x9b8a912a93b34b6a6e82ab1d67e8c71625ea5c588ef5eaac564eb5ed55654a89f1525b9653e556272a5d94f91f73b27eda11a4ad964ecd5289f26cb36292735d,
  0xf5f5ecefa0c0d6a38cb72f4b54b85a8f951909a59634ee7a4253bc2bbc3bcfd5e8cb3f1ae35dfa26eba7cccdf61ae5c962c726c2a562a5acc46ace588aac9d09,
  0xf3bcb39654cd569dcdc539de3354db1a774117275a764a1df3b0cd55ecaab26e5e95977901aed844fe6e77d165b2713f599de5dcb126cd72e53b3e66e16e5c9a,
  0xd9b9312627eb345ec9452dde14acd809632f64b2d095b5a964ea1258d3107f24acf0138d9a5ecdc7e866a766e60cce4e65ca5a6e2753652d732527e59899a8b4,
  0xde19e932cd4a534c1254a79e96127b3792ced422d73d09558cb49e93113f4b27f6b9b9651f258c95553d65a4f52d3bc951ea8d52d35572710e29ea926c77962b,
  0x8a33460cb4f5528fd4c4ef2e53d588b1294bd4dd553d45ecc4911c63076b9bcf69a26ea326e80acc4056646cf67614afb4b41d976a58a53bd6120df74712aa69,
  0xb152ca5162329233b0b1aca772b27cc1a7a75a9695aacb0a8e55cb4b09
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
         )
         (br 124
          (br 146
           (chk 9 4 2 2 4 19 (p512 [
  0x793645a545b8b74ee3e2d4c72dd5f4ce4ea35593b3dc2ce0e75a3655a132d28e4996e96a824b556ad0ab4b55a26f038a9272de3f3d50927254938b356c1de2a5,
  0x184e88780a573b27d361471540c8747e864ecb128c75a3658a7c47d46879386d10351af48fa1d6e2229fd045ba862d6771f23e8a92d71c9ca0a5a2f45e9eaaf7,
  0xbd1625bafe8e213374b4f12627a85ab3cef509e22c57e9328256676678bf2b4b16385eafd4e47c3ac064eab16611e953de0284a7d3b1b236588aeced967589f5,
  0x28207ba7f1f3b2b35315eb72e941a6ad433cb7579d6ad969153ac2075952e6e4564e5baac4dd4155aaa578b795afd7a1595a9e2952dc57a0ef71618aa12b120e,
  0xe88b8c6bc0e66504a12d484b8c88a1267c0d271c6f795adc3690a0dab12fb0740d6a4dcb5156a99539d8af24eab4ad2cf109dabd6a78bdc84a76b1568acced53,
  0x8cee3e2571138cf722a47d2b28b1575bbc7f5a893cecaa9ae7ec0c81cad7ebd0439467896b538f87aaac9b282cda973f1425f8f54056a212ab2d55b5333e0623,
  0x9c65a071f4455647d034ac95a757e32c4aa4f0745495afd1f2ae5a4ed2b3dd0725a4daec93b8c95c0d6ab112235cef88abe848eb8188ac45039588ab8d030bb8,
  0x4b0e35a95b3b142849c65dbf60e3f4d74549b8bb2b4b383a2aa122a83ad65644515558a3bdc9696abb4cc4292d8abae4e9f10733d968fa2a49a0615f50e13034,
  0x676fd15a7a8fd2d4369e29d40d0c9dc463e0ad57e1288d6422b8f56676a986d27622eb93881a871f24d11088b05d727998b2d651525a4ec442fe130395aac4dd,
  0x8fa6cf12d45a92b47d37454a1759e241d672715efd1558aa768889bc26be2744a96a4ea4d59a19fa0ad659c73b4549e9128193a45
           ]) (by decide +kernel))
           (br 141
            (chk 9 5 3 3 5 17 (p512 [
  0xba572d3d43d52766ab249e5b53558aa96a9bd349d266a891138d512b66e655534458e27def2d9d9272d59e4442ec99cace388cb45f8ab2d4bfa6a5a87bd56f31,
  0x3b6685fe0ccd54d4b578cd52ab327558bf23ea1abe9bab22b4bfa7aac5fa96ac88d5da8e2fccd59bd47894252cbf558f55dc9c52b8c2d4f7132bf80d156f2d09,
  0x659ee4999e14b0754d1538ccf588a5334bf63d0e764447595eb121e95afccd2b24ed9a4719aac99c58a0227658bd5552659a8a95a2354ac72768a9d658a2254d,
  0xac695a87274f893a7c93176af26d9e50c88a0299286bd24e57b3ea614b071eabb404669763be1e509ee15e3054b07196779c67acdee22bcb331f1e9f1ee83b3c,
  0x7b3448a56bfc1c557a2b2a58c14a97f3717e95c5613452a29395149c93a654a49d7a335272fe862cc59bacaf04799cc74d8b1336a2f516a3accd589ef4314f59,
  0x6df47d95f9ba763ee6629e4f41137588b71f65fd1c39d0493a873b66e0e2a2fc18cb75a97e1f52a2dd9d2fd1a18eab7db36221562fc49bee22cd4e8b89de1f67,
  0x6eab0ab5b85ba2536b52bf3b19f539f627d79a6855c2c9c809475e9275bafe83150afa8629aac4fd1ca0cec2760d2d8e68d166b7668fb54d3b534b896e77d54a,
  0x56276ab156b73ecef9b8c72bf271de5b9433bc9b2df073758848af4cd1479ba4ca99474266e93add7e122bd7893728e7783ed575f50cef2de6ecd9c829ebe53d,
  0xa5a6eab26e9f25449d
            ]) (by decide +kernel))
            (br 147
             (chk 9 5 2 2 5 16 (p512 [
  0xde2b5f0f13ae2a8f9c747a083d66eb2becbb156e332aa28c8b47714ad639b92d51d45759c7151955597f011e30f1617d9c626ea1beceb8a8eb808eb87a96773d,
  0x6e57ec2fb169c2aa72d58c54989c67e99a2ec6690150d2b9d8cda3beceb8ad14718cf2de2a1ea1429f8aa3e80bec7db8c50d147d9d6a2ac2f11d70fa383ed0f2,
  0x9d96e2cea663cb457d5649a8e27d2d75d059a57c930eb5596149af4b75f93b14357d3f53676fb25aa6bbc55afcaf926a393b43b344faee8f9696697eeb518b32,
  0x90fafaac33656b71e25ba7d071c69588d61612156cd5661e425eb3b52cb4bca229f99db487dd7c96d4e827e8e33d5613f4ef17aeba68ef16b55a8efb0ab2bc9f,
  0x93187b2283a02888a9c3c71c450926e7db345ebf70a43cfb24cb70b168d3b87a13531434de76c77a8399670f44455976222ab24d0133dd75338d6a424959c684,
  0xcd19a2dd4798c3d4d28e95c247184ea9b2b42539b2bf498
             ]) (by decide +kernel))
             (br 152
              (chk 7 3 1 1 4 14 (p512 [
  0xeaae762662edfa56a6d9e10a87a2284a5b55294b510a9eb3451e6ef55bc7c5553b40d56679ea838a51fa3bea67313fa0a9c7ea5a9f33c294b555ade224ee1f2b,
  0x873b558f51eb433329b3f59e32ca18ef65a229b3f455aee665bc3c13781d55097e90968ea23f65a1c6fd3bc3bdea7eac47aa94879de334954cce37e90f3bcfd9,
  0x2d45ac1cf71f65a9de9b2dcfd09b98efb1662cd973b2ed3e75826cfd59a
              ]) (by decide +kernel))
              (br 153
               (chk 8 3 2 1 4 16 (p512 [
  0xf66adc27a95d7d5667a8e1962d59f4754c4f956bb968ad1634b52bafaad9a25b59204fb6b8acaeccd5b8aabf4b1a73152a22ad962a2f55dcb44e95678cf6770f,
  0x6d6a5051f1273d28de31509f2eea0ac667d0d5f8aa0e38e22445fb2d096a8afb3368ea989b6787e99f538fa0e3f46ba067eaaccf88cac11171c7dae7ba064551,
  0xab3f4cf4f51113712eb128c9f98293a382a95a9b67a760074ec6098f03afa3e9b23efd558a554c1f5629e8b152a6c9bbf54227c2959a5894650cc18193b8fa
               ]) (by decide +kernel))
               (chk 9 4 2 2 5 16 (p512 [
  0xfa28792b284c0c8a9aea0b8c424b138dde425ef53162a5841b35093d4669fa42a2a8159c3cad94e4c99e1ae35cfe71c445ad1d0f8191577cdc7797ea9d156f2b,
  0x7f2359aa55581d75126ea654e3f2d1ea57cb358c54a38b196a969cab22cf2d4e5eb4328e51e86c7a0640d098f8a9bd61f3d4459e50cfd54cef2867799a9f286c,
  0x2ecbf3bdfa43ca76687e96a8abbd5e29cbb1027dc55ea19b1543c6bd6c4aa2b3d546121bc1be5a88b5c5654b37d5ca89dea78fd4c9d92d5e9ea14f5f1f6818ae,
  0x9b3f4f159a870f9d8d73bd033d48191a969fa455551c72d8488d3bdaf1143c7e8af56496ac49692d8acf5c687840c55e20fd8895d5b16681a9c8ab8e6f3b12a,
  0x343e86212ab26e5eb8d6ea510f3ec7aa74e384a227e871bf5512231526e8abd4234a184a22a5559433f59f3b9ec7c9b96a669fa2ce2aa1871bbc59a87153dd07,
  0xb21f511464d93751e86a999657a127eb3c4262ab79684a8fd669ae40dea6f1fb110d78a8ab2fd0f52d6b50471d1e06b729a96875c56865b9facf25a7aaa28190,
  0x6327d965db1e770f1c6f72760cb559c69d9d667cdcfb8aaa221e67d5467a767dc54aea8ea694d8abd443d3781ade724ed47167a9a9ea38873067715a088ab8cf,
  0x6849bbad9f4718e57c65b1d57412de8625cd732c45966a19432cd9e50cb316645b2d3f372b64399ec3959a895725cad976ab33cb375d4ca985fd0d5139966779,
  0x926a9cedde67c45511de71c1c546dea9a12669de75895334a9bbca9d4426ea22d65b55d56eb2de6e56cbb264a8becadade4c92aa55acb5b3c3d54f65976758cb,
  0x2a76b139a3b26ef19ad0a9a4c9539caf3431362869cdb5629eb3ca393e13f472d45e
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
          (br 70
           (chk 8 5 3 3 4 13 (p512 [
  0x18aacedfb2b8189f9ae71bbc225fb1f5d9533dc5f9ef2d3363618b2b18b0110aa291f7b89b77afc969deb525a9e9827e92b52d2e514fd25a973053d9dc6626b7,
  0x4a7c4654e518955544aa06972733f29625d2a3aa255612a93b34a2c25261452e52efb2ed3efd27a5e98a529197ba4e26efd8f909334669fa12efd3366f1918a7,
  0x6b99aab18a75a27099684aaad1b44d3b0d766a268dc0c6bbdc81a268dc267a931ee52cb9464591766b875a8cbb9dc1c51bde5a1658a3ec62945758c595cb4cd8,
  0x1cc4e94e8b38cbb28c255457d9d693a12164669731928b0996aac759ee9c8bb17651d1c
           ]) (by decide +kernel))
           (br 126
            (chk 9 3 2 2 5 18 (p512 [
  0x75f881d95564ec339032fe8e9dac46959a59d4baaaeb5317e6b8b1586ab4117121f554acb45057e44d034b9532ece34cadc7d915424af589dea591566a7d7b2b,
  0xa2cb46bcc4a298b192ce8acdd7afb998fb4ed090ab4a95366a12bd2de1e4dcbb93a7c899626698a2a4792653d2e64b952b126e63c0cbb8789796903166a9a8f3,
  0xf162a0a8abd594c511362adc8789d956fb3dd7b53968ab0ab585f74744c9692d40a6e55adc5cb3e7f330950af4499e628aabd9689716d1ee5a4fd3a8a90a18a,
  0x21ebb5b858c0c8197a6bbed530cb3c8c54ec3e762c2989311e5624651f2bcf6bd0af58b3c47d5e9d559311618aa4e81aac43e633b2631313b89a1e19e06b7a09,
  0xa2ae4f53227411f689a0c2cd2e55ce454e26bb1094a98a255c70f5ecb48c939194790ea59506106b92be8e5dc642ea8aae53798c3d9ea990315fada9681c650f,
  0xf19a6b9458c8879c6b15163eab5e89344c59a2687ac56567cdc23e9bd4d5f558ef9d8ab5b8bb8999e0f33b65c9c4aa1e4e6269d89cc4e7e264bf38d6e08b89aa,
  0x6653487cc53d3cbed9e5b89cc4c87adc51af52e5f859bec54df628efb9da7e9caf4b755c7c558cd08b4fe8a62c66064ed3147d3989913146fb43c4ee8a58c651,
  0x273472dca0cec52eaa628a3c0d3b679395bc3c669ae19efb9f97e0cd26edf031417dcee1f151626b906176cf7d97f1321e1
            ]) (by decide +kernel))
            (br 158
             (chk 8 4 2 1 4 16 (p512 [
  0x57d91b7b8f746d134056e3eceb2367d9a4b12362c49f4a89fa28a3dddeebd1eeb7968a929ab516ab111e51dee58b3c504cf4ee0689af64a3dc302d742af58b19,
  0x569980adc494b75aa2a404832ad36cf12b28ea9bee2a84909928bb0bb92c253e426760974fbed036293712b4c53b818c58dbbd6e57c96aa4b767c3ca088dad54,
  0x4f9ae979db142e4a59591b5f8ab46e6e54c928b558a76a9cdc92d2c98a4a95d04aa9379588acdd334ece6295c6e9819132fcb57b92d1467b92eaaa6e2adc6a51,
  0x81d044dd2b7da7c8da4c4fd3759cbba993ba38a3a56fb2ed13848a338dee59cf751d2ba0cb4be8b5b0841a092b40cb3252068d89ba7e95a8e1cd2efb4f8d70b3,
  0x8fa56fb1ae41cdc
             ]) (by decide +kernel))
             (chk 9 4 2 2 5 19 (p512 [
  0xfe8acd81858957375545e8a5968bd51d7e15396cac9f4b92d87bbe124cc8cc4c8cac6a3c944d99a5c8a59c852a5dc72d12d89ad42d4a9cb6029c93e3cc6deeb7,
  0x6af74544ac575abae4ecf2367190f2ba5e97f311479bd145a852cdcfae940474a2a54d3b16ae9a685596aa544c8a9aeef5ea032510257e1e26e56294b543e2a4,
  0x9fd2ca5d151b7d8899ec692c49f7b9332aaa2ae51313ef7227075e84ed4d819477b962b59288ca6ef70f64f8a5ae5f72d549361d2909622aebefb4062a11346d,
  0x962ab24c49a0cf720e9fa3a723dcfb35c778d77d8b57b92b4ba7c5a97687a563bc719726bbed3f3b1552e49521f3b58aae5a2773f3053341d473de4b1928a2c4,
  0x8ef2ec6b97671a374709d255f628efb41a7c41cd713f0f7d9762ee2687968d751d0f92b147b8f72fc43dd67197e879d8598eb4cd6a41c1cf74f91b55c9c7b8a0,
  0x94b55171a2ee973b127472cea3aae832d1d62a70351d1f5585da4c95a06ab28ebf9d95f2c709878b7c3c4b50f38cbba3c1cf74fc944f84fd1d092aaa2abf3b7d,
  0xf156b3a6e4de36930d724cbb25615df6ab3dc7da629fa6e49d1ea6584425d68d9c64c5595c4a3d8df69521e8728c20df6839474b23683bdd3e43cf713e959761,
  0x11f03b3ae06b1176a30a398a6ebf26e8da569
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed : ClosedState 218 (rootR, rootB) :=
  (br 142
   (br 145
    (br 81
     (chk 9 4 2 2 5 21 (p512 [
  0xbcfd5baac669de73b1c2adfab90e741d7a41d9e58a764a2f49abc462b1c2f4b55b98eab2c433de2819d232d56a50b732cbd52a6a62a646798e2d56278a76630b,
  0xd2759cf1947d7e31c1bd1a40ac4cf658bd14a58ba4cf414a1a72fd39e0e3c4a1a2c5ca32912747eb3c4fea663c1426b79ae8e7b7915b894353cd299899052fc3,
  0x758eba1c942f5d71f849d27885fc66064d4e98a8b746626484a908b8c9530344e0ee716e3b835bc4e75c9551ac9a96b190891325ea956e63d0dde2f4b739c51d,
  0x4b521828b344c8888d2d4914e972bd1523e60689a94f604b22e6e63be4bd1ad3e227453d519414e91d3212a690ad59e27cbd1eb212e5770716e92a323aca7a6e,
  0x6f13cc50dfb254f4a995d78a6e4b58f5925e9fc660a3accb4fc234a53e922c76785a9ea17aa731cd746bcc5398ecf3c53b132064b96a4dd7a32d1f22d4a4ed27,
  0x72ae4a2dc31e3ea7aad7e53d7b2f67594f11778f922ccf14e9d425970311f2ed6e588b51e4c717263a5c63a3431d1a5c94b4bbf45abd422dea7ecdc92bc5e628,
  0x91769d854d4463a6f5935e4a2adea909334bd378cc14359ae59863b5d06424a7aa67aa042c4f6c717a4ca754e0d72d6327aa3ef35c9050ee63a0a2d6774f14ad,
  0x54bae4a49cb723eab25c8d23e4b5de3bd1a93be54b113d45b9392c4bf2c699b2cbba8e6b94e9aa4ea1badf267c5492a3e47e3224b434d5f28886baa3194dde70,
  0x2f48d3298a77962f316e2666b9df1918b3123277cf45a94e9b9df1f799315153d0ef5ac7cd77c89f35c89232
     ]) (by decide +kernel))
     (br 76
      sub_0
      sub_1
     )
    )
    (br 137
     (br 103
      (chk 9 4 3 2 4 16 (p512 [
  0x6c3ce74d828bac1f5e6819ec299d2cb2220f2757e8b11d5ea0ea9abf4a7294cb31cc146a6d2e26ceb2343a54ae70feb514346bd43b8e93f4713e8f257a5d269d,
  0x88837e92b4d4918c8b53ace7578ff4d47a9ce9911273933112947e9d265a354e2948186353a0e7b106739fc5a9ce6f1ea7ea35462343a8f53f5060defd294e94,
  0x7a94ac725b295183a9621d5157fab43d4eb3ce5aa512d7aa022e4753fdfa8d4d83fd4ac12bc4dd2d798c74dd463fd2d4a5433f5374b32e0a971d2419ce5a8b58,
  0x7a87f9ac35a0c4fd29b3a627b799013d45a9e681ca5d63d44b66e9fbcc949ecff40e564fc8c93f79a4e7625a8c88252ae4eb3a422f2d7aca5961072d4fc3f51a,
  0x60a2d4eb4a5051454d55a5abfe32414fd3d4e91765e8cb176a92f63265469034d5512228da2a4dd66657391b26c8d936304a5468fb053f460c658e931ce5296a,
  0xf9488d26475a0c659fc26c992265a9f8ad41b1c2be0a7aca66e5aa8c539ea949d63ccf59687d3ad29455073fc5bbd66e1373746ce95647a97b290e98d9964da9,
  0xf45298ee70eb1914b054182457263bd45d922fd2945c98e31dfb1916252c1463b9d1a9b14a7395a8c83ec153526ca53d51a207051453d51a529332d14a4c8aea,
  0xff0fef54154a35ad412d46d524caecfe122772d47f8b9549ed4e63891256a716aeb2ec749ce9941a3431c31568ea3d479828313cc416028d972a57392d1fead1,
  0x194790e74156675996a51663d8671fcb741854acc7b73a64418e7455320f3194557a7a873a0d4a10b41a9452af60a911525b8
      ]) (by decide +kernel))
      sub_2
     )
     (br 133
      sub_3
      sub_4
     )
    )
   )
   (br 145
    (br 85
     (br 127
      sub_5
      sub_6
     )
     (br 130
      sub_7
      sub_8
     )
    )
    (br 130
     (br 137
      sub_9
      sub_10
     )
     (br 133
      sub_11
      sub_12
     )
    )
   )
  )

end OMA.W315R1H1R1H2R1H1R1H3R1H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 :=
  OMA.W315R1H1R1H2R1H1R1H3R1H2.closed_to_goal
    OMA.W315R1H1R1H2R1H1R1H3R1H2.init_r_bits
    OMA.W315R1H1R1H2R1H1R1H3R1H2.init_b_bits
    OMA.W315R1H1R1H2R1H1R1H3R1H2.main_closed
