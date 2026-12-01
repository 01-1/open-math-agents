import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H3.R1.H3`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315R1H1R1H2R1H1R1H3R1H3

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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = 111 ∨ x.val = 124 ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < 111) ∨ x.val = 134 ∨ x.val = 104)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro r hr108 hr111 hmid hb134 hb104 hr124 h3 h15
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | h111 | h124 | h217
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at h111; subst h111; exact hr111
    · dsimp only at h124; subst h124; exact hr124
    · dsimp only at h217; subst h217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | h134 | h104
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at h134; subst h134; exact hb134
    · dsimp only at h104; subst h104; exact hb104

private def rootR : Nat := 0x2000000000000000000000010009000000000000000000000000000
private def rootB : Nat := 0x4000006100000000000000000000000000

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

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 108 ∨ x.val = 111 ∨ x.val = 124 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → (108 < x.val ∧ x.val < 111) ∨ x.val = 134 ∨ x.val = 104 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem sub_0 : ClosedState 218 (0x2000000000000000004002010009000000040000000000000000000, 0x2004000006100000000000000000000000000) :=
  (br 125
   (chk 8 3 2 2 5 14 (p512 [
  0x64198123c5f92a5acd52ba684fb5c84a8cbfa3863d2cbd38d4a9c8c7304b0d1d4da0c9c51956939525285fc24a55e89b4045d255275a9634ac50a22b52955f45,
  0x8f7598882b1cbd528304ab5697ad726c44a96832d153a58a3ab5ae31d3135d4a35d5f391ae4c4d7296a6ab60e324bd0f6c714aa3a396797ccc508d5498c72fd4,
  0x14762c5591f51c8f8287919ea15697a6d1825599e35d7a831aeaf2ca4eca6cbd07b491f41c8f153b6abb4b2
   ]) (by decide +kernel))
   (chk 9 5 3 3 5 19 (p512 [
  0x52d2d4fdc88c3a1afd12167baa0f4b4e44fcb4a6aeaab2962fe361dc9f23e5aeb0da559d641a6c4059263a8c64abc38e0e38d1f35dd618263aad2257c9d5b41,
  0x395e2ac55a84812bcc14a841b0e02414c7534a694d419fa37a55817189150c813045798124498923ab3060ea1a8482a9b011af295f90520ac331cc916a829fa6,
  0x55b5c244bd425ae9357898982711f4af06baf43b22e630728a84bbc5a9ab0117a51e22408b5809827ecb449d479aa8705418ab26cc33f54395afc2b8c976a0a8,
  0x9b60a29b3151493ddd0513b6b96aa3a8a1ef314d94b49c5ea22253065a51e0a9324e30e5a828a2b0d2712a52a383880c5c9398655b8c9b1073bd424252d8fa8c,
  0x6b580836b8c5595a1b542408389b56215e222d602792ea1c4b1159a3d94f76b8b580a3c2866258bf65a40489286253434bd478496330e4e96961605c61569180,
  0x4c197b8c41d428095960ab65a23cc350c6192ab182ad4a1b022dc5a52761bf4c1a86ed1faab2f4da2b4950ee61ad27588b1ddee2b15eea15dde4c52724ead18,
  0xc76b87d4c55a30cf307273019689b30284d2c93aacaf304b782a84998a15794a304b74d8c11d6ef26307568c912a50946eb23c80942af182a505958a6244a024,
  0x3980cb46798e609261d64dc0447b04499deb113657c1c41e6260a032d3f592ad25e23d5a769fa26c57a8e0e262d532447b04588c92c58e5b92b61982d715e3f4,
  0x9bc54cdaab0c32f6e64ed56af26aa397a8371c146b9fa304b1134794a91138d12294711af91136c182826cc4c12948f91144936e3061a6d2b38b5d5638d4d1af,
  0xed1f4fd4044a8d75e9daef139618fa2ea83d2d620da83d2c834f8793243ea953650d6e202399067d0e2bd2dd5e1865ea0ca998e9b558849dd53276849865b
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem sub_1 : ClosedState 218 (0x2000000000000000004000010009000000040000000000000000000, 0x20006000006100000000000000000000000000) :=
  (br 128
   (br 141
    (chk 8 3 2 2 5 14 (p512 [
  0x54fc9553aac37992125561cd8610259aaca599317778e32acf530d5232547116548b58192cfb4d8c0a45410e69fbbc779f69b498b09375f51cc0a9a574756ebf,
  0x9c57a858b9badc59a9e77a962548eac27aacc6a29e87414f72584dab4353bc2b282a6d8e5bd4c63ace3e1458ea82afacca11ee8eab64e49df6182f754ca196f0,
  0x272961e4969b5a905294a96489b0e24dacca950b0c7192a5b4915999256861a6d4a2453e3ed4ec1050ebe6345daa64a5a1aab347c306bec3a6ca71ea53a860a4,
  0x9f0a59395232c1456a8456b5e3d849d2d05579053ed4e4ab24599c62cce32bcf20d5598b33d8cb
    ]) (by decide +kernel))
    (chk 9 4 3 2 4 18 (p512 [
  0xe758ab35479c7cae20a79bac39e06759633ce4eab0e79fa3e82a6e9b8e84dbcceb5789bc7d1d15bafa6eb526ea11d671c1453b9c8e8815394218d5a6baae66b7,
  0xb3619054b5831f52856c0ce307bd2e0654e3e73aac5157d819d6933cc188e3639827ba94819038fa0ec38ea6c55a0a3ce3e40e2249c2fd1640cd755c5c9b416b,
  0x38d2659cee0e19331206759e655982b5888c9414ad4ecc773840ebf072233316652d3581a671f1e743619333dc61982b50a361887499cf0731a3ed8e59883bd4,
  0x186f3192938e8eb1e67dabcc729d5a10aad11253c14fb4f905294135ea52c7d110f55f912598f71d55aa412e62ba9f63252d97a8e4ce766556d4c483565e61c6,
  0x4a6941b7bac1fd865a905608eb30d9229d4aab1d73b8f8ab3acd72b42cd31a5b1c82b044f64e2ce8ac38ed0c9a942266c329aa0c7c9327717828c93ac64a0ac3,
  0xe2969e9d671a762b335a9c9c939de4c5c679cfc38d149fa3f030e2619c61c66a6bcce3aab18e459921ae06ad9c62167624e9c9fc6a8ca71272ef558c33cce732,
  0xda06224652556a4e42454179aa69dc9d038ba0a3ed3f414e71ce399ee6196a631fc73ce4759ce3f966798f350586a9c9c7d9e696aa6a598eef1063dd4e6ba963,
  0x5ea09e69b9333ad867390330c71a06c93ee222fa52b9c2bd5ac98e95b3ec61bcc6097f3b0c39894b111d65795f5e6da52eb31d5a8a53cce72ccc382cd461a667,
  0x29582b50fb6aa0e8ba847d9aabf14e758875693b578b309f5994e43bad821aa52acce3638c91ac41bad7e38c59d6699d2c38cf3c190e82bad8614ae73cdf7272,
  0x38d2d3ac56bec539d627cf5
    ]) (by decide +kernel))
   )
   (br 125
    (chk 9 3 2 2 5 21 (p512 [
  0x73d55231e4e26af535c83a6cafa0f271079d90793b24b533e0a2670746c9495348e6e999cec733e0648c33cab7a9ae9b3bc83c9d8211e54db55b2470349e3f39,
  0x4ec114e509661b483b3b1c60d5643856aaca3a4cdabf0ee9e97e24512bd08e38abe121c73f29a49e3da112671b5c539666ba960f27126739316794a7a98e324c,
  0x94cd1b778c732438af4af10e4a97f0717f1b548bd25e8daeb316068745165799633cca7368a75787999257d863e284b12b4a3ac64153d559ae20cab1ac954bd,
  0x2f4f5579051bcab27cc92f54a31c64ab4932f5aea9122ba96a79992304b5418b557897cc53d28e79bd4a520683ad6be51ca720caf1064d93e79a7b2d1224495f,
  0xf6316384d1e361925ecbd652fea3afc8d969ba8a10bd84ac4da305070591905a0d0c5a4bf7aa8223eeb4ecf52369f8185e992eb1f6225ec8917ef5838bf324ad,
  0x53f2d1799e92f4497f0988bbc52cae2ad911569f6098e5e8b13366ba52bf1264fb04bd97855cdcafb24bf992ad35e064c49e92ac131cbd4190914d849d6c919,
  0x427f0917a95a425ae52daa711ce46d09b2a6c47dea6bccd8f350ab50922324bf58982162c14f8c949898a4448a24b15e94a2fc304bf14ebd75cfc5290631de63,
  0xa46d090a156b2484ac59e4fd2f51ca3abe5594f1b13f82a132317581c7d7e324cf17e71888a109b9894b03023115a85863684a62f5212b3a964255a35d09595,
  0x5e529a9937a3a964bd07bd9672a72f41ce64eeca2fd121ce9793d55c24a535e0610e9bcecd778879cfd4120b371e6a51c67ad1e364c4af46e675f2628d92f84a,
  0x2fccf1655068f2d192be8ab39ef61e7474f54d39acb09081438e6738e7848ad3263e97c0c326069697eb50cfb19095d4a53ae8e79c6c9892a38c44
    ]) (by decide +kernel))
    (br 141
     (chk 9 5 3 3 4 17 (p512 [
  0x14a6e44514cab68a6f25648f5e5a138ac482bc478a2469ce2c12462a60e564f78bcc63a57c61c14b52a6c189351d22f5212ef0ab2ddea77865224b35ac7536bf,
  0x7aa44af8b9432a50794d8d5a41c5b9e28392c778d43c5c683a0b270a24aaf471c7d922772724f09414a1952599d661917586a65864ef528a1ac1e8e0652f5664,
  0xf53bc77bdcc953a84224713c891cc44d515ea1360a5156d41e5213177a25291c57a2fb2341c37c0c38d29355eb1739cc69ea57a4c4c6064996e29b3b2dd23848,
  0x1fcc10c31e57b59c1cab39cef4d93f23d4f2cd290ad3255307818f324460c8c608c97790383ab47992305848b32a6415376396a23d824fcc35bbd4ef8f863982,
  0x55bc0cde1dc244963bbd46641482cdd5f559de244b108e39b241226d8295ef511d64bbc77c1e1273a6c1e457a4e3c92307598c13ccc918307778c32bcef41d1e,
  0x93dc64bc47aa0683ad6467388fb2705254ef55a9c4399eaca960b74ddc64b1dccf828b31eab74ee0630c56b2461966b520e7b8e3a08b14896f050b3618a5a6ef,
  0xd50781860e0c77a3eab39e12ad0473d64e71860a04b126a77abd6a789ce49ca964830cde5aacd9e2f4af193093d5569516a1aa4e16eb57a9e28f9de31c4aa0ac,
  0xb73c8c3244a920ae3355e2778d5305092c43ca0a93a5af55592741d053bc60bd438e4e7a9de895aacc649822d5ea1e28771864bbce3588cf3c4c939e0e1665ab,
  0x2bc3bac30520a5abc4a190e93b24588a9829271358290f5f6195f57a3c2a60e579c6a08c754d2741c
     ]) (by decide +kernel))
     (br 77
      (chk 8 4 3 2 5 17 (p512 [
  0x58291f3dc828c97193b6bc0e3a1bc8752cc718667bf60e77ccc25e9891e51912c9719e2599035f85fc0cef76853b24e71ce6483d9e487109028952879bbd6b11,
  0xc6459de569eb910f561992591033cd86678bf2af4271588c31ea5a99283c0e622722dcc36b9c703212828e31f206498e267c1d823dd1f78c7454dae7a8d7a58f,
  0x839cead1c6799ce83819054bc83324bf41c20a47226a6e326f3b2be3f090f67991f2fc97adc569826797e8325eaf19e5fa2612eb0f5828c3738e74497e4dda11,
  0xa3ee36190326ec330451606bf20d264fd3b73851a1ce7a599f0715e678d5719861e66bbd4c9156e32962fe7e35c91157910a2798eaa17a8d7719b46b993070da,
  0x4ec3dde6a1a76d729cbf3d460a832d52c2d5057a9ae5f8798ab2dd2256bd44dcc3a99e6d7368f341c0c354fda08c17197b15b9b
      ]) (by decide +kernel))
      (br 117
       (chk 9 3 2 2 4 18 (p512 [
  0x630cab38cd739e3a0e30952c8e9225e5454c5c66badc82aa4989aea19c6a593135e13359189ac8d4330c38b23098f9034b6225e5de564559c664c446d47e4ebf,
  0x82e3182d78186496eab39e1249d034259ead26e9f8c11827f2de868b879a0ac3549179388ba121fcb7828af76b25ae12a51a5ed510ec11930977a84718ae6b90,
  0xde06f64b8d1e8926ea1a666b90539ce23f9094158944484d0d35919093d63e20d521eb05938a34f4f177a9c548b496e52d5238e4ef16484ac9d8226ac127a326,
  0xd9260a5464a3c6498323888ab84bbc4c5865152d1f497a0a98c8ca0a0b0320684d0c88a5f2710541aa5c64bca317ab312264a545e9923252a2f5663256b11425,
  0x9f4578b36092238de235cb3558829e247b8c82b5cf220abd30c5eacd06739c4324f1968c919331a287d2558230478982951928f5a8a5d1d3d938b53c45a93147,
  0xc5996ed7123719ea28ee31827f4466a1e2e314655b5d314451f938e34455295192599ce35c3c5c66b8f538ec298c5d11938c11aa82922e33d4fe38c812ccf554,
  0xd6c130e0a5aac
       ]) (by decide +kernel))
       (br 129
        (chk 8 4 2 2 4 15 (p512 [
  0xaa8c94a624e56f27e2e6048f50c50cfe1283a2e9630498b24bf1525fc1c9ea865f94154c5c599532320e8b916a19d8c9284829067123a8fbf42ce3e45adcf6d7,
  0x60a17e6d41e6e4d56a3d6824149d97d5f2be829594753d416867ea447aa1c9cd045e98264a955645d5321ca1a7e60e2d16e30711866497aa922e61a7afd1929,
  0x419dd0c5f88eabea2afc875583bc7cf628aab53adc30c9521d425f94b8e939828bf41562a917e6494a6187a986bf1aa61a8553070de5f9092be5fac2b12444ae,
  0xc32fcd893ea794f7992956c245f57f1d18e60b371f17e79a0a2fccf4596a304a09825ac7c952ccb2a9ebf558bf22f372cd
        ]) (by decide +kernel))
        (chk 9 5 2 2 4 18 (p512 [
  0x93274b51227c3cb25aa3c44918d4b1155b8c48d422dc78de49dc751f71848dae38cf6c317b3f6473b52e0e2a4f34c51f1ac6497a2a631adca94494eab3c62333,
  0x27414f728a93ced434f62f1d10612cf74f4a59c95358e5a504a1cb60a93864ced052dd230874384961187097e8f70eb3f294fd51c7ca2a5a578b347d2a1e68e9,
  0x9d8f14f4bc966c33d64e16f2d49d396b8649028920d4b170d57b8795d546598a3564794dd7e1b5755886aa46f784cc45f90930e46fd2b2a29e6778c13264e4e5,
  0xb02788ef5fa7f2317e4e4f154c5c445097b8f726a6f20e8ba0e0a11782b0de24b5935b4586a9ea79cdc589e72d1ea22dee35c5bbce1277c8ca2aba4e6862cdea,
  0x95e8589f5353d4a963c1459893519275b55f4d4e611d8ba0a934252318c39a1cd6bf20a06b56b5c9128d927e94af120e4147d3054a7a9431ae2eb59d90516264,
  0x5ce4a342425acf4152384bce76f521248ca72a4a9c9e0e1666bc15e63d65e2f62235c53d7d1f09393952529ab070b14c55a4bd131d152162a0871378cafd324a,
  0x3715ac77997b09187076bc8c8299e23a6a99f0593a3e8b9410f645d05a5a84504b18ba1252aae5a30d175a89692d77947073cc558ab77b1254c5e4629482aac5,
  0xa5afcc31396198ea9598bd41c5e98e4fd4ea517e7991f28556af7794b2acbf4ed4317a2ae869a98ef315b5669647d594c55b1de5bcb5562ad4328e771727ea19,
  0x6b6bda829dcfc4e53d55c5e3e22e57a234b4ec9ba5a63a2215e93d2d434a62e4b63eab127649565b8af2de2ea123e4096235ad5def3152143474751629482af4,
  0x5e9625099257c56d2d43558fd0dec72f65e2f4c08ee1c57b612c62aeb6a39ab63ab4ceac2a1cf62e4bc771e27d2b63a25ab31dc4a
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_2 : ClosedState 218 (0x2000000000000000024000010009000000000000000000000000000, 0x4000006100080040000000000000000000) :=
  (br 95
   (chk 9 4 2 1 4 19 (p512 [
  0xd1aaa9a52b585854a3a449d451ced58986957ea6c7d9c632d1d20cbb38cabbae463ece12eceb405ce04a9f735569aa5ec24e72aa2b8d65e9ce76c747dc9d56a7,
  0x18618773a9c28f474bb588598b341a8658a557ab515f3b4d754d567383eb9d6a0d583aa7470ce424676a9ae739da81eac8396a6aca543618c3187073dc839aee,
  0x7eac4aa9176b9f6ab39893aac47916fb35caca8e90b8e861fa3e8e2911170e291569415548f54d1c47bb652bd14241ca9284659523852b4d1c285a8654cb51d6,
  0x5895a64921384692c55e504a0b54c9488891f491548a90ad4a92224562e315e48a7ed51671bd5857b5cef2b449cfd4a922779bc48cc34a95b091867d8ad2464e,
  0xc71c8d35213434a8a140d9276854a84a28e145c48ac4e6549c695619611c323324918d645dae42517659cc26a8b58c9148d5b2919222f5f42ce701a474355bf4,
  0x5cd4c92869a992d70fb84a168ea2f235684b55293c5d0b76aac508a1a168b23cfa24e732aca950d614a8912bc45ab29392253602a16ab0c4888f2468e2466a38,
  0x8527508af56b5445a52b09c6a98e1738e149c4798ce78b8e340e16286859fc8f76ac425a9523d4244a12488da244a11cc49cbb3dce66f15b55caacee12809278,
  0x35c45a2e6ba161c71739d0937ab48ba163d87b4899207b45b
   ]) (by decide +kernel))
   (br 123
    (chk 7 4 2 1 4 16 (p512 [
  0x67094a2cce38e86095ee35e88eacc59abd9e51d232a527838b32ad0b50536b526a45ccf4dd415a867cdd4115f1732b0b558ed4dd1b276b516a7e9daab969e2cb,
  0x13726c41e6e76b3c95294fd354779c635cb338e4638c8ba1653de5672ccd7a08d738e5a38c8b9c723505822cd9eab3c460a2e52b9c559c
    ]) (by decide +kernel))
    (br 151
     (chk 8 3 2 2 3 17 (p512 [
  0x6b24fb2132385885b24e37eabc4fc44aedc69b99e5788ab8d3740d4e42ca295f719aa9f1eccf1e65da2290a9cb322285abdf612ae31c2a71c6af1f6b35a9cebd,
  0xd54e4850b0cb8aa167d4449ba5278c753613e77c5485b846f13e44c7471bd55ab51d6799f633cf542494bed1d445361aaabc266a1ab11548e73acf11e2a98b85,
  0x6abecc9192ad3c59ea715f6598232cf39186795d5f445f68eacc304ad53966409f6e702ec7d509c67ad353e8e9960e1a694b5f5d44fc756640c81c754d29a8eb,
  0x6b9964d9e66789f4748ea94fd13e67ab59220685a2ecb0c939a46bb33cf5508a125281a16ad7dac4509965d9920b6bb48c9ea22fb32c6091da6c0d3e22ab1798,
  0x26c4f9aea13ec719e28b8e3659aa6798213e67cdcd5196f14dab41c6a1d1dde51ce391852ab5f6454fd0ad295def18b8fb26daebb12a
     ]) (by decide +kernel))
     (br 88
      (br 90
       (chk 7 2 1 1 4 13 (p512 [
  0xb49cf54dc83c847db865aa11ea535965e9c63d556a70ab4a8c132c31b0c659c261d34fa23683a8acb968a69f5037aa6c38cef47883b2d3645c81a0f4b48deb1d,
  0xcb385073ecef2a49f15285917718fe8389a9352cb2ce3579c29515654a0645dc625b21083594a85dbbd3ef513e51d5915ecb3c45dbbc38576fba690
       ]) (by decide +kernel))
       (chk 9 5 3 3 6 20 (p512 [
  0xb20ee75e8f132c9bb3d2320ee71e2f326e329ce78c5c285ea70c6c5d9167eb8c84a2e35d9291aad5a45d4711ed72d230ddb453ec48d563c9fae31f671ab6172d,
  0x773b5684da945995a4db849dc9df6e726e305f626d9627c9bb3c4aaec528cf3ea84ab7a89cc1c5d9eb272a543768bb1e2a29698bb2ce37e91746c9ba36459c6f,
  0x56156d732cc93d55e1af2326ecb324566463b5436b8a56193d7add435cef3d4c95d8f56199f6314a619eb1b09e9de8da94aa389eaaf50c5c9dab2c39c2608819,
  0x8ce93aac41df667ca47d992e356c2c70a9aaba764792a1e5864f99e27cbb23aa53f465ab59238cf51ae7e97a619c67aa54719e27aacc46dea7eb2c919e264ab5,
  0x651d1b41d76678bb59ab5f62b4c33249ba769195694987093f5e632cc32528dcd464d0c41d86fd81a842adda8a94a0ca55af5f617a9520f8351d59918fb2847d,
  0x9136c921281aacf567ab45d8b33b586678ed32cad3f66e1facb2ed9228e53c5476c1c9abd636779ab0cc0ff296595a186fd2b5c27797707919273847d294c915,
  0x8e91bc53e3bc9b3d527071554523ee6a91c24fd2462af35b4c0d5650ce320671cec1cd5784a4e6baac71957236491530eb6aac45956939ae35d0ac9799592ab0,
  0x957eaac4591e778654a877c550940ce391af48e9daf526e3e8c10fa4d59e53577697a8a9845389e4652548aa0e9d9c3555ebec789762c29da46791c645a46bd2,
  0x3b51b0a97690738d4ac333c4f68e5d8fd3be467999e95095baa068a90740e9a9d91d52883a063ab2c799c5fa71b246b8329924dbbd034a8bb38c77a12
       ]) (by decide +kernel))
      )
      (br 144
       (chk 9 4 3 2 4 17 (p512 [
  0xd976ad079a9ccf9ba36b37d864bccc36b9aa13ed726e9fbecb5216c37193749c7090b4b4e6a190b84b5c385f671a9c38cd72b906b32161c4e142df671ab556bd,
  0x367da7d9e13b6b9eaa9c550324f0b2a649c93a561679a3629e06a514ae12b6b6a16285ad3553d6485d9e49552c2556ad236568399173750d1b0caa91e6678eb8,
  0xaf5a8c91de659566acb54a30cd77696741d4d0d7a99deeda0c2c8d9927199640c81b04cb9d8c93561628e6babd2729de65d8af0a15d8954d8b53ed667516a51e,
  0x9e639ea73d55a94b6a0288a5a5656d4f5ea2233d4b4f56a8ef768b53b46ba23971ab55818fb13c8dd0d4aa90a12ad6741e5a4b49b12ae112d5b4f2c090755eaa,
  0x8cb304c35a879d1d3b2827d91141d6a3bdaa9b213433865a454c932cc31ea93b548a94296d167a35cef18d3b768ef3cd1b40481986a9a4e73a36ed2063be22a0,
  0xc969da8a89ebd58240ca0a7a96bd47aa02d51770950aac6193e30ca19c27d9de95224a10c63ccab779c2af1867d9c227cc33ea6e9a4ecc33d5433865ab518665,
  0x6a9ea952b23bddaa11ce1ea3d60f5f3c4789cf431ab2750acc3c53d4b5421de5da4ea17aabc33cc939d82448d539cf31dacf50a9
       ]) (by decide +kernel))
       (br 158
        (chk 9 5 3 3 5 17 (p512 [
  0x9907378a938d434fc8c2468e8aa22f3286cf7d8a2c1d437389518652b8c56b5c779ae35ec3154748ec0c60bec969531112270a86938888d6fb4489156c2556bd,
  0xc939e4e779153f6863553750c5c558ab6591545d82e11f683a468ea2f293ca9445d766b84a94abb29dc6424af79a0e4dcc960cd538c59a8671d1c429527095e5,
  0x71aae2e32cbb38c91bec88a2a9b9234550338d0918b3ecd76498d3e73cecacac2a99de3bcd74d4c388911586123be3a3ecc173aac80a22405614551161bcc488,
  0xb862a584e130cb09c2ab849354ed2340de62a432d5632937153b6221367ec5507385ce454ad0de8b1665db9c658f532d1e9b9c26aa845d93e45b8c548af35d76,
  0x133cc140cc665ab6123d46b0c354992951ea488f561c914ab54888daaf23aad1fa93ac22a5272ed4288b5e2eab1f664a8e18ce132cc9919861f663202b0aac50,
  0xb4d9aa479c635d011ae57a12fb1aee322e38450992739bb044a9aacf1e250b2d3ead24660992325aa176d73555a206ad48cc93b63a324c18887ea84c10e2608e,
  0x75927383ebd467a547927c6498259c5d42ed0f65d8af6490711513e3db04f2b3509454545d98288a7d4e3ecef38c969942ecf6648c38ba229554b54228e733cc,
  0x10a54a7c618a93066e50d271168a1f4cf94a84619769a95227c5132445d864aaa50afd09f6b865aeca74
        ]) (by decide +kernel))
        (br 74
         (chk 9 4 2 2 4 19 (p512 [
  0xb559154445a9f655a23271e74371af44f89f969c242d03559e222ef12ad7610b32d57416197a2cdce22e799c261a84e70ea799c25495a5e90955894a2d0e96fd,
  0x8e99b848a8e270d0cb492d84a0f2713f0b7d9471065dbbc52dde859c2fb5a8f32ed5523d4329cb2d2c56e2e8a863386cea58f38495385b5ca0a2270915446cef,
  0xd7302a0bd430d9252b2d563acf1127559ce67aec41de267b2d5a35ccb1ae67996ab39ca09073d5529aa8566ed13e8594e22c9f6b91b838b3738f348c88d2c426,
  0xb3808af60955709d4348b58da7c5db544891b9a992ab67ab4938f567a223261625aa13c62e45d11919ce1c4a933cc939ccb618a522e28296c2d1545cc3aca96,
  0x236738737089f48c53b9d4a38c78a0e85a6cac9ce79a9d926a873bc4fb42d761ae84a2c85534809e2425019aa46bb5583793e78b24b501f48c6f4896a78aad96,
  0x4d457dd9c206223860e46d5b8bd2c9aa22aba68a1a16813acaca964d9454dd9e889829f1e67a936404cb4469649c6f26ecec30734d9c654b248890280aae5ab5,
  0x87594d481384c35095220535558fb0a1609867d3247aad2ac8c185cb5ab4d1c2ac95963542273592b361326ca444a2c5c8898270becb0b24888cb45e6e3ad925,
  0xb228633caf7da844cd4ad71eacb1eac3b3880bd5522946ab0ccf1aac12cf4318660a6ca1aa5660d53d52750953911eb41141405eb4b0a98ba165dd9d572d22a2,
  0x32cc328a20f45b3ab2d51de2ecc319efb7a8bcb059146c7d9ded53d430541528d57aa86
         ]) (by decide +kernel))
         (chk 8 3 2 2 4 15 (p512 [
  0x95690114af53ec839eaaca232d22eef2b576186a123c9b65865cb51d2b49b3bd56b51c273a065d88f0e2ab1f5ae35c56aacb5778bb1e6d72ca5d9ce94acdf6bd,
  0x39962ccacb2e2e2c2f1919aa39c73a3b175d9e6ad192324649865995e4e6582b72eadc052932e2e2b4ad977176b91d73aac2cd3e4094a4752d22e81bd586648c,
  0xa1405119689b3e8d78eb047a9e27392235582658cb1963fa95077eacc1131d529ea2954239d2345d29445dabb25a3d46bc754a14ac932cc33eabc78a364ccb37,
  0x35c8b9e2889f489404f519622e
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_3 : ClosedState 218 (0x2000000000000000004000010009000000020000000000000000000, 0x20004000006100000040000000000000000000) :=
  (br 90
   (br 142
    (chk 8 3 2 2 4 17 (p512 [
  0xa548cb2ccbf47cef12681cecf33e8ef2cca91b47793c6597e7b0fa778da54a9d13110a51f4de414ef2c4c93868e5690328aa3aa71b618c12ecc34f90330dcf07,
  0xd8b12dcbf384404da384fa598293746d472de96f517ea59ce1d40f8a67d2ccef1b41947b29cc6598fa36cc60278a24a7ababf91b3baa625ec93dccb81946ad0d,
  0x1055bb24c311b47d621eec329e06cb3bc304a7324f24286498293384f339c53a7c97982b719640d66c33e851b24e752c54afccb012668
    ]) (by decide +kernel))
    (br 136
     (chk 7 3 2 2 5 13 (p512 [
  0x3798315488f6647b0f6b194ea90e69a7d0da0f64d98a8a1deaf9828f21683953759e6733e8fb4cc659aa6d2ee61aa4afacd132d1452ace61a4319e6732ae5a95,
  0xef1d54d1a4268d598c04759e23bceaafa623bc9342c9f624399d8c
     ]) (by decide +kernel))
     (br 131
      (chk 7 3 2 2 5 14 (p512 [
  0x91c6859b4859c638d1e7d4cd872d1925f93b46e5ae715e3d4398e3369ab2d5d89dabd821f495206b33d5869f1926594e1ce93146c932c9f989ea5f50b21dc2ad,
  0x99014e52919331859010ea82b8d030ef0b6189b8e3989f67794e57b24a38c91d58683a69f43e8f5828a214d77cc4772bca6d16161df1b3245db550eaf8859dd6,
  0xbf9f7475f4619eabb01a9bcbf3eca99f7474
      ]) (by decide +kernel))
      (chk 9 5 3 3 4 18 (p512 [
  0x1a7c799563acbb368f34fbbcbf5b8cb3bc255976713e64a0221ddeb73b899b04bf32dee54cfb0cb254a9a99f68728cb399664a8277196f728e978e398add5b0b,
  0x7211d625aa6819eb2f8a93112f439ee90c0497c5434bd56ead2a65155377953718b130d7e384bf7d90311b989864ab2c12b316591b5f946ef0ef5fbed0e40c6,
  0x967d8ee4ed47a9899a5e739e64195ec93849a9d665982ab8f89787dced2f43b24e716653996f51e6eb818c9182950a9d1ce753e3651880b24af3d63f590f59da,
  0xea616e65d4d571f26e8f94a5dbec55531516364863f3323f2f80859d4cae97eb39622c5471f1c69bcbc79a3646ed280ccca9a763cd534ee8677bee2b2d14151c,
  0x58f18673976770f6a0acca39cf538d8bb304798e35d8c9a1b0c2847daca82e18f89ca637f5a4414fb8f2da82c847706da39de3bd4c82aa67b97eb70ee9b94632,
  0xa986c126261996324f3a6c6c809e661c7ca58f538e363d4c38f97eb78186724d3b4bc9f186f13ec20e8ebf186e72064fa368097e73ade2a7d1867a9962edf650,
  0x4d341ee8f953acb0ceb7191f7a8755f88d95ec920d393acf76589d9f6a5c6c9c939c7a431f14b4153b8d9d7530a78fa5f3f1f61d6c930cb78fd760235479bdc7,
  0x2708733cd2938542348e158c541cf53b69014c5aa5fcd289186758b13ce06708b13862a51c5d97efb3bd422d31b28250c5479c0dea30cf51867ac5479c0cfb4,
  0x1013cc71bec989ea50c0c1f6ab3557d51c02d64f2548fb40461a03352a54229451405eb1f1593d6
      ]) (by decide +kernel))
     )
    )
   )
   (br 126
    (chk 8 3 2 2 4 16 (p512 [
  0xc126cb9d93b6791f8a8832123c5622c55ecb35e0a1222456235d5e81b2d5641ccf5997311f5494aab6190373a542ae168187540d525891f4dc81956b13c52abf,
  0x1e5a14a814184d58f1f5587728c84884d0d3b4e54752a670519255d045095328cf72aca9c7d4a2ad5b2d6582254b0571847b25050d764a0b4b14b829928383c2,
  0x6bc7d56162e38eccc8a90245553638a57191d6591f1bcb1a66cb2cd86266c190ec91ce9b8c79da8473a0e0f030c5a94b75095e4883c95e99d85414bd92153a5b,
  0x3989ba4d5b15acfa9837cec3790642c15c6739870720a1bcef26e77b24cf799ef2f0c9839e228e6497707455060cf2bc9f83a3ecb38e6e1e24097707a58455c6,
  0xc318ee352ccb4b47b9c64ece342855b2cbb30ca752c249d9964ddc71531e31c6f4dd46
    ]) (by decide +kernel))
    (br 142
     (chk 8 4 2 1 4 15 (p512 [
  0x307bc7e025bc141b4ef8087bc04f560c6d563dcef0d76198e7d2b5e2a527e5598e31cf347cf75154a4ed1b83b9c888a93c489304839df4511b5896960bd4fabf,
  0x631b28e4999e51c1d9278ab48dbd41c6b254838b0cb11e4fb0528a1273b30cf2518369f44e4b2c12ea9994629f1bb485bccd37ac9599ec0489829111ef1f3250,
  0xab65bdcef18642c1c3ec0c6796e8d8b4b04b731e02156b128c63cbc80ab25e6129cc7c195
     ]) (by decide +kernel))
     (br 133
      (chk 9 3 2 2 5 18 (p512 [
  0x7b54c1bb476a366aafd2a51459e76618876acb4ed5298313e4993b37b244ed47b6b0699a4251d539cbec9114b28cdec19217d8c7284c996d047d99270a0d5b07,
  0x378b1f63b8fba394b4bd8e2ad6e6d25a709d6a3a0c649f6afa0ab409abf509764b5521f4c335cd516251b06c90ea35deebf0bf35e5a8776896b8d5315e549f45,
  0x7193f2f7d8d523c8a8d6a5946c93ec9157879b248faec649f6ab10f2928e7db8d0604e18e2fc6beced2ac1e495559f7532b22accb2d12a5d6422ecc3b1e5a326,
  0xae655e2ca998e2c48f31cca8a8cf3dd566d183a595733968c12da8a9e67094b2c4da2a663cb6ef474cd930c7a3a96386a631f161ccf336c7c639e6cf19233e52,
  0x34b4c36bace638d75bc7d5611f532acc7206a39ee63b2c41bbc41a8e51abd7eed2128da721aeb148531ba8ab999961de6b86599dd6961c46960d151941aea1c3,
  0x10e6af2fcfa2a42fdde718ef2fcdb2d14657a9a7d17ef76a8a3d4c7d8aa545d9829d841a1d533dd966b8638b16b86757ced922721833ba0bdc5b8872de834f15,
  0xab41a6660d1b1f64fe5c8fc04db2d0cb5896e2db29619f60a2c4d72ac3ce8efb0db413262aa5084d54bb5898238d1b2bcab4cc718e36597e6d9685895241b8c8,
  0x324b73ecbf304649825f8f72dd0138d5e7d20a7d9b4328e336aa4649c638cfa36a021b47d7d8f760d991ec5d982fb30eb9b2c30982c58
      ]) (by decide +kernel))
      (br 131
       (chk 9 3 2 2 5 17 (p512 [
  0x932c1bd924b54b9b8a18d9ab3b31c284b34cdf665b3c38ccba3a0c15e5964966528e663bc53ead1c2529861933b46dda0b3aa6691267f328b347becafc0d5ae7,
  0xdc789de2867a6f055649c2fb1c6a98ef508c91cce17dd1d2632c930de284ea418834384a99483284bb49bec9893bb6b242c521304c9b6cb59e2befb29699a36c,
  0xed16d624b6bd4a93bcd5968cb2ecc91c2a19eced3e0633263681d7c9696d4b5c699c1442a8a7a90350ca586a5051a3653d7d4b23d920b2c97888f7d9aa295764,
  0x26e9dd044993eef03d9f4853d502479aaa950bb41c72d1f60a40d42789f620a77cb4609667d11bb6a6e768c1324b3378c97dced264f52d1c2d51f65999699bd4,
  0xc2c986448da46ebef54a9de1de7aaa44eccf2c88277b0477a844f8f5549b5ab2d182438c93c52630ca913130d96c98d89897ec9818c9262ef998bb40c3a8de91,
  0x7588f227699b3c589926aa7c9b97ec30679bcbf589827a9b67a0fe48953051626ab24649e482992832769fa7a6abc40eb3b49986bf3ea548d8a0cecc31e261d7,
  0x10536aa42bcfac113d3bce12bcfaa1085548bf4144cdc277a8482aa4fa28eaca76635c27788f549f43ee8e49a167a1b6daf517e1bc4
       ]) (by decide +kernel))
       (br 153
        (chk 9 5 2 2 6 17 (p512 [
  0x54f47da6ead538ed3ec53d2faf96ec12526196e64cfe2a4d475cbcf3196c31ae98ade3f032025747d4b6be47cbdbec36aac3debea76a865bdd03769014f66b11,
  0x89e635d0533ebe0e390c14ad7d863a0b1fa5cbcac96e1dd96294c132c29ccb8289f56aac96a0aa180bdcc19da829f632d377b8ad3b5053ed3750c6badd823acf,
  0xa5ae94d9f895224f110ac12c4a10c94aab65666e7d9f44dd4faca9ab4cb6363cccf50c8912133e9a9e96ee153c70a6a485c638d96c30fab3a7b3b8fc14759c67,
  0x2ddd646d4f9dab44b63e186609f5422bac952cfb1f66d4f5aa4f51b47d4a4ecbb31c7da7698b244ec8760a844fd1f4de424aa7aab2774b2969ea428dcb55b010,
  0x93790946ed0fb304913b4f13eac43ee5a6493b3ee423d47d588fb518fb4ee7aa51623c4c11f4a35291b57cef76a544e6c68f95f1f68dcdccccb5eaa789f3bd53,
  0x7d0af3e95696a8430542648bb7db5450
        ]) (by decide +kernel))
        (br 86
         (chk 9 4 3 2 6 18 (p512 [
  0xfc65a024190aac15f9bcee422865e9f6391b146c718f012cdce0f5bb8e33dcf5afaac63b9c326133f27f1f3cd062ac45a3e84b243c91f4bc86c710ad739d6f03,
  0xb6820fb9b9573b4bd3e4bce30a735dc6a5d0ca927e79a5e21cd715dd4718e36b88751d7c9b94e21eeaafc05922367a9370db313d6a6ab1ea97a7d9625f3b23e1,
  0xc92ec78a9c3b5e29b8c764c7e5e2c4af1eaa795e84c7ceb4bd6e3ad1b2bca9c2484d7c7595f012ddcf1515f243539b86d5dd2f0bbaae86fb4990e0eb36aad2f3,
  0x498f5254c924d9e53cef25b531857d99e51ea69526e6483d5f696d1d0e33d5953ac63642438d1b50d0f3b192a19de59bccaaa5aac9da2bd923ae86cf8f8719aa,
  0x5ada531b10e3794b9b8875395532676564a7324c76794a46d6f1f3dd5633c5d966bd99419592599228f2ac51b1d2f73c243c4c19d9666395e0db3b55943324b3,
  0xe3ed3b324598e67a996cf2de3e276cb7b8f3196cf0c119df63ed93470d2bd8f263592a719233e42c72de360699ddbd291639da5b3d31c6793712ab15654e5b8f,
  0xa8325e384cb2d529214bcf75bc7c648c1324649dd9e518c11aa5284ac913e795389f33d5e598cf638cf194af8dad50ca39ca47a8c91b4d52ce6e2ee52f331e5,
  0x5a32d4131cdabaaac19298b3d3b0daab438aca9d474ad4c4b537909eeb714218efb4397b32d9223cc773836a96870c65998f21254f7558c732463996609b4799,
  0x8750ca3d2d2114e196424c69629d5ec916d9093b7b8f74990ea114a6484a506
         ]) (by decide +kernel))
         (br 118
          (chk 6 3 2 1 4 10 (p512 [
  0x6599deb11ea3d56251ccf50dd6739df1f07895677b2cc38fc441569f20d1f2424ace66e5f8aaaac9ba3e75a62c91ea8303dd86a9cdd568fce42acfe53a7d9703,
  0x1874f3bcf51ea3d6a
          ]) (by decide +kernel))
          (br 82
           (chk 9 5 3 3 4 15 (p512 [
  0x5e6e55a0b3b8187d1f63e87d9b54225543649cf150c93ece741c2479a5ea09f7030a1418c6a84f5424da32cc93ec149caf254e82384c15060a20e1290cb63f3d,
  0x7d908c14a9468325a4a8faf18f8fb39cf12b32d8dc543e86d1f582599291b4cb182f51f675c4464c565e30c5593f5f3cc53942b71828aa233f39c3d60279cbc3,
  0x84cb55620b1f40c54c9ba12a9a03218fcb4819f67d41bd4ae9921827d1b5f62847d87f509063ece7ae9f6061ce50aec8531c79992738d7575533ecef509041f6,
  0x9c2384b264a14fb0508da3f2d1f4da1671b40c619f470c7cde0849b5825dd7447d0936cb5f63847d9863ac9e5043d994813c8c32ee426d5091f4248f91f4de02,
  0x680c7c2ee76759418fa1297b8c719ae5998efb176558d76091f6192147e021eecb3acf318efb509b65a1465495d2a592b125a78accb712d8d894904a18fb0c50,
  0x3ea9d2d284325453e9567b8da0da3ea8b1197b8c7d8da3c4c93ebbca2c043ce3e47df6658f70732ed5365c6c6596
           ]) (by decide +kernel))
           (chk 9 5 3 2 4 16 (p512 [
  0x496996a7a2ac6584ac4da1ae8481c926cb33cda35d091ee5ab10de64aa4850c92c636c31225492d2a57e418f2f5354aa8da4b501204837ab04fa27cbf2c62a95,
  0xc4c984a222ac5d8f5485626a81c902f5565830523e648f54c563091f71196865156418f5378f530e5a9ec147a9aa9ec0d11049abca715f2d6ab04154e12aec2b,
  0x47cc141a845f91b202829b483618c34faa47d9291e54244952af3e92f27d1b51cf322a96a361516346ebe5b9de38e3e79abd62f506fbe882ac4a9324d58f882a,
  0x10123d56415062426746d52485090ca5592c828d6b718681509b50a122a72fc244d6a388627cf24dcfb4f6521024fc243c8bf1c9c31b0a8814a4819c261afcda,
  0xa843ec779095395ec94895f1d679bbd032fc51d7e63982fb509f4618fb3e83c8cb5d389b49685d8fb2ad12e33bcdaa90ab4bc792c8e208da2471829b552508a9,
  0x8a9de9ea0680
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
private theorem sub_4 : ClosedState 218 (0x2000000000000000004000010009000000000000000000000000000, 0x20004000006100000060000000000000000000) :=
  (br 125
   (br 133
    (chk 9 4 3 2 5 20 (p512 [
  0x91aa5aa8463b3e5aab463afd462c28f38ca58bda28e3c79dd5e4b4e3135b38892b58f4d4e496a9b411425fd1556424a32ec5095ac71122f4c756aac5ad153f27,
  0x94c28d55b541709e72d25a84d345f9c6bda3d146b97629561354c75086baece32fd520bd63a3cbf1c693588b396731eeec5a6624e0ebb17ee320d5a31c2aa450,
  0xe35a9610c74396297870e1546ad0a332a543d88f4990951afc4c54ae35ed1c2f64299af64246397a5fa1c848a54250f2fb392d2b33361d6752c96cee0e16a60a,
  0x9c248a9463976d5146ad92283953355c2ad9c856ced0515a60996e12c2a9b5e662ec6bac49528c52946284bf6a9af3b1613555b4d8a93b2b29c84f19533ccb84,
  0xa9a295aa4bd355353b322284daa99aa41d8c586da48aa74b569592b2a518e5f976d503694ad51c6262adb1cd5529c33b08728d8ef3b6ab4528e156d065a1aea0,
  0xc5e8e14495a12b5554c5beab4b4e4969c25852957d360f332121770962d332950e0c94f9825f98f5744fa5b43c9b5dc61af4b59d3b50c5e8e156cce532f07dae,
  0x142496aa64254657d2c7095f39122649c638ca3528873cc9312152d0f1fb386bb1cd52dac3aa73947e0f3b18d4b60e25b07a0a6b230a9c253b438ab6b8874fd0,
  0x4b4638c7a9ac73
    ]) (by decide +kernel))
    (br 161
     (chk 9 4 2 2 5 18 (p512 [
  0x312d46e12e75fd1c4de12244f526e71c2490c169a58e8257427e6e5f9c614aab639b4c798ef19d9099789bc24bf739418d90938cf131f1b109aca028db1e8f27,
  0x5a61ce1ae98f6f84856d2d9da7caec56c6555594e6662ef2d282bd53421263ab539b6933a6d6470a124166a342f5a9ac6364b55d4bd634ec94856a5a878da769,
  0x8dcfd3b48c829214267e386bf550ad2f6139b5fb9c9da5a2b2aee1d6f1d635ddea5252f512db3cde2a1c69bd7439a7628ce1918d538d37759554c65b872464c6,
  0x45457eeec0aba9bbd484d167f2317a2f55d26a389dee61c2bd449059e83ea7b055089fa968d8eb4eede94a7b0956897bad3b12f4dd3b276c131e12ad276b53f8,
  0x5ae3d6beba937708a94d4e1bb893326763d573529010fe54a94f58184385897b6f53bcc56a522fd02d784cbc564bd84a36568adc265e8a9377796920a94a5f09,
  0x5678cb212828afd752d90aac65e42cfa9cdc84a368187ac54535354a6133779870a427ac15034559e40cbb0eb819c2a71d73731cd7075c6d0e9bb3ea73f1ea4d,
  0xcd09b18f5242645923bd7b09405e60e245a9ccb20660996ab3ccb192159d575f15960ce33696faf9678a8af9823136fc9ab75d4b6429f9d89c95590c1424deb1,
  0x242c3903095398eab4cd67089399ae4
     ]) (by decide +kernel))
     (br 147
      (chk 9 5 3 3 5 20 (p512 [
  0x5ae384a4c63a3646ceb20cc74f858c6d612fd26ad4bd821c4e12c42462a84b54549096b982c738cb0d14b0a0a96a131b25b312e69e8b2b0895829c254d057b47,
  0x7ee35d85661280a2b5d2124153b5293b4f91558cb43d60a8ad358e5851b212e358c2c5cf5f282f15f9332cc36a3658d1b5ce5a9f12d8285f9f5418a85fb551b2,
  0x459d8bb31cc117abf284122349075f8aa96ada0b9c29cad2ce132f29a16aa3212a746d5a4151b2d5155891f4548a95f59a0a4253f53b54af8934fa7f1b27b452,
  0xc35af90677874489ae709530703a5295305a0af44195d50a725f8bb31cbf2cebe2fc84ab42ed569bcf66aa28b347c9e97aab2b6a5993372ba96a969fb1c57a7f,
  0xc8aa4270a12f322a79ad296ab482a0ed725a79a0a4dcab38dae84a4c4fe42488a72b47d27a713bd82c928a968c13861241642415078f8c18aa96762b4ef04b13,
  0x1d5a4dd4596a7d8242458d34ad514aea9a3fa8a872baa6a663d94e9f2c64253956aaccc8812962a83cb58f3b1c23253d162909df150d7a5a7f05798c138477a7,
  0x79074ccaf31e9f9575f2669f538f515a934141cd4b499c6871672cd575f5f94b27e59abcbf29c2950a7093d534da16b151c3095691596aac2130541cda455014,
  0x968c746e6a2469b4b5157625496b1ca93248f8b1d662aada08ad29429e0a8aaed6af31620325ad9d3f5682562a84ab5564fc6b95682d8d094f87d11549ab4b55,
  0x6b93119d3756c244248ad355a54a0a0fb05455624154d578a5ab2ce9571b485391c73f267155158e425151159995e58d1b263772cebeb3d353920a58e9b3f27a,
  0x31a8dac60d5b1cf427906ada0c54
      ]) (by decide +kernel))
      (br 84
       (chk 8 3 1 1 4 14 (p512 [
  0xfa5e79911af9deaf1063297ee140c97a0aa544af4485c21f4b53553188a3e2bc46dc257c045f912a0a430535eee177212c4a3ace9ba7290b85ea3d4cf4ee0f2d,
  0x1e82abd0677855b5d471d68da44a728c6ba3d7e20cbf042b25c632b5c63a9452a3c90b84719066b91eaf3e8af1469eccc67c853b0938388b75c0d5a444ef2468,
  0x49b244fc8b51a4243a7c599268db3e0ead02e8b150501174c952cf60a46c649264f99f0756827dea9d82352c1441d9267ab4faaf1116b95e21caf46d1e10ed71,
  0x1aacf2a9031d71148470a6e3c67707458bf14b07ba8e147d1141c7aafc8297eab0bb7aac46ab3e7f3d17e2fdc233c3ab863e22d374fc4fbd6066b870a4d23246,
  0xa148490b84a514b114048da424fd1b8189f33e0e255592b2a5829ae1ea759c28fa430527f11ae9f441d059c9e214ebb9993924683bd4d5
       ]) (by decide +kernel))
       (br 154
        (chk 8 4 3 2 5 19 (p512 [
  0x75ea951034be1280ab54247d1117688c25031038fa23331923d50355c854a193116acf456a061b62282a362bb017785d2fd5d405c232d4a1c3015351b4455eb5,
  0x84ef0bf82ac4c94a9aa4fcafaa667cdd2f1625face97d1d3b27e99c046b8cb2fcc73690647d2f3fa670356d34588709ce81a5f0947d015682ea15057a87f2121,
  0x9fa822a69dc8503529c24fd3b9cc7e0211f759eb032be6ac265e3ac4c4e1aa92f648648ce5fdb54309a383ae3f039991b23c70ca4e326f0157ab4508da0ee7ab,
  0x1215cc5298e81a1257bd4bf3542a76760d5919e73d2e6e485673867e39ca5cdd3f19f67948c74fdc64ec1eb1bb294b94cdc3d6a71f2364a6973f818
        ]) (by decide +kernel))
        (br 119
         (chk 9 5 3 3 5 16 (p512 [
  0x198ebf5ed1c9b9612fe2a2aa024dc5ec8ca3a7c48d2a51aac5fa3e80cbdd62acaf294a393e32d4a5f85ea24bf578eb2bd4f119d93b14e52c44bf46e6246dc2b5,
  0x2984cbc75ccc639825fc8d5a0ce48d0647acc871061e709454f643a9c8aa12bb1aa57d66215064bd769f10e9ba7696a2a99a4c4b54591a6627cc79ba8c599265,
  0x849e290a029f9bcec8fa0254c799272947d013555a52cc93cd4523f114cd7b2f1e660adaaeac223d379e827d8311455aa5f85998e51927093ad010e179c7c17f,
  0x6473f0636ef3d84a631f59cd717a6b857c7d2a455633755d4c558bd18cf3438de99884aad234cd8e6b8d52c679c250111f24cbd849bcc2a435f30a0b324edebd,
  0xc8f982ad31cbf3562b2302133d88d8e6e13d84cdc70a22a095e6bcfd337993d5053f1d745137585ae75a5b1191af45f98e6b88aa9cbf2b50e3797522b2317e45,
  0x13d2c46bb1cdc22b295283266f0914ee156bcc75865b5d2d3a
         ]) (by decide +kernel))
         (chk 9 6 3 3 5 20 (p512 [
  0xdc52269067908f3cafa43a9cbf2429bab5124f5914a91b15e954848921291276a2a7e2bcb38da428b296a2a428315e4fccc47a8c46e8e147334851b31a4e0ebd,
  0x552f414bb5760210ead23690c148dc057e2851f52c91ce48f939a3a7697a0b014865ab50ca5290a488592b4588f2b32fc910f296a7c1e52d3991ea33e855a5e4,
  0xc266e6aa8b3d0579b48182d358219f0503d8294ab3354aab04389056b8eabf3ea547a91b3e8231ed393683f9f4ad0b319cfe930ce4995e40a0c4855ac1838ad2,
  0x95e598fe9317ec8c24a0c055a4249ca8a90a133d52878c6d3f0528b0cb0927290ab22b5052457e67cf44853d8295b4d58848d0432907372368f2b30923e484ac,
  0xb5153d9789495ead4b63f0912f56c04909622850196c6d7625ea391e9e9236b94e1b47d83bd414a5aad60a94167052e9aa1ea6aafccb9e821cde41b2cbf48c5f,
  0x4a7918a1518bf1bcf5214a112242995270756ac446c47ced3e4dd014265e2052d425454dc96c6e46082ac4b38dd1c9bced262b482cdd5f5586b94eab25a51d4,
  0xd05d5da0e176a13046512653893519830725e51c055a8513348490c152d3e96d194b68cb552b32d0a1194ea2869a96d1c9308727ce6998911cca122c9f598b33,
  0x3fd1c8fa7e5fc6e02ad17e60865a7c909468da4cbf11651a1c2792232a84738c646cfe4f99e9090932c539fc8328d0f0719701568ad17ea17a86aafca332e0a7,
  0x4bd234389ba37594f8872ccc125ebfa392128c50c6caf49827b2365a1c5face9f93f35ccb45887484a32ccbf3191b21d213fa4c43982909469f8389cd654b4bc,
  0x948914057ea1073a7ebf484a35594b4fd1b
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
   (br 90
    (br 142
     (chk 9 4 3 2 4 18 (p512 [
  0x95b873384b3558cb10132d9e6097e78a4cf339cc917eb71014c4f27baac709de5babe2e4c52330424d6e54bae0646cab182f53bce34f931304e148c93b260ead,
  0x8a2432d025e8e154865b0ce120e3d4cb41cef384fa5dac4b31c2a7106af498a1a4ea31de9315ea70bd75a96b744afc28cea3ad1b11b679c34b49937798f37388,
  0x7d5b8a33dd371eea7a2881a8d2f25eb3952a5cfd1b1869194e7796e67bde6246de21970527e7796e3da07319c857a8cf71764eceb938f754acc75986778fecb8,
  0x1524cd62cb1013060ab306b33c7d32e0aa718265a6f2f498a5986791c73f0cb47abd464fe4630c609871b0b2ab1e671cdc6094e5dc8d3ef5071e064e4ddde0f4,
  0xc51aed4e20a2a69e8f1de548a9619d693658cb30ce328a77da43a90a71cc44990a20b1b40e0e718c3609f5670124e77858b3d4e3c8810f55924ea5558bb2c552,
  0xd1716e3aca31e260acc838b8c981b8c415662bd4e48c5e982a51deaf9d85ecc4c1a5c1cb989383a221d68f41d522a4fecb20a4143cd03979ee82cec7baac82c6,
  0xf33a
     ]) (by decide +kernel))
     (br 86
      (chk 9 3 2 2 4 20 (p512 [
  0x7e366a9572d17e2fe0f550bb8d9469493e609574120e55c8dc24cce324d231d715142230eb32e3671a525bd055e4bd1f2fc5f8a383956e11c638e828aabe4f0b,
  0xddeb0319e24c9f48dc20471b38ccb5789338cbb3264f07153808b6c055996aaa3551b508c1918e398880a8d2f202bb306823551b3b97e12ccf41ca3080aeccf2,
  0x70afc20cbf5d992ef498b6a2a8fbbcb716360976f5405562a4cf2ad9646d0112624d6651bbcadc9c80bcc75adccb57c5c5ba028a9665f9961dccf9a8a90a15fa,
  0x77835a4c35512509b490a7d6e182693fc5417651b850e11533e36b328cf338cd54f87527e463bd921e6833ac41a7d6e1eaf33ac5bb8c759c6831c2799d671acc,
  0x9de7a9c2ab32c5d98f49d43296c95667619eb34fe8e2cca75053e2fc93d1cbb5b8f5385562ccab25443a5aeb3d4a0a9ea71b2027897e8d91b579ea0a275aacd5,
  0x28d371464fd9ef32cc6aaec5dadc64
      ]) (by decide +kernel))
      (br 122
       (chk 9 3 2 1 5 18 (p512 [
  0xa4e3828b7a0a5f4d368bb236409b477a4e60986950951e4ba7098261a3c384833c92a49cc32e902b3968ab1e650cb479cdd9e204a6c6ceb1e63f9c2cf2dcfa9f,
  0xd73714ae319e708c33857680d165a56c5d9c72340d6e5fd1f296adb3de64848f254415c640d17659235354e6d55a0c5b9415d962988a728461cdc53a5f230a75,
  0x3dc1460a2b231869bc1e5b3909c93957e6e71a94cf1a49399e81176e11024fd2733c7f3be8e415039c917709f6ba384c31b455e2e8aa0f47a6852bbc41d9649d,
  0x9564494a17ea5c5d051966d49898c5d47478cb43c6c386b2353598daf2a095671c5576404a5282ef49e0f2d123828b781891c1491c7cfab6867a5465a94a349c,
  0xd865a52747cc15299e1425fc6d1f5b87921c9520a6d5583511e59da4a3166cf7984ab8c6d1e638d53a3a3cab1177189555c7c829478bc9c708e3254ab8bc8c61,
  0xb20f63a595f41e821052ea85312c7413694116f031871516e2c577170811454270a826d79d3447966519374559e2a4538ae57abecf1d6b7186e1809f42a6a3c6,
  0x47c8fa9c479dc40a243054e65cdc81d2c4788f619825da8470976bf0e35dc8c5091
       ]) (by decide +kernel))
       (br 131
        (chk 8 5 2 2 4 13 (p512 [
  0x74d27645cf759e8a15f3b1629098345719452bd7e48c90c5cbd1ef3b2168ba461654b9dabdde46c71ceccf17f0b1c6ef93851b8c93accfe46cbb16693a95532d,
  0x1b3e91b378f749bbc619c65dc9d6640c44907475faf48d93f4a69eada8a51e169386591185d1cc949d5e51d337090b12a59942c321c3be36858ef71abd3e2257,
  0x64cc5210cb9dabc9ca422fe9682c2c27ca5598bf858b328e7653b847086b3deee9d9619494ea914748e16225055295e10b49abc71a8cbb7793b48c91986951
        ]) (by decide +kernel))
        (br 95
         (chk 7 3 2 2 3 13 (p512 [
  0x99ce60d144989ab796c048d8a346e0275aec548a5bbd2757a067084aa8cc323e3be8e80abe161c680a545e9472315251c2dd61266d0a72bdc639af4d52dd1283,
  0x85b0c39926ef1260c6c365893719f45e89328dc642d968902d508d5538c3548a129e6242ce7236e10e15092a21675b84a921cdb312223
         ]) (by decide +kernel))
         (br 68
          (chk 8 4 2 1 4 16 (p512 [
  0xe9e41267d2ad965397a871961ea8d4aef023cab3ae22bd7796e25e30e0a51a02b73bdc61b45295636a1d96027a237747d3b2ab2ca3986e3242bd2aa3ca5616af,
  0x9596a11ee828c9809961b48da028aa0693b8cb332dd6a70a15b97659956296ab1f4bd3c94e0823494ebd1b52a2dd2d51855cb46589ef72f4a594e7b87729c7f3,
  0x345492a1eea33e83f952ab28e5a0671d4faa95291b75b2c32d4a4a9d61d47f2c22a4af01152e33eacc529ee4a8a9288a59889390af44b5523f849aa651aa4eb2,
  0x1cc47cc449cc64a8a55496e30ca9254db2d0829048161952519f44a95647d
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 14 (p512 [
  0x4d3c77952236719f4b38094f50855992ef57cec51dde5490b718b3c2d11619111c70b578e3284bb8bd1438e16548592a4549f4a152cc423c9345ca152bae5acb,
  0x26518a354a467f14251952326daa687bac70548d311923ba8a98db54b0b3e89509d8ee7d534c943956ef14d2a9577184792a7d534ef0b5790b152e328446ca55,
  0x9384ab0d52e396acc2a5863bc85b0c54bad4229f470a920cf72ea5446d5277942eba683262e8fa2a51d1147d15aea94418ce528c322e99d1dee3ac7729e36a91,
  0xaf4bb0d28899490927619825db8d2a5081595e7738c3b87738ceb618ef1fd835d808c1254a122291a374f23e33d538dc048f8a5404af455de4c4c1455012032f,
  0xe460faeb888ef4c4eb49c54a55c6414829c23046ac14c9b69f6020ee499e6ef07b7998c80a6b1b1c63ce36adc9d5ea718645e4e548889953138cc17788a9d68d,
  0xba0aaf262a31ec54bacfa1f54d304bd1622a62e8a8a93f9822a527808809d71749c58952772034585b0c608b1305de42e6a3bd0b4064eaf4ab8c5d8bda0a363a,
  0x94a2ba96c5d332e70b3b881194f125aa5a7aec41b043ac75c4470a225199427d46772461564757d3d7a6092d19c9f13e5e926775da5455d273de5a42c8dc147,
  0x4fbac75a4c7
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 86
     (br 115
      (chk 7 3 2 2 4 15 (p512 [
  0x78b9c227f35294f32de3e27652a7f0327f1f0cb278eaac40e3a8f9373ad036496e23d1f63896aaca75dccc94a2e3c5295988b47606252bb9988b3c54b70c1d1b,
  0x1825fbacf3192b71e68fa5a7ba2a8b8c1818f34551740ec28f23a93ab645976c716e8ba3f530f39392
      ]) (by decide +kernel))
      (br 150
       (br 160
        (chk 8 5 3 3 4 15 (p512 [
  0xb6b86a9c73d93841a84935b8f50f22c8ca391ea513c4691ea5fb062a708d77e81f1965298ea349c3ca4ed785927384f52168da953f070a1c51a996e79c7e02ab,
  0x1f0af319645cf3248f3808eb2da59908696091b578c746c20cf34b1d7214bc63a8d4224ce323f431c2c131d7f0b1765bd6366cf37a8cb3043acf5a9abf85528b,
  0x5b0a378a4e3c6b647a7b4b8b8f156d434063e484bf47e36eb2b2348f5cb98554d4a1a4f5a19317e8f15d5593f5c23f5159fc8c6496e3c4b6a6251b24bd29690b,
  0x16d4b3b1213062ebf2625794a97a4ef12871f18e718bf3262e80a2a8fa86cb20e64ab29094256d4717f01708bcafd1f284b73255f1b286c694624e509e2
        ]) (by decide +kernel))
        (br 128
         (chk 7 3 2 1 4 12 (p512 [
  0x27b839454bcad2a1cecb4a5e9ec9c50c11b6cc592a511b5da16759664fcbb2fd262fd163acc74f8bb52adca99692776d60d4d456362a7278585b663534e63eab,
  0x32c71a6ea32369f236af147758de5787d4c59246cc74fa848591b57afc6597626e935fb842bd0e9e8c79783baa7654f64
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 20 (p512 [
  0x5a725ba4ed78586bc2e663bc58a72ac96f15384fd2d23acf72dcce70c24abc2c8f9ee8b97aa3918bf484b4a42a51de279916862af510b3d53152b2c65b8636ab,
  0x48aab2a5baca596350d15a6bce4e163ac96e7ec5ccf242a79fa8ad4e3e38c54dc71f658bf384cb2c4659de6507c909c238596718e3306cb19a8ccf49c90a12a,
  0x8f1c298a9a83a2af52aa384de52e428fabc5895f691c245e62b4c9c8fbac3caaab75fc6c59cb3909422958224c779aef338c789c6a55b9fa4c4fd3bcf145452b,
  0x3045ec8465a6275a4ea5296909e293abd92294eb176639fc77953858e1325473ad5b8bb2c77ab621e2af517649c395295f070c8afb59438ca5b642c150877aec,
  0x6399924f90ec724c5b88b638873dd1e51bbc529ab0714a4fb2d4224ee3246a118ea91c67e976931c663a8c588bd2c5ae83959709828f5fc2c41caf3857665a2a,
  0x171871b04f152c529eb23779313d53b38d525a4f52b2fd998f193c1c7187238ce228c9559d7a28ca9a76519d6e3356421164ab8c1e6628f588bc8e3594e58211,
  0x8e4e658f747cb75f863bcc75c7c8f49d4216ee332c51afce1286470924e8ba4632e6e6a84397eef19327608c89925fb1d37589e3151e2638c73790963caf9193,
  0x1f26e78b5dd6a10ef35e723c4c14c59260d5750c8c3991e2dcbb79a46f51625b93b2edae4ecbb2c4c791a96bf0e36493e35dfa4ecf54c552195c2cb0ef799c63,
  0xeb54d4b4ecb10eb5babe58a4ee3296ef26e71b0449dc6758f3578e34f843a9645966d763875b8c98b5d6e3bd8720c5b962e3534f35dbc40e465a597628d
         ]) (by decide +kernel))
        )
       )
       (br 160
        (br 133
         (chk 8 3 2 2 4 15 (p512 [
  0x5c843eab2763bd0161dd617eeb4c53b41d1628601ce515b1923324509938557a8c7590657926518e335d5614d5f6c6b29bd6131c4192650eac7192663b057f27,
  0x4909268ad0cb7a98b731c8f3b85ea4c8aade52bf0bd608cb60d421d71b31d7e41dc216ebf94c8c90a025f828a437562dae1de9309dc252d4f2fcd715743b847,
  0x79c3907214bc1e6424ad4c639dca591eaf0af41cb78d8bd8a98e38c9350efe3b4c93849d92643b
         ]) (by decide +kernel))
         (chk 9 5 3 3 4 23 (p512 [
  0x8d7f151827995f3d27aac91b5f94278d1e2e1b48bce51f05395ec1c6ceb4bd3b5f91ba5e3457864b8ceb5862b3d8089fbcc674dcd5c5dfa1e2e32fcbb27e0f27,
  0xcc91aec52b8e0e4ece32eca3afc919ae52a8662fd0c979877afe3624d763bc5b9929fb0af34ec5fc6d562d3532dc9f1c71b7597b55d6304d3269ac2921c68acb,
  0x94b5c658bd5f992af549692ccbb0c951ce53f4850350c1c32e061c70348ccb9d93717b32e06d70ab4dd96326073b8b8b3a9648cc99ccec2fdaf031264f97a5fa,
  0x8f93b4dcf346ceb1179d9eaef4d45fa7ab70875ba6ee12fe5d54b4fce1a983c98d471f55c04a592a5fa7a7a8934ec9f20c54e3691afdc213ecb2cc38d23bb8f1,
  0x57e3ad4210ea19cb8431a12b86368a90346d6e2771b4549b8bf8d91eeb11e8ba2aaf648cb0735fa6f1b22f2f26a5496e8dc0d4235475a2ac922a9ba948d976b7,
  0x30b2e31758fac6d727f3122a9fa46f512635e4698a36bf1e26ba3eac9eaaf8b8a92fc9117e9ca4279bd4ba916a5b5c719aea51ea6bc7e06b7176919ae1df1b3c,
  0xecd74a4cb57865bacd750d3e19291dd490d7c6497e8fa86bdbae06a9106ba9e69c87a964ba9fc50aa6428dcd427aa1bacaf3d6463d4a9cfcaf8f8e38d8bb24cb,
  0x455d679a423c4bf31abc3051e5da422ad1f6bce43fa431b2b22f42cedf4b4bd212fc969ecec5e99664957908bb509615fa4e2eef1213cccb64865b24bd758874,
  0x32c5fb5d428dc0c5589f2f4ab758bf7a8f5564a3a5f4354e3e1eaab798bf8d8d7284bf3d471aae30e791d6d530697210ab156bb2cc6722dd6f10bb55dd67ad8c,
  0x54d6346c8dd348fcf4a6bcc7a9578f98e4e53d9183bbd5e68da631703b53d20dd6424f4bf488c7
         ]) (by decide +kernel))
        )
        (br 120
         (chk 8 5 2 2 4 15 (p512 [
  0x68ba465884e64628c6f4f676cb708c935ce11c69357864b8e4e46c999debb31c3f6cb235289eb2c35cfa3266228ccb9ccec8dc5c52a626bc8c1dcaa42acd3f07,
  0xed5f151615f992759ab5d85292ceb718b0bae2b1b0ef759612946b3ac35c875faac7bce5c63249d95664b8cef2c2eb8a8c91612c5315fb8e3727052dfa9338e7,
  0x919e8c71969f3b4932fcfa51d172dd8122e3cd169113ea19f5d64bd2112a5885dcbcc948496d72aa3c91264b8c6483345a8d4a3bce33cc8ba4635ce35bbac94c,
  0x5d9214bd6e2dcab2ce46ef2623e95328cbb75854ccf7522c90d0e727b8b153463976a9176ad94b439fb8c2a4b76b8b790aaebf0798cf691e5224a5955854f2a8,
  0x5b5633f53f35654a86c715e4f97624c9f2ed6eeb2c2385439c8ab9fc8c49a3ea38ab4e52f
         ]) (by decide +kernel))
         (br 145
          (chk 9 5 3 3 6 21 (p512 [
  0x76093732ce3988ef42c85cc4c13560e1971b3549ba36771ab3d08365b1d422870935c4250ea58ef6b8d77b92c45dae7aa8d3d1ae7ac749f942609de8bbad569f,
  0x851d35ce36487346ce31ad0b117032362448b5e9c2eb5f8910d718d7e9990f533dd5614258c5503474e19eadc75a065188ba7ae342c65c0c65a8d6216965c6cc,
  0x75d875996a557845ca42a6b1385221dd2a3854287354575f8af648cb52cbf3bcbfd3c99aae9cb5c3c8bf52d1b4887d5617e55b845fbad0951c2c759ea5d9ae2,
  0x991564fd38412951de8b9d74b1d68ba3ad7a98d74ec35d4258983153851d40e7a2fd172128bb2c4d4e270b5c57e2a9f9faef2071d518e128cfd40d177baac35d,
  0x59ae4f47c45bad421fa1e8a291538a7384ef45c84dfd12bf2587aa3aa7a44733848ba063d5434a4e1baafc5f87958915538c13854a4251550d6484ab23d57e70,
  0xd9ca9e998d73be7e3068650d174cd1b1c66b9970909a81a6646d09475031de35d67693cd2c6b9fa81871c2448c74d7b4ac4ab98e8da0647cc79ba2e32cd71ea6,
  0x585d8599465d97f81ca537ab8fd8aac431c655995e5da942c5665d9ccde14ac74dcef798f72c5151033ad7e57a1c77bce3641daa22b1b0a36bbcd92a114b4d4f,
  0x58a1d221ae651e52b1718e77a8c3bcded50cb3ad465f95e42477a9c29ca925aa71b116c728d0e22aa73bcd726a58a8caf79b248b815d170745e524a4fd296067,
  0x10338c951c681af4e11770717aa190770c6c5e87ea1c71af4e11c6bb4893d384774a9bc438b14c4
          ]) (by decide +kernel))
          (br 170
           (chk 8 5 3 3 4 15 (p512 [
  0x62bcfd0cb439427e99e548a321ccfd0a633b0e354d1b65d1d920cb2594681ced7e32d034849d91d2bd5240dfac94f94b0a116676909aea52bccf2968dafe1707,
  0x1cd7658d732d5e2ecab3bc45996254eba9b8c5599635e9e97c0c46ceea99095b90981a4c1dd03baa8c8fa9e659c277a0c5e9063b94649abd7f0b0a5a429365a0,
  0xbf5d6626084de135390875cdc518c98eced530eb52d219b9c6b76b8c9122474fe7eaac97a7c55b3d970308b718eb35d6e16f4f47c1f5593b1dd3e67947518775,
  0x648ab1c4fd3bc71bcc84adccf8ac7c7792233cef559c63329d92d5347c9bb2c8eb1aa733d924dc8b2ff5f31c1f1dd475f8cb3bc8495ebf8ac6c9791f0fd8ea12,
  0x38c9d99e5b9475f9432dccf4ed31
           ]) (by decide +kernel))
           (br 85
            (chk 8 4 2 2 4 16 (p512 [
  0xda9452c7477bad9221c3bca1da49645ea63bd6f4b159a191ebfcdd7e29f5f2b68aa033732450e0284c764f1b2a67597a6ba4e49c9a8192722e63c04ef6499f0b,
  0xbcf5182e3286123acef8a88f8730135d15276afb8ca594d9bbcd9213b7b9df3722a9dbad7f2718e2865eac4f7b496e4551723b013ad9e1e4ef47c77a628095f9,
  0x9bb8c64bcca5a6e35e725fa2aef1ea5f890cddc6799fe860f3644bf2edaea12c51d7e89314b3ca43371eaa590e6bafc0e6799bbad6f171d66396e678f38f9813,
  0x35ea6405e63059e4f4a333d030fd819665dd4e971f0b7818e1a69e67ba5231e3a14b37474a732c6b9d6a5c7d93331214ee9628d1558c75ce66e7b8a15f8f50a3,
  0x26acb146f553c90bcc90a7a4789cdde867e8bf5bd4c35966718e38494f8e838e6f5fa19fb3b13784a3aa5cfc50946425153794316339a7b03096e3
            ]) (by decide +kernel))
            (br 80
             (chk 8 3 2 2 4 18 (p512 [
  0x349845d8d6220e93a38935b867cec52a4c5b99e5fbac8b92165d9ecb27624e9b031665b99ef3206a39e667cd66e13ccb41c8ad653122e7986593d15c6a95931b,
  0xde57a2d925dbcc8fa125f9aa2dd2711f1f19e479269fc5c6596ea51ae5b966f39bbac5298e4794628e0e424c7127071b44d16f032bd7f0b19649cd520f0b45d0,
  0xd613f372fd962c4c1324d510e39b2d162a44998e4f9833709331dae84b267703126bb0917a83f4a38bb1ccf426961230933d1f9d88f3bc2a5473b1ac6391e809,
  0xc718733d4783a3e8a87ed1e2e45ccfa19079993f3714a57a0e99a3ec926e404d74999235d09518d52c4cf424
             ]) (by decide +kernel))
             (chk 9 4 2 2 5 18 (p512 [
  0xf4b49c24b4aa6117754dd15539434d58ea51965b97eeb17e759e61e74b487168fabe362fc45bbc77b1cd711650e028f8837795e8f146639ab0714a57c6e16c9,
  0x1e2ddd7370b135b1c52dd623cd7013bce318b71a0680a3e38e2b3b26e24298b5e2e80a2a2dc7329cd5819c68b7983e8bf2dce627d961c64b2dd534585f9f48f2,
  0x6595235b8e0e4244c62e759265b92f2de973731c14637a7dc68397ea59d6498529ae4b3ae6f3b266afa0e80b544049dd7ce313e5ba0e6e405aa8b81917146399,
  0x486b69d8d728d3138c49adcc111e77d2dd613b329c650dad2967337454fd6591726e3be2e90a2aeb9388f1c66597e5791f172dc3bd1e6a9974b8f8fd4cc51926,
  0xd293565f6908b356063be3675adc46e8e819da978479bd2fb4afa24cbeb5cbdab6549aae31268eb2c259271b8b88b38ca3a5e70bac22cb34894e49a8f1b5bcdc,
  0xa40ccb2c31b1aa94891819968ddf4ca9320645d0b4786d51c24e5e9edf652109acb1aa3e4483df636b111d4fd43819438d95923681ac4ed22ec716681b567640,
  0x42ceb46c41a06d53b45988dc5d0b838eb2cddebd2165e9d
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
     (br 122
      (br 84
       (chk 8 3 2 1 5 15 (p512 [
  0x288da958645d96953b5562771746c46cde953b57e2c446d45708ab51662b4c5e4618623daa3d246ed1e67d509372fc45d666188f508c35fc6d3317ec8c8e0f2d,
  0xd7afa86c31868db84415869f10e2fd0345c2073d4397e57195056198f29509f451e3624f1b45c79abd6645d5b2cccb419314842062e70a029390521e36a522e8,
  0x3325440d862ad76ed50c8c2053e5191e2148930caf5992a30c8ba068398ecb2dca7052b3419172068b41c8f25290c14c08656ba3b695f8c71ec832d29e9da2fc,
  0xa8f50cdb012c60a0eda2c5c4ac6c4aafd079bda461879a066199d1b828ab4a8951ae2fe5247cdddaa10a1b84da46c65c0c70c144dd966bc75561d676a557e2bb,
  0x2c49ea3a45a366515d8091f4842ab2c9fa9caf2029096e46d0365aac6f36c149a8da4f60a76afc9a9da10a14
       ]) (by decide +kernel))
       (br 88
        (chk 8 3 2 1 4 14 (p512 [
  0x54dd1722e82c6d278e90540c9191e2676332bb52a40d053aaac4c4989f5428290507d79a367138515a1863a842fed31b22ee3938b308752a84bf5b9271d5572d,
  0xa93132d032554ebf13b46cfa7697613b2dc0d1b27c6399e1d4faf39b8a51e498a6a77bb430e6e94cf6462054d82a84389de938a9a676322a81987232edda2870,
  0x474a5121154b2489f45291d2ecb0a6e9f9e9211aeb749cfa6f0ef26e684af385228284884b1b40e3a933e876aec5d1d4914147d4
        ]) (by decide +kernel))
        (br 91
         (chk 8 5 3 3 4 15 (p512 [
  0xe9c33f2ec619764a4da2973f51470ca4fb3d1826a9769fcb54221c818d65185f3d2843547a36cb5560b320d83058ec8c6a91b2042cceb489472935501509dabf,
  0x8493901819e6852065d51528d219ea9557410b3449ae6089b9aaeb2d31b20c485395a4fa6acfc8daed422842249e5190ea555cb42150638453b04c35290521c3,
  0x46ab0a74194d57c75b54c70fb1b2c2b6ca463a52bb5087d166891661ce6e40a528da8479a0683528a718e8ba94d515942a52a155c142bc6d295d62853d2960a2,
  0x45c8bbcd1f40c8ba5ea525e8186ba7a7d51ca476c6c718a5909
         ]) (by decide +kernel))
         (chk 9 5 2 2 4 16 (p512 [
  0x99333cc79accc163986a15285d8cf40a46369aa6642ecd71c8e31576a84a99e6254a31c305426469992123e9bc15158d84d304cb8b9891c65998f3b93a95572d,
  0x9f33d763b45fbbc679aa556269a33c9f356cf2713159e2ee11862fdc22cd3e1aebf304c73ce7e7d509212054130491844d663641b8446d8e60c9c57976709e65,
  0x3176709635d485484618cb8ba3ebfa426d3b55649e0b3da0a9449d66578bb052b35f91b20ed53cc5982da55769f2d246c82b0cf33b4cf4a9ab431467989f598,
  0x4ff3d3849c9056387f61903658c130c32ca1609866d9e88dbbd2776cdc1fd69284da305de284ed4f68627b1570c8c519019a9de20260c164f1d55865bbd2741d,
  0x3273793d3cd0347c5dc9c4e53365976e130c6194e59a525d9c67f4188198e5d98630d89414e13ed743f97693bb45d93e9b96670cf54214e479c67f11f9a8619b,
  0xd9e641c937789328e86618c370cfc708af30e6e604ef768e19eca4faa11433691d4f64e1e7272cc95224fe4f5c249ce13e9531dcb0a0223dc33d4747d0d76398,
  0xb3618c35f9dad506d5590e4f8aa30c55bb4bb38a167a2ec5597e0e315a1a6aed1aa9a8fe4fa865585db84c199cf64620a5fa1c384f39b8c382a4c7098e9f17e8,
  0x5d97e709333cd866d1c261a6e1055d9824726a70a5e4a9fcda85a69aa41d033bc49d8261a6a77cdd41117938bf81a367f7682fcbb47870afe8a5d2acbabb4414,
  0x598b19766d14e29e033722e5dd05568514b1aea194e70c150b1d23ea18d57689ba7c8293e5a63a5daad0a354bf1b52b231c2425227d0e270a5e908ef11ee10ab,
  0x1031df1f28f172f22cd34599aaed070afd5e5398d2fc6d9ea541b54e
         ]) (by decide +kernel))
        )
       )
      )
      (br 83
       (br 141
        (chk 7 3 2 1 3 15 (p512 [
  0x52066aa0ac93ea842c57a839961631d23acb3bd92324f750c8c49e0e71a3a77a2af10f7529aa7687f658eb4257aab16e2a4424da57b545da68af5e9318eafce7,
  0x474af41c808853ea9441d7a3ea5448a0a2e9da5e8bd8e8799f4bd579273bc58c754ac91de658549da839de8aa54d5a6854b2cd54044a90b0
        ]) (by decide +kernel))
        (chk 9 5 2 2 5 21 (p512 [
  0x917a38992508a52849f324bfbdaee462546589cd1d5e4393f2338d5210a4ecc939d4afd81887938bb24671996af4c45d95e778bb41a4e9ba947ea46e139e6707,
  0xf66e5f93b196ad9e2fd718e351c58ade7b97f8f063992a5215fa5ec245e8c77ea7a7888eb1efd659ee71d142f55e659c22bd2a32ce320cbd32415ce759b854b3,
  0xda1569127c83324455053266e3ad0691b5c98b2c7e8fd50cd54a0fe558c19e8769fc67bf4ca4747f3251232552cb8f88eaf4fd12255b2d7e2dc64c7603030bdb,
  0x4da3cdaf1f27a70a0a9ac8c41531719aef70bb71bf5563851f23a54bdd97330ab54d1d5e9fa50c8b2769b96e9ac143251d9dbf5ae0fe549fa8ec1515658c93ad,
  0xcbb47d7e20a4ab84a94dd1f65c8c3f4e379a0a3cd1f2626bc8c8fb9d761c66bbccef07e9e5c6509df2314ae79d8d74d4ef1df1f40482c9dd638c78a6e71bcc58,
  0x252aab718eb294ed1d64f5af3f0f752c24fd8e8a52448ece45857af712a6a97aeb10a0fab74d4e1529574fd353852ad78288ebacf73f447495759fa6a9eee328,
  0xda52cbcab65bdc9d9d61d6ab9f8269e23e9437b17aeb2be2a156ef2dc4a83d99d4a5797b779da2edd715157096b9fa444f13f5091ae7e9aa3dd094482f67b154,
  0x433c48ea0a76bad7f270ca9b841b55378091177880adc5720a7e9ae35d7a79558d71aef14dd0926f01182e77597f1f19ecb08faac8f5e8bf1e74123b2f3c5c61,
  0x41563336719de8091588a3a2c71542484c1686ab0d60e3406bec922a84a848f3b04b9dabde60ef55af4a11012031d82a22c13c44046bc760a889de789c73f759,
  0x169354cf2f445a6a54b248ab9cef2a68a9e2
        ]) (by decide +kernel))
       )
       (br 80
        (br 131
         (chk 9 4 2 2 5 17 (p512 [
  0x5b849dc9d661973b30cd74cc4e596649235de4494a6f412772720ae19ea943849694551e1642e46c35f89f3850111b4b68e4fc8c4fa033b2032718ea559a06d5,
  0xa997723659ae85a2c639865d90620cbb4edae2edde93163037e90b1622c616778fd3bd5ecb186c119678a8a94aedda624c1a2e8285d98e739d87bc8d0394bf46,
  0x53384fd1ef454a8b119276aa68f31d296ba0227ca9778a2a04c112d4790282982955fc2c5651b8590b12d57d6221ea630b2c579ae3f9debb1025d8cb39a52830,
  0x2c443cedde30d1b93bb4548c927c3dd86a92edfa768c948d05152609773b40dae808fd425de102ed12361bf4ef187270c391c2566851867b97b59d1754dda3b5,
  0x74faccef91857962cb20abb999375f88b35e06fd0bf1619e9f49591a7e9993b2cdae06a4aa77235794f266d717f451763c481598f15f8942ccbf3a99e49ca552,
  0x1396346d202a3a674d0b34b63699c9c7891ea909351d624f89d9468119451b0c5d8f
         ]) (by decide +kernel))
         (br 126
          (chk 9 4 2 2 5 19 (p512 [
  0xecca4fc2c30dae98c0cba96120b3d2c33b9c94548c51cee8f176590921224cab5d995de424d742d0547c5da5ac32c4ee1b4af40c244bb85a2e81b2c91bbd7e95,
  0x6ef7186548c3329130313b6b894d868e03e7317658af3246b8cb84a1465a126495e5ba95de7d1561d59677afc45d0b4cd56a7953968a7c2d764244088148e9e2,
  0x2ecb1969395e1dd4549c65ced4a21c792c49ba14a1b2e1253caf2245dc9e2aef21624c45b0c7b324af2dd4a40d0b18685da4b74250a18e5318e40c1463a8c96a,
  0x4cc7910f4f5891f3b54650c9dc7d374cdee1e4670b352b5c44cc452a2e0642d3b32573224a2ade4f90a7693d9dd1c7b8f7b793d4f8399d8a9897612253d10ce6,
  0x3b0c5cb090f1f8290b978ab7ba94649e24dcf12dcf227681d860a207615190b979ee850f34cd865b8a0bcd034250a5d9db3d08f53c83369024f87910f094cd0a,
  0x14f45517186859565ba063250e4b479986a79b4832bc20cc
          ]) (by decide +kernel))
          (chk 9 4 3 2 5 17 (p512 [
  0xf4da578af659debf0534f8a7b5ccb55897b2cd74388b21d7f2315e61896aadae35dde58e4f1f06497eaf77a245d97e6488bd4dae7785891a6625946c31fe06ed,
  0x6e4e26ea52bc57c8c2691e938a949d764f4ef2a646d70726bb2e2e19635e42a296e29d3c2b8da651ae1ae77aac3395f3baa88da4eab15f3ba0b24619df2d0751,
  0x2cc8b30d8e648af32ae150d964b6021ccb342c14fa2535d4b4b3aac61a3c8bb2d011764dc93aace16b93748cab65c545bb567aa51ae388d747d1b7791b5b8ef4,
  0xeb39789cd3c78b5d631516e20d171051559c65b9a9ed5968b724cf32cd1b4043cd8e608e15b463983616ba022ccb11aec33065a53c894dd230c796a6ee165c54,
  0xe7f2dc49a2e75c9c3f9c25ba4f4f1c2b6a6a32a9ecb8287bd3ca9a1244844a9f5370b2c32e9e44a02196e12dcbab329e14c95226b231cc12e6a7b2cd718e9ba9,
  0xfaccf342c4cd6e51bac6097f270a35f8eb3cceeaf3e82bc59a2444c1465b9a9e649f4818f340d673d80b5420678da5ae659270ef42ccba7ac5c21ef0b0bba98e,
  0xe89e995ae80acc20923968ab579e209d23174aaa4cda2ed55154c96586d4f52d80afc2acb71c25b95f73192bf0c9b9966608795fc5c28d2f2fdc275c565a18e5,
  0x4f52d324648feb128caf304586163faec1af4f3690b9686d22ee11767a14d3d2bcfa186579c25d1f552cb27a2ecba3
          ]) (by decide +kernel))
         )
        )
        (br 74
         (br 126
          (chk 8 4 2 2 5 16 (p512 [
  0xe2c28ac7c48c25c62f443a863bd075ea44b1196425c7470ab84aee462c2989c34753c83d2c4897683d146b9412c5c6250ab549c62ec9158d0e160e66bb0e06bf,
  0x8ccf21682b2c71c0c65bbd565048948d4f4c4cf12667a0acb788cb35c32a831740c2da7ef112941414cb1c6658e332c4230de677aac788bb30d9677a0e86a922,
  0xe15588f73af4399023b857a7c75245567890930c50e0a2ecaf96a4eab3c5c615338e76cb2f4c349c13b9ca8ee15a596f139e0e19652a4ef12f5deb111e42c85b,
  0x4b4e38f88b5985995ecb3986b9debb12298b0e86ab39c4cdae98871ced31398e33bd1fa1bc4ac8a508359b3291a086938838cef528e348d04779ae349c477cc4,
  0x9f1411e47340abc8b184a0b0c8f85940a86bb0c3658c32edae30e622ecc3
          ]) (by decide +kernel))
          (br 84
           (chk 7 5 3 3 4 12 (p512 [
  0x71eec34f447cdb014b491c1d7e534558bb9e9b4709e27d4b5960ee3fb0c55976eb12161a82709e230dd6cb19655acc30ceb65a0c759e230cab3ad9696afe8705,
  0x232ad76d77890b444ef41cf15f90b45c8bbc5070c949d56ef0d778acc506da78afc4a0bf55b5c48daf172cd03a1bb42e8da1f48f7593d2470738cbb2032d5988,
  0x20c9a864d167a96b8c96bbc77845c82d7558559
           ]) (by decide +kernel))
           (br 88
            (chk 8 4 2 2 5 15 (p512 [
  0x595e4895536afcfa2468dda52109dd4f22d0a66a6c2c41ed32714ab2ce65a424910fa84cb57b051ae30c5649155b5e167790b3be4e1572d39d7a324cb3bd4b15,
  0x5ce31c6bfa390913949ec284954559e21c5c62728198cbb29596385695f979849b67a2447f11671922c939c619963d96c30c91379ce679b464882488919ea144,
  0x5db5caf157555f89160e470b2221c284b5ce32ecca4f485b8c8b2ce5a06371cb4652aa4dcfed72457e195cebd122186ab32c5f976e39a8d72fc65aac08c25263,
  0x2ad112eca5246529e281d0caf30d351762adde5fc9c0ce96b5cc3648
            ]) (by decide +kernel))
            (br 96
             (chk 7 3 2 1 5 12 (p512 [
  0x221c26a5aa50a59ea1696abd970527a0c677b8d2323e38d1f0b6aa2abf1d6e70833e86a9bc6baf60a2f5ce414932125f9cf273be5a8a8bf20b2d1f4bd39e46b3,
  0x4b62e3ab8c93a6a20ddebb236478f64ddae8a9aa9f32c2953e578afa997614b033acaf9b90
             ]) (by decide +kernel))
             (chk 9 5 2 2 5 20 (p512 [
  0x787f71947431171fc7b47dc641e3635dd72708324caf48d565851f24ea32bdc628c2546e0f0b0de758eb0f72315f0ba391b2168aa0f7721743aa90964bbd7abf,
  0x872d2129c8fae14d42bdde5065a648fb152ee318e661a8659bb54acb2026a9da3bd164892d077619176ba0e35e4eed2b2404bb0551855c8c59946bbc1c385564,
  0x54f4ed39d7648c1ecae4188342bbc719de708ae711121e68342a5b272c2489432829142a5b05246e75e99eb3109584f182a2a0a332a7a42d86ed4b556282849,
  0xd558dbbc4488938e830b1c24489cb8d1b9b86b9c71196c9c35d374551b45c8bc7dde35ce385c8c85aee71c14e75eabc9390326a93c05211f60a919ce50c5064f,
  0xe6d55849d435283d96c832eaec3f8ab50d373bd05758889c47f10638a1675aae4ebd1d67d51b8c938ed124f17790b4d48a965ae4152742d863063ce2e7b90923,
  0x7bc5761c4ef4d45ec2c648c99a97a388832f52385c1452bc53e414319de64a9427eeb7792150491858631ef3742d5f93af477a464f64e1c4ef45cb449d059e9e,
  0x593d3b5e241461876a95059eaad075193b29f2d41453e17231de4f54f338914392d3bde2217413c502a55db5c9687f4d67a1230b4d60a50d353bc7f26a41c147,
  0xa17a64cdd3e2770b06938488eb4ed5ea146d0255ea0a369234dd054294d45888a0a84a1448bb46d4b4cb4f1e6758bd384ce54c9ac7d273d8ed1debd429173d5,
  0x63621e9e3ae7a9126e1991e498de43a157a36896a4e9b90b4b53741af62a2ed277688a90e2faf49f91aac5050b3dd2322e331268fa467bcdd7a78a8c20685a3e,
  0x1fc8315f39a369f3b4f125a23c7ba125d
             ]) (by decide +kernel))
            )
           )
          )
         )
         (br 68
          (chk 9 4 2 2 5 18 (p512 [
  0x89211e68fd3c5ebae0a837190522cf70fa808caae91e0f50338d0620b1d1ee51bf44d55a9596504c7414a39228b24e8f0c345c1c71bbc618ef4591ea1bb57ea9,
  0xaa2519e618d512c160e28e0220afd23e129214de2e3ae068592d1865ba06f76a94614a48af4d5828f7414bb7e891af481c150aab14190a5a4b4bd28daa42dfa7,
  0x4e67a3bcf74163aab52b2c11d91a163251d8da441ef2748898a22918e88b75b8c478ae8d8e68f81bf0288a44a6a0c88c75c6af5e946bf1062ad8e5d9fa3dca31,
  0xbf556e30ab2147d7688d9cce31de7eabcc31412cd021673723c3ec6dc246cc38fa97abe1661c14455de7eaaa64831b24c7968146819da62fd9c915808c3202b3,
  0x74dcb7829274b449de64fc450540deebd12282901186f728d4b1d262348692460a8e92730d1d7b9b4519ee30cf72946194b052457a8520a4387ba0b411c5315e,
  0x1261c7e0a835292124541242a09226f20c1f602a0a942de0a97bc55e23a0a8bb979ee2dcfd829aa1fd92a55190520a6a882a19343f92349d5e9687524e420931,
  0x3a8dbdddebd0ba12397bac872164186f48c8375a3b055e9e27e8939debd2663ecbcc311d5d9ee7ebc43f4a1aaa2dd8664ce5e24752d808a1cb4fda0c147b8bd2,
  0x384b716f1d1c3070bb31d468da4228d21839eef111d3f4f27baac8e8fa5d9462e91b30e0f0511e30cfd8282ba3e48e7a792
          ]) (by decide +kernel))
          (br 128
           (chk 7 4 2 1 5 13 (p512 [
  0xca7e93a6e4cce383c14d51276b91e519666a8cb82aae7a28ca5a7628d9647c5c565432ddae20c9e9647d5993d65c1464a6e1530528d1e38d66ab1435bb9e3aa5,
  0x93afc6198e73b1aa299220e8f276a998f54e37692868d8c32bce747d045e4aba0ad2830152bd0747e82b4acc419ce55c565a6a893b8ccb176e70e39
           ]) (by decide +kernel))
           (br 62
            (chk 9 5 3 3 5 16 (p512 [
  0xd5f88b9751d1863ae2e7e859c8e0eed46c45a767592d30d6671a95e232c9138ce119227a32ac4753248319241c85960a4b141ce359a94bd1867592d83afe0aa9,
  0xfd30caf64a941e2ed58a45969f18e4788f30d0776a3a205fa18c428d6fd6588589f35916d771896a8a8d8e34a48658a2c2bdc651a3cae9d69110e3ad0747a52e,
  0x606da38992325da7ea45ae12171a0ebd3542957a589bc83a0c3ad4af117ae75986f1e44091e3d90e78bb428d625790a3488530caf858fd3851b3c88f38d0642c,
  0x9fa769969185abc858bd3c906294c3648ef7884791d4294a2dcde29506bd14a70b0c1c6c25890330c8f38d4a40842dc65291ebd2c622c90c35dceb2bd4af110a,
  0xc5e8bf354ed488e352c6e4e1465fac491962439867399230cb378a95fa204f338d6e22c23cd72396f05040b25ae2f57e931965fa8c609c63bc711630511ec95e,
  0x79c6b308b3fa4e20a7f3f5c6116fd83b0c588458f6c349dae77b25e2385cea511d659e25f85e9da91294f6324a3439e61c6bd324f3498969e2adb8c5e9de71bc,
  0x8448d0b63b84f21c25eaccb730d060cb30d0a3f982b10fe16290b5d8e184c165a4c23dae3f5968720a30cc1185113bdae659fa8b648938fe71b5d073bc48dae7,
  0x2166d6b922bf1bc8597e94c1d7b050f21e5e235c9149dda73875a0eb3106388eb42dde83a0abf39d7aa310e5189323c8228cb32dd02204d24a4cb1af610c76bc,
  0x3248ea2e58cc34fd2d6b885b0c65c75035f883bf4d749de2ed00a5e4411ed220fe655563a96af459b9c94ac238c
            ]) (by decide +kernel))
            (chk 9 5 3 2 6 18 (p512 [
  0x9291aad7a28ced2f52213e48af60a60a0dae4748312323126475c648c14e70bd6bbb484898b5d7a48bf4789037e9c682aa439d3e48946549da3b4cf78c1d6685,
  0x220c64990e4fb5d1f41e4282a0d7a4b5056a8aaaac2bde2779d671b54a323c913f566a9084ac60a788c310e4ddda519fac90c754bc4304b15ec147b9da116a59,
  0x638d7246530720e889631d1922fcb1174c96b8bf38d5e0deab324ca82a3c479ae324431ecd235ca7a462456e3d88b1ee0ebf988d70ea43afc6b97b53d275fd76,
  0x5fb542f4ea20ec159bb428c2fcb34994673994d0c142ccd7479ce5f9d57ab1204b683ad0b6b9de8b5f92232465616759ee81a22d728c4fd9236893d762282a44,
  0xa360b4c7b4afce71ae4393741c85a06ab27e620e65195ebf0ea39a3e22c90b712755a22d75f85fa46ab28ce7599e44dcaf6bc148289b9c6bd59d3d17a64aceaf,
  0x23cb355457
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

set_option maxHeartbeats 0 in
private theorem sub_5 : ClosedState 218 (0x2000000000000000002000014009000000000000000000000000000, 0x8004004000006100000000000000000000000000) :=
  (br 81
   (chk 9 5 3 3 4 19 (p512 [
  0xce62a2b4ab2fc8ac5cc31969f166b7458b30f266986d719a8bab5070c383ce53a1f61af751af2d65a6f1519b077f91522d0520abf47d070f252996c32ee3b43,
  0x7e0e41c7da53099b8a9c1e3e7795d30abb1da9f2b463d8347eba9e9e62e27c96bbcfb35256c46942529fe529bb5c8b9754b55625aab6697ead19659956a2aec7,
  0x9a469312b57e0fa5395a59b342adae56a0ebf1de5bc7e522b48335d1d3c8b75a94a2fcd70956bb84b7112a561a74adaae9785aaecc3554f25fcfb56d2f849532,
  0x1c26b9228ab2cbb7f9097989ba2c2118d5b2ed6ea71339b852a35fe1ff374f9033fd5647c5bcdc82a06ab5f8b52ad762fc99b2c8a9fe83cdd871d156162fb2ad,
  0x30922e979de83abd7f372724cd039a86352d2977903619154e4ad9df4b11a284bfc49deab1de7b0718baed6f1f17e6b87741d76588bb04e7097676ca481438af,
  0x722a45cffc3ab42b6c6b525309659aa0fa813fcef2ac948fa8bb34b719ad55795b1d4cd14a3ca7d860a12b4d745e2a93d8c9a95aada4e16f1556c83468ab2dd2,
  0xbcafaa641d7679ab71794917065030668183340dc29ab2c418bb839f6a17f8af176af96e7da4eff116ab8acf4a9a0e8b9de448ad2de124a91627c3fec6459f47,
  0x2b61266cd4e198a5494975a0ab2b0aa64e48b93e4387f59a047383a2aef1767791717e819f69517e833bdaa32d560cc0ce4e8187d295c21862b8cd0354c1ccfb,
  0xc5cfb7fcc4948b0b2c48a048327c4a48165b851a4a4ff1865f8ad70a2c949fe98cb5524a4a5945adac2bb06f4cafe4f0720aa28811e6b641d032ca83a2ea2c9c,
  0x1453fc5595b1ccada4e838495b1c33b5162e45d9656cfb32cadc5e5235ca08e165
   ]) (by decide +kernel))
   (br 91
    (br 93
     (chk 7 3 2 2 5 14 (p512 [
  0x2235ae418be54c9f284d743eb74321e5888ba1ea135e7a43cff116b15690f4254e29e3b2b20a21c6b55a52156a5234b53551252cb15682fc14b1508674254f1f,
  0x141445c8523506508bed722a828e335d8245a9c2375b8b851d41bac5d1d6b91b2370f5397f29e13311ae4751551d455056110f1ba98afc84b14f9891ad174f11,
  0x1acb
     ]) (by decide +kernel))
     (chk 9 4 2 2 5 17 (p512 [
  0x7e1e719fed508b275295591acd9e91f0d699284474d6819c638cfa8f934938e63d98caa8fa31a068b206719568f81daad0356ca447c2318cef1ad5671a0d7ea7,
  0x2c55a1282b5436b05064a52f41475956a7b351a2acb52c48d0eb84b54c1958a12742359a82aac9cbce3e41482a0cb58e90f2ac55a1f211571d2c270a5f050854,
  0x33d86b1224cca4a5117adc142ad9a35ab4879dea595645e52818c6bf2bc81bfd168329e6a93a3ac9d26ecd5a8ad13a4c922cd19a20a1c93a9f055584caac82a,
  0xc2419b314a5325291250cb45097ec10ca334d54894a4494246c143599aaf12250982529fe875592b38cef0636a9deb30d64397e2fd1a66aac4a58655bfc35d67,
  0x835c5ca2bce96819c61552967aa12b4cd95953354a595ba29aca794535cac1aec6848bf5694b96ca56611acd11abf47454e3e718b345eb69599c4888d668a135,
  0xda4e5553d8ac766e4b4cd19a54a344b62e82a069d28a93a061c6123be365d455a8eb1d7d454ea44718ef8d88ba2a7f21c8d55937818412a50345ab652bf13e79,
  0xaaa192d456b2b08ad4b6824dad88146c4cacc22c471527a31c5c4f49a3180eb9aadde3ac90c55171170308b26a4475b5c2848d244fe2b4c1124633989145aac8,
  0x40cbb213348da2ead9adaaad23e2748546c8b45444c146b26556604d528448a0a41264be4850f2964855650b04a5b35deb30f62075565d5618d1646d0f25ac0a,
  0x8d521d5d87a2aef5288bcacd71ae9d22f2d103414a99ea5ad53be52a1065828d614aa12724fc16b6274e241452a85aa2359a8909118d564b9163842ab294688b,
  0x30c8d3cce33044bcb5368d5186ae95646cdc6a
     ]) (by decide +kernel))
    )
    (br 161
     (br 93
      (chk 8 4 2 2 4 15 (p512 [
  0x3cf498bb4ad8b85596ae3284509567161a547d9594f4b1ad838b8d45658e35cc659c6b115796c15591c6319973d4a85494a3ca3ae32851220a9e9da9532d669f,
  0xd88765a0c46ce3138e315a33a34835287756c3fb5459d15e62128aab456c836b90f2d1af3d2a727558a991695a36ab41cd57685d54b90a0a294712362a2b6c19,
  0x872ad5a2ad1223671a1d960da4895687156aca2c45a84e28d2a643a2e425174f4bf416522adaa5653d618bf3ecb3a28b535d071ae6ac3c61b3e5ad5c5695727a,
  0x6aafc45905194bf14ae32d50ecb16a33a3609238aaea614a873b876c6c87cb5525985fa1ead32cac9c67daad164f51b47d8609232a8a8749c7f83d6c358ee1c6,
  0x22d212a4910f33f8ee22d86a1087558f2890e32ac7f2a4a12455a
      ]) (by decide +kernel))
      (chk 9 4 3 2 4 20 (p512 [
  0x2a555254c55a368530243d1b5bcf2aadfca591ba3a72aad6c1e5159ea549ea5a8aca5c2414cd2fc8aa43472ba66a533911755b5c839fe8ac749099a82a7e6ec3,
  0x2f550d721d42256a1589965fca45fdc6659ae9f38883cb51b26246d964862e838d738dfe4d23645d0522e872a9ae83ca425d624860aa507ac08ea24258cb51b5,
  0xcb2375bac858b2d2b6b859a744b93a3cad4416b6a5449174143b8f2b52c48792e6ba952a25ca2aacd08eb4aeb22c6d22ad9651eb62652a790422acd72853232d,
  0x917acc3c758438b8afd6d37398c6d72b287966829171d5585495b173acb30eb2babe7790e21e5735e2e56d373ae3eab156d541afc3e9062cd3e2fd3a3ac5a962,
  0xd284cb48a7ca3a4f158dacca59966b826562aca2c2b4d631b2c27497569ae488cb70becab8ca305226bb8d0e154aba4e9ba2e4b5735662aad24e2ca795550e33,
  0xcc8bad8a949d2acd0fecb5581f0c64b35c55c9c8b8d683a563bc77cd59a734f8773bc25e1e848feab0630feab90a13170adaad822f8ef27a583fa4eab1dc156c,
  0xa67d9c23851a10d62cb4a937605aaab08d2644f9326689f439213352e21d17a5ab425c8765a544b90e8955ad4608cd24eef798cd18e56ad99649c39a4e7f25c1,
  0x6b86365a3ecd196ad94184836aae87b2d5b8a95d8bd648ba3e18d9618d9a45d2d5a0cf2121c15a964394f21d82cb35d0621296a372152d124dc67297813fd422,
  0x71a94319063fce31c67fa34b4a5c83568ff414e32056211aff3ac8338dae9f0b12a50a6691a5d51d13e43b2c259277da56718fb43cadc5d1b65c84
      ]) (by decide +kernel))
     )
     (br 79
      (chk 9 5 3 3 5 19 (p512 [
  0x123a33a9c19d4e234a144ded52515592af2b3ec87cf414e65d5e1e84d3e6a08e3ba37071f6712c29894756ca2c1e7aa7037cf5aa8dacc1a4ab909079ed3e4ebb,
  0x5ce39594212ed7286f6655611a35fd5baba3731157accad054f44c52b35e068dcde6ac30673550910790a0b1b538a11c4509c7730e63b9552a2851265882b8ca,
  0x1e5573d0f28dd3c9890f2acf2cbb34a593acc8390643d15559d62cc46cf252d3c55cdd2f938eb0eb2b6c22cd549392183a56b30a9558e73166ad426357659ae3,
  0xa3b4f4c4cb87848a8b318b89099b414be2a1ccab27455676cd162cb9e82c34f82a3687d7d1d0e66b9968329465aae879053ec835398c53bbe6a0c62bcf245cd5,
  0x8774bd5913d5592eb13566246d4515a46a7b373fdf635cd546cab40d43350a125a837da360d59e95a96906fb285563ecd7758ab0a755ac4eb66c9c4b99646c53,
  0xa43e0ec1096d3e42486821569d8d59e8ff958974166f5513a7fb5d8255d1b0c13899a46c2446d9666c155e0d6a7254d721281a7a4b60a87b2c95a9e1e54ecd58,
  0xd045d1aad71a1e4095258858cdd790d698c5c4bc3d56ef196588cb87875996970f357a0cab549411027946b349e9558789eaac811571b8a8a14550f15a50aae5,
  0x38cb12b51b2acb0905579228
      ]) (by decide +kernel))
      (br 97
       (chk 9 4 2 1 4 17 (p512 [
  0xfa367f9af378eaa47fa064a541aa95f2fe65dbd299895f4a4cd959a34155d555418f8ffad94540ec28d9031d684a0695d5d1d46e6e23f0f4851d46cff4167335,
  0xbe70c1c40d0f339c62edff3d2424a99abd93d70cac96a7b1f9c9074842bebe295fe70ce547206d70a183a2f2b9b899a8e9925c42b84116cb589314f57f7f20e5,
  0x5dc1ca38a15d8bb8789d485af7b0f65db845da0e81a1eff9e8a5cb5295554f10740d63baa1f3d1297699a163079edec96a7ae1958d746d0319a769554c55b2ee,
  0x14aaea766222f472634b117a58d5a3b865a1ae81d3c96aba2bd2da5b857b0f63366271a9f4799899a5b0712d83a065ed033dd1c509dabba28ba9950540d0f2b6,
  0x8db3d166477021af2d46c35cb38f90a831c4f24b481cf6529d26290a2a28e95cf4f2c0a54659561b67a4ae3a4e52a8d8ab46c4d4a4814ecdc8190f13245b351b,
  0x2d46aaaa9ca365dcb51d11241a14599f4988fa174afad4949f65aa129655996a2a529709712e57a84bf6a
       ]) (by decide +kernel))
       (br 93
        (chk 9 3 2 2 5 19 (p512 [
  0x38872aca93fdae20f3d4b5f68fac40ae552bd321573d9c8f31dd3954e4e54a841cd42225f635c8993a3e71468d4a63572e73927b052630927b611da50c6e6a95,
  0xa487cf545262bf2862e4f60a242369db3d2b6f6242a5a8b315847185faf298936c2354ff838e33b9451dcb39ccf49695a68cee46ea655d3e4e3ed4129e95af69,
  0x589e6b3237532ae9f2714ec1a9629e8d8ea7a2e63b4acaba0c5f88b4acc1559fea7272cb14f1b87846a9c93c6e1226696c7cb0cf60b350ff3560e20cab2861e5,
  0xa92c21c6a71055388d5f9661dc8ba35436114556e526a9ff0728a20e87d6cee3cd0743d67399e94113996a0eb1cf42ceb74b297219891b514d5262a0c250f092,
  0x4ad890c3cffa7a562fcb121c4399658a96635f96844889559665e57e2bc8bb0c5cfb4150f21e9986acb50fafc1c968a5838d68e8e182ce67a20c10dda46aad42,
  0x49fe35a0ca722e828ff10679c5d0546cf542e114f90a622d4aab84d55697d4a51a45d0f4e507768cb14eff5ece12ae3a1ac7fa0c7b1aa56a2c8d156ada1c6aa2,
  0xe5298f88b2b49097f1728b1b12d32c8b87a36a529e62156a2cb53995831a9d1b8e88f9ae8d454ab47505272fb1ae3891253bfe7a1296b9fea388b1dce35b2969,
  0x4e28442aacd54185fa851d389b4509073ec7346ce35294b6a8b1a29dc3cd4e658e22bd1b2447131843922a53bce435c2350faa9f68b282772ce9e14a18d572d4,
  0x832c471196bfcac2b53220d4b072fea2996fb05a79aa695a9c5284f474b5245
        ]) (by decide +kernel))
        (br 95
         (chk 9 4 2 2 5 21 (p512 [
  0x89aa8b1aae33782c9634255b5535c6b95317212accc484a2b1f1063acae6b8a954e3f57558eb20a8b425039784d3548b916af1522b5154851d3c85926aae3737,
  0x9a9c3611c63e1ad5aab24235d1f0a3412455670a651a22c53aace31023d95687b84af86b47d568d213350ab9ac0daa831964555a6b838506c5a62cb1cc32d035,
  0x5649c790669540ec33d15a4d4651de93a6a811667594e9d28ae14c9c65152d2aecb4a46692a35ec33d14f818ad8ba3a87cc49e9579a89570c7d56204b0929a78,
  0x56e3f3527646ce30d79da96aba78bbaac59c1c37c0e623ae3f1d2062967b1bc5893295599960f75f384914546ac3c4ec76ea5654538cd597843bbca945cd7385,
  0x293c3cfb282aba9f0940e623ed312ae8bd8e8aab20658509161245566bc0ca0b3b0fa7a360f32f55c399572c5226bc0c55a370f17f35e1287a76620ebaba9d2d,
  0x73bced2ba66a44d711b59c3cf74f12d70c7c938e34a42cd3a76bbc25566539d7275891b4a5c21166f19a319edab3122e1af4f47e7643cef49e82504538967095,
  0x2a52f38446d09aa8ef2ce5a2cd1b0ef3856165a0659ca6762cd3ba58cb55cb319a915868a26494a8ae149e830719643dde9388da0acb708ef7692
         ]) (by decide +kernel))
         (br 90
          (chk 7 4 2 2 3 13 (p512 [
  0xe182a71accb182668d28322465a04a919a9555a1c4151d18d2b45d96264cb334b1182ab28232ccd96a431741dde0aa99294ab18c7d966cd938ef29cad255c2af,
  0x70b1799c6668ef14c6b2a47b658ef32d669712a14b214696245c97778fb4c44aaccad29d89669212c58225c4ea9cad7089929c8d26ec193aac778419d6c132d4,
  0x11b083255c2778ef65a64cd1de4153a5883ed4a8d6599aa
          ]) (by decide +kernel))
          (br 89
           (chk 8 4 2 1 4 14 (p512 [
  0xcc150f2853228b051e56232ef34e51d558832ac354b13d9568d9e69e4f60e08156df6829eca713a7794eb120c424814196220d394886b4a8912751b53aad9b27,
  0x628166aa4aa83fa5cd71da4ea9e1e8ea362ae0615755a8b030ff0f46d9621e58b5c87a3e58a5c3f8ab2c4f6a7668cd0ff4f19aa723ea7a5c97ac2a5cf60b3503,
  0x99242276c22ca0435e0a7b12e538a782a2aab60b84514fa8e8fb8d96f23a969ac7f55975595614c4ad9481aac46b92e43d214b6beab11755a0b2908b90922449,
  0x1ac4c9633b22d8265a5c1ecf2a1294589154b69e4567a0b6d70969ea5d96ab0de7d8ad29556a289125e521f5022366f1e49712f451051f5aa4152a4e51d4b53a,
  0x2c44c96240b04a5a0ccb12145562
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 21 (p512 [
  0xfa3b356588d15a4abcc264a74d440c14fb659e6b135484a0d9a24e9aa54a9041cdc9755eaa4a9ae4cd2b8b89509df6cb35452b043694aa11deba8e24ca2556af,
  0xfa45c1a962816ba34778ed2653726ec1408ef71a5c82890a36ff4145708d22d4a8170bec82a2e22e4c9f4d73ed4a23463294d755420ca5c277aa49c9ae1c6127,
  0x9ba9daaab22a388c67792e15afb0a179bbd1614e779c26bbccf61c2d524ee33ed0675871414eb46cff9a90746caf9de454912c852933054ac9bc5c5895a4cbbc,
  0x89787a2ead1964394e14b3d67c8121e2a5062e5089ec566ec1778a71423ae6e54e9ec19383ecc6779c2468852a43794e6358b2d2a1df3719d2721e8290f26905,
  0x5ab4528e235a9eaa294ad8fb043694aa19a83f922b1294909b481081359f653ccb4b8a7ab8a78f8cb1ad0e57c6714e874194f102569ccff9bb05c25488d16290,
  0x6b2c8da0a40b0448a06a110271a06832a50ea70b120517658da26e4b9fc8321487244a530695ab2a598cada6e2ae8d98d4e4095743d2b1228165ac4244a526e9,
  0x5a8a8b132ce39aa4ec17f89ea8a8d95b1508b4b8f27da2ae11f650a3a87a9e9bc9c4c93b4ad2e56c9743d0626e6d275433579848a2c8488d488afa0e45a34e15,
  0xfb9a9c24a51b669270ef1fd4a26a5d0f0994154aa10d74ba1e631c68d9e45292f1d0f2294d5909c23ae0a83608fb0ee459f61e48b3ecf61164d4e131a355acb1,
  0x21ce111671ab47b2a45490543c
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
private theorem sub_6 : ClosedState 218 (0x2000000000000000020000014009000000000000000000000000000, 0x6004000006100000000000000000000000000) :=
  (br 151
   (chk 8 2 1 1 4 15 (p512 [
  0x3878e38f859a6f0f143458bd043fd4e54d4340d9e4f871a3ead2daa1c258233d0f25c9099a67a547093b678b166a9d661e66796660c255e242cf43cff3056afb,
  0xbe76932b119633e06c12a68d8cf4cace6a354cd25c5292e59942b726e66ac440e6e40ceb6ab0458b2ca896eff9ec3c3056a66a1209b339679b9ab031ff430c6b,
  0xc114a56aaacb2028aa84cf9bad455559b6a861ff4340e62848a11fed6d35559c860ce62a0eecf56cd7a98cd485390a75bb54cf15590d4c53c549d5987346c54e,
  0x26c2956e7f93e27de6c12c4cf1454ba8e4d96e28eb326c97808cb7f9298b8759e69b11d404ee3aea6
   ]) (by decide +kernel))
   (br 160
    (chk 9 3 2 1 5 18 (p512 [
  0xb25a1968fcb5012eb099ea9695528cb33425582658b332d9a3351b2d40466ca5025b4b6d0d0712d4f52ae320f3719b45ac8d54dd2d21e4696a3cd2955b356f17,
  0xba66c84939ac1ad5687c7e7ab70a19e92d4a507a58b543d9632d826692d618bb30c61cdc6692a4fa62b511aa1a5e8e213755b55356c93a1296d453730a5aadb4,
  0xb33cd038f859dad3f938b59492d5b4ad1c67999aab28a6a9569b942970eb4dea64dd86558d559c3c5384b5596a9bc0e423fd552653754d2710f236da43e4e49c,
  0x291c6798ed908ff2ae9650c9bc25079e899c3d3552c29690d4cff879214f612ab166a390f7fa8a9f5d85554d452968fad42ae12af66c9c596124d885ad84da58,
  0x8f329d5615e760a1e3d76d7404213514860ea5b0d474eea635cc340dc71f04126f035596a41c5593d61a94294e1b6ab4b241cc3355423bc61c0c66ad4fb41e3f,
  0x79ff3b28af35a8d53bd45206f33fc41dfe71aec769026ab0d422074f3fd0f1c67fb5cb58c3879fe81cdc59942614d5b39ae40ed63067279a9d5721212879e67d,
  0xa67f385359bb0c2c9538389f5da06668608bba9bfd432cc1fd4a59b0e1e3550f14a7793e294fec1276cb0fe57b0d2e32cb330c55586a19670f38c61982a1c0c8,
  0x187176ab33439a064d59a182d7a59769ebfc7f8ff6096b370d74d54b5d8508fb23d2aa5aecb53053755d4c32dae838d741c5d8ff534a99a2
    ]) (by decide +kernel))
    (br 91
     (chk 8 3 2 1 4 14 (p512 [
  0xe25b6d8ea6e25258ab430d62a18b89d117b69de971e6ab0f33ad1b26d4246d573784890a0c51d2990cde063344e51ba9c854d1ff31878cb94b1712141c3d674b,
  0x5a59976a647d5933c56d3739187373fd1722a47c9b9cd359a3bd1b3fc3989b61a07375888d9634d3fd21988ff53498d544c5fe9ba9ab12daaaa13219ec3c2f8e,
  0x619176aca54238ca3ace7f9de3fcf335c846795ab11d6cd2062c46b908f330e3a9b4b8e324e6aaa72133c79a363cececd35d573713929d2d4dc539ae5b52d4dd,
  0xa285926dfe971762cc8335c9b669539094554d218492126dfeab14e38cc3908e3588c123632a52cd11b81987214d8f34fc4d99eb10a590a4e2962f3d1d622e6b,
  0x9b47cc30ba669ff2122ab11fe2a70913c6b3fe42514ff13e409c562a11622cd8227aa394b176a85994317
     ]) (by decide +kernel))
     (br 165
      (chk 9 5 3 3 5 16 (p512 [
  0x52ec5898250912ab32c93ad249d2da9a52668992ad454aad566284cb2cccd2bf09878833ac54b0c94b2c96acc32e6684a3e59aacd6a5280b02a1d1484c3d2f17,
  0xa9272bccf7dbcc1febb419e62a586152c39b8952a6b13345099e40a2441b2c4b4ef3b69a8dcdd561772d50c6099aad19656a542a6b294a84ac8a194a03455a8a,
  0x35e72baa36c320ecb1aebb237272ea83a9b1d7f9271ae35d7659c3c96c6d575328e84a8a4ba3a09aa3d2150b0cd389eb0caeab9b8618ae66c6c2ae6e4ba3b035,
  0xec340e9aff46d9b9b8ff46cb32366795cd793aac8f9473b4cb83a5a162fb9b85dc3dd61f69bc24b54755e43cbb3ae4e2544591e3faaf3716b1b3ad862672146c,
  0xa8a8f8cb8d84baceff46e5a6b8a68f2d755d1b878475354a4afa6bfd5751d1b9bb0ca2a5246e5a84a1e242fb2d4a3ca493c3d9eb314d4a6be7f89aa670f6b821,
  0x15f1f24f35474a2a669b9f681d1c43d7657d7c32e07290c1c3d1d8193743c67d0c67ccd361ec635d90719693c3c90c7506206cf4b8bb3ed1b57bfc4cd217f
      ]) (by decide +kernel))
      (br 155
       (chk 9 4 3 2 4 16 (p512 [
  0xd0f338ff20cee40d0f3cd2e9b0f245ecee33f8ab2a487a2a9522a4b6da878ab7094da890f45ca154cf487a2f536b8b5e0c5888ecf4742855558a1e66c6e6ac3,
  0xce1feb52ad1558a7b1d4d8b52ac3ec6c58c7480c3c4b91b2c50faa92acb2424fc852ad2aa154850c5dc655567156e10faa91e68d91b23b6954d6a879213ccff4,
  0x7f9679daa6ab19a8aa3a2a6cf1708ba5290a0f5146b3d6acb0955584ad352d22b3d508cf1425aca55954ca6c5465aaaa68ee4854255c6c559533fe670f16aaaa,
  0xca9c8489aa89560d222c459564fe5fd5366ab4b499ea99539088f9eb0484a2a8d8d723e2eaf55887abe81aad47266cf2ce5499b174b881a0e57c8496c744850f,
  0x68b588593ac973cd6a2853b55b3c67854e42cf266ff7d8a542466c6d563fcef51dc6af26a1cc838ba7620d9e12d139cc8f21e81d5cd4d34a6964aac6c235ae27,
  0xea1f359e88f2862eab13e22ef354c338af032ae81ccd562ac9f1567fc0c4f957335389f14e3b642ac8ff80902ab5ab34708fb4f9025652156843d1599becf31e,
  0x187fa6c8381903475093ede69f16290909798f3539213cd094748ea2a8b4fb5d171da9690343c9f206ce1c51dac93b49d1d21f539092114a6aa9aac9bd1d3b48,
  0x48484a02f31164
       ]) (by decide +kernel))
       (br 125
        (chk 8 4 2 2 4 16 (p512 [
  0xa0f6409164cea67fb3cd749d1b2a67fb356233457e2a83b3d6a20ca728a66c5481a2acf16267a7d6659c8ab3cff1c67f8be67ac5764fcf3455454a48ac9e7b47,
  0x467b35022db2152ad49e87fa548acf6d614f1b0b156a9a1bcff9edac485fea5948d7176b229c9ca36ff33e6a15cab0c655a12d71bc77212cfa9aec8492d5694,
  0x6a167715165242483c851520eff35ea626ccf30556af0cd2cd9e19b2750de62a667c84cd28a98a528520e4fa1eb17f93f1c767ac921234b11667f24238c832cb,
  0x6864da5d560eecf20c419fea723eaba9b047992ec393b156cd13e79a5d07136cf4a840e3ee11c2669fc66c9ca95389f153399d6a725d2741acc6699e7f858c6e,
  0x20679dad351d641ca7533fc5391b2368b7f8ab23e67a9cffa9b343fc7fa9cd724ee324e90d1676284b11af2d4f69a204a53fcbf90690c9c2b
        ]) (by decide +kernel))
        (br 135
         (chk 9 4 2 2 4 14 (p512 [
  0x8a429aac461ce5fe2cc9d2ec23e9b2a533839aec30f21e5aa4ec5c419429a8f223c8326d86b1bfc2857635d862ed6212aa530cb344909486ca29d599caaea73d,
  0xe419ea73bea67fac48dcc59b352622a481966c1166bb9d9862ecc32a2ed8b8b4d7d4d50cc6e9ccd9a8baccc6a93a52aca9a943534a14ab0d21334a189daa3759,
  0xcaad6cf0ed90bfcab9ae5db0e722b24292d58aec6ba728ab0e67531735feae35ccf30ea65342ccc3a8bb47f99e61a7ece8d97f2ecc3267593bcff60ccbc6d624,
  0x3365a7fa4249c9b679212c4779cc56d0196a42b35586b9fcbb166459514e9aacf45cff0ae2957645d2726d9eaba18c7b341652a37aed1b11a9699aaa9552ed21,
  0xc8454b3446ace2059a3345999b31ccd342635f61c6c66ac6137036b92e938ed21430e02cda6bfc3f952b59fe6a95b354ff1673b19a588b159ea33396a2b17175,
  0x1394c42a56653
         ]) (by decide +kernel))
         (chk 9 5 2 2 4 17 (p512 [
  0x29ab17040acc8f8bc6d9a35e424f4cd808419c65451a20cfe27b51534cd54c5c8ba4f1d485fe23f0947461bfc07c8d7199e998cb30d63295531718660c552eab,
  0xd99e40871a8a622a2afa4f17b385451a187532355317454af945acc6c409da8ab0684c9d622a23b55252c5c60bcc3062eef0b133cbb8bc9e7a42420566618b3a,
  0xd445d5245cfe4266a18658bcd173bd8213e61c5d96242afb0c4d91a9da6b091867791b176a81c6b18e8a98bb0dfe4ecff2c62cccba89ded6c5d01a2a5c645395,
  0xc9ba3a4e32ea715588cb2cca6a2ec30b133e2e61d4c831172d907450b2ff6696d5644a967892843feaa41e8a992363b9c626ce17f8e346ea6c1236089c6ad90a,
  0xcffa98ef9dc8438cc38b9d683936a29fe1fca9234cf11a4dc56b259d1741c2ee4e13e61c5dc63fd369509b8daa671d6c5455e254634ed364755251d073fb2c32,
  0x37f8bb2948baa5861fca297d011aaa2a0d6647d1554d1760cf4479c63d9fe27cff388be5145f3fd9e3843b9168b9c49561ac427c4d952c32bebb28acf3fe8e46,
  0x11a54c5c84a0e8bc7c84a3f1508baecd7355de549666199e9ad64718e33b52a5295
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_7 : ClosedState 218 (0x2000000000000000000000014009000000000000000000000000000, 0x26004000006100000000000000000000000000) :=
  (br 160
   (br 147
    (chk 9 4 2 2 4 25 (p512 [
  0x32ccb531c63cbd4ae315f3ac8fcdcbb22a7597687a9c60a0c35cb329d57637989bc7cff22a98baea645d0fa58991571547d0f1e6638e375cdc59a2ea5a0e86b7,
  0x76a13044c9aa8fa767a2ec7f982ab31cbf4bc3fd7675c5c5d9175f85dbce7b0947cd6126f3286a9c24ff177171826acf6423ecff2729e97e5daacf39d85dcf4a,
  0x87ad6626092d544b090f7790f53b041953a44b34afafe7a43cbf8ab54e1eef3ed0515629577011debfa18a70ad15e1e53b0429cfe8fafe6eeb1534d556979e61,
  0x3ee8658cf31f6799093cec2c1126cd9e8a198eab24ccd063a4d1fb5bce6f3b28e9d97dc88a3a1e9358d4ebf27e99a1e43d159da8e43d1722e87aec87afc3362e,
  0x4829392b49949a8e8f47c80a1e2ad82b1a8e82ccca3bed760f355aa694aeccd5a855a4c8151c4a9577f156a5c0567430276ceb0cccb31665dbce3e43c878af6b,
  0x7aee9e18eab19a5dc3d0145e622ae3e43c6399a4c5914a8d54c54e8fbcc4194e13f61515826399b4729e66cbdf6a9acc204c12b5563048299a7fcdc957d8ab28,
  0x38ab59d2f2fa7fcf5378a8bb8bd8c59e3f5322e83a3e77863aac558c12ee1e90a2e5abbd017989518f0f47d077dd2c82a1e668cd558948cd416d6ab21f4b16a8,
  0x7f1475d9266698ea77ddcc8f8c72d4bb18e5a91f29d776b798ab20d2d29c29ca517ee6c1a66bb156af7da8c2adde53a6e0a39b94ef314f477d866a7afb2d61e8,
  0x8d543d1553bcdf60ae31c4f4cd2d66e5537905405099a90962c8331dde334a13bcb530502f33fd576b167ababe5799a31cb52d855bbc6b29d76354cd3cc8fa63,
  0x98b1d3547cb523ec10af8aa1e18263bcd2fb3bec59e3e9895157cff55e7abb51c2be47cef5df16f33fd764bccd0cd5798e5d
    ]) (by decide +kernel))
    (br 139
     (br 78
      (chk 7 3 2 2 4 13 (p512 [
  0x69525a4598e8198231d032d4c138ceb3fa0c4053b6a93b38d564ecb5a18ab1ad6ebf15e5850125e96b8d7e206bf4189918ee3448b70b72f9072923c5fabd428d,
  0x5a865b5432f8e3808a12d487c066256d4b4063eb712f829562ad2f28cb55683f96e6b22d3b3ad42224992b431d123b9ae509fd3371cdc99916608cd1428b3f95,
  0x97cf480c7d0709ec0e02ada134314b4b493619015ed5b4596d9db845
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 19 (p512 [
  0xf2fcc32ac44895b895e99085598cb5fa459a26e23dae558ab71a945291e1656665a14214d52ca443acab2ed6ea10fe709033ccbb51daa4b5c6284af9ba55833d,
  0x5b51092428a1a0d01509aa8d13382b8487bbd763ace32cc3ad4a40576a10eb3bce352b556e2cd0f3bc9730c4babc46aad9651ca196e1e5297197638e76a15f90,
  0x3863e83aec47a769f9c25dafc8fa0e5fabd4219a90aac8b252ada96335e65dd0c81c049ba86146bb79a0620e971f1c666bad6e8d14352859a52a1708a528490a,
  0xc1477996ab57829597370e12aca55dc7c295770716d2ac99659294ed76266bbb1d0d6a2b5032044049149902ab3857e4dd432be52aac0cf334ee8696879cb543,
  0xc94d2e86126ab52c94c84bdb8c6b5fadc21e5d4b485355762ae6aab27f8934dcc7564a280aac84a2a4566e80c3c84a1e8aaf280a455a1564552d65ab53266875,
  0x5dd681cbe6e1e680c0d5b0a2779e6bb2a26b1574b8f8a125cbd8ef4b96a81b34cba3e5d65b5906b5096b2f988bb14697c54ad9772115998a4233652f326eb6c0,
  0xa519671bbe4270a025456958e536d1561c8a551f3a4bc94e74ff155686d15ac7a4c94bfc6097e63d26efa6859aac8927c599aef330c2d5e6ef66d0c3352110f3,
  0xf5d81d15652aeccd5a8d55f92f196ad2fc4ccf35197f2d1e74570cc4618c331ccb55852b2cc33856a4cd315d9595f92f18bc2a5e9dc85311c298ccc99c04978,
  0xdc679b049d9d6798a599aedde1335da972d40d3b70c7c2529997eef3fe9a7093328cbf15ae1b091f1965097eef146e197cdc4b537998fe40dc30721e6584acb5,
  0x10f385051de70cbc4be06a9a025e506ad9093ae763cc5a9562a
      ]) (by decide +kernel))
     )
     (br 131
      (chk 6 2 1 1 4 12 (p512 [
  0x17ec71434cdab47286c326ea1a06266b98bb4dccb46a5afb7f863996ffa99436193750cfb3fc7f987339ec845d8b540c80887d4497386669b61a8f1f
      ]) (by decide +kernel))
      (br 148
       (chk 8 3 2 2 4 17 (p512 [
  0xfc882fe6f033ed4214e62d4b5b8f7030eba1a76e320af31c2fb8f822d6f373ccef53e2b2f08b5466e11acd32ce125e9dd3ca6bec97a6e3352fc7b32c2d0e2aff,
  0xd6a59c31f3ed3181cfc638e114a49ac279cdd3f5b60635c9eaab093ce3f3b2069d9867993f668a1cdc63a7efb909df331035a9f6849033cd5a041b6afb3717f4,
  0xae9c8b1adca50b7b3a435319b4717e66b0e2a5bcf340c799c6ad90375d5c56ace829575372351243398f831e428faacf32bdf73702d76d545e7053acfb8f84d9,
  0x2a347b69473cd4f03286a3816e0679adcb5aad064b4fbad8f326d5153c1440ea270a86719de083aa9aea3c0d6f5312d5b94a849d681b0c5f4cdaaaa21575f54e,
  0xb716ea88f3
       ]) (by decide +kernel))
       (br 151
        (chk 8 3 2 2 4 14 (p512 [
  0x1a068d3edfe13ecb3cd8e284ad0ef373ec1daf250cb48acf58231c50daa6590163cb515598f3136cb2cc9d5a87d966d5454e11ed7e3aca718b9b9d7154b56f0f,
  0x5276759013ad4b04066e9b22d6f1548606659debf0a19b84dad4e332e2aff15e7fa8a5989b38d453fd2d4249695a7f6099a5f87b1e63052da3c14a8c263efb0a,
  0x2e5762a274eb38cb731e3f2d09f38ca7818f34858257855606b73ccaf11f819e63b4ad42642c150cdc9b90347e0a4e4f36562a28d212428f92179cdd9a45596b,
  0x574cd1d5393cc2560614f034e98e31dc71f3
        ]) (by decide +kernel))
        (br 127
         (chk 7 3 2 2 5 13 (p512 [
  0xf186930af4cb34d51866a96e5d6da9aa867b212762decb0ad63986cda19332aebb2de7a1824ed9a9993b51d0cb738487a869d8fb32d3b4ccf62b2d1432de7b31,
  0x730ca993e61a873d14ecd27e1c75b2bb531c333186708c38796f6b276719ab571da40d6e9a91aa19b88ace4fb2067d90aaba6b374fc5451a70cee9e266a3a776,
  0xc
         ]) (by decide +kernel))
         (br 153
          (chk 8 4 2 2 5 15 (p512 [
  0x51e6aaab69b19aa70a72555661c0d153be3e3cca3c0cfba1881c7ce33567a384a8bcd5315654d3d60c0c57d152bd56a9bee6e47c9bc0d0528682a068d3bd4321,
  0x86771f20a668d54fc9a96770b0c9a9c22a30f38ea679aae3e3842edde70c3cfb989053cc7799679c3cfb9e85aece63b0cf32ee79c7cfb1aa63a2b47a1cb48a89,
  0x57b85436184b50c87a0b354548aa9a56b8487bbd820874d9f64dc8361d4d8e14ae11bc82a0335087d9d77438ee55d7753bcc534da4d4e19eb0d7640463d44a6b,
  0x768af9ea343066e5a8aed661ee110f3eebe7993758cc7a38cb1965dd8d1a2bb5928d3d70d0c4f9e6ef1435588aa0af357901206878e735284a694d4f5426b8ab,
  0x14aacbece31036694661cdd5b21eb5ab33d0af31d9a
          ]) (by decide +kernel))
          (br 150
           (chk 8 4 2 2 5 13 (p512 [
  0x6b584bb54406fab7aac2ed56ef1ab3f79877b16f3a398e27e50e2af320b47718bb2ae8aaac43bed0151ea64548ad0d05286101b79c76b18d6638e7ef352d6f1f,
  0x4efa98a19ded5176c718f5b79860e876f62d6b3179156d537d8fb65d1c3acf317e8754eae3ec3ecdf536b8f32cd531de24c9f2fccd65d0c5befe7dcc58f3b2b,
  0x9ab54cb93a20535ab92ef32becb19a6597ec72ceab8bb4256e61d4c17e6698263d4d564fbec50d664
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 22 (p512 [
  0x18c743bec2b91a5d8b32ece1acbccae8952ee124de2a2addee39dc7c30d534ea7e3cd0fc08bb4254b4fceb778b5c2454e135d52d3f1c6ef5b85d19c9d4fdc331,
  0x43a6cbb5b9e74710311b3f908ab2128aa0cef9e8c32f6ab9aeab9bd4dc62ece1554b0cd46098f372ba669374d61e8abcdf635ca31de25d37a194351aacb99d65,
  0x7b1558497b55cc36090f406a2ab1574055555cd44dcfc609152ad6b1ed6ea396b61cf45c5479ed2ea627e5760b214e43be7a5de6e16f6b84890ace0b430f7030,
  0x798908d79ea7f6b19a3367a30c35b045ae0a81cfe6e21f054e8ef5dbcd6e3acf310579a357f2736111ac71de80a0629cc375cdc8497e62cbf415aa40e6f3da39,
  0x2a88b530607370cd536722d7039ed3c57861cdc815a8c12ed433f06d205565a9865d93d1d65a95d674316b50e7a26f5d544aec3e6a809059f84b33455cd6729d,
  0x71de9b9c6d70d52ad8266a7c6aaec7dbce7b3b0c179cfc35cc6bb9369b8b31667f285d614eab1d6234aca6a82cf5576b0a8a1e60aae735b23c618414de9b3bd8,
  0xda967699a2355f3860602955aaeaa76d3b4cd63852aaced335aeabc3e862daa53b57f0df0f2aed721ea1a4c62df619663d0eda66a7c40d5a5a99af39b86ad5d3,
  0xa391aad19a659868928f9135c55af6ab88930d914e5d75314e5f96a6398655c61bad4aa1878b7d0d7f4e443d5a9e8ad6399af32bc4e4c7ad99a9eaa3537dcdc7,
  0xa5ce4112a53cccd2868652c5f94f8b53dab3d2aa6b8d7a99e61dc8b3b67206d55ab4a551c60a8eb520a5aa2479a8e51d4aa1a194716abf0c1294da9b286951e6,
  0x8d304a1a8ead0415694360955a8de4539e6619f6a1075bb48d1822a9aaad08bbaa2460976a1a18ed
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
   )
   (br 65
    (br 95
     (chk 8 4 2 2 5 15 (p512 [
  0xb46d3552250d1f46aac55a2ca72f2a2abe9b5b8c9a4283d4d5f23ea1ca45ba2f3122f3f4386badc9ba9eab16a9b4983398f1f4742bc3c29f778fa9c8757e6b03,
  0xb1219ba62948b52b4c722eab8784de1e8ab0dd65bd0c8f92952daa28647ce3a9abf2126e33cf43891f38cde4dd4338d032921e1579bd4543a9cc44da9d5615a2,
  0x1054dc96cc42d60a2ecab96a2b1f25a5dc9c2ecab6baf24b6635b22a2a53514b9bc3d86e
     ]) (by decide +kernel))
     (br 67
      (chk 9 4 2 2 4 20 (p512 [
  0x59de2accb2d6b7310cb5d9aea38a6996ab71d4c65987079693d3ac4cdae77aac4c5ae75aec559d75b8785292d5ab2c4cd2181ab6a1196eb18e6192d5bb8e0b17,
  0xa55d96a53bed032965d96a9b296b7176818a1b1e6aab878adaa6afa9693bee0eff28693adaa2945948a12dcc131c55aece3266b9ab6304b73fd424cd2f3d1c26,
  0x3075528eb47b0455ad42acf247b0d3b0f08fa52e13356a1828fa52b581821ed51cc8f56b3d762f69b56d864a597071439f95e3353d9689ebee4e8194b13e2b4,
  0x8f7532bf030ef56bcc4e5154b6a62b4a757e6675aeca99e6b52061b450ab5e627b1fa984fa848f57cbb99b04a694381976b723e47c6bd4e6675b0d562aca5bed,
  0x96e13e1c8defb0b727d5a469829b3bcd709b3ca858e3cc79a6ceb3ecb54085ad4cbb3ccd53ad860bb63becc320461bace613ead35ca73acbb142c3479332668f,
  0x613f6795627b3f4d9474fd2da1ccd1f7dc5475aa69a87dc7c2edf675a9e0a2b53d1475d9e64b58efb8a8a5d0c50d8e2ad76fb848fb485c72714e25a98a42cf5d,
  0x31d651cc338e12798e330c893843ce0671986ab16e5589e61d6ca3d2ca9aee0a09b8494f53212ab3cc55c0df654ca98cf7dc0c9492953937055ac7c63aa64cdc,
  0x29e3d94e286be99b053ee0677a033
      ]) (by decide +kernel))
      (br 139
       (br 130
        (chk 7 4 2 2 4 13 (p512 [
  0xe3ad3355d619e93d83a4f450c190a7a4866616190cdd4542452cf597431426b95b358c3459572aeab23aa1a068b1c849b0ce133cc11c2b3328afcf54538d229d,
  0x70659bc045366e56d3771871a3f21535433325b0711d9ba4e4de06a98a8cdcd5998a514654aecb7266a1718c1206968cea935c59c9c81add573d1333ac10b8e6,
  0x12d14754aa235cb0a9aa17187d236073
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 17 (p512 [
  0x54a8eb28656a02cb47c9990796a86bb176b75183ca7f211947f95765956679862ec6530dc6565d72d9888accca5a42207211e597370f390a5b5b0cb90cc61eb5,
  0xf9de658c31e68f9667795a33cd74b05f1ce8630cfacb23e15a572de962ce5aab196969c6bb9088d2a551151359db1f41c3599e6087d2cd96559435dc850125b1,
  0xa9459d613d79d2ce3186eb14b4f666cb9688acdcd53fc1dd5a6187f599e61e30ccf196548fe67cb4778cf27e6e4e9ff0f4a8eb1966796f2d51a5cad8a1709033,
  0x63a7a5799e38c484a5999c6bb2bc5da96b79693d1027f94a6791ea32424f11e9086baeccf32e7a2ecb716f518fcb5562b4a11764f87843d42bb2b52a8d0d63bc,
  0x2c311e7faec659fe9f87871aecb3196b49422865aa90eb38d772755a5426576639021f56e296b733e6e18ead2744c53d5d99e638bb998a965cb556a3090d2c8b,
  0xb40c3854a5db2c6183fd0cef55976a11373bcafd0ca190ab4758a9cf5317792d2ad533faccf30f0a96193e678bb2bc9f33cc32a65a2b43faa6b31968f2a43f9c,
  0xe95132ca2a962dd9e4cea721099c854a33cc14ecf65aab0ad4c8d52cd533fd4a2b4b34f8bb509370f39bab4d715a3298e2b6065d98679d0c5da849e2ecab176e,
  0x5bab298aba3bcb752a8b211521e74b5b9833d1de908779c2bb1aceb9993d55cc1ada39455e65b4ef16e5dcf5c72d23a194a10fe779e46b908a93bccf32cb79
        ]) (by decide +kernel))
       )
       (br 127
        (chk 8 4 2 1 4 17 (p512 [
  0x64f64e2a7375d53d8eb8c28ead659ae5b8ab2528aade6e4a52123a90d3d315ac0c2b59aa58cd5aa0e23b0f19ab58190f18f4b1accd6193d4c51d22a8ecdd9743,
  0x5c3ee42ad4a90f4dcfb17707a591547487a3a23b514d5863862a7921e8aa55363ec4f5f7154dd1d518a594690aae8e926c721e8e95e5a99a9f55ccc4d99628e6,
  0xb53d4c52127a4dcc790d4c948a14de4e4dd37150cb3353fa9947070ad4b493c55f661893c55424d4d530d9a4550f4b435a6ac3334485f696abe7a2ecc31535db,
  0x4
        ]) (by decide +kernel))
        (br 91
         (chk 7 3 2 2 4 13 (p512 [
  0x6183371fd474591f47487ddc8f9665f26e4de1e50b5c488f651a6e97031461469b455e6a594b35c8b26c67a8ccd456073f064c86b321e4150f474d79bd2de727,
  0x132a3136558bda6cab828e38a8c714e56a2ccd26c3354d82aae1ef326e539661579ec7d37828e3519092428785c41612a34d814735e7b6b82c7cf
         ]) (by decide +kernel))
         (br 147
          (chk 8 4 3 2 4 15 (p512 [
  0x6e1e5162b5f33d66a9aac4dd56a38a9aae424aa5a4b57663b8c13a47a8b3d48490b1df64548ad15d643c66d351d09bccc7f5ccde2d49528ccd40bcca1b3d569f,
  0xbc205e6c133c7d9d663bd8484a254bec4e9524854e52d21508fb1bca756857a1bcccf63860c849528d3d2d5de4850519a7da1e5aa0a6092464696a7a874d0a75,
  0x599439094a84c1477a6f0f0b382a1eb5a5bcc5d9c227a969c252a9a57b04c779bec2859e5984767e31b3c53a8e79a4d6a29c4994ecf51d453b5824a4f352bac2,
  0x10f20a87b3c304
          ]) (by decide +kernel))
          (br 138
           (chk 8 3 2 1 4 15 (p512 [
  0xbd5ea69508fbede69b84094b371de7dcb5563ed3ea31368fa8e1e4cd2561e5b4ef38433e3eaf23ec39b8fb9690f2f6afa86fb30ccb23e9b986e313670c0ea73d,
  0xf202448d23c9213bc9b0973a92671569022ad3f1c4814c88b2cd292b522cd13f47df687887957012459a206509f737182a6c3d2da3971384b8b3521243371219,
  0x22c65ab63855f81cdc57e6efb18663c7c7d8ab12655bec7db2ce330e6e2be3e26ce199d4c3cc57d4df73
           ]) (by decide +kernel))
           (br 148
            (chk 7 3 2 1 3 15 (p512 [
  0x18cf1bd871f475079fc1496870b3c4d9ae50b0e0e77a3b330f3509f64dc2bc7d1d558fb52d4359855c84a30a73558e8fcdd5a4c470c7c40b34cb1c265c856b03,
  0xeea277a86718a8bad871f0a19672124df7074746399e5aa0e2644e96a2d4b379b3ce318e539e671aac2cde69ea12c352e3e176fb47e8631c2849b67952a5a867,
  0x4d94ead2bc5584eb
            ]) (by decide +kernel))
            (br 142
             (chk 8 3 2 2 4 15 (p512 [
  0x6a99373acd7a59ab11f05998570b33799f051053ce1e9ba7235cf45d98ea38f905053d3d3d82ccc8f9974b818c76542635187c84abcf481a8c339ae4fc1686ab,
  0x2d4c538f2908c34d879b3cc38fa0e30ccb19f03a9ad42cca5878cf5a9034cd434dcb5a9c819e69b3ae0a0a5404596095257c14b39e8c72d5469d18681b8c486d,
  0x799668525a40d0747e0a51aa419e53c861ead13550d8679882b1d5231d4e31ccb568eb136c38fa0f371036798640cc341ccf8
             ]) (by decide +kernel))
             (br 152
              (chk 7 4 2 1 4 14 (p512 [
  0xf7da5a0cb075a83ed035599e96d440e65d67986e13be3f530fb284a963a026197f55c6d4dcab94ead31c28b361e9f859b3c51cf36aafb0f19f370eb87b0e3f35,
  0xf26ea199d31ccd4dcd398e9bcb61e7d8cf30d3731c9b9d70141ce38f90f3ee0618e50a6cfb4b475976ef243438493738c405871f43d6b4718e8390342499aad3,
  0x4dca19deabb3430ccf378ba175335dcc33cd3d709df1
              ]) (by decide +kernel))
              (br 153
               (chk 8 3 1 1 4 14 (p512 [
  0x327e63aa69a9c69b61c7c156539e7053366a176cf3ce7a4d4c798e9ca6c9ea72a16189ba7c7b41c6395331d361ed4231d5656d435dc14afaa73d1864fb365b0f,
  0x9eabc0d5613d87531321ae6f15d8214eb1b04b50fb609395ac0cbb678aad34e33cc90a6a5ad8e4156b032a701559212ef512eca340e0e41c3b8e183a84eb26ae,
  0xa1a72af8c733e7e57e9e2d47d5f4cd8192d3360f0509bd74ed60aea29c61b54bb83d1c8393920e5793696a0b5515ea12ed9e2
               ]) (by decide +kernel))
               (chk 9 4 2 2 5 17 (p512 [
  0x38cb9baaea9a0683d1ca899e83cfe420ce12d4f4f6a6ab26d471869c861cdd61a38ab30e9a4056aeb1562acb333d5b9a861cdc97a68b3a38ab30ccf4dbce3f43,
  0x7d0790cfc659869aa9a16705335aa55d3720a9aa55565c58e336a631cd51ab3d3b487a0281cdc5a89bb3d5f87a0683c1426ca17d9963ec296a280cdd5661d4c6,
  0x4f60a9ba1ef3212e331c54905a8a6b5361c7c9e8eb40e6a0b6fb4d90513677b044065ab57990742535618cf2949f18e60c244d95e7593716a60c15e638d0961c,
  0xe8e0b69b26e7f8287f3bc908b69b4ab05e620a90a5ae10f65797b2ee3795ea520682a65e629a6d2a6b355b042bd564cb34849f64147741d9ebb9e84b8eeb3157,
  0x39ba8e599219c92181976e12c62af0555850aac31accaf7d8c1759473ad773525a18f533aa722d831dedd69b678af23482aaeab4dc9916a59a6e4db3c9bada5f,
  0xb9e8839de5af16adb5447d4c3eed6b98569568b3bdd63ee9a385053ad511c34dad95b4f54724ea73796c3c183779b98e31ccd2d606a58bb7185d1bc9ca9d0315,
  0x3d4cc3272aba8e152c71da3eb0465952b530e6e51c51de67dcdeb64dcc3a784d5e661cdd4f57d56142ab33c2ad519bbecc3a98c31527794f9aaa6d51573ce6ea,
  0x9edac2d454b1eb63ccc7a5c1452c82b04b57997ba3c0ca3c1c9eaca50aae30454d75510de2b95b6b4e5f60ba53926ad4153967903a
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
    (br 147
     (br 95
      (chk 8 2 1 1 4 16 (p512 [
  0xe9da6d12671a644c8eb38ddf731773f17707a1a1cad880a3b0535b1575a968f95325ae315a8a92d80acc2b456936d629e52ab14e9ba871d8d89bd4cb5d0e1eb7,
  0xec95a7a622c5c642449d1d0f7d8e3538fb519d72f1d62631b96a1e318ab4548b9175899155cb5c62bc98aec60e8e9dbec9da2e8aa02e31f7074992d3b4a6a5a9,
  0xecbb38ced20271856bed4e455af471f638cfb599de6380ff054566e98bad1fa98e3bb89bc545392a8abeebe47c8fa635311559d7e36ab14b2ae86989c69ec5c5,
  0x6bb
      ]) (by decide +kernel))
      (br 90
       (chk 8 5 3 3 5 16 (p512 [
  0xc89f478c7456088f1158dcb50f6683d94e40c147dc84404513c90a57d02cd295562748ad152929d9eb3117588ab3ee422bcb73ee5e45c5b9624a9f76748576e3,
  0xfe4b68a52d051ce369515b215d88fbccad20a569da4550541d1796aed46a12a6474a70f74b8d95122f2d5768a1254a29e524e49d0ee53865a594f97c6d5310a4,
  0x4fbcd561f655a4c4760a7da2ac18d907252ada0e9fc1448531a8c3ca9c6d76a70aa29c7b798b726e799f6931e65b9ed824c52913177ac43691f0529aa72c23ed,
  0x8a8bb25a54913013ed2f3347d9762ecf3211d67dcc546ad20e3ec7d9ede65b99a2a6b713f1de6e98a4c2c63e7b7589bbacfb51879274c1414498e6fb27290902,
  0x75a8c8796796a42bb304839e65b99e3fc23dc241dfeabd2c7fc857646c39d5dd64dd01117a599b57236ff19afb23e7d9ff21558c4a5f5d58497d3529
       ]) (by decide +kernel))
       (br 113
        (chk 7 3 2 2 3 12 (p512 [
  0xaa2f2f09584a2eb12024a94a9c8b7609ab3d5093547cd5304a7a733d29eb155cb490a12484b11f6af2dc9094e50aad8246d3b146fb24d8e3ccb714aab3567b37,
  0xc113d5394d4a8a763982f32423cd8f3b13d799274714a2ac529573b6098f15182ff1474ed672873d848c18a8b731cd515d8
        ]) (by decide +kernel))
        (br 81
         (chk 7 3 1 1 4 14 (p512 [
  0x34dd2a3548124d4e3565e4fc792bd432ec9aaba31e62599761f67a26687093fd07908ad4145dbcd078f8c75145593e8f9665d8b1284eb9ed352918e5dd0e2afb,
  0x54a8a9b874dcab82a2b1f20235e3a35e2e2ad3d3bc67c765a8f86ba3b059b8ad224953bc4a576a18abac0ab9bbcd0782cccaf93150efe2044a50735b1caf9b8b,
  0x13d0ef9eaad0510950827dae56b1c8f2dd56414cf336773725a3
         ]) (by decide +kernel))
         (br 161
          (chk 8 3 2 2 4 18 (p512 [
  0x51aeed23a879aeb75594d4dc5e6032d8abac33562a585b52c8eaac2da961b556a18289f9bc6c9b94728ea2a555b5d99a51d8e2ec499ff4d09f2b58263ced56fb,
  0x668fadc3be3a43a2e4aa94779ae2cd9a4a9828155bcc1ccbb8790f2ce3e35c6ac3d01202b3242b0a7cf22dc6aa0a4b542a5aed1a2ccc14750133cb99766b966a,
  0x3d0558d472522cc77b1e1e285018285dc3c8ea5b010b72dcde962cc63c3c63a0a8d25e9e93d4a65a3060aa118e67cde763bcc72cd2d3350152c43c1463cdcc11,
  0x304d53
          ]) (by decide +kernel))
          (br 153
           (chk 7 3 2 1 4 12 (p512 [
  0xe28aa6bed8e678713b49d608c72761e5770f163b393e63c55176b8d719e6698f3726a8aa529d9fefb568bb4dc87ab4cf334b127a5899b6319a9d18e31b054eab,
  0xf47c6a9fe56c6ba3a9e94e79a8aec2261e47ca691a9eaed43053aca78b1d366241e4218282bce3e242c1334c7252af8abec11d6098ef319aff54d27371157da1,
  0x31d4
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 16 (p512 [
  0xed159ea6263a9ca7cdc18cad559470ff46d3e3b9ae56a543567aa75d83ec158e7314b0aed579956129255e655cf4b131ccd53ab64f5a157d2931d079dacec6fb,
  0x8a47d07668ab63cec9ca1e4f50f60cbca293153a362fa96bb0474f99a2f91b35446e9e8fb04cd4a8932eca147cc15398f475996729eab2ec354ab5d99a951622,
  0x59c568ee449af5b3885741c7735c7fa8e8a8b6ad4aaec1747753a9ecd0d7bfa7a53846ab5fe5593d29e5eaf4990f29aa294d60a965398ef327a968ebb0a96456,
  0x14e9b92659c6e76ab262558bb4c55a53d471ed4229e989562631b50a8abb3352a64d1b2acafaecc75389a88d1f27e6e485150c6839c2a71e64f676ab28e53d47,
  0x198cb467882a42c133487ac45bc56a60ede737759152028aacc8bbbc6395b5992b052028f91e5babf372028f9053366ea78d8b33bc59b068ecf41cd8266cdd1f,
  0x913e8f9b8552bc4b5debb4a863afacdc3c2de0aafa1e8adad4e3cc90a6ab30f356e7a2ce637d54ca98adaccd79ec149aa3e798ab9e7174a67aa990f2ccef47d0,
  0xcf50cb662284cf0a12c4c1278c13ba9c5b850a9ccf609ce6eeb14f52d394f5de23c4866b01829155fcb347c98bbc6b9633d968d747d0f0792c5de6ba849096e8,
  0x6398279a743d91f3bd4f5d8278cb5b41d1f45566536632d2033750c6c244d782a2a2761e35c35c39245668ec14a70c5d6d670f3be7a27a14f6b87bce3e0a9aec,
  0x4760a8786aa52bb304a717659c3e3f3b08f50a1e13f0543e773702665aa2d6d1f8091f4a880ad35b47d294251d4d4f256d1f16d3707b2ede68d538a2a0e8fd34,
  0xd54a63e29ca7b1e1e2531f9689e9bd5fb1aec848638b65dbbe1e8091d82d2c
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 70
      (br 91
       (chk 9 4 2 2 4 17 (p512 [
  0xd4e49c8e6ab09b819c7290ba26cab63a9440d5350d3635cfe360b6bc89fcdd2967a6ce32ade61567122af34043b9c70543c21e5a404a7828713bd631b52d771f,
  0xfe360ef1b35d260e72121ccd19e5da6c4f576a779c3ca194e54c5f60c2dbb4439625fc25361029b2ad4604e9b5ad4b3d8bf15a4dd7eab31c4892d4158e9b7192,
  0x24e7f1d8d894a7f1b1058da9703206a326e11c7346e52ab8bafc4d97621c89558a52ec294ee45cf45d8d535d5a3e9125097f433985f94f2f1aaa58189cbbd372,
  0x818f31fe9b9090335e3a10e5899b032ec84bbe374b2be244ad97853a032f52e3a4de425e5151c649cfc94a0296a2aad14394a2a910f64a4e649a062d53750d4f,
  0x69b35d42484818cd31e3631e3a9b45cd73e871a435b50c90a3b0323af31763e8bb4dca1b35371b449031424e929669325dc6c5dc754f051e64a5ae224a19ea86,
  0xb7fa8626ea12b4d779880a86bb1fe8ba029b9aa2ecd552a8450d379099aab8dcb41375293258d549fa8f438d86d19b212651d818af4a435b1cbb206405432ee3,
  0x1426698f030da63945335de6bc5c6b855b360671c547998f1d2aa978ab4bd8e5899b1b0a1719ae38cab143539e8b
       ]) (by decide +kernel))
       (br 90
        (chk 9 3 2 2 4 17 (p512 [
  0x549e3da4ceebb29e8fa021cc8da071d0ba4852fbcc3c2edf6e111d81bb470ab526206930931acbb2cac2b1385018b8709cc5d1bc56872264e1bcd0c58c0d0ebf,
  0x54545d639a0b1741c4792a8708f43a6c47956a78f95114aa71f6478ad26c951fe63238d68714b070a58f893296871744895086718ff1719e9f19e4489e4f9cc2,
  0x87a6c87a3643eb2b9d1e86538a59628ac6c2cc3c32e8e9fd0df627cef1f665a1c65d5c99a9e9e4fc999f6a310c2194694d0c254ae47a4c57d0f3ed2a569ce0e4,
  0x4a52c5969b0cb96a3e1e16279a8e9b15acf162cb7dc547595628cab538eb2ae8670855a9c3792187a029b0a72890339669c71f11735887aa887a971711765a1c,
  0xc9b13767b2c48512668cd33d2180aae730f286718ad15acb38e2e32e0640e7e26d8b50ccb8d967156cd196cf5c465ac4e1968558852c686cb0f267996a70f248,
  0x2e3a90a8acfa1c5c50eda52d430273c99b37aa8932ce77979aca9acb27c6595aa6ab2ab969214cc53a0ecf8e896bec792869b8ff4dcee405378bb2ea20ebafb3,
  0x1499d2e9e41cff9b94740c58946ffa185399703196ff1970767c74659c615acb33c6595a8f0a5658cb679f66e2028eb2c59d96938385654b8ea529b93756b2c3,
  0xab29d3ecd196bb94e0c63bb2dfe9b92d1365591253b3479996cf829010fb5694ecf2024a59b1b818cd10367c0428c9367ab4a3a7e0f2120241e961dcef12655c,
  0x9920a4b603394a4ad0ab79859808
        ]) (by decide +kernel))
        (br 95
         (chk 9 5 2 2 4 17 (p512 [
  0x6953172be4de2e54a05562641e529a78e6ab4e8bb0fb1b38c7189ca6977790e28f11f030e31ccb6de4692aa0238855488492462a47ab45581c92271baa75271d,
  0x5aed05723d0165aac71945a1c0d27171c653e368788f26ea9cec58c0ce3146244a9588a340ce34c9be2e5d4ad57ca911f23f3b2babeed132bb85981a03350cb7,
  0x5d23681deca386f589da733843a9224b55a57b2d0e11ea117b4e9c4cb12496a2aad2966ba1e5dbb45798e239ae48a05564b4a12ea41c576587335c915d95eb11,
  0x544ef14681e9cba2c503659c232caf0da8f1428b14258aece62d676ab4af2ec38cbe6b97622cbb3995eb10b12b596519762c5c680a642b686e131882b8d1b1da,
  0x715e5a90d1c1d4e196a42790c70fb219d953485f68198c36a0665cbc32c63c6e5a8f878709562c4ab6394f1b287031f690a5f0f1ad23cae57ab62a931da6a8af,
  0xf41d467b0ae15d624a5c2538e115a5d96270c1c82a6ec70af3527ea7a3881a02575594f2c4589e5014fe5e2b53f1e456c0cfb28ebb1970790818f1b2bced770c,
  0xccb769012024a5422cd348fa0223e1e7121229e028792502ab12f2ecab87a0e8f91b3bcfb102ab2368fcbdc621eb1ac41cabeab38c2852a4b95e55a1ce61571,
  0x8a57d459b8a79e91b43c1151b38d4d5f96901544aa9427d856932a7d4e1f212be6394f1b2428d8e64869e57880c85519dc7e6a5ed1f24239a2a286a7c851f56c,
  0x7d8b16590322dd67309a92c6b8da3e1b4e640d628ab8c319c638c7238cbe4b8de236e350daa32dda255011aca714e9b38e063542e9da971b4e73b053db4cd90a,
  0x52cfb28681c3d1b10f819c2a1a6c8a98e8db2c
         ]) (by decide +kernel))
         (br 87
          (chk 8 3 2 2 3 14 (p512 [
  0xf4dcd7848f32731f1e7216693754c9c8bb35c6bb36663366f5f32e2afb11f41d766699623ebb33ccb558cb11b6599eab2866e2ecab8bb4051ecb47c5db5e0b17,
  0x166bcc66a8ce38fc144399aa5a6e6789bb2cbb8d871cdd1b7faac53852b2d1f2449f35c21e3e53aee0a2c4cb2667313e81196a9c6c5dc7e0e3ccb394e83aed2,
  0x4d867c7cff5da0e6b9aa23ecd4b9972d0cd8384d2ec8909f659f45d9968f20ea18d85dc6c5dc1e3a08f26ca75d9
          ]) (by decide +kernel))
          (br 86
           (chk 9 4 3 2 6 16 (p512 [
  0x8bcc2949e4d9461443110c9b388aabb0fecf08bbcd8e5f13ea9508ab2772132cabac48fc5c4e5534a59667a428bbfdc24849712eab242484ff879c655aee032d,
  0x8e31d099a92643d1b45d96685217faacaa99658ae29922e8d9c638cff9090745c839362d8ea7fc858e9f1e655849e5487c85767fb54e2252712acef1171b1de3,
  0x7dd441fe512659645cff4a8cf32cff12e99144537901cc1d157d9c65b51b1f687c85a1a786f35c973ec7d12cba33c63b2d56595881e9260caeca331c79a5c3ed,
  0x4e24a5214ce9e146c79bd7c4858e4a9768d84d2569b432729493258491a6b2e2afb3222c8593c9122249922eef5d88b88d964ddfe0bac721e5d957573fca22ec,
  0x1af8e1ba884a0631e0f55429c483ada7f92f24cab8db2e524bd1f41cb08aa50cd48d8b6954a74593f5d48b6385b5dc867247cb13accf265370896399e51c90db,
  0x725ecb2ec4d58e9f86f1749a266838f485388bb4a93c9fa7615d070ce8499e3c977a51e9614cd0742a9c8d863c6d07aabfe422ac21d095892250b1cb0aec0df2,
  0x622c91f4742ba0f21384e24d6124860249429430ff405373185d4f92acb2a6bb19642922c70a1bfd9663a2e2b0f17631e869b8713fc9165899d65032663e0e2c,
  0x1c5631d4049ba6a08e8650d272105990a549ace5960a1438f33541d1d079405219a8de7f9c424ca22ab21244b232c9ab1c23f515a66abb2aa70a135938df429d,
  0xc1c8dac73363a84559fe25c913cc8b0d73bcf3558f345954908f58e29c9b2aa2ac754d4248da3e47d1d2acd44744a956373911f9aa3a29eeb335d9595442b255,
  0x2bf031432c63699a3ac747ccf1ae679294552165c5c58d96ff12f4a517484518ac51
           ]) (by decide +kernel))
           (br 93
            (chk 9 4 2 2 5 20 (p512 [
  0xadf687a84d53888da84d52ac43b5e0229438d622ea026bc14779af0f236559c42955667a845899e50956fb4a87d9e7771aa46c79799568704b18cef79d1d4f1f,
  0x36a11426a9c52a27e7fc6c90c3c87cf4a8947075382ad7d2d43d1b1424d9334852a65ac45894248a962afb18e6b890a84a5424a19e70f7789b43cd7147399362,
  0xa18d8a128e6850196a7b0f99c1c6b8a92368f264a51fe4ca259626c1a9371b1964dc3c14c83ada739084dc861ea11c6d5388a524283a660e74353e36b124251e,
  0x5394d6369ea848da2aa799c3c386668ba428d838b8d1b5594f1014f5ae53ccc9aa4253e36cb87bfc8ba1e24c4f9269b29c4d89b51d270f12643d4b45e8650ebe,
  0x65094eab32cd59e847cb4ada871b22ecb808ef4747794f1b126cb1e63ce366ad1c7794f53a789323c2c51e3b8a944b5c8d98e9b16245e022c4e28aa54b4ab256,
  0xe4752127ac3a96cb242a135e862a55112ad732cef96c5c0ee5494a9327c388e71b6581dce658bbcd7508cb284874488f46d1721cd722ecb4a8c746c954d8479e,
  0xa750d470a18aa032d071a7f339e9a
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 18 (p512 [
  0xf9d49687317ca31da81428ee26c731f5161364589b3bc3d0567c74e20fa9911b3fe1e8b12d879fc389332121e6bc542acff87a7e798fb3cca74b8973fb3d2ab1,
  0x6695d02f315631c7718e67a149722d4e508cf385364b49ab342fa14559324d9cc8b65c3c11d8e6693623ce111ccd25845946e137899214a3658fb43c7d22c777,
  0x7997447a9b0f0a197ca779a1ecf5092d33432ce396c5c638c796c5481cd41cd8e11c731c839b1c669f67095d263eccf264cd2e9214552d3346699ea2ccc9ba5a,
  0x22b099aa28798eb617d98d4f61f4d1896594e29a597d9741cd36519610970543d9643d9e993e86b9e76d11e1d46f519174d146359562ba0e852067d89ba5b4d,
  0xce31c29b1292529ba6b515c515658cb2ae9e25ecb33dc34d22e9ea6a8fa2a196d719ef34d89b32cee12670a6ce3a6924498973ec5192ca547974b222acd27b05,
  0xe2047f16142933051ae48bec266ea42c3d4e05f428a545584585e68f0ab8ea2e1f655aa48b24435d0f5393629bcac2cb11e4d4872454e06a75264914db3c9a3b,
  0x2305139b0c854e5488ba3ea30a39cc8436a670504f21ccea550890ce465d34d51467128512ab049265961f682b5ec277849264814d84c852b090ecb0924ca6ce,
  0x9cb3596799430f146414bec852d43d3e6abec1f5e649897c14cd65891719ec0b2a5274d7236274a5879ff4310f6694afb09d4399f1f4d884a2a710e2708e1529,
  0x11735ce32424fd46718f338e5aa10753cef271870a9c5f5084f8d449294fb050
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 90
       (br 148
        (chk 8 3 2 2 4 15 (p512 [
  0xe3e8b23c95220efb2ec8dafc8b97ea97085b2a496db4798e35f9533750ab483881d2d37658ff12d4e14f1b474a923e5fb848da855a52d1d1f70747d764762f31,
  0x151515eb6acd9a51d9e53bcc1891f589c2486c22fcb314a5fdb442936cb2caec3ce96384a97d89d22a8bcb505b6852e2e82a4267bce6e2dd372a54e45d7ea116,
  0x6e813849bada76c8467c7c1884b589c220658d35393e93724258a9a556a24ddc27f081b6adcb68921f69a5550a9b2cc7452d055988fa870545536027d863e8dc,
  0x22a549
        ]) (by decide +kernel))
        (br 152
         (chk 9 4 2 2 5 18 (p512 [
  0x59dee346d0f20671a3a584cb375fc5c8fa9647df65b9d614787a0f2d1c659c74588b125c6c879c659c5d865ec83a071d2b71746c8fa3a1de6e8dc3ca8a9d7e9d,
  0x8d47a28cb3bc718932648f778a9659561875f2ad2abb0ff9b92a77a7c2edc238cfe38d6ead968ab1de3fd514992ecb2b4a12ae99a02a38cba8a3ca1a36b38786,
  0xa70da8f9de873c93319ec793e59a765dc3c5bbac7fb8c5dbbc43a6efb968c321cbb1ecff10f4dea277a9c40ea6b78daac8e8cd1e55114265cc88ec85fe19b015,
  0x602879534bd262fcffaf10f2fe027b1035fa1e5da9c53bfe36b72a2294ed16f4d54d038f887a3f5158c8793653a06b18e82b61e8092147ccf3711d47ea2779c2,
  0x85d97e6595361c1d7714e9f10f53cbe3611b43e66a9aeca340c46d034da86cb7f8fb40c968a73fe9a97c6e8a8726e8f89fcdd4b819d64b5038788543c8ec0c33,
  0x3d96a78dbfc668f6679c226ecf29602147b1aa28dcde1e29b5150dff2f1866799a41d0327661bfce3908a738d3733e3a19b0714eff4bd3730e369f1524d9de87,
  0x71d43cfecf1c641d0fa890f21e9dd452643d9e3ed6151461c6dc27b1329689dcb4bb4ccc35361e819431329baa24dd436597658a6c65a065daa63a26cbb30c4,
  0xa304ebb19a5d93727e643bce12ba9c319c3471078fa0641d038e9578793754e36c31f683ac23ee6ea29372
         ]) (by decide +kernel))
         (br 151
          (chk 9 5 3 3 5 18 (p512 [
  0xde368ad3c4cc7caa8f326cdd9b391156693a3fe5a7090367881b34c151c63e368bcb451c553e1f66099f2145d15798f340c9baaaa99373ed9a65c6c67c567345,
  0x42b72bc952ccfa26c4dbcceb4384f8c6f338c5553eb32dcfe38c4facca77790328c81adc4ea6e7f6789325a8d84f28d3643a94cf3bd9646c5b881aa99f010ef2,
  0x87a362b4c18bcb66e32c609971b475fe50d1f3ccc89964d23ea19e465a3e53c753fa6d442dabe4c899709534a89b10513d365b9ec70a54ee2ccb7408e10d6759,
  0x1968fc755f23b2d8b8cd33de60ef2d52cadd4c1f4b347e02798778ec15178d95b29d477d93b4cc7d93a54d0d558790f20282e2caeaab5f1f671abc3060a384a9,
  0x65ba8f5317e7dcfe37551828fa8667937808852b4aee5456914a5aa865d0cefa3d84aa9158f9f63051740cfb7188ea870f46d039b8aecdcf3b09fe82d34718e3,
  0xba964dd4b8ea7f6d45687591967d9013ec40532bf32dc65b5010f38e94a65e4432d33812bc52e4296d666e474719f66599b217f857cf3b79372de9699a8f2127,
  0xf943878cfa3b2cb326efb18267bcc589e67d8b75f9964fb8ca58476034b4ee3e7d879db5534ecae8a9db55796a3b0f11303237019b880cdd2d183153ee9e21e9,
  0xbf136c126e7
          ]) (by decide +kernel))
          (br 142
           (chk 9 3 2 2 5 18 (p512 [
  0x991757d564d99ecba1cec67996549c22365dddc65d2e42304e114f1b41c3fecf2126683a8e6e46c4f22aaecdc2ef6fb6d2c1ca0eabc1432e067fa8e865463f39,
  0xa4b7d2c8da0653afe9e1713051ecb3ccc1a965191bb4d54a6d9ccf9b9712a671aecbf33e3e203515c49ba02ab10368c9b49afcaba8e83aec3ccfecf14719c974,
  0x9e1968b9e73710796a748babe9fc6c46e5affa1896b2ce12ce3fe868fa6e674b1465f8b127e9951d53384cf27e0e46d0715a2ed4e67a02e124296bbc5891b65a,
  0xcdc6194665d0c80aec4dd865dc7d365e4891f426f1743d5634a06cb13265ab45da9d533320e41e7e2a44d9530f117b6c6ce13ce6e28d2d8f83b93faa9671b40e,
  0x69b2b28288f5557f1b9baa245c30cbb3feab1b3cd67908eb485370bf27e431b202ac912a8a429ba1cfc2acbb538a1c5c37aed0f778ac91b566aab3996779c287,
  0xc5595897f1ba682c96727d2128d869b2b475b3c4da36a6882bf1de8da2ecba191538d435344da86ff41d1f22aa39030fa9cdc41517719fe406a62dcef1e68a9d,
  0x5aa654451c04ef8f901203473be362a71b658a37f85f3be0f4321e2c70f798619e490ac6362dc935f860e42b48bf5651f1ba384857baa87747c6e9e4151711e5,
  0x5993e54eab1b29e8fa2ee30ef5
           ]) (by decide +kernel))
           (br 162
            (chk 8 3 2 1 4 15 (p512 [
  0xf3862aa5ccc4f8b327cbb28e2fd6e4dd691dca7d4d8251d714dd330114f32e8e5bbfe363bce311ef38b91b1f65487dc6d3677a7c5897ea5aa251e428baee0f2d,
  0xdaaa5b54da59da3ec3ce0b394543bc04ed2023362a4554e9f9b83ccfb669db219f89baaa77b34ed139a69db692ab539d87096f054ec6c3360a1634719afb146e,
  0x579f6aa9552bd9a40ddb370cd3b6d65dcec3ccfb669db3f29eb094ec1879b347d7
            ]) (by decide +kernel))
            (br 156
             (chk 9 3 2 2 5 16 (p512 [
  0x12a4b2a0a7fc6e8621f154854b77ccc4b537484c267921b089bb3e96454cf7d9c6254cd41c879f6518cf2eece66c569a2ac9521c8da96a6aec3ed56cd33e771f,
  0x3505908cd52d552cacec854da9c1c4d8a7aab5d3b6068390554866cdce18a9373fc5594e659053febea9105a6b863619b051c3158789b93aa7c16a2384415372,
  0x80b34b69829bc854b879153352116ea3d4c87ced058d91551ca38ca8ac6e061fc8aa6d7752ca5c6dff430fb9b8619eca6a9c59971658ed5dd2c619364cb36363,
  0xef659665ba059b1b26e2beba11b9bdfccfa38e346ca17f8fb2ba768e357cdc2cb55669db1ba98b09f6a5d3e763ec77a6e7dc6d059fc848a8599964dc1454d37,
  0x1e61e75b9b9fe137374eea613654a54cd7dc3c96a024066e22a80d3d0e56c53d6e5d9ec3fa02a79965da9e0a51cb727eb68cb37a592d2034b29cfbaa85994e89,
  0x4a99aff
             ]) (by decide +kernel))
             (br 168
              (chk 8 3 2 2 5 16 (p512 [
  0x323627d0307a6828a0e7b4dc9ba8e83a1f571c67097e2acf34d8bf5bb063e08ca3c7cb38ab2de3f17534fb1c21564f95cb7c5947af84f99c3c4fa3654c1d5b2d,
  0xa02405c25b83b92a59c6c1c241c5947af84a8ee9b99c3ca191b59a7c4f91b59bcc5f9334d90f414fefb2763b57d4f89f2ccff072ce83c5d823cd0f46c7fa1f4,
  0x3f971da65a94569175950554866c15072b5473fced4dccc3c8b3b293753cff768c12fcfa3fd1b3ed6566cecb2ada52cfb5691776cfc6799a52d54146595889f4,
  0xad3b43eebe829e69b3845768654df662e
              ]) (by decide +kernel))
              (br 153
               (chk 7 3 2 2 4 11 (p512 [
  0x114240576e196aa451d37335365a4b4d1d4d969151f626d835d28f2d55643431d67199aa588f10f9b92e93202876594e1972d484e351845ebe5661f2d52d76ef,
  0x4de3687cb4ad95559e6e4ddf72121e1f4a722eaaab2ad9094d675691862c97680a6c33e6e80ab65ae106a5655a768fbae9691972145cb
               ]) (by decide +kernel))
               (chk 9 3 2 2 6 20 (p512 [
  0x88b9768abcceb8f9157d870983173ed5b591d683da65a45c80a6e829472b6ab1b3fc79cecaaa5a41cff5485d99536fb07fd549f569055565a2b52da1b8e433f,
  0xe13be6f2125b151752a6518b654d7643438b8e150c669da1f69b2a4efaec85558fcec7d8c127e6e29682a2b373bd013fd431dea1d3451d538fa767dd548fc1c6,
  0x4f8709de799e6ce3bd4226ca97d87da6ca132d4b3722a1273754e1e305ff5b1377699a585530fb60cdc3c91c81b8eba8d855aa70f96d0e42081285de70cdc4b4,
  0xd375f877cdcabd4eb25c501bcc3c53d43598bb4f84fdc66ea9c6c40686af9c232e1e8dbfc3bc8727e367d93a7fc1e5a46c5da5aae94aa90fbaea5aa9a36e1126,
  0xfa6c7e8647ca9b5b5516ea38ab4063ebb45c8d9fea19f68fa02ad16628e2e80bce96167472db55534a5bbcaabecb4a9a7f88ddc5217dd0e0f2d14309532d6254,
  0x9a8e8d9e62b4cf285c2fb9b94754ca9d554d115a697f5a515a39692d2b8db515a9c6ca3a4251d795361e8abec58953535018794d5a636ff2bad599e1c771a990,
  0xb5f654e2e19aef23c4fa3e9b15627d176197f1dd9a5fc6c1754d2b49f8d856a9b1bad8c155b8c7795a71b2cb39de6255fa6877c3d01aabac55d598790171d4ca,
  0x5e3842b536559c626d96156ad7db0471abea721061ad22da7b309152baccb68bf5bd4ca7a7e365a56f2da75d4d3a0c64fc051f718a7d4dfe2aa23e5f7090f54d,
  0x2c4bf1831f43c15665b055f8ba9e3047d3342376d5769717acaaa55446d825f9977f196cfa3811aaa53c6cacbed
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
       )
       (br 91
        (br 95
         (chk 8 5 3 3 4 15 (p512 [
  0x2f6b4e871535525a5324d13b292d62749926a522862aad9682cefa913352d1eca999a96a3b5514e47e068ea2f299889317c8faca9b316e30f6eb22ab6b0e7f1b,
  0x4419c99bd8e75330d774d87b4ddc71f1322655a51ca6a974f9485694794d362a53c3ecdca5ca63a48497a2a94a468a57c474e64d4a6860ee9d3347b1ab551452,
  0x6e55439cdcab968a9cdd5526ea9cf49b9424ed0e5e18c9bcbd479893d2aa9ea2b2f13b1d26e9eacb431569b9372ad4331cc6070f09ea1c7350d56619664747d2,
  0x988ad202b1c565e9f8404913f89d40cdd564dc6ba0282c84978ab9bc55164a44ed0c5395b552ae3a2032f203214fc4ec75364bc9796590cde970309d2b4a1c86,
  0x9bdec6b09790986
         ]) (by decide +kernel))
         (br 75
          (chk 7 3 2 2 3 11 (p512 [
  0xc28f1d4846d819037fa6c3355a4f4e382866bce5a3d97b0c1829576b0db0320640e3b434d937a5c7c3cc75a85de8fa065688b26ef32cd033bc15a3aa5c7d370f,
  0x1d656c5c4c49bc0e2e3d9562c55ae313d4b4ef4c5018bac
          ]) (by decide +kernel))
          (chk 9 5 3 2 5 17 (p512 [
  0x658c9099b4321c778b335e7a35cb398c5c31ed6948a12cd4a2059a204ef4d838b354b4855af30bb79915a985da262ee33fcb496956942598cd21cefa9c6e5aab,
  0x9b151ae599534748ec14f39099a8fce49c8c1294d59099a3cccd8fcf43695a1671766cc4a5a3e485173fe7a45d1f98a1e1e0b3aa943535a53129ea2a87054de3,
  0x409c653ca642518c10da60b8ccd35e2e29ce37f89b27af31ace31c650a8e3e1664d94f03206334cf28e428ecdd3909ba87034863f29828f320a26e0679c84cd1,
  0x443b54ff529773d8792f09b81c7c35cf39ea6252e9b17206ff06d6190363c548f9373bcb347ce38b92f8a9fe45cff8dcb4a2ada52e7a52d1b4ec1652a10a7334,
  0x7211822db214163614a878f93b39101528a52ee0a0850e554bb295632d13975a061cc599d70129d4b2f1fe3cd4a30cc72ecff588a5978a54387f2ee373110a30,
  0xb4148b9054253638cf6a5dac26e6e4ddc6305e6a51c6414a3a0abdbcd034d91751eb614737a5cfc9ca7ea58c794b2f4fd4d3baa71b27a15a891ee5abb8f84c98,
  0x5d4a1019caba30d4a7d14e2947d909b49ca7480cf60a26e4c5de59861cdcc77986b2edc71722eff25e2b5627f976308c12c4ff528871dea52ecb1a9c6e5a56d4,
  0x38a031f48a6c79a0630c61a9499718995b47b294914d84e94b01265668923656945073758d64dcbca34f6d60eb1ae2f2129ab4c6e7e1872138490bcc30e4298c,
  0x1ec81b0ce30e33d880a1480a2e7a2763e4f5014cacca38779b8e3818b340ce39782d9873787823102708e6658f87113a52a04f61e74733c5db8cd70e6
          ]) (by decide +kernel))
         )
        )
        (br 95
         (br 151
          (chk 8 3 2 2 5 14 (p512 [
  0x99379ac6c8d8c694887d1c9758becfe3b45556259a5b1b7782fc0c87b2d36931f632d52778fb46dc235d47237094547da36e14a99a76931204c72a6e13b61e7b,
  0xdf5520b4723e8d92281a2eb171a1c3ed626a94615cb6a29453b5963eccba787da0682c844395e9bc6cc1c74414cb909038e98e6a1432e8e70338c2aa3cac4eea,
  0x4f63a8b35caf5891b38d034c9bc545aa6588b5890f1fc58c0c8188dd1eb680b2c7da0698baea640c7d9cc992b6eb3848aa8ecba18eb2f70350c53b2d360ad3f9,
  0x35435a2c264d6cb2cc2c516e3202254
          ]) (by decide +kernel))
          (br 139
           (chk 8 3 2 1 5 13 (p512 [
  0xe2d337b09370c39bcb51d548cd156a6c7455ab2475153c91d4551f37a18e330ca8d2c57987374ee7e50e524b4a9a6e878cd474cb99137a6a8a912a28ed66631b,
  0x4e8654b064dc5597b1ce6eef4149bd0c2ac8ea9719054756915687a962ac8b25e6eef11e38d56a96581e48b23d62519f4ad70cec77959514ef08f285c277e766,
  0xb18be39cdcb1778c30b196d1d0313a8154b8ce10e356e6e878ab3f976619de43c87a3a47586bbcdc246fb310c3a5ca59619490c1479515155a5c3430f211e3fa,
  0x13754c9bd2c59a2c8fa529fa62186cb3b66ea91025ed56499862ac
           ]) (by decide +kernel))
           (br 67
            (chk 8 4 3 2 4 14 (p512 [
  0xb29d561d58623690cec8acfe0650d3b2772129d7d0cad514390c0c9d9765b5214d68e2ad4f1b236c38781fc61a9a869684ea5a39ac6771b48450dc24db0e0e93,
  0x8fb2cb432ec35cfb50e430346c2c48f388ab2ecfe2adde739d8a3ade8ad4c90d2c54e3f03153a3c6d870f14f4d6a6809c6566862eca398e77a7eb19d9554ecb,
  0x992ac71a06a3a9e761430161c6ca193d8f894a3fa14848da069b9d8492642c63675cb58715058c0cbb266362aa4c6031b35d4361c1c2b4a6a5a8dace6d9a8414,
  0x20b571f62b60680880d4c80aeeeb50c82b8d863ec71c254b4fd019dc7c53e06af95f53877b8c7340c
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 16 (p512 [
  0x2ab321e9fd4e367dcec22ea643d377093665b0e0e26e6b91d83a1f3b5dcc326eb59378da1e43d3f46e3b3526e12e47491398ba579daef430d737aee39a6e0693,
  0x3731d967d863b2cfb2de7d98e8e2aca728e5594efba995c50996c32a6a5dde1e2a6598b3968e19fa6f1b3bc56637431378eac2a9a8a84a520f2b11aabb155779,
  0x432745f0a2385378a8b3356034725a32cb33e89b6689bc1455c053ac70ef9d89ba3a9c80a6ec31de364eccb46c6589e4c4fb538cb1fc632cd2f4718e2997612f,
  0xa192150d09455c61fc3da6aaf2529aa3ca1858a2b4f50e5a9a99d3f08fab72d38583a3a625567e25b47476870716bb6a2ac1a7eafa07373068eada778db0c3bd,
  0xca94d63e9f9514f455a7a26d6bb6c7d454a44569a94929af839c7d15a9cdc4deaeb595353e3e23e9d8ea533504edb63a4da2b3f819150ae7328ecb0eec7c7d07,
  0xbaee4dc0c3f88fcd4aebbbeea70f115af8ae3794f26c6f57e0612c9b29850e770326a37943afad7699b8a78ef2ba6e819cd4f1b2624095754e6e4dd314869651,
  0xf12947e06709de7dc5457e9e414e34dd4b4ee3e77c74639219b89b873a995d773863e779f7431668184552118c0c7b14c1ed2a489ccae0e69095d774b418f432,
  0x4dc4d66ead3ecbb8de9ea6e554a8ab6064dd5180937a59053ec4dc26771
            ]) (by decide +kernel))
           )
          )
         )
         (br 155
          (br 87
           (chk 7 2 1 1 4 14 (p512 [
  0xe4e5564150738d3e157098f95f2bf534a62afb13e1c28aa55214d5865896d197174bc9f13e2da3961dfc759c64999bab828e37d89d2554b55414d877f3ed571b,
  0x30c4b95261aa3170a93ae2e77a0e1478baaa47c14eb3bd967fccc509158fa5e65a0ae30c3a99d66699e244eb3be2e187337faac60894ab59e54df
           ]) (by decide +kernel))
           (br 83
            (chk 8 3 2 2 4 17 (p512 [
  0x351c7cb699a2c49915c609968799a1ccc14ed0f9a887cecfe9f0cd3887d19a65ac536933c8931263fb04b15089b4d49ab1c4d49f79a675f0e618caeafced571b,
  0x686098e66a42fbaf897d34a12adc3151d64d98e22c9b3accb4b8998f279c3d07828cb31ccf3fd571d018cf3588d240a6d9e4cc849356398247bec2bc0cf3558f,
  0x24cfb3acf35308b26d8263bce1e0fec131ca950881ac4c73045692a45902630c19a89ab04da3ce66afa6c79aeeaf9fc18eaa9e8f282b8481bfd5721196608ad3,
  0x20636ada66a0e40d073fc24cf22b59e668cf3cd2eb115a9e9e629505194974d89f3fb047185d4d481295e66799ac77d8ff31cfb25c384a94b8c131cf29318e
            ]) (by decide +kernel))
            (br 81
             (chk 8 3 2 2 4 14 (p512 [
  0x6951334c78fa06a93866619aa91fc6598670c5445d9671c841aec32b68671c75feab13627d962c466aac96a7d8e0f52d2855a839fe3ce3e156c73347f26e2afb,
  0xf863986b18aa84569c638cb68d766aa4848ad90a534315aef8b89d35c1bccfc5932b131e3e31c4989966a5b433862a30cc732cef18663c7e3a18665c5ce32a29,
  0x4d8fec3117475968f9c66f09b32d8654a5d4b0506bb84ad33c7f5887d354ad549de0d73e95ab120e7f95a67cfc31cc3589529eca6422d630caf8b19e61ccc998,
  0x424619e71f1865895b1722e77c544ed970709b61bfc26d3a1fcfa4751738c9b47c913789b4b92147c45d9671404218c7659c658a5d5232c
             ]) (by decide +kernel))
             (br 79
              (chk 9 3 2 1 4 15 (p512 [
  0xfc86661fe7dcb53d121a1c5ca19c690cee2a2128bd7d3331c63e0c3ecc1569db212544e9f705136cd8d899c5d013fc45d96cf266609ae6399f6913a7fcf63aab,
  0x8e9b8abec26ccd3bccb168cf988cb3352a1b4678cb33df735063d0df6659c73b3fc879f69dcf64225ae31fc65b3cb59e76925a79cf62e53431cff30d531722e7,
  0x9f91ea154c145895a2c4cb6795263897b2c9b304738d87fb2ccf12e1fecb26ccf56a7a3fcfab12063fc6365a947faa43e96d60e769ab1e422c490a367f266679,
  0x50962a918246d21b093527493388931964dc0c4db8cde4b8cf508c11dd610de4a91e50879285624f1964ec8b90a3b571426ba454a10263986cb0a565a5c1f4d5,
  0xd96b11e640ce326d2f3858e6196915a608814bb2cf330c45cf3619633d878718e3b4b1c24dfe4098e3852e9cb2c65a1e4d942c396a9412d0f639864848bb0c4f,
  0xf338c1e58e9799ea119e9992e31de61de070f21e3bc25dae9326c5092e81798a17189341c83c0c8ba7a8acc
              ]) (by decide +kernel))
              (br 85
               (chk 9 4 2 2 5 19 (p512 [
  0x3d367196267a767b1d16261a729a8cd2c666968b18e8e34cc38b36fe45ca1a2ecb25d9e4cd21162a1917157d9034758b5ad4b22f3325a6b91d45ed6b0ac67aff,
  0x3c45e0c9645c659334ec6a8bac6d245d1f21e4ce3ec331c60b2ea62c4658ae63c3c65c5d9e5ecc1b2c8f196568d41bd5945501aada63657cef2a443d3647a944,
  0x5f12a58da5864149d8ae4b11c9da074345d310aaab52d5892b69122a6bed9645c473ec56b34879f69cb2c82a2e52c95b4b0d1f1b302c6a2e50ce182882b0c659,
  0x32c43d9e7da6cef4a9214b5c2134cd1de70dac66982931864aa967b15162bf89b7d8fb1f6ad26cfe4153b45c485f64dd7c7d93733638afb1c3cd8efb2559a1bd,
  0x8d714ac31de5499acb29a96ac454cf62f2924219d3219b294b521af876d9c819ae499dacd11657df721a19de2c52129a9ca435f2424861e4b60233673433bea6,
  0x7cb54db68a8aa4ef19954a9a77cc75e0e23fb349548860b8ccb3be8a14a66aa4ef1de87b2e7b170f34f5369c9c6126ad4f4cf415f640d3935c31881c5ac4c78f,
  0x18ad11d7b6794338e76136bb8af031092391e2058266bec5698644b8ea631699bed8f1f2ba968cb67ad218ed743c65b3d693cc9e54ccf09667d65513cc79aa27,
  0xad7d90343c798f3879f7359e8a135cc310150d369e9969cc0cb0982b59512a36d56a72fb20757a98cf1014e6075399c844089b2b481609de26d6734eb5aef3d6,
  0x59d5333c4db34619e69dcf4ad2544d951a79c2b11de7d98ecb1963294dc1a8733196638c78793b3ad9e136b1254639832d2766d1e654676
               ]) (by decide +kernel))
               (br 84
                (chk 7 3 1 1 4 14 (p512 [
  0xeb2c61997173fc8fb8e5a0cac318649b2cb111f61926e32460a9721e19a5692e936598efb070a75262546b20b55136459214b51f9c9af3f2068fa2f296195aa1,
  0x8e35db47d66419586498879c51e44b2c33495136759973d6195a26d8e10f61962f341c2561e8
                ]) (by decide +kernel))
                (chk 9 4 3 2 4 18 (p512 [
  0xde449e4968fa95618b0b0c931cd629b12e31c13cde3292ecb49b843ccc1638e30d7af8da184de449944d8e557619fe0a40d0526715090a36e149b2c9ab1df6a5,
  0x370f2522a7655ee423ce7a44962a161861a6cc718261a4c33cf445936770ad49a5e4d986126e126cc396a5d9632c71a3ec32c45093a47de609383a3e77196bb8,
  0x4b9167fbec4993626c4da5d9e25dc32d65ab448542878a149843d1b779623fa128b0a1819c61427d23ce358a4c38542459c7176388bbcd333ac3f8f316d79a5d,
  0x32d211ae9312da1c55077fbec455360967f9154cd0720e799dc3fa559e9b1f6c704b79a2d626a84ab3d321c224297a128abeceb67b05263fcc725c9338499915,
  0x450e668ea75c72d0ea4895f20eafd4d4330260ccce62994265887a2acb498af9329b38c82b5c937988b54c4b8cb4cabf211e71f2424dabf159d833d329b32e5e,
  0x782aa6317511871f45dd630c82b2e863fc8bd2d5b136eb22e83b2e6608b9e61e8eb2c4d9d6a18d849c141f5c23f99ea104f459c29fa6de6142459c43893665a5,
  0xca48a6c8538d2e196931ae90b0c90b3c9a902974ac1430cc74e8fa54c9531d3b3adae0b6c33accf19e63a2c3b47d61a6e1e5f55729a8fca5211c33d79a846691,
  0x3697040bcd3665a2e6186599c40a3c979dd263cccb30c83a4cfe196cd2151d38d161961f5869da5e9b264245c2b6a6a932a2389367f1224293a8b3791d0cd204,
  0x2646093a409de9b23a8387d274c6408ef2ca4c46d21215967798e770ff335962058626d3a679fc4d9da42a2c619de22b3341d
                ]) (by decide +kernel))
               )
              )
             )
            )
           )
          )
          (br 161
           (br 125
            (chk 8 4 2 2 5 15 (p512 [
  0x10ab23d8ea11fe2ee1e566367f0b187a6d0e2424a5633b5647fa1e7f1334861e9b4b851ca4cd4f5215644aa3681a6e7e54c66a5b3919aa6a5b33133b0ca68f15,
  0xeb1304a68ad58850cb53eacaec7fab266b1e8f1b0bb3047fa5247ac4e21c694cecfe1f4651625193eff10a66a04af99a909fc7fa6d8e24248ab4a9a52409feb,
  0x27db4799825d99e5f0f35d99e955086b98e52dbc1768731ce24ad4d350c727b5357e1e8290599d3d57210319366593ec77f87f8ff3193981b1d5626a948499e5,
  0x428bb7189b4098e2ecc7548c7304bb5293b51832cc73eac41f596449364aa949da8c2950e1744b4a49ead3c8cf5149ab1ce31096b90e4999e654b8ade0c6521e,
  0x59ccb31ccd0937f8459c58eb11356598ea516231ccb4b942a918ebb0c13353623d763358f5327a1d56233495a6a6a56d3d5444f18f6da9aac
            ]) (by decide +kernel))
            (br 165
             (chk 7 3 2 2 4 15 (p512 [
  0x9b54c79aa3ea68d732c65b1c9d8e8769ab3d31e2e2ac5741d178d84da06439e6c73565f0f18e8f99e97a121671d425e683cb446d86658b11e4afc6c8ec5e1eff,
  0x11d304b32ac1aaa2c06669fc5c9fbad072be8bc6cf31173cd665b63e4a5963acf36bcbc59ccf35c5
             ]) (by decide +kernel))
             (br 130
              (chk 8 3 2 2 6 19 (p512 [
  0xd48465a249f176a1548cb47d330e39d997211871d19632d523faad2e20250c853d46cab15980cce8b1707f36228e61cb61e9b8da6607796a9b1b177335092f07,
  0x6091c95a8a452e274a3acc4e94ac14a5432f11d574d5908cb4ce7a1969328ce238cb3176893f87d2669787184cf54d50860a04669829304d304b3336767f5591,
  0xa9acccb878b3304a18d90f5d887a36b110ebb99822536f333cc3a1ebb8fd1c4e9aa4c8e3498914f90f21ecb5b56243cc1528d7518b10cd2cd62658a52cd82650,
  0x99e9b4b89b1564dbccbb05d619e6e3438f361e771f14f96a065b50338ab665ca4719362c5964a84a8c6ab8f88eaacd587ccc4f9762ec9fcc8ab48c6c8e89e8ce,
  0x1271d3348e8679872d476a66a86713b6ba1d5654cc33cc409ab2150859b54d710e67aacab99e6ac8433d571d4bc3d3f15b2ec26d57776b93d33cb5
              ]) (by decide +kernel))
              (br 135
               (chk 9 3 2 2 5 22 (p512 [
  0xdac4870c325e5a9546d36ff1ae658d72be3ab2d6213a7fa6c639968b5684db1d53354a99aa8b9fd664b49d9ae5993667b1cd53fd2e3cceb1366098eb335d432f,
  0xc75593a814da5c6186098cc305558a2c58a4d96126cb2b51e1624aa7a17cb11e44f2253d255264f8fecb0d7498feaba3c47a1d5635cc34b8c31828f5082ad96a,
  0xa3952c333ccb758eb31c4aabe75bcc570cd4f6beab26284a2a8e98f17478b9bcceb27667a8f1f15ab69df1d15798a67174e8ab32c8092a57d7332a2aa5186678,
  0x1526b91ea19e866dad591234d4551d0d555cf667170795998e1dd9615231acc215664498b6a92a52cf44ab3d56166559128bbbc55c0ccf30ccb4591f51cb10fe,
  0xe77a542c5ae679869b558cf30c439aeab2ec54cd5969b18fa3c6099e9d5084851dafb5d973d11b50a3a18e4e8ac92d577d1aa2469aa3a86623541db21bead2ab,
  0x3a8f1b09b2cea6678cfbfa623bd7652aae4255d394c496a36b12a6b7d9ca9a67150c35e6da7699f214aa8441cef6a96225b31404b12953a16259a6661b5c30da,
  0xd70fd4c4492c8d93947d351861fa98969b43aac9ca6a4e636454ef56e6698856cc738cb4ef2b677c7c2cd8e61c6d620f39d936c7166d509b63986a515abb2768,
  0x5a598eb30ea654d475a4778d898acd3a9516257ccf598e28f97f658cf4492127ccf4d87330c5da668f18e9da667595c32ebe32e778f6b88fab92d46c7791f478,
  0x1fd5a4edae8f0a3c8636b399a7991d40d213ce761c54718f019aa6cb493b24296a4d8ecb0d75891b47515ac91da889ac6d97330ef8ea3618e544cb9996aaf311,
  0x10113e45bbc8d9aa4e9fc8398e8d8cf59842acd3e3cc9f45ab48ead218ead274d759ccd969f466852c865a8912258887
               ]) (by decide +kernel))
               (chk 6 3 2 2 5 11 (p512 [
  0xc6392931e2aa106d265965092e61858b0d2f8ebfca389716677aacc754e02718758e344b0d2f84c7c9da8e8a9fe5fd6919a499fe8a962c755c6c23a769992f07,
  0x1ae63cec67ba
               ]) (by decide +kernel))
              )
             )
            )
           )
           (br 143
            (br 165
             (chk 7 4 2 1 3 13 (p512 [
  0x29c301254294ca48a6cef5dccc2865e9d929a9855a1e50d4d03368c3c5896db482a1f53a3a0f1b0e16790e4bd4640ceb2eca33882cd36cf15ecd2ed2a4beb6fb,
  0x254d5b6cf5214a45ac26edb536199f0f05592f1751ddea8a0251ccf87bad3b1828083095f0156c4061e8bab751619d67785
             ]) (by decide +kernel))
             (br 75
              (chk 8 4 2 2 4 13 (p512 [
  0xa8391d23ac74f4cd0fb66983211230982cec1dade30d032f73d33d563cd033d84d5f6b59df4d156679873d1aa6098f51998b1966c741e761673b5de9e31e8f0f,
  0xdc14428f33892a5652f2d6b1db497aa47f123356690741433d33a695697a6c7f6089b4cd8efb1e6c58b1a069b82853ac4b362d2931df645d053edc7471361b62,
  0xde9aad699bacb5907456663ce7e9b0b33bde68491545e66a7aac7588bbbe2a84b8c30e06718f335cb338d562c70324281cfc80a5e4a895405073d8cd4894f334,
  0x1
              ]) (by decide +kernel))
              (br 125
               (chk 8 3 2 2 5 14 (p512 [
  0x64fd034b58b25a9ac6c4da6b5310ee34a93d334679e7050ca4a8b13893b3cd362a2f33f90f709e4398f63f95243a854e1e667acc9c9e60e6b3304f250a9e5f47,
  0xfe2ad3654b1d0f3b1036798229d5a334b330467a6aa7798c19ccbc4c9e62b8b33cc874d8f37188acecbb5083cd9e9b162bb19e5d8669629b56db4e21fc43aeeb,
  0x9129b0f40e6a15b9a9027119e2baee0ae732091ea70ad26d8e3db2ebb89b6694e8755d4c334b326a572a58eb38de43cb692a53a6c63cd59e415157984db3d4f0,
  0x99a9ca78a759e9a60c3d15059b54aba6899b1d6129f0317663c3e6a4143b98f634d8bb0f382a9b6131e7e40c4ea073526e52cf20e4394e4088110e40a54a74d8,
  0x1294cc7199a870c1
               ]) (by decide +kernel))
               (chk 9 3 2 2 4 17 (p512 [
  0xa71b4ecbb095559e733299673509d82a72479762ed2a30e42a916d4066aa68fa2945598e79908c32acc70c3acccccf4395b3bd629b1034ed339a8bb54cf5430f,
  0xe620a66c0454ea2956197f3ccbb67ccc79831d0ebb2cc63b3cf231d573b4d87b2ec5d9aeab31c5598e871314e53b33d567983b41576e1176618ab12abbd1830e,
  0x34ebba9f353bef6a98d7999534cd533d558b326627b47335e6638e1679e435cc759aa614d1b99aae7620b1b1569a855cd54d8dd4c798f3a3a735b0c78d8bb335,
  0x9ea6a6b8bb2cc29d7659bccc31766bb845d87156ea2669c22cd867f14e5dbbcf230cb1dfc81b3c5fde682d6cb5d3c31e37531862ecf3538679e6539a89554ccc,
  0x9abcc366a666a09b2850e21d031ad8e5462e1c48e9775333d4eab9983ec850925231e425da138729a8e921476e79b09d8d9c63064284aac539662cde6cd9dc14,
  0xa4e280a8438a028f09b21ca9405865ec5d5da54b38794d8fe2ad8e46d76a718613655dade629d478dabc3ce5a2c35d4f4a6a7a8527a95369014a4ba3053a55c7,
  0xe346ea270cb471c74544a90e26fc3ca68e2a452a8e71a6cbb2a2f3054dacf6c5e1e7a1578eac7034b4f30fe54d3d56584a924417de661d6c549c501102488fe2,
  0x6654c9ebbd333862a48466d351d53d5380863a2b535fe365b515404ef10f3546d2a1373d84aac8eafa40c71a3628444d45e621d9e9b12d50a3a94aa67e334838,
  0x2b49d4248baa494890d1d4a769aa63bbc79a66266bb8ba02e11e7351de54e7a56e
               ]) (by decide +kernel))
              )
             )
            )
            (br 139
             (chk 8 3 2 2 4 14 (p512 [
  0x7b2c659fe9f186719e6709de9712a709dea154896ac4acb5c53636ef11b599ae7f9fc54467d8d039d97f4f666ab1567793b6598e7fa5c479c22adde9ea861f31,
  0x539d9e62ecb322ac196bbc4844493f2d41566509fd573d202909c3611c62edde7f89515a59b84ef4b8f32cd3b46c8f14a5192aabbbd424ccef1c6356a277a247,
  0x719ae8393b70c143bc66ced6671a5cfe28acb0e365a5a6a99a30ccb87a5d520b396b0cbb25225576a9508cb23b4d0af274a199967054a4265ae879514ed3f2d1,
  0x9d87d3349dc3d5277c845dabe4cc508ff2d82c1c7984b9e6b332e1e5d8f30cb474bb9da6705708d71ae5dbbc8e8bb
             ]) (by decide +kernel))
             (br 142
              (chk 8 5 2 2 4 16 (p512 [
  0x246c43d97072524ecf44d91b41e02798292f41c878be98a0296a0ec74a481bfd2e0cb1c6cf0f0cf87cc499c048790331d3b3fd1b6591b27a8299ecb59d3d574b,
  0xb8ef40ccb1ae65ccd5630c6199e973fc61982ab4e8e32073b2fe879e640c97a1f5325caba8899b6a6c1c53ae112f65ada538bb32d7187aa50782cf4a7a0e2b4e,
  0x5392d530a782ce69e0cb87a0271cc4708b187a3632d216b9c74f1364060a9aa9e661ae40e6262d2133c3bddab59025fd71c1a434f58c3ca7c1676ab1862edfe4,
  0xd9e40e66a7588d79784da944f98707276608a993b0346dc34f829e432d7d38e9e968c353ca393e61858966a732e62c78786bc0cb5cb5fe25a87a4d0383a5c988,
  0x18e31de72f4fc2a73b4fe37071328394f2a74712d63aa73b5294f51ccf29f3b5689b33c638d726d264fbbc388f33bcb34d58e41
              ]) (by decide +kernel))
              (br 138
               (chk 7 6 3 3 4 14 (p512 [
  0x84b17fa5e7793b4cd1e9b9ec3c644714a68e2c4c1336764e5219f8608ca55af2d2ccd0f28b474ed290b1669825b565569c6be294952a7210a5336769fdb67afb,
  0x3e5eb3c04385ff3d04dc06aaa78e140636ab18e30dfe77a9e972424bd3b3bd0e4cd9a38455bac659df33ad896cecf32b22c65a9cccc51d5399bbe9e2ac6ba662,
  0xe10ef63a8f1b3fc31d793
               ]) (by decide +kernel))
               (br 148
                (chk 7 4 2 1 4 13 (p512 [
  0x9a78b686f6195f9dc1caf9534f8290520b07554839ff2d242838a7bfe5a82aeca790541e5aa5b0d4219615c65aa4e16394f4f3bd5614b63d6ca732cab4be631b,
  0x33d053fc152fb0fbc599a50a0b5558667072ac33d094cd077d896ccdff4f1039dcf4b0858aeccb7f8731966394752d4aff3cc54cbeaa2947d27441dc27
                ]) (by decide +kernel))
                (br 151
                 (chk 8 3 2 1 3 14 (p512 [
  0x9aa47f856aa2539e539609524d44d6375923667d4562544a3c6c53d4d66fbaa8c71b433d8e7f9f6ad334538b321ccb98ea73c9431b988bca6ca9152d53fe7b0f,
  0x9a9e54e5852da3beeaa3ecaf284658e32cd42c71523349cb2df747152a7a789a99a6aa9e631b1524e56613396d45593c8a535d421d72d0faa725a66a6ab32065,
  0x1829c95b5516d33566608cd1ae3368a71beeab0542465ada66967514e37d9de7fd3c82838cb33bc158ea3921152b6a9b05196334
                 ]) (by decide +kernel))
                 (br 153
                  (chk 8 3 1 1 4 13 (p512 [
  0x38eebb3061f52d4d60a4d4ef5887fab642c750858b34569627da429a9e443cfb4d69aa15387dd3c1c34f57cad658ff4d8cb2b51253d42c713165e1e9aa9d571b,
  0xe44d6fe9b335fe4d50732d770f34f8297f1bc4c4f2c354c4153624d96c7136bba9e77a0e61a1e1e3ed214d4658f34f5868e2bf2d3ec82a0e878e356d36c31f68,
  0x473ed3e0b27db1cd755b2c54eaa0ad709535351e0e808a8a5b0715183a0755081a0ec7658fb71d3e0a0a97dc0d073bd422725695582a9696a034f3fd57211211,
  0x13b4f46b95b514c457d36669825466a9513683c0431daf1edf75b0f6ef12aad935509594f4956b8954055b4da0e255debb28e5bd
                  ]) (by decide +kernel))
                  (chk 9 5 3 3 6 17 (p512 [
  0xa589ff4f60dc32d25a57ea2a59053355b378cb35a3c6c304c77f8cd0e15094f3846fa699b394d4bba9e9894d7f89ad5531254539365da4ea629735a3bee373f,
  0x3555bed4e414ad9222daa52eca6a0290d3d615094d33432d3df739424182a8dc5857da025097faf8909e44152150aa69e41d4b0817d942a920e285535fad824e,
  0x29e32ea29387cc4555265a498aaaa5a4c87414f216649aecd5166c750c1e760619d9ff311314edde4daac439629092154a8465cd4668ab336729ac144866a989,
  0xe61983052db21508cb20a77a4266b1d573915f0f3af9572d82d2c66a9a29a82a8477976a6abe7faae5a2ac83bee7345a78b341432ce3a89432d53459ce4658b3,
  0x53515f206ff30caba690f9acc58e3ee0e43c18e96a6b5587aac262669824dc1c52b1df631e1effa9871dd4639567b244ff12dac890b1d07549df532a654d6d13,
  0x727a305f656d8eabd4c4f98e18e5dbbd635ac9b7998618e8733424dfecb136a8a6a957d8c72ceb662cef75866db4954f45d966eb30ea74796c3c7795f4b487d5,
  0xc130d2ed50f3aba721665de4676ab1e6389f62ac7d4d952a19e879a5c7fac6d716fab9aeb32a307166ad8ef0ef4d482b326a77ab5e63fc4799a3ea4cafacd96c,
  0x66cc6761f6ab35c638c19cad65da4c639aab3059d5e765ad861dcfb9c9574b0f347a793b0fb1e4bb9dd3d075549cd2ea61633b40c97139a5b0c51d534ed66206,
  0x14aa12da66c14ff0fb1575699b319a96d3b6723b440d6665a0ecf3fe8e2aceb1421f6c72ec50b3eba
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
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_8 : ClosedState 218 (0x2000000000000000000400110009000000000000000000000000000, 0x4004004006100000000000000000000000000) :=
  (br 78
   (chk 9 4 2 2 4 18 (p512 [
  0xba0ac3598eb52cf725eaf0c63ba8c599eec156846bac9a851c9c7f1b4cac31ce1d66345cca56add7e1468298c591372b5ee46a0ac118259a22c322260afd36b5,
  0xc0d265463dd822da95aaca72bc53d5649afc559366493e7fb1cbea5ac117e256eb64d655b3525a5d499328fa60829592e340cf326e79cbca34154e1f41f4897,
  0x63a6d5641473a0a3eb1d660b2f71379e82cce22ccf5e68dc147d60a148195638e7a978a2609ee26ca9a58eb304c73fdcead062578b326c4d9e5864bc4d638653,
  0x8fad7609031821e4cd9baac4c8fa9e983050fe64b9d4e2f32d52ce74f43ed141660ac14da948289b24e7194e8d98f055b9ce3acb710566a9c6bb8c38cef64903,
  0x6f311e2dcc953cce7b0518664a0a2ddc6598a94f5ce1669109aa92271208fbacb53716e5e556b38883e9c7ab1667320a51d0c4488941d66479de71b1d321064c,
  0xa65b891865f8f38f899b0c051d7571b6f299328b72cc52ce34cce224d1f4cb0c3db24fa6645bd5c8b956e30a63eacc3356e3ea9e864ec4dd82eb14e6ba5e2ad8,
  0x389365387594f6788994b35343ccab30dae478f38f8eb3cc5fadeae23c79c7c599c737488bf29ce31ae711e71f24e97a7630e3e2dc892
   ]) (by decide +kernel))
   (br 86
    (br 143
     (chk 6 3 2 2 4 11 (p512 [
  0x2865fa7666a5ea69354fd4d4ede73719681a6ec70e75296a2d66f4b17d5f8f350d535366e3dd6d454bf4ae5a14375a066598d46192b529495ace96ab
     ]) (by decide +kernel))
     (br 165
      (chk 8 3 2 2 4 13 (p512 [
  0x3638aecc5fe5ad5746cd4b69175954a9aade9590714a4db9c83b2527638091b5d66cb2741d174cd359b93132d337f8ab45cb53fc559662caab938eecd4863743,
  0x56b531ce728e3798e558b566852565985d9e441cb3118fa47ddcc14d9672cc2ced68daac96ab3859391aa516697a565dc99a576724e95acd56166f740ea62950,
  0xce55c479572b5988da5675b3ca33fc41e3695a6e28d5d7fe9662b50f27b9ce4f47ba072b478a8b2479b396f31c5cc659886a47b26ea1f4aea6f670ffbacc56a1,
  0x20e7f97f2d2a2e711e598ff9baac9bb4ab68a332cfa3fca9cac96cde
      ]) (by decide +kernel))
      (chk 9 4 3 2 5 17 (p512 [
  0x539cc92fb039893123c7ba572d2dee714f73a5ac7a88e71de7b8eb4ae6e73b24738ab4bd2b9bad471956a195f47a36b22349da069324e959c29692bbaaad7f35,
  0x5948531b2a2b371eee70793369e3dea64ed43a8cb431c91bca8d562249b8fa9691f1546a943266e23e9e54cbad0d464b4c99789dcdcc94f481d0caba5ab3908b,
  0x4d9e72b2868d8de799152d46f6698f2796aac639c69e93d7f8cb40e2e484a3147179b8bb136c709b63994c97387faecc11d66398265a5c9db265a3dc7911e989,
  0x2792d656b31361e67fd95214559a51d0e6e3ac9b18e5fadc679765fa4c9ebfd4326e499fea37394314f4998e6496e7fc6c7f9ee4f8a38accc7087b91a59ad515,
  0xd3633c991ce5f9921d6d2b8c558f2d0975b9364ac6531636ad66226ca70d666c8438a2aaccf6865449b478f316a6393e31de43fecb311fe8da5679a3c2d62a2b,
  0xb998974acff33ce71fe4c59632d464accb38d6638576b51c67fa57153783356a60d94a7c6c95b8de62a29b8a9324a63f982b51931539cba9698acbc6491a8aa8,
  0x4343718b549d2f12764b8d335191511b4aeb298ad56628649f4b5979cdc798eb3cd1e2dc4ce62bb305fe40d154cd8ee70535ff437588f32cbb2ce36456a646cc,
  0xd666a1416e8575c542dcff4298e8b0f24692b206b72350a4853d8a8c74eccf97a6c33521678f25748f4f62a4c52f5a97e324aca9e6b16e938c93ed9c4dcc4326,
  0x6338ceb1961ad
      ]) (by decide +kernel))
     )
    )
    (br 82
     (br 77
      (chk 8 4 2 2 4 13 (p512 [
  0x7aaefa1438d9ee8f88f6bc149a35ca73ccf73eb04328f2214bb18e029f48f8fa3c9b44cdef3d828c72eca7738f75aa64408c33e8314687b1967d2048d42932a3,
  0xa9768d0b5319e67d27a3dc8d20a64a24a92691b3dc32472633ccfa082a1aeb1b3cc2691264b3465bde8a0c2d88421cc14829ce5940a1435d3db6a2290896c144,
  0x30c3cb24b516a739d47b99a5abcc39cda0da9719ac72c8cd0ca7939aac891565
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 17 (p512 [
  0x938c8516481828ca3dd5612e82b8c8112eff26e42aadae41438c65649ce79c4465a154e1455a8a31e55679c4512196214b244ad466a7a3e912719e6af3051e8d,
  0x992d89f41956891928293e7d3f8aac45de2ac42b34d72365584735d1f5d9823ec156e3fcab0997fa3ebb11660a067f4d4c973a9c24dee518595a8c13634b8b86,
  0x41ce39392d2adde590cb9d9de38dd67327a41d3bc4873accab2d50b4351a3c648b22e8bb13260c14324fa448cab513d4866e82912ab938ab1750535c82992414,
  0x9530519af719a7f0cd95a0c2c8cb449c6ab59896ad4c9126558b39bbddde2cc54a6e66b245d26e3f966549c665c14e79e8cb3acab03e73956891967d09ea1511,
  0xc5d85d3fc141e976b5718b71deb52ac55b8c7bb5c71966908b31cce361c14cb4ca24639d6608662e9ee819861dca78ab448cda1a56a96584ee0a7f49dc655431,
  0xdd6631c7565c1463b9d327d17642881829ce40d17638c755840aac8b9750520a64a15ae4452d10b0510aab65839b253735c5190a26aadde2ec6325a95a6e51aa,
  0xce8518f11076459de499c6ab2cacc6b96632cb3308b21923fc9f54b2cc31aef388893b24cb608b3304cb2a465992889834542865aa4af304b71861526387d3d2,
  0xe32060a24c855593338c12b0cc14c8a91172adee51b244c8a94b992265572d41596831564c8de39d0545837b9cee4147520a8154c95aad062dcef6243bd6a419,
  0x2a452e2ec911777952b54147589f3fc45c5d9216e
      ]) (by decide +kernel))
     )
     (br 70
      (chk 8 3 2 1 4 12 (p512 [
  0x75791b3acaf2d57616b054c8af2d4e3608a324c81b9c75b257e8f071444755f8af26ccf2ec3344de24a3aa9656a2fcb7608b7268bf32882afcd7134892d552ab,
  0x9e7d17664a256a2ec5da0442ad4cd82a9c518650cb454096e9b8811656a718549d673cece3828e324c82993558dafc32e0a32e222aa852c8cb448cd126e13cce,
  0x27c3eaa4cd0ee548b2b51524b946c90a966b5c15ed738d9232d32534cd2d4d754a24399ae5b8d72bd9a1f4891123ebbccb5aa6c818679ce850cb889
      ]) (by decide +kernel))
      (chk 9 5 3 2 5 21 (p512 [
  0x5ef726ca8a8d9625f2d28d377787d15e4dbdc67cbca3598b739d7f1115e2edc66587f3b966778bf32c5f996772cc5fa6eef22237a6c5a318499842136a6512b5,
  0xf6bb90649b844790a32cee3bccb2fcda9b4c8598ea64855bbc53adc3aaa5d6176e332c6594e22e25fe192ab1766499a9306364add36851762147d519ee2a2af9,
  0x1d4fb110da2be514ecf32dcfa22b040a270995563e8c1324bb335261f53e27c3eb8c324ca3ebbd6e854d863152833bc959c68d86b2dd7747dd6bf0c35f9ee8f0,
  0xeaa8520a419d6658c31fd8240ca5cac5499eaf8fe778889f429f5661829309325eea81111408da384c325d26146c3479957e1965f94e324ef2fcf23bccb30cf3,
  0x1214429f55223d071571f3fb2c6695e3e99e1d69323ca33ce6e1f4eb3060aa70e33cceb53a7d0629c9f23c9799b551762ad972d4ddde06a30d89409755519a3a,
  0x1ada40831b352132aad4e1dc61a047521453d1e429f4ab1565191f4ad866687d30c932155247ccd146ffa19fc555021d461a0475a14cb35658a3414498558eb1,
  0x36bf1591b636a71ee75a3646d4e8582a44649ee8287fa4e7d1e485384baa046697671adc318b2579c21d6b7384fa42902384cd54a4c759c23acc93e99a9f2567,
  0x679d4204ca6d26e50eea55388ca9d481a6d541e8f28a86546d4e369375548f8de4d946555371b5562acb3499d4bca221c6aacac557e1125d106558d5551d6566,
  0x127022dd814492e5a4539518fc141c6874531898a3ebf35c8da06a79f8712fc9bc4454d7e53c151e6526eaea861572d2fd5d3a934a19133d0bcaba812ba1ed56,
  0x154b2a8a
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_9 : ClosedState 218 (0x2000000000000000000000110009000000000000000000000000000, 0x4404004006100000000000000000000000000) :=
  (br 154
   (br 78
    (chk 8 3 2 2 4 11 (p512 [
  0x1d57939aebf1ae31e16a9a8699b0e3f0514a2cd372fd4f87a8a709795446525461b85a9166a58f8492b452966c113671b0c619831f23e43c5d51586bf3856b2d,
  0x570b4455f5fc9c8f992384ff508875396661895a4ec35f859b0cff1868b186ab3852b0f17e508a9b5cbfa789bbad0b878a690ad729c9394a85b0485b1c244e72,
  0x3fd5f2727fcacc34c49b9c226ebf61a631f15642d5e23ea7609662970b4458e216e3618fb2
    ]) (by decide +kernel))
    (br 150
     (chk 9 3 2 2 5 20 (p512 [
  0xdcb3a8c452b17ea08e32fe17275ad149095e75a568f8bf33d3926e679571f7089b2bc8f8ff9797f6d165a18ff28c63cbc97a7d6fa0b124bd654eca39ca962aad,
  0x6643d97154ad2747c59ad48f92f1362a5a943b78c74fd048f96b5152b848599213750a355e61897a6ea7936993054a2fe4ea092f27661a86a8c2cb2a9e53cbf4,
  0xc124e38e0a5a9debb2228790f829058ab2e7652cf79591f43c71aeccb156718e38ab5c414b51b93f271c665ced66a51de3be1e8f986166ab3fe822cd39a89431,
  0x996ef38d6a182d732ca1234659ae35cfe77d3c7fa669bb8c8285dbacff4ca22519829b8a8d7284978a7d460a5a8c73cce3508dc3b9fe77a7e4e2d43bd36a79c6,
  0x1828d0c16b9d63ac4be1eff4e4e32761d741a990f4852b7f865273154adc6415adb443d1f1369caac8f4ddae2ad3732dd671875888cbd0f53d437f95355b2c9b
     ]) (by decide +kernel))
     (br 158
      (chk 8 3 2 1 5 16 (p512 [
  0x31fe9ba074b3de564ecaf30c61cace14866643c5fb84af21eff978fb11b61484cc95ec3d049da5e99c3e4ed526e19287a4f59584a087dd85599394199a962b05,
  0x42285c6bb1275685d30b06b2242ff584c938c3c946ab6586bccce34dc71cac6b9424fc9d8628465974ad2ed66a513b819fe989373ec989fe6197f0f10f619c30,
  0x22df68db0a424bd27a0a6eeb09f71a6eaf0d24892f65bfcb68c9304649836d9083c946fb30537b08fb5f43395e97a1e939614293ebba08cabec69285891f6429,
  0x71aa6163
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 17 (p512 [
  0x3d3747cd532682af2aeb3ab6b0937564ff3aca590867d64a095e9fa439d4a8b59e73f2bd335195b6765f2723e1c69bb244ee3eab265d6564914bceb93afe2aad,
  0x3355821eb2519e51e2accb45bac18ea7ac2fb9090f97bfc55a66978a1cbdfea7d047f8aa4852f28cb331d4a2354148cdc719fe3fdce6493b3ac60a94919b8e75,
  0x5063e98a429ba8c5fb8c87abe57ace4e42d0f5d47095ebf156cf21e5facc93aae43ece49d7e43e5ea594b99aee5621ca316f8fa5673946c1aaf8d1f64ecb7c7d,
  0xe1e7bcc44a9665289b2ecda9995f3b8f90b324af33d213cc53e16266a7d461e53d5ba5abe47d33a0aec31aba5a83c8f3a0a44439ee3ca94daaf863c7d0b99aac,
  0x850932217273dd1f17685cad5ed53ac93ada8f90f4dd1f1232755c147da3e2d4d5909ee2d5d69b24ed75fa34575573fc52c3e16818b313f7da1ebb4dcbf0832c,
  0x8c13544db08f31162cac2329214d9c6871e473a8edaa58a8c119e60aaa9babc515822ea94658e397a6e54d3787c5432d5e60855aecc16bc7c29cd75d99f2782,
  0xd14e859c64ae76294b538cc17f88b4885da22a72555e216ff4ed034ac9b94b1f4d90b23e85a1ec133d421fe60aecc91929babc9092a576b2b5272269aa1aaaba,
  0x908a09931f799f6a7242e31034ecfb8f899206420ca992d64ebf6a92f0e130d1e2a5571f2b321242e3155254c13255612a60afcc957931484513254ed5a694a6,
  0x48471aa51529e5fb040f24d209c24156d485598aa62304
      ]) (by decide +kernel))
     )
    )
   )
   (br 158
    (br 147
     (chk 9 3 2 2 4 23 (p512 [
  0x7a3c845582755650a9531a08994dd4111ac928464a7e5f9821f65a2452a2dc932656618c95578daad09a3fdf6154afa09415c65a4ee6e30cbb3ed66a58aa0ee3,
  0xbb2ccc16abeceb97c3c73a8e75aae77a5e1aa8a84ed85865dcae2e4dd2f87afc9599e4ad864ee6f071ae738d79995b15b5d2870f45e7645cc31ff0f0c36aafce,
  0x6aa8457c836699e60aad661d70526ea12ac2ade6d761c5439d7b9d9d67f9574cc215d661bfd995f413a7fb5505a0d2e864dd3357c57efb173fc7fd1e723540f2,
  0xd4a6a93e9f86ad1d8266bec0c767799437fb241f67f98ece1e53f3b13b7dcac2eec97d9de79982ab141b1ac3373ad4e354eb1222959a5dbec5694ae726e3ccfb,
  0x6ff0bb7db543edaa3edfe9f1f6324eba0cdc3599a5185d932a54a93e36aad5a0ff32a549f1825dd0cd51924dd3ead5089bb04c90c19b9565da945bb35ae2ec3f,
  0x1e6cd2ec28daaa2976c939d0519a829aec3182668e7057977674fdf
     ]) (by decide +kernel))
     (br 130
      (chk 6 2 1 1 3 11 (p512 [
  0x2dcab282b32fdd64ed970f0c9506766b9430d752b8d3f4e62e759f63173732e1f2f14d50df62b2c32dc57d5130d4352b2ce18b93b878633053f43d4f33
      ]) (by decide +kernel))
      (br 135
       (chk 8 4 2 2 5 16 (p512 [
  0xd4a2dd4366cb666ab19296a2e1e4c91a6ea4dca725a7d9873952907079288c945f2b75234a0992a5429030bf2cd9a7f9862ccc32fd6f2b1262cd4a7fcbdaa9d,
  0x55313364208ad0e7690a944dec654d4b4dcf2cd18666cc465986ff958a1a8243a7665a56a52a695a6e25d379d91acd968ba982a1a94b727661b544d91a5bb345,
  0xc94cd2b14ac36682cd9a61cac5d987336a856aec6bb0dfe8f1665fa2e4f8accad3319aa7decef2e2eb5b867a54a545d5230d4f3fea3372766a8a1a6e9da949db,
  0x988a540cc32ec5d99a8d3be562ecfb12bb1b34ff30e86544265fe5999b2b25703978c114ebb3350330e6627c931477da06a53fc46a66bb9db544b53326e76618,
  0x4f9169b196c31aeb71762154e6595f485691f66797687176954dab432ca92dd5a2a586cd17e
       ]) (by decide +kernel))
       (chk 9 4 2 2 4 19 (p512 [
  0xb953310952b6662b4b3959334c5aa2be2aab095999ee4ed593862aa1a092f27681a63414846ad2c6aa2b2b12145676accdc4ece34ae6e48503a5d157e385cf17,
  0x5ccd978ff30ccd5651595996514c315ad5a5855b8c718b4acc8f3bd56186e350d142cdaae126664d6438e428acee6e2bca18cdac9ae3bca99dccc99ab27bcbc5,
  0x2cd4383a06cd077d165629f378192b7fa968e5bc3cd33b5aaf5f1f7431ae6a99e668b5a4d7f034b677210ef48662186e33be664853330d9a15661977338a8af3,
  0x7377db2657151c66199a4ae2a3352b40df61aa75cad7e39d3f2bea59037d9cf331865f9ce8acac30d512ddfe19b074569f374b6a626e2cce350e0e81b5495953,
  0xc9e54a23d371533546b4d8fba1ced5a50ce14aa84779f64dcef2553f5295a1c25bcdd2d3cd9aab222738e77d9c277afc719ce96956a295309fdb54e9b28f432c,
  0x9cb4324e77da066585baec52b25fe3fc75b252d1f681aad9a2ec9b9dccd5a19a67abcb32ec619763053756b9c4ec8f4dcc33847db354a54d373355b2d1f61c24,
  0x3638e5a9788b27c99c0d6e4cdde355c33712d7fa067d92f4cc7fa076d4d84c9aaff40dc216660cbe873b528acd053740c7fb9c66afc2dd431bc5d92f46a6dfe7,
  0x3bcc39993381a542de667da459a16ee350c354e3649cef33bc6093666a82a98b731f411f7537f897978ff3ed4313ea1a6d921f6a773ccc7da8297c0c30cff335,
  0xbed5e1e5663257e3ee6f2f1766089b4fcb73bd5630d7e15f5398cab648bb33cc11827d976c910ebf97b5427d92819f677881cdcf32fe5e3ccfb1fe979e61f6af,
  0xfb196a29fe7dccd070a8e14b36252a2bc55acd4b3b0a57d9563fc59aacc9538ab659314ed7f2b19219267
       ]) (by decide +kernel))
      )
     )
    )
    (br 78
     (br 150
      (chk 9 3 2 1 5 16 (p512 [
  0xbd9a388c382a7e360aea3cac55ce4710ab108e375272b54163e12b5997f1b4447d60a54a6ad2192971d43add682228872ac223885196f311f45bafce13056aad,
  0x2726d0b61992b588885afc95a164ad666bb0ce726e77a7c599a51c463ba96a82aae1e4145fa4e648e32fc875aa0a256bfa9b0c5aa0a3bdee438cd2fe4eab1863,
  0x8fd5e0a265514ec408c60d71b4456e3edcf450e331966508eb1dc5d284595bcc56a2ad270fe16f1ba28c326d1198ad656bf19a5f96ac48fb5d50b13eba946b31,
  0x3adae778c1284fb5a90f2ac7da4e49cfb3ccd73dc144ca72b520ac159c7c558e21565b95238c44ca127a299a4d1862a76b23e36575753061620ecd6663e650d2,
  0x8e32be5e7b98631c1bd376198ee3828fb2959a3ec2246f31a9450aea4c8c3a1a0e9bc14a99411ed537ba9695ad4b6a56c159c6c6085d15663986a087779c1533,
  0xab1de0ad72d50738c5acc52b2562567da94a31ee60ad56671c4459b122acd79ca222ad3b1565bc2cc730c75ace0a12699a94fb1f6b397c3c60
      ]) (by decide +kernel))
      (chk 9 5 3 2 4 17 (p512 [
  0xfcc38d8c31078da16bfbea54236a75b986236b342df60911c54e99c6d0b45d562171715f41e226a9f72722f2b1565986b5387da6c713bc8f39a0f1b5fb368b31,
  0xc626ad71b23d57236959ef4b2be7091eb5ccc5ba3f5da08fb1562dcab649e657d3749d86f715f42d6e638c759cbc26f171aada888faa312746d8644536bf1fe2,
  0x425b9923cdee3ecc39985f98e49992539fefb1fe324bf2aada3ecc9a8a73530bf1b9de3646d0f16e3ba0f7525e4aa72a19591b5f53725648a6ec30a356bfe2e2,
  0x70520b0b45d42284b31aa89194cd236a738d5673c9c45c95559f6858b32d253aad9b2b26e6194b3ed0e29c50aceb7978a52dc8da2e7d1829582ad673450c32fd,
  0x895693cdd0753b36224ecef1c625aa64685994ecd305f614ca1a9c9bbbd564dcfb15e61c15431b14e7d9ce46cc5c5d0359e6f2f2b69ba2e5390551d2f42df618,
  0x63ece3858a75d493d74ca2bc93a66c34a871a17274bd5d5b47fa36fb1f6ac94e4a9f438d0b93a3c5044ddf66e83acc979d628ca9479f61415fc9c5fcbd6640c2,
  0x1c53d4345d0b216d721e4e1566ba17275d54a4db047192729ee38da165f5176bb0c39a5e4ed664ed4f0f9cc15111c656c598e646afce317e8f1aa61b3abaa863,
  0x669d7752775d29a7dccc9a0ad3323f5d3286b899579224cd871f1e687a2f43939332fc934a859c9c4dcab30ea78da16cd156329c2508cd8b9ae2850b5751793b,
  0x29e60bec669873726e95acc2fa46b35f616ee19b9871f26e9dc5c569fe21d6e6092a20d6661c3c5450f9ba66535422c8c30b761ad29114f
      ]) (by decide +kernel))
     )
     (br 150
      (br 86
       (chk 9 5 3 3 5 17 (p512 [
  0x3ace5e23e43e5ebb304598af2d64e224fe4d8ab38b352a23eeb23e639f7434ec31e3e3fcfba19de9b2a63ee763ac432bcf366a5f275193b11b5b92755b357f15,
  0x66a54d92b1d6c9112fb0f3a1aad161c4ef2832723e9b9c69f98c5d92ec707d3198e66a729fa829b2f2b68e363d3fcca7c9f89ca6ce3a9a6e8b2ce678eb38ea69,
  0xb246f3fcb34a9c556cd24e3ad6e578fb639963cccb1e665e653e1df5b47cf331d664ec7f4fc43926b715fa0aa727558a39df1b23f53141674f29f31c38acc4f9,
  0x2873cd374c63e795289b24e958c71bc63a961e8d9a43dc8723d368589b0c785a9485adc98a769b9be1e42d1b939e42546b2d4f22884ac6d435d6a6a6c7c8d88f,
  0xa9d4f2cf11e326360e7323fc8f15e39c6c429f4a847b24fb2a22e9bc1545d648837ddf48da568f91b47de63a9a47d9661bc3febe43d05311373b8790f42e4e2a,
  0x3d0b4fc8d9ff953eaa4118a29593746d9246d6e52cb72a46f7fa246796e16697c6d3e27cc627dfe795a90b216a321cf326c959fe9b895c6cffb58659f869478c,
  0xf6a9d3d1fcaa6f2f1fe1945995ecf18e31cafccb24bf8d87f13e639376b0d28f08319662b4966798784f9363fdad3f0e29fe64659089fd94750878da7e3edfe4,
  0xa92dd4b0c93c8ca3a9769b98c842ea5d70870d4cf31c347176b78da6e324eb385571f0b69e4e11fe9dbde36518c9306428788fbdf2a7d1c67fa9e3fdc246cff1,
  0x3fcaf2634b3cc50cb33cd9e5b9922a670a1c4f99270a6c9d9c2afa58468e6e15f89b3acbf4ac6c3857e379370f0a1575fe5dc
       ]) (by decide +kernel))
       (br 89
        (chk 9 4 2 1 5 20 (p512 [
  0xf1395d56a44906a292e9f6684858679ad51518948587530cd8dd148a96766cdd4a22a4f94ab57188894ab515215f4d90638a54a94094acd5582ad2166a956f2b,
  0x9b3b39e0ea5111a5a0e7b8e1224eba386093451d7eba88f2069690b0d3b12161b3ea657c8ab866e132a19831ba289b1273cc8dd1502952a41f6814aa1e3ed36c,
  0x8f8bba08f7054541360a7d2629ba2a8f93b19b1b1f51f2771540ce47b90f46c8dcc5376690f3ec45361f4a0c548dace93ce455c45c620b1b28aa19c7470cb499,
  0x96f051eeb54c83d8f2fb20c6391f151cf052e88115261976b5616222d48fa1e5ce5eab88c47e4e5b85d444b72ca1e7b16a2694273865c6d0fb7865c6d3f413b8,
  0xc33c679bc6d362369309315d154aaac8ab9d7e49c9f718118af3353f1b38ce783cec3349a4a8f7068fa3cc5a86a632ac66a2b05147b9ced020f47d28a8d99661,
  0x1d8ca3a5e87a2a6bd5493c7cf63cc498f32291b4445d5a9ee620d693a3ecd1ef4518649d9a799f731a0a549395f87a6e19a952d466b3c5aaaee60ab66beccf2e,
  0x8e8233c992bc4f9265da6c4d9374468a59ec650e4f731ce49afce397844ad64dc89889c64d55ad47597647846718b51367791193b16cd1a62a17e71c9cd72ea4,
  0x98c6d531e7574de224e426e36abaaa71d8d272ce8f8fb3866e9cd4c4daa6939c6b3947438a8839439391f7984dd6cbf41d43a3c6c2b65fc6d0f50d8673d4c9cb,
  0xfa631e68d9c2679575521e43cf62048fa0c14a1d143d8e309b1fca95563687a3e7ba394b0b9c9d553de36879ed57132609ceabc7ea62aa
        ]) (by decide +kernel))
        (br 138
         (chk 8 4 3 2 4 18 (p512 [
  0x6982fb30c61b8c6196a60a6cfa950a3668a3103116556d5a98213746c8170ad4554c855987273bd2abf153236cb254ab4dcfb669c6385694442ad2a5ab357f2b,
  0xd4e15088d2d45dbeccd25ef30d7b19d71f4da8c35d675d98623482acf39266862224caecc39392735dde1947d976e31433beab2f415821de79a36af30cb56686,
  0x5d912719694e6a6cb5289b66882b8ccb578bb2cecb1feaba6e5a64ee35acbc419325a87d9fecb90655a229ba958516a2d5de70b2d123fcef16b2750dc61f48b2,
  0x8d9ae9b89f2049ba2d421f68fb2ea6534cb71a34579e66384bb0caf659de2ce77b2d6a234892bd92cd2da60888a724d90f3ac9b6ba3e265debb0a1bc8e39cb04,
  0x1fc1fcb79c9f4e119616ee113682c493b32ca9c6cfb4de722a6cb1f56d4c982a5147
         ]) (by decide +kernel))
         (br 149
          (chk 7 3 2 2 4 13 (p512 [
  0xf618c338e16888451064b9748d5bafc83a369b8b52956e11e4bad4548ff83890ad4c69da94e112e9f6585a90f4da96c34ec61c2d7e3dc7babe9396ebf3ed56cd,
  0x328a7f85d28aef254a2a62e3a394755d0f9d8bb1fe4da3e8db2c9538ea72128e3cc4daadde1437faa6792ad974b1c62ad1f6596e2bd9ef70c656c952ea731030,
  0xe
          ]) (by decide +kernel))
          (br 95
           (chk 8 4 3 2 4 12 (p512 [
  0x3cf72caee399278790b5d63e9510f47d1b42d2a8d66aac55875ddc6f47c90b8c879c6731c7375a95f1c68726466aad1a47c15d6a82dac179e44c95645d5636b7,
  0x78b58fa1649dc642c7363c2a4a14aa2c3855149cf75a8cd54d4e36c311a6091f54c8fa2293bed3b5ab9c1368a31f4d24cc146840a227110657916519d4939365,
  0xbb4528263a3642dd6cd081a9946236a8d4ca39791b42e762361661e46d373691ab533526e11378
           ]) (by decide +kernel))
           (chk 9 4 3 2 6 17 (p512 [
  0x526ec1829fe19213e55aedd66695e4c94560ad4a5778a50eebb0eed741c5d90b2a4c12ec67d15f661ad5420f2c30babb286579771b0af6082eb0cc93ead5c695,
  0x75b3c9b2eea6fb5aa845357630d3b27739528c49bcf30da83b04a8861c8582196931ee8fbaa731b216519ef275aa22e309b29e7b19556030e1f392bd569b992a,
  0xbece54a4854b146a5d4d4506b21d5ec10877f91f20aa5c6c8fb12af89ea624c87205decb2868789db3e6e8d8ff237694de5e26446ee6a7a425d1f68a47c24dc2,
  0x8cd778870df45b38733fd1b1fe8db24cf47ea72f65ad44f849d0fa9a36e1133455d96e60846b32b8c8497a6e50e3693bec5b849d1b22c66439345b9753341236,
  0xb52e8f1b1fe50cab416ce77c3c3be36a5a8a57d473bd3218c773bd8253c8926e7651c2ca964d9831b29e4dceca7a6333a9c8485a3609b26cc4c1336a71f1fe66,
  0x5a3536cd0af9c8834ce965d89db06427b9454dd460faeb28cbb978cd2a63994631acf3b0eea9a16afccc858499573b42dde53c4ca86ce8a93ebdea65555b53c9,
  0x72a565870d9485865102c78f8cb8d89330e1e4448da437750c419870fb29d4658ca88d1447a868fc1461956a99ae4c40c6ab3cb5e2277a941c4ea52a227d9965,
  0xf63cc733fd6e578c71f63ed1e9da674f5591b21e82a7c4ba0ac323423636479feaf09330cca46aac3ec972348f548772eea92362223c892ac88a3eaf30ab3b0e,
  0x608c31365595287a64c1a78811eea3c6d0f2ae8618f4115661861d4cc7a0a64c18f8c72a71b9cb2c3c94546d075d95648483579538f89f0aba9a6ea56ba34859,
  0xc321687b1d1f18261a7337176638da1870f9caaca29212acc31d71b4c843d1e9b
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
      (br 162
       (br 70
        (chk 9 3 2 2 5 17 (p512 [
  0x68a19f91f1b0eb8da0666cbe6e52cb539c6695eabc8488ac23ed2a77c54af91b5b9cf3719b070834993f7198d38ea74f938a5a6e9fb34669567d9cf1550656bf,
  0x9ac9083958ee57576455924ad5efb93a9c82a2a0f632c2d1b6691b759179d873c146aa2aaf38457c714164246e2acd0ee2bd9a70d3e5e40ceb103559d6455052,
  0x5796e266cd9ba9f0541c1565bd7d07669d64e5ff438d87db344de0657a0e6ac849face3866eb49cf15958cd41d2b11b66aba5795967cdc758ebae9770515d6a9,
  0xc939e5ef38a93b4bc33cc92de7e45a43158193f22d370a53365f218294340e0e5b43265f15081aa6fb90a669cb34559422bccd64d3c3ecab57d9a758cf57cdc,
  0x350c998dce490a2a24e9e266872f20e41d4f8da2b33658bb0f71dd42284ab65921575075dabca571c14659c699827c9571cfc9fabc97a76a1a2c9b8ef50e66fb,
  0xaa10b7305fe5794a1feaecde424dc5d92f529565798c50dfe8d9d6578af43a7c579765654a8b16a4ca9a958ab8c5594a5cc9b5d8992bc8b9d67d9ee838a99cc9,
  0x69ee3cc7990eb55b86aad5465d88ab05569b11b45cb23ea222428dbed415786309f99a76fb266979c3412fa9794666a2e2acb0ca9593632e724290b28c55beda,
  0x2167d916529826aabc5aaecab0fb236c96
        ]) (by decide +kernel))
        (br 62
         (chk 8 3 2 1 4 19 (p512 [
  0x88130439aecdd6a14e7db3522187054c8ff3ed2716d829f64d146819f73f20a15e9f30481aead5422dc9b7385ab352a26cef50c7dce490cfc65cec7dcad4b15,
  0xed42648c345d213260a2cc77a22b53245a91164a9d9a95117a599232622264c34fcc782a9427e8d936cd33c9f19a3185bada49a6663448b740c1426d66779124,
  0x1b7da642bcff20aaec852714659c5c829f64385d416da4d16a90a0b3f6aa849085194eff246ba13753c6d3f082a8cc449d4e4d993112459a185273ae0a850ef3,
  0x27ca32bc3faba2bd6d5769646df6b316e7196d445129b0cd8da4283a9daa334811c659b543d94e6588958ebb3982ad410537c6d174459a912228bada48b04619,
  0xc32da3daccfb324328c98da22a71571ecfb14f8da4ea732e223bd1b50c54903373ee72
         ]) (by decide +kernel))
         (br 102
          (br 149
           (chk 7 3 2 2 4 12 (p512 [
  0xb5f8a72fd5e49d4724f1548566fb1aa57906838c91de5bd1c57cec67cbe2aa094141d155a672385393be2f370ff559df430ef54d2790a2e9cad21ff1b45e874b,
  0x15342cb391e85ce4978b59ca9c455215a9de42ca
           ]) (by decide +kernel))
           (br 153
            (chk 6 3 2 2 4 15 (p512 [
  0x57b95657861ad4fb1ee8baac7da4636555433849f45e5e18e77a94b558e2acb1222195e2a277952fb32d434ed4f8da221d71b3dcff40e6e6051198a0e3ae4ea7,
  0x22aaf2722d62a83a169b0b
            ]) (by decide +kernel))
            (chk 9 3 2 2 5 23 (p512 [
  0xf2169f9ee8316a4aaae9b893a7abd7e4c48dbed372a68bab69cac29bddd5d7791b57caf20c54cb38dcc54f538b54c53b1470b83937324ab22a83187073ee8727,
  0x2f054c67214eb30d25a907034ee6f0711562e369d8ab7d911a58392448aa36889655d9b88d8f67daaeb520cab988a9146a9a7675cfd1b3dc245565b91b618c75,
  0x9d8a9becc7d2e729bd7ca9dd6361970b0a21dec9a9a171b988b53253f454f716a3bde67b9f698d7d75978cb8bd0c5f9210a385afd1145e629d91b28632ca78da,
  0xe2c3856a6489b5354e3857f1b167110bf59a7e7596354ea25cd3f889e75f978ef0892fe3681d0481966778f3afcde2e27f0b41cc440e768593ba890b9f94d4ec,
  0x75f59815777a0d3d9653d3729e9b9cca95f853d37399377bd7d8b19681dd54e222a7164f39f94f1de65c2d031533ee1681e2c30e9e9fd7d379093f14d42ea29f,
  0x796e7dbbc53eaaa78d90b59c90a2ab514eb3bec3ed67399e74f9791b56e76485150b5bd956909231b2428d8a92dcffbd9c2a70fb8dbbe6e224f38bce45b85a95,
  0x938da9e428b88a8938dafc8a9c2ef97cfc8a8bf22b1b2a32112145566779365fd7c908a78d9deaf9b8a32ccaf1aaa69cd5dadcec3ecf720a7d95242ca95ab2c4,
  0xbd9c2570fb2364d9d6b525d665fd7c48511454f759946af9788ac6dde1c2bf3bc1125fc6d21598ef47d7c45566559deaf8bcdcc1a06798bbc2d1b15585a6eef0,
  0x416c31510b2c28a966aa79890ad4af7dd3ca895f7d9fe152cd8e670ad54d2ac759c25bc5491111c595e26ce139afcaf96e57952a78d9211c5692428ab554d444,
  0x17e29c51e36a895f1614f1b41477b56be3ed6757c84b48bf
            ]) (by decide +kernel))
           )
          )
          (chk 4 3 1 1 4 7 0xa942cbf4548aa42c30a98db849ca6717 (by decide +kernel))
         )
        )
       )
       (br 70
        (br 130
         (chk 8 5 2 2 3 15 (p512 [
  0x4a6a36535768a88ba1f27455ae2828a8b5668cb1b2428d8a15799a5296a8113e878c67ba2eab6591b23cd52acb513f5b996385774d15e7bd7487ac2a7c9d4f39,
  0xdc9ba4c4bc937d94671b54b09aa49d064caad7e196b52eca529a52932890815194d3994d65976a12555e152538cacd14d3554266932912366b9d76d10aa55bd0,
  0xa79159bcec2a8fa55a6eeb1334debb275784db045d54432d822ebac194ba42b354b21112939d67192a384ab2049350ab26a94a384709d76d1aacd5a8aec9d2f4,
  0x23daec11c2b0a644f916eb17ecd0693057614e691557e1566597eb5668bb26e55b0442b35361d6cd24e8d9d6bf176e35b8491f4a71c479a8e51871cfd6b22ce7,
  0x13f4bc46d76e10e16aabc
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 20 (p512 [
  0x6aba26ee33ee832719a38444b369b2b16a70aa61b56122d9a38444b369b1b1c229c88926ab384708e1a0c6d9a9524e4ed475048b759270e7acbacaa48ab57f15,
  0x89759367f9c2b5089485395391b19efb2ad5e64b3455d34506b29c939608e23fd593069aad4a8d5445372dc2259a718eb38cafc0e832f2be4eccb40d9a75c846,
  0x3355619a8920e2e2d5e62654d334a34f8a735c4d20d16b7159268e15a9395283566abc9d9595190f9795928c77b2cb52dd3e142a1cbd16ada09391ae908f2c10,
  0xe421ab0f2d5391ff37978af518f33ae4e9f139af95ea68afa1e9bd35392ddd64dcb74bd1b7fa2d5a4bcc909f26aba3259a708b2b51122ac4393555bea946696a,
  0x442d54aa8ca19ad716a5ba9cba3045a95efb1f6e7438fb32d4739529392beaf5345365e51a4238c8f57bac4be86ff0c12bc7daec9c998ff1fec110eaf1fe9bcf,
  0x69aa71a1c2656a6aa8d5e2be879f6ff3846b8815b92255b369a090984813395eb526457916a319a19ab52654e6bcdd0f0fa6ab045796ea115ee79c8c133460df,
  0x15e14655a557e53b348597671bfc42ccd5b9827d847d1b7d956ad5dce430469555fe7591666853b367e30499355551f6aab346
         ]) (by decide +kernel))
        )
        (br 170
         (chk 8 4 2 2 4 16 (p512 [
  0xf69ba1e0d448b248a959a1665ba9a43c794aa4244b3485264c11c68d8fb43d9a30c5786acd90ad487a3e3049fa66428da94fb151aab6857b3acd9087f9f62b5d,
  0x94892043507f2dd13391415994e2cca7a19de287374e4ef9084f99f373fe5e2bc5abbc53592a7998b0d7d3929c713be36951c25b82230cb39c8e29112a6b8b71,
  0x3ed64d5166648a72fe9ecd25ecedb41d4408c244a141fd02c09d73966a9642254639862cd6e8584914a89548b725ebf134b3488a8aeb1b2a3338fb3683051361,
  0x33566384cd2dd4e50c7c9c8cdba94130a31a447f8fa9932abab24d2a8637310999887fa147fc3cfa46c9f8fac966c8430c75986953686199452acc91156a7668,
  0x91156cd2647d2844c982
         ]) (by decide +kernel))
         (br 62
          (chk 9 4 2 1 4 19 (p512 [
  0xfea7e367233497a869b3718208359b34ff32c5b966acd8cc1a68a59c87dbfceb45c3c6396ee756c548f9e6216512858e1464aa8566285862ccc9192631356f31,
  0x95acc20712b6a259b395a85babd0f22cc12c22764dcdcfb6093b53d5eb520a708e130d42609f74dae866ccd2b0652d59a47d473918e7fc84acc9c63982334a31,
  0x2ccf24167ea114e4ed664155e993ee9a1aa792d24d93346e73053ed9a30c3ecf257b34c14a8509f639cfb438e751ce4794154a304c315ecd242518ff73a5e878,
  0xca732d6a46d2229e1f6521687a2e19d33488c326690a84cd6a87d94f274856b5d254a5312ad92a24448a7e36a86368bd367305444509f629c518e10dd3b82a1e,
  0xb2cca12ae79aeb546a96632cb349d865d19230a4e855a8af0ca6398d3f2d485548c34c8c94a91b264c71754a32ca726ea794e53ed2a916653a456111b6594e46,
  0xcd236fb0873361f691175190e878c130d2aa1206a59869d8c33361f21186a6a764296d2045389
          ]) (by decide +kernel))
          (br 138
           (br 86
            (chk 9 3 2 2 5 15 (p512 [
  0x3a8eadcecffaf8879f6cd264ab53dde2d466b1ca39fe9b4ec759fe47d9b0f19ab3acb414de865a47fa84b51032cc8bbac3c328d21d6cd258cda9d0463b9d6f39,
  0x64a304de9b69636f651a7f2f4d81decd3fc9bbaccc759fe43cc9a6cbc7fd7487a9aa7a76aec7cb1879aec9e87410b58f8ffa793b3fd2b738cd878bb12247b347,
  0x59b34bf15f572cf5357454eb2236ab3cd9b4f938a7ab76919aef49e5e1df754bd8d1fc55bac8da7e3cd5f270f3c696f4f18dacabb3b8f93347d4f4ec2de3e9dd,
  0xacf3b7d8ab354ff256759feb73bc4be86ada3e95a6c1f6659e59b33878cd17b8d95f2f23657ddc97bfc2dcef66d3c8fa373b9bd346696e2b25bb34ff998fe9d8,
  0xefb6494338dd62accd2d5363ed5e49ceb50d64a511b40d533ae5629c3fc3e25a6e6646ccd978eb1d7334fcaf23ea39470f248ccd21669217fa6ca39fc2bcff4d,
  0x1e4a1db424
            ]) (by decide +kernel))
            (chk 9 4 2 2 4 16 (p512 [
  0xa08d9757ee1324c126c43cbf4fdc21246717e8794e2fca70bf9bd846ae113eef3c8a76482567987acc9bb0e86cd4a89b384d542d3415f6d5a8bf24559a0a9b5d,
  0x4a89a0a4479aee1ecabb08bf77aea25f113bd36709650d68613eef1fc892823296aab28677bed0f9c97d194c990a5417eaf2ac9a539221b48912f828f36d1d59,
  0x36134a5458ab9f8b31ae52c148fc3f2a30cb73bc8f2eabf16e19d065f82d3ccf21d2eba517e5381d88a6c5f8bf2cc3a709364d04dadca532b3a268793ecbf0eb,
  0xac2598b3354614d82d566d5449368229cb321eb70ab26c834ac9a3ccfb1fdae811ae2d5362ccfe2d4cb31cc332ada899ca9430cfb32a0a414b33eec63bccb2ce,
  0x51b2bc8126697a1e9be256d9c8ff9088d9e7395067e8919635511286630ceb34d8b32255e2cd3e2254e790b36a88fa9f7514f3f2ea5966e5d65f6f4ec35511a7,
  0x5846501d1aaa78d95e59
            ]) (by decide +kernel))
           )
           (chk 9 4 2 1 5 16 (p512 [
  0x8b34708cb29c26b546a9d4a92059ab514323cb0ab648acca78d8a79ec75d5c53c1a9115229d6e61996faa505da84c153caa2ecc3368ac9ed5753e428ba567305,
  0x331265b9463ecb753b5499997aeaca8548b3426e99dac50902914aada2048f05a9166d3682534ada42b3a2ea18351c56631d0f46d4e16f0b43d1b26c2ae36a74,
  0x27d0244b356a2d41ab350a225512b3612154a57c30d652a1c2b55b41366f17547186cb3c87f4bc46daabaacc8532c6aa9d1246c6398599dd54a31cc2ccd5246d,
  0xb353b3fdf618e5bab48da3ea72ce1e31d4214e648b1cbd5a3256b66c6d570c741e368f9ef4b23e7796f332668f9ef5d98d04a6827e71a89956d67440d359a134,
  0x4878da26869568f6d22247531d43390fb1f6ff3855a2259a23e90a6ccd15d7fa24546f226f2a95215921552b484908fb43946ff2bae150cc45699a4996e16640,
  0x2554f30cff28450895669870f0ff2559a6197e9dd2c53d1f568b72259a22e8da4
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
private theorem sub_10 : ClosedState 218 (0x2000000000000000100000010009000000000000000000000000000, 0x4004104006100000000000000000000000000) :=
  (br 125
   (br 162
    (chk 8 4 3 2 5 16 (p512 [
  0x349c9195255cacbb5f85fc6d0b50891a3689444859117785944488a6d2b751f426d76958b226cff4a8fb212422ca4e8d8ff386874b23646e9627cbb90a856b2d,
  0x2cef22285d0455a228dad59a2ecd48d9292531ba58b53fe5e9ea8453ccd46d7a33536224d5719094448da4f4b1aa93a8d21246a3a22cd5989331cab658709ab2,
  0x36a38510a72728b4cd1b9199ea3d5421e464ac9b8da7eb58394b3cc9989997a6c2fcb53ceee2ccbf1672f4da562217e39957214cc90b2d2785b342ad9246d214,
  0x88d2c1e2a738d7a444ef38d0b5a941444b559cbc528bb839fe3265e95a5293cf49792b46d230a2a0cbe12709e242e4ebf0c94ac599568ba893f4dc15d9248d46,
  0x2248d9de
    ]) (by decide +kernel))
    (br 150
     (chk 9 5 3 3 5 20 (p512 [
  0xac8c91b8e8e0932ad9a909fe58c3d1b17b119b85f41ceb21e83aec58b2ca59d67f96290b3c499965d95275a554242c51923599decd21683afc85d2c5dbfe4eb5,
  0x3e659ff0b13f43e16889ff774b85f96666a549196671ada8319a919ff511fecb8387fa229556dce2ccbf23ead196ff06aafcad32cff85d4c599465897e9d0ad6,
  0x54636cd12385844ad6717092328e1226536d51c228cf146cab4abbeaabf23e15aa56392a51e6e5063618e599d4a1a169555b2c658ef8593e919235590ba9848e,
  0xa3683a64b689343ce28db845693208d27126372da734ac2485a764e84955942870ab959769b6a86349d3f18e6a93fb7d1cbb77887c2d5121ee13ac2467563aa6,
  0x4bd83841ca966976952f41d7474dca55ebbe22b3065388fab687d0654ad5a3e936716692721693b5d0913a43d6f54d5654d238db352a1ec37a4d2324eab21e91,
  0x56162564ead07156b8d7a50ac4909de5e852e829edac6ad364e918ef1062b6b1d1c9cceedacd54420d9a25e7abd28e51d064cc9e1e47d092952712a41a4693b3,
  0x55de50d27718831d643d0b438d656c93a569643d239e89549d46ad6a942bb048d0f3886351d2b56523aa9d49ba955a0ff09d2732aec5b1bc9f25c50c75544e22,
  0x5519a26d279ba955a19a2f6aa52ab4e33e90b43ca350b1c52c3c9214ca5616ad875254eb38871548951c64e21693a54a916b5692b551525598ea56b8559e28da,
  0x4255a7d12147d4648556157214488f3eb8c54b3c4d8445524e93e52b5d7a51daa3fc26547b6a82cd24ea3ab29186f3fd0e20d46d52428d90f46cde918d526dff,
  0x90a2245bfc88cdc449371e685a128b568d5778e149cefa689542e22ab109c28a39941a47185953074249e9ceacc9d5aa315529537
     ]) (by decide +kernel))
     (br 90
      (chk 7 3 2 2 4 12 (p512 [
  0xc27d0e41d0f5f9fea125eac97e858cf7f8bf5349d50a224dd2113f53a6f1f48d472768fa8f0f42c53cac909238fa8e33d3b2771f51e1e859755953f88a559b35,
  0x29cbf58c893345fcac56ca494a4f0b20f1f20e25eb6a9cef438d65fc6
      ]) (by decide +kernel))
      (br 154
       (chk 9 4 2 2 5 18 (p512 [
  0x32a756d278d88dd54c91c47938526bf12756c48a1ea755841aea53c3d092831152881a3755678a3a4f7743ca749acc4dc90aa35550556478872ccbf8db2d2acd,
  0x454b4fc63c8495906a0c9e1629c792a44acd5319c49b92b485ae0e64d9048f9c5235392193aac87a4e42442ea688afa38b24aad055647d27478911c53a3c8439,
  0x1e27f1f03d55a5ea3c3d09326822129b2b6504bf8fa56990cf2ba8dc3e3e959d48da1287a14488ab4ee0658a12a525626eab4ee072329aaea1f273c83ba570f5,
  0x8488fa369d285364ed2f70afc9099e9791f23e835d592266aa4bce7236914ae462da710710d49d53adac9848a7b2490d5424299aa992a7c7c3554e65cf493d1e,
  0x88764a6e59cbc539073d0c710612a327a3687f0da7142ca3568f32ac369c487cf464d3576136b33c4a767a5493a162b4a363966a121691a36192aa9c4aaa7695,
  0x42c42eb74b2daad95ba0aaa37
       ]) (by decide +kernel))
       (chk 9 4 2 2 4 17 (p512 [
  0x4987a89fe5445952e870f0a788cfc29d3b549c277887a3ea795cccaaa232328e3fe569791f28e59a6cef88ce4669925597e50ec63acff5cea248e0e9fc9dab3d,
  0x9e539111c4932c458c1d669d2bea1a4687a4e4ad1f48d274aa22ab4293f4250f4452715293a12599965e8b332d0956aac59a754a4ec2cc59b357a6497e4bcf15,
  0x5b63d5d3bc8daa270a9e5f2721e59556779112226792684a1e8f91f59511a9a748790f54d5540e3e95903918498e2309329b84a4eab4a8ef43d1149c5897a4d9,
  0x2ec41acca12fe0e65c4db24ff53a8f2b10b105e2504a59469b3855a1c2bf31d43292c683a163c50742d1bac8c72ec4aa8eb3166efa589bab4b35084ac2d475f9,
  0xceb4e6d6ac9bc84a1e77b2477aab470e18793383a8483992ad98e26ce19b8951fce14bd664bdc60b655a6d4e4bd533857e2fc9ba6d4257cff54e863cccd77c6c,
  0x849099ba0e5d477c3
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 113
    (br 90
     (chk 8 5 2 2 4 14 (p512 [
  0x59977b95293a0e90bfc4fa5632c83a89522a6ab0b3e85d1965b976ada848e8cb2c4fa2eccb50a8e721ee2a546a1bfc27d470709b519d65fc2cada6e8fc9d5b2d,
  0xdccb30e2e2cccb8398d1bceb5f8f22eb1d51854d36518d6421dc85a2ed553458a166abaca393e2a4d583a6c8b962a52da535964866eff508b330ca904f4dc1c6,
  0x55266324cb4d9a5a1cdc9caeaa1c8dfe1fc9b2c48dd5446d369da87371ee7796323838890a320adc7f2fe071d1367f897c0e3b3514d8ba164854d275865fa842,
  0x51a5e3acff49e8259cbf9bc5c90a829bc1d0b0bf2095f2b68da0e93cdcbf2ba4ec8cfb451de4189d655e29b8a51fcb71e22490b953e95a3dc7d2c495a67
     ]) (by decide +kernel))
     (br 142
      (chk 7 4 2 2 4 15 (p512 [
  0xb0c65e8413e95a4bd3da19fc58a069b6493d2dc7b99627d469eab52e2245e9fcad15a65a5cf1919113f4ff116a340c51a7a28dfe81ab556a51927fabe9ba3735,
  0xfe8da07653c55a853f42c475324853c45fa422ad0a3aa257a29d6d15649b24851d44f86564c1c97c6c4b89b5193f9ebfd5b550c730cad2865b9ef858b911224b,
  0x25d0740c559e29b3bc64a5e3e8cb2c425c8c918afb2523485
      ]) (by decide +kernel))
      (br 154
       (chk 6 4 2 1 4 10 (p512 [
  0x12f4253747d031966392f85a065be3e5da946b98e61a7455616d52425064e518a348e167f88fcdc9bd047b92b859768fc8dfaad
       ]) (by decide +kernel))
       (chk 9 4 2 2 4 19 (p512 [
  0xfe0e30cef29636bdaa8a1db44d1eea52a44d9fe529665f86f26cff39a8683a84859965f9565f57542cef32e461571142e4efd1d61ce422fc5fc44f13eaf68b2d,
  0xb4658cb48e7a85844bdd3d6aa8442d962fac54a48c9f2ac6515a3990b2b6429e8a11fa56c7d11518a15f91154b545f8bf3ea6e2436d2ba9f8b2294fa833be163,
  0xb68c346d075997ea113f61943546422ac50adcb32f5462857f376a8c32b251aac55bf4bd30a21de25e9927d15649d375e9fa1953cbf52e2f47ea4ea3224f778a,
  0x2f410639cad3abf09ab6b24a897a5d89b42484a16c948eb6424f30e2128e71f46eda1c57ead0418ba1616f213dca928dde3bc0f4963fc2d074186496e7fc5d1b,
  0x4a28ba7e9423e9665ea8c5ec8422e8dd7c6d5b97b2f091274fa46d09445865356393afc7b894a8e2e83a36ad9bb545f9e22ad123e861bdca313aac946ab2ccbb,
  0xf9191107f41a4f173bca6c6c889de8fa2e49d5a50909284c38dd0490a3e8d856c2ca7849df551125e93a509215d495a36a73be8a49d119ec8d7e2ac50957453f,
  0x7d88cbc9991f84a5e95a1688a362de8b550ef4fd278ba2284850a768a25f4d8dd05922dcc913a7ea245592e3260e8fab48da0e909fa2951f41ca79ea844f5932,
  0x5ec7c84c8eaa2ad234be8b3713a1b4fd26deeac893cf50956856add422ac5bd34ad1454e4ad9154256cf45ba8c889174f545446b7272672b2b2a2a231b2b6778,
  0x5167a5661627acb2c4b32dca2b0d2e1ee9ea95455597d5f8f72fc7bc1c97c2cc2aeaa2cf5422850917ead2f49ea5effaac8c5094648cab6596e5e8558ab84a22,
  0x1465e9971f4ad2f78c2d110cb56911a2afc7890ba2c9c
       ]) (by decide +kernel))
      )
     )
    )
    (br 101
     (br 90
      (chk 8 4 2 2 5 14 (p512 [
  0x122e8f99e4eccf119cc9cc6e6e4ad3345c95c6c8b9da5294188bbe8a19e91c3ca9a570b0de4d90e21c794abbd564ac770752656d61a6c8592b5122eb3aa5ff2d,
  0xfe49c1cef4d9f4599552571b4a59a1f49519a528a550bb51177d144da5645d4d55e3e45d533bc8ba3e77cac8f9da64852a6495b68a5324a15495b418d8c345d1,
  0x1f56c745199e132416684cb34cf3ad1d43d5a335df350c31b56d85a8611c83a6d1721dde04b36a6cff9aa8477a362a58683894d45fe3dd1f4a463222ef528c31,
  0x8595a236889fe950eead4dc1c4192642d6d41d3652895c6eca26455a6d2aef0ab4dcf15496d545361523fc6c51bfe0e332ab87483a2e75db5de26d513344d99b,
  0x27290a370b1413c4ff
      ]) (by decide +kernel))
      (br 142
       (chk 7 2 1 1 4 15 (p512 [
  0x17ea149b99a5686935cad0e647cec3e95317648909ef2d3247eab52e07554cb4c91367ec7c4b5ee9e946ef1fa64ab556a521e555562ad922aa87a6eab31e3f35,
  0xfd5aab13225a70d543fde296b5d5b6514e27c7fa069da2ec921e97136709eeab0978788daa55164c1c67962649e31f568ad11bafa8677df4f17687899aad2a4b,
  0x12ea93b44a52b288a3788a33c506ad152568ad49962bf0d73
       ]) (by decide +kernel))
       (br 150
        (chk 8 5 2 2 5 13 (p512 [
  0x65f45690b7696f7eaac43d123e8ad4b942c74dc42d5366c6e3ea50f7858a5a8873152bf2959a14b4b17f777e8769fabf2947eaec669da52acc529237eaaddf45,
  0x1839ab52e76942614ef18e3991e77a6f0f12356986977e8fd2667fa471112a6695aa9c2c54c5c21ec720d1264bbca1558ef23c87a0e264ab76bfc7695656c6e5,
  0x6247c9f174ed30c9bac4789622a47359aac6195642d093c64687a85fa30c599868f27c859ee8b90b5b63eab10b8fa8647efa95dd45697e55c6d9a950e68d9de4,
  0xafcb350bb483a1631d1b18477878992b57e42d0f55b34548b183a22169af650a32ec55947393891b6169a4245f98655c2c42daf4350885aed372ac5097f0747d,
  0x2fca9c7d230bb28c91
        ]) (by decide +kernel))
        (br 154
         (chk 8 4 2 2 4 18 (p512 [
  0xdc0c8784ac3e7ab39ee85bf5424de2210b81aad0f26e5fa1e2ae229528278a6eed8d843d596c541339e481a164453d87a469515a4ad568789ec3d0b50bf54b1f,
  0xf92b919922a47927acd8784bbf50321c8f3c5213b61625667aa64d93b4dcd2afafd879da1b6163b6427baac81967aa9da85ca448d56769514861687b1d5a0da4,
  0x3c4858c62ab0f6697652c843f61f291fb111434bc97c2ceb84855ab59b231214ad9266a1e529fa888cd3f64642d1b4ad2948c94a46fd50bbca0848d55415
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 17 (p512 [
  0x5a894112a7897e58d09a587089f4385aa15567b237e92912abf46d9a2a4ed2c4fd12e94a363f543230ed5f9427ecdcf10bf2ee12c914a424a5509117eaaddf45,
  0x55595561630f2ae52cd11f5591f7542876a131f284ad45cfd049956569e6527f91f4a48966c3c768fd384d73b4ef5590f28270ab4a194c8cc952cf452942af8a,
  0x5fc446797e87c7c7fc8dfa43d9a152cd3fcfd45ca09e240d1153aee8b94d246cd87c7c64952ef558beb24a1504f10ef90d9443de23fe461e31f48eaafd02912b,
  0x919293fc7f8ff91929b6a94a9a527f92954cff1ff2350b0c5fbc43fe466b8f177a7c43d9aa59ee2a7555d4a9c44aac8cb6a963e2c5deab95bf4789433bcdac28,
  0xd4a0589e4cd8791f9ba965212e50b1cff1e2950ea709fe61d542c41d55aabaa89da6eb0d74971f54a18f5514b752fd4221d3b2852a78c7c8785092aa5baaaaef,
  0xf95345cab77cdc908b177c8d42246ab0ad55a6cef4ba941425899b852b55610b9daa6ab2a4cf789031e255861d550f81a557e1b4aad4c99b3e6e2debe9e499cd,
  0x8daac8f3c52b0baa90b1f21212464a3d234a884a856622f1b5d8955f9214451710a615552fd2a44c2494a3647ec688a6d56ef1ae35c90c8e162cc957788520e8,
  0x5945968675c8c3355d5552f91c2c58c45171e23a90a554f18d8a9942618b2aaac9a8adb1b4d82c4df1b45c5fc8e17072162b4c715678a545097e568
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 95
      (br 141
       (chk 7 4 2 2 4 11 (p512 [
  0x28bc748598630eaa30cb31b96b9490b9389b49d761eca1a1654b0c859669b1aabb968b51867129cef27e12eaaacdfc3beaa5a94f538e8d5284bb4b453cae8b07,
  0xef0f45c57d36708a9c2d9a5dd1488a1e4250b66cd44aa566493b1371142eaa5dcb4888eb5a8bd17ab53dd1
       ]) (by decide +kernel))
       (br 90
        (chk 7 3 2 1 4 11 (p512 [
  0xb2fa6f2d13791a06618ad2248f54873c0cb34dc744aa568eaec485112c6a32229b6a90f4e85ba1687cb5352231d758f15d96612c4b5354ea6eeb11737ace46ef,
  0xc324eed40c3dca7958cda5d1466876b0ca3515070b1476188fbb60628a8385a6ca295a5fc4d95ad54189
        ]) (by decide +kernel))
        (br 129
         (chk 7 2 1 1 4 11 (p512 [
  0xe9510e2f61649a2e5ba0c7ecdc2c32b2474b0c924cff3b11f7e8a93f6a275aa843a2e6693b9b91747a2d2a212285db552569ba553633466cac9129695bf68b07,
  0x253554d4a126a4d53faa9424a64611e94c7461bf6da7126a7e8da45d1
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 17 (p512 [
  0x58d550977295dca74dd4b42c33517598ee938e1558cd75bbe8a2b70b3ad1f0e29b90942d2acd166859d6ef9a8cd2b4d74dd111769b97f4ddae3addf554d63b23,
  0x669da165d90f49d57948bda12fd49ca34ec93c2d3b7f1fa9dcdc254d584a9e0e0f32d0d53da428b96e4b5c26ae4eb327a43dc2ab1115f65aeb778a14aca32ec9,
  0x42d5aed2a72d10b54e5a75aa965242aadf56110945d7651bb4858e648af4baac29eb029d2ab374a8d528ca92747397643a16ad0348e6b330c1ba85aa9512a4ad,
  0x6b90721283a2eed355762c4732ccb0aa711425d64d43ebbc96c1c90854d1e6697695554c7968ed9a8872c69b2446ab84cd779174a60e931364465aa385cec888,
  0x9ea6954a4a9aaa948e16adb63ec3095136949077f5b5870b1ae3b51d738f626e16bb136a7839451ec2c4ed4aaecb189fd8d53559770b77cac4a9ce41c94c3d21,
  0xeddf4583c2c8e94b504a5a228ba42afdb48ba175322ef14a894c3c94c2eaa42d0921ea5a3b6d9a86acb5451da5697ae71c2bd8ed4b4fd588f14a545549215084,
  0x274b52661976d51425d893bf4ed7891f444fd21ca697b274e9755352d28ea9ddd4347a54a38a330c519876d8f8d588a535525a94aaa90976888b1aa74719a912,
  0x2945e8628b170878ba235324278a2e4d4cd48976a31923561e788ed5162e4fcbb96a534321e908d58b90f50d1719b214a92d0f6a31aab73ea0dde31cf109b52d,
  0xd55124d55526aaa92950913632f89d2ad1711e4ed6c4ea6d2a17afd3b449d2a47e6a9d28e1be4e8ba3d29619550a9c7d2745d564ea5529418950ab9ac852f26b,
  0x1775f1431ee1e88cbcb714787bbc9aaaa9486d1ecfd50855
         ]) (by decide +kernel))
        )
       )
      )
      (br 119
       (br 90
        (chk 8 4 2 1 4 14 (p512 [
  0x8af4ab0fe334bb43d2655c6c1066f66c8d121c24dc6d42b319a334a35389f50846cd5669930b1115b94e87bad363551741d2323a9690f3851d2963675af5667d,
  0x1cab49dda28d35a28a313e55aecc9444439455d9469b216cd96a5421e168b9462954b0e18d9d652870d368b2d5da849aa5a27c969dabd2ee360b6cd91824e2e8,
  0x54c8328c99c84649771b1922172d3b68254a5711177072428e99b0f11d559467588788a9c858a314e9b93a9b2
        ]) (by decide +kernel))
        (br 93
         (chk 7 3 2 2 4 11 (p512 [
  0xd3c66a9524e7888b87a243c9093ac8f033a654af143c4fa3647aad2a11e4faaca28d74a94aa176852aac2ad2b2b21f337ecb49784f533214bc78a8d4a5d5fb1d,
  0x9b28d2f1462449b2124da159252bb48da4e20f1b45d276490f2822a656ab7e884b244ad56f
         ]) (by decide +kernel))
         (chk 9 5 3 3 4 19 (p512 [
  0xec8e8a21efd42c6d2c41af0b48cd543d56c99a8a526c6aa9aed242519fa484a3246fd55b1c1d64d4fca5236789069b6a90f7eadc9090f41d1b639ae76ace5aa1,
  0x3d6e3cc99a5e85adcfa42c4d96e45ca9a86a5c2c8bc8d56c92cdda10948e1e83b1dfa2be85aac4e88950d335852b5b8b71568bb261683b54fd04d4a53a839da7,
  0x859aa51866b250f75adc194a764ac4f13e92a13d75a362dd2f0f3c4c75991f4ac7bc2c85992a996684bb4649db1d1e6fd2368591b769e69555a6c879927590b4,
  0xc55926444f2bd2de5a26e78a163a4b4f13368a890834761e78945354793c5127d75acc78a36216c93f5093c464a231b13d669fb0f5b8a30855159a14a64cb50f,
  0x58787b21ebd45de27d1fa9ea4e6a8a541c7d969c252c6ac3c8b66a56464a488cb5351da6a97a3b52d4aaac4a96ef18d8f112747d179689720d9b3d0ab3c5aa24,
  0xb156a5e5c335aaa2cf45761f4f968a59ae70af49931c8b0795eaacf119a19aa59e5212426693a78e154a336ca6ac3cada96b727645a228b93b1ec4e98e910f2a,
  0x499a2dd4e3c4fa2c29ec5d0908355bcd330f1b0c2c4b877859812962f231e3074aa8c20daa4754b3f445e5d3d448669124e9e495a78d552d212b66aa55564ed4,
  0xb0ad695a12bd2c52e21446daaf71db2113e294d546c9a8714a768653b51b3557a955584acf51d1293ca367d19a6a8fab719ab10a0cf4aac757b11425d6a72468,
  0xa945152d4ea9a9ec9c84839906d72461649e46ed2364893a52d1b4ddda1849d53d1b968657e91b14b2d27aed0cafd4de46bd55a547d121638bd4196e3559227a,
  0x19ab742cf32a4ab2124250b668cd9084fb34eb651111da8e9ef23558c92aced85a943248f4dd7a26a9d4fd2d46c650a91cc8b96
         ]) (by decide +kernel))
        )
       )
       (br 131
        (br 83
         (chk 7 3 2 1 4 15 (p512 [
  0xe9424b2a72762c4f9ce5643c5493e93c8d538d92128c76a84789aa9513d4847939a4f2b0f71b5d8cd2553d0ed67976a125c28652a9a6e5db9c1fca966ad676b3,
  0xb14857a1dac94d88eb9d466399e2f4c946d2624ced5ac0c738ff9590f3f66639cf13b4d54747394690bfe465aaec1cd03458424692967a7b9ec7b8b53
         ]) (by decide +kernel))
         (br 155
          (chk 6 2 1 1 4 16 (p512 [
  0xb57cf1554669627bb0c3569aa29515ac5cacd041bcfa56c745359f0f8daa62a4fd1da30cf73356a78c6e4616a424b591b34c724d4b15949c6c789425ab3e76b3,
  0x28c486f6a585adc59
          ]) (by decide +kernel))
          (chk 9 4 3 2 5 20 (p512 [
  0x28a33dcc7bfa0c4e8f15da543dd557e91f50d061c4fd274cf4abb4294c391a7623efd12b43768955acb430d0620ca59085cd21564b19c37f95a36c34ab5566a1,
  0xc2b35aa6cba8bb33dda6a876aecc940cfd31c28ccf769fa63dfcd541843d2a7b946c32b4789fe51aec556164d92d4a54a5195a3c49ec8d76ed6b945554c710a5,
  0x1da49c2c49c3ce741aed5a39c24d5a39d0f3ad54739e34512ed50e73c65681a363f4cd87dfc8d8cf1e46f7890f4b94573a5566216c90ed4a9aa41aec9f0c34c9,
  0xa2e54c0c61c8cbb05e9c345669da955aacc5d8c985a0630cbb3890f1febb2c4c93352a324c712e25ce6499070b1214a61673a8c3f4ed42ca59e5e212b4328dce,
  0x61e461a55168312661a5625a5e1e52c52d4a549c32b12b4acec254b154ca9e465645e068f1da7e92bbfd149e9064ecbb1768356ca5ce47466aa47f25b2711d70,
  0xe5763f59e959d8c30c31877f95a96830c8af4d61eec345a541c6569d92af11161878b186f12ff45958bd31e772d4b8429e48d923789aa9520633c6792e5648d7,
  0xb2a65a3c5da8ead576ad1764b63649cc39585546cd5b68d547d170913855ab292b2eeff234191b24438656a7a3646d7f93af45193ebb246d74a94b28c3f5c21,
  0xa312254a546b9c47f855635da79095438c62167fd2d4a83083a5a4c998f233c939da8e4b6470f23a7f9e212b234cc28a4cbe28d09474ee246ff4188559652e71,
  0xeda91cec8325494a2c52e861655565a94af4b533ccd28642aaafd4184184e654ca76d5476a14e213ebd2d4cf334fd4ac2d4616aa9cec8b097325470b23b1b498,
  0x27b2b0d68b0a52a63a7ec0c6192e54c2c1e4f187aec10e5e94aed3f50f619465d899a46a57899a95045
          ]) (by decide +kernel))
         )
        )
        (br 145
         (chk 8 5 2 2 3 16 (p512 [
  0xf40d09aa9752668257c9976866a9cc94de3a47576505552ec5daab0b47c56aea4e8ab27d0359b352b351b1585865d9d63acb33f9633dc55d0d2f2761649e2ea1,
  0x450366cf478a067f8ff9c89d70a222faab3c4ff4eefe31cf14bca9c0c7ba0651bfd115393b3ae6e43cff10f286ff3c50a2ed4aa74dd5b1d156858afd4d376490,
  0x53d9a4e57b531865d9752657aff0f29d3c52a176ab31ca0965296a6cd56911146a9b1cad2eaa59daffaacb44aab62562e888a5445da538ad2a529166a9a53174,
  0x117216ad06785875c9cff111c29d64e9ef0b4a8f756d94aba7288a5eafd547890b112cdb2d0c6684d3249d54cf10355e99a835291718c89176
         ]) (by decide +kernel))
         (chk 9 5 3 2 5 19 (p512 [
  0x3a8e2b4a143d3323eabb78ad10651d86a5a66bd3b5fe1931147caba9cb6aa174cd0ab4a9437f5b443c8295aaa31d75568ad555dac92b6192ad6692776d066b0b,
  0x54d275eaac3fcfd958eea196aec4acbd969fa2453acd12fba830942326dea9aac9d3fe5a53493d95da1fa76aac7ea8577414a84458e7fa570f14155a22ed30eb,
  0x2655b1fe835295b1c438b355a50cb6ca2acff1567fbb4ba94b0f2cac90613fc9d49d1196992cea9e09d266e62ae572d6184ccb53ebd142be8acaea399272c5da,
  0x9539389d4b6eacd4ac5c29697a56a1c3c1876fba9322ec932ad5a50cb4ed10f7e9da2f4ed4c85689b2dbad6c242bd1fa8b559923b521242bb32542835292717a,
  0x39bc3d2b1110f3c63a4189e90f5bc7464b34b7ac278826cb6b61e31d41dd49ce54ed21e5b9c2256cd3b6b640e6ead25aa152855c9c3f8f12f4c9c2bb5752a238,
  0xf87935093164a75f5e7410f393a7695cb429d565ebfc7ba762ad352a65619296aad533de4e8f1da47cfd2f49ab372779a7681cdc30cbb7e93b4ac7e99b335590,
  0x6b8fa562a4a54a666c32dc4b5fe78aed2f50c3c9e8935293254861bfd273dc992a65a25e52c759212d3290abd3252e192aaa95654be6e4749b3f42965a871d72,
  0x5e8ab669031d68ea07ab4498466903bf92c59a3a9494317aeb5d9034a59a64cf6760e244c749e90e2fefd4ab0c8e8a72b4f22573d2b44ad569596aec9db36661,
  0x52e522f4fd6196b32450dfe9ba256e52d374b4909e2968b3a5a4e112ab3c5555bd7dd609eb0cbd7f8c33ca52fd3365656d6310f4317659cae5e3f4eb24cbb0fd,
  0x12b44ccc3254a5e8a595b0c4aa3e54c7fd54aaced4d8ec0ca11d68192d2ae562a2eb40e3f0913526a585654aaac63a85e72704dd2e3a
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_11 : ClosedState 218 (0x2000000000000000000000010009000000000000000000000000000, 0x104004104006100000000000000000000000000) :=
  (br 158
   (br 80
    (br 131
     (chk 9 5 3 3 5 17 (p512 [
  0xb3f5c6354c32ed2d3b5fe32464b8ca32cc59afc3bb0c59aec599865da7e46186414853b5765fc8e8a48cd512394a8abb252c32527e976e32d648ce35dacd4b27,
  0xf75b1825d9daa7a1850dc71f1454edfa186e3a1c8c3f4e323daea2a77292864cd5f50e8a9dc5e0a41482c8d1f70a94254bf35437ab2b3959054a5762cd057d93,
  0x39d23619929dc7c6186d25c9327d960ff4ee8e49b2d1618709354d74ed671712345d960d77fdc56138d2abb7e8b32467691e6a9fe438bb3ed2b91176569c66a9,
  0xd225dafc2e8857692d8292b4b5aab325a82a86e38b84fa565fb0cff90d149692d91a128b88d6a93735487197290e328a59ca42bd0f3965859b2ce36193323099,
  0x7054a4ad354bf918aac7e12e112bbfa6e2527ea2dc615e8d2144693e41c1496bb5963844bc152d5857e50d8205f57bf4ed214c35d8949399ba5a42bf439c1451,
  0xe4ed22acb544b523549368f8a1c7d292b648a8723a7850e3ee33ec27d1b236b87ec8d17304585924fb5e77051967d8fd4fe529c865c15298b8b32b627241bc59,
  0x15347cff4dc4aad284a6eaccb484923a189142ca443d4184a4643d6524729429171858ba3f094e49110945d966b9095fa1d2afd15e9d9f
     ]) (by decide +kernel))
     (br 139
      (chk 8 4 2 2 5 14 (p512 [
  0xcb8a8e5ba5247a2a0829b8eeb72a446a0c469823eddc4fd714cd6e9092154d15d625ab72a5217f89b96641956b71fe7f528ff2967616655c8d414b44aa964ed5,
  0x968d11a4e9392ed869daa42de9a4cd060ae326e9da06384c31c261d1d9624f4d2344253b369330571855986d738c9396119291a6ee332d1f56c56562649da2af,
  0x2ae0aa965c7c6493e27cb35b8ff246d7a18c13264e13e48ccb506868d0833c90eb708726c9d4a5846b2ac20d769ba942cc9d388d74e5713fd0c4192a20e2a979,
  0x848a527c996192f5da5485065a96e2acac294bb44ed099bc549da567585bb24a95586f2dca95d8ed9488d18646aad2926e4ae12425719dbf4679862551e94b84,
  0x19679276
      ]) (by decide +kernel))
      (br 135
       (chk 7 4 2 2 5 14 (p512 [
  0x66ac7c1e452cb582648bb23c790f62e9e658a9467b544599e870ba6093293a562afb0eb2ee5e919864ed235593b644559873720a4695acb8f9aa324d54bdf6bf,
  0x4cb39d8bb94932ed25e7892a52c5413599a56c32cea64a505274f191915415761d6c9156bb9d84260acf3f499ddc54a8699a124dd4a67cec618f1a18f19ac8d9,
  0x1b54acb0c34ca54c92dc59cbc47a6e15226aecb348d561
       ]) (by decide +kernel))
       (br 143
        (chk 9 4 2 2 4 17 (p512 [
  0x5384d59a86aa77052b5521e673cdc5da5a9511ab095a6ac5439d472560b0908d2bce182a12a79385dc15151358aced0914e2ad7659992324c18a95a6ac9d4afb,
  0x6619db3520a48b8420d0535d865c67630d3b91bf52a19c849c32915661cdc50d8697bdceb598215864693670c14ad54b2c8a9053249d84a76083a3977057090,
  0x84adc5fcbe06e32da9a8ba215357691a4ece1828ed32535455030fac31c29dc8dfa26440d7738ea6212f79daad474bca9a07235290915691a7667987052948aa,
  0x28299cecc58ee5d8c92edae83176589665b959135372558632676a582841c55054dc4a8b77ea2a3049552b0c599539b9063dd2aab20b47087a19fb3b848418bf,
  0x60709176959665fbac4bdd6ed10a3e855afcc9568992ad2327655cdd662452a25a93a544a966ab137a0a654a2aceb4389562c2ded7592ec7e91a2ecab2352ad7,
  0x52d3b3ccf64d8f378c151502cde69b1e73b82a2b3726e2fcbb0fa9d0da4ca960a56ca49fa564ad927b952ab0c345
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 17 (p512 [
  0x5561274f2304cb516520a71964e558aba1b04b118255b24b352855c9ce11c2a720c419564fd27999628d32c559e6955dbee0a17e32e6a549aa2ad8270bee0723,
  0x94d72f6ad9e3450a74bd3e4bcee0f2a3a52711fe8632d434bd1a3549fd0cf14bd52eb3cd4f13eb09673b30a709454892e324b1439ae2bcbf2c4c94d4a93867e3,
  0x7990e3ecff30d327d1fb450872722ea549a3ec669b8bb3cc8b2cd32a51166a92a4f8ff2ae86bda4eeb718a1ced454d475a76e330ce11e67095b56b5c70b2e562,
  0xca5355671582c9c35d795286aa966a2c45fb548717e439e6adb08d530672304bf162304fe93a94ad28a95a185590eff3cc9f967271ab3b0ad599164ad647d886,
  0x66ba5475895264f31836112b437d8951752f16e4a9069921dc6a58a8bb3044696252ca49d962ab1566bcdc38b245d9829b93750d2a304bb5286095f61a29aa2a,
  0x4ceb95db425465a1c997d9e6a528ad58a89584c84b08b294b414ddc6768f315e64a6e3047d4f8ab4dd66324b36abecfd17e9a9921f5fa16ef33acbb59b8c5d98,
  0x9e216eb8b24f11ab033adc60afd366eaca8e9aab44da6aa51aa96d0ca6cfdf62b535264ab56473bed7e38d972b1453fdaa50c9da869fa064dcf1718c92dd035,
  0x37998d515e5ba1c29676ab969379abfc608c13249f9dbcc2b5925d89dc14da50ca34a8d750d823acff2b2ad135569b495389374d53633c67cdd3f4ce5afb186b,
  0x6597eeb16e60cccb6a8627ec9254fd1fb
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 125
     (br 147
      (chk 9 4 2 2 5 19 (p512 [
  0x1bbe462249529ab09cf1522a73c850713597a8e83c3d263bc212e3afa86ab5ac2bc9682992a1a0f2307b91d1c2ee0a87cbc4265eb5956bb8f15e545a3a4d4ebf,
  0x9f325fe2b64aaf5e2ad57c544a9de4251507687115535671ccb35aeb75f55a8e22b6150ca2a55ce4a43dc3cef97856d854341c09a7f2ecab829c69aa428aa54a,
  0x3cc932edc638ca72468a95608c9294cd13723cff5ea0a52a9c5e99ab3159506d61e69a2acff668912c4715d94d29ae35158295185719379d9ce38e4658cb5cfc,
  0x99253a5562424952d2eb1370cd4db1a8284a44718b156a8c255c6449aaa2aec53ac248c823cd4741963586becd598632cd5b50c7195684d849d9ce91cdc73a9a,
  0xc909e20a52a4855b3f12b09648b1a9a9fab43ca5484b227795935477c2523411aa424eb1b55b6114aa2c85761e266bbca699b370f284a9c3ca12c91563fd7684,
  0xacff6aaee5b0f26e24278ab52b38c23d5a44a6e77877c2682915599a504759c509234cd538e3424a70759aca73ca12ad518f1484ad25450ece4f86adad433cd8,
  0x76951e6a38a8bcd4744a9e0a59e0f1f1217f9aa2c66a608799aacd305663553e26a90b34c12f490a6a6aa54895584acd57614a66a6e94acca096260aac949fe3,
  0xe34a8a512aaf3fc9b91e4de0a968af7faf47faec2f60aab44c24a085195eff668bd2545e976b335cd1a0a6acb46aca458b36465346590c1c61495668bb1566a9,
  0x910c238a9c5dacc59b84559761e4af28a9bb043ca74a19625eaad4e2ecd52f5669509dcdcff17958a42a566959141668bd3260b6b19a5ed342b4af66bfc
      ]) (by decide +kernel))
      (br 68
       (chk 9 4 2 2 5 19 (p512 [
  0x45ea5a17b0913a48b863e17ed517e30af42fd7a245ae275c343918cb35caf4551f648d54ecaa9763adaa9c90b235491f2c24c8bb8fb842748f2e90a8aa454b05,
  0x5647af62a334334bb84b843865a26509668ab5dbbc66aa55e0f230c54cd1566ba6c88bbc28b21644918ad0d924b47fc3d0323e87c241333721d4523ddf1565a9,
  0xef0715e9aa489e3438ad14598a9a861769b952bd88a468fbbce1968bd17ae124511849391cc66952bd908919e6ef12277a8a2ae12909ae4cd237faec1e52d21d,
  0x9d59b54fe156478f15055a6ac542f612cd7795954a14195de548954b52f2ccff6a9654b4d544490a5abd83859a57218191184866a3481afcb3057c45334ad7a,
  0xa79e8c48ab26693f99ddc66a6c5dd925e936ffa1c542342f5379093a8fb352a50c565535e97e669232b1769595b1f8ac245e8bd8a9aa09366accbb4d88aab49d,
  0xb28ea9a6e3eaf45597a5db5ccd1665d95ef3095aac8f5e94111b6156d643e9225f99a6a8ab23c9b95eeb3357b770ab5e99624d9b4f779631567899af32be4f99,
  0x6c9d33cc925eff88b54649fe708d520e90accc96693a1ff550a9668fa709ff2d1ab115e99475856d84d5ac8af6692b445215f8bd335373e8ff17e59b34954d8a,
  0x41c43e4225ab2c84a1c3dfe8f93acd40d11286a8a0e4d9fe708598823e922bd2
       ]) (by decide +kernel))
       (br 74
        (br 145
         (chk 8 3 2 1 5 21 (p512 [
  0xd57c144e566445ceaca9e4f8cd4e4ad2fdaa1c2bd32cbfa298711b114e55645453c44bf41e7627dae2a535415394ec0c11696aa321668a0cd539283438a9aaff,
  0x852d6697a2766b9632da1c1c39b844e543a8963588a732d8225b51454309828d4d5ae63d513ae762cc2ccf665b04bf7089927c714e438a6a709ccab1aef317e9,
  0xeb2153ed51773cd9a35d4a718bfc98b1ba9475d4ab54d3732cbf2fa78982d7334f30bd3062266d15de484f16266a19466bbe723c46b9e74f4fd47a1c544e49bc,
  0x1aeef2945589b99671469373f8a94eb345399a2cd4a1dea8a9d37558
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 20 (p512 [
  0x79baa94cd9ab13334b5fe192ab33c5ec84909e2489215ea0ad732309156cd1535158255a94908bd78a1248509a994ab1272ff19a1ff63306663fd3396d068715,
  0xe666bbc9ca420df3738d5f4d89f3cddea53f864d8ca56253f19a529794fe6e71c84b1ab2424b3413c66a26c5297b75514af15ec3a6b3726b3f0e3a9a7e295361,
  0x2acf146ab5360c18fabe64a6e0a2f2c12c454cb35accb5593e79911a2bbc649824f860d7dc6304bb38e8a55a6d4a3c521334829321bd624854538ebe78a6c4f9,
  0x53d2b2da66c3c84cdef221e8fa57473cc27e8e79ab4cd28f450ad514eb5599b537794d29ea6c84910bf2ccc9908af99d7cef1c6304b164a8e3bd26322389cce3,
  0xb568f329d07599074455ecd19a70af54a16664bace1266909414861e2accf81b366b1f1061ceab1574d4be124ee6696c145697e3c49cd4ce3958e3334652b666,
  0xacbd2fe221aeff83cfc5995e1feaf324b383a1f3966c844bcab33c4fd21a8ada2bcb39cb3622968b34b45d62290b361e8185394626ce155a5e3850ecd8492d0c,
  0x68cbb5c6b9d69d94b52cac6b9414ad3b326d6a6c246baaaa6c0caa94a96c3c99867d4e6f0714f87a5699aa343212878e743d5657bcc29656649e74525608257a,
  0x7a3349a99aff1356aa7c3354e5697acf0d54ed03538d55d8d54fa72ab9586f17e9b2f4c109f24cbb888a56aa7266bbc35583431067f9af51286b196c3c515434,
  0x9cb344e59a9d9de9f8bd152cf1669f2ae56123673fca2d1cc94ac7f99b3f10e67ce65e52d2f4fe6a1765998c87256ab5292d4dd2f18297a9e66d51d67f8b3669,
  0x5546b82ba9449b5c20caeab9b9539592b35d76ef1525152d4ad7e658ab0a641cacf35795129d7a3cc5eaa72b2572f59896acc8d32cc9
         ]) (by decide +kernel))
        )
        (chk 9 5 3 2 5 17 (p512 [
  0x132455982669aaef9c9590d5325d652d1c9dd3c55b34aaa72ff2eea7ab33fa189693acd2b699b54858395f4e4455754e48f1f5950719683a5f4f2c283cee0723,
  0xff3fa1c5451d4e41a423fec29b8d73cccd0cbc39ae7999b5953cba89f6597e585ae7999aa78b44fa6eaf7785651ab4d8cf319b21243412c2b12a6a7a466a35cc,
  0x330cb99a444dccd589af2b9a89a992789413065b0f2ee6b8ff338d73bd8f59d77b1a5a60ccc9dd1c87a67032c6758d53c61e3c52da3cac798ef66a124866aa99,
  0xa072126e3ce3e90bbc43ccd3ce775f14e1e34d2955326ea99e23ad935f4d89f3cddf2b3f947335410712c51a156c92ed4a668c99fc843368258a42504ff6ba1f,
  0x395a1e8fbbcb09de3c67f5fa38536c6acccc3ce3e968f399bbe82242c951c95a076b0e2539535364248533afa6e764fca9b1f33242324bbb6a6dfe3c52d2a6a6,
  0x50a584a0640d0f2953f55a0e7fa159b210c98f860a6c8d25699a6ecfaf89b3bcc148477b35097990917196a56908a539ebe9b1d6efa989111a64a5696cdc8f0f,
  0xd17d66a729494141c83ca5aa0f2b1244d54a470af54a2c50a504cd17e5b54153d9b039ac7c7094a385432a47d5043feaaa08c95048b35162193351fcd210532a,
  0x19133ca09fe66b55394a4bd0b1529aa356a32
        ]) (by decide +kernel))
       )
      )
     )
     (br 113
      (br 86
       (chk 9 4 2 2 7 21 (p512 [
  0xb96290a4f1d7f84b97eba8b0a82a5325821fe6bd867e90c566a2ed874dc5dcecb32dd272fdfa15e7bcb432dfa6aa86ff286ad9772735cba92752976aac760f23,
  0x9c61eb2a79398e8c15854a3052d9392735e7f4324eba95d5555b57d4f3ad1f5be873b1e290921649216a9213c596296829f8a86acb450ca1a349748ac290c544,
  0x2f16393a4c79a7de31d0d55653b96a4214eb715f4e52f4894a2ab5f54eb2eb53c4bcbf485de5c52114a6bcfd872bd6e60c743194f4fd376bab63acfa56cbb59c,
  0x27d962c4bcc0d1f22a9acdd175f855c5d375545287142a72b106bade85baa6a41eab516493b2da9ad4d472fc839565fa067fd56422ecac99293aac8f9d6b716f,
  0xd172f2ef11f3beb2f12a69d9533ccb78f8bf3c65f413fe2a29452b54799e2165d65794b152c51f0c960c2458bf442562ff1ff0793cb4b8a2e455176096e1626d,
  0x264b54425078fa2f291aa649e26b45b93b46cdd4db6a13210b091f3fe82ab325218a84ad571535607352a2779fe5297e5b4a56a93b2f52135d1f839fa8491f4b,
  0xae5f9e337078e451fa196ec9958b1a7f592dcadabceb1de8f926bf0eb29eabac8eb5bd05373fc11e82a7a94504ab609e29b94ac993c544897e0bf2c92e20a468,
  0xbf3c66e0bb591bcb7a09415854a4dc32de3432dd9235ceb16e7593257afcc4ada52b24ff97823a6e5ba447132c75bc4c10ebac9fe4ed4ac99986b9e675bc4c11,
  0x17ea0c250719635d53788
       ]) (by decide +kernel))
       (chk 9 4 2 2 4 21 (p512 [
  0x2545412b652b16d596864e9c5f9923c54e731e68fd3c2ed5e55a864fcc153c8c30523411222ec53b2582a5176fd8a82ecc32ce472d177218389aafc55c561327,
  0xd66baf4a5304ad996153bba8abd75bbc2c2c152cd429c992cd7a2c24d0cd4a4853e27d4f61d0c57986fd8a8a8cb4909214692f074d4a19fa9ac55ff230b3b0a8,
  0x6aa0a32cfaeb08d50e0ad723e415ae1516ac450550d4b3b8b9552ccc12f427cbb8290525d521935ba1b0c45d764b93e5999625c6f1ad5f3b17a2f51a54b5e0e1,
  0x2f54a1eefd2f5866b8cb2ec595335e66e4de5e5ee8eeb3cc55ab6f70eb47d6218522a50eb3fa9e3c51ad71611ee75d16f647d664fa673b828d550c7f20b5911f,
  0x4a0922ab7ec542e99296917a893b0c321cff8ba0e81d147d23e8ba06bf6aa129ac846554f3ceaa5988faecbd35479a7e761924b956d57591f23e3e95e60b54b3,
  0x31709f3c57a528af6085597eeb156a7a8aa5778185fe306063bc998fa953615682982a59a84b5b15854ac117a25aa5608ef26d33488b345d867fd045ebc68650,
  0x52a1a762454a7f122d70bb588e28d828968fec328c2a4b122d8659c152e30c2edaea2c153b3557e4152b4b43ae22ef23f431ee5f99658a355620c55d0d474b61,
  0xbf522a58288289b32d869761e0e355d63ae064dd2d065dde86324a5558991150ea3c16131f111306a2779414dd3909f5d95251cb5aa0c350d92a90c95e976209,
  0x4cd035e85ecb53579cac2ed0e5e9e27e9035fcbc9b9ae5f986267414dc99cedaa30d7a2c271161648c2d70d7a8cec53d3bb6ac4a79761fcfd6ba7657a4458830,
  0x2ac9712f073cc9d9562c57a799fb371aa5e8cb324bd7ba0f331e22ad968197e2ad864b4ef2ac5fc0daa1632d
       ]) (by decide +kernel))
      )
      (br 131
       (br 130
        (chk 7 3 2 2 4 14 (p512 [
  0x16587ea8a93abca530cd75dc8c5566e78ccc59d1f47596244bb3c4d530ce117a78b5cc92aa4ed6635576bf0a978b2c5d99632d0e4fa9e4614ac34ec52d166689,
  0x8ba3ecb2b66b83c50f37a2e4fced4b30d6608d58992f
        ]) (by decide +kernel))
        (br 93
         (chk 7 3 1 1 2 13 (p512 [
  0xb2b1e2c31ae619921fef132cada59553561e3fdcf331225e9fa2945fc9cc32b5aa32cd71a4917f95521ea5356522ccbf17ed52f45997e89a282b6aa6bbfe3b23,
  0x514f147d1d1da4294b2915a2b59e475ce39e3e4451f224d52b4e613ef12fce71aa5ea246a97a5891e78ab56635cc924ecf21e9f39e86354e72b494c3d4
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 20 (p512 [
  0xa5373f51d5697f3f63e39c973054f3b5993b11db1a766f23ac32cc5152d25a7ebb52a42bc4529863168d324d730d2a4851d1fb2d56bfc35d55c88e276ca59723,
  0x78a5a95a289f286bd3054f2b088af4fd4a9113f5de3bc4b93e87a4e9524293ab5aa49ce178d2c25abd7799a8e91d9b9453c443cf13d93f113f52a3c487ac693c,
  0x45354a29aa4ae4288a557e256152539facd5f93e61a2cd706b9da96a3818e1264fd354bd2428897a9523a66ab4c8a6e4f951709ae33454cb6b24de3a4dcf12d2,
  0x66e94afe062131d3f42b6aa95afd1f3c484ca47691212aa2cdcff8b9e294cb4958bf8e8939499a78c3e7623e96bf488a5a90a2f3722f4599b2c2555270a3a32f,
  0xf2981cec09b879929556d864855a77ccc6796633cff4487321eb31c2f122264bfd2a3f420c73569fac943ccd4288ea5a5566ec94a50f52822586bf3c68a4a448,
  0xf43c4457e879456ac848b9cf299bc0c3f4a99690f47d1d73878a1e73e0c739e3474f88fbc46a9e273c3d9e19e73c3d4e19f0f14e5f8a7a29cf1d17e305412961,
  0x26679af2987895b9cd543c949866aaff5512a95d157e4ad0f21e89042b9ccf296524eab44aa8abf538bf11f84bb4fd1c25fa126b8fd3555b6d25670a9e821ceb,
  0x472224aa8ef111167c3d3e355451aaa2afe2e4b5453f4e1475ce27c8b9fa5eb9d4a39c7e9e49711d5e9aa4859a8953acc958216531d5692a908485aab312ad71,
  0x12d43c2a4a576a3a8928a579374b51126ea925a88abc6ac852abf28a789aa355459686f878ed1aa78a6f0f678a39369b916bf43c70a4e30d2787b3d2a569
         ]) (by decide +kernel))
        )
       )
       (br 101
        (br 143
         (chk 9 3 2 2 4 17 (p512 [
  0x24c38188ec55deab3c66e1c466c0ca945e532307babd1a206e15299245c7322eab06f33c8f6095655552830a9a18717bb2464bc4bb19e294c92c55678c3d2b05,
  0x50a321d4a15479428819c56121e8ab5d3b38481c755a334b32df3b1c29dbbcb7b170f14fc3a2f034a8af1d6454fd87ab5113b5e217e33aa2609bca8a6ac32762,
  0x1130dda40d438a8ed4567645d3960c8ba073330a88a2a8bcee6e2248eaaaa092aab1124d62a7ecdd9226e9512b8ba12a1aac3f62e84b265a54535276ab4a61ea,
  0x33c545fa8e99a61cdca3ca61e15687ab4ed78a143c6b230d627090328e95aaabf1570f668b17693b13b8791540e6ea0aac336aabeca55b3522e88b22b08a1c25,
  0x529106568ab9d9d7370ad51d112452b4b5f883187374a42a62eab9689daad2987b343f51d454de76856c25292251745682254254fd84a2aab09584a2b376493b,
  0xaad2aa2fc912ecf11870f588ab1da589c2a399e95157150ca8a9e294ced5a1ae709869554bf48ba0690a2aaa91756856a728aa55559b8ab3ac41a562551555d0,
  0x244bf3c4ef14320eaa8bb248922a454ed6793b7884d91b151754a8ef6562b09384b8aa254d373262b1d55881a1e7194878db45d3be5
         ]) (by decide +kernel))
         (chk 8 5 2 2 6 16 (p512 [
  0x78af27c9523aad64c5c8ea770f998d745cb3087474998a8b37ebc4b195a445da7e88ab5c87ddca2a7717c29394544554a7ea548aab66e2be3aab1fa8bca646ef,
  0x9b0f3dc96ac22948525aed558af9b86695f2d4de8b17094922938793e7ba2ea98857888ba133743cf144c76764b4c912b4ee2e2569dc5ce73717f293c65e26e4,
  0xde948a5a1f2d4a51d3262e18c5d95e4b97f5307f1ae73a988f41aac2bac69f95884aac52ca5394746b93e55cac45d1d425570fa1953484b8a5678a5213e58a4d,
  0x2326e619669491d454a93f59227e47170c388a3a1faff3c44887fd0d3610a46a9ef2ad10a4aa2a8987852d7baf8868aa54ad8b829953173851d998ff7baac9ba,
  0x29644a2250cb18788ea12ad64bfc78911475fe4fcbc4de1e4b90f3b512c322a87853d7d2f27dfe19b033ae6e43e53
         ]) (by decide +kernel))
        )
        (br 119
         (br 68
          (chk 9 4 3 2 5 17 (p512 [
  0x44e9ab113c8a53352a78c8d21598cd4749ba8e9199a21d234abac758fb2b5f88f27488a942759af32bf2b4d94354c42dbc2ca3ef322b2b16e45bc48aa3d770f,
  0x7d56adc2949d3ca82294795ba9c4457a5399a950ab48686419269f758d52b44a992ab212b7335e62fb11504a0b34d50becb51d2de22334b7a09e2eb2820ab20d,
  0x1525a506564b537255619392d5daade65f8444ad5ecb51d0f6bf75c2408241af5ae938a52f4b72689da86798e848af4ad1152b57a8748421ab6498a5077c1d0c,
  0x54395aaca1afe2ebb15a90932a299a234cd242bf9b8b724c8d2649f7889181ae8d55c8e2a48e8abd3b62228ac92fe2e1ee48976ab12388976c952c745165a255,
  0xc5ea2a4b64ea2aac325562951ea2abc918d555ace2e295454ec48d564ad3b5165abd88bcc25b2b3cd275597e1e214eab2dea641cacf3888a98af79a869d89551,
  0x67897e2ad2735c6bc441c35f5e8995f95e78d6c9ca4288d2cd694a2fe227ecee46b31aa1713caac2ad45b0a357a5156e4ae5a48c56d56b5af4b7a089ba8ab728,
  0x8d6e7895e2f4b735c90b245195e47a5c5057a64a42ab8b94514647d2b5391e2dd36d51aaa2c5455a2a5149d5ea96220d6b3a87155fbac9ca3e12d4e62e93af55,
  0x3f47094b434449dc7c88917a9b5c6a9da7e95ec90d74457a485116497e4d06bd846bc457a47cd76497f370e61af2347d564
          ]) (by decide +kernel))
          (br 74
           (chk 8 3 2 2 5 16 (p512 [
  0x10d53da2ebf59875c5423f85759e652c449695e59b3437a2ebf51875b543c92b28ceb578634192b9fc5488cb41ec9f759229397a76b2423927a196670afd5723,
  0xcc9728e2e26c78aee1f331e21b57e4b95e2bd06334c12fcf6378bd8b9111e246a9d17182af4f927384d720c6a93aaf798fd4844ee2f4b22c418b645c3c579c2f,
  0x96937474fc3c2f5d69589392125c8375ace1e6492d2c52724e969aaf32b652a3f2b0f36a9dac9559531ae75939578f34faac64d15762457f17176a99e62ed393,
  0x42439ced6349abe4ed7720c93559479c8c1a985ecdcd508b6aa9c4257aab13a9b936cd24ebb799539593720c97274a726cab1279daeeeb4acbe9e2bb0d59393a,
  0xa9aad450fd3352d93bcceb276418bd7988375909a983557aab1aac98f9ee0b36abae5f1128613f2f959e638478cad373acbf5592d4ac96bce4f150e6
           ]) (by decide +kernel))
           (chk 9 5 3 3 6 17 (p512 [
  0x1bc4f31ae66a9e60cb478cde662f46b92d5b8d5458cd4197eeb2865e63e4fcbf2963aa7a4e585ae60aac1e478cb4af758b6ad99a3ad7ea32b635d5b55ace4715,
  0x567599a3565b3b5662f231e22f4932ee8e506a654d2d8b9178f991484834b59a3c65e2dd7e1e32d938c121e93b556179971584f12429697e78bacf3958499d65,
  0x5b2ed2b879e33323a2d8d52745ba2c5ea0dd65f9413c4a54843b5ae5063e5fe14909e252c755627c60d2c2fd22ab22c45a956622c6ba3eeb214598eb52c9c6a9,
  0xe425ec3e3af304ec252145d6e45d093c53e4842c5395061f535852d2aabf3c576585214752912e294b1558d541c5de72b276275373546aa0cacbcd92519764dc,
  0x1e2a39958b9ab270cd3572260935335411418493a60c3e4e16266a94d58b93b1aa2ce1ecd2ae42384c128249e2ed5243559691725e5e50c9d98250e830f8f850,
  0x10af14e49da6e2ddaa66c849d99a1219ddd63b170735593b8ba131f0cd909821aab8d4d37332beaaf4b47d398ba132d049b262f2f
           ]) (by decide +kernel))
          )
         )
         (br 149
          (chk 9 4 2 2 5 21 (p512 [
  0x9cde2eab2068793e8ba4626c9743c8792e7094a655991722ea543d8626717558b6a3a2ad764f9665fab5e2186f11172dceb9b95678afcb19d6cab1678c8ec315,
  0x650a6b2aed39a99fead0ada6e9994eed3f4bba98c37fa242cd133b08f912632dd4e566b723878468c37fa4e444630c28d1faa9baa541bc8f4a95aa52be5796e9,
  0x7f9c279965295855b351975644b57a7ea24889553dd3529e6e94c25e64ccbd4851d0bd8891d2f512c3287237f8275fa4d91b533fc2edfeacaa7391664d4b74dd,
  0x64860c750f3f51a3b461a3a7b9d7371fea191b232467f93761c3d2e27cc378a14534fd294cd352994ee1e43e3e43e4633466afcc93c6224750f54c5dbfc4de46,
  0xe2230d439184ac44759e709648ad206953dd7e2548f13617a9561976ff1865b4fd7fa77372ab2987d94769fa334fd449215685566eb727c84a3a7eb0c5b986f3,
  0x44a576819e645c1be2e8f2748ebfd9213629c96c8d335d88932586ff27461a665457b236ab370ba9191b29878555e72d48ceb0fd6197b0f40c879fead4ba943f,
  0xd234850faa8bf325e20fd88bcc79c5cbb478cd3f53a2742fd665dc5caca228b97723a98bd0bd76891a34f13f4ae3daedfe152fd3b42f52e64bfc555db3761a5,
  0x3fceb3cc849fe2de1f3721f5b0a72cd7a47592234cd54a2464a128b97e87a463ccc948cca4
          ]) (by decide +kernel))
          (chk 8 4 2 2 5 19 (p512 [
  0x9ea73327eeb22a8eafe829fa50ca93f52ab6c5d5694aec43ef68b894c3d661278aa1e59dec4cea24ec5dd6274cd3c49b9e28aa54ad798eb26675a2eab4a5773b,
  0xde460aab348d56275372ce5e2a3233c45fc0d099f8954dc7f246a98bbacb8a8e43d054ea521fca951dd626f1740e664749591d2c2b646758a9a9e8352c5dd7f2,
  0x5690f4753fa1953a7e2e464dcac94e5552b7b2b48ec5c88a2a444ad45ea645e7e4448a92a54d64e12a74fc5c8c8b9174a915b5b0e66ab222819372c6a3c0d431,
  0x40e669b1927889114f154443c4b09e36d29e2a88a5453ab49bc5ed6c593f45d8ba182c6c7a0e230f3c537455391ee569158bcfc2deb27095226e9fd652a544e1,
  0x9513f9b9e227f053c5154a95a30c5b95b5351e064dcf743c9d
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 86
    (br 170
     (br 142
      (chk 9 3 2 2 5 18 (p512 [
  0xf14765a067fc84426524a606a30cb5f906739febb0d7484bd28d92e34990328e6495f2130481982e71de70936931ce70c8c26e42ff0579091e7f9c670a7d6b07,
  0xb4819c65188dd1e1e28dce91a153e3bc31d6260a342f5924bbfc21536778ee5e9461fd2e878c146a7c51b9d4a1931b2cc9ba8e7391e598b1544b38d90332ceab,
  0x2e518c746ce35e9c24ac9b994e34c8ed40c659368506f3b63681c3d9e176bf1464199a51dc329147377391b2ece30e39bc8c51d0dfe32cff28c5e962e321e738,
  0x4bc1bd5679a12a37790f276139097799a3597e51aad2f10f55c8d9614e4baacc717e63b5e063ccab13732d7e51a445f92f28eb2f11591de65e0551bcac5c71f1,
  0x45fa5e79bf4425df5395897adc60b26062c491485231239794648abca9a86930cb4696e9788d90cadfee315331e464fd3b758f179884b84599e6425c22ae46b1,
  0x22769097e8aa5f1b1e6234eb3ccb758a2a7e88adc4b13f52246e5e45583239b85bafcf11228d9e6485828d1565b8b711a77a52291de4891acade5622c4c190c2,
  0x562c5379d93b4fc6d2fa192d2d4bf3cc5f9e7093f48db2cbb2869b9e6244e15f92990aae5612fb4c6cfd1569ba362373fac9c27eae34326f2b91bbc78a427ea1,
  0x5320d4d55dd6998b19da99adc5f9db3b8da5e0fe559c24697b0f4bde60822769b8a6f2b1244157795cd1a3bc843cec690d64acd4cb89211668b23c43d7eacd4d,
  0x94a6ef340ca199a4697655a6681a6e59646ff0cd236d2137
      ]) (by decide +kernel))
      (br 148
       (chk 9 4 2 2 5 17 (p512 [
  0xf83881a76cb0fa4894a41ca98f9df2345546ed2c23ecbb40dc2579c6544e384885aacbf43c20b5c909c21e4bf2cac2ef10b779af2b668e13356a3bd51585db35,
  0x45fc8385a6e5b4834de86bd0b2b5242a18a3589215ac1c608c12c57a1f56ae3196cd96a56ff0bf8789597f0f4552f778d71966bc25031aebf4be3e2eb091f4a,
  0x70cec85a368aabca3a3e83c2490a16779c22c63ecd96c8cafa865b83ca956d26e5393332e164d926b117a85936a318ec29616456d58d0df613985a6e63e86b13,
  0x6da17eb73ccfad70ef58a42cd2169097e66abc645f65f99b0995c5426e55a9efbc6aba71871cad6e4ae16424cda18cd5fd4346dde22aa5654a5a867db842c54a,
  0x9033ed2f1f6ab9b8ab2dc97a06a51f697a167d29b41a1864c972456255865ac54a2fd5efb9d842c9329722fb0937da6ebf13742df6a194aa3848bf4dd9a2c430,
  0x63ec77c2dc271a3657a0e38d0784838526a394afb3bc2bca59dc1c7d9c657a0e1df3b3854a5bc2d7a264e10b258c7c6789739d6307668cd3042cb856b2d2c6a3,
  0x234a924485abc8b1c23860eb1b34489c3091f
       ]) (by decide +kernel))
       (br 131
        (chk 8 3 2 1 4 14 (p512 [
  0xe9cea535e1e56471b5c53e42a88d584b3c8db9e3e2c5574246697b8b14a60d9b1b272b8a662c5fa4eebea1bfc4f890d64b15e94a5ab8c33509908a550b56472d,
  0xb5595e96d57d6a2db0b21cb68e6bbbfd9a42485946cd50d9e0fb712fe46b0aa5078a7d264ce4258bfc6495150e4226ccb588b127d66cd8d8d51621cb34439265,
  0x51919378dbb45fab2a9bf47e97e6acac324a11c24919a651fe9519b511fe71abe460e79dbc57d48c6bb8e3f39266a09c29592bc8b5250c842ecbfa3a9aac8a55,
  0x11f1
        ]) (by decide +kernel))
        (br 150
         (chk 9 5 3 3 5 21 (p512 [
  0xc8ff918718fb35c2564ef10659ebe57cef2fccb716087519458a95231f68fa56ab8cb37256ff26e9aa1691a7e8f95995aae420e2bf2e31f48c565353cc85ab09,
  0x1d6f0cb0b52c26c3cc3df685ac55166890d4c2f4cd58a9743243357fc6c8f891a86fb1fb1f389152169b94aa187566bece3c8979455420eb1f1f665ab6958efa,
  0x4bd9a26489254cb5a9354de1f210d731e17237d897b04a33ec909f70b71bfc6a96a26f59485de659590b75fa5ea11f6b11965ea962a1df1f85871ae3379d91f5,
  0x3549b92342cb7709d6bf1aa9bc845f96e559964de424dccb58b36570f1769996751e16334b13042c5c2c8983390a35d426e87694e5625b5e3151539fa66a6906,
  0x9386de9bce63e1aa9b8d54d5d626e936bbeea21e63794352beca18b78f8fb574653bd579b8ae9331f55b3424df665956b529eacb56420a54aac46bab232d6337,
  0xc4892d5765e99a5fd64a1a5f394dc54cc72a74f58e869a979454bdac9159cac44aad297af235e2a4e56ac17d935304eb08f5d9de559ae2259a32d375f962e115,
  0x7d421deafd653725f391e67da6ea1ced824dc679374e6864fe16fb2865bc7d622b250d0b3e932fb47d9b1517e509821264f95679b84c129a79d65399b8cd2fc1,
  0xe30e3a8a72bd32d4b1f1f64fd575598e1c2a9c7ec647eb21f6d59592b71c8c51c9bdddd63ed379d842cbd148c72acbd38bec75c7eb24e455cad370a32fee29cc,
  0x6555cd70f17092facbec9f94759eb2abcac5c5217797e2c5211c67d3ad776b8a8d8ceb668a5a42a8d1dc2384669c2354a11b4951cdb4669af2bac8e11c258b34,
  0x26a
         ]) (by decide +kernel))
         (br 154
          (chk 9 5 2 2 5 16 (p512 [
  0x5d9b2384943162306862d4bb7dc3ce37f8d738cb3d455730ab3967a9aae6ac3c3fd5338daf23858d526ecd19aa095b7797e659c7092c68f9c7031aaff39e372b,
  0xccf33bcb32fccb18e759765997ed53b463a8e5fc2d038f841144a171c6c585f66b87d9dea5aac779f6a9a5e67cdc3c9162fdded5879c61aaa9aaccf1e6ab9fa3,
  0x512a35b506121d62ad636551d418789ca12717f8a52149b2a47148863a8e164954de82a8a44669c5aa3ac123654aa66cd3b4a0937669f7090cd63c2dde303634,
  0xa12ff66c84544c1156354c77d9af038fa867f8d73bc33559b1b1cd514f4fd2f1657766bec759ff43858659af1f9b96342d51848b1354285ab0b2d5c723027963,
  0x47910b7eac6c6a0a723aea260c3c4bd9a282a8b35f6519c66b865b34d75fc0c759c6849fe27e63db541043a9efba8c0c31ca1aa33740df709216a3c3c9f95e87,
  0x28c71544b10cd9cd0420d9afb0d77eafc244a72a66ab8
          ]) (by decide +kernel))
          (br 144
           (chk 8 5 3 3 4 16 (p512 [
  0x727221699aaca59f8992ddde9bb36863bd471e655a94c90e3798f32ad46d753c3bdf6cd304719e23cddeaf8f8e33ed5333c45a6e77b34718fa78a6ed795c5509,
  0xfb0b0ab4389520cc74b9decd35c66877d349999a6e7e1fe46ce56b5b44fcaf5bb8c48df646bbe6e117371625ba9a65976ef0c77794d42cf348df648d4d40d46d,
  0x12b256a1aff0f38d033fc77866d7e721fe5ea95593bc77b0471abe668793315e31c
           ]) (by decide +kernel))
           (chk 9 6 3 3 5 21 (p512 [
  0xb42c7dabc46ac657a164dddf231df2f28639ccf4ee7e57c7d4643c918d7859ce4ee1e35e071f1e2544b0c5478c7dae48d0f77cac4ad594be2a26ed78fb8dfb39,
  0xa62dd9b2b0cd5b8c746e17332572f19a196eb35cc69fc8c6b99a3accd7da5e8726e7dace43abdde1ae5799b23276ac99b4339ccf192769dea1db4235aeb78f8f,
  0x3fe36fb38d2f1fe64b3c719f67f8c967ccc4ad3348df697a36be0ca559c72b5b8e325663a469fb0efb4be1611b66ada29cd79589bb3646fb38e8616acd4dc58a,
  0x6ba79cee3e15e5fa7eed0ab65c54e71deac8acaace78f99b3717e51a162fdda669ab233f47e8a5384c14a9aa66cae13411f67188dbec97b8f022c20e635b349f,
  0x5ef22da44c191bbc66ab2576469b97e9dd0c7893b58d6748ab253d3f51e470b7d8ab12fc69da66d6471a5eaca661ae66983235588d79d0c66a9eb714e1977530,
  0x7d64aca8f61a1866bcd2f7797f424cd29eb15bc7c91aba3ad1a48d3351aa61d71b59c529472f161335533f54391a36ef9b8aea9a3fceb56537331fc564eb9983,
  0x8c7da54bf3355f2b0fa489635d5d69d848ac44f2dc13df687a165beaca3bad3bac87f95efb4dd469782653685bec3e9332b07942df69166cccb8ab22369f96a8,
  0x3c450cb35897e7187fa37693be5f3715f3eaf25e45f9f6d21825e8fab12fd797d878d1ced3249b9c6b73cc9133dd64dcab43cc91592596e91669373
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 154
      (chk 9 4 2 1 5 16 (p512 [
  0x18a89cb35514cd414ee1635d1f42dfa46dfe2acf32a667cdcc139c7dc2cc1ab2a9c6c50616ff939634e55719aac88d3ad623b54260c54769a55059b0b3fe472b,
  0x9ac906496aa0b35f7470cb3bd9a70afce3a187db349392f2d54166c566f1b0a3a6e73b34eb7d9c66b9da2fc54edaa7cdce7023ae6eb7d9ae39cd746ac4c117ea,
  0x979626a8b1305216b9d6a50a5b1aff2713238893beed29093f5aa82cd9bc547d9533cd8728466d062a64a16769ce3accd3b51f39c7699aa0a3e991f68fd8c3ed,
  0x4f327ecd7dd0c3ad1a5aa82609431f918d72c4af252a0a47430d791a82a3c7d7e1c4a114258d3dce29a3499e60bfceb0fb908ff034ed1a5ae758d73fe5f6d242,
  0x3830d7669d75719aff91850c7cfba0c2c948b4dd666818cf2ecb53367e484bad7e9e2c4b528eeb53e3e51cc3d3e4e564ac956c1a085ab355d354799ae60a7e4e,
  0x35c669d66bc8ce31c2192b12d4e166bec32dc260d0422d9a6a9c72124e7f8c9668eb35c8f939a1aa
      ]) (by decide +kernel))
      (chk 9 5 2 2 5 21 (p512 [
  0xc4ff255092fccd9bd34978abc7cfdac8bf4bca5565422fd2f56583412862947f9df3750e424dcff58a5e286a3becef5f99a2429bbec9bb0a23ecb436bca64f15,
  0x5e6b93325eb3cdd41508ef908ef1d73758d363e19afb3c454e9ea39373ef135d17e51849cfd433fe422fd82126a756ceb588ac95e6bcac8d9ae7fd0de216e75a,
  0x56521668eb53ccd5bd36561d7375cc4fedac2b1b59334fb246659f655d4350895a35aea796a66ce4aea8650eb2564a7ab34329eb76b99b4128650c46add43092,
  0xa66294abc8cb53ec91d0ce79cbac3ecab284c15fc24195212d672949691df295652158b34779e65f8bb484bf7d86f53e6e7686b8d24bcbfb6a66c5ab3473b5d6,
  0x79b99ae79c891a3491a8c9bcbc9ba94999f75912f9b9f650eb2cabc46b8a51aeef9b8e77db06823ecab48c9fa87630b73eafd2f14256569919f7392b252c84a3,
  0xad6290ab2194b566ace1477559d635667e5948d5adae0ffa9a872158c9f95ea32da77965a1a7ea9ac66e4cc39926b159cb496acd5649999a90b5c6babe9efb16,
  0x2151d67136b3cdcb1a9b437dbfca79fe2c74399a063ec2adf6b118ea34bcbf9b8a1a16fb3be46d7162cd948eb2426b9215aad25b65e2c72345ddf3719d63d533,
  0x7d9da66d0eb21c651d698dcdd211f69bcfc1d7592bcff7da6e1629bad2fb66cce9a195953b4baa352f1f671a8c97b041648f469da3ece351a5ea12429785c67f,
  0x254cd5348fb5613410a94ed038f87082854b65c7cef918e12c56d9ba9471d95fa5a9aa24270b569a23e5aa1642d42e17dca416f6d9b9dea38b751c75d0f124cc,
  0x58bc46b99695895ab265c7e2ea55948b9c6294b52ead716a6bd349ba1699a461a5099d86a96b4ba6bbd651de84a3f2b769f666c84b29231de7e8f251a956d
      ]) (by decide +kernel))
     )
    )
    (br 131
     (chk 8 4 2 1 5 14 (p512 [
  0xf52d3b2c45e642b490b76d14b892160b429c9f56a514b8a53892e2c8a6418e57d16e231f22fd196a52e2b5296a18bf5ab04a29ff210c3295667193bacb56472d,
  0x1439e12998caa296aa376a0b292b2a1a96778ef287374a61e3bd85858618b4a53fc61cac2cd4b0f4a5aa425fa3b44a69e356b2c31fb098f84de8a52b0cff908f,
  0xd64fcd535cff9096b4d3f42774b17f4191a9a8fc244846d2368da68b152cef09782a969512332676a6c7d0f7e94a5ace48d85fc8d1b21d1fa0bb470884ace7d5,
  0x3fc386
     ]) (by decide +kernel))
     (br 143
      (chk 8 4 2 2 4 19 (p512 [
  0x210b2df1277953608cb4cbb521386132d17e9b84fdc30542e6a12a51b5cc3196778bb30d2a6aabc779af3f9c96f324a3414bfb88d72cf0f0cb70dc57996a12fd,
  0x966085f9b4ca5854b0928675c0e52ed1470952a65aee5f8b5186e33b4bf759ae565293bc759deb53561e2b29ca94529d65aa72ef50e2a2d45dc550f32cbf35dc,
  0xd46b9221cca957885a86d74ed4a43d3320657a7ed7468af6a96b350cb4d96e35dde35cb73bc4394a3bc7f4a94db68c146c24d5a08c34fc6bc3d039a94b3bc505,
  0x30dab0509bb5eba8491a0c3ae9f4b699657a3652276b79435b50946d76821828d2da30aa646c843051a71ce62a6aa949094d0749083f96f6d3bce1a6aba7d8aa,
  0x1927d30cb69377197f291065f90331c2af9143d71b6ca463903416b8bb22ad732d5e2834d708548a9648a91c3153ed34909151b49930521a6a352a
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 16 (p512 [
  0xbac42fd2a565097694a8a8bf4cc8377c3c5a9aa3fcc1a72e358a9622a84d1d5735d7f231456a9de879ae84c86564dca1a6e2962a85bad452e295a16e33fe372d,
  0xe146cae2a2aea3c2cf30cb7fcdcef91bf459e2a38cbf3b5091c275c3d2121e90ad48496a7096952c543ac5f9824fa54f316b214ce1f37779533c5671de71afc9,
  0x52d06ef768e32168d9de87d345fa429aa360fb2146dc68d3b5ab2b17610b4cd2b35535396b92f1fe77cdc979965897e30aa677969a290f9c8bf1de589e6af17e,
  0x90976c3d2f11a718d7768ed5a8e34fc8e6eef1de1e76d3aca29c2ef3e861a64c112160a354a10987cd497a2a26b0f5fca442d4d1ad048d9159797e4564610e66,
  0x5233fdaa16e52a3691c162a8d07d1c2b52345fa42d54d499bb61627315879352fb152d48abb64643d1525252c24c74ee362828abb4b54e5214d4d5075b2e2a9a,
  0x48d294845a8b6a96bb1517e5b9361367516d82a94958a92148daa549f4818b73cc4fe6b4d2163616ccb91875c15354a
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed : ClosedState 218 (rootR, rootB) :=
  (br 146
   (br 78
    (br 133
     (br 145
      (chk 8 3 2 1 4 15 (p512 [
  0xead13971835eae489ac7b20cfa35cbf444b13887d0c38fbf52a2fcc930d075090735d417d8ef38cfb35e5621d2956abc7d9927e9473257e1f4fd4a8af3ad5aa3,
  0xb84890ebf838bf2adf6a10f730e0a5a8395e835e66ab3c8c341dfa38cef1f68296a793f53e9518e3ed5621c58b2695a667daac75a0cf27e863b5e5218e872ad3,
  0x13e5b9da7d2acbd1562ac8b41d62488911170715c832532b3eafc2965e828911247d2872b3257e8916a20ced6
      ]) (by decide +kernel))
      sub_0
     )
     (br 149
      (chk 9 4 2 1 5 20 (p512 [
  0x10fd49e0e71b0c30caf2cdc6515f66baac48962bd4be1238c618b35ed2330cab6bc5cef18681c6c778634a55a6a97b0917a77c44759ae9b116489d64dc056ebf,
  0x8aaca02a1b0d363bcfd1c72730c9b1aa61937013ec39a0271ace949f6af55859a471740c813248399250a6a59a068e871475035ea4654d2776b0c71aadae3f48,
  0x4596660a84648fd509c73915a508955e88b61aae2ed70af8391123b07405ce2450138e2e52d351fa50a029aa2c3cac64066a474e37e9cca2ca48dd0d863f4b12,
  0xc5c8ea2e3ae5e7b9e602b713e508f33f4516490332586304b15e88f27d2d3ec59c8e0e276b12f63a162c378856b24f52dcbd5591d1c61cc8b5b95e3f586c9186,
  0xa59d56f561a6c2ac71956ad3d4b315e3b966a115a50ad62e2c48eb8ca148e0638cad0d6ab2ccf505d595ea7ea861229c53b8d672ce224bcf725b1b25f110d67b,
  0xc2ace7569de1ac56cbc95538af838c923a9d90319d627baad822bf071ea53e1288ac4f7678ab2c47592d888ef8ea0ec95a8b12546b16a8ec04588b19690719d6,
  0x4eef59c52bee223d4e317a7e9ea9516671a247a9de7dab49197a649f6a727aab94f430797a9de649faa1848631c47f27ae31eaa11864a8d657b24c114af780aa,
  0x6b3cc8ecbc951aa7e95b096488ec44446c28dabc97a944ac257a40c8395e7aa559ea70af2b53b474a58b89bc6c96a4ea0983177a8589ee9e94b17719f623ab31,
  0x2cdf649c59a5ab54dcfb2d3357ab3c549eea382556a50c9ca9809de648eb568b12d5c62a5ea2d4bd2cce37d92730c2cd52fb26a7dbd59eaf12f254f74f94a38c,
  0x1290f51fd6a839f69f1ceb116a3f8e273a867eaf4838a19fc9541d6a58a46789ea16a953c46496ab1719292d4ed3f4252a945966f550b0c23ca94a566
      ]) (by decide +kernel))
      sub_1
     )
    )
    (br 149
     (br 91
      (chk 9 4 2 2 4 16 (p512 [
  0x5c756a9b23a8488b75a164a46f2ac558eb22cab40d0b56a44816b8bd212ad2cca92c5c615aeb15a5ec24b140d4e17448ab4b514f61808d516b013f4ed35d36bf,
  0x30b22b1b35e5a1d676bbcd72163ae026bab46bbf5921e66b3dd0b23a6a95f01242f510ad7558ad40c6b3ddce4b51142c2edc275c04c325a80a06f507380a225,
  0x4296856a2c1de8ba168b56942791ad56d720296982679aa7a903304d59192133c3ca43010d6d715af7558ad7385ea452171acc778818491b809fa8188abbd012,
  0xc543de1275b8e46a727e94a12504a52ee4248e5e4dc9f588ad4b42850ab114267cbd6a29ca0c8556f51527e9da1c69f56903204915383d4fd2b4e7370e697ca5,
  0x54215e6a99f3725f412427bcb4e756c0445860bdd2127a909eead7787ba45c6ab1de2b4ef84a02107552ac40cf39ea5f019b9113ad213bce1a08a5324bb73875,
  0x27d16c92128ba5224273759e6a123a2056a90884b255ae339c96a861ef2d53
      ]) (by decide +kernel))
      sub_2
     )
     (br 77
      sub_3
      sub_4
     )
    )
   )
   (br 122
    (br 145
     (br 159
      (chk 9 4 3 2 5 20 (p512 [
  0xe38c5493e253154accebb0bb75a2e7da0c38cd55d85da1d7e9522e75a363ad1bd790995b0efe17e5bb8c38d0945bacfb9b9091868fcdc5fbed4b2ed4646ddf43,
  0xd4ef8fa8c958d79b97e41875a3737af8951068dcdc81cac7191755e6e6b9fe95ded5240c4ea553746dc252c75a37372073d1771f9ab0c5d915958d77d93d8f97,
  0x3567aa726a3fd359ea54849ff2b5da7c7f9aa12145d9a5fbac57bee6e2fcfb35c52daf17143211ff154767a3fc4a94e8ecf5761aabb3acfb20a5fa3abda765dc,
  0xc269e4144157f719aab714ee11c7358f9351e68b9177f9ab3d26b1f4a9153ed0995aec849ae35de63ad163ad2715ecd1e6b74193753df657c83718a10fbaa8ff,
  0xe81a2eeb142f30f6e39e853b8c8ba783d906a125c6ba0675b3481b5656162e38fadc514a946a6a709150d57d8ffb98ebbfa0c3ee0a8aa9e7a47453a4e41c549a,
  0x370820a2caf66a9c1d677cdcfb4594f4f451d168f952953bc71a9cf646c1adf68b4550e22e2e21e063ace341afc57871a3aa73d8ef26506b512e3bd164189b9a,
  0x952968d9d7351c641c9c8dbbc22c9520de6cd1c68d9d64dd4f939de1f70
      ]) (by decide +kernel))
      sub_5
     )
     (br 149
      sub_6
      sub_7
     )
    )
    (br 128
     (br 142
      sub_8
      sub_9
     )
     (br 152
      sub_10
      sub_11
     )
    )
   )
  )

end OMA.W315R1H1R1H2R1H1R1H3R1H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 :=
  OMA.W315R1H1R1H2R1H1R1H3R1H3.closed_to_goal
    OMA.W315R1H1R1H2R1H1R1H3R1H3.init_r_bits
    OMA.W315R1H1R1H2R1H1R1H3R1H3.init_b_bits
    OMA.W315R1H1R1H2R1H1R1H3R1H3.main_closed
