import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315R1H1R1H2R1H1R1H3R1H1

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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = 111 ∨ x.val = 134 ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → 108 < x.val ∧ x.val < 111)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro r hr108 hr111 hmid hr134 h3 h15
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | h111 | h134 | h217
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at h111; subst h111; exact hr111
    · dsimp only at h134; subst h134; exact hr134
    · dsimp only at h217; subst h217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩
    dsimp only at hlo hhi
    simp only [c, show x < 217 by omega, dite_true]
    exact hmid ⟨x, by omega⟩ hlo hhi

private def rootR : Nat := 0x2000000000000000000004000009000000000000000000000000000
private def rootB : Nat := 0x6000000000000000000000000000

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

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 108 ∨ x.val = 111 ∨ x.val = 134 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → 108 < x.val ∧ x.val < 111 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem sub_0 : ClosedState 218 (0x2000000000000000802004000009000002000000000000000000000, 0x1000000006000000000000000000000000000) :=
  (br 136
   (chk 7 3 2 2 4 12 (p512 [
  0xbba5591c257afcc78d8bf93bbc988ef2a71a3851b4153d3350a1a2cd63bec3eccb34495b18f927e8a2ccfb709455e51f10a9127d7251d5998a4e3bd453ed5efd,
  0x234a2adc5997ec31066bc151d0a98d8e132cbf2e53181bb49e8cd2fd518da3ef90c676c9c5567e988b722c8
   ]) (by decide +kernel))
   (br 152
    (chk 7 4 2 1 4 13 (p512 [
  0x3cf2958d8c981d64ab8abd8d5a424e1335928e8a6ae391544eb62f2e4268e0e1c8bd666192709e5290f294be46324e81d654ebf26633553515033bec65668efd,
  0x135ada660decb1b40d5728eeb1660eb7ca07654952956a3246deb912a2759dea6aae58c50ca73
    ]) (by decide +kernel))
    (br 74
     (chk 8 5 3 3 5 17 (p512 [
  0xe93e1327ecf54f236bfaad445ed7ef92af2b9a8415f7512d266d64769d703929811d725849514f4ad27d2b8cb547d87fa84817c8cd2fd27849033fc972d632c9,
  0x886915a6397a8ba563ca34c38c84698747848ef7c9250f92bcfc7c9da5ec5d0331e3e45ced459031228b18d2b53afc7eaba959063f52b536a23bdf26047d9067,
  0x71568a72e4b3122335c2adaa91b3acf51c2cd57559a395551e0b43153708aaa7a9135d4712e7fd3c35a8f2ba88d7334b5236cb4adf28caa43ad1ba390522efda,
  0x67b2e384fba3870a0e3e8c8f97794eeb23e6791b494793883e656a3d45fa5451a3e5de534fd8c9051c5531fa77a7c829474ac9a9f9fa8d186f950c5c8c9ea1d3,
  0x1091c248bf47c9fb251c30324a7ebbc7a95a30c8d51dc267c6c5691a938ad
     ]) (by decide +kernel))
     (br 141
      (chk 8 5 3 3 5 16 (p512 [
  0x53a53d20675d4463a4ea6e0ca8a0659eacfe304ad624c302f7cd9457a3a61cf468abe6b95f513991631c8b232a8d0cb332e8e3d666474d523a03996f93254ebf,
  0xda7dd44ef4648c9a2a8aa53ed70ed3d64e999ae35dd68e899beced40cf59e88ec14ed7491d1b4cb1a236d0c75c648cc9c35adc9966a9c10cd72bcd6455455350,
  0x74a9e9e9fc7cadcaf9ad221f284c75271f274b34e1569034f5053353eb30d12b53a3b457385326185b9a4c315e5ba0a8d22e569a29d0e9a3acc8b9d699398e91,
  0x10519a1c2579ea8435b56ad2e4748e13a57250bbc6199e1f28b91cc7186a182876a2f519e840cc745d224c9bd9acb105a38
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 19 (p512 [
  0x2e124248b3be8b4711a928579fa071f758eb47c92a52569930311794bd43d5458bbf6663248d11a2bbb45093f708acd5c1835747f23817c9575554782bad4ebf,
  0x73034fdde556a21fe4e3f49ac24f524b45122648c95b8ed47d8f031275169a74a4aefbd8ed324496c6ef2bcc328f1749d96354ed1fb173e65640c84aa293eac2,
  0x7498703ac894bd4e13b4b3196ff3ed5224afb49cf96a87d9f29f54cb3a194d8b8fb35c5e94560a7e47516a775c145e460b24465791f9f90946482992b731e061,
  0x778d51c284b243d4ad949519ed3457c7e6593f66d0c384f9ac9d6af15a8199b257d864874dc55140d347fd5cd11f67faaee129e68c95aea32a2998fb928aba4a,
  0xd86e90e98198e68884c5cf9bd97bad8ff1f256a8e64c5c7cb1d962e21eae941deccb193038f8a3ae45c9fcaf33c5c99e5728e37758c72f4cb38493ca47ecf4e9,
  0xd2a28aa7c6bac73f27a8acce2e4fd17454ef5147fb2d5ba18ff232fd1da5eccd1d54851e125c94ecf3bc8b94eff758ff22f094547fd0c8b9fe94ccc4586e2bba,
  0xeae60c5c96e93d6c5ca9c53b2ca2a2ac9a7f1728aa8bee862b3173020ff51384d756bee4a33ca735c8ab3ea9a4e3467f431f72575b344f48aa13530fda8a2a8,
  0x922cc9f11950aa2cb33c70b24d6fd2528c868a0ccbc9856becff4b845a44d1548913fc9753870ab4d13d532344914f8fb1ea8c98e8b9f6d53fcc95087aa9e7fc,
  0x604689c2c1959c0cfc81a566a9af514cd151f67a9de3fcf581a668a9ac5c9aa2747cb4506569514f9
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_1 : ClosedState 218 (0x2000000000000000002004000009000002800000000000000000000, 0x800000000006000000000000000000000000000) :=
  (br 74
   (chk 8 4 2 2 5 20 (p512 [
  0xb3ec829da88a1c8d22e061d67097a64ccc994092524efd4445687b2bd4481265f2bf2563be1e4fc8b6693f22dd67a8eb3d6360e22e9cc69848bf334a14cd22d5,
  0xbba28f1235975917a989666599b43a8878d656a1e2c92ccbb408e35146d4cc9982be4878e15de323349399b5323622334f59081cd3f49df687b84ed41499a892,
  0x8d49cf54660a24eeb244ed326227faec4895a648ad9095315c6d1d309234c4bfc77bc68638cfb75a2c5e90a5d9922edd6334852ee863251b6593247ccd26a9e8,
  0x519a929c7110a177a1e3f59a1f67384887b8436c250e3bce33ec2dc3e4e1a434a62849b446a65ff431f64b99a33474a3e6bccc2995a4bbc57aeb286425921d6,
  0x6697b536242f6a63b21e509e27199a84a0638df638c811c666ad64ec90cd03ec6a7a4ecf0f170a4e3c41f
   ]) (by decide +kernel))
   (br 106
    (chk 8 5 2 2 5 18 (p512 [
  0xd9c62f8d6f5334eb4c84fae4f550c845ed435e9514fd277d8eb3e5c22d4716693d7a8c720c5b5088dbd4e13eceb475324fcf946c758eb418714cd44f54752305,
  0x34bf3bcb335a644553349d3f7da3e8d9d609139b1c8b5f8fb3bcd6a10e3758eb2e4c930498c6c569724692f3f77856a569e9828b16660a5c2e4e29f7a8ef0e65,
  0x5ca246d1ea66a149a112bd38c3997a45bec15b314897a6090944be4eda88ef4263abf0e6122c17799a27c3bdf24fa46366b0ef0fe63709ea07356b1c9f3d59a3,
  0x8b1f68ea1e2c96a8513f7d9c6911225cbd446d229f1de46d29c084248b87a0c779075f708fd4cd272eb0924e999fa84a444592284a145dc6e6253e22172e1182,
  0x1f2
    ]) (by decide +kernel))
    (br 95
     (chk 8 3 2 2 6 16 (p512 [
  0x3928eb3f4f993c4462dd68fa9e3ae8610f7ca74a789d7936870a4efb3a4f5998759c28d1a45bbe43259a7b4c8d138475a9e71a3e81d14448eb544f94eeb63b05,
  0x7d1b65be43f57a1065ea66489328d0f944969669824693265a281c71d779f695af4fd206ed42881c7417c75bed3132d1420dd643a56854e83ee7eaba3eeb53d3,
  0x560599ea5223046ab93f94934818a88d9fb5f5151528a95a9e71d5e6a27e23193a1d5d4f929ab27ad5bbcfb53dea4fd312ab511de60d171e54d434fc638f9574,
  0x2a68cabe3fa87473bd277d8a149ce117a7b7eb246395f1de57a988797643a14f61733522475d7ca1468ef53d5f8e88e942ef32ceb47e8a40e56ed28a94a6287b,
  0xbd11a58d294fd5aef3f4958bb8af471ed2739bec3195a45bd44f5de8499b1d0bd70919285290bd221ec87
     ]) (by decide +kernel))
     (br 161
      (chk 8 4 3 2 5 16 (p512 [
  0xb32c5e99265aee938bba0f0a5dea33d7c862e9ebfa7c4f91a115aaa7c6956f1f7727e44be53227ee9334a5c64f92333d1d29ebb53121e9f8b94fa8a95d463aff,
  0xd6b51c28d47c3a51b53ecaaba3e70d163b050da4fe4e6389f98ec9bb857d0657d5b5543c5467b2b4684363c7d9d23a71f454ac438d666a0a6d4f893a0c6d256f,
  0x1f3adda21eed748f93252131ce977c7420d5322dd6a799a49ccd7c874aeeeb53c4e13fbbbac669d7272d8e946cc920cf147c9fbee8a28afb2cdc21d6bd304991,
  0x1673d484eb7889ecc4e9485deed1a270a126588fbac879e899275852d49fa9e4cc6ceb3ed9a454b56064ef90e13ca3623649ea29ea3ecd7c8f9758f9718b943d,
  0x28e98a4efb3bcf11727e9f6cf0ad485de49d3f51df63ac3ae7a56bbccd4249fbeea6484eb3bccb11622d06fb46b84749424caa21cd21544ae46a1e8f9d6
      ]) (by decide +kernel))
      (br 142
       (chk 7 5 3 3 5 16 (p512 [
  0x6eb20a2de8e4464e485053ae1e3ac16dd7837fb8c769352dd4b51d33878bdcf53f17ae916acd75c7c35a427491f62c764d521444f9ac887876718d274cf5d6ef,
  0xa6eaa6a4eff023c59766b99629ef58193d4cd4d29ac5afe65ba5fe3b24eaf94ba79514c53532498a4e9ab5ccb87a0695d6429807418b52dd330f15ba4f3d4971,
  0xf5484386970f2ed1b49ca793549ce187b5c43d47bfb2d2b0cd3
       ]) (by decide +kernel))
       (br 130
        (chk 7 4 3 2 7 14 (p512 [
  0xb3fe66a59ae51d4b3ecff9e9573ee6a204bd27c8338cfb9fbac7a9c2909e24c9472ecff0b7aab8dd74529a4ca2235d0f3e54f226b22f5d61d7474cd5b565f727,
  0x384cd1656696a4fbfc4d53a45bd45755120d3f5b99a708a89c33d4852516f291d95b07979244cd13af514212b866b590f
        ]) (by decide +kernel))
        (chk 9 5 2 2 5 18 (p512 [
  0x8e147fa62709fa88ab217a6575d467a13342af53546c48c443467a989fe8f9f63b1224e9313f70a49df64fd4f49e375917aeb12eb51fe8d8f54e90a75a659af9,
  0x3f4b335d62a2ed494c938c64b3435cb9a899b1119a749d6ff4fad4216a6a8955a2a4a47d969888ab84d73d51121c6ba3e4450eeb1d6989c26268a2ecff385fa8,
  0xcf3b476dde3eeb26262622768ed5c8cf7a874a07331b5fe1ea3b4f54e92f531d99a1f6c9334b93d4cf22264e24495de7d99b77ac8a98ef344ff43cf47fba477a,
  0x1ae71c9e7a1c7651daf519b25988bd33ce13fd03999552ed273fc7f96ea9aaee3a2a962f42b4835e8f290b85de49cef38cd79a911106fb17a6b8f641bbce39f8,
  0xa789c2ad6486b23e7327c709d2324e154e7b632074f6788fae4819c6544179133f57df68529f258890f3ec4e99a56b247eb3c77c464f591c67d8b73850f38cff,
  0x49da408174cbfd3e3b1de819763346b21f120f15e93b4b0ae65a1d2125656b36a6484874f490a5657e7a25468cd2847e97b352745e93a44d14669424ec94779f,
  0xca67cf467ba53a1fb6554c939fa7fb84649fe70a64c4acb11668779db4b1de215819ea1ce933493ccc7f8cd3fe6678d957a484cf1da7e99f0f1ae64bbc429196,
  0x427a9963d4b64d68a23535c48ad3d47ad969a1a47a9168d7493f3d54d132e949d3eff0e1a98f63d5724c8c91a46490e74d4d5a24ac932d650ef649968718970a,
  0xd27a993eefa59e470a4e678e176a13211921e2c94ea221de5cd94cb76a1c64a2270aca223193868e93b342e509515da4259e66ba46b8e9679765b9217099af52,
  0x3c4fb3bc4662a7690a4248da32f124a35
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_2 : ClosedState 218 (0x2000000000000000002004000009000002000000000000000000000, 0x800000000006000000800000000000000000000) :=
  (br 119
   (br 159
    (chk 8 5 3 3 6 17 (p512 [
  0x8c7894d0f1f6ba3a1ae412651d518af71a5c7590664945385da17e63d1cd732464a04e94a8b935d6a3ad452e4c1b855a2ea5ceab4742c64d963a182d5325c721,
  0xc65f204eb4a8f90794893564cf476ba45496a5794d63a550620d5f2dd463c45718e8327a430ad219d63ae9a96a54a343b5c5692a2dd6323ead5c90b5785f3e45,
  0xc935919444e12ef270bd385d7475f85bd1d0b2e4ad51875addd31d0f91db852b8952cc6328c7b28e8fe14c9709d224ebf28e3ac71725993a13a1d97d25768968,
  0x1c2af4668e8711f889e22dc42d7a76d154f488e1304f14a55ab91c61196a9d4832aa9ebb68e465472cb55b186315ce32d55a0bf4096b4738d93271662f4c9c18,
  0x5fb84af0a151c8975992146a12cdc23ad5a0d6e1a7adc3e5d62fcc117a81ab5c2385923ae322b4e11acaf5b90b384c9
    ]) (by decide +kernel))
    (br 142
     (chk 6 3 2 2 6 14 (p512 [
  0x7a2843ebeb2d1e428d96346e4e1fe9f3d28a6ba366395393a9f3529f2510f3c95f43d475f94616a79606433115590a4a7c892d568aae857c84f99398151e6343,
  0xaf5351b0f1489d225d030ad38dd6b
     ]) (by decide +kernel))
     (br 161
      (chk 8 3 2 2 5 18 (p512 [
  0xab4c95bc84948fe399468d925244c94d430a6264e15814a43294757d0b5fae6a7d55c2c711f51e1676ba43851725a489d290dfd5a2bd9247d4baa8f58798e97,
  0x1cc9709f2384f928eebc296a5565a1c35992831cb652604c94a66230f4751adc304bf56a1e5d4bbc9daa1e52938449e8eaf7686a96aaf6482e70ad52d4859727,
  0x3e4cb7a9aa5e927708e15ce155a1aab290f2764ca449d7a1c3276495b38d6587cc45dd5d9ea4a5752d3f5e213d7a9592fe2b6917e6a9932d9492d43cfd98d1c5,
  0x719d6f93c51f53c5789e9e471e05f21adc23e4f1adc9c9e93d3c5ea57973170e352c839392745c
      ]) (by decide +kernel))
      (br 116
       (chk 5 3 2 1 3 9 0x1352e5295145ca226b8eb45cd79aa4a2e4d7948d715ba9c465abd0b935cb588a16b7 (by decide +kernel))
       (br 144
        (chk 7 3 2 2 5 13 (p512 [
  0xaa22e11aab71c2c9aacb43252a605aa46dda384d56046bbb7323547942ce3d7cc42eabfa9e40d6e63975a6d1ca3a1f3d325aa3d442cf5da1ae32e0c6ac555b29,
  0x3b4e11c235582354ad43d7215e4595b4738d7e0976aab4d71727ac3d6e2d4d51c29564cf4b08b7384b098e5ab54f24449731c6
        ]) (by decide +kernel))
        (br 167
         (chk 7 3 2 2 4 13 (p512 [
  0x722d5554c6478ac635df64c43caaa9ecb55dac85f2dd46585110ea45a7b0307998a6b0fa5a5c44527a594b4554d2fd27ac9474c54b26aa3cb5464b67a5361f29,
  0x54b957b5c56c85d2cf235d1551adca38fe28daec7127ac9632754611b43eeb313caaa16f1b455275a5553ee7b4d24e98a6a31cb751d1b4c4a5a7b275f87aa4e8,
  0x2bc4f57a5ca368a93d5
         ]) (by decide +kernel))
         (br 147
          (chk 8 4 3 2 5 17 (p512 [
  0x8e054d5e9322f5723e54211231a9abd12a5f97ac727acb4e84f5f24a5c2a2e155a112bd0aeadaaa71a54ad6493d60494a634d0ae64abdaa1aa51af4cb2e56b59,
  0x63475f9893550f38cf99e8c921f4b5aa54cf8bd13eb9358cb196432845fa38f126465a0cfe15a41cb47ca74af5f8d5594fd3e67aa31f21c6952248d95b38d5e8,
  0x451674b60c6a9231950a225dc60a23475cd630b0a7aaf2768eb1c64b0d4c9a54d73cf9474d4a5a9a9ad55192a74540afc598864b4969ab5b3b49a554eb408a2a,
  0x2d2ab35196568b92b48629a88d1c6b41a1c5e8e23590e7c9c6354cb5988d27d723547e9e34d46f0a4c4f15acf4568bbd2c70c64cb4893a4c4914c997646a6535,
  0xf516aadcc4a3a6238597
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 17 (p512 [
  0x7304b18fda395b8babc4457ab93d4ad89a193552b68ee116178c7e5a0635e9c2769fb470952e57a76a7cc99885cd3138d5b1350f771da64c5cadc7c7cb1e6b45,
  0x6332e5a949fa81a8c879d696afe8f310fdaaa063b68e8b88ca23553f4ed16ea3d7d174191145d473b48b4f903568fd648af3acc158d4b8f911324ed5a87cafd1,
  0x2e29b0f54c57daeb18853d54d3561e4d16e878ed7a972b5ad8c91eb2d1ea428b97596b4b07097af143cfda5a5a87332535253d61e789fa818bd5aa54536161e4,
  0xb0a7a284b92f49d13a96ab6b219432a742443b9eae4a3a85d64f4b0a7b2d28ca3c55ae51d3d27a356c32d3f5157aca452d1b1aeb729ae3afaa65351b2375358e,
  0xc889c2b928e2ab7146df278bd6972d0add2d537097252dea4f63e52e1e2b35356d4b23f874b875a5a951e2255c287172a36b94d43d1f638bd4662f352aa8c97e,
  0x72ddd67ac0c889113c5d67aad4444f121c7090e812d6b22fcad2d48fd8d4622270b546d3f49d25478a23852c6b59e9552aaad324584adacac6d722e3045e4bba,
  0xb0be51943c4a8b98a9eaf13f487c6c8da2aac8f146dc2625115351b758e15c4f144573852c65694
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 143
    (br 80
     (chk 8 3 2 2 5 17 (p512 [
  0x256a063a5062f9c63e46f1fc23982834945f8bbac3c616818e143c6690a811c287a550e3f4f12ec78cac3aa565da046a86d46a562e384d55b84ace71743d66b9,
  0x55a1ca53f495f251c873d887d0d19768c71d2712fd1a324f93845f90e8d4ac242fd0e6896e30cd5106f54147ebe4f1152ed2de2e21ccb1974728e9571abc3e52,
  0xb31ad86414c721dc25f9cc385861cd7e4fd0351ce13d50e30ce96385dbd62e9513d19263951a38c98cd8c9ad15fa21dea354993262e82b347a8b331d03619d21,
  0x2fc5b9765f17e60a1c2fc9fa0687a3ab61ea872fe2e2cd8ec32063587ec0d0f6595a2dcc7598875fb847c9d27e84b33cd570c9420506598
     ]) (by decide +kernel))
     (br 74
      (chk 8 4 3 2 5 18 (p512 [
  0x99aa8cfe322b4bd2e51b090b93a67e564f117678a0b458b842de27ca0cbf758d73255551d254adc71118632cd7858fd3a60630e1e43cad32ce96690f40e12c7,
  0xad0f768ad1c2b3232e36a83895e56b5c87a5ad09e2b3122e3166387123db2df2384ed27af9465929709fa5a8735c7eb0270a5d023f5d2818aad16a22a3473027,
  0xf254d92214b91f31740d96870aa8b9663d4813c430972913a9613859a414d5a88f13acf571c646191a43ceb7091743ceb5e8f52a4bd3a4eb8188562555829173,
  0x4cde21bc5727af938cf13ac48ae6a23c491123610d7604cd389235174c5c7499a7a9e22a5430bb35aaa8d828bd41616768a9c3ceb40c5c9af3f7095119a7accd,
  0x2a2e10a8b84997e9ea749da6f3c439abc22b594b52b0f9a893a96c3c7cbae6a10687946f93b5524cdc23e616d728696a7a324b928638e8a929f381
      ]) (by decide +kernel))
      (chk 9 4 2 2 6 19 (p512 [
  0x18ae8bbc53a41465c0ce30de39a0b17296ada0ab722e81afd324fcc155c66cac30e963c4ed87d6c335171adf270a0676a0a78b2d2e35cb745c3c99a8ba5d72b3,
  0xae8ea8e5b9a30351ae42ef437caa661909454f13f8d74adc62a4c72dc7f3b61e2eeb731e064251921e4457eed19e88bf4a896ee138c3f5094f62e9ab0271be47,
  0xa9070c55fa789dacb1da75b5c7a9d6cd4b8418d630e2e10a872dd1a4bbf4eb1fa75c248ca1288bb43c8c635bc57a232915c4ad2ecf53b45ebc46a986eb1fb0b2,
  0xd1d5de86f93a4ed40e12cb17e2dda2438872de061ea76afc7a96a42a1d52455351e2a9545d22350b3ac85334f50bf2a95ea910e3551d5bc0cd1488d11ea5a96e,
  0x7530ae66c0d2b296a2c5c709daa299a8e9f2c7418d145cc70c32ba0c6b11a3353a70a1d7e216f90d158491acb347cb8470d149598e76a071d568c333cc9071a1,
  0x52a296a25ae16ed720cf5568d1a28d135e16296d787d6c688e34b9ae35d47878e918648a5ced818fd324d7454325fb458b8669225f1ec7f638c123464ad50e1c,
  0xfc54a165f9e2d71f28899ed14ec9470ac2474da3e4cf68a064f4a35e8e31c6bd40d062065e98ebf335593c418e915f9aea318e688f15e5f29d92ab44cc54986f,
  0x575574ce1e2e33396b5efe8320a2a45ebe50540ceb5f9d26b83ca2505689da1fabf66863a065162e5bafc758eb66b5c6bad54621d172a2146893a52254d8288a,
  0x3f56e1d73f2ee6096e2a51b0343891324a328aa92662e2750345d8e4f50f5351527aa6aab33155455f278a0b3f1c2386672d6b85725a8708cbc5099f9173ae66,
  0x96a6705266871559fb5c40c43b8e8a42e5ad14f4
      ]) (by decide +kernel))
     )
    )
    (br 89
     (chk 9 4 2 2 5 21 (p512 [
  0x732eb1a96788399adaf271e238daed7c6419e575fc5efd4fc5c939275f99e424e109f4733e065b9471acb78d947c1905719476b94714ba3b5d4333c78b8e2f3f,
  0x86a15c827a65d6df2a9a8e1ad2b6a9c66f2c63c636cf0ae3b5aabbb1c3c9c6bf0ad2f90a769728b05c9e481244be974a84708e2fe733fd0c1fdea8284778cd4d,
  0x323a505214349862de0a3c879464fd2dd06f516e24515c0a32cd04741c251632c669ac7c8cb7a88122d865f4b94b0e9115fa7a8ae76a444b88554a2c334ed6a9,
  0x4e89e97ef933c84bb5350c387a8e66c147a99ad55086b9ad2532c3365656e97630be66a84910fe359af1b5494719f631ea6a9bc4f5fa5b8c6389cc30dd25fc25,
  0xc3caaa8898f4f4bbec5f96e2f85f1ac574185ea0a2b4c130e9635d6c3c982711832515a38b34fe1ae20cad3f96e6b54c318de419450bd4daddfc6ba6266c94cb,
  0x44ba6a60a121ae6f20a971fcb630d16e32c654c25632388fed50d54159a48b1e8e31c53d8e5f8d52bd1ce31f23e53a489fe4e1213fc9d3e414bd38470a0a88e7,
  0xfcb71e2849d276d1ca7c3c3f9da74b1e374312753dae5f99e33cbf1e2a39bc8b568d71f3273553e1db0563867b1cd787820d526a9fac72fe061534743d2d4ba5,
  0x3c69eb72fccb5fcd787c6c3f656256bfd1d962449f5c817a0a76d6cad972658c353e967f87a5ca399e1f27322d4b1ab095b8679cc8b6394732d5b17d2e31e2bd,
  0xa794719687a4b2b53d8e4ad6f032b65fd5b1c2a8a0b2da39512846b9c22749f65bd4adbe45e9ea66ae64e3b52d51d27638269a35b13a5e95af12b6f95b94f0f5,
  0x67a0a7cd6d4f0cf0beb633e56c70e61eb5b52ce95369e5f898d3e56b70b6d71863b596
     ]) (by decide +kernel))
     (br 74
      (br 113
       (chk 8 4 2 2 5 17 (p512 [
  0xc7f9e235e0a3fd054c89390e54becf1648576a8c942464d54794fccb4bc840bf1742cfba29aea79591572fd154fb094f46521564fd5150a3e4fd2052d2164f11,
  0x5a1c308e24f9e228427916a8d546b1769f4385da1c9f2fe2e1ac611c4a12ba342686f938bf27e2e1d75146542d52a2409225fd965699a122c36a840be4f164a5,
  0x9adfcd74fc5c2b5f245dfe648f97e9593a4813247cbf4e222e5f2fe3254c21a7c27d53758b6551c6163243a60aa6993530bb829f3175487fbe4879e296c14c94,
  0xf9408e2859e33510aa915e42cc96b86e42c7c993919fc9c5f85735e1682d1c8583ad0278cd5aea1a7c5364e8c85f4649aa326317ea9418bf458
       ]) (by decide +kernel))
       (br 139
        (chk 8 3 2 2 4 15 (p512 [
  0x2b0d5232e32232cf10ecba1ba426ad77885328cb5408b530cbd388c719e531ea992668a8da7cafd42142cf1b4318d6f921c976585ea5632972d72fd4532e228d,
  0xb9813f50ecb040be426c54cf658bea115146696ac9534f5da35d7a17daa35ccb88ae46a9514c8d58897676a664c5192444d205ea3b60a265f2bf13e6192b7e88,
  0x1225a97a8a8ada7cc39a83d4f926aa2912c2a6bfd2b54b5c769fa3d4ff2bd9e8a9331bca92bdf24
        ]) (by decide +kernel))
        (br 95
         (chk 8 3 2 2 5 16 (p512 [
  0x71d72126905256fd26270be6a23d4fd99c3c7da1242c7ad3ccb3ed0f030f61b8eb3ed3f8582f4ad331070b6b8eb51c579f70b4388735d760bdea2ed5721df281,
  0xec2728e999f6769f21ae5695e552ec91a8cfc26a2dd60dc3e4862724ec728e8b13aa8a3257cfe168728e9388b398d749dd61ae709224d7a9f31b29e46d763e54,
  0x9cc59270af5cea33f418999cc7091a3e6a2572edf652c41d4c17cae16d71c245a7e2f4e17e85549a35e4a7b22c244f64594c7ea1293a9e737db1c3e489399472,
  0x22238632fb3ac88bb5213d40f6fd4fe1623495b55f75109a50cf9a98fb3ae7e3ad3f1bc
         ]) (by decide +kernel))
         (chk 9 5 3 3 6 18 (p512 [
  0x4a85f6d504faa7270c7472385e3033f14f4f8c7271d6a98bb42d3e2f99f477d8af9584583748542a7bec43b2d8e0ff205224593e4fcff0f34f56996fb43d2f43,
  0x489eb2ec1aaa31842a0d76d787865a9e7d8fb9ab1c96a1ed71ae7d9fe649da971aef995aa47a8c728e9fa5ca6c9c4fa3246a062449f4b86f93ae417d272b98e6,
  0x651129ea5a908893a99aff6b8891946390e6bbed76414bb35c65a346b996993b5ea13aa9a5a3195e6586530e7e66b5c65a84b57c87119467b2c92996a1197196,
  0x98f1b2169598eff24e9aaff0f658bd264b8cd485972a7a7f1129f1b1f327495f631c17b2c5ea7efb7ecb446cff2397f28e48ae4a3a85f63b50b14d4f5da7da24,
  0xcac42f164cd3d4d4329ea8d17393a6b3f418679aeb915a6bad4569aebd14649d314671e57aedf6eb28e1d65c9ff5143ca5a8f0b2a278cd4c5a1f276b8a2be493,
  0x531d474f69e53d3d5ecad3f4a693e63c6e4e1734f4f4a7a84a7afeaa99ead9fbec709921472ecc6a7bed0f6b816d1a38b2c6b28e9fbed2e29e9fbecf1384cb63,
  0x4145da6aa9a7b0f1eb1b0ad31d1b40d5f3d50f9a8793f66221f0346d513c4a13e67acb1fa98a4a3853
         ]) (by decide +kernel))
        )
       )
      )
      (br 80
       (chk 9 5 3 3 6 19 (p512 [
  0x3add0629e2a75b23c9c5490275adc43d866096e64a1ce221cff49d961352b1763a55a828c3669aa4644fa44cd30c5f7f0a89e295d6c8faf20a7fb2c7cafe2ee3,
  0x348127a5fbb4cd658bf40c17d061397e3d5ab171025fade5613e43d1c5da8e4fc9df6b919261953938ff5b85e2177f2a6bfa9e9f9af57c9c4cea63253e8715e4,
  0x2fa1c66c0d2b1da789fb4718f0f1fb1765884b1c17ccb668e1354409cd7e18e43a2ca92054682d1df7252168da2e21d16818bb4087e8acbd4fda6d0d0387854a,
  0xca93e53a5fd5ac943bec638fb3b64eaba06878fd3b4f98b8f645c7f1ee56bf19a3b5d231d5745c75a9b472ae8b8c78796e424fda3d0c6195f2b53c21ddb335f8,
  0xa3f51b151da7cc162ecb27e3449f2b95b50c64592659772757d3f0ff3999b4f6384fc9c2bdfc31e0a5194c106d5669294c4e1649765f24e63b2e8e18f4f17c1e,
  0xa51b40eff472385e51cbe43d1b1fb0b3e43864e49d5f9a8f938662a3dcc05fa5946ff4190f436387fb1e563348715b4cdfa76cd43e546ac8ed9e99b4515a669d,
  0x40c2b6ff74b1cf527a1ea42b0cc174c5c485ea74adc3fc768ed4fc9d030c34fa06554d13
       ]) (by decide +kernel))
       (br 113
        (chk 9 4 3 2 4 17 (p512 [
  0x7ebf1fcad75adc5690ba3a9e8723a64c3c7c9e27599b174ec9432505a3aee43a4e21dfe25c9f49e1e4a44f90eff10e5f952f925b058b82b50f7a9d293c5e66cb,
  0x5c8bbfafc354cd8b90e21f0516ebf1d67db54e9214829ae68b347cbf5221355ebad33152d1105439d27e9aa894f8759f685a3a7eafccd19a5aa7d5a2fcad42c0,
  0xe16fe7111713d091b5224e93e830f13ca52c943ab42f4f96b90e93a1645a2e2174508b75cf485cc6e6959fa4ae1e20ad721c9fc2d534ac2b90f0f0bdbd71eb9c,
  0x9af05ada244188348883759ae5fcbfa44d7358ff3d45b8ae837489f1f6c9668ff0ae8b2f46b92e9f909171b48b334bb1f2349334692e4fa163344d5459ea4266,
  0xd45748b742d19828bb8deb0ccc5ecbe7dd150e4752d4444b9fe8ca670516e2b92e60c845657a873886948517564909d31111174a64f917a4eb24d50a9464b799,
  0x94c81e49f5326678a5a9f4e90517aeb29aa8a0a43eb78f8b88d6351d0e9b0a7a4293d831fe7dd544f8ae579d6475094692235b065bdfe7ed70b75e9ea217474f,
  0x397c2bcea8a8cd4af5e471f29396e7f8b74ad0f51d27add3c5e91a5ba2f051055e99a21caf25a5798d1a1d696ad4389ea6690aa91d699a353e13e852444f9e50,
  0x122bd334b516e2b8bc2b92b5b8f98b9174
        ]) (by decide +kernel))
        (br 101
         (chk 9 4 3 2 5 17 (p512 [
  0x118e7c952204f93c9a2830f941ab5321ea7fba4af1ac6ba8f0517f35d33418d69f0f53fcaf5fd065fa8c28cbe35a5c30e8e6b9f2871517c9faa28cf7fab51b17,
  0xcb55487541481153531aebf90520a7543ce256a7c678bea310635a147689f11e3232481444ff7ea1d3a1ac3e50e47186569f25f4b86b06b1e5224a463345027,
  0xad4e84acbe6b903a59c435e5663ab52e4fc3c20c689aeb630cf5a38f53e6662fe853340f271545f236992ad4f86690ab93244f9337cab54654cf95a89f236852,
  0x40d0eff12b5a98e40cc73452b418f55f8b51fd5a1af3349c63d1c7f4887fb1cd718e679f25724e7f2b6959ae7b4695b4ad7f35c3458e678fe7120a64afc638fe,
  0xb66becfd63c9c4aea2a6a4e49e7a57e6227aa5abf2735c7633c9f47495a3ac735d5219a9f0938beb9a0c716687174946c7a18d71c26bb1da34ae5a49c6bb1c7f,
  0xd484a363933514f13f49298f5915331c57434390531d3151c2a4be5fddc98a1e07572e66b9fa3b4d74f8a8a7df6204a8a7ccd13e878d91b1ecbe2b4bf46d4311,
  0xe51551bec9594318efb4acca41afc19b1540d2b4f9a263ab435cc7232b0ccc544a687388d731d033455a194ad5fc6c05cbe1db356b868a3256a7d2ba38e1334a,
  0xb514690bb499a5b051864f992fd1aec727a13a609c483bf817e967195c0c99a063346e3f98e414cd544e233572324e12
         ]) (by decide +kernel))
         (br 125
          (chk 9 4 2 2 5 18 (p512 [
  0xe2a6bd35622bf0bbbaa0a28c871af332ed7e5dd72334439af9156814d4d5f8d55c8acd455a9127c8599a67a746b8ca27cbd31cd75690b3557ea30895fc168f25,
  0xc6b8cd17d2f3f9091948511564429eae113e45bfd0e17b6aa16565219fc9c458973451937845cc6134735c35eeaa1bfd46b914628c8b7093f6a8d542c70a8e8,
  0xa8a4f2d192b518e93b56b65fcbf95ca7b1cbf97f31ceb51a7b470ff3e4cdbfb5e63a1d06ad0d72b4d54b89735cff4889735e224fe4e1291af114bd3d5f49c93d,
  0x898d653d4168e3250b4169f4d0c66395ba88a94b6c2a6bfc2be6635846af57601c2ba66bb2ab47bfcfd06d70a35e99a6089f5a94767a065458125ccf09f93d0c,
  0x46f424e231c6b18e4597c2f29e97ada247cab29f8bda38a993cc713e63a8eb60fd1922244559417464b533bfab74719257d4f51cc963afebd8b53253f272b275,
  0xda4c982a6a86305ab1b8ae304bbc8ab72716a5797629e71bb87a8f705a3a1c2448d274be3f49d53eb6c70ff3e64ea39461be0a2f
          ]) (by decide +kernel))
          (br 161
           (chk 7 3 2 1 4 13 (p512 [
  0xb9a28d28c9116ea8946489d70942c5c5226895355d272a74d8794785bf5720e184bac569aa4e94685a2ef922e43c1487a16fd1fa87aa28590f31a9a76aa64abf,
  0xcc5c45dea859d27fadca5aaed79a2c716e4398e939474162e414ed45dd242dfa2635754c3aeaec5b1e9925a45aa4aba0a9d878bb24e8bc3d0b3ac87bf8458c68,
  0x475697f157bfba54b5
           ]) (by decide +kernel))
           (br 149
            (chk 7 4 3 2 4 13 (p512 [
  0x997d5a42c1454d7495270bfd2d3c488c5d723b4ad3364ad716e15e61c5d0342c51531a3ae484a8b2529651ce6b77e88d43c5cc2d2540dda45d0b55c8bc95f2bf,
  0xa27cab532b70ff7482edfaff2be7a3fcf525aabac62fba54b5c8b18bee94f43c9d24fbfd5b170be8e8adbfccf68a9ec7216a3aae2a4b78b843878cd48445d573,
  0x768edcf8d581ae4d11d23a55a68835c844b5fee9468e15487fd2c6f1
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 18 (p512 [
  0xfa6a42df37353c88ba48bbf48b82bbacbbb9a9e85a8c828897c90566903605fa22ddaa915751ca3a07114c6e68491d40d097490b415da2177353df27ea764abf,
  0x992724f0b15d170d15da6685aa62ed3362e2ed71f34f3069988ba7c3d03bf8458c68d28d17244a788d769d70911a45c2cab93f5bc0c42d6e93a2e5dbf5723e49,
  0x95e99a2d4c9244cd51854b454f4f90b1d27caa53a18585946ed345095c8f90a63c4eba896a42cf34b3348ba8d5b252664ce168ba1e2133f22c93c2c9fc0d17b,
  0x15274a5a9f7f8e92628ccd5154f62eb93169994d2428caa52d5c8bd27ab9dfc9eae62e2245e99a232bb4cefe83212aaae5d6564ad3344fa9e8ca12b98dcfc1e5,
  0xe2e830ff2f42dcf51a85886518a33355913e5ed1c28ea73510ea98a8c85474d4cd399475b38ab42a5da1869f18e36878a3bad0f47612297334c487858b9ded8b,
  0xe17b5da677f0860fe6663a6296d6e1e13da3af43353f73266bd9479e90543e9b7f758eb25b8b25b7f127152439ea5aa3d6c51ca8e3cafadaec30c9f3feb7354c,
  0x7f7c9053c4ff1654b46adc5a8f93b546a98bd6ca89d27caae53d5b3a5055347c9da3ba98a7aae8abe5594b4e94f8adb1c9f2b6af8ec4f87e90aa46393e85cb5f,
  0x85534c445c5e9a27522eb729d1c8795327e7aa38a7c14f942eb23c463c3d0b9689f3e4971c45f10e4faa6c328d525650527a21c6baf93d4b6a28d1ea22a7ad7d,
  0x4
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
private theorem sub_3 : ClosedState 218 (0x2000000000000000802004000009000000080000000000000000000, 0x6000002000000000000000000000) :=
  (br 97
   (chk 7 4 2 2 4 14 (p512 [
  0x284a5e58c818c1284a94460b1b32dd256ccb454d77c921455ea17a97a9b5b7fd5420e92e5d55849e21daaab02556e25ee5e0617aa6e5f0f2b0de3fe56999173f,
  0x6491707206839fe3fe3a649f2cb13d49732a9a3a6b8e9455ea648cd415457c9093c4f90bd78a12819f31b1be04416a
   ]) (by decide +kernel))
   (chk 9 4 3 2 5 18 (p512 [
  0x44d53b6a25bcf47899ee928e5aa326bcbc5a9e3211d2cd0d53349e6892f7c96ea18d82de3681b5cfb1353c942579ae65c9c1e4af1bcd7484e98dc7493b360ab3,
  0xf55514e358b72b7392724f351bc14260d15f288b2dde46509334d732e0629ebb8deb917b094c46a8fea31f2aecbd3d17b211f2909cf277d8bd33d35444d516a4,
  0x3e4d53798f330c932f067f1f290c5499ac69fa86ff7d85c909324e67a9aefb81a8c51a3a889da2bc739596328a19afd19b4554ec72b1437c99e51b2e2e50ce94,
  0x579521228aabce931cc52a62e778f97f9720c9a6b12a1c9d6f17244a0e7c87c9bd352255e2f4912e4e6325ae6b05150cd5c18d53e522570de61e122bd1c6a97a,
  0x839a9ccb22c82d35432432f7fbec4a8a74587565865bb4d57a9210649da7353a2c3b6c65cb2e1229ccb66876b2cb77f844b24f51f6cb3fcb76bc0cc187d244c9,
  0x46fa33d4339cea29ca93154345af4cb2aa8dab6ac8594255e6bb26422d521242659f2d70bd3599eaf2460a1ccbba9c234c52b92b4babc4d52127ac9579aecb97,
  0xbcad3064e8aa424f4fd335f222d19284f93f592ff0a1848af7e857938ad41c99444c96594d33cf50993d4cf5794e3ca2c33d5e93b2c4ce228db5e7a22c39a664,
  0xaf19a6bab67a2beababe0a1054552fa2abd422b43741d4ef922e2c8593e5256b92220a6b1e52f1258da2ad7246ee3e4fd848ad1df2f45c93cf457c166ac91062,
  0x7aa5e2547d20d539e92544479484c1578f165c3be4293a7a795695141cad426aa15f094c4829de83c9d42304a153bb430678c6e5e20efd1fcef66868a667ea2a,
  0x2e5051ea6095a5ca13073f47ec5c
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem sub_4 : ClosedState 218 (0x2000000000000000002004000009000000080000000000000000000, 0x800000000006000002000000000000000000000) :=
  (br 119
   (chk 9 5 3 3 6 20 (p512 [
  0x2648eb10f4727a78c5c669ab150cb3e4e33567aa5a44659ec488f68abb55e06b6a95aeb5b860addd218ab721c43bb476c1d46324b73ec608d5a690eeb38d4e8b,
  0x1daa15b2725c939d6af4748a8f6cd35c3c68ecb17a66a45f225cb30d6a395a2daf43ad7a658bd4cd22f922a48b562e40c25d72eb4cd5b18b0b5ba8c759da8895,
  0xb32e3a16ed54443b8d65bbad5b1f25ec2c8d9228ab2d5ee312531662748958c927474eb12e8cae6222324bb2c5ca4ebd495da1ec911f67588696c9caf0ea66d,
  0x1dab33eceb2de42af1ea1479e99abd53890b35661ed9256c90bad6e2f47aacccb0c966911355d6a7988733343717a5b9e4379ea9d48859b34b714e9124266bad,
  0xd9ea4e96d2d1b0e60d24e9e44d35a8f5b598c92f4b30439ad35419673d7d84f4d63b4f2cb33435c5eb33d86a93a6baf49ea8e439eca58ad2a67acb759275f4cd,
  0xb5e895484146bf1903ccf57a60be44f5271dd7a6ac454e1824f5f285d0c1423faf9ac359ed6e28ea1943152a596eb0f5515357c82f18d3d489473b62a51ced0b,
  0x97311172059a6bc9c8dc744d4a73c4f24b92750a45f2b3183569225c92f3e5115987926ad7cf52141bec908e9242ad3e4a9325965bc2c3ec6b14b3b9128312e7,
  0x9698793c845e8f646c3e60cc5aa1d525236a5adcd5889632aa0dd4237c6c908975c9ae2ad6c8d8f69d768972859632d1b22a788f6adb5ccd07b16f5b46d9a6b9,
  0xd70fe3b4cd8aab48892e50ae40f31b3f8d735935475474f48d8cd52e7a
   ]) (by decide +kernel))
   (br 83
    (br 113
     (chk 8 3 2 2 4 18 (p512 [
  0x59ea6bc141ddd67acf4957ca9e106eb2ec11a2ca6cadff3f07dd45d6668a8a62eb454d77f9e218e8d20ca1236b32d5f23ed09474cd43d9210a4c97acd255ab35,
  0x6297a1d051ea759a264cf5f2325aa32464ab5fe286416ae87bac75c74ff5ea2c6497a1671b6b87893da8a8611b4545af41ec838c92a45b55d60b0d44f12dcbb7,
  0xf759221226692ceb1ce363248d84b5475a1256ca7ab666a6687cf49e9d6959f684d14a690f31a89337e8832564354a321d67314e8617a66906eb32d3aff1f62,
  0xc912b84be47ca1266cc4f50f9a187c97a4b35d1a8cc74668c93e6362a5f71112a82a7a3e50550c20d1a39921a1d1d0f5ebac494e9ab891424f53ad478dadc485,
  0x334849e2
     ]) (by decide +kernel))
     (br 89
      (chk 8 3 2 2 4 15 (p512 [
  0xb8191b32d9b0521249d7626af52625ab36566581336339caccb8393d739434d52506f0f2d4f1132a18dbe46a8e67c86292fbb9cc50d8e1248572354bd2e64efb,
  0x18a8bc4cd8dc4478adc5a9762ec9d2e4738487925522e70fd878b973839c1ce750a365ab5410a9a96e365d921464b73e8d2142b747479488ed26b256b8d7474c,
  0x838f18dc9c8dc647acd5033f43e8a12d68643d039a94341c7d20e32ed17a769198
      ]) (by decide +kernel))
      (br 125
       (chk 8 3 2 2 5 19 (p512 [
  0xad33a8a32bd7f8d72bf452df43979651e4c12a260a12a1992bd938bb2843c4b9418925daf4cf0b94257a6490e7a9fe8b9f862a62a1ddd6f21275a225ccfdcf21,
  0x516093af92a25099319938d79285ebacf54bc7c9eb273fe6a0a3cf57a67a0cbb2227cad42edf2f5244c92e260916ff09122d1b7ca327f992a1a2c145c9ea1314,
  0xaf3d0c12a4b6278f931827aa7092568c912ff2e5760f54653d9fa3687192733fd16325112f4cb81cbc8c881aef5551dd61073f4bdae2673f7f8c135435c69245,
  0x997b1a5621d773f152658e68aa86c4d1c4a9ab27758355829abe4c533cb53c5ea1ab5116a20d7a790c9989229d262a8a2c6a9315ec65fe5f55110665982f93fd,
  0x131074f528e8aaaaa1aa22b4bd7ccfca8a2ae741c2edf3271ea758e656abe3d93165a0e2264e951f2658514792557a60
       ]) (by decide +kernel))
       (chk 9 4 3 2 5 20 (p512 [
  0xaa66928ed9ee2dae830eb3fcd7659060cf418ae4d4ed7abac649dacb2a347196d71ea21e97d8d47459ce5631487414831732b46cf5a7850a7a8b1cc8353e0f03,
  0xadfe21eff31483a3aa1aec4e99639bad4f45c145e9aa0e2bd1515eae4e97f9827c860af60a3c4f93345abfc849fe66ae48ca6aabbd6561f276b0e9fc9d190f9a,
  0xbb21ccd1f26096eeb4ca8421cd76098a3e47c96e789aa21ce6f50fa7ac75760a160952cb196d7326a28fe5fdae731321e59633758ed16f35582a8d6c64b2ca1b,
  0x7c8ed3e5ea444749f3432ec3e4f2668d75e99e8ccadd6b51da6498a3e99a5498e3fcf919e6a9f2789a32b1f2cb758ed2dd761ea7f83a5ea68a0eff1ea68cace6,
  0x41cf4b3ca4255d7a2f52af11163b9e273cfc3fced4582dbfcf932d1a73d0c661c4b72e4e71725b9ce8c8b92f5e32b35ce6eb0ed3a4d55c81cea241cf35b4adfe,
  0x63d4cb7c8bb2a21ea7913e7eab92b2b7888d1fe7c9965b116ab8ba2792a61cff2b878b92ed43738b92ddae1fcb706795d1d3c9093fe424aa34e71963d9f273a6,
  0x6d2b469e2f50ed33de27a92f7c884a4ec919e649f28d838c94ac7941c64a872787855242a690e28932c914356cc9235f30f7fb2c5d96e2eeff3b4485732b32d1,
  0x875cb9cad97243863449a30f125254f23e4ed469e264c1c1f2d11ccc9358628893690c73326b614435a34c983bfc73a3a848913fda23e8ff535732b15941c19d,
  0x23af13a4f91098e8
       ]) (by decide +kernel))
      )
     )
    )
    (br 89
     (br 91
      (chk 6 3 2 2 5 11 (p512 [
  0x6f1096ba8aa1d2c2d9af2b0de4e8d7a5c9cad95b358e6e70f92d8e6958b93bc3c35c7b95c0c30c1e4feb9495e243cf1495f22b4f52e5431b
      ]) (by decide +kernel))
      (br 115
       (chk 8 4 3 2 5 14 (p512 [
  0x23f53d484b97d8b93bc9c579f20eb4f50c2fa59764d4c592c743ed2b5ea96748731441d5174aae4a15d8a11f27e9e48a9d24b0f2286bdc5c9c73358974658a91,
  0x888bc4499629092bcfd316862e4a1426321d4f92a2aca967ca8ce99ad148c9fa484e62d42f5465dc252d14679445733117aa599e2134b7e95915d5653da7abdf,
  0xafa5ab66b51ca59d48cb3c7c9da1032d5453f3edfa8c8fb146a5abc732ee6b090b94257a8
       ]) (by decide +kernel))
       (chk 9 4 2 2 6 18 (p512 [
  0x135996cc41d6567da85aa41d3d4d44d612a2a2a9ecaccb33c50aee2e3ecb799e8320e1b8f18ba553222e973c4fb88861c1c839c69729f0f2ec1467a97a85f2fd,
  0xbd7da54ad84891c573028ba84b54aaec53cadaec853c81690a8e9e60a56c955a883a1e8ba547f1c5434393be45d9f6254bd2ae4b8cd31503510a3288aba0caa1,
  0x4198632d2e25f094154271a18bb3ece346cd79a8514d655e1f5b1ea828bd5198383a5efb0bf87fa38e279606b71b21ec091720f5716d2fa5896d3d8141e364b4,
  0xa55aae31068c8fe3549ec641eccf399fe0e26505544adaf47f4b8bd9a84a89556e5e9ea0ad593bec1bd4530e5aa5a3a3ee6230d0f244cd9e91b19761a4b1741c,
  0x5415ea5ec9d770f1aa4249d748f225cd733c6199e769aa7f9a8d51dcd71aa6191ce91c6324fc8362c0c284aaa7e3b8d8d626a8bb5c4ac1c4fd868e92af15e831,
  0x4e2eed0f53da2ad50aa991865799a186477ac14768f540932f150c6c8d91761905474c3789d246d074ac7b7684b0fec31ccb1c9d9e3d44ace62598b070e7170d,
  0x34cf3c9224141fce283972e919af51da5460e669ea954956a30cd72b4cb25531196838cf4a8cc5d9965c8bd1726b9252b5126a62c95e22124f49ed0e0e3b874d,
  0x4b20ebd74874947097681e4d75b41de21d25e9da971eab51da7aa32a10f251525284d62dbc6562b2a5a0a5ebc515425275dc5c3586093ae9484fe5d8f51f4af3,
  0x11151c84bb4d51e24f5da61b2c3c58a1ce872b1e23d56a6a9da212ed50aec4ca0a619aa146cb41d
       ]) (by decide +kernel))
      )
     )
     (br 113
      (br 74
       (chk 8 3 2 2 5 17 (p512 [
  0x209930c7daca1271336a212f51425223acf50bb7f9d6af20ebd90835b0ccd5095ad51fa7c9ae758c748992668eb32576464fd1e2be9f6334f35118648a055f11,
  0x5a9eafa7e2ae9fd1525a185dd14bad451a55cd79a8bb7e90b25b430bba29ea6b9968d0ebab9af35828d73fcf5978a8992bb17aaf4d4fd2b67af9192618c53350,
  0x38c1cf15e84566b59484c34659230ce93c64ab51d2a89e28b8a1c84f164ab43b98663909649fe3f4a29faa8cb5432a27ea863fe5aaccf60e3248cc153d8baec8,
  0x4153551c236a28383d9e4c9488c24ac3d98efb3a6427880e27920ea250e430543c8d3c5d6bd021ba519d191bad8eb2167b216
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 19 (p512 [
  0xd98a3a4c36b90687d647c98a4cc9d7fd143e4f261cc430cbb82a9af51517f9eacd11b1c4e6354f925abeb63ac999869abc4f91e27ccbccd03f906d782ba64ab5,
  0xa4fd668a8a22bd13af143dd3252169599a30dd242e42999217d89f9a2859338cc142146f5e9ab211217fab2759ea7904eb457a61ba4e2133a893b8113d3ed3c8,
  0xaaad18626a1fd12bd2a4cb7586bd44d13c63a3455156d0ba78bd3c4b730d0f4747dabe5e2f46297ac9054b5cc35ea0c82a5eaf439351af313452f5451d569112,
  0x4f63a0a244af4b7ad810d3541c7357af47fab65fdab85add064d483cf4d7cbd960c63cbfc7fa12710cb90a1266a0c65a6278c74bf99735648712f41c67a97add,
  0xc859f614dae3acee83843c8af485add0628475a0daa21ca892d4be164cdfebd1f28599a4557a991f25ecd47d9867c8fba2c446698ad5adabc5b878cf521c28bd,
  0x85f27acf48aab6e98b8c335c790f6718d89e91aa135dd6b713f50cc31cd334d60a2ec3ca3a37af64212ec59e9355090725d470f546be5963d47fa56a390e8ab0,
  0x5b99a2ad718a336b6c715b4f52d455336b9e47da326198e45a56bfa173f41af495a869990613a2accd152a2bb4aeb60d11e4991ace24c5067364e162ec958d72,
  0xec449d63b98a4d5196b88b1ae6f618d722cc919a5d98645a24619dc465129a8ee6f314829f228f1b243336b87927468a2c537f9c6b656cc52b64d59156e5a3ed,
  0x56daac50434cd06318f665b1c7e8f1344a13ae7a7a8f2749aa9088d3d47fa0ac91f596354c50c543bd4cb11621ea2ff1ea659dc619f26acc43258a6a9d309ada,
  0xa12aa6b1fc771ae3fce9bea0c645aa7e9054e9c4556fb5b1972f116419428288318c9fbfcfb64883
       ]) (by decide +kernel))
      )
      (br 125
       (br 146
        (chk 6 3 2 2 5 11 (p512 [
  0x56122464a070739c88abe54581849ae42d4340cfd9887f75a5535047a39af2f28e324f93adaf051478495e7594757cafd0d35aca0a978f96b8eb4152f4267ea3,
  0x4c
        ]) (by decide +kernel))
        (br 80
         (chk 7 3 2 1 4 12 (p512 [
  0xf350af3ad9f0518e31cbb32d358294732e5e2ec8320ecb9e8cb19641a655f2d4b8b030521d2af920e306ad4f50e7e8cb978af2a4ad909aa3560a24e7f9cd2ac9,
  0x3ac57a350b0fa5c98ed5172658bb1ce409aa97ae69e27eafb3cd5bf8e
         ]) (by decide +kernel))
         (chk 9 3 2 2 5 19 (p512 [
  0xf9d651996679073d576331aa751aea2a36a1be52b0517751d5ba788e51cc93fc4ba8e6bbe4b965864c9c9385ead8e62e69f470cb7cb5d461a25c9972751d772f,
  0x967b3145ab5cbd0c17c8f5629ae911356291665bfeb64d58342d473aca30c96b9d662ad45a9d6a917a32e6a42cdeaf1ae62916648fe6abfd0617ad71aeeb2bc3,
  0x4248b3ad9e3793f56dfe33ca399a16b95e8eb2e42e27ba2a5675b9c6b9d63ad0a6392b5caf62232d09196ff1968b64c843e5a2629d62a6324f70749cff658cf1,
  0x222b95fcf92862f5972ecf9256fe5cd645dcf67ea31d6214c51d44919e5198a33d168318a8599e95216d710b5367ea1abf91019ab4c57f99e849af5b14311d07,
  0x498ab42e66248a22956a9311af3d0af2767aa2be4629968b6483fcbd31d7265cc4afcd4c6d449aa63592b67f9973d0cb7c92245b246497a75abe8654491444d7,
  0x7cb421e9e859f2afcd47ca164ca9a3e66b31ac8c52ec2457a5d98b5b28ecb9e87389c6398a5c9ec5c95ebd1f273a46220fa44cc4916251126237d6448a22c54f,
  0x64cf1928b5f55165854a0c514955e992af0eebb152455355688aab4bb4ab2df33d25acc85ca16afcc6e225b47515f24c69a1715c92a56af55f9a95f5447cac2a,
  0xbd1aab915a5cad4bb98a545e86b1646f578c9545ae2f4ad2144920fa31aeeb4a888af4d533c4455e544ff6bdf43d4ff33d5e8bad87706b19916c528a93a55762,
  0x26aad1fa389d5152159e2edf231c854c622bd1272e66a6b97675ad47c99693a626bb2435ccb1724d5765aa06a24d4c9788d728ecb7c8f932ceb488a79aec7888,
  0x214e7065cd5f23e4f18a9ce5cab445507569525cbd4c5176
         ]) (by decide +kernel))
        )
       )
       (br 107
        (chk 9 4 2 2 6 18 (p512 [
  0xb1d6c10cb42d1a64ab5f3350298ef1b1ad8612a788bd2dd6a199ac5cafeb18bd3e525c58ae15e8e5fe668316e76a8dd60b941bacc33fcf546e062dca3b0e573f,
  0xa2c551c9423572569313d454aa28d905789eb81619054ad2517292af5d61d6a8a4aed2a26097b1d17b0512d61bfeaa3c5923fd172074b1eceb56d466887aaa4e,
  0x32e8e45e9a32d4dabdce6211a7f464a92bc8ba22b917a78a2e1cd1a9595bac46de27ca1662e0a7485bbc505758b725f05604b53c58620675adc61a2e819d6a91,
  0xc5d863da8c658b932e7a262a3b0dea99c0c32e8e8b94dbf97f486aa20b4b16ea8a97559697f40c93a8eed2dc96a2a8b9525baa293be67a3e4bd1dab52dc3e4ed,
  0x23a8a92dc42f519282be6aa31497a5b05234839dab920e10d1b249da7aad52ac31da324f9278c9488c7314b97f8c94145695e8d8b8cb244e90fe99bfc0dd4bc0,
  0xa74a5e45e7ab91828aa12425da455057c92b32dea1ff3d13d8da1210ea2ed27af5262f92e62a65e7c9fe8b8e9bfabe37c08ff4750b46d094149790e9ea0aed24,
  0x216f946cf513aed1927cc5c3e4c93c8f93d4ed318c98d8f93d62e1e4c9858c542dfead25a78992a912
        ]) (by decide +kernel))
        (br 74
         (chk 9 5 2 2 5 19 (p512 [
  0x1997593560646cc11fab93147ea66a3972608aa9fa8356b2caaa6619e5eab45eae65aa18fd39c6b32c489e662a30e6ac9d2659ec7f9461fac53a4b93baee1707,
  0xf25a8ed3bba5760ff749ea324a1658ee39aecf60af324c7abb0662972618f53e5fecb0ff5c98abb0795dba4659d262a443b9ed460f950aec5db2dfa28c61b2c5,
  0x326c67fb2cc75dcac2e52b3d4c52689ebb45552d5664e62a32af304f9192969198bab5961423f91a8b9f2cb3142e4b5a2a62f10ee5c90593bd4a194d3b64e968,
  0xa9e303173bb0d6a4fd473fc67c5ce7578579dcc751cff03f70e3b0ad2e63b0c7b1ae163f4c31d735424c51cee913d8bbd4468679dd475c9421f27751d0b578f9,
  0x22e779ab3d09759fe6387fdfc6b0ada7b354462e776187760c631063bb3e06a783ac5e678d662862c5ceec340d7a0a3bb4ff0fe66be596eb53c6b1cd5a22a9f,
  0xaa2ed7fa34578a1679da43cf13fd5a990912eec23051b336322447b9ec44135a2a349742d5e4f5425199a1c4c11828d3c55af90ee56a4a2b485bfcc37c9e2c9,
  0xcb3c2b4ee2e4ad4b89eafeeb4c5e20bb1764114c8e38c6438cf542ed1da5183b9db5730cff57c141d75745d279a87aa42393a5da618c35e490bb62a15f0545c9,
  0x45c833fd0f2847a9e28
         ]) (by decide +kernel))
         (br 131
          (chk 9 5 2 2 5 17 (p512 [
  0x12e4e91453d4f1ad972d118b0511a5c90a2448521cc6098c951b2cee3145fcc5279c4829fa628ff458f62bc86cb1dcb95090b09e8723b051925c9ce5aa8e4abb,
  0xdc83172549facb9e843d2c65cf5461ea76b2e67030a33aa7a459a2748579ce7a9c50511a7896a7cb46b6172ed10f62b24324fa244c11ac8b3895e43a359630e7,
  0xa91fac5224e9618fd2b4c50f15692254b2c3c5fac39291925cada3ae7286ed1da6f31ccb16a7eb0d72a318630d633368aa58fd39c8c9fa7d2a2a91ce7ad66621,
  0x3a4b91967497a5ca1dfac315238927adb22334cf324bd0bd418f9ad9c55a3f58a55cff2351d07fc9e8aa391923491998ff2467aaf1fea9324c5658ff1fe4899a,
  0x5da24ac1a7aad7c88d05e0a87142468a17ca0aff1fa1e27cabe0a2bd1d92b245a95e928f53b5965e8ed414769ea3e52154b2c749ea3a487c0ae4c526857b34bd,
  0xed1f276ab4516164f5da62a32345e27a93d7eabc51533ab8772e43b2b5da7ec9c888569f5171ea42cf
          ]) (by decide +kernel))
          (br 149
           (chk 7 4 3 2 5 11 (p512 [
  0x5aa77f4b8649f2579d690d5cee4f4ff2e45ca227f9dae90f250b34af8b8ad63b2c7594b8b98e3ac90b9c35b14b716a509125bba45bbd487b2c9eab2abc5ceebb,
  0x1cffbfba4678cf18b67a5d1722ec3bfbaca39ce3fd6e63c0cab9ce9095e2bcf655ce642c1d9d6b70cbae4cf7498b17619dc05eeb42f2e578ad314c10c5508bc7,
  0x45ca3a2e90b145fcd6b91175
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 18 (p512 [
  0x11fb0f648392447d192ed3f4609228d0498b8871320d4beaead0bbab9edf23ad173f46f1725191956bb50f10e8ba1ef910e62a1e82b24306aa569f2649e5fe77,
  0x167ed0d5bab9732be2e11a97a2e43424c11fa9161875a4e8d21c8345c9711a5c95ec126497a3a7492e20b554755e51a741e463036aead76885bb47b40c7ec94f,
  0xbb8b88c9c47f1872710530cc993c6c518513ad2f030a3a3c2c285329a85720d8664bfc8a9221f38533cd62e59a829d31717dfc555311fa75dcc5651d1530575a,
  0x54dfe15af9324428af47082414eabe8596199327a18abd0d192af034b91127a938326799aad11a9399261a8cc50c9cb95ac09a2a919e6199335192628f946942,
  0x1bb5053e6175b2b63b547444bb5c864bfccd56c5c5f9715f438c90faed9394755c98a4eed3a498be61646457ddaab9eb2775a064d5311453e9d609b636199327,
  0x22eca90b8a1ea3d0dd68e99a4bdfead1da668cd474ff56cf43c92e46bd5f23ac859da5194756a5cff1463b4c956c9c9eaec96a4ec71825d8a37f86b85d0c938a,
  0xbc74d1d5f28f630878ea8cbd5d685d0c87d6c5ca1275c5d9e45c591bc8ba4ea93045c9535b0217a88343619173068ba35050fe458dec37f89ea2ca349487bc59,
  0x2ed4356c5d8cd85be4c91fe20aff57d5776b1cc1ade6798755e1e3acff5d8c33fd93170e94beaea3a4e4bd279e88d2850ba1ab63d5093ae2e4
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
private theorem sub_5 : ClosedState 218 (0x2000000000000000002004000009000000004000000000000000000, 0x6000002080000000000000000000) :=
  (br 100
   (chk 9 4 2 2 5 20 (p512 [
  0xfdda73996978483db5c9aa168bb3432d2510d2d8b8918293ac31ae7d996ff18630cfe4c64e9a91b097c8cf1f6cd1da73996c31525099661bfc3c66e3dc4d16a3,
  0xf7031f67b07d8960630d7ea1a2f195647dc443aa6a929aef14e8f1968753352d4947690c6a9ce19a398ae6289a3fafd5b355f65d9fe7b0a17687dafd2d3dc542,
  0x40df6242fb3b4838ed908fb3b607871af631ae56bc7525f0bf629966b95a750ed3c51570a27253c885976ed314d70aa15f90a324d4dd8e3866afb9f87dccc5f9,
  0xc4c959ce93a2e2654e39d8eff0ff20cc339a0542bb0e1539764188744c22dfe89a9d9626487568f14bb3c8aa4a29a496667b515157d8fb739fe35c85a065d877,
  0xe65a1662cc5fe18a658875396af116a54bb41ac8322d0efb8987dcd51924e45923a125707314879c64d53138a6612314769f7091223d8914194f271328ba0a61,
  0x719661bfe6e182ad08715cc58499a7fa9c95996c313217ea9469f6a11ce709fe779969781a2c7d95541d4e768c56182a9228ac64f9071a1e427caa429e8a9924,
  0x8dd4cc692b2ce753906fb0c34386b42dce30e263185e95a5f9cc1ed4e638da8714e63907130875694254bfc318f13ee267fb2c3b57e7f9ce62b0c66152c33eca,
  0x6196a871ae61cc5f21421e49d425c6709094c61e7ca9dfecb07b1cd425e95224e5b31d091e33509e3b98e4acc7a18bd2567b21e3221d559a9cc40d13509f2212,
  0x3e47ca3230656ff1ff090ef3c4f69592b7f9cd4ee312e1833ead4e1244ef2fc5abb4f68b8a13b46d14271a9c56a1260a5cb5438b561861a128ba5ca71ae4b942,
  0x95bb4f942c42c9941a363d89f96d2b46c6b6b90362aa421d8ab508dafe428ca4e20d2721c549825ab0df21ed0b7f9e246c811525e90ef1
   ]) (by decide +kernel))
   (br 93
    (br 103
     (chk 8 5 2 2 5 17 (p512 [
  0x63f4be142831068728c419dd8e3f5118bc4c3f9ce598f53fc5eacccb2e483a1d064d4cb2ccbd5a8659663e9821fa641cd5a752e4f21d6b098e1f5da9aa654331,
  0x59077d9073ee7a1f7451d3351f73dad907a79074f51795bfc20b213f4f183a2e9a8578c86a9829fc84e99391948456a42753b8ed2d54d4150ef504e5567e3f56,
  0x2e26ab93a65615a57942e77d88d3a4cb8fbac909723a4ad8392f454e92b4eb8f87dabceb65a1c445fa7687ec1cb339d5e6188775c9c74a665c92d2fe5ccd5076,
  0x618e92ccfb828cb2b4c32e5117ed142bcad3ee8a1fc7d1872f28c61973213a878a7a90ae4c3468fd3c4fb242b90e92b9f5021aa4298e468f19aae6b34f15ea3a,
  0xe926a2e4cb444fb57911
     ]) (by decide +kernel))
     (br 64
      (chk 8 3 2 1 4 17 (p512 [
  0xa2d4f142e0a16abd7f861ad5f229cb52e5da871325788741cb5629c6658a3234b55c87f598ed1f2e721d7e186eb10cb3508579e27f9da5ed2d051cebf21e3317,
  0x560a7c90576a3420ebd20ec52655e6b8bd5186ba8cfec31ce38d5e1c6a99cc95a32eb354911c67d53829e669698d2b839066bbfc718fd619325f8bd538bd30d6,
  0x83195fa29d0b7d9354847d4cb5414e51bad2d1e2419f4d53dc143365ab9d32f90e92cc1e6123ea9d7a5a9aa57572ed0f2519aa2f54f1f50943ca1738bd8590b3,
  0x1fa29ceb425273a5ce1f49135e16bd0
      ]) (by decide +kernel))
      (br 118
       (chk 7 3 2 2 4 15 (p512 [
  0x75997258d435453546c59af56a61cc43d4ea5787fbd43f8f6859cc1fe167d2bd32a110b5f94e3fe0e1f5aa4c8a17a87d546422e4a1415862a290ab4b9286128d,
  0x8af41e4652d57a3a9c47396a5788329cb55ea1c59bc4389e27aa64a6a7a4c9aa1714ccf5eb21166308993899146643090319ce439aa995f8bd8c8bd7887b232e,
  0x20a3a9116a9ec61232d09f2308e929cb38
       ]) (by decide +kernel))
       (chk 9 5 2 2 5 17 (p512 [
  0x492317135849223dbfdaa50c50a87711d642c633c8fd42f2242e5a78af47d97ed51661f6993892278d44438d54cc5c1697a7aad6621424c8fe5ab8c8735d86f9,
  0x19fa35e160af4bdc659d1443cb43acf73d938c15461235e2e49ceb07146a1e5aa1dfe15eb33ed2717e598a184a6417afb389e250a35ce0fe5f8be889227b2bc8,
  0x7198abd13f3bb0c4ca16fb087b0e42f50eb44c4e62bc51a0bd48943511ea514f5619273157b210f63a907354bd46c64a2b42b8a1dff050d70e287468a7264b5a,
  0x64289921424c14caf51aff0ca5a912608f19785abac913c43f98b133da2e28caf85875a267b6a81f53311244c1194a11423d8eaa32428cbd443bad861114d543,
  0xe2bca76aa5e635e8b53ec8c96b0b4bd0e2e47f2bc6aa4251a5efb0f62b4c55ec1c1d6871757a0cad53a532a77387545c7aa64211213f98ec31329ab9c6094d2d,
  0x892246d34c4a2289c5c848e72fe62997e89910998a225c922e77d88d22e5cb0c59a2653927839194c49a7b7ab545a942579511eb314266a23263a0cfb6a8b515,
  0x3838cad43bc45195a59bf57b1707dab4b524e75b9c7b1ce56a8d7a1427eba4eb61888abc41a1c990ad438fabd35cc33ad1b0b22e539ce2a4565ce8ca2246af49,
  0x8a938b9106af09a7522d1a3c457844a352f465f683a1d7a2d58610e61af45c97a8d18673952992fdfb110a13acf5469151fa8acd5114c8c52fca29e275a0f117,
  0x286a23c56b7116a1847dc861228cad4892121c61244fd579e228efb47dd6bd20e5a9
       ]) (by decide +kernel))
      )
     )
    )
    (br 103
     (chk 9 5 3 3 5 16 (p512 [
  0xe8f4ad6587f3f506318e611a4bb2d4e29d1330d0e40c3b5983facca1234990378fec3599d44690e4e96441c773aaa4a7458c3166659d68b1dc871d266a9e370f,
  0x2e186e1444990f19aa5e755782c9346354cad96334bd20e3f57a3f9bc09ad570a647d98ea38fe39c5731c7f418e71faafabc73378e11fcf2829d56653a2c45c7,
  0xb0a0e7f0fead29e36b304f657351bd477585ea0c754e83ed5e4bcad5223427e63a42b928d1a4ca0d424dc1d4f51658685cadd24dc9741ca312e21d073ad1c509,
  0x3587eabd2745d036586aa5b35214c77d883a267dd552b4c8578e651a0c3b18e18e89a0d351dbec7d8a349e8e95a06cb3a87087665a0cfb0f541a647da56bd568,
  0x89baaeb93ed1342cc31ac24a4a96a42cb3b87a95acb15a50a163fa0c5e9ac102411a5d6634bcac3ac35855125968d06d13d968708d65a655aa70e7026b1a072b,
  0x663ab455477758aaa8eeb1d30b8f875ab661a0e262b4248e12155a83285f6115569075310651c0c4195356c5d96971ce0dee726aad26aa17d9861c307658e78b,
  0x4c775794681b2c5c9cefb0af21d963d4c328d4310745d5e61a06cb419f7471da7f9357d83aa4ae108d70aa2ed22e99658e63fceb0e147d3546b2ccd2429aad54,
  0xc356cc70eb51ba45
     ]) (by decide +kernel))
     (br 115
      (br 83
       (chk 6 2 1 1 4 10 0xf13547b11a8b0eb43a44a310e819d61b57e668579e2bd2d4cd51932ad2cc7596627a43bacb36299b0f (by decide +kernel))
       (chk 9 4 2 2 5 22 (p512 [
  0xb22c18475668fa599f6748bf3ae8ea320e709da3ac62c2c76c7caa1fd0b45aa461a85060f6b30fe8b8788b2267f8c641966fb11659c0c385314248b5fbad5a99,
  0x3a2629689b0c8b638c31424e8a98ca457e42c388c3b1a455e3ecc709d5f98e8b56a1c31c8b5995e2bd86508fe146f93b481916b31666195f07166fba387b1acf,
  0xc65c278a0d5a8d0c5759666aa36069204f9a8a334526b2d1f3153ac1ad1f599d65a98357af47eb56560d617acceb568599872b87887b0ca346c5c48a1e47c6b8,
  0xab546d51fa61a0e285f615ec30c331dc28b0c3579d25c9427595817abc7f15250a2c85af450b1c1c2a95f942a341845b0e1e41caf2fcb531c5f98e8b0a33545f,
  0x6970fe8b87b0c3ed7e1ad4747d662cca11665492ee12f4f610ab3408425d66b51c3f4eb418e68142d5e2cabd1ec7095e458599d6bd1ee8e8317e50a447592e3f,
  0x32ed0e64b916e1a395c56cf62127ba59d71f1722bc77959ac519727f3a85e9c37b2c71f1ac7f11f3d8fe35d6cb896f358fe8b1725494262bad0652c958f6709d,
  0xfb5b44c633ae5656ca328eeb178a31d622d224655a3385abc458975e9091ecaf22c50902b331422d7e62c1d190af2aa973fc7a8caf5222cd071665cd6c7e9c22,
  0x85ab5470fd4659a2c15a489ac958e61dc7d663d98e7d8384f2a3858b33ee062b51647cfb75a5c418eb1667dd4475a86accdc564de3ad54598bf7f568b31066f0,
  0x3fa8c2fd66216bf1acb31223b90b5fa0c7f5183d9f259a8cbf3acea878fb63a7487ad43fd131d4de4acfb42d0620ea33b8fe1d43b1e247c7f19a8dd6ad216638,
  0x20c910cd1d5725997541c37833268d61f66f31c6283aa8751844723e6f31e8e06a83
       ]) (by decide +kernel))
      )
      (br 76
       (chk 9 4 3 2 5 20 (p512 [
  0x10b33ad7e6594e7ecc5f21d63ad16bf10332d7eed31c5fa626b98e05626bd8589b99a5aabc659c6a77f85988b7d95e19a5741dc66f15e53bfc22d7e63c2daaad,
  0x2ec31eaed5ac3c2cc8b5f99a32c8319666bad0343841d9681afca90bd7599663a1dda2a6bf234eb33417f53599d6ed17e75966bd8b8658bf33432a1e6ae12f4f,
  0x7a98662d1c82916e307b8398f1f598732f298a8e1c67939baccb1aab30f1234f632dfed75388da9c96aa2545c3553f45f9668b1c26a91676c4d523acb32aa7cb,
  0xd5414e13e4de2fe571715e5098e82b0cea1ea7ccd4ed3bce13c493986708e1ad996830deaf28c51aa5aeb308d759c2768fa304c5438a9195fea70fe4587e9bc,
  0xd5458e6668c33ecabb8c66942cb958719ac7328dae43abc9591620ac36387ca4f5518c6a9faf524f0944cde42489afc45a564b5316a9da1d347828cb1cdf26f,
  0x70ed419554635c98a4288a0c870eb3eea29f9ae8db8451e16242831d5d6ed5f9073e4a8b85033b656484711075f9a46187fb0cee6a99a238ae5198a65a0d16a9,
  0x26875ab0c669593d4262ed419f671986bf1135f9fe3d586a35a98ed70fb3acd718a8306195d07a3c2c3ac5fa39bd46750e31c74735d0631c6190741d1c619dad,
  0x28646bac4c55175bb47e96a2fe7e51c45cdd070bd37bbc66ba45ab2cffaaa8ca107337a2e7f942c70f50f9aaa6a39a
       ]) (by decide +kernel))
       (br 83
        (chk 7 5 3 3 5 14 (p512 [
  0x69cc6b8d739b8c75aa2819da60a2d0e40c7dd0c759c674a06871170f35dfe22c305f27898a839ee56bd1c67d860b8cb38785ea3470a8471c3c38d7aad7f922d5,
  0xcd7e2d9e23ac54cf932aaabf3c6a281ab45fa070f35c5098a2bdfe0e23acf97fb2d5a2a4c56b83dc861e8d1097c98a3c4e341c3e53175964d74ce1e43c44a1e5,
  0xeb30451c388bb53759f260a2c62982730691
        ]) (by decide +kernel))
        (br 106
         (chk 9 4 3 2 5 16 (p512 [
  0x311ac7508c730c38c7f45d868b06f6198f1b54c3c519c6818ff3ecef1517ca067f8d2779e48fcfce31f71337a1615c8338c189c2bf1f68586f5ea8c7fb1d1aad,
  0x3aa2d867d9c64ba347d98ac754cac3f4c5379863188b8f660d2c8b06fb9a2f1b3f90725c757192b1ecc78f8969164686f44c835c982c30753d9164b90593a2eb,
  0xbf3ec7b0634b8f68c82b9bdf683598970ea708c52e4e175abcc10ea70afc3d8eab31864c65b175081f6753d9dab363841ac64dc10ab275a692d8b82cd35c2c30,
  0x9fe769dea32858e1fe7eb14e317e751f22f92e31a0abd0a39aa228157a44545167c9fe359ea217472f557718b93fcc33d4e30836297248a5d197587caf4c51ac,
  0xb8f8af718bf7798e31df73f41d1c4b9064957f58d1107c8ea6f5e86f2fcf6790f232a0a8b0a8cd4f232c25461d51b30438d7e28ce11c682afea2386067b5083d,
  0xe97254c84599c45fcc45f98a758bf5ca84f64cd21216cfaef031465095e9bbac9bc242ccc7284f6790ef5e97e4b4c75488b578f53853131d42fd066c2d1715ee,
  0xf9d7371c23347d3d9867fb1c3f91638cca22c6546871c2cebab92131c5199a5fa0706262bf3f48d3acb928c5997e458e37d8fb5c9bd7a151669d64b9041e5665,
  0x30cbf17e718af2fd2f572cc4cdc677a067d87b30d4359c1c5f9867
         ]) (by decide +kernel))
         (br 70
          (chk 9 4 2 2 6 21 (p512 [
  0x5a1ea161bb44f542a885d1af3d2857e0e683608bf4fc9f9fb555687b4547f95acb5183047dc1dc639a0c41cff71a2c2b5d67196abf1472b5d6425f6a35e9daf9,
  0xde5e996ad18e7b7090732d863fc7b0a9749c262b0daea314290aa29e8578fe9092ead285968198e284cb454c751888a329aa4245aa454abc5aa8c518e2555069,
  0x1710b38d5ebd216e1958978788c8752a42f53d32c6561425c2af56854a5dae38497414ad2f58eff0ff554a9c14de20cf60e6bf31c37af5150bd378a915eaa830,
  0xa32a89e2a94589ebaccb1872b35c4adfa70957a2aa461ad623171863acc5106bd30d5e223551e27db12a6a1ee15490f3a43aa1ee150c1430ca69facb1255e4dd,
  0x4b95e9e3351425786b46d2b0ee43a32a8b2ca39e284986eb708304ad30dd6af5e875a2ae11d6bd1c30f4b8bf2bc41cc39585c97f2b50a1e32d5ae10eb57af470,
  0xe4af15ceb2a5172b0eb6198a63a0d0f50b846185e8eb3ec75b85065aa1c7eb0cd75787ea0d0335c6b9860c33294d063d8eb3ee56e154c4431c837e9d615a5ad1,
  0x1c545597ea7e1bccb44c75cfe424fe330b56855d96619d44fe8eaad443c4cb3d17e1950f65987210cb30d5e3fcac41a1e7b2563d92b1ecfd1957e61a2d521c42,
  0x3f50310638cc735cbf5696a871ec7e8759fa5c9f755418759bcc34dcfb1f707958cb6b85792ecb20d03019bbd097588925df681a
          ]) (by decide +kernel))
          (br 124
           (chk 9 4 2 2 5 19 (p512 [
  0x2cc55115e59cf57aed0de3d97e1ec5a97e5993f7d9be8e2442cd2e7d9d6aa0ea598e66f3ad0b5687ed0ccb10727f47195171531f17b0b5fa0a913d45fb5d86a3,
  0x9a7520e4b90f23f0749cea25dc22972b43e2efd61acc106c11c55e4e8cd25cc10e1aa8ca9693a60acc93a7e85ad4938b287a8586812e25f87a996a1194b5438b,
  0x3e8c67120e93a1efd37a8625cef5452726ea2bf62e0f64ba4482b5c958de415ae8796f52d1b2968dc9d0f1be0470a8e2f4e137d5496a1e82942414914c4a149c,
  0x952b5618568de6b873778c67eabc4457eb55e8549c2669824e96ac32f4f6970e16b8079fd2d4247d2fe4e1471d60e569aee11af510b67d91695a5c878ea56c9c,
  0xf3d10e41c9c2fd3748916419dc5a9ed422fdaec3084bf596197517d9820ca48a56a909a3891722d0e0e2e32a4f537a8445a166ba573f1c2c11c65f9ae9d25687,
  0x51ed7ebd0c28889d4895582845b841952d3ac5c871ec92c145fc3d5220a938fe8343c8290ea95a8a920ce107343a2e32e965f90f4b60a6110770a6e1528343d0,
  0x1a448b2c45bec0fa3d415d6a921ea11966693f7dabc38ceb378e3414b51d6fb438fd42d1622c732aa83a62ad092b
           ]) (by decide +kernel))
           (br 118
            (chk 9 5 3 3 5 15 (p512 [
  0x2dc25e9ec6584bb0cad384a9418f70b5f90520ccb638eb30c32d865e923551863d4cb75d1c65ab55e10548b0c5e986af15ac71d68a95abf07f2b57e63c3d1687,
  0x32751132fe5e618c38c8e93890731cfe6f25e6308374a0eff1725f9667b45af42a4bd1dcb509143e06372f71310b899ea6bcfd8640d3f18c54a0c618eacb0eb3,
  0xb38d818d5e56a0c6197e9728e4195aa375848a8c8327e899ae9d106af8590744cef1ae2facc51afc519fc1227512546972c28c9e235f021e33598ad4f624441e,
  0x4ac8b49e1f132224088138459d8d2246dae23e7535e8e0eea12fcafa5cb595cfc1fe268196630ca35543bcde7fd6c61d0d17358972326197ea1a2eb39587896a,
  0xc717093524e83c64e9143093a810dc5112228ca12e13d8a11941c54232b84b540d54466663e8bf6b88daccd7489215561f05286849ea4acd7212973aa0a4f497,
  0x2fc708ea48a8465236b51c2195193a8a125d2225c54b5c8398f2b1095096a90c3c6f811250d50928
            ]) (by decide +kernel))
            (br 127
             (chk 6 4 2 1 5 11 (p512 [
  0xc619962860a8b0d7828fb5548992f42df6ad20d7aa31f6838ad5450915a62a5c1bdf6619c7192b6859c72b2d57a2f48ba6e38d7b2b0ea71a450246448d560aaf,
  0x5a83fad57a35cbd8290f54b0
             ]) (by decide +kernel))
             (br 130
              (chk 7 5 3 3 4 13 (p512 [
  0x53048728690aa685bacb1bc448b0d5e1d67b0de139113ed195fa45461f72744cc340ce910683b5d66bd1d61d2b35e892a86aa983513d5136194d2f4c1386430f,
  0x1d67a9f6af083165d663aa4d7155444a3305226b96a1c50b34870aa4c12841fd7e749c6917584eb85eac31d66192
              ]) (by decide +kernel))
              (chk 9 5 3 2 5 18 (p512 [
  0x4d033d85e9c248a5d02fd28eeb618e130c489ae18663d54f170aa42a4eb61ad4619d67d8c33ac7597a719d68e14cc11f660a0e75d447d9c6619d68148abd0f11,
  0x86bf17e3b8771ac9d4884ba44eb61a8d030b03acc71dd061de9717c7748a8cb31f62444896473aa96695afcd717e6bad4f61552d22c6b92303122709172469a4,
  0x485191fa89bc50eaf1ec30caf43a563dad45f9ae6385fc9cfb71ab47d922898911ccba20c2a2a2759d27561a8d7a1d670a1c748a12e5fac30e96196acb083439,
  0x548915192525731509152452e7588330c3bceb46522bf083a8a9151d7e63aa4759e27d90619747554717eabc5f9964c5037e88b32e262fe7ead1ded7438c31fa,
  0x13ad86898fd658a96b83f52e8cb2d5a87708ef3c445b8ceb1e2759468f9c6314fd348ef3a4fda6d4c38470d1c911670f7e9c625dd6c31163a4eb619c6875ec5c,
  0x949dd63ac618c3548c3578c32bca975a44759723d87b54a0c3ad8663a070f43a843d4fd95909879ae2ccbf2fa15f2b1d542b4d45590a18aa62f5464eb0fd6bc9,
  0xfd2b4eb553c45fbed0ea91f648ac625d5a3d955a98913d4eb1ea75a5d86a30fa4ae4a81a26a392587843d165920c7517265a766243e1225d3751d3f465ea17f0,
  0xb41adf67884b97a4093afd46d862b8c63d46057e4baaa7e9e2cb0ae99906fb43856a8e57d4722c43a9a1c4ea56a398ac375abc1d6aa27662195ea758eb1d6818,
  0xbe87a5c750ea8b2c6958652fdea8c88351c4bbf437bc4d73ed7ab3069598c4922fd2320ca48b2c45beea697afcd743a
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
private theorem sub_6 : ClosedState 218 (0x2000000000000000002004000009000000000000000000000000000, 0x6000002084000000000000000000) :=
  (br 83
   (br 91
    (br 141
     (chk 6 5 3 3 4 13 (p512 [
  0xa8b1de9b83b21e45a6f43286ef3b9ae265ce7323a6b8ee35d5b3bca19dce6e310f031de3d4d71ae791ade22750535542b31536b905424877c8adc14d57a9cebb,
  0xef51d0f172778f939d5
     ]) (by decide +kernel))
     (br 113
      (chk 7 5 3 3 5 14 (p512 [
  0x641cfc748bf242ff355d664c2453d767583b93241aee7e54e62132bb176eb0f641c1463a2c4c5fa8a7f8d51e6428a8bf44e123049d425ea4245b1e4bf1cdfb2b,
  0x10f530a11e527546a6bb17616c1da3a7ba985dd4ceeeb0c175bbc778d73d8c659a740f221a348165c19a3a5f9edd63196
      ]) (by decide +kernel))
      (chk 9 4 2 2 6 20 (p512 [
  0x11aa20d52fd29703041c3ce62fbe4d7598d597aff11a5ab5cd125e5eb9c68bf4386424a626f55d8734845f1ce6b1fe3fdf23d6127387d2a5fabb0a139bad332b,
  0x3d4b0f6879426a99f0919ef517a50d3d94be4a1a96ff15a92a9a56466c947fd34e73718a81922899ce5f8bf16cd73dcfc43e125f9f235d0f3d8e75f75929474e,
  0x50bd61208c235ea74bfd0f06d384f59e8f1978c93c4e798d6d430ad749c262887385fa3fd3f515297ac4d16bb0b0a9b3f4bdfe102731728b0bf534e63b8f7574,
  0x686eb3fc35cc9789fe3fe5e324ffa2c4e7e284689525151d3051589afe8fcfdea10a6aa2473ab44869ea19d273cfd7b1d6689d2771cf1f1aa649d31311a319a2,
  0x74c53356cee31dec89a1e8e9cf530c6ff2a8e73fcad93d130d16295a7c8637fd4c89a4e649c2739d6384d13e4e9a99dcf247475a64829a23bb14d5608e11053a,
  0x641482c74ef40d47a583749c556c284a968b4888b4251f08b89d2c56d133d92284c9e1e3bc43d1342a3e7b1e23a4793c60b4b6bacc47d5b3fc6bab67f9cea615,
  0x5a7ca22355114751a78bbc15a79234b6215523e4d577c3dd655d1d324225068e8c564dec8e8d521d5a4145e50d5f87bae268b08b4193d6b9235b226a39de44eb,
  0xd4cac9d33735e1273488b50f93b97a793c55aeb10533d3d109a6a45651573a51aad2a290d542e4a64269b47145455f23fcf94681e4e92cc760a2b51d78d0c8e9,
  0x748552427929a9d779033c49fa070500e2d9e2f96b86bdd54d1af3151c16d5fa989d779ae73878bf3555521c2c9023e8531e4a135543609533bd0339d3a17274,
  0x6b9df8b0be9f8ee778c9474d73bcf7132a6818e6898f62f4812344091b4344d8a50d13
      ]) (by decide +kernel))
     )
    )
    (br 115
     (br 76
      (chk 8 3 2 2 6 19 (p512 [
  0x93f62a18a2f47742a1259a0c4257abb90beca89c27e9513f470acc9b9feeb628b29c27cd468a24275a1f516a87f1aaa2bf6133113fa295298a3a6287b75a071b,
  0x454b43cff4fd4344d1f628a2b44c522684d5e6eeb10e2ed474ddd6579fe899039e8bd3f50910941a8cb32b4849f2bb1752df439fa6e88bac1ddc27c966a1a295,
  0x2a3fc8ec1c5fabe421d33f0f9a1a3e7ecbe12bb1c28492ba294b4249127a74a134518b1543d675b1662f4c9789ff1328a20d1a5695e5151528b0940d7e1fcad2,
  0x385221d8f657a12b32a20bf95d44afa2a52256ff3861e9f843abce13a5e21f2e13fe
      ]) (by decide +kernel))
      (br 89
       (chk 6 3 2 2 4 12 (p512 [
  0x2cf314349f631863aa842c851395af4257513e4af4e912285aa7b1164488120e98a24a35eaec08b2ece274bc4f940d7a6ac7412e4eaf4cf5c8fd354cf84c3c91,
  0x1134e97
       ]) (by decide +kernel))
       (chk 9 4 3 2 5 20 (p512 [
  0xd5e169594a3452a4a2a23632cb4343a8e7e09766a0c4592e3998c8490997972419d6810315c28b244b9319068d1d641d7a106eb46a8c3acbd28cb2419ee8efb,
  0x1555565439614467b630894f50e4f6322a25fa1ca8a22509c33da285f2d4a1466424f56f97aec3fd214bede9e864bfe5207b5ea22eb3fd0619246b8529116475,
  0x7310ab1ab62b6bd335163ae06a39b8c52bc57bfc0cd0370aa2ad1555450e40a447f8672b2421c464c857a408ad2feeb40d0e832de23906959ec5e831a2d7e445,
  0xd0c5d8bd98a8745bb92bbf8cd27b151468a90e83a1345257217f8aaa575305ed953da9ab6bb1ecada8e5e15e7fb2491334cd8c6c50bd9e99a2f52b90a0c4ad7a,
  0x293f5f9135928c54eae86ad89fa134356d0f3ba0c7093c5498aeb16a569d654902155fa8497a7cc7c8492541a3f07439072b6a7bfc7fc75d2bb15b9ea863f454,
  0x28f11e4813fd728d7093108b789fa7fb14895e90908d325fa7591f84afcbd17e9f97a87cf47fa0e76c84425075f9fe5ca8e521525ea8b433fcbf424f90764fc6,
  0x59371ec5fa2e1223515195550e95ebc4a5bfcc951c4c5e90e12c6333c48c1d163dab71b17e4f5352425c8fa48d1509468a32fcc5142c92b47c9157e9aa3fc8b6,
  0x469c28a87084f3f4a612bf0879ea96c58f87ca0759354cf3343367e027bfaab3faca43431652bcc55e99a2d4b91035eafccdacd5e6eeb56cb7a8623b4b3d9374,
  0xdee7e43d7f24266896198ff94cfc879fe7709d0474e8cc815e9cc3b85557b459fa8c3994640b3c5145b9f9224fca35688387a1e863e478af50927a51a12b9155,
  0x3163b1ac1ec2fa7a8c489c2399ff2b5ec19e70d16ae2a4c52e68e166962fe31551a3aae791ade222a9a9a28d43df27f983385191e2c511d516b22f5f27f
       ]) (by decide +kernel))
      )
     )
     (br 127
      (br 67
       (chk 8 4 3 2 4 15 (p512 [
  0xa0b56497afb13d97aed4f9fbe42ee9e6797a43e26648bb102c97193f2ed634bdf6244c92deada9f9b153c3dfc609751233f7da9eadd8c648dabbcb8912ee0e8b,
  0x755249e8619f514bca117ae340beca9813cfd271ddf60e13be3d3f0774fd5b97a19c6eb05795240d4c77305c216a659c7454c59210a8acf4153535dcbc7da8d7,
  0xf48383c91a82b84f5a992117a70d3e7e3f592bb15a5a992545532850268a06cb1965d83f8c7535eb8c424678ef0a3e846912519f57a4a5270cfa8963a2954af2,
  0x1fb132
       ]) (by decide +kernel))
       (br 76
        (chk 8 4 3 2 6 19 (p512 [
  0x75d8a5c84fb456268182f41c7716ced326c90ee57658bb2bc7b50a8c08677658e651b3c3998a3d8e31c6575d8bb344cd33cbd418e933522334346427495d5aeb,
  0xd13408911547f25c2a90279176658bd2e8f33518a97c24c704baf4a917af941996cd318e320d133dbec31d554899b4bd926b835d3cb7a7e204aefb266a7b570,
  0xa174aec1e4c91dcf60d65535c1e726c943c35ea266a1f05319c6cb28662652988bb7ea7e31e2a2eccb514afd86421ece31dc6341c4cbfa569bc0c709aa1c72f2,
  0x15f15c831ec958bd1b4d11eb4b3c86b2856142450a3b31978e325e18e7d3cc3c7b1ac3595e8d1daa19082eb8d070f2639ee0a1e4571ec
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 17 (p512 [
  0x5883aecfb31c15131424fd0922c777d9eaa36a8a31d2519ae44aed1307945876a1b8c1b8e64492e518bb45bed7a3244199265c8465c4ce9192a3266a1c3d9e81,
  0x25760f2629273f52943d094e91348b2c898be7c942fb29a828c5a2a663ed1353c7b9faec829054eb8c46a0a7d9c64ea2d923ad3738c2354d5d9c72f14f1767e3,
  0xfb28d033984d506fb28cc60b9415065a946eb0299e4e92a916cb05ea0cad28dd6659ac95a9f031ea8988b3ca0a2e4ad35bed1acf1726294f0aa3c9af2b25f192,
  0xa848b65125d0628b0983a2c334b9418ee97a2495a75f648464aaa57a3aa34ae2606944a0c21a6a8b0793a51273275c6bd0893ac9744d0349cfd418ad51927116,
  0xaa36a83ee8b2f52d1d045b849d9794d3848b51c64f90e3284afa68ed3147d70c8422cc718e8654ca5928d14641c82a34a320e895da8609735a0a28cf28d18222,
  0xb2e5f61eca93e5d61d6ad43cc74587d28489a4257a8aa8a0aa927e3c95ef9079a9a0a41a2d7644c7daa275b84116bb2a98a6b242bfaab052a27a8f6579425a98,
  0x4916a312e628733f8cd1f506a124e7da96639ae891c67d8fb176a9334b9459132d4fb1f5461f6a344d1208956e565943c8350b5431caf18a57a450f15ead658c,
  0x384cb40ce3304971528b13a5
        ]) (by decide +kernel))
       )
      )
      (br 103
       (chk 9 4 2 2 5 18 (p512 [
  0xf67a97bec419825e99303046506694bdf6cd458349aa78af4a19530f475663ac8d53d131ea789f635a3ab34c8990eb384af3ca3446a2c97a4257a5cafc4d972b,
  0xd2eb46c4e9525ca363a26e70a12af58ccd1da60b2d9219a57bed0e204abbac75b2c8720f0387a2ca19c29b88d9e99a0d68d205f689846b44f51eb3d17aa9875a,
  0x3693a63a35062644b93a4d50e2f4c14ca0d2f398d5204b1d1d66fb10f3b8319dda310f036596359c6c7d8c646a064ddd63eceb18c50dd6a99f6811f68d40e8e1,
  0x284fd1d64c8eb40cee36ab50ecb16a4e8978da990ee4ba355a18c6aa868ca249d1924e9424ba8e810d21c6a68704e9c4e156982991214166e838a3d85355a90a,
  0x954d035eb44102839faa656ba5463c52747ca9a1c8fa6e810e260a64e6eb2cc75a0641c97c0cb33584313c9720e2cca91c72ea1a6489a0e326a681a34ee2745f,
  0x2bda240a3e8985ca34991e2929d25caf4819f8abac73744c50cfcc9d0cee4f51d81840d1a4090
       ]) (by decide +kernel))
       (br 67
        (br 118
         (chk 7 3 2 2 4 15 (p512 [
  0xc0995697664a4a2b4bb758a3839df1ecb0914bd963c50555d761e2bb878849e31343cef648bb3257a2f4c92e5468b1c222c99568cb325223d61e4190975a9f03,
  0xa61e3260e8d1ea2f6bf3bbac2f4c918e26758d712f3b8c71332507bda8cef1924682795c54a658d146bd3257658d472b4d7135b0bd5d677cfc758eb4c97264c6,
  0x2142b9f22f684c1cd731a64544ee192772
         ]) (by decide +kernel))
         (br 124
          (chk 8 3 2 2 5 17 (p512 [
  0x690a41a12bd4cbec2b57622afb17499a0ebb2aa7d976218ba835e8329154170a40bed92a319a5d8fd4cd5a6b884a62ad64b2c1ecc141a367d97646cbb64996b5,
  0x8822c832eccac913abda185fa2c7b1165db24459064ea1242af67e252ad24e84afc83324aa87895b618aa0a42a22bd13a49d592fd055ea6b5146854aeccd2141,
  0x5dcc57b1b17e7aa0e668bb648e33ac38dd670bc5075ea2c5497e4e8ad2755e454ad13a669065d99592385091522ca124d274851928b5e8bf2ec93a0a42916bda,
  0x98ab4a91822b515235055fbac789d65f8eb2ee0a1d65dc1439afd1221eeb4e88508575977291095d9df45176358e325c551abd1093bdc6c9176495511c6
          ]) (by decide +kernel))
          (br 130
           (chk 7 3 2 2 5 16 (p512 [
  0xeb2485488b51645d8812caf4e14484e8d7718bebd468908f6c9508648e25088d93a5f3521532fb0bb909ea748b8c4d07226bd78a0675878c4ce1324f540e1e8b,
  0x1bac4c9465c62648535878879147941bc428d8a5795221ec532c1775362a04a975a06e11c68791392b2489a1e81bd49299a5e90a7088335ca34d4854e8cd19a4,
  0xd746ca989d234afc084193238a347f49cfa998e3a
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 18 (p512 [
  0x5cbf28886608cc314bd7d8e3788431b5fa810af03648f117c7898b13113628fac90d1315093a6267daf5075d89aa9eadde4a92a646bad0317677a06c941e1e8b,
  0x3e2b9ea32cc5194288cce25ca352f40c3c55a103a3b2c50b35d62885358aeb41c515f98291708848c4a39cc84b8c28a8ccb077beca325c4c16555485f6518899,
  0x5e9de64b151a3ec7dddc2a97355384899c666b253a1e277b149d3347e93a66b252249cfd1773368a8310ad713a66b845e93a66b24325f677b1533110f11c4570,
  0xc92a6b28e154d3f5d9ae1e59224a81870a0cbb7588338c759ecbba98652d65ebd4485d9920ef75d15c62a3452d47daecc9a9a5e428852d5aebd0ca42bf417d07,
  0xc28d8a328fa29ad744d3b252363164a879c7357884caec7e9c271a1238de2bd1b62a2bd131359282e2259afb43cef5a8e128d3f28e83a4a50a0c7d996fd3be06,
  0x2a0cbb2240ea0e5197662aa45092992a0e2842fb14662749a7717a928a320c7d50a05f649436cd5de2f48117a408ee550aa44cf692bbdc61fa634c54543c4938,
  0x14d724466cfd469f697ab5471305135cc12eea616c532eca30a26098a3eea21d630a464b533bb2c2325451a8335d0f5e99643d8303196424a18987b8789a97c9,
  0x7635d552b42faa628aec7b9782715d628a1a28f2593d43d93a850c555545a89430946bec7ea7e849ea20cbb315d624ebb1ed2f7d85e954f554841bad3a17abb3,
  0xfd305093d4a90ee54d77a189d3354743c9fab4548c52689d40a45de286773148184bad0718a5697a3d8eb14428d4c5e9ae7b2e506518512257d495
           ]) (by decide +kernel))
          )
         )
        )
        (br 106
         (chk 8 5 3 2 5 16 (p512 [
  0xf3251f41c75b8e5659929414bf3361ea124a1faaaaed0f242c99e90911a5aaec50c3cc99a93d565114d63a3d4fd1fb9724a8a9db57958c93acc13b4fb4266313,
  0x8283829928911b2ec7f7195e7d8eb474b32ecc9518e33ec7dafca33ae0a2565dbad1b2ccfb212c9358bd3ed1d324c72bca33ad9a9915e11fa3bacfb418fb164b,
  0xf68d1f6758c91c254a147d1f681458f938ceb3ed1b050a90ae61204598bcbfa38eb8e9921dd76a31f671871964319c221a128366909474bb5191d43c3acf59f9,
  0x84a1e66bacbf3ec38d765e92e2fdf664a2c7a9da778aa8d9c638d2b14ced5f84ae7aeb358bf325
         ]) (by decide +kernel))
         (br 76
          (chk 8 4 3 2 5 17 (p512 [
  0x22ed6f384fe1451a182f51cc599963b9a9090a33ea563b97b132270f5f84d6568fa050317ebd1ddd656cbf46dde1eabb12b5fbaca3a3aa31ea710bf7aba552ed,
  0x6c144f4cd4293f1465fd1e0a4ad1b15f75a128320abba293d4c545979298a8c13ac8d2fca90cb9ea2a989f463952cd70be43d5761d8630ecc7658639827d1e5c,
  0x8d3855e384d71ae41cd54731df635cbb1f435e7e94a664747d2250aa5a6b552aae17591d0bba2ac28ebac8e9f4737485f2ed0f285ea514854d4e120670bacf56,
  0x20cd73c41f683234ca6b9139343d3ae11524e87d274c56497a2ed5efd055648c72a5c22bcbd8a8c762b34274fa548835f976176bf878bb50bd44e97a3251f4d4,
  0x3c4fb1de40cc11827d41976eb176af0fb3bd0ad73145e8e328435946d744caf7d8e377b24598c94acbf7d8bb75942
          ]) (by decide +kernel))
          (br 118
           (chk 7 3 2 2 4 16 (p512 [
  0x2788e2949ae25eb0a224ea573f4f44ea06778c927516a8d143268a948b995864a2e7aa170a34818bf22ca32ed7a648853263a3acc92cd5e7a8bf2e4bd32626a9,
  0x79154415030cea2928fd4743c6b9d65dabc49d5e7797270a1e95c1c5fbe52f10f4e91651976f109d2d52765a0635d4646e3277b242bd0
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 18 (p512 [
  0x6eb38d7ebd1155e93a7aa342c2713457a70c1512176879928d508bb4149d0af51d0687976bd20ac9176f520a64a6a7ab35522bc633348daa47f0c666b256af9,
  0xc2544e1939fa3ac5122ce268a757a17e32885454d63ed461f45f0e27ec5485a283892e0abd3d420a715ea7417daed14684f5453259a3ec87c765e070d54b2879,
  0x15375d7ce39fa8ed74bdf657d2756535112d72bd131ae519c638cd789bc5923146693afb0eb40cfba88bb45a1e226bb43d4263a35c30515e01e3fa5c8b3f4779,
  0x47d1b40c5fe7e13a06eb6b8154c509e7e49cee25d16eb4bc9e8a7c75559f88ea35167d898d72fc445768e9a2f15788b26ad744d9a0c1466bf3f41c31f0747083,
  0x4a344c66bbc46906398775361228ccd2fe6afb18303508bd25e5f91663becf128c7894628d3f4448b7dc4cbb0a37dc0c2f4c77da065dbf512c910622d1a3fa6a,
  0xa25e66bee0643ce35d87f204788c72fa34971f70351857a8ec18af1990915f3f51d02fb1e30f0aacfdf6719fb131f665a9f0315e7093a6695271a06ef4591531,
  0xbf44dd677c747d8b369d023eebe2aeeb13cad2f1f6d71e27eaec5f9165dc3dc2bd3463c9c646dde25e7199b3544c98b1c57a268488370a35f60be8793a62b2df,
  0xeb2e4b249cb91f67ed452524b1d1d74738d063ad762aa93bac5dbc4fb3f6262d4fb41c75c0c5cbf6562071d4acfd668ef1de9723674a4e81a35ae3ecfd3ad5f0,
  0x8e8af425ae1d6af425063d46b1e4bf95b14289d6314b931ea245a1e9d10687a7e31d3a3ec2f9aca37aaa47e85f2e8d60ef3d4a4eb5d90687a8477a0e1de4ba06,
  0xbb3ec5dbd4eb0f5
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
   )
   (br 80
    (br 100
     (chk 9 5 3 3 5 19 (p512 [
  0xb17e3599e877d945384c50ea3692f612ab817ec4c4595e4b822c6b32dc681aa6bf25c469f2af04f45906fb438659168710e49df689abc18ae165a06973d96eef,
  0xedf6e317648616828e762890bb4485da8b2a5965c5654a45491731718579768322462a2abf9964197631c7751a645797e6597651a3428cbf73a4e3fcee811ce7,
  0x49d5e5f997353d88318e14666a38fe15552a32fc5198e5fa2d0efb13d2fd27274cb61a125688332cbb988f92a4bf9c49f93a8499a8332c65a1c4b9768b7f8bf2,
  0xd0b33ef68191615ce71dccb831765fcac9399a84c547399e235761cf4554bfd02334628fabb30445abc57b2cbf15e5fa8d321c266abcbf28a9f8cb5f9830910b,
  0x28718a514a98ccf5fa1b47d0877fa62ad22e43a35f2cb054b85092bd466585695ea332dfe678573fc895d909045996af56c846b0c72ba8cbf468cd1ce8b1dc51,
  0x2afc8345c0c5793d4159e438bb3d84ea361d47d849fea2a043d8bb4f4ae4252e40d0e8b28a84c8445cc441ea7277688b4646d4242fc9761a16a330e199fe8190,
  0x93e53111695843aa43d90e8b1dd3192b0cbb28a92b2252cbf4be12515095da1656c97a432b4ddfe82b14578ff46ab421e4a9b884c945fc2d4623633531424fd9,
  0x15
     ]) (by decide +kernel))
     (br 76
      (br 119
       (chk 6 3 2 1 4 12 (p512 [
  0x3b0982664eb7c8a3146cd44ceb909bc41a1e579ec949fa1ee1f310b337832d4d458e783568ad418f62fe1ee1166518a332cfa989c2ed0b35690b385063ae1eb7,
  0x1131665f8b
       ]) (by decide +kernel))
       (br 135
        (chk 7 3 2 2 4 17 (p512 [
  0xb2ec9759c4c39ce15d982439864b8c32cd7e7b1f23f8c33852e5f8c3598b540cb33db2c388e123473b15760e670aecc721d5a314ad6597e38cc320cb32ee268b,
  0x1dc2a6469ce7ccad1f5d98618ebb30f22830c747d0741d6c5fd86e316e7e8836187118e7330e12b305958e40aece341843a05863b92
        ]) (by decide +kernel))
        (br 137
         (chk 7 3 2 2 4 14 (p512 [
  0x7cd5c22cc234e165a2cbb7688b3fc59d54c76aab47fa2a849d626ec3a96c39a8f53f5aa3fdce4c53d5b89f98b2d4544c5fa78cf4f51eb35708eb2cce12eddb2b,
  0xfa813787e98ac73f95e4145f3acb313c385fa62b1cff1da81418b33d87fbf4c515e659ff1745aec455ce7a8792bc8b39dfe20ccb2ce6a2b2a8d54c54f5311fe9,
  0x3dacd0b22ceb304e31d259ad42f96e234850
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 20 (p512 [
  0x72be65a871724233ce13fc7356cdc66a6e346b6e7578544c1a2bfd593d47acc4af1feac9ea33e122ed5f291ea5fa0659b849bbac15e55304799ea5e5fbe56f2b,
  0x7f5dc1c598c56199ae71075dbfd0b07761b8eb61c2b319a70b1ceb1d63aafc5a97ec39b85fb844bbac62b0c70b345dbfd96334719ff5b12e70b2c85ab63fd970,
  0x45aecb330e7a2ecb39099a3fc73344811fa68acc9715a849c2c7176c3304cd1ea849c26890238509485664b98a608b35a85dba58630d9b7f4182d5d25db0ccd0,
  0x1f675aed55708af3ad9e3847092eeb45ce33c55a54c8d15a57b84c37f8aaab531214c37c8bb0bb41ea6819068107b70accad176419d61c2ad5790e8b76b2c5d8,
  0x4d52b44195a5ba5c1cd5a30e0e7d599c46a982618ad30d0345833d667396ead30e362b4c314661a0c4195b1f758cf1a2b331c28d0659d1df7370eb419e231483,
  0xd0d681add66831551dcc74195a204c75d8832b47c88d315161173d28e2e63aee0e31cbfab63aa6a7c88b70aec5d946b515aaf7d85db0c3e47731e5282addc62d,
  0xb4ee6458e204b51dcc734461b0463ab445c0e0e2ec1e98e4fda23badcd5718708e668902bb0eeb5176c110e9097660b1df639cc31156a9da56b84709ea6a986f,
  0xc315b17063aedc25bc6c31d053457656c1c569771f0e15d95efb07b599f6718fd38463bece330c73c7c458f63fc1c1ed86ff5d9345daaa2
         ]) (by decide +kernel))
        )
       )
      )
      (br 70
       (br 119
        (chk 6 3 2 2 4 14 (p512 [
  0xf658c715a4fc9d48a2a6f5185f99439a0691458af2a4c7418f6e107b20ca36a9452b4af20ca37cadc2fd165bc3c45894a8acb70bb42bf216aa2e2fcc7709db13,
  0x3dabc3ae4e8ba8cc70a
        ]) (by decide +kernel))
        (br 137
         (chk 8 4 3 2 4 14 (p512 [
  0x13562e1965c97ee13558e2fcc531cfb73a2c32cbf5d856cb4545213a67e96d555233cad39da218b37384d13a4cb197710cb4890755459292ec7e9fe65d558ea3,
  0xece32a51741867bacfb2ecc33fcee1cf35354a9186719172e9dcbf95996172b73b440b54e73dabc9f90f4390f619aa2dec34166e38d291e257aec2526d5d97ee,
  0xfc63b2c1f59e5b9c649cc71298b98ecf27a1fe5a84b8493bb4b707747ea2969830541aec2a50e3690221e8727a83709aa2fdce1d63fd7687c144b652d55b9ec2,
  0x8343c95a164a505719d6b72
         ]) (by decide +kernel))
         (chk 9 4 3 2 5 17 (p512 [
  0x10c530cafad9070b297030fe63aee0e31463b54638f6358a6e72bdf615aeb5f87f3848730c7fa2a6199e8b1166297e4ec0c549023fd9e61c5c8c97e8ab1d96a3,
  0x1dfe0eb459066f3fc7b17e63a1c168ca54a0a56cf5f210e2b9763fccf8b9032fd053c60e8b3e4459725f98681a568176b2c758bb31430cb77a9d2569acc78f89,
  0xbf1ad0306b1fc9d48a1c5fa5ec7708a3cad0330c8731e16063d151570a6afd8b820d16af21c1ed76aab84c318670c3e0a484459ac1fc7b5d8a987c1467ba457a,
  0x6b6a397e914587fa0e97a42548ba57a2cb72fe562bc4853d57a0c459055bafc57c7dd612b7392b51d8682a2c8331e0624260a0aaf7dcdc758873a53a1532a5fa,
  0x4074f5a598e3a616878f857a1c6b1ce4398f217dae410c3d8fee15d9aa618eb5b877438bb3b5160868b46ceb40cbb87876b84d530cb795afc8d8ff51c20c5cd5,
  0xd9c73d071dfd5b90a5ed51d697be6562ec7498a5fd5b7ab0c61a5e0be8382abc94c263eb71162bcb72fa9e31c75adcbb2bcee10b22c7743b0cbb8385d9acaf3a,
  0x3ce71822b4bad53b64238d1f3ee5e18691061c1d76a39c68faaa42ceb3eefe8382abc1cc7b488e93a90b1055dc5cc7418c72ecad3887aa068356c6093ae91d65,
  0x9e39ced33e421dcfb38e5e20e8b07d9259e7c9da0c4fb70a0e0abb0c339ce152d767490e20cc31e27eb8c5da42fbadb1c41d06718c322d8a33d8242c50d277ab,
  0x244125077a9c68307741a2c1bd063b8e21c5
         ]) (by decide +kernel))
        )
       )
       (br 106
        (chk 9 4 3 2 5 18 (p512 [
  0x99c68dafe1e44ca346c89986719467d974850ea5f92e414929d55e608c542a367728e81bbd2230cbf15f0739c5797e187072e98a9107f1de0e2b9ce4bc3d167b,
  0xb756cfb598eb3eebe15ef53ae0b474183bb04e110c4b8863c9d43c964599024bafc39d533fd06af9586f20c5f39c7746c20c79599d62247720ddeb71869712b5,
  0x21958eb20a9a97f5118675be495ab6a5a372119e628f2278a92e5062c97e8b87a04598861e531778f52fd124b95e1fe81a16b72ee9738cef41ce715e2bd52408,
  0x16e1666f2deae1bcb78a9ce56cfb2dd9e61a0e8e384f9081cd6a22cb3496919819d74b1f676a0696afd1315e4288c96ef52cd9e564b9a695940ceb534593b6bf,
  0xc59add121f6752dcc74bb3c5f9722a98a51c60d55062e4c53f5224852b38e1e31e268b1c62794656d0342eae42c6b7f91622aaba8cab9d67aa6e9717e4b8de89,
  0x7a26eb4888dacc75b0c838781ad6685a065a4a971a0ca99529705b40d6675ae454abe56b71865b9462cc1fcaf4b4709e566518fb639d459add060851e4a33aac,
  0x972b46ce62aa7751d463e58e750bf2cd46578bf3f88dacc9e9d69756855cffa5d55471573fcefaa95b0b4190b38d1b103859868d90b3bc7320ce346cdf552b47,
  0x358c128c973ba450f2cc60889cad6683106c711220a89abd064892f3847745c48c14bf4b82bc
        ]) (by decide +kernel))
        (br 124
         (chk 8 3 2 2 4 13 (p512 [
  0x69177190f95d6c2edc64fcc11e65630566835b89396e6f4be6e2149ab85973d0e21ec60883a2a52b721c81428c325270d1c619d70f4e92549d0b17687add6b05,
  0x1ebf3b92f25eb34dcbf2ee4eb718e31c4f1ed0717e913d483aed8618663a14b51eabb1669d5b8ef56a8c252f51ea59906850e745c5995a1e48a75862b4f521e5,
  0xea9bcac9143c3accb569ea4e98e1ec8131c6597e9114b7a9968317f0f61a1c778a93450e384872ee5e1ed2530c3fcdd7e1d671a1cb32ec7090e5dcbc5696a3ea,
  0xb89ea5d274fd0
         ]) (by decide +kernel))
         (br 118
          (chk 9 5 2 2 4 19 (p512 [
  0x710657c4d86bb0b3388b7a32938e9484ee4b9467116aa99485ca450f438a322451a742ed66518b33b92e45897759c45ca0e2e606a91d25ca1c41d764b9fd9ee7,
  0x42b321694a2621697a39132cd032fc8c9c2cb27e35ab6779b9093c60ec3958b33ac8990e7a8b390b0c61afe1e810ae3b90a9781f50645d4d2f4084088b3b95f0,
  0x43906959dc9e94622e323c53346d53071072fca9aaa8e87c9d867b24e439d222d9e4dd276588ab0cbf3ac78aa6859d261b2c4fd4b619c2c18f683a38a995341a,
  0x1df4751844d2e3b87728d47679d5672f1964fd0315241d7265a441dc8b74996832e265d3fa3a0f2b61c2c5f8ada2cb351c5997e4392e5de260bf43ddd4794aa4,
  0xe83886770474592e25c9d2fc4322d355488322cee6f95b0c658599c428aa428a0a9143c278ee45a1d87650d68d88c946561dee133d9610a43b0ccf458cb2b4cf,
  0xc485665195c84a2a7fa0e75996458771b4a93a439acc2e55245967634889720c41c84a30839097e519bc8da1c41a2e8e2cca946c43a2e1e043425d25f8e69712,
  0x829d2b328c971f
          ]) (by decide +kernel))
          (br 130
           (chk 7 4 2 2 5 12 (p512 [
  0x293d6287f13f3da177f5aa5f135dadc3a90e4b854bacf50c5a89825d18e599d4a8c0d8630cc72ec4e8f751708b340c8198e59b0d6e286c317eb7908c32de5f0f,
  0x715e5f8e33fce91e2839fe599d36361a443ae167aa5e25e771b4839ec8b1bcc761aec289c23a5297a95b418f112270906b33ac75a5ee3a38770fe92ab71f1224,
  0x42c74966274eac31ea7fb8454906cc8eb3a4b30b3b0a432f678f74
           ]) (by decide +kernel))
           (br 154
            (chk 8 3 2 1 4 16 (p512 [
  0xce9409c25c97f2b25657907552270f61845b3df615acf244c35182272b4ea048184e96a78cac834091370b0d662d48f96ac35d8bf1064bd6689a3e5fb0cf6e7,
  0x26e3196a7ccd1f8787710289c9cc75d8e938c95a4e5da0616c31022b4b9709861c30f2d5e2818ad0ee59a072b0834090e8b186bb7a840a5f3721cc77db3c5f84,
  0x116408ad3fd31424f1978f6cb1726395303054ec691bba5eb8bec3f5c23a4335fa62b852217e25ce92bccd2fd03172b73709d3ab1e56153132fc40a
            ]) (by decide +kernel))
            (chk 9 5 3 3 4 17 (p512 [
  0xd2a4cb1d6789fac31967a90a66d548f8bf8388fa7ac32fd6f2b0ee548cd214c54acf5618c55ba0c939271dd093d56ebb0cd429ea52ccb97a5a30ccb99c3cf6e1,
  0xd5762cd133d4a92e4bb0fe899d42a4de6681d5069d335662cd7e20431e26835d873cbcbf25e9d3355ec31665d92d4fdea1e60620dfe758f53fceb57ade56314c,
  0x578cd54b0cb31861ccc3759478dadd2246c8b16e5c97e77bac45b2c44ccb61cbc22ceb4399a97c0e1e1e2c513d8fa1275adcad1f67f96ecf0b32a4ea7f91361b,
  0xca94396eff568fd39ceb3d41fa75214c34e8c37a99a83196116759facb33ccd438eb5b92f334777fab6aa12f5197e7740c3ad7e57a2c5faa454b1c7ea0e3c49d,
  0x9861df454e8cb3edfa598c37a91533c839d6c30b92a50f0b19a3a986e72dd06226b308b5f8af32c9e314bf32eae06b5f92e8b1ccca8711b5f9d6b70839dccf40,
  0xb1131e4d195bfd6e42d212dccb44c8c996668f55c893bd4cd5988cbd55342cfb5a96e836791752c7f99f3329ee7878a322caf16a62adc89b3d768115e5f8bf5b,
  0x4c519634ddd25fc64ee20ee75989d6389728c8712e51947d6aa6a931cb381b0c25c5f97259958eb41845c548acae2e4ad2728dfe4ae1639c7b5550b2163f62f2,
  0x3fd0b28e4198a7fa8c7ea4e7fb8c859fe51aecb345c5197e44d217f9d625ca31ec87215ea17e74bf4eb3d45195e96ab6ff2aa3e8a37f9
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
    )
    (br 81
     (br 100
      (chk 9 4 3 2 5 16 (p512 [
  0x642e0644e6e44c334dc18d3789bc503628bf12f73a6e62c4c9babc31cea46bfc1455a877d9574dcfb0af3ba6e54986ff26e43c4c7e9f2469da2bcad8ac5d968b,
  0x225e8ad4e94546be4ada8ea698e4195e7b848a3a1d2f39c73d3d37818bb51c5495e89b5c449f2ad2fc4492294a224a5c32528673cde7efb28650c89618ed10e2,
  0xfd5146b8d72fec6c39e58e53d5f2bca695e7ca6f7b31c3c95f1515f4512735ec657cce6a0ecbf63c2fcf193e343e6f7350bf99a227eb1d3a39cc70c673944871,
  0x3b5761c45a8be4b9dca9658c51524697aed39c84bf4659aef11968756c4c3b90217a569e4af438839e4d52bcba8ea57c8473a7aa694d4f4b37bb085e8e2ad2fc,
  0x44e96a812a64a0319c5352b8fead20456a5ca92447fa1643a35f2cb23e7f8fd2a58a5bd7e444ed39d0517e54b16163c49ea242456e7ea0a54b16b621ca92fc77,
  0x36b86b1af0318b0b4ec949283b98f072fc7093b2585ab5371fe418834c92e17d22252ad25e61b065d97d0e2d49d09925dda4e9227540845c997f9e32d548fd3c,
  0x10b0bd2a5fb5b212424e241a2242d5e78c7c45cc5adb5c4897642e061f30b2ecb22458a51cb741d430be938e6bbbfafc618bb83a168187ea9a99a457e3150
      ]) (by decide +kernel))
      (br 93
       (br 159
        (chk 7 3 2 2 5 15 (p512 [
  0x4d551d5cd0c7a9057484cbd62e73acc17eeb4ce0a738d72fdf32524abf84196692972e71f327a2873d745c95509535358c8e74965e2e4929728710e83a39aefb,
  0xc2ed5fc4c384ed2fce9899af4f06ba6529465ea73a16464c53d61220df31f22e6b906738f55f8f530ce78fae420a84d152f3b4bf899195163e20ce72fc619028,
  0x1f24ca0ceb6bdfc6b8d73467aaa8c5344ed1a2f546840bfd0b3d56a3d445e
        ]) (by decide +kernel))
        (br 91
         (chk 6 4 2 2 6 10 (p512 [
  0x20d252a635c5c7ad6ca1a9e6ba4e3c4c7968e93ac638eef13c8fd1ae6891a432ae7fcb47f9e62e84c4c628c3474d74cea22df59514f59691939e131f
         ]) (by decide +kernel))
         (br 146
          (chk 7 4 3 2 4 14 (p512 [
  0xc83a0a4ccfd28e43a8b0c454f259af4598b3838cb9af4741df65fc246399e618386de5cd5cd739c829f6c743cb42259e48889bc4e7438b341cc55e8c52e58717,
  0x157416a23c9dc89086ad18e8ab545a854d4cb3a8b3
          ]) (by decide +kernel))
          (br 132
           (chk 7 3 2 2 4 17 (p512 [
  0xe629f6242a5a0d135e97e619132f47931533311063897238553234709325ed450e24ee754c2b5da7aa362e2b4bd7c87761d0c5edf66ba3e659fe30d7235e272f,
  0x1ae89a34bf0611e55a4c9ae5f9a2628b3264d1388c35c87d9fae148431be59396d1c709f3452fe5fd4dad859ab4599d2bd1fec5344b9a791939e2f3519
           ]) (by decide +kernel))
           (br 150
            (chk 8 3 2 2 5 15 (p512 [
  0xb2ab4f25e4bf0e2f6af4363c4c1ea77ab8e9638c751df63e45ea2a93d4c99b562e838b3739574547b6b8a92a63bb15875b0ea61a3e6388a9f6e139cb52050eb9,
  0x3ecb0d135d06659c62e8d161709aa678be384e2890bf546a652d43598636861d57a7f9ab532ceae15353264d12cdae296a9d85311feb7aaf518b83fedeab9d34,
  0xa27d97e41bac3858aff30c8ba0ef51865ab5ca19f6344e935c689d26bdfd063159632d6a20e7daf4e156a1c6b8e135d8e7a8ff454c7658d72a77f32ce235c83a,
  0xc51
            ]) (by decide +kernel))
            (chk 9 4 3 2 4 17 (p512 [
  0x39f68f9ae2445abfd9632c8930cd124ed7add44aa1f43e98ecb2b4893c95b32c63aa64d62e1ad1f35cb6889e4e23c4fd5551d1179398e7e9548b902639e6268d,
  0x3ebd1f68fb56661aab333cd108741ab6810e159a3ebd45c5e8b92f5022f5f26b8f18bdd62a791967f896ad9864394507d3198ecb56c2fcd135d07171d62b4d18,
  0x5b7c90751ca3cf4adcbc738c55ecc439c329d25e93329a18ff9e8fb3fc7dab6bd98d4642414f51eb314bd350bd2b467d750e4cc85e218a4cb8468902cf0d17da,
  0x8de2e56a3f63e3557e51cbd56d4f594d57dccea2550772cc817087a9da7fad499678ed2b5ce38485dfc42df676c4d7a1eac544cb9475aa2c6c89c2831a26ba0f,
  0xb178a88bb2c892e45c99652e0e21ccb2e68632cb97da9f2717e5c8cb8caaa51cb97dbf44164e7f9fa7dc4c54d7a679053ece74c98a838e73ed077ed6c839aea7,
  0xf19ecb999fa45c7aa657e2b54b2e42e567277386adf494cd4f9119488cb311fac4a9b4710e4c9aa31ccc709cf457d97347cfb758e7197532cca6a8e7fa9efb0c,
  0xb18643ae4659ae9a9728123e6b89965972711866aa248fa4ea794fb9927abc4c31e0e8998f1cf578baa75b10e8c99e3d483be49e90e9ae056a378b516ad722f1,
  0x41c70b5d1f1171f532c
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
       (br 125
        (chk 9 5 3 3 6 16 (p512 [
  0x52fcb92b45f8bf2e4adba8599bd4f4dcc741a0e1bcbf24e5fcfcc76a8a8acc752d4bf4c8bf468bc4b98e5fc2c5f9727f73d1c122ef1dd0e5495e1ed722e57ed7,
  0x169124e4bab5aa1aa7c9bc5d04392ebd5699632d7ee118a5f9aa2b57aeb1371c55a6897f094687d2cc2698a759668317e2cd22e117e59b541cd665fc253231cb,
  0x99be4599225687caea829bc5e25d2799cbc5c863afc971c522418b9344ad43c2d7a0c7429ec6f22c9714f17ceb3d8812e4de8317e5c9022fcf622cc72a4c52f6,
  0x2fcadb0eb939c73a4e5cd55223e4eb2168b10675a5c5f8de4b92725d22a8a355a2ccf52b456ae4aaac6ff17259b9e6ed509e12e20cde4386f568ad5445b1ec5e,
  0xa6b0bf5552231c7521d5a31e86245652fcad9fc2d7a17a8306525cd68598ead2d4a1afd1a56c2bacd0b2a47f15e408575997e344cd2fec6914cb9c5c9273fd11,
  0x59bc8712f0b568ef42cf9172638d12e4ff48d54384f94bcde8590ead08d3e4df3799af42b5554bc9395f7b26e1fb1c5c907409fe25d061bcbf2bc83a149125d5,
  0x715e54973070af2ccc548a643fd5a116ad6289141d7e8d0ff358d156df28590e49d372e4ef2cc68a1623327979f259a46aa3e48d4bc3f13c70897bfc0b906f93,
  0x32d5e549732
        ]) (by decide +kernel))
        (br 107
         (chk 8 3 2 2 5 13 (p512 [
  0xc5c54a3596c3226264b5414f94397b49d3325a5c9814a515132e95aa0b171e282c4d86152c31ec70a0a76c4d1a13a96a2a599acef1de98882a22f19ec4d6f5b,
  0xf9135f88731cbf4e8eb54857952cb2fcc5709133bce13fc44d7e62bad6e990b53c4d6424f132e8fd86261e31340e4a40c49d2fcba66773e42aa127893a810ee4,
  0x31cbf0a97fb2c899533fc4692ead65a1c6297e3a51740e0a44dfe7c83e67f7352d5710e3dd1c62972549fc9fe0dd6b711a97a3a7
         ]) (by decide +kernel))
         (br 86
          (chk 9 6 3 3 5 17 (p512 [
  0xe8f1488c57fb8427f874b945738bd386ae33d8f1d89a347a8eb3e4ff3bc898e73fdd6ada16911f2759fe8b5e8833bc5f9df0b106a39df030ae738efaac4d1ad5,
  0xde8b8591d1967923e9b9df3f0d67f9968b043bad4b41c260622ef1554e9485091a24895e7a9de7f9ce456133519eed1de93a2a8499e7a9ce76ca422e43b15555,
  0xde3459e8a826e637f99e68b2cbd021a8641af4cb43bbce7106bf0f95e9ce2f4e79b9de769971f758514e14a57a37bbc25dde3be3f3f27ed110e7fb1c4a57f839,
  0x48b3bbac3fcd641e16345d6972a2848e13ad1f4b9162148b789fd7a3ac7738445c1d0ee70976586f18c3c9d47f0d67797eeb2624b9ff0b5ebe422d8f2a5177f9,
  0x4eb6782147120e751fd7a25d228733dc22f5170b17a7089ba0ebd33ceb4b96aff216749d622c91122459fe4d613131ff030773ac2c1d516489061d55e678631a,
  0x19666a4425c8765b3c45c87458652fdd645c6f33d5b2fcd2bd0d64590e759033ac7aa069767d945e8b55560689cbc3acbd67c74484914b945245e23f
          ]) (by decide +kernel))
          (br 142
           (chk 9 5 2 2 5 19 (p512 [
  0x14c867bd4ed275d21e28992ec318d2230ced1da9108b61ba44eb851a55d430e133d3246d4d033be1613ab5244830909c56a89a642ba0e8d7f84ca26e13fd8ecb,
  0x8b513be7ea59da7a9d2688e913da59d667bd459bb453d5fc398eef909ab08fb9e7a55e634b3ad0b78c4c5a95209e13ceb99619022d4618f55a9c43a92eabc4cd,
  0x3ade27ca24415d6999e29d5ac943d96e242b74de8e4858a6a94741cc71336369e8fa4a98adc5667e98d0e162bc09d2c922b775afcb93c475c0d163c566ef1de1,
  0x30e067fa0e3b4e91e31f14d071da83cc478d0e1642485afcf145ae45e82d248af4b7849dabf415d683a1641c75a165bafd058190b9989d3ade22e4c52cc83a0a,
  0x95d9fa128fcdc2f6e685a0e50d0b2170719a5a96e839c6fe39ccf9bb44708834266e388c33563e7f86aa3e61bad4b7ab1478909838be40e96b31665f8739eb4f,
  0x84b9c9749c9fa3f0b1d70324ea193349d0341e177f24293
           ]) (by decide +kernel))
           (br 72
            (chk 9 4 2 2 4 20 (p512 [
  0x98590b56cc30f53f652a8a231f1373bcfd41d1d8a2dcef1ecf511f51cbfa8a629723e5fb02b18bfa3b9c45dce1ad2f115c88b3ac22d735517ec31ce5f9ed12d5,
  0xc4819e2eb8f849dfabf89875adce141ca1d1d6316325c9a81b1412e57d556e76ae5de40c9d17e54b84619e27f9f2769529965c2c1874b358f651c7d116cd2269,
  0xbf52c4dd4375a96838bc3d9d71f0c68ba3b9c2697292a06828a398f252e68639c789fec53a4bf0fd5f98b252b6a390a61ae60e554619dc566ab3f28e35c0ca2b,
  0x3e4ed65a34818bf44dd6459033af06334e934461ae50744c4657e89bac4657e68a2cd62cd13346b62dead9674b4fd155ed133ae3e11fadacc8fa6eeb1668bb18,
  0x8b7458b7264d1758928b23b6184cb34f53b596f923e779327c8c72c8eb1d65522d521866b20d3a20abd3e5a210677bad0313747dd6add8d8a1bc8710254b0cff,
  0xf82889a0e18d6677af5db531fa898a3bf62e3a4eb888a38caaac252e3aced3a60a15e45a8f0744de2c312e21d96554bf81a0a32e2632dff2f16e1ed471df55a5,
  0xac8b2529f9fe7b4ceaab7092ae4711a57a65bb4459d65fd130b332de25fd1c17d6c65ccdc21df691d665bc4759976303d214f64bd5622555fe2667b21c75af4f,
  0x3c4ff0811a5dea7a6eada0a3
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 18 (p512 [
  0xbd0e3bce615d16a7c0c5fa3e2fea641cb72fdde32d1f8197247cc5344b99f8572dd170b1372133f5f9728185f93d0385ab6598b3344cd26eeb166af45b9d0747,
  0x3315658a5a2c709da385f2cb17e6899e438cb2a4e92e4d14de2e33d163d8bf9fbac67866995963dc1c65966458cb438eb3b4d53d96eef23e5c996679de32cb93,
  0x76285f9972fe166aa065abbc39d7a22d8681c1d721ecaf2d42be96ad92eed296e90de3dbe449e9653d16e7598653a474b0c22d5e619d259b3c5c93ae119e709,
  0x1d7373fdaa3fc5e8ff3ba070b08caf5fa84d6dce25cc716e88c7ccb43ae452d1f20a669da897588d22c4593a7d298ef42e863ad0b1aa1e53f85a06ef20630e17,
  0x91311f7e9db5b73acc859ce1f30739d5e7a88b42e06848e749d3775b444c89911ab5678af336162d5fe2a6469f2b5384c743b2c638de7f885a06fd3d4ff5b957,
  0xe7b252708eb1024590a4ec2d7a6a881a12eb24e89c2d324243bc2cf6e728a819273e8e642d039088b889c2b71de8996e0fc83a0a709bc77adcf9a586abd53dad,
  0x7749dd660d16264d5859bc3ba0e9398
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 89
      (br 91
       (chk 9 5 3 3 4 15 (p512 [
  0x451643d1f22e96f982a64212bf7c9c23e5e22e4ef1e46b95a48bc452cc73c52287be53a20a5f9947795a8b26e78a455243c2b5e3371c4618e29b82377a2d331b,
  0x8c5f2b69bd3c7098625df27a9ae560a3c5d0f4193a9bb0c849222146f207213a506731e230d093599e7106b39bbc65d86474ad7092313458d743c45c7474cbc2,
  0xbd170fad8c14252224484b54979ce8faf4a7987291170315b61a26f50e741a6ef995a5c16c73569ae1823ad6c7795d1f1136b9de25c7735eaa3c4838e9ae963,
  0xce93c4fe35c4d161223a9067b1ac5546b61a268b82aa4879ce8987f10f7a9f34317287d3cbdc7c56a3e87bbe9616c8b54c35dfc22dea78d1c39d06384e756d54,
  0x48e8aea2be41ecaf03738d72442b1ae4891343cd78fd2c619ac8b2b5e29d0ad47c568aa7acae7e2fcf122e3ba563d87773d2c3dc0d3a214879e248a0673b0c2f,
  0x3f8c63b87317cd79596c3f8ae8b22e7787651c8990a379d4ad4588bd6d0322c44e96a39172d82889d2c8b2fd2b26279878ad0f245a4
       ]) (by decide +kernel))
       (br 115
        (chk 8 3 2 2 5 16 (p512 [
  0xdb15724bcb91f65ec5b95bf4edad889d2c97bec30d72bfd1cae1d35b00683dc4adcac899735512b318ea914746898a56d229935895cf55b1e3131fa7ccbe3e97,
  0xa262a649685e84a8e20d0f378914b4eebd3d8e12e4c30de3bd2e061bd351063daff1f39870b3c48ba43b9ac30e32bf1e3134583ccbcbf26e93917137da747d87,
  0x5522c7e8ed89a5eaf61851576bf16d1356cfb2123c9dc358f25fa267b22c76916af4ca447e8e92fec61c248af4ee1fb2b264489327730cd61e3131d52f18e5a9,
  0x898c52b4c344d4b2ec8b8e8fb242ad9d23daec6a8ee20c7d30dfa850979ccc37ea2e121ab5b3b4458e6769d47089289ab55e990810d67b0f135a0d5e5f8e618a,
  0xcf15c6a986949c3212fce944c1e4c55d9215492d3ec6b1e4ee354a93d8ad03597e6f31d06494587ea14c52527c9d490c3d862b470916fb43ced
        ]) (by decide +kernel))
        (br 103
         (chk 7 3 2 1 4 13 (p512 [
  0x6204bd20a3a505418573a4de7520a8d9e31d20a97c3d169d0fa3f527385068e8bb49c78b0c97a430918f138788315e712a56a4dc70c848898e5dc4ca3cbdf699,
  0x42bc42be0efb22e8396a379834f41bc3d9615c694153d7d90f41c4097a6bea651e5efbbd85e902830f2829dcc3818832b4e61dc3c96a7d9d474ab63
         ]) (by decide +kernel))
         (br 139
          (chk 8 4 3 2 5 16 (p512 [
  0x52b62bb072b186d72ee263b4f51fa7aa1248b0c63748772ec31d1d3f02f6c3274b5f2768c374cf4619ab4d0e961889b0c636ba1e5dcd4769f23e4de61d160a99,
  0x1d5ec3256631063b8f138470a5cde1de6b3067c9da9bcac77c6c49cd731aed7e0d5584d13bd074b4ad1b186384de971aa5e9dab51aa769870f9e8bf17eed2f4d,
  0x4b95845cad3fb19293f61e3e4fd21e9fa5c3f4f195a8e87a2c40ba552287252d49719a48a04751af3491395bd46b92e52e26f12c687bf53a47cbf23f2b27e78d,
  0x95a5cbb109bb8372bc6b95a360eaf91a5161d289cac74a962f9dead19b0f4baf48497e9f88b17a7a9f3
          ]) (by decide +kernel))
          (br 76
           (chk 9 4 3 2 5 19 (p512 [
  0x3b5ce12bd134bc43d133d95e385ae226e135d8e6f5d878a752131449e968f9c6c3242d524e62af461ba63a0fb273141f6c238b842dbb47890a819d262b0d2305,
  0xf26b51c1d4f94eb8434493c4eb6c1a3e8195b71cd5ae4bca39ecc31ae61c6c419ae7dc8444eb67d883a3c9eaa3b4d72f5271ea7b1c6c31da619ae7d23f138789,
  0xd73843f4d68fb0e223bcbf15ccb2ec3bdae7b768a9384485c261bd4ef8e8ed2d42ecef3ecf72730c879f661b1c7d987376ac4c708f62bced25f833a47b3a8619,
  0xaf6122425a9aa5fc6c4b96a5fc1c275c25dbed5e6f1074dd7e5553f3f65e788709352956cf14fce3908a917b1d40dd2c30974e87b5d9ae3c65625c5fcbcbb568,
  0x5276b81f2c7a3b06ef47d1b4dc771764e8f263bc40792bd1d163d97641bec22eae8aa5dc222d03117371217097efb24276c3c70a2a4bcd674a5c6b8d74189a3e,
  0xe0ee13afd5b7a98e398b557b54778834adf64e89d78b847497e2fcd7778912bd52708a94d5e2ed0f64b9212b4752ec6bad86b4182f8e6ef4d49776878a428dbb,
  0x912bc5f8bf2bdde4bdfaf917
           ]) (by decide +kernel))
           (chk 9 5 2 2 5 18 (p512 [
  0xf2412bd075eb5c1c68b35c5b618f93c4ef5e90344ce965c74609d223e3faf4c39583bc5f5b38d164ad1565c3c3847f0e66b8ec5f47e6e778ef3851d89ab4de97,
  0xe878aecb4ac95d6d1f8991d1fd5b30f1f08fb05092d8ea45c0c35d824ea568fa8e45c3e9607c86d7afb52c83b2c618f2359d289cac414f189a0e7186b4ac779,
  0xf50df0751c8da067ccdc3595b4ddf327093bc5af135ab0c8c9f63d85dc1d3782b5451ccb45a5632e3e21260ac6cb22e1e4adc63a51f1d23f9058fb2c8b81ab63,
  0xe7f5fa1e4185fa0b0794be42fe0e8798efd0d72449b92283e053f82893a7ed74dc8b89bc53a3c4788d6a3a3f371e289c9c4586f7192b8f9193c491a3c1d5e3c4,
  0x941a1ef110946dae579c25c9e2ed37a74ad0f1314aa3a4bf8d8fe106489053b9c7070fa4299a62cdd16425194151b1523fc3c2fc836b8bf83bd4e31276b8ea26,
  0xe779063c4948f1aca5aaf8383f4ed8fa0cfb3b89ab5d195a85a9fc3f8ee851ae87a3b354264e204fb3047db84fd10f93a6e297274acef6b9278495e7e9c2f90f,
  0x13d414fb0ee3ebc4bf21
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
      (br 87
       (br 78
        (chk 9 4 3 2 6 19 (p512 [
  0xa2b66f4ad0b20ec341841b0d2e122bd124b70eb41d1cad438859f621cef7b18c6196f2b1fa78986959f725216ef3987330c61d6c61c4c5ebbd322568321d96e3,
  0xdc4c1ed45a5a161ed2543a7a11f3d87b9e9e42050e75335c21ec4d4f68f90e634c8871f2889ec438833e4752e4f2e10864baddd615c438f7357d8e6ef0892457,
  0xf110278a97934948599f2b24ec9a459639c7b32c7a9e32b7585fa0a7a98a65bacc38e867a167f992cb5688faf4b742c85b2dae4fd930fa49e1621ccf469cf7b7,
  0x32daeeb0bd4448da89f20aabd33c324d7998564f17a84cad9a35d2d82867cd50919e4de6a84d4d96244d726667a6e65cf4bf7597b1dc6f4ace6fb2229597e3f4,
  0xe870a9b2d2b1aeae5b9dca98ee31a5e8625d335642fd45419969ac148dcf66e0f6bd2644b8eebf06b789f33d15a628c333e4a65a1e3e25a8da122e56e769ec99,
  0x334e43a0a9799a812a2a97f8874bda2cb08d9f9862ab5345c5fa0b2d266b9b277f658830a960df2bf33e564ac22f8395a0a5fd44b7106f99e884afc54ca9c957,
  0xbafcaca121ddda2572d0f34b78861a050e0f64199e709dca94ae1614354dda7a9de3630c3c99e753344397e888591f502ed8b93d2fc5faa4817e8829daa5d459,
  0x66cac409228ea57071fb1f09e95a96444e73f4ed9292b9
        ]) (by decide +kernel))
        (br 113
         (chk 8 3 2 2 5 18 (p512 [
  0x1add0e9720e439ae3b91225c871dd6e6a9860ee871bc1dce6b7176c31ea7fb56b616a4b95a6b2ec4ba2c2fcad9ea5e9aa1e262c2789d49165856922bd355de99,
  0x867ca1c2358643c1d16a928e20511668754a6424a6264846b47461afc45ab5aa1d66b2223be9a2a4d194c844acd675c4d6e2a4b71067ddfc5bc4ccb8288b1de3,
  0x6295a830eb5eafd0e1128318c5dadc5fa0ac38f9aa30d2b2dc7f96e6be442f4ad438ba61d6cef01865f2268abd4a6c230e3e9ac4c3bb2c4398cd54684695ca39,
  0x3e529858628b4810715e982c318ab7889434bceb7fa1c38a4a6b97e2b27134b2544d12106b735c92c6cbfa9e8fccd1362c1441d86319025b86196e6918d06224,
  0x3f52f25e89bfd1142c4691316d0b41adc1dcf220d5a15d7ed523a1dd075e98220c8d44e52c31824488d5b97e61919
         ]) (by decide +kernel))
         (br 76
          (chk 9 3 2 2 5 19 (p512 [
  0xc23f135e81bd0b359dc216ed3e9d67b658bd3b57616f5b45ce6d7064a1c9719a3c9ed962b4fb42ceb4587b1dc334d73519a3dc7ca1996eb3185e9aaeb898e6ef,
  0x24d10d63daec5f996912127688b9cf6f2af0b4586b5dab5d71315383abe938cb2ecc920eadad8459dce79b90749d7e2b438aece61ce9ba2c9387b738ccbb89be,
  0xed12e318de43bc5962fd512dd762ec25e93bb4ff3d4ee54b2cd139cf62de859943d4714699acb176d1458f12fcc344845bb4c90def10bf43aed5a2fcc8c74712,
  0x97e8bcad9639cdc18c3895a2f10552d1a2fe651c5c267d5c55ceeff28f1717e5a8f32b65851d86319cebf4ac65a57219b9094ad7f4de3eeb0cf10921d2164a3a,
  0x1f23b8fa3d65278b0ca995313c769c28b8388b1dd278da563e63e1ac7d116791db2930cd18bafc8d8d6958e149c67c6d1f1da7a8f5949a3170a945bfc3fcf154,
  0x7071c267a0e8587122e3ebe4d1438c91da7d3d88d0ff41dc276a2ead45884a4eff1a31b28690a0b0b1075ccf631d4c28683bfc868b159949a221c5c31caceecb,
  0x346b
          ]) (by decide +kernel))
          (br 72
           (chk 9 5 3 3 7 19 (p512 [
  0x7658fd3c48f9e285b2cbf61c4c2ede27a9d623b3f49e262f47d194f93546abd57e2167d2dc5b8eb5eaedae17af13e5a221c1bceb22cf643a0422d7a64bfdf705,
  0xbfa2c45fa1f5173b4c9789517f89ea4af14d5295442057a6a88b20cbb46c244de5278a7b15759513c43d9ae43b246f2a645b9c4399273c44ff7d87b3fc8f9da8,
  0x78c1c60bb50ec31cead8c695a3e7f85fa1cc926eff47d9615c87192cb0ee458c92f50e0f68b738cdf61f68b32d3f85876b2d1f2fd872f15a629ae5f992544d50,
  0x14ce71f23c481708bd46d64bb95b459de7c9523bc1f5ecf41ed8a5e912c943bec3c4c9628eb3e4e711632dfc5e9ab251aa62cdccb5f84b8f6fd39cf918af11f2,
  0xc51d3d64b2e0e2b4205c293b241955a419025e96eeb778cb3ac7097a3bdd66596e8385a1c3d8bd928ae5c8659ec8b298bb1945754c2b9ec358f62bbfe7a3ac7b,
  0x50f67f9f25faed923c4ff1de3da665dbad6f3d1773b9f2a5902ac9175651b648ad22efd24a5c99709196f55f862972832fc6b1f2cb1e23c5f25ebae3e204c939,
  0x2dd6ef0ef3e4f52e457354f61967597ae1354de17241bf41068d84badcebf0f15e97e17e8d6a8789fe168f12e62a3c4ff3597ebd0ef2ed1ad5758ff3c5963c46,
  0x20cff1e246b5d1f07b99a870708351cd7959258fa86eb0ed3fd9237b2c41d921727b3
           ]) (by decide +kernel))
           (br 84
            (chk 9 5 3 3 5 20 (p512 [
  0x63b4c53d44664297a265faec4ae425f9de89bad163fcbd15544dd65dafcd1828811cf133bcb93d4898c35f9de5c96e8b344f606f14d7a8b21c418cf89a35f689,
  0x3575ab62615b252e47b19e5344c5fa26106ad2aa0a7aa3413a5df62fcc519241bedde8715a6b9721dc3f4ad378ad7397a5ba0c5ec4d7661842d7e839eac34b8d,
  0x7ea52cb1975b0d6668eb829c430e5e75c4c65992ef256fb4b9a27b1d66192e40972458768f6492e64a3ac7a9d661a363e2fc830ad2e4f546aee0e2e55b1772f1,
  0x7390241cf53ed72658c218465204da2fccb2e8e72783eb2e0a32c2b9772717ee72de262fc4f44cfb7782f8a6e722675996772dc2fd768ea570745847dd685a0c,
  0xcef33c378fd67d5d962f4e12b4709a3374d45faae82ccc4762682bc4419ce9bc85d63adfe1e27fc84d70f561b34ad99f131fa75afc6b958e71bc8d33ccb7da5c,
  0x599ee77d8bd17e7898a51c2732b0c5db9ccf05f99e7520d866f11ba3a165d8f139cef3d64214d1982a342ec6f33d7a4151afb83a2c5f8834748eb157a20e8b45,
  0xb62e20acb6782f4ada298b211868b96ef542c658d6ff09f9dcb78e8bfa3c15d6124ad18670b2c46dc2f57c8f142c9b9377599630ceb8b97cbb898b7778cf1f27,
  0x842197e6185b658c7131198ec145d9ae649863acbd20ec32ec7ca26618cb7aa6b170c3839aea3c2c7c8f975986e75f8a6afe0a2b5057da0c39d7e2fd76658cb2,
  0xc319661902888c3278dabf0ca278c33ac6d5fc
            ]) (by decide +kernel))
            (chk 8 5 2 2 5 15 (p512 [
  0xba34f68a88722a8b32c8f9edd6ef2160fc872b4ff418ff758ad35c6ba3420cff41d5a877083b9d665ab48b678cf3acf99592b15a3da561723f6790e833adcefb,
  0x96ad47420cf66799661cae3eeb216378469edd6d711f4750645d7e2def542d0519261bf55708b4dd928fbc59621676a6aad26e9ac752b758eb3c5af13041d926,
  0x8bb0ccf18667c2e56cb28e51ccf22aabdfd964ccbf4145fd5e6e4844dcbf6296f479588328e85afca397c484bf45cdc55d9e859de8622eb932cbf5547719e439,
  0x56c7ec7c97a432b117370fd95a963da16bf2ae3d8ee20ea99de161472e6c94399f570ad459a3158b8
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
       (br 78
        (br 91
         (chk 9 5 3 3 6 16 (p512 [
  0x28e27f1de73568c94ac899de6b2b6779cc7b4bb8c57d7e4392e51c9795885b5cef3d83b10ed71ed86118e90c308c873fa16444bd47572bf216c591b11bbd1703,
  0xb689a247d17b256b8ea1af0b4ac89a8692bac358c71b3f90b1ae48bac224f635ccc318d692c6d0e056858f64b6575b13347ef63f6563e62f251ea224f6ef3989,
  0x13037c94731ad7eadbf46bbd43f4bf39cd6398f6638a62f9aeb9958a921ef942ce7172488f662bf63ec311f31d128491a145130f2899d247e0a89488512f49fa,
  0x758d6858f9a7972134204f753105ad90e8dc5c8dcfdae1165c9ac7b5ec1ee9645d6c789726ba0a7fc2e263e50539cb921645c4e86244d73fd139b84957ef93fd,
  0xd0f5152d779ce43c751ae2b3b9ec28af90ef059b8759285552d3aa1e452b4973c44098262a35de4fc629231d43cad89a2c679c2494d77c98d2154b7f8f97acac,
  0x1531dc87953bf91198afcb7a16998d617ed71d43cc3cad92a1c779ce37a1297153bf9720762e4d7abcfd53898d746
         ]) (by decide +kernel))
         (chk 9 5 3 3 4 21 (p512 [
  0xb1d67ab2c3ca1620532399f618dc6bd5f9ce3b53135c7138c3acf55f9fe3d90e8121639a0a3d8bd4448143c0c1446d2057ef9618b921e53cfb43d0e82a5d9eb5,
  0x3687916106f140cfd39cf631d0322c75489ea8712e21cf16b9314457e25e3f2f0691bc3b4b93f31e16658d62f4873d93745cc721d171361ae48590e3b4ef6492,
  0x358e27b21c43b3c0e68d6797e378f6eb1134d4c55e91a3d996fb4b866a6a7a90ecf31437a264688765b1c81a167dafd162527e87ea0c754892e2146988afc85a,
  0x8b1164b857289e22fc972264198e659443bcf95f92ec13c50e116fb3c432d2e116515fbb4f92065fb9d3221dc210e669d289a0cabbad9ead0911ce37af4cb418,
  0x50f7684939c8b90f251cf130ca95cdc648971fc6f41931205295461e3d5118eb145f9ea719062ca258608d20c75759e23c6262fd077eb0c3fb84ff65897b2d9e,
  0x35f8eb0be63a0c7b0d7314f121a66c94bb8c266224099217e7ea272b03a9c4836198e7b0fd618f630dc30b33d2ecb21e318de22687649371f48744dce112eb3d,
  0xb1068e9ec4b90e3dbd43e46f2630b5e83fc0cf9738bd12b41c444ae53311174fd0643a3ec56199eeb106fb0d63e8639ed121de6b07eb0cf922e3bc44812f98e8,
  0x40cfd0317ec5a4e96a06d71e2c53fc879117ea327687ca22819dabf19a3f8dec54bcad1b216959317e883439fe6
         ]) (by decide +kernel))
        )
        (br 90
         (br 76
          (chk 9 5 3 3 5 17 (p512 [
  0xfa572d20679388f54bc8db0d0b10ba89828db8c61a171f1fe859f32bad91b4aceb9b8c52fc5698abb336eb18c218c622515305064b9d6e38985692eeb20ddeb7,
  0x5c7aac69690741caeb62f41da7e8315135e7ea9951878d74097a870f51d8a8a1e7f271fe7a9e31789aec45e7e3c9871e52d859823d4e995a0621675a1c972168,
  0x54ab52ecf1712aa5a444f135eb27a8f5908d72b4bf3e66233c35d0787a1c7f388871fccf1ea97be4a9325962b23cd4493996738bd3b5af5320a7a8f5988f5acc,
  0x97f131cd829706d2f46b1cd865f812e65204a1a6265a26ed75afc7a982759f23d6aa35e7e89b0d065fcef226c340e1e1cec36483b92ecb568cb7da1c1dc71206,
  0x1d6a8889305021e4cd88a62f9252318e93b4e7908d7788cb8783c616a5afe9bb0cfb9f824231749ce7cb0c659050f9aeeb1d6659df0b196fb968cb3d4c308235,
  0x13175bb52b20a448f583b0c65a57170d77a8cb839ec262ed7599a61a0f0b186d5
          ]) (by decide +kernel))
          (chk 8 7 4 4 5 15 (p512 [
  0x72260fa835c8cf658d52dd5a779ae1f7586ba1eadb0cd50f53fd6e6a98674b041d32932442dfe75cd5862fdaa3fcef325055b8d5415f32d0b6859f677cfdc697,
  0xeb2b3e50b96887cad171e2cf08d1fd86649f244d02779a2c11ea7c99e649df2d658969823f9aa859154dd96cf2fdf61a28d3e505217112c288a04bfaf4ef354b,
  0x2f9f7511fe7dcb626325967b1d2a197e43e264850f1726697f3f3047a9e29fc4e564853317240b06b623a95cfcc11835b2421dde313858554f589a2e73d2c749,
  0x2fcb961a067584fde28297a7f9ea96aec41bae26778b92b4852fdf6871214b57e6892741ce73557210eb9346b62c290afce92e471b441a31d38cbf43f2e344bf,
  0xc24097a5510c9f8ee5faec719765682f954433e6a2b70d52b5765b8b730e2268cb4a88bb2de222de361c6b7219fcad97a3d4b98f8b9344d71ae0e5f8f1
          ]) (by decide +kernel))
         )
         (br 84
          (br 69
           (chk 9 5 3 3 6 23 (p512 [
  0xd245130ea8d2b59245cf92072922efd0eb1d20697c3c618f62b6c37eb847eb24649c635c4d2ecb078a2e83cacee3ed075d96e4b883bf4b7688bb19274bf596cf,
  0x836287544b0cad4bb8c4745fa0a7520a3797e832460e19a62935054a5139b95b51d0f8b83d9314f5867fc1cbb0ee83d5ca38ee28abf1ad05469132ed3317708f,
  0x15abf3368eeb5bbbc5f8c317f4f3bc64c3c5f9935743810abf344fa778e287a385f9123c6561f57d9692987b0c631868997ebb15aff8b844b0ccd83889a32324,
  0xa3661a56bf25d4783c0c3f88725d7225e858c9a3a0e871de4a15a7a972871dc56b9c2e52f969a2ff44d76fb0ee4b947235d6819da1048106513ce95690348a1e,
  0xf87922875c8c530ce9344bf1aab917261a431d10eff5dc1c3b94f55c972dc88a3a55ddab910e10d0b5bc957e1cebf0bf1dcfe3592e61a8f2b0d71b9b8b922273,
  0xae8b5151d3112b89a2e2566b9f895c4d3d4fd8af128697c8432e233fc6d8737125269257e9ce1eb472450f34a327691d3548e85634a32752458a3d4489fae905,
  0xec9720dd211d3da34bd3242447d56adc1d5e20c35ca1e689dd1a648c52657e8710e239722fbfc5c9125fc5d7610d0b1d27a97e82addd7130ad898b725ce75f84,
  0xfe3d50b3b47abac76aed723ac4395af910e6288787976fd1227ca0a749771721eed92afc28a42c45317e9da4ad8a25d555c8bf3163a12f2b2fd1d7a8739fe1e1,
  0x17c9753cc524255dd2bb18aeb1d25e9928592e3c45dba4975c88bb0d8a7721e3d62e7394343d2b75976186e725d172de
           ]) (by decide +kernel))
           (br 150
            (chk 9 5 2 2 5 15 (p512 [
  0xdb84188d762a0ac915acf658691ece707ccb2fccf7d8bf414c532c6b99263a563dafac32dc95b54639ae87a56445924ad6e2ddaa311dead996619aa5b87dc697,
  0x837f86b90ee17a85f33c5589aedf6991132e4e92fe9620cc9858ff4d4c53d5ae2e429cfc7b0f5ba98e3dd2caa90b9fd8e5658c7754c95a1ebec5ca899aab90f3,
  0x619aa20a789d2313f913054c343bd57619632df2878f6738cb3d60e17ac32ecfd39e16833bc4197665c4d7e344d71f2f5226235aec35b8378d570890afe65a0a,
  0x1fd96c31e27e85f9a311186f1416262b5fe1c65dc84f1345ea1aa8343d2b5c9de09a41aecc36badc9a8e76287f99ead1fac517ae919661c1cd11c2749e2d70de,
  0xa7f70bd43d55a5eb5c28b0b3f841d152f1fd767d8f5828d73ed7a32cef38d074d4f9648f93edcebf2c26385d1ea83a1d7242c46cf635a16875f8f53fcf12edae,
  0xcb21c3f90eb91e22f4fb324cf3e99713172439c656bfc1dc5155a8715
            ]) (by decide +kernel))
            (br 141
             (chk 7 4 2 2 4 12 (p512 [
  0xb648429eab91433ed535caeceb3bd1a1aebb20e8599e639f75b2fcef4c8bf16c648d7619768d18a5697e77a65c6870f55d8c31ad7e778c93c47897f253bdc6b7,
  0x3ea645fa0a32505c38562fd05428cb1c5320d1762fcf116d8615b253bdc22ecbf7386
             ]) (by decide +kernel))
             (br 159
              (chk 9 4 2 2 5 17 (p512 [
  0x4d322f41f48d4c97aed0beb718886d741913224bf21cb7344b91da6a97a310f93257e44a267a9053d4890eaa8ae50e5b9a28d089bb4f5419454bd8a68a64f6bb,
  0x7397e99759127c8d138cf51f4b91fe7c9ea9921d145e9922f4c9189023ed21414e3344bf46c645c93274894a34999582fc9c5c97f1789bb45b8493b51a3ed7f4,
  0x3d4d75bcf449ea274cd4469925f9af218987a9da7f8628d5c8ed17e648c64a3ec8f8bd7da1c469f66b3a42e511789514464e18abd204c92664464e992f8c3186,
  0x6e741afcb74cbac414f141bec5ea0a85a56062bf324899a28d0b67f87ac865699886835b9471aa226c318cacfb4bb8c6b9f6344bf30c5698a5f90c7f885316a2,
  0xc531ec3dafc872b0835f88ca6ebf2e58617a70afc61adcaa0ee47c43739ae2b8bd384c343afc1d5190a635a26b93dadd1a1de2c634c14ef40cd72c2ed322f920,
  0x2462e81a1c1ad7f6f51c92972c3a3281c7c8988325d723c58b0b0f540d6e5d47b2dc39d475fbf4f1188b94dc571b
              ]) (by decide +kernel))
              (chk 9 4 2 2 5 17 (p512 [
  0xf4e71d27f9cf213ac76a96f11ce6ac5d062b56e1735551c959968997239c688b6c745e4e4f5130d12a9734b78927514bd3e8ed2e48590a0c51dc6b746aec8751,
  0xc56590635cd571a5c0bd81a0dd66182564f10337a267f092e741bacc34c8908ca62a0a999f2c34b8f93a5c6bf0eb8e95a6b9322b5c642d06b72b6739e217eed2,
  0x3fca2818ad7cadc2f8a2aa8bb3460a628d77d85f05b2f8e46bad87da0b5533e2687196689da3b4cb1a57e44d5b3450e7b4c8d71da5c8d74758a30ccd2b499be4,
  0x15a748a20d1489c2bb30c30e66d7ad9454850f35e2687468689db0515a49cdee918e3ad5737c4c40dd27c9da2087c996e15d9a221656bb6263acbb73afc739fe,
  0xd0e1445dab5053556e2e4bf344738b94ddd6659f2819c61da83afc6591268c15761acbf39cff40d6e0f15b9ac4f2fc5fbb442d76719f6ad89882986b739dd283,
  0xe3b475b15865147ccf475cc43e5223ad337f5f8c52b64a7785f8ffa297f6064ebb7da1c3460a40a2674881af57e414bf17a7c9dac317e82b845ebec6197e89b9,
  0xd718a469123b9a3050d74cba470a064c848ba493be6c20bdb0a46326885d9a299988b09a28d44afc708ff45e0e0e915ccda
              ]) (by decide +kernel))
             )
            )
           )
          )
          (br 86
           (br 76
            (chk 9 5 3 2 5 21 (p512 [
  0xbcbc8b4858ecb1c24b9351bcc718e32e5a9fa5d063996e3acbf1d73f46ccb718207071dcde43afcc70c74dcdf1d216b728e3fbac6aa2e4b9c2769d65bc4d16ef,
  0x5df7130fe3b9223e477439032261acde774b86d10eed5d89712efb6885db84cd44c4686b5f92e648973ac4f76a0e871ea44c87769d664c5cff458f125c43afc4,
  0x6d3445b9e28b7582ed7aff2fcc71fec917ad5718ff0ed5faec45976eb0923e92ef1858488ee5db1c45afc31d1641a1c3fb5c3f90ecf0258ee9bb1d7f4197e75a,
  0x1ae3e6a28d8ff6aaec972a28daddc75b0cd2fc5f3d4971cd1739cb73fd161cebf33c5b97ee916e5fc85d73717a708fd3a5fe2f5da45dea384ed7885d9e2bd3d4,
  0xf90bef228318e7e9ea689d2234f517c7f6ba8631ce73fc39e2e87838e13d43d652a2d2ce94be3e0d66b87f39aec25837cf4c7116a9c857609643b1d2e837d8cd,
  0xd2b5f8194a25e9ce6aa447ebd43999f0922e7aa1e0ebb17628b6104373d0c81cad7eeb12b7fa1616eff2fc873ad7a648bf6ab8c41d3d5d8c74b893a0ebb31d5,
  0xa4ff2f49ebe4d19590b83a3e0f1c29d2bb316a79ff2b1170b718bf8183ba1c73c2c68aeccf0e95dc7dd6145908febb7d81e5ea3fd093d5d23e50f42c2458e45d,
  0x3e8ff9ea1c8da13210e19ea438507f5d93f425c645adc1fd764bb3c318f53
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 18 (p512 [
  0x713d4bd9e5fb545e99e7588b7f8cb2f5f219e7caf4e132d07418cf73a1df642ceb2b685ca47f9f31d16e475f284a0e779fec909ebe5215b91a45b5443b2dc697,
  0x9e2dc71aa88fb3c713bcd71deb73c9962f5a32d16ee77585eb3c8597e8b1156791622d92cb8980fd34af50665b3c469c25ec2c2f50645bfc5e97ef917a4591ae,
  0x75a8e859de8b81adc85895c2d6e24443922fd08b3151543b24688eecf6584850377adccf09aa16bd67a0ccb041af4cb21d9e5f8f95bc2421d0b5f9a265a2c5b9,
  0x5d8730f93864a870fe2ba2c15d16ef7587f28e77a2c7aaec21d253bce6e38d83fcf123506bb116eb8992554423e87174d75d9c639af4789ab4d1fe7c9c729858,
  0x7f9fc3f8ee6f5d87f135314c73caaa6f458739c27a9c68b11617f3d418e2bb17641b1c22e5284c4d1ad517e35c78cf47891a718f152d3d8fa1c789ceadcbce9,
  0x8c734393d2f62e15e5e3fc8789a2d76e112f5d87daecbf40cde3488b0eb5fa5ebb1170317641bed1a18e5c97c890be75a9622c5fa28b68d1e297a965fb850ee7,
  0x3875906872f61642c6f08d2fd3d44c83a9a1697a1c4185a11a874bce64f54578af4564ac8e335438999fa8d4d4bd9e87ea1c8d4765ef928e55d4b3f455c8e2f9,
  0x44cfb21cad87fa351d22af99e91510f17476b23ee4a17c84c951d9787fa34fb3c626bb1f222c833e51743afc2f5161161d8fecb116eb4fd134
            ]) (by decide +kernel))
           )
           (chk 8 4 2 2 4 15 (p512 [
  0x60ff1325dd624289bfc90a2abd2120ae26fd11af595a363fcc106d9ea271718ea9c2c90aa2abcac7a9e31badb8c8587507362c0d164191d1ea8e9cc83719aeef,
  0xb26e2d8bf1c49597e8345c0c6b8414e724516bf35e6e1fc2358a488ee8b89bac8f8bd3fc7ab3717bf8c745c7ab573f89820592c53d4e21a3530f25567e7731e1,
  0xc17a9e27cb5c7aba444cd7628d727a894bdf2789332f46bbe4ff3160a44d1f4b48982ea0e3ec57e88d4144391647626d108347da2f97a9051fe3e9056baf5d2b,
  0x10545a17131dc29681418893bcac3ba0b1f116358da20c6b7a9ce20df2bf0831cc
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
private theorem sub_7 : ClosedState 218 (0x20000000000000000000a4000009000000000200000000000000000, 0x2000000006000000000000000000000000000) :=
  (br 115
   (chk 7 4 2 2 5 14 (p512 [
  0xa2f4c5356723dc978e198c0438532ad0992758b39248fa1dc811d482a64d5548c71d67baaf7f49acc10647d6cadba586758c324c713842b9ee8f1dc3baa56697,
  0x4f42a58656d0b51cc4a9a56eb14284862bdcf1385095e9a
   ]) (by decide +kernel))
   (br 80
    (chk 8 5 3 3 4 15 (p512 [
  0x4bb4289c30125a4c619c65c8ed28ccb758648ae61abcc7414bf17e9360a34304bf1bd1a42cc30deaf11b6732d32304897f95b2cd022e211ae1a8902bf30d26bb,
  0x484ad86b33050632ca330caf1c2b3306029917e30d065184b28d92224af28cbf106b38092b4e5728108a619738589bcd4e1809fe4dcc942dda324648a2911826,
  0x65afc9731caf28c20b393b509608c338c4b4b8ad75a1c718eb38d0e85a727f898a7ebf28c9fabc57a24c16
    ]) (by decide +kernel))
    (chk 9 5 3 3 6 19 (p512 [
  0x5bad1a50d4b2145cede42b1496ae4e9272968b72a496933ac78b8e161d70b24c9c9e238d0b9fab675aa44043863a8092d26adacc5990674a1625a935fade0a97,
  0x5e32eae5eb243f6a69798652e028eafd264752f56d2b28a41a56ada02474b756acc62bac56b8de23f496b84ed304649e256cee5f8cb49b0c4fd86569fee317a6,
  0x76abc952e45ca7449a6e48a72ad60870cb52b152354ed5796f0575a347ba564e56e569c22cceb5e84adeecb64864b0c8f18d7e2a654b25c63266e2f497ab45b9,
  0x9afcece686f1111a5a7aa891d518c3989962f430e8a4abc4d53a46ba3a74c14515e282bb4cb5987ac24e94e582081544df3916e76bc5d73713a314b9579c61de,
  0xb3f4add64ad311865e876cae8a3ac56b5cbb4067e2f4b79ca624917a1318eab495275267d5985464a7aa240c554c95bfc2d5b4067ea2cc46196e51662b327e2d,
  0x4aeac2af8a92bc446e61fa746497ae304e95ab736861a161f1b4992bd129315a314f525512bb9f88e97b5315e4e96e5ecfe724ac96a5f3f3d531a293921657a3,
  0x931a9c89927539609390d73b4d55796f3f75842d6e5797664cb4304eb41993394485dcb4c31865b9d73925a9c97e9359a861d6e33b5013d48e9ea76accbfa2c1,
  0xef304f55ccb49585b9df2d2ec5b97630ced57cfcda2ec70bfd01196ed608e32dcc718a4a8d713c9356a8c51a86bb982990d72fd466097a7195a9d22280abd12c,
  0x852dc6f2eca9a3a92a4c3f4f79acfcc11ee7aa8a9aa7e609de3dc
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_8 : ClosedState 218 (0x2000000000000000000024000009000000000200000000000000000, 0x2080000006000000000000000000000000000) :=
  (br 133
   (br 130
    (chk 6 3 2 2 5 12 (p512 [
  0x12f07c5baa4bd2aea7a5ac111a8e9e296a5e2fd2d55d395492f4a52d5b94f2f462adeb62dcfb4b5829716eeb15556cfb9c9014e49cbc480b8c9cbae5a3163b3f
    ]) (by decide +kernel))
    (br 75
     (chk 8 5 3 3 5 16 (p512 [
  0x62f4e1325fe59cbd1dec93c49fafd6e5157d1d75552cff8ed0c889e2768ed25a2f35c629ae74b0d324b5433a6520c9a195b2d4c54f709f62fc932b4fb35d7b2f,
  0x48ff95af4758809da871d27bca5362e49b2b50629ef14a5314b4889923790f4b778265273f5fadc0a14191ec355ceb2b8c33c4bf12d0e2aa285877731caf21d2,
  0x56ed256264bf3c41f284e121d52608991bc874a4ff15ba5bdd5e3a4ff4ad72c323a419926b89f9ee57a4ceb31d5a1ad3a2248f2fc5f8bf43aae752529ca8ac55,
  0x4a4579fe37a6c949c29f98e7f9ce930e75793a11556952c9948c77088a95e935fa34638bf17e56cfd4f70a1c274c531d262bdce31dc29926a5f8af9fa
     ]) (by decide +kernel))
     (chk 9 5 3 3 5 18 (p512 [
  0x6c55354c656e716eab85bbc45b26a4885557ac19012b4923e9dd6ebf0de839f9ceeb0ff3be629294294a723bca58d777a02c91de43986a1968ff53d534bdf6c1,
  0x923251aad09b5d9aa6186b67efb3f4f12f4ff56a642255a5c97ea36383bd4f26277a9faf41bc448529aa92f96afd6e4bdaf152b23fca312e621297d9e315a787,
  0x24bc41156e4e95a831aa709daa125eb39fe708ad6abed322ece327ebf2b69898efb5ea244e4a15c8bf26ced56856aeeceab896926a18fb9490ea12f47d97a789,
  0xd5a6d10e2b9ed5770cfc31d7e18e9b2b5925ccfbad8ac8d5a1cb52b09b3bd925fcc6e22b4b92fcc313a51972c725a90b5dc21762dddd4329615b2d0be7ebf15a,
  0x27fadd320eda5bc44d4ed368f6bf2ce7f87bcc5534bf2afb43897bc52d3ec769ee16e5f9324eddde2324bb968bf469f67b5e92d52c31d0ebf3ec3b92d5093a2f,
  0xca4995fbdc26ece5fbbc2b5ee3edfe5f8ff3dcbb18a78adcbf36d0c7bcacb2a732f05693663bc70e5f8e33d96730c6b47b5494256bdc7f89b2eca136986c709,
  0x485391aec925243a845b8be3d9ae2eab
     ]) (by decide +kernel))
    )
   )
   (br 115
    (br 70
     (chk 8 7 4 4 5 13 (p512 [
  0x6cf10ea42af6281938443932af31cc3509d2244a13245195f013a478a52203354a522c51929356870a5aa2a06515db2f101a9a8a14e8131cd446cfb25a4d7f15,
  0xf1f60ad25a9c7f5fa72a305f92d534a66e4067224e8a4d95ab70ad2dcf7192af30d3629cb78185b9ee61a6c6b24c63beeb61add69717a26cfb404f12dc539262,
  0x1f71b4a52b2528ed64f109640906bd053d7e562b55318e6ebf26e958c63d926a
     ]) (by decide +kernel))
     (br 73
      (chk 8 5 3 3 5 17 (p512 [
  0xe8a22fd5a3cacc78a5ceb0a23852e3ca24ee166d53b47d9dac917e438a2599c22cdf6788fa914146a9c282c05424b15a12275a9cc7629d217c56a447d3ad670f,
  0xeb2ccca788a276ab4538e1568fa3197d2206897d2e63accbf4e8ed2ee628b329c76aa4c5af93146d4f708c59cc745498b2f11d4055218d2305448c305fa44e14,
  0xdd5b2b6b59ee245664760622aaf2fc48acdf74f1926199a688a71fc87628971465fa1c5f1f4b326eeb2aea7a36e156875875b14cd1f62aa72cc59905688c6a90,
  0x57c8d875265663fe2a948a37d8f14a4ed75c
      ]) (by decide +kernel))
      (br 156
       (chk 8 3 2 2 5 14 (p512 [
  0xb3c5315ecbc7494e5e82bcb762a0337758099ac5e98aa74bd662cc419aca74bc14568c33eeb62027ba744158abd35566252c5334438a266a84ad2f62a4add735,
  0x882eb14755153b1128a0f798d2d3762a9e74854696a7994f118a87aae9759c74668cdada628a88e992b75687ddb5aa265832cd590a735c0c5992efb306f16295,
  0x354a954429ec57da06958fb3dd66455033dcfb4b92b75ca41aa871d5521034056e63b153215e54b15664c4cd3acb34
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 19 (p512 [
  0xf4fa4ad2e14499b492b75acc7496662a372f8e95b3ac595a4b487b25c53b16623147d92b4be02ad6262ac9027496bfa1d92a19a81d25fa765b0124475c760b45,
  0x52969083f48525599d63266207b64cc522564ed0ed2f4f153abab717ac515f64a2276cc42dcd653a5c959f680ace5e56c97a233125f153b5fe3fcaba56eb0512,
  0x9d3dca95dcbd3542569d2f5664ad01548e156a5c8da56eb1eec996896c044050397a6ec94ac3fe5b4f19241a562b2adcbe033d8a84150162a9cd1086b331e1f3,
  0xad688a5cb37b8b385394731afa9e4ded771555258496f1fc9725698af48717d5e942f724a98a0309a885ebed032d6a9aa2bf31cc30ad24a863646c5ad7b37758,
  0x4a9a5e94abea8b166225a78b24bd4c4ed09b849f7290fb344c34dbfe2a52d514b60a5550123a96c1553256a9ca5d73716f5992e538a11aac9444ad4946197a57,
  0x86624badc618571ad5ab31aa5b9325e8af9c30164c54568f1879318e9927db167b2f2ae2f53d1f57f55e3a2dc753dcc3266224252d978f75451b2bed5296a8a5,
  0x59552b50f3fc88ca48ea1f21a789529c629aa95cc44b98aad92188a25928acf43dc30d51afc752b3b6628791d43d059ec6c2bcbd30c879c33117a649869710f3,
  0xd50f73eacc81a42978e8d58083debebb8b31d1093de527fad6a9ab4261da7fca459d5e1e4c51156cbd54d290eb306b38e8eb25e527f9034b6d2add7c3fe530f9,
  0x216125dc90d7c3b4c9afbdcab89b5ddee131e32b8e8a991d326bef74ae223ecd140dfe2f431536b731cc314eb38792b56d6b5dc59c15291eead3fe5b4b2aa314,
  0x2ee57dee
       ]) (by decide +kernel))
      )
     )
    )
    (br 127
     (chk 9 5 3 3 5 19 (p512 [
  0x5384bb408771ec82992405c33f0519492970c551a197373ec5495b0f2ed2631c6098e56b543552f56952c92feaf20a87bb50e2bc38d5e4998ead20c61aed32a1,
  0x4ca1e0d0e35453996b92bcf6152d7089304cd2b8daa728c90b2c53abd26fb20a3b5054191543d225d870ab4e33ecfd64882b547eb247ba0a91384bb3d861ca50,
  0x5d8469532153d4c3b8915693a578cc3191b155e860ce488cb4112ad264c7316a846976578de4dd4ca90ad8aca460a7f2f0e1a995331648a765c9705db24da4bd,
  0x7ba563856f202f74d8a7454ad14e56c05922d64da9d6f30e1e384a73243054f0330e0a4b4af1361d586c9718619c6adc3d2d49a5c3187729c97468a2a7ea728c,
  0x482af92a479264c45e8da5b23c5e9ae158da8d57cada0d4e4a4ed304d11daad4d8769eaad4c9014e4e3131539969bd4c4da9f291daa196e7eab59315054b5c83,
  0x344b24708a72b4e33684ab5cad38d1215a5d8da44cc61e11196a253556e0a831866b901649a2344809c6c93695a5c8ed20aaf2744e92ab909b64926ad60a343b,
  0xb51d17a7091d5ba5a57b055b3cc14809c6121415453292acb404e36086d3047198276b54752a697d1662176e12dc548b72a53aa738cfd3d85b1fb0330cbb26ce,
  0x9b25577264ad1c25ba3ab29c73123a769ea6255a4da2417a7721cc79f880c
     ]) (by decide +kernel))
     (br 130
      (chk 9 5 3 3 5 17 (p512 [
  0xc4c9b5a0cd78f62cde226dd2971aa3dbae720de5fcbd2d12918a2d9b8a7ab880c752d4a479afbac4d89b275d2a29dac1136608bf26d3a579326d1365fa5d1ab7,
  0xdb3721e6b9eb2926eeb9e85dbc5013a4b69e27acbcd53ac599a27b968acc74afb12202aa92ec25d8f1b49832f1925dcb68a474bd2cc97a7e3c5666f324749923,
  0x8877724d525ed6c9fb8d2ec3040ebe3145fbb4e961c967e2ef5921f295466e4a52f4fe9e2bf594bcafab2a8c9497ca6860a724cbb9f92ef140cf50b5c6d2f789,
  0x2fc4b55e4e97e6d1068eacc6498e8ecdc4e946d79f8419aeb32ec499ea76abd821c2a1166a98a91fcc13bcdc59946d74489aa5ea198a4dd5257d5e50a4c9c89c,
  0x89b2ce1e384c9818c95ea5c809d25ed35406222549d38cedb484d592a7c9d146488738cc962a6a315355ece44188ec9a027489d264e16bab63d4f1638b391e77,
  0xf5d8d7324ed3a4f12ed7a7b10343d015393d3ed434fca124d761aa6d1d27acb55ec11825d952628bb2a4c59e8a94dcd731526891ae4dcd731d26809c2b30c996,
  0x10326c9d1aa76a4c969e27695e3c58a3b46
      ]) (by decide +kernel))
      (br 67
       (chk 8 5 3 3 6 16 (p512 [
  0xd95ebf3ae224c5f6d51de8192f35d863bd6e2aa5d9af2f2de3fb0d7e1365dcbc60a5ea1b0e1e2ee222aaae9033f43c9fd0c4b9552ef1b4506d619d64bc45e2ed,
  0x9cbb324bd1725ecc4977dc444a499304eb16e7918663a861e4d49b3f4ef0b740c7b77ca5922ed294250122ac313694adc43e5e94cc57e29c77cc4c11f49b2544,
  0xd61de819fac9244ad2ec9725b011eb0f97adc4c5fa778bf92a62bbc9fbdc81936fd648f7186bb57c4d9324e9b5e22fdd654cbd18638d7f011363a92ac935d2e2,
  0x6486ba1f3118697548571fd4612c7db5ca1c3cc15385ec546d305224c52d17e53bee021434fde236cc42ba5cc1568c11f6a7264a9066ad5dcbc3d696a1aa6619,
  0x14f4fcc92fcf54a4a19ae
       ]) (by decide +kernel))
       (br 91
        (chk 9 5 3 3 5 19 (p512 [
  0x9afd5b25e2cd270f4b8978eb3f927033de224f49ebdc4f6a625cb33aebf3f0eb3717e5d922990bb9f97a25e6e57e4b110bf3d90f4e92e579464d95a5dcbde2ed,
  0x6e539eebf1eec91322b46d649831d41891264ad35c4f6528e9de84c3c29d72428859489b9795a15b1d1a532bf3c91522aa8a968ea5f0f0a2bf2528eb051a0c34,
  0xeb0ea1ad8a97939789935b4bc446b95a95a86305319781a532448fe97a4cafa3aa73dcca1ec97a3ac10f798a42891de6ba5e56cfc5f93244aa7156496b4f5152,
  0xe7e989ecc16483b24c4dcfcb31d69b8c9246be97af4bface3258a4fe4a3aa743c9ae24b5341a15e232451186f11926d3042fd3a6abad1a0c97ed2ca5bdc9b4ac,
  0xf71ee3ba667ea78f729c9b40d013bceb0eb53d54a5a4ebe1ef3f6192d1fe5e2ce6e1033f43a90b14bd4045794ef7136b89c2359323ba742458a539b40ccef3d,
  0x6cde23bbd92385ab4a51d1374da06a7155215aa935f8c9202779ead5468c92f48e94e5d8c52ed1d2f4ad9ea9e26cbba1b85e230c25abd8bcf1ada1e2bb852f2f,
  0x695f2d73d77899354bd17a7b1b4977bb2477a123c931709867483b55ca1bbcf71ee70cc4c11eb153ad7e0d560bbd15648c914f206be7a9d6e14bca4709013842,
  0x46c84ef404eb262f70fe4e93d2ca77cc52570bc45fcb952e6224cbb40d862f5ab0f17a5
        ]) (by decide +kernel))
        (chk 9 4 3 2 5 15 (p512 [
  0x74772ecd75f9554a4992ed4218c77b24a14ba4c9497e7a9ec84a2a2a5359b9099e8c3a1c3c8d9c24c66e8a8bf2bca12e4bb9f893a193f4549724c7ba2bc5db2f,
  0x2256a5c8897637b246b97629daa14ed71039ecd4851ae35d228da5ae143cf6fb222e91312ecf61c2c32b52e8abc57a14264adf372b69726ed70efafa6e659554,
  0xa2ab5cf54ee115e6093a2748198244d54513b88a9fa40df687b8498a732953b24648c98e88185ccf51aa730c9921ea12028ea1ea970a5cf64c46191a98b85112,
  0xc5b1d2974a5871110f3054e1dc98966fb3d6522bcb0a0260ade359dd321669bd546b3a92943d0918d013f459a029963b55261464ea1ed711a5d98628cb36b888,
  0x66f4a47f6384ea22f14242fd3d2cd532edc2fd3a5ae0c97e9e2404c93c5c294d6d2e1dead274a915e66a65291c6749eac30894c4ea2eca92bd329492e6087731,
  0x6ebf1d17f119f931324234f794a84afbc49aaee50c6c958a2e923a64d0c5e97f119b9350c65ea53371269750e1eed0fd649e23a4f11ea789de6e4dcc95cc7096,
  0x2c598bd4bbc5ee0aef735c6b8c5274bd7892e5bcb95fdde7e11b531925e95d831325ebc42cccd2552ee99bc447891d262f128454b2696a18bf12b1af253a5434,
  0x2f5e271ad7315f8f1207313059235cbd1d34512b5aebea1afc62b252e1ae4ba7460aa6f538d0387c7478ace2b6fd3a57740cb7ab6f14b841a034f17ebb8af64d,
  0x3253f1dd2d2fc5c99213b2d215268aa5c87a7e5fbd46a9ef2926eaf9459fa621c246b5d3a1e35f1bcafcfcafa6e
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_9 : ClosedState 218 (0x2000000000000000000024000009000000008000000000000000000, 0x2000000006000000000200000000000000000) :=
  (br 133
   (br 149
    (chk 6 3 2 2 3 11 (p512 [
  0x3f4cb3b476afc618c98b8af13a5796ac33b5324bd7a4dbc44ceae9a9fe618abb24ff2dd3226271986c98b9356793f5ecb4ab8af33f5653cb6e7
    ]) (by decide +kernel))
    (br 96
     (chk 6 3 2 2 3 11 (p512 [
  0x263a4c718c945c99384bd77a032d1962f499418bd4998efb0819c8bd7d9c27698f0517a30ccf40992204c92f4f62b5c238c2bd863dd2cfb468913ecc93860a95,
  0xe121c409ae64b0c3150
     ]) (by decide +kernel))
     (br 74
      (chk 8 3 2 2 5 15 (p512 [
  0x41ee713c55a62986508568f321455c232d9e5a865d5ca32462e1eebf1dcad5eb2430c8d386024d5594e555418619d6af1e5222bdae13a9f8def11e4e13b59305,
  0xb89ca8cc3488750d2a3568bf33ca375848a72a32d4d73daf4889f6788679d661a2eb9446027086797b3527ee1568c3385ae8d151aa9227883ad7ebd2355a73bb,
  0x45c658837db3c5a93f4cccb106fb67c444ea429f8cb67986e112d8095a70b9c3ecef4090e4b4f19c8c36
      ]) (by decide +kernel))
      (br 130
       (chk 7 4 2 2 5 17 (p512 [
  0xc5b8cb649da3a4cb6782f324270f637d4d17548eb2f72f18675c5d571bceeaf1e2758f1629f674af42beae8fb5c749da252b73c89f9d638b147d2346baf55e91,
  0x25579693a77074b0d3647992639f6272b531ccb508c91ec87718c33251d62aa44fc7923517629d238d8e29e71a8552b725aa78b74e876a6ac91da834767e75af,
  0xcf32c748e33a67e3
       ]) (by decide +kernel))
       (chk 9 5 3 3 6 18 (p512 [
  0x757a4b4fb4cb14bb98e17b2f1a59280a3abf08eafcc57891d7bc5c15a64afcd2e10ef3dc80c5d922b5c2a1499172b7554b5c652c8e97274b0c1dd175fa4ddb3f,
  0x1856cb4cf3245bafc4cd028897afb0b92dcc967a6d0622a7b9fec92e46785f548bf324ee3c57a830e164aaa91618c5186f129678936b51e277936bf8e8bd3344,
  0x77ab5012aa3bd353165a8ab24f24a4499869da7878c5d1568cd757cbc3ed9e6485f99f3117ec9244ad708991f64896abd33c80922e118a7bb24648f72b96ebf5,
  0x3c48551494d6d6925299a5ab5abc5c45eae404ef3c686405593c68a6b8678ef3ee5343565575155a3a4ed28aaa98ec30f199af69310133e669b13649bed3a0ee,
  0x696d2ca59db3317ebd5a8e314b9aa3ea99da652d257a4496a96bda294519280ac2a2a534b54eb63243297a9d2bc738f2a585b1ac8fb3a8ccb266a5aceada4e86,
  0xa3bc385294dac32d20294d6c70a3a94bac3c65a90c5686454eb2dc2972d2756e6b95eef101969928ab1e67570e92e4ad2fe962e2a5ce5354cd8a17f4b54d0a1d,
  0x9261b3c4a6f75b3b939193295144ce529cc55352529ad6ddf4f070bbc7796a5222277875316532dad971b4939909294b4ed38428d6194d6e3e2bd7b5169e4e62,
  0xdf431de769c2b386390e579c29b2cec312d5166a9ca8c7599329ad9773474354d9f1f09b30d9e5b9294e449abc04d5ea9135578f2948eea62e4bf1f72909b7d9,
  0x1466ba1c6f3b4c92deceef1ae3ed6b3258ecfb2e26351193457b8d5893a2d9ddf332ce33ceebb83b9369a8534e986c73dc830ee61926d1aa7777f8bd16e43d9d,
  0xc747531484793f52d2423c9fa96ddc2c33156d5326c4dd9ceef7136
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 139
    (chk 9 5 3 3 6 18 (p512 [
  0xf3c478d163a32c78c74e79590515351af4cb33c4157a67abe72166ad38d2b28a788f257c756e33ce10bd4e55a8ea8ce315a4e8f2314ef17cb732c7725a4d1aeb,
  0x96f73b4c31ea544a996b3d96358c530c7f0de7e986bd17aed326b7598cb31c5a996c30d6b706b2459261a35c72b091709da6792d4cced1ce4999ebdbf882abcc,
  0x7099305192ed438829ee7e923391ef1d15a82a02e10917b9357eb245a9828095a64a5acf0b3709ee46bb526cb0c53f4a298e664cd9e4cc99a9697d6cc133c962,
  0x26e82c741ddee829fac91929ba45863f430dfa7acb47ac159e1fac94144b5ee17e6671922c30ca74a0acf1eec1468f54143dd0525aa66f769012027eb247ab84,
  0x4bd23e59ab699a8d5a56cbf3a45497ea11da73a7280a3ab328d260f31d39d0923b3f56c9318a4e57a0eee71ee9bc75265baccd74b38c3dcfd6484097e38e0b01,
  0x59c870cd45853d61ce56647d692662b896c35187531421a5a64a12a34693d0c54051f5994682ce4c97393f4e49fa8cc11391225ecf5eea1ace3a1c25d4d46f3b,
  0x4bc7390111ee72dd1a4b1ce25a4c5b926093a1b9d2f56acc6297e1ee913fd922e73f614c
    ]) (by decide +kernel))
    (br 130
     (br 91
      (chk 7 4 3 2 5 16 (p512 [
  0x5ce58a1eaa9404c5204d1509ec629d21370394a5aeb11f4d8f69fafc9995e26e3a9f96b4e4ff969d68fb8c9ea5a4b6720f2eb47c9b8e95b17d864e50343e5eb3,
  0x78f5404d12295b738e96193347c40b04cf8e84e92260b1c6f2051a18a7921e8e9029d1a2af3691f4fe069b101408679831d2070f6888e9929b1c44896a833123,
  0x11d39c2358f5b18e3263e5
      ]) (by decide +kernel))
      (chk 9 4 3 2 5 21 (p512 [
  0xa53d3f27e7dcbceb5f830952759ec6b3eca32b68ea7e759ae932457a1464493abd26ccb3c9454758232c6085ecf39c32ced33cee3152a751f6759369135d5e8d,
  0xa280b3d5e2f430ea2f5314e160c748795233d558f8cf8e835d2ac31a2cf1531a4e18098e87aa65a1dc9533ced18e619c6a934461b167e3843b902b52a454b1d3,
  0xa92b2c55ece49c894da539316cf139a5cfc861d69918abd26c97accf2132a92fcb50e14dcfc4dacc59b9c32cb32fcb5b4a7e933ac70b3d3a4cc64b2ceb26c346,
  0x3d8c12bd224b44bd8aaf18e9d096d6c9d4d8f6c31665389162a65ce2bd0f2a4c106d5498257cb44e95e43ce729ce94066b2f67897bc5925aceb0f174966979fc,
  0xe16297e65825b7d64d0f97bc488bfe7a9a897bc68a1f491948a2a9eada7e78cb51f71b2425ae330536809ae5ac9b4a4cb4bdd2086772544b49dada7ea9304af,
  0x8a6c609ed862cd33708cb3359e2a72d4f4b6abe62ca4f1879870952f6aa80b044dabd2232c6aea72d6bcbc7da3e418ada9670cb4bbc7dae1672f8087dc059f3f,
  0x6af46bad67da667595b1e475a74c12a61e39d333056955c59b847fb5cb5ab70f3ac7faf65a932668fa8a1424a99b2d8084d667512a674cdc96d0d3d87b3cad87,
  0x5256e3e16aa2a1f2d18a8fcf5ce43cd74b4e1305fe3fdda991525a91fad95e2bd822deadb0cd131dce3b4e1305fe872aa2cceb4f61e43e663046b8f8eb35cff9,
  0x56c6bca44d99647d0f35d6612a5acd51135eb72d21e5a9112d6b659a7499996af10135d66578953db046ba1e3d6
      ]) (by decide +kernel))
     )
     (br 127
      (chk 9 5 3 3 5 19 (p512 [
  0x31ece72a673a74639e53216dc231c5e88d2f41f968f2630ee7b518c10f63a85698f354a51acf39c87906874d8c12f4ad17aa339cd7182408f23ba9c9babd26fb,
  0x72a710271b5c266c3152c95a972773da8c43ca32bcc3182c718670a844fc77cd9066b2065394640d066ba1e7ba59c69326a3f93316c6939c73b1456aa57a25b5,
  0x2d5bb8c4fcae54c8610d2d27e5398cd608128d7c01b8431d1561ca4cf21c538fe618569932db58a74e6f65edee13087a9a0d362069f99ea913641a04324cf5a9,
  0x95ac53b4fd648e154c5958ea9d2c31d57708fe7699f0f2d42a5c231b9ca998ac943a6c4a9524a4a99680ad52509ec46a9ca794e9fa6d9257856aa481554a9a53,
  0x8e9304f721e569d2b0b3cb77684a8f6b931c6295a314f235addc2172a9b0caf2dc5a96e73c741ad6e53c448e97396b3c6399ee10fa96ca51a0a7a9a3aad28488,
  0x939c73ae4ee12a87ad475265ae2b6b52bd150ad1e7b0f73049d1d6522a4b5888e72d63a4b487ca4750b9b5c451d6787bd7ccf1ee67c74968cf1dca48e9a26b5b,
  0x2e46318a3ec0c5c98b530bd265ef3f0862baa42d5ee54982a1106af096aa4b92bccf31ab641caca983b23896a84c
      ]) (by decide +kernel))
      (br 115
       (br 125
        (chk 6 3 2 1 4 12 (p512 [
  0x59497b43193419468a9665b5995562255642106c72cc679664dd4e524852940cf611a57ad4a13149494b9caaab349d3c3164cb46a32ce5a818f204d5e33e132f,
  0x129253670b
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 23 (p512 [
  0x92d45f819da2cc5f14e4b7b880a6a8e92284b44c704eb14715994f031d280a8c4be02788c71dd475b358c514e41c0c5a9dcf655c17d6653a02c53b509335d693,
  0xc900d36a781881a12b733d2d0f1bdabc9ea1296a8c78a12819d296b0e5e1e2b94242e5866894e29cd1469929b0bda5bac56e9e8fa5e3a65aa33b9ec98a428e90,
  0x4d51d3c6bf2b47dd63ac32561af9ee7687533e2294cacbd88f95a3e631ee8f95f3c4f795acf1d4d894a027bd9d1f518a315f53dee3fa6c7ba0c61a3c51a9e958,
  0x9728190f40d6e790c73c6b6c9cb467a5276abd364541ac68972f1adcb546172579da81a6e124acafadc9914f033b443d370959cbc958c64ad9352d1e077672ce,
  0x453ceb9ad16be27a79274eb103a5ddc2cd2152e7aa2d7eae52ccf0f14d935518854d478d4566792963c4b77599e9d296afa1c745789ea6b0f4e50333c56b2615,
  0xa386d694977099b594f4f4051f26a948b4ce52917a18b7d9ca529edbd1f5996798bde9628a67d3e56186f70599374b7ba1f354a40c381d465640c5ebde9687cf,
  0x8ceb13a908f298c0eae5144da9675ce553485294f63e554c90b3b89333913675d15e31117216622a28ada7b75584afa8aa59ef2b47e6a4d461acd1198bb49ca7,
  0xf74554f153ada9675cb480c7d464f480a5281a6d2b18a555c2bd59cd44da02818f715b809932d48426cb37bcc69640d4b16681d7e564accd24555759534e4b32,
  0x2046f585922975b33d0e9c8a7819d27b856b3caf0caf740cc74685f18ea5a6264e3e818b57ba6c6796a6491a276072b6188d4251f21d0319e8495e83758eb4c4,
  0x595550de20c91ac8835bc0ca594f95a72f73244acc5
        ]) (by decide +kernel))
       )
       (br 118
        (chk 8 4 3 2 4 18 (p512 [
  0x798d3f7899e4f43d4d761cd52f87a1c2a4a143d662cc78cbccf3590f3c4c93bc819dea70ee77afc61b5cf6166b77587f16b370eecf2132f14e56a5e78a359693,
  0x2f318daef0bf8fab6358deb34d835ab6b328dd62fd2b3246497f5517a5cbc499a5f0f3dadc6b861a0cd75f8659124d8bd2dd5a75252979deb515597a55924bc9,
  0x33425535f86b97f6b4cd3d266a7a5e30e7a9b3ae1e4fd69585111ee8fa636b2237743e9615c6f5dc4fdc32f789ec8e95a649031eeb30ec6b9582f8fa298d6379,
  0x9ba628a89ba7f5f2a5114d6663c4c9adcacba8952d4714da568a8a160c3c5ae6a4265e2a29ab2ceb5a89b30c4d9864aae4e987856b84af26d92cf26a6b9de30d,
  0x2aabd2e44c5616baaa81ad4a1122c926e284b928dc21dcc14551a23450dc484b8448ca66acb037bdc32a74c18e8bf64864d7d7741a6c5a8c94dd6c
        ]) (by decide +kernel))
        (br 142
         (chk 8 5 2 2 5 19 (p512 [
  0x6c91867096e3be6230d8218259b0c598e2468f65bbdd013a6960af9dcb37b93a3d65e60b0d96334ad314af75a4c5b95316a568934e9d64dbd61e809ee57d92cf,
  0xcd964da5e274b34fde28090f4cc6b5b8f540d0113f78a1f2f06b4d8f151adcf62750f75b8448a5278936959c63147bcad4b5b8af9c666bdcf14bcef14b62adcf,
  0xa613f7bd2c7894faca6a45103296655a98266df452dee7a84d48d9ebdc9bd3ed2988b4bdd836b3a478a0274d0ebe304a8d7c4ebc4e38784cd3a57bc4e997b0c4,
  0x719d677a6e978eb788eb0da68a6d6ab71ea7884a5ee7acdd51132a8a534fb48b760a6217d4fcae5b8bd5ad2ce32725a97a9fbc4e940e
         ]) (by decide +kernel))
         (chk 9 5 3 3 6 18 (p512 [
  0x8ca9ad8e395adc3d8d638cea30d6a274b531536658b52f52a870c3a58bf1f4ef38ca70e3ada96c52d4f64bd96931fa53b3e2226ce31372f0b56796e3abde52c9,
  0xca2a4553f4f5554b41d50f3d96e61d6589788957796f17b2d4cc2fcf64dcbcef9a93f18a3b9de81a027ea6ccb12a265524bd5e5ab0c54cc340cf7a589b30c6d3,
  0x48a0680c45291ea84a06758c39a8a788b3d263ac1de56a6e1e6930c43d7b2f699c05372f26e2f49d3aeab1112253ceb8784ed54c58892d43e5e43de27b5bb84a,
  0x14628ca74f65ed73d84d97f0f4fd094b4f532c78a7e8fc452915912df64fd3d6b865becf148881b2ca3568a1a6e1f2f10f5c95226df656b3d0e1eccb3d441a6e,
  0x64bd3145533183438796d3351596cd4408ad7a9d72912d808eb1167887cb4f5101246ef114a413599c3d2d5c89ac3d82cf0795f9822fc6293d46bee0278a1f2f,
  0xb93f4dcfb418fb4b4eb3916a4a8199ecc32dce9418e93ad5475cad9f112124257e1965a27f2d88891978acc3d154bdea25ed72450f7893121e968ea56d642e5f,
  0xed4b106489714e4f157d4b556b67b2029c95ba9b2a4e652406be4c52f4a5229b12299bac7e875cb6be978e95acad6e4fcf753ca7a7e4feb72d47c7dcdcb694e9,
  0x74cdd1f1fa4ea565195e26e48b2d2bd38d7caa6448849334f615e56bd09bb5def291ee2fc5f924e33d9e247d9616a834da1c35e5a9592d748d7245e294cbd860,
  0x9b2067d8eb1c4b74c8fb1037a9d35540a0cb592699a5e4d868a7337759d30f1862c9327596a40e1f2b0c52ceb64ccb36b937167554e522959674cc98a564daee,
  0x5e91afb1ea46b2c65a8c
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_10 : ClosedState 218 (0x2000000000000000000024000009000000000000000000000000000, 0x2000000006000000008200000000000000000) :=
  (br 89
   (br 139
    (chk 9 5 3 3 5 18 (p512 [
  0xe8fa518c333c5b41c0467aed0220256a5e959ac51bad6e1d695a5eb72025da04fe1fcef33d392dc3b576a2afe9c996572de2d996c34bc8296e70c0475b9d26a1,
  0xd2a31763e9dc3d4572be965147d3bb0cea10a5db3c5db1c6aa5e73a72a32bc3e9c27732d32224d1414e73accb0b63e93254c9930d066acac33e565f94b4e5451,
  0x8ea445a97aed5f8b53b4bf33ca587aa64ed5f95c3c543404f52d4eda597f1d4bd764056f17e638c73584d64e9ec051d17d2c82a12eb105178d175ce5ce930e71,
  0x9597eb720293a725e93996a6e17a5ad2ccb3d4749da9ca03534bc18abd2ddd71d82835cad968d7929398ed2c3ad5a809438ed7c2dced75cdde235d1d4046197a,
  0xa6a9bd2f5d92725ebb1d71da293750c4e9432ef2e891e2cd9cea5a87611d73d9c83b8eb4b0c535a3e991cebd2ed230518680a3a9c83cc75d626e61d2c8ebade2,
  0x75693a5a9a21c24957d3d63b4b2235b61951262254fa8307d3851d37ab42fa457a28abd768769c2995dbc49e8c325a9ea64618fe9528dae26eeb5accb8e92708,
  0xaca9769d6e70af7b9aa9397a3565a3dd2b5f8990bda594641bddce23af72572d1ee95afc5e90647a56e761d7c7ea025adce9ca5a5a8fd39ced9599675cdc738c,
  0xb40de992f47b8ee254fec32d86a9da995d8d71ef2b2ee5abf296316a24e9355793528a9ed2e121ab4b9c8992a49d15b2da0ca317a25296af49995a3dee52d1d4,
  0x771fc957ba72c31eeed0c177b547ba6a8897a778ad6ac
    ]) (by decide +kernel))
    (br 151
     (chk 9 5 3 3 4 19 (p512 [
  0xb5381ec7f2d49c56a4e81d54578d50f69d19e49abcea5692298ce5ce53c8db060b75387a72a7b3c4b67298b9ce121e127012467aa78c156d5487922a2af66efb,
  0x52ac9fb39ad905186cba1c3c709da3b4fd8787eb3c5aaf4d596857af487bb4bf404e182aec43d7a2aa42b5526384679267719e70a123ca241833d4e5ab0f244b,
  0x9eaa6a293d5155f01738771fd3f5fcacaf9860f6b73b5394d53754e56212ed3d55f8d8e720a739dca9b3c9b9fc67cacafaa71b4d9053b4f53f413d5b98a9b82a,
  0x8e8935fab43b57e4fced8290546e6ed70b56aa22354b59b8c595e5bdea48e1d378284da6a3f29ca7adec3a5a57c150373ce4769fa3b56a4f5372be9d06ad5d39,
  0xc848578fd434d91549d43adcf60226e3ae713d1fa86225350b68da6dd2385fb2d23674a523549d2bd2d3f51b809963b63b370e7709314d5aa1fb2d2d4e7aa8e7,
  0x11b1368da45010b719e5ba6b01475d276c148182123fa2a869b15e849e
     ]) (by decide +kernel))
     (br 130
      (chk 9 5 3 3 6 21 (p512 [
  0xf65a17ae730e4e1f64b590ad88f833a4ea6b9072907520e9e93a7e7b27abc8eb4fea31d5b874b0c478a7a6e9b49cfb6394f274832258ae7071226969aaf52339,
  0x748349d0f0d29695e08f2be9e939ed3ac314b4eb1ca794f2be4e53e3ac518652d8b432b24f49bc0a8a8ecddce21e749aec30af41a3ae71862bdce75a257a0e92,
  0x3dc744944e9f5e274b0c4d61e2028ea1f4b17ebf9f7033ad3a429dae749a443d89ba4c9b23c34a55d27a8539432750c4aa9ee93ec26cbbc39f73f1d24dcdd9e4,
  0x46cf1ad84ebc4e91d4fe39c5ae3a8d8f71f29c8308ebc4f58d9d67f5b85fb9cb71ce7db14853d473bb5323c48fa6a9ba8a8eb9c46e3e3fadd7a51442a9e4debe,
  0x665a534346e7b1d23a286f593aec8fa7e46d7e1329d3b67a3b8993c49d448ed0ca5fbc526474496bf3f14661cb4789db3d5bb5c3b9063d95e21eb5b9d1b8f877,
  0xeb9d363a466d153d3560230d4b4b4d54192943d2d27a8fc04afa3e80d14f6b70f13aea257e5252c6199e3a53a57d65299b8f14de7e27e67d668a1e2a8d2d4529,
  0x7d534a5013a55b6787d73877224d5265d61ea73cd53d3d87f2f663a6ecf14373a646199e7b4d9274dcc331c26e6a969d652e7ae749c3c50d3d738d58d83ba5a9,
  0xe71e25fb0ca1a4e63a3f2d4fc7398674cdc93a3e9f94f53a28c333c749c214b1fb9cc13dcb4eb9a81e4af7399e604c119f6146cf653c9c93cb67b0124e639435,
  0x14f2fc386b28fa6e88cf463ab63a5865ad9ea9a3f451ce29c953047ad6d4b3ee4e75cd43064ea5ca40c324ebe7b47dce74a869ba7e17e
      ]) (by decide +kernel))
      (br 142
       (chk 9 5 3 3 5 17 (p512 [
  0xabdcaba86afd4419f5d7b96957ea24d499214b756a6c479d6679464d9323ac6356abc7b93aaa95d29ed2679d6930c9d6511b881fa6a53bdc9c9e2afb4a468ae7,
  0x42afa18f7144b53c42f53a7b8ea568513c5226b14387a3e57bac4e8bd7b96a274f7b59e27b2fa315ee789aa5a8b53c53a3c55e9b9c9015a4ed3a53918ab499e9,
  0xa8ab411f78ade9613b4babc3e7a2745c5866297af70bd33e9e53d1f4adef512970f9a85a97a5193226d5b033c480824eaf294060687a7443dd655d0f4dd443c6,
  0x2a488a645fa4cb77b8f7554aa8ca5a9ee57d2e6e1eec520d0118a70df417a857b9522534b4eadc33ca7606067b8318b580d7e968f91fa7d445f4bd1eeb7a591f,
  0xe6e10a7aaa47a85b98c9942a4a9d1eebd7889ea53694fc76aa73128a3f906f11354eb5c809e3375a8f13d46bd4d3731e1ec311b7b94340e1ecf1c25bd5f5aea2,
  0x27687ba9ad6f71292252680a3f554dc15abf768ad708ed3d49d4c8653857af1252a1a6e6a97a4f531afc3c94a7e1db5f98894a627a9da655b8f76b8d7aa84dbd,
  0x9b3d51f1e4eb26
       ]) (by decide +kernel))
       (br 115
        (chk 9 6 4 3 6 18 (p512 [
  0xaaf66a133693c4af0753167292969a29019aa74853b4792562252cfb3ac6917ead214328f2c51c24098a4295b350f73c4aaca5253ad3a9895242c4487bb52691,
  0x7434503011d63d9db0923e52d43498f233d2a9b9ac3c3deae296adab6861eeb73b5434de6226469314ad2f6723b4e119481a028fd542bcf6a11292ba56878a2a,
  0x5b4e950ca780a4d42274bd24c41b0c619466295a9b0c52b4d52e69efb3aca8a2b031026ac0673352be27a4f53a9329e963ad2d4c612093a5a9ea19e4a90b9a8a,
  0x49814e714e90a5492afb3b5031d28f8b59696d29d3b0110940daf3a59e5eab457d9f2baa8e12049b47c33ca781a4e137377bcac41a0293d54ad0d12fcb556986,
  0x6731112a7087b13a9b1dcb56191f49c956a9370fd5f2be9bc0ced11e4dbdca7abea795854b84af10a3b91e70af55a1d3274dd4329c4c44f5873274afe80a2aad,
  0x547c2d65b019e8fb12d1f875ae8959e94f01a281ee991e462a4cd5a5a7a5a412cb68b0198862becf1093629aaaf3dc5a9475128a316025b96b2d4d1515533aa7,
  0x3abfc0dc2ad0abd2d3a1a50331d4b29663d3d277d9ef392be60cea5694b53d370b73a99e9b7bcac3dcadb0cbb9d6938086160696cac5ad8d959d3019b85496f5,
  0x56cfb24e548f75b89bbeced5790918a653a51520642542a8d553628c9d1
        ]) (by decide +kernel))
        (chk 8 5 2 2 4 14 (p512 [
  0xe3dcf51eabf106749eea143d8729135555ae40c5fb5c81cae6e4acd7788bf24a9ba37554ac4acad35d7f295b935253094459e55c4256e67cf46b93767cd61eed,
  0x72ad15a9cbde6e5d853d5aadaa65b2ec3dcfa3dd96a11ea5d9eeb5968e9878ad35ca19d75507977a130f33c5f94274cdc2b57e2850f3adaa679ef2d1de7bc456,
  0xa89ee959ae48bc45aba66e0eb011d63da37550efa9d2cc1cac4dcdca98bd4e5226bbc56e1ed9e31d2530629e7eadc046a96b39136bb7dc442f4c756aaa2124ea,
  0x9d27e93afcf505ad9396a37377db3c7b90140d3249cd72444adae93bf57e2d40795b4ae7e3dcc7a7a0c92a45e215c
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
   (br 152
    (br 115
     (br 83
      (chk 8 5 3 3 5 14 (p512 [
  0xf9486aafcc53463a9923a9a8c94e43ca067fc75468d884a36c97daf44d6bea9a52336af9e27b3ca36236d52e4688eeb733c4458a1b4775b88dd2d455fa65372b,
  0x3d5f8daa4cd911384a921d7e629031c2bf10eb58092206d4bccf64a4ce13b4ff568b53161e951f613651a12c93865e768236c94aafced2b249b16223148ab250,
  0x19a5f98a9309b1ee52b7028d0331a52679a63ad105ca1c93388678f6b9325363f83d8db5f11d43e96adca4eb5b879709dc404fb49a869b94333ce14dea23
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 18 (p512 [
  0x9ad8d1296a320ceb2a21eca3a59513de8b270773c5a25fdde16444f74a44a6b6c754c4a49936c0c7b89168a4ca59467bc2c7f8f1ad848b452652ca3859dd36b7,
  0xa1a64c95498f1d19288a528ecdc8da1295cbd7e9b1864c9421dd4630ca3344ad146993583daa4a37b9063446897e93a5e7b12f81c6c62bad2631480a5ea33ad2,
  0x2912a43ae56a31c772d4afa5e759526698eb915a5c90e4cbec6195a64a544cb454612b2d3dc7baa4c946d2b15350d2bafcd50b22a849ef2904c947572e606236,
  0x639220f121a363165ac73dc9aa3a888de94b0d520f72b12ac31865699e8712243bb43db557213264a16c72366798664aa46a98e66ae4ed5088744480a55031b5,
  0xc8795a7db84d59492b2e5da28c6b18e5fc248198697c6d92324753acc34ac80a1eb50ee68ab4834c8c328cd1186519a2a9256bf1c2769aab93da8421c9919ec9,
  0x78f6a319e9330dee444689462f99e4197f0b4acaca4e959ec24e7b51926fb9686898e629869315a5c97e878daa424cbf7b88714661d451b21e8d8f2937090f4a,
  0xfa2a9390342c955f8eb104f132464a02952f4d10d1a89ef1d51831a065e92a40d5a95afcc54cad4949013fd6a24de22b51d1c3014a5352d3031469c9a2ff2186,
  0x11277a99ee8bafc5e98eb9858893aca5a069798ebf17ab97d809cb6c912670ab4c32e480baccf4a878ae29caf5111e31d68824f4b4bcee4a9a2b925ebf3da8c3,
  0x4750b0dac733c42cfb0e14aa143ba457e930ad64d8e2071d2e539405d61095e98663ae6b631c
      ]) (by decide +kernel))
     )
     (br 135
      (chk 7 3 2 1 5 13 (p512 [
  0x1af4a890a3256a990c95b9863ad7b5f7893355dde679ff1d017a9d306eaffa58b7bfc77969b39875f2ca4ea36a598759a196526eb2bfc33dfa71b0c7fc76a335,
  0xf57a1f64ae7a9cd6d5d55daaac82fd8e66b0e9b2ec10d3661a74c170cbc3ecb57f9864dc384e3baaaeff1fe9bd94c3a8856d9efb3acd59e8d577ca44bcc325e6,
  0x5
      ]) (by decide +kernel))
      (br 155
       (chk 8 4 2 2 4 17 (p512 [
  0xf9da9b6491d286ae3ad033fc709d69b5bca478a3a4d4e13ad966a9871722aa2a122aea2e1d0964a3a9c939424266131533d96575397d88ebb49ca8afb60a372f,
  0x963aed2227f8c31a27ebfced509ae3fc6ac04d71aec35a8f746e3a3b47b9dacf6495f40cbd385014557f351fe6aa3a296ff2867fb3ed68894b2a6aca96ad2fc7,
  0xf7648fb5a8b92f4514c5539aec92ee6aa8ab52cacb8884daa63a25480b844db2542ff065d4d1db899eafa363fd36274bd789c2c315a5c9ae888c333cb72ded55,
  0x564b709b46cc9788f73259f1d132499965e8b2a2aad13665a9c
       ]) (by decide +kernel))
       (br 120
        (chk 8 5 3 3 6 15 (p512 [
  0x59773f5f870afcf7a1ad652d459385aa8a95afcd75dca9aee2e42cc34ac95cf464d0d45978a1a8b2f4d85694e4d93b2515a42ad43ac9fa3697e556a3aa663aed,
  0xd28693ab64fea25f4649f567a98e12575927eacbae2e2565db849ca57175965e1bd3350cc7186719de4f55975885adca73d8b74bcc3b2a148b96e53ad63abd09,
  0xbaaca9d97b24136b770975648a942d325643e91e49a5ec91ee3ad2630d1f170f7648435ba3630d7750d5277a656a1de4da4ac919265b8445c6d3a9924cb0d3b1,
  0x12b659ea872f24e6395b1863e9c2a594bbbd655350d320895196e329230b2b32b1c2266b2bb8b8e12dca709b54ab48bad4568beacb3f456869e9e51b01550d39,
  0x12b17695cfcef065569336bb1a95c5c5da562dd59
        ]) (by decide +kernel))
        (br 125
         (chk 8 5 3 3 5 15 (p512 [
  0x95d8a32ec5e99f8d31a6bd646bd767a31b1b15f5bd8b61e7f012ec43926d7a98bb19e7f976a7126b0c9d5da18c3b24bb3fd27a299518221c93ca99ea735e732f,
  0x9664b5ea64452925290b846a9fc4fc4ad4efac9aa294a6d35538cf3845190e53ab431e2ac94e686ff0b55199e2dabf33cb51464db2470b5eb2ae8cf24c5ec9d0,
  0x64b0ab69996d28aadd95539fadebd236446be3456505c8668f2669b1ad8e7bc2c5db8488a72a79fb3c9f946649965155156ca5ca5351376b6386ba173f4385e9,
  0xb91932906bd934bbd8a363c9d3f27e49cad35dc2779ee871392ee7e7b8f75698213a9135c569965da4c831eea326d920ee4ac9cef70a
         ]) (by decide +kernel))
         (chk 9 4 2 2 6 18 (p512 [
  0x19aa5ea8c9531c519862dcc571a74619c670aa45492a4caec3b92a63a6c8b911656a62f5c6b52a24acad12ac92a46a98ae12eea6384d58b8d5384c74ca85ff2d,
  0xdc42cbf31dc6255762169d2a536ef13f494c585a2ee1648679870114b9c976ef0bed4ca9565ee45d5777b2434aee85af464a562a442cb7a9a8cbf77b556a2b44,
  0xbd2a6ac97b3f3bcf7858ef8b849ea69592b9fc44e145d8628cfd2ecef6a8ef3f5172567e9d6778ef3ae2ed55087542c9590b2557e8896e197113550b1654354b,
  0xa4e4a55f88a3a2a4937badc2fdee62976779214d8d5aa69abbd273de7e51a030b11ea190e6186ba16b5355457684a97ac5708ed5dbfd934b2ba4aea6bb901514,
  0xea6ac6a56ff32b0b3b895a64934abb42e443b5d860937faa6939ddda758ed3dcafcad6f290d776af4264b3af616ef5a8931ae5faa4a11466b97e4dbb4e10bb77,
  0x7a4e56ca4819ef111372b5b90b57cb7ae4b721680a572723a95cfc95a858644436849936772bea94cc747f861a6d0b8e95295b5495adc5bbac9595f26432cb98,
  0xea228ba5eef1454fdc690a12768ed4a8e3549294452f77a6c4fdfa778f7474c13bdaa49cf724e9fa54ef7693f5e849947534fc76ae25eabe3b4f31d3843deae7,
  0x1e4b52a495bb455d45455c651bfc35d863dbdc475ee76c6c8087ba03575667a19ef7a19fe49cb2cd48ba54a9a2b2c8
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 96
     (br 155
      (chk 9 3 2 2 5 18 (p512 [
  0x4b259620b392d2575156c65288bb5362e4930b79cbd4e91da7a94249abd861970944488bfcf57088119e9b04ca6cc55399693126d708d08c93679fe5eabdf72f,
  0x7a474c34868a491dab70fb4acee4aa85935f196509727595a33cc92867ab0ceb5797e3ad6e30cfe08d9cbaccb2fcc919675ad441a8527170f523a95a6aed3fc9,
  0x24d1a4ca85fe46c809518d9d2b50775793249a8465a374361888a0a80a6ceb136959af2917a345371d13695902c35b95350d2d26661d1430dfe54cd74066a96a,
  0x9018ea229b3aea61363597aed122499aeeb25675ba652b72aa958ed2d66a829458085cb56223ad05264bd8e8ed544bd33c65a07050d5319154852665bec658cb,
  0x650ca55ec329e405515154f46864c250150d7fa99118e8f73a44dae4bd23665aa6af618b52534310161926a1ba5ff3507a9fe80a6c35ed6c38e876a0264a5a95,
  0x2c745694f29252a14985467ea5887530bd46ca55eff0cf0e982a22772da679fea6284e994895a6c818e869041d0e528e9c231a229b205723a57a25665d4c74a5,
  0xd92624c813ad2b15e5c9ee76a6d063b4e93dd5a27aaabecf764ca42e5c293a8aa8c445dd1d4c8992351e19240a9c6a8da23cad46932cf4d8d732d2d0ed3dd366,
  0x545011555768670c744
      ]) (by decide +kernel))
      (br 125
       (chk 7 3 2 2 5 14 (p512 [
  0x3a3cb24f60cc5b13d329b2ed4e26ce133cfe08c8295a11b255e2ec1dd9257c9c2da064cc9913c8d8b75f213434d98a9395ea735d2629c6b95a49d0953a4d7b2f,
  0xa68625b535d82554e7b31c538996389e6314d36176d70ee50a9d26ff0ffa5841abcbf7b98e2d6a9b3c7b4d84e49e9f9aaf74985dd9cc793c2c09e810b67b0415,
  0x1394cd6753c909c29ea662e6d711139a78ad325ee53ca42d74f94b1c70846c
       ]) (by decide +kernel))
       (br 80
        (chk 8 3 2 2 4 16 (p512 [
  0x9498bf1765f9dcd131e521aab51749d10b679aa64a545a98a354ee4ac0c53b1e723b5294e5013fc5dbd5320834056ee9514ff3b431e524195e5f98a68a451b05,
  0xfe5faec71c045da029316a6a9da64a0e2e28ac92d5011df2d85a6426a2ddd701b88771762de1e5d2a6618bb7497eeda88551da28a175158462aec5b9866aa44c,
  0x15a85da526abbcf51926abfc3fd1a64cd65a25b2b3accb18665b26be38c4a97e8d3b527170f53bcbb4065e1df6d21e3299f09948f53b497a52c92d52d7f8cb0,
  0x5f8b74265a3bc71cbcc33dc6d33d0b1aac764ca49690f4b4ee4d58e256979ddda33c871ab2d4692b4e4874b50b4bd923244996a9699277344c794bfc5f996619,
  0x109b394e5a9925f9d2773bc8aa1e7486499f396acbc405aa7699f0b1aa33c75adc67a4c76c24ef30e1e858ed0bb76cbd0b
        ]) (by decide +kernel))
        (br 130
         (chk 9 5 3 3 6 19 (p512 [
  0x1404ff354f54c8bd2dc5bbd5013fce93b52235c6b99e809e4912fc6a9ea18d0b47d86834a855264b73fced0897497e7f9da9318a5fa442f90616ee93ba6d1aaf,
  0xb59229d0619276b2cc32dd2640476b245aa0c5ac2c5a9931d4d8e93b45e489749dab7468f521eed3257e9d112758409a2b517a20d8a89112bf4983bad5362f4d,
  0xbf7a9da3a4c5344ed468e13b4f54c8b73fc214995ba6c4197e64a4c6abad4e5ea444c97a648e92027aa7264b3c9ca8aff53a54758c3808cb30e3a3d494c761e3,
  0xa0d0a628308fe81111369a30344a6c5b8bd18a5fadca775a02224cb768b7314d57aa642ddd6809fe7083bb0cd52aa9c9a25f9013acbb2d4858ea8ab74da34628,
  0x9a238906545c285106809922f4f2475fe8f17e418b65da5e23cd54bd262edfe890cb3b9ea539a2384ed2dc87a52889d268ad487976bf1ab0105b9867b3b9a263,
  0x8e8d15aa042a
         ]) (by decide +kernel))
         (br 150
          (chk 7 3 2 2 4 10 (p512 [
  0xe21e9b2edde445d62b61638e02bf13a858bb2bcad2163556e2fd3a9b77b24809ae4a5d27a95a3d470a525a96e9b0b93851a9d17a70ab61e16a56a6c9d38592ff,
  0xc3444b71c64d9aaef4a4f503ccd52f709ab0f1aa5ba5
          ]) (by decide +kernel))
          (chk 9 4 3 2 5 19 (p512 [
  0x8c99cbd177797a8a888b8d0f4acf42bdee252b5618953b65e38dde0f7a5a4acb38e2f350b788a2e32d1d445097b9357684db8dfe4bd177791d3b4ff90d15935f,
  0xabadcc34be533d1868094f7f821eee9394ecf24e5eb0c4d986b799875aaf1d9ed461e45cc0aeabea9e354bfa1a5f291216067e94865bb4efa1d5438ced5a9aa3,
  0xbd64292c758d35c4463a6bcd4ad1fe80a428891b4966b2b23a959fe56ca47aa566b8e18bafe96253334bc61a5e3acef3fe523fe033504daae53bd64280835696,
  0x92a38cf543a6d864047a99e7491a64ce424eed38eaea9cf4aab12425019ed6cada034397c3c93a562046d8e9434ad33948ef384f54065e3542dcff3b4bda889e,
  0xb2ee3b330e1a8a02236733523a65d0dfe40c93d4d4356c9ea661d24194af2b71535e48f5387b4a4cb5a88f16d1aff498f52dc9390e23cc720c955c96e9d0f55b,
  0x305dca5de2dc87809c27aafe5f550166a7354f48ea0c8eb2d4e4d49ec25014d884aec9d2667099e9b13647d512fdeb1d5b89b32c8d32418f5153d554d97616e9,
  0x2d0164bfc69d95a98bd8e8ff9a8ff3a65216c65b844a6127fbb42de3a88a6b011365d9da26ed6ef64903484f54047092b94dad7e26cbb3b4ff404779a780a737,
  0xb2b652b50ee29c9510b1da4eca4b55ba6dde7b986584c38182bc937bad41873550c4ea05ee4ac5d9622ec347602c913a5e8993560223ccb6b9014995a28a9cb,
  0x56c2c99a7e24ceb3c94546953959aeb7222444b7272809da933562e2dcd53b426cf54498b1d4c91d35d2b5e8e922ed51867794ebd256ed9a91d35c20cd75bc0d,
  0x5da4c77b84d51de24cef76a525c93a708ed
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
     (br 138
      (chk 9 4 2 2 4 18 (p512 [
  0xaa6c9aa722dd379496511a831bc932e6419f6b8a8c5d9fd8e3252aa196897b55711929ba67211930126f5f25a7392d39e729bcd44dd5b4d446a5f43b3ca55eff,
  0x86524bc2dc264b681a9d3665cdc94cd70e2aa30f7555d61a9c852f9f8c52e4b0af45ca0480ae25ea545c6022d596991358097a94ab4629aa2b473a8c7f638c94,
  0x534bcef1274bde2aad5e8a19365384ef1e2709de6ad64ed0e119359789f72d0cabc6b25e840bc5db454d45865a7dce67f0b27a26a6a94264aab2f48602385612,
  0x52d2fd02f52a69ba4e39c9bd4d9efb3bd5f291f63ed5e78857bee6a3eea6969571f677a6695a5eaf9c8ef59c78adc61d6777a732d2bc968ef5bd5e863c493adf,
  0x37592f1328134536659f7539b935314f52dcbd30cc9354ef9c841b3cd5081aaa73370e1aa89b5b986bf26e96ad465b242a74f96abebabee864dd43102ed12b3b,
  0x9064c26a654d67a293753cc395abc3252a848cd28dc219295509a33d73cd477896becefa7a563a66697aaeaa9090e74b5367d9d2812067db1c96af47a9f74f0a,
  0x8c91ae2bcbf2866f09584e97689b21247e02a72b2bf30c8da067d86d34536a11d6a32027dd842fca78096fb896f5d52dac92db0d3c2e2acd7c8384d14809f73,
  0x7eed1e22fd7a749df451e23c5010e14a9a29b1929320268a8e7a92880c244da36afa2b9c50a1e9b903324bd73ce443d0331d37809de5646bbbc28572cf24cc37,
  0x8732c7aa9d031e2778791fe5a284b99e93d585014254e9b1697897a809fabb0f23f9965d9033be7a9925a4f54f50d25aca0284a8c7e9ded52b257a
      ]) (by decide +kernel))
      (br 159
       (br 139
        (chk 8 5 3 3 5 16 (p512 [
  0x8d0b49a269625e8899289145762ec5187fa2577875cdc60b654d45110b76118ad533c9badc5bbc5d61ef6d4151f50d693c42e58644d2c61dc6bb19e6abad4339,
  0xf157a12bd38468b3d263b48e9af054dd4623af12fe6ba3b594dc9ea3a9bd7d6e42d531daad35542eb18a5c90551926324629fe7496157972c31eebbaa63a5462,
  0xa59064793257c445fd59475e252cd188a02935d9b480a661c2bb42e5a64a6ecf2a2789ae0430af2e70aa478ab478abc7895a5aa4b2d5d9c652c8296a23ad72d4,
  0xa8692cbca8c75e2384d5475ea4b5febb1e28ea6a1fe4cd3a4cb5c8e8f13a4ff6b94226a3fd3a4f532d7474d74b23a9ac2d864d46b71876a02e112d5650647bc4,
  0x9317f2db0c6ba02928d68e8d7324afa0c3fdae6491d4c95e5096d874b1e266e8aa8a3b0b1274b616e3088cb4ad
        ]) (by decide +kernel))
        (br 133
         (br 73
          (chk 8 4 2 2 4 15 (p512 [
  0x4512bd1f6a5a66a65b4a59da666869955eb3211e2aa8ef7693982882d157b1d20a1dca35e936579da4e56eeb152568adad85fa86abab24dab4bb908c72fe3ae1,
  0x8d8f0516e44535ca9da4e60a1f5453b4a597e61961405aa76e5476c1512871354be229caa2515395456544af4768fb28aaae55322ec7f9da8955d7a0fa668b55,
  0x3ec52ef7274bca5aa66a9119aaa29cddc619aa5b97b5757f938fb97e54325513c64e76aae56d39514e33b52f5b9393
          ]) (by decide +kernel))
          (chk 9 4 3 2 5 17 (p512 [
  0x3d9c4395f211aa9c9c25ec9d7631cf71c2871554399262e4e7b9ed46272ad0ccaf0ae42850c9c873da8e5e66c2433367b1c2eccf354ad1aa83bbace873dd36fb,
  0x273dea69a9a3954c864c849caa3351e27bc74b68c6c8539b0d4d7a2b268cb5271d31d3b60a49cad54c6390ead95b5917656aa7215451d70d2c2e42e52aa2a1c4,
  0x328f69b1227eb0d0ebf096ce5425f89c976ccd662276a6a3a4d12028e8c9256a69a9aa76a342cb875b9216a9865d5db7725a5b47b49c31dde62a8721aca3a3b5,
  0x15a4ca0c54501475214b5467b2426d2c2489424852d51bac5ddd67e9de9b5b86f1b49b638c315a95cb5ee2dc910bd41501bba0cb09c2639aabb1c25d8eb384bb,
  0x4aed1221ced5ecdab7418d53c451a647ea3a97b843445b47d354c9675ea0f36344a326ce3136a79c62f5a28331e0baf1c254dfa26a4186e61d86ee5ee5e41491,
  0x5a672d25ab775e6c6385aa86871ed2754e5a146b731c87136354f143e0c619464db84de404b29ab570bb649e21e2892ed872708761bdc5e89b4386a992a31e27,
  0x7270a025a9e32d41536871de15a8933c95a6a97ad46a99e9a8ef3fdc2a1968475c26f20c9790e1366f70a25e249ced145595357498a83828872bc49d070524ec,
  0x8a68ace17761254b3b8cc5344a9a6cdf050e33bd92828d13796ec71c24099e75880bad6a1768331de23a4ed146359be0a4e52d1e222572629bc565e2836183be,
  0x1764dbbc51c04405067e8fd3aece3245794701938cf35419f5350d465da0d6f2d192176c94c9da708c93b51d16e990f6bd41bc4579
          ]) (by decide +kernel))
         )
         (br 127
          (chk 8 4 2 2 4 13 (p512 [
  0xa2e4c52c2a1b3c5e90135d8a55573119698d35d55336aa955bb85ed551b5f1ae9b8d72c355335452854f539096533cbd2c23d99e80d4ea24d4b39932f48672fb,
  0xbc8d9c94b3b5550cf1ed6e4394f530de76cbc21e5aa294e8ecd56a3144da7253b8ced64aec0df398289cd2c978e163aee5aa894b324ed90a56a115b80abaaaa8,
  0x9ca8b05554c9193212732f0d51b4ed9a8a8c14c99c9012a688d85919691d44476b26434b09b38d925ce5f5b2ca30e22979114bd6b2b1062c38d35e5aa884d9
          ]) (by decide +kernel))
          (br 151
           (chk 9 5 3 3 6 19 (p512 [
  0x2b24889ab01053a1e36c5dbf0e354519376f3249a8a35b98e2f4df5bcd8b0ade2867b0514614e48a2526d57d92d2ce475d27edcc2b4af26d4e5dbecb6b259f39,
  0xdb3c7eaaa768a73b4d738c57b0de21e27e9c67b30d7f2b1ea788bb35d6e5e89b16a8296e2255d5d8e905285aa5ed2b1fa77ec577649112228eb0c78af4d523a8,
  0xe109661ba4ef1de6d051d860a768c5709ed6ebb056a02770fd404af889aa56a12a77d87d9fb014742b5f6c94d98641464a035b51850ba434449d9d0e578aefb5,
  0xced5f8de991e21e243bb4c55f8dee13d9113c4385e237dcd096184b1a22354ca37d911474d530ced18e15257a0b115e9866aa24414bd3b9ae7b4990556509354,
  0x74cc48a035b46cf636addc29b2223b4137897e46cc538d9218f1b8e85496d1b6bb0c6a52d495e2748e94485395e3bbc4ed1e271e0cef1e237a12bd1da77ae63b,
  0x3057d90504cef5fa9c82a1c1ec870b6c152ab52bd4e8931d921aaa71ac63cccc6b375b0c9af97e1acf529c271b5b8c92b455cc52e51d538ee7b23a929de638a,
  0xb2e10a735eaa84ab2c93d84056a76a4cb71c28297a5b8c976882cd52d405025a9eeb6a31615b97a2d35513d5156e7493d4d6c30535636e323a4d4e3476028482,
  0x1dac94143564e6b8d50b54f5926a97e2f513115396116b1157bec1ab01425262aa84a
           ]) (by decide +kernel))
           (chk 9 5 3 3 6 18 (p512 [
  0xf35748a9c05353d54e4ddf739828f517664cf5251f65cc447a94e54cd556853bed7335708e924e7aaed372b52b325da4052b46c385ea748e968a73053263acf,
  0xc9528461c9d1f096beca35a98e1d2eb5bc0463863cd4de254d13d6e65742dc3d36e1c7da56ee1067ac9ea6bb202c9096cd55950893ddd2d2e693a6f531973d7,
  0x36a7b5525a9ea4e2deb6d71ea3d5c26a884b846bba4db35145565e2514d72247b9132546ea23b5753de4227b59a1c76bec31ee25b012ec80d7df62eeadbed924,
  0x6aac9cd774878a25ea26e6f051926b8c52f49d415e2819eae11e29b97e17e6bc9d3d4de0a494d73dc709b66aed1321c2f1415ae47e6e16def1da98ed2365464a,
  0xdacef535e0a3dd9252e5a3dcd75f9ee6a24a5a9d28297f111d22fcc93dcd416abb9a992a112746e6a9d7682450e7b9ae44976bd1b449d0e3b9c66b85855b2a57,
  0xd415db5f2363d67a8f98b52e5a52c7e9935535c26d8a74aec24599789fa0695c97ef13dcd73d91249dd35988905284b52fcb91113d4c538cd782aec0de7721c5,
  0x3d544315d6749df4599a063c5ee9b125a8ab2959aae30ef909c6999eea311bbd9d62b2eb46d119b91b52ca33ae4215151536f13de4a938e8f12fd2b1d63ad471,
  0x6d4ad362575552c78cb5d66455d203454f52d1ae81ddc88a02d51d66b8b0b5e5a406368d82890a349d17ecdccc9134e95a7a9b95d4ad250d2a2c8475d454e287,
  0x40dc29b2aa9b9e246d922fd376a976177111266d3ac5db2aed4c83d4799eaa264c8476c9475ad33770c741ae5a9eeb681a36959013dcf12444f55b64a0268a24,
  0x1c2c92d503296ad926eb1271b0895e9c23bd92bb25a
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 173
        (br 162
         (chk 8 4 2 2 5 19 (p512 [
  0xf75cd4579ee6795395a6a99bfc95911969053259e42dd64052b0a35699288cb505739795bc19f274cd4675daf3625692e3d6fa58e7176eb9a864b0d533aebf17,
  0x3c49d8667c7ea7051995464e9292233d765699295bb414701b9ace0ad80a12e72865a4e575828f77d8a8c051b49ebe564fb4459257e6633ced39cb3c7d6f3bd5,
  0xfd3eeaa17ae326cfb29ccf648890bb17c8e75adddf112ce8d8cf649769ea662cf27ac957b58679dc6199ec92ce99d56be49d0b63873abe5e6a26365b2724e96d,
  0x7d8c755d325e89b28d9ec91c62be46ad4af25ab938cee57ea62d48dbacfb16acf9c82656f533ed7654cbb30c52d7271c04
         ]) (by decide +kernel))
         (br 139
          (chk 7 5 3 2 5 14 (p512 [
  0xb5d99294a6b430f752e228085cc04c34adce3b4d55083ba8cbb648f51cf511ae9d8289352c968de49a96a3312a9adce729673abdd630ceb2572d414bb3259f3d,
  0xed354cd26eb26a6b90b5ba564b5335785e9c25be6c26a6f2df364b24d762566b8bbb8ac22ef9b52d5f99cb5124b480ace82976579332747c96ccd9f5154c8594,
  0x88a56b8a16324bb1d2c324ec2aecb44acd72dc356e2acaee5a2d4e79a8d72
          ]) (by decide +kernel))
          (br 154
           (chk 8 4 2 2 5 16 (p512 [
  0xfaee63aedf63ec832bcff3b56ab9099a3e7731eaa2a270bed5a13c7720d9295a9ca1943aa95380a562f4738e73a65acc8774ea8cd72eca793828e02e78f9deeb,
  0x291f2de4ed4d43b3863cb4ff2733354c9c9365dd0edad115a749013ee9e4067a29efba892968c2418ead949c25d8bb31df682bd42724e45e61c05ce5d873abc7,
  0x404af31cbb073a0a75405522db055d880b9d5ee93843096715f24abdf63ee022a2fb66843aecb7aa30170ab4859368
           ]) (by decide +kernel))
           (br 158
            (chk 8 4 3 2 4 14 (p512 [
  0x6dce5b98677101739765bd4c769eb2b97b3ca18918d93aaf93346ca72759e30c689f6cf3ac5199e3accf3ba7551bd8a198b391ce6bcb496a1e71a748dd46a705,
  0xc816a9397aa2fb30d7b111e2848f139e227fa1eed1f63bd6e25680b9d5388bac958ff53d935ed2b43d279482d5a26494e57e66774ae2243cbb324be94eaf884a,
  0xd7132af90e87a54315c2ef6487faecc35ecbc5b9faa891ba99de354c51729529c6198a9d708e11ff931cf510c93d8d14dadc96a42acaa293af8b8b249d314d14,
  0x4ac84ac23d6b246d614b5396a8
            ]) (by decide +kernel))
            (chk 9 7 4 4 5 16 (p512 [
  0x3cc35d99227559385519292754653532ce33cb787aaf398287a905679df292430b7690f3245aab4d12026896fb0cb496a522eea6998e763b3e5e18ec9ca5ff43,
  0x4ecf0f53ed3a1525e94f4faca5ec782ce49c8ef5b97657cfb679926195333ceb0a3a9a4af712675bbc3260292a53578595f495292ca565512ee4a94d9c30e026,
  0x274691f67f9cecd3d65e888a9b1f1b17a9d488a32dca71d21871bbdc9c5bc3d67aca245b97a2a4bd4a8b3add3a13a5196a61976a124e957a9677d8a32751b3ed,
  0x22244706c916a879cebd25a7d9674aeaa1ea7ea6d61a9b3e5e1ce7da97113549992987a2264b3dfe2f453b9d335d51b127acaceb5adc5494e5eb1e649fe54d7b,
  0x126f367da1ecf948789c6c32b2471925aa0d4b14b3c616eb3ec649f6cf888bd24e95b5467867bdd016a9d75915954d72688f162c4493ca5ce4b4788f1739f711,
  0x33bd6b7587f8de969f615b775ae1f2933661a0a95a235f17194a5664a0b4f679013eccf97ccc29f73b89f660c3ea64cf1f67794b3edee57b54ebac90b18e16b5,
  0x3bc80b24d523e93d64bd0d7406beacc14b3ac261a564aeb228ebe77c4415aefaba4e2dcd7b39674adce44529afbac43e5aaa92b296c3192ff8889
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 103
         (br 175
          (chk 9 6 4 3 5 19 (p512 [
  0x6cee43dce9b9a84dcdd271374dade6617288a6ccb16e9bbac73a3aacda5279e8eb26a97a3696a852732493b9d5e26b0f4dc4ccb7879929b27a998a19bb2d4f2b,
  0x2c7dc0c11afb549965ba85260e190a4afb419014b44e9dc3c93a9508124a34a0df620596af2dd3624c7921c43ad4af51b24849d642636938c32b5033ac2a70f4,
  0x9b46890d0d354cc65d44a1c6e1f1d13a3d87b2184650d330ef37076d8509b39fa50a4b45326879433d5391e3852923d331dc44636998eea710e7d9da21c7d56b,
  0x57266ab446da380abc406f699a36b74d8f551cbc2e5860a33591f37758445219bad5962bcb5418f73ad1b0ff54c15363acd11d680b9c80a5270c1473d4480a0a,
  0x66626b2d49521a1880a43433fc8d9ff332cf294dc3c46d4e3597a5783d96e778191b2e50f61880ad4b91c2809daad11180abd9632c969353b4c387ae41da8723,
  0xb1f7374f60299c4440dd629df63ecbd9f6771fd362f4af5fc8f17a9316b9b9f63ece72a6aa9b28c7f96b9bb2c65cb55b29061c6ea69e815a5aa4ece9396e61d4,
  0xa32753c7754d430a17496a68cb43baa69bcf603050eb1d6cb808e139cb55690539c419aa569cf6b3f64e1cead9284697ae7354e18dcd47da4e759360c665c9d1,
  0x4b5372a2929f69e8b99
          ]) (by decide +kernel))
          (br 155
           (chk 9 4 3 2 5 19 (p512 [
  0x709356a12938a164d4c88aa6b5cad4ecb0bd424b7b5a3a54e863d5019c8a70ad5092af51cea9b453626c949c2ad1531d658a73fc3dd524ab2d925acfd32e5ea3,
  0x5484d74a8bdc64a124e9355a9867bd9c2b4f7bdd4c2a2b5379871725e46986a14984a9525acac5ac74c9479294bd6b19b648319dc8f24d6a1e4d38d69924d5b6,
  0x539394ea124d4e74e54341a3ab9139bdabc404ff509a2b70af406f6c92da7fbf5375326a4aa867d91d8288d2659220a64abc7f15e6188d5c9dcf74d9732d661d,
  0xa02834e466b9c63c14b70b7979ff0f11a7f90263ab22a51b8093ac94d8234c7b3c3cc93ae56a71393dd0f94a5a0af53ded265ac5323d2729c5ece5d69598630e,
  0xaa8a870f10a68c1463857a0a4f3351d7aa756e2b2af15950a427f91b56602ad64a6c2bc2de1ca19a65216d1b2f6af498b559d6b272a1a0dd6234b92049325234,
  0x6228326aa1c7494a23335c888b9d33264933f44d5ce37a663de3a43d02b91fe99a1ec3548834ad090cca13ec13f06499ce95b355e12b94bd4eb404ff0ed4a6a,
  0xd9512751b1aa8eaf48babdd661a4c50adc15a66404e98d92d4cc931ddf62b56d75a3c475299a8ed202a7cd473c452914394a22ff1ce94a727f8ff7e92d3dcfb2,
  0x12b22e60df6285868315a509113de665554f8
           ]) (by decide +kernel))
           (br 135
            (chk 8 3 2 1 5 15 (p512 [
  0xea532f2a695a76722ecb727273a03353fc29cb7a99ff1d12d80aceb7cbe860d15b9ce7f8d14845b334ad2a4c953d4d2b9e9554a431cb3a6b6bbbd44bbcf6669b,
  0x75312f5d9f646ed3430ef3d26a5465333508a8a867765849e675142497c6ca9cf54353a4c21280cbc545295c9cf2b1a22e52a76c7c4bd7266a9ea64ad1f20a8,
  0xa62598662d1d3ad064bdf665d0c21442ad51a4c95125693d4ccb4bd333d94326a94bed5341a9c5d8b50dcb723a74a02772a64cd2fb3b2efb2a3031f6eb5683b9,
  0x106a12a441a1d275dd4c5c8aacbd2b0a9c9cfe43d451b5d8e93d4eb5bce41854b66a8eaed6ba896f33041b0a75aecfb30ce7a9cf421e
            ]) (by decide +kernel))
            (br 125
             (chk 8 5 3 3 4 15 (p512 [
  0x2a3699b279b57857a127084f4d9a15ed334e50f675dcbca1a424d543286932a73d2249b109a2c0440526266c92e536ad2369a9fa4e8b695ea93f535b4ce65ea7,
  0x7b269aa16129486ce63aed0346e9e7fd0c579369c888a6a5de527740e9e7f864ade88a6a9b2222ec4b94d3d8f3311b80992665835697a4cc8710eb94d89b39ca,
  0xa998e1a31154cb6c6cb6c86722a72d484ff9ea1619a9b1ec9322243acec9aec2b9a9510ff31ef63daa7392a73d94d3c4
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 18 (p512 [
  0x597a6a8eb3de6b2d958833450114675b9d4eb5136958959fe9b24e5a4844da37554154e554aad4c9ca6a9e91737a5ea1e1c9c9394f47688f35a990997dcd96c9,
  0xc39cf793a3f2d9a91730b2d554e73ae7a146e720cf51470b1871b2ee9e344c324c688eb4d4f796a0e861397a9294d55596a0e660872b4a3b5b9c56bd65e30cb,
  0x9492b45f3618f292bca714f45dea68e6e0a83998ed20256b9ca1a8a82977354ad4a6739b1dabb1372b97a8482a165e9fe73896a73053b51da28d12b4759a3052,
  0x3fc949ab4f176859d7430b96a90140e6ae70832bc9d2c2a1a9e95748b72bd4e49d4f7ac1672206c329c5c9da80a6c42e4e354e128b933aecea7cb65651470a42,
  0xca9c9cb9d151b9a91b54c8da8abb50ca9a8675a06838285d8ff56a03351fe75cf459f0e93973b5b368dd3c3d6522ed0b709274060a2ee6a75d0e5a4a4d546d17,
  0xf3b5d22a7731c33d658e96884cd46548d123d0646e3ae95e840a0d114745b94ef523acb4e85ea0c408e3394045db2cf529d2b0520685a022b5179ea8a5ad0b54,
  0xae9e93a573d2a68d8b995857b560275895d3e073917225a9b1ee02768d584cbc3dc8f1a2eb519863452628d932d6f746ceb3b537431724d52f848eb80a9c4688,
  0x34aea25ae5b4f0ad749a23de562e603532569389b1464daab532565ad53aa91db4d3c7e3b52754eba3445ca0353080dcd099a9358ed3d1b450835e9532029ad,
  0x1273dd
             ]) (by decide +kernel))
            )
           )
          )
         )
         (br 161
          (chk 7 5 2 2 5 14 (p512 [
  0x448a022a254a9e3a246be23a80a046aaae771ceb5aa62f43d365dadc20cae258fa47936ab95ea99deb392d54d1f3bcababcbf43835967314ef2ee9643d5d6f0b,
  0xc97e2e5da9b1f68095918d534e6522529c98c9094f5f5ae3aa32729ba5a556521012fd027698e3aaf16b538fe29d068f8d647425aa73747d46252809075f57cd,
  0x11d4a503121afafab5b56539294852dc7afc5
          ]) (by decide +kernel))
          (br 133
           (chk 8 5 2 2 5 14 (p512 [
  0x8bc57a829ce808bd2dd054e95947d5e17aa893b275bc92adb17a98ad554bb0f15eab282cb51d47d2520a1ace6ae1765fd45357699b2fc5aa0a5faf45fbb66745,
  0x96b7046a2f05a5a3e4a56abd19ba5b9c5accd5e38ce914b5195ea9bc466cdea5adc809015cb9ea33917e54448ac327829011475326caf739aa39d052fddb3508,
  0x2ad117969aa76896a0a1f15d6e6b88296b57578bb68c4aa0a57c5d57a897f3307d2d47f5b9ce39cab976cd9ceb75194b39c5196a992b57a414b92d414278d5e,
  0x2fcb92bc828b6b156e4aaec77b5cd5151828c5414b55daf4739c26a8d75ed542dd7a136b777a
           ]) (by decide +kernel))
           (chk 9 5 3 2 5 18 (p512 [
  0xfc54932ab9bd762a6470d66f5181f57d268d0fe23462bc4b549cdd6e1aa738e79ca8c218816a9daaf13370aec768a36a94b314ed3551ab70ad46a7273a4d4317,
  0x78b52fe18b1d244e13b4de739aea31e25a88eaa648c14f15e9daaf23a7891d1daf123a5ead696bb498d538cd70bd5148abc9332263af111d4498a569aab50fe1,
  0xa3378e10d12b672bd11f4cd7a768bd2a60abb32c2ed7a6aad50e16abd4249cae5ce21c8339ca316a82aa65db5441946415aa7684373a344790e5e9aa519ce995,
  0xb2e29c29ed6f53a4d7498d517c7aa4c6b2ee96ad7394dcdc779033bebf3394adc7086aa3499518bd35465aa49d1e20d5629734b133535d8f14dc1d51b2d35672,
  0xc80a7278a6c93a5a4056b0b35f2152646d2d4dc166e35c2aa49a46ae14375879ae55d761c64da135f54cf59583cdee4f3d544878c57392db5ce41fce753abe35,
  0x5a972155c95880caebf11414af8ef279e866c9cbb39c95c74669768ec168a4b4a8d2d2b54caba4e335cf119c96717ec7a5663d2b939df5f9990f2d4f12027aa8,
  0x243592b53ade8fa34438a76299a939ad142a4b6474fe08317ca51d2aa224de362d4b925282cb5464ad01252aca5620a93a9cdd5e52d274acaf9ace4829762beb,
  0x1b9b92960d532032b2bf1d9e8a989396a528ed7d2b9aabc47d058089d6898a17e62c053256a565e89d15f5f92b5a92b40d8a8d18a46e6e998e868ad4c54992b4,
  0x2aa93d7d532b5473d0fe82a5220b014a4ad51cb426cfe41a3e12b92ad70f46d1f2d7372be95a6f535388ea6f4b49d1f518d121e8db1527350ad49894cb51d23b,
  0x11b484aaaa72908daa48726d1a5697a22282d44cd2e4ad419530cc5de96566be7b26e848ee81a3e8318a56a4d4e4750168d03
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
private theorem sub_11 : ClosedState 218 (0x2000000000000000000006000009000000008000000000000000000, 0x2020000006000000000000000000000000000) :=
  (br 142
   (br 130
    (chk 6 4 3 2 5 12 (p512 [
  0x80a9ac50f7b6a02bf28662cf129a26c9d78a0d013ad7e50c4ea6dd33313fa1aaa8f8c538ce929f3347c759ce62d0edb294e423ce95ad572ae60a2f4399a72cb
    ]) (by decide +kernel))
    (chk 9 5 3 3 5 20 (p512 [
  0x91865ca32748c32dc5ba6cc924d7f3322e99d4474ce53a156850c38ba9e13b334852b268eb22cf22e67e15f3f49afc77a56ad19e9fc7c7497e2ac8d5ca3d7af1,
  0x4648ab4e99c931132359ee4d8f757ad4649cea6ab65632cab31ce732410caf5f946b5a1865bdca319265ab4ed061bdd6a2ea6ab91da793a51a08fdb62ea6afce,
  0x66993074d8af13f9099a7ba6c809d681a2c9362b9c5497229f3333d4d4c473bdc2e49b5f9c73f2bc26e7e57c856a4845b99663994e926291568b924257ad47b9,
  0x17e64a8aaf0e33bd7e64901324efa2cfc3bccf64aae435520e55851ae5012031f568a3147033ac55bdd1e52c39a96a199a908b751ae466ba4679d256a0c75c7c,
  0xceb2e2cd8c9513356a205d23acb89d75129ea3a7f015357e4fd71286b399aace045c997519a8e940e5652cbf167464c9778c97fcce5220e99a8e7922d2b324b5,
  0x5e629ca0c769d690992a3838eb3b4c94a63e384b91d2bf404c9a18d747c7bae4c9405563dca30ebb3a863dcc1484d7316da831564fdee94ae457c056b4b13f52,
  0xbd4f41ae6498a32e4c3769674fd7381a027589ca9ac54d49ca6b1918a9ad9c40526618af30cbfa7ccdae08b7b8a6bde7ebf32494a02649c34f1c264dcd362bc3,
  0x8650dd6bf28a7789896b5bbbc94c1c81acee39f84a4ed38572749df3fa79518f95140c71a3f3f20663a3e8e4fe8626a3bb549a9ee7f9d2bd3145c9dead3ca8c5,
  0x8b89491ef73bd524a526cb1d26297265d0c30260cfec69594f45d472f4ed14fbabbc4d91776997519994d53cc929abd17b513bce38185e92b9f91ef741d03a2a,
  0x12920d733f83b0cef0c36b95aab15a9317233d06549de9b1d629f31514917789b5cb3453d3f51cc19ab22b29113068ae928e998b5bdce9
    ]) (by decide +kernel))
   )
   (br 149
    (br 113
     (chk 7 4 2 2 6 15 (p512 [
  0x13f4fb6692d58c6698274987477f8e93341fe41969f6956baac30cc1558ab569529129e619d2989225fadc445867f8c33e4bfa39aeab8fd404ff465aa4656eaf,
  0x1d24a8fb668c36bad4649aead1aa3f4419328bbc5194b5863daa48ca8e96bfc8b8cd4840f93ab5619f29f1013c6c64591
     ]) (by decide +kernel))
     (chk 9 4 2 2 5 17 (p512 [
  0xa915486da8c85718fa3ad6acdb5e247cbd4a5733f0c57881d88a8b4cdfa2f67e80cb5861529b094b25362ba0c8b3ecf626c30d728b116769d3191367bcb56ebf,
  0x73531325e8649fa7cd9d5758cff55cccb3a42c396b5c419633c446a6c4cde28ca748092a1328097d42478f15ca2c7c8a7d14a2a42694bde25b4cb44632af28a4,
  0x731fe1f93323c8ba194f2e4e6ad55bec51d39265920bd7d99273459294d88c9727d9442d2f73a6327d8e7335583a5db19619393ec4c93e5e8fd3ed562a2ab9aa,
  0xa024dab51eab08d2f572306664f95a33456a6cff418669ff4311a67a6d8e1734f26c39e42ac9ee19e179fa0d5e17c8b3352128e7b9ff3309122daa608912357a,
  0x21cdef2d6590339cf1186669213365acb0e6ad12d54cc3534e681ae63e30c911971954d0339c2fa624669e3b4f93a586578e77fa548c8f22a49b81bdc2347f5c,
  0x6314cf2ae7c8e6cb1f2c3accb4ac901908fd668f11e2951daa9748ed1b478c04e95684b5aa94ae5ee0e96195ef11d3191e2aad5ccd28ef71db17117b399a2e64,
  0xf592c31861eeb930c61a74790cf25ec325ef9a2972af788f73246499e61a0678cc63266b2c629211aa8aae59e51d212e45ccc4cd659553348f17a54bf4f14858,
  0xc55341d47b3dd06cf0cf32519669ff29578749ef1920274b9c54dce64ca56e9b25e56c90bfd037498a2025ccbc4ca225eab62f42e57a5a95f35a2911acba5e23,
  0x2dc2355a5c8a92b45cccc739e256a0d9e1aa
     ]) (by decide +kernel))
    )
    (br 143
     (chk 9 4 2 2 5 19 (p512 [
  0x34bd0557a442f4c31871919a4ab2672182c3979570bd21ccd9cc65514166a20cef1867797b3920260aa33515a5cd1c1cd3671d4e5a2c72d46496b0c64b8d56d7,
  0xd8ed1dd172aa9c8cfb9a86eb30d031395448d7587323d0355ab57ab9192335ce81a8a7084a59a70a9afd3ac709d7033c9191c303608872dc648ed3ae32c3252e,
  0xac5f9ce39dd2ab9e23865a3b45a8825fc0c73568789ab573a4678e17e9da739d2810d2769d2c320654add062a69b156a340c184eb1d875b3ced384ee8196e833,
  0x3255641c5bd14c30de7771abc8caaa788a395a809ce67ad461aac3bafc5697e62af65a38cef948ad3bc7719e629865e87e7238c71bbcc30c52f47733d071757b,
  0x262a0d7a16e6d31c7764b0c2b5294bdc266896a0b17335061fa709f2a2c5c4199262cfc1dd0662af58628e78a0a94d4c3b87b9f9de834d877a029526d53196c3,
  0xb38d56cd32a468f9464ca4fdd26553a3354b4648cba6723e4e9305051fa4d4ee63cb6024d54712a67c5ce917e7e9da74cfc889d2a90809965a774188f2fcc515,
  0x4a6c6097a2559280aac21d6e5f98e2aeb733ce9418b52b4e63785bbbc7c9fa7399e652524c99ee9518bf325c6132ad2a5962552d3bd7a40496a32cb1d21b4e69,
  0x969fa94ab496a52a90819fa94b2d5a40cbf20d2d5
     ]) (by decide +kernel))
     (br 139
      (chk 9 4 2 2 4 17 (p512 [
  0x8c0432547a1a322a7434b5730936d419de80abd26bf2324668eada2aa996d3aca19d7394566a167518f2eb17ec30ad27dd7539692d9489526ae92fc80b367ee3,
  0x3ab9c05863f49140448ae43b07c8d1068293261a02cb43828f8b0ed29b3ae6c35b84d485b6d1cb9405074585e9468ab247ba4470a0c709fa82a32cb252ef28a9,
  0x564cc9ca8f2d15e619c31965a3ca1933969616ac988a8bc5c3435195e3f53f06d45481b6b24911ee7ea54b91354a54ba1a0e164954d4cb325525a8915ca0c999,
  0x515865799a3b5c21ee57ad745232e1828e12e470ca43de8e9a9de7928a70bf65acb0814c478a5ae120eeb5195e4585ca8d053a53314682d0d8617258d5b433ad,
  0x2b4c70be419d23158663a4c9f8f2106a1ae475b16623acad2e65a4652d2b4c994a8c419161e5192849f498568954fa02793dd4616a78a32b91d69555bbca2929,
  0x2b64a9595c929748f13a5054a50ac3
      ]) (by decide +kernel))
      (br 151
       (chk 9 4 2 2 5 17 (p512 [
  0xb2664d9e4fd2c72956854c64bf11660a5a3b56c96b2cfb5c89f0f64f9cc809014fa4d5e3249b0cb4c97a772969686e8ca7d295a894ce52d0bd4fa5a94b0e0ad7,
  0xe4328f650c3f2d1722b5aa4f9e498bdc4895a64ece4468e7baf546fb2323d9927d9164649d4844d9114652d6193461a66fd0fbaa96330d8b295484f9264cb2c9,
  0x82a027cb844d1eec3115709867bae65a29ae11eec34c6520374a586999dd5ecb15551dc215ccfa193e2f4af27cff4988095aa3d0d1612c8719e3995f334d8e14,
  0x12b4327e9326d5e30d21186912b422a989e52256a8d72bf20a44466ce5454e92146498b04cd1e28c99a9d268bf304a19de50e4281cc470b34f2286a389fb58f2,
  0xa028887eb241dc049161901709013bd4f1de7e9c261d0c6b518385051ed936d10590c045b98680982914d8c93f49140480a064895a870be571464690e7b4a973,
  0x1245724a5052bcad33dd23f495648e980d0c21d03078ae54599add361113cbc42b5c24868b2d0e16393125ae15e92d3859b195193f1e4c549bbc253552c71977,
  0xc35b4b715e619dc628e65c95a29a2ca319282c0c568f73f68e354e
       ]) (by decide +kernel))
       (br 148
        (chk 9 3 2 2 6 17 (p512 [
  0x1a42ff19a98d0cc3718315dee14c596c9126578e6638aaa5b210b943afdc226a753f4ef1967b95e6f3fd921536731d86157659735331d562cec332461af56ad7,
  0xe4ff2327d8ad5ea0b43aa8abd0c3bbfd4f14b41b849fa72aab0d5e91232ad98e13673bfc51bf58a3f44b686419fb6d5f8e14c5032ac818b74d46f99a6dde4645,
  0xbf2f5ee315964444d9423fd03559e43edaaf75c8d5414bd60866a0ee7414c31f682bdc82b0672232cd16e9b3fc818ff998ab2b6bdb19e45eb055a3ac5eb8475a,
  0xbfd594c466a633fad8b7778cd658a113f1dd06ff32d5e485310c2bd1824cd037fa35724fc8cccd0320e90a9eac8ab99d55c2ad22a384a1b6ab62f4bf20ca13c8,
  0x9596589b38ccb1aa6296aa119e5ebfc5797a67bac459053a4c59fa66c30f77d86a9b49d4d8cb3b8bd838771373f41dceb941ce44859a242bd314b77f8509828a,
  0x32d2d2fcb913a3a9328b29f5340c969f6ef0ef3aeda5c9fe1f6773be328196f331de7d9d231cbd479053ece93bd42132cd40cc362
        ]) (by decide +kernel))
        (br 138
         (chk 9 4 2 2 5 18 (p512 [
  0x8b24759ae6698651af4b399af94a907325893e4e155c61932788c35599e70cfeb24fc6b9717c9e209a8b75d1c2e375a3a7f5328e9fcd4655714d6eab0d657f2d,
  0x4b92868e584f99a8ef59d333e6a62cb31284e13e67e3356718a4c55a32cf93fcfb63d1c759ff351de51cff4fd4c326ca59535b08c8886cd509c33f5188d2e47,
  0x87a38a6a336154c7095a17e8327cad5ec86aa146c523278b8c629c69516d255e28cafd9251ce73ec565f68ccc474b0260cd45e993559ccfc17afb39ce13e5952,
  0x838accc5f6186499f7315f8e93fc15ad52f66290bec0ea56cc68ef113578b2555a1a2c53632262fb0e96be6b1939d221d519262fb262e34f84c54d838f97de45,
  0x86a97b1939d5a3c593350cb77a8e7f9212fc5ecc5397d992c11f6a39ce7787dce5191f63b593213a47da32bf9987797f19565539aabc555ae478f12f4ad4e4e7,
  0x17d326ab214643c4f9a6d8c6b93e39d9261dda1561386ba0cfb4fa07470b9b2afa64d0d7b3123240e86262ab156bd076bfa38b932ce34f
         ]) (by decide +kernel))
         (br 144
          (chk 9 3 2 2 4 17 (p512 [
  0x255a955f87939ca690a5697f557daf470ab27585c8ed5e9e66238e723027da324d4b432d5a628755792a5c94f534eb559e420cc35e8fb2d69a51dd664d5666d7,
  0xfb66987051fe5b8e96195e990f13ed3282a7c4d986a38c34faadc73f18627d8a28d3919a45a7d72648eb11aa331d5a04da3a7e3acc9b690a831aab90af419923,
  0x590ad7fa354319a67ba54640451a86ad3a456686ef558c52b5472b680906ff165779ce7fb3488aa64050751d7e569feaf499554e4ed20eff22276ba5860bf2bc,
  0x53657ccc98d0d92790b9839d29692d4e427e0f570af354e162994e9a1b9cac8cf41a6619e834cc25b337b9ded52671128ee11c267b25363ec1edc23353988992,
  0xc5572a82957472af4364934aa9473bdd6404e95c9fe0b74592a3fcea63d1d01968e13b495406623fc5ca627fccd2d56860b84ab284ad1deed4153e4c47f856cc,
  0xea39862fd056a8cf2b3554c8bf3dd391866297e8b2b2a398a3be66af15661a032d3a8c1314bf10e82b0c5550a9919674b3d06444ed22276ccd434153e19a7fd4,
  0x12d15a7fccc828b3bc4ff41e5a4b50560d1c41cc1a3a86c920a7dce4404ff41cc7a38709ab2d28e3be0e67abcabd3666535599cd5441d433be67812a
          ]) (by decide +kernel))
          (br 140
           (chk 9 5 3 3 6 20 (p512 [
  0x62ab4b15aff4c4cd19abf13e4d5061f6409ee77a54c551956b91ee7fb0c20e8e7b9ded75e8fb35c50dfe793acef28ecd05e972c57d99677a8c2f68e77afdc32d,
  0x9caaa7e5b9fe1ff4727e77a0c98ab5aa468f79a93550dcf95438d528a7fbecabb2d9e1ae2d59b4752d3f19632d3e6b94755d3f66cd4d51aa7fab46b99677b255,
  0x72334f723c371e66227c20cef49af45eb245e9ee43b0c2fcf2e11f67b965989d6ab99b5c64aaa1fec9478f2314b77385ba2c811dcef6a8c73bc9f0ad6a93e793,
  0x881235d27193178cd54dad93951c9f2965691a6693f3527251cb73de669a902bd0ad9a93ea3d5c9c8792bcc19aa457238545324ab99b354c5974307bda4c1b69,
  0xc5a69682a8ee1abccc6499e5b96551d8a5f9711c347326660f72fecaa6cc53f4e46798a568b5d960e30ceb5f8989e58f244ff7d90773e8d2a51c6498630d1e7d,
  0x5a457251cf13dd9633ca590a3566aa3a0ca3a6a9b172568e6ab1721dd9a70a8c5e9aa70a4df615f555148f1925c982579d735778ef1de88a8ecd19a759deb932,
  0x445a9d6709465b8618ec77c8a068305aa0eda7b946819e275a557e5b4c5043ab4e94aadb070e13a53f31e8e2552264afd361e2839ecbd17a9f2b443986759365,
  0x7e1725fc45515b4d53b68e3ecf124cab31c1d537031366689b3bd72a330c4d861a8f63555e23a606bf105619aa64b8e6b3f152479d64994628c93569423ad8a2,
  0x38c3fd0566a968b2969d19671c0c8193ef707bb0ce72e68af11865c9fe5f9c6c11f623c9f7b9033dce74a8f21e546354bda884fbdd9a3dce1788f75fcc4819
           ]) (by decide +kernel))
           (chk 8 5 3 3 5 15 (p512 [
  0x7998b3a0cc91f7019f9730f9a29ae75d4d7717224d7a3da2d5931cacaa73faaafc2fd264d97221d46ef15e5b8b728c4598e5b93f954395928c2bcf2cd27d56e3,
  0xec7da4ca34c8a339cd770b14498e11f29ba993e3858e35c7bd1c618f264c1e66cb0fd23e8a709d638573ac9673ed0716ab99898e0b50f1a3993071dd9cf71dcc,
  0x33cab4aa6cd518627cd55ec1c4d952136954d5ee2e6b241c4da0c936689f5a87bd9c41cb6a6ecf471ee41ec35199b5c738af28cb73a94559d5b4c57a3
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
private theorem sub_12 : ClosedState 218 (0x2000000000000000000006000009000000000000000000000000000, 0x2020000006000000008000000000000000000) :=
  (br 74
   (br 96
    (chk 9 5 3 3 5 18 (p512 [
  0x119f4310767a9a38642979ee7319e6b9ee831aea2c145a906994d857af46f355c626283912568ad71af4a2c14d516a64942990af314cb4f93a5ac8f56b8526fb,
  0xe4d770c144f8b6a18592149f33ce6176648f61bd1e73658d51072e482449965db5c47b844f977270cf3e4bd4091a37abd0625e678f63791e7311a37a0d1633ce,
  0x7b758c91aaf9404eb9686a9928bbbcf78cafc4cd21759ae9a8bf30c8249c41abcbb083c9d1f419712053ee9404bfa28bb27c9b27461abc4e95ebd4889127ca2b,
  0x99222dc2ad0a29725b19283249c29f8ca347c8b68faf93546a9874b1c72f257219692b8c8c31f4b93546ac651a3bd92a11065d89b7b92720d437c8c98182ba0c,
  0x45e8ef648ef3ad06494f8bd17a83354e13252719176708e156ad22bcc32ba490e25ed4456be444521a28fa1f345a88bd71cb56a3bce93dc57a6c629debb3245c,
  0xe7190708127df29ac5c779c6bd17a7b22e6295a65a4cb58bd9fa1c7c9de98a656b2d17a1ee779c6871bc43986679ee9b41992204b9384bd4e8c9535352f55a2f,
  0x26475971749debd15af90f94f9365a9865db245e95a26dd
    ]) (by decide +kernel))
    (br 130
     (br 72
      (chk 8 3 2 2 5 19 (p512 [
  0xf4526a99a7e449e27c871d868a20c7d20f339caf4478892bdae285f61cd7a4d8e72bcc32f58a1f72546dc69f28a2f9c23d8da38476abd1241c70b14e32fdd719,
  0xeca9354e3559273dd073b58649c770f9369128338c5f8eb2251741ccd0eaf1927198e2acc324eb0a74c95f8e91d28f9928ba725522c71c6d5230c8b5d8893e55,
  0x545033dc3ac8f2ecc7204ed30ea27cccd2f5844cc42bad7e4d9d26b9512846b9469d6198a3e593350e36198e1c662a02c331cc95490726cfb35d77390372
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 19 (p512 [
  0x9b48f9a88ab405711847ca034b2a280cd65a1d67cc043ad0747ad6326aa5dd64ac8f980ea6722b3472062f6aa46d77399085e976f9484909f240a0289979c2d7,
  0xb4f928dc275880b0ce1628614043c50128ced2192146d16e10f651d0680bad7e26443b14793a462b0d7638420cde4f8bf49c1c9aa4a3858a74b9cf757a6c808f,
  0xc524e5ebec839f2cb20ee357943156a197ae3758acc1ccb0832ed4b39e0eaf286eb296fb106409f6e3439193ec92871265424eabdc29f13e648c23b64231e023,
  0xa3ac643225525522caf41883b243d992a3a867ca0d96152404aa45afc80abdf65343da8c75ada78a02af62b841bcab718bd236e92ecc58399635aa2ce517464,
  0xf7c8e32fdd68f0e95db9c49eb249d33a394797d568a20cc51c6a68bb74aaf591d2719f423dd27197f4580abc8099232642928a39789fb24eb406663268628aa9,
  0xb92145e8eeb1964fcf9a38e91f6ab274185f9d220d1747bac769ce7d9867486d33cfb270e9ac97e75a4d7665d3919e75a8e3af427c8e947ccb465525eaec49d4,
  0x190116d83aec6a97aa1a8d8a286a34cc9398673c04a2854c85279f95583a0c4ce425b64a4957a93d1d7eeb0c532d57ac8a1bac7d32e8e243551214d52555eaa8,
  0xe92ac28a93be5395093f38d0790b2441d4262aec195f2a699f011d296811a6d7498a71a85211c7012a8a92ad1633d3a7ba0c1063aa8471176bd8389ccfcbd7
      ]) (by decide +kernel))
     )
     (br 125
      (br 73
       (chk 8 4 3 2 5 17 (p512 [
  0x84a322e96428a32fc1c299ee4203c0afbb8b485a99c48d44af4b8a42ba8ad0f33f19273dd59a4b5ae2677121d4d2ad363e50735d2727ce7578cd41cff35d1715,
  0xd512ab1ce938e13fd12384bb8396d3fcb52ec9f7cabca5a0e35e62514d74c65e28e97945a6be498c1e4e1c2f941c812d5519287f8a32fc1ccd8c870a8cb53d81,
  0x458a96b8fac9152e153642990ad2a4bf3a8bf35d322b5c29b2da1ceff22d766b86d65a1cb68ca5d86be334f49c5a9365dcfcda495277c88f1bc5f7f89b324812,
  0xad3fc46527508ff569274058a4fb847095b4d0fabb0ad7093ed716a32546568e66b9964cd7635ce73fce1888
       ]) (by decide +kernel))
       (br 113
        (chk 7 3 2 1 4 11 (p512 [
  0xc60cf14e5f24e521a68af43cbca89073e6722ad4f3268a4acc7a38a8af4d5a6c9c19a57d96423fd27a88bd3569a29a2bc9d561fe9cc9d152aac8c84c726d333f,
  0x9ad3c7731c4b60e41d874398f4324a3e4a8af4ab969e2157259c8cd8cd1
        ]) (by decide +kernel))
        (br 147
         (chk 8 4 2 2 4 16 (p512 [
  0x9369462a3335152d1c3598387b262839f921564c98a8a34cd120fabd2bcb5284bb7ca7c3e565518bf2a298af4f90bb5e9f3ab3e8f91c2aaeaeb2594f74fdab4d,
  0x18e6638bf65a3cb39469aa7e648c9272ab2a8e71ae992acf2bb262409e22b47b9cdaa28cfa1348f1dd7ebd1ce70a663e50756ce63e50722546af266b98e63849,
  0x5f922548c51f3836a91a13cb3ac73f275c22a4ff17ec8b3532a328e54666b3a8a59d331cf457e89fcd571485599caac59cc755946cb0c97b97e4fc775
         ]) (by decide +kernel))
         (br 151
          (chk 6 3 2 1 4 12 (p512 [
  0x2b4cd244ff1ff355dc999bc569769b06f1ee661fe8628d17471365f89ba18bb51c9f39a1c2bd36658bd32546f715e4f996d7
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 17 (p512 [
  0xd95e3fcaf37a0e565654f0a65f856b249951cc4536b28ca8450ce62a2f5430ab649333be222eca1a157a8318b669fe5e8bda693388a8c26d3314cef51b86433f,
  0x660e26283a0ca34d86acccbb5557e1eeab2f5472223c66b3364d6b1112d6cd3da0e4c499d1d5670a8c33de3435363226cbb534559764d8ab40d0cc68bb428cf4,
  0x5597cf98a8ef664579de651564fa32911ce7cc544565a98a42ff448c525a3e97f1945462972d52843cace7f8b898e50e3e0e2b8553b9194e9ef333da8c2f4c52,
  0x976555214d45fd8cf22fc5599f251c3194eb25373305c9fec7a3936a78ee7b8ff15a9cd1d4d0e664a9aa1c842ee67251c2458de5f839331c257c95f2324e70de,
  0x5fe5dc37c844fd2c9abdc29f214d4ff3deee3dcde73578629725fb84839fe7b870bfd3556b3c5d99ef92627f8c7d44ab2b4f243896cacef7b8c74c4878cb54aa,
  0xba0e874b06f2fc5f1f28731d5627cbb5353508ae3d56bd0f7a78a797ef798b55722ac8f27c23cbb83956836b85ea0c4c68eab10ebf70835c9f21d7655c84a3b3,
  0xf2a18a91508b27d7a6aae4e122aaeaa2a2b3496a2abf4e632116af2fc8cb2c39a6dee4c4c9917073dc53dc3591034d90d0c43aa641dae3dc9aa9b192b3211762,
  0x759d5b256f71ec4d9072b47b95b9161e4a4c4cd53c9b8a8f732cbb8cd8d07470cf39cc7b38acd160e4b68e0cd3f66270d1e4a53c649fe5e97f310cd2fe62789,
  0x535ee15e55b355915ef720f871ef9fa9a0c2f4ab13683b346bd6498c565a196cd8c8ab534e12f64a32cab7b8bb2ad5b1567097b252627c9e3154ac95bdea6565,
  0x7fcd4b2a0eb5b343ebdc9cd64a2827a7a0e53d5e35d567bd4c9a90759d9a59eb2
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 115
       (br 77
        (chk 8 3 2 2 5 17 (p512 [
  0x9398bb2fc5fcc5531d3214993f48499234cf5189328e4b0725a7592d3ac7095255c85063ad2b39875d0e4a5153f28ea18cf2ae7eeb3366a5c49931cb933d471f,
  0x911b88f315585550680cfd0e1949111685124993688324cf6314b53b4c98aafc3a59e3a4bf3f8d6439151e288cb421d724f95b311d32141895abcb50ed3aae4e,
  0x75408ab76898a8a4eab32b46c9fc8525709211564197667d0d0e1cc5da0c63c0d1ab915e2bc989fa75aecea2ed3250d1b43b1424e62c19d6224eb4c8eb24c3c8,
  0x1d7434ac44488d155e7fba433c78a0639caca33a8cf2563b9ec6f6a84fe22495014666acf08929946
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 21 (p512 [
  0x3d4345c1736354d0f3f33c563ad275da0c15d72759cd561d41549d17a351ed7e2ac3556baccf3344b5d6928e65cc1c5c99a89059eaa8ccfe6a9291283a45471f,
  0xac933acf61c2579da51a0675afce98a8af17e9322c5f9d667a8d2b83a3c49d350eead1e49d419431423ad272455a8322e1755a39a1d7623ceb0ed1e347759d21,
  0xbb325310832edd7210a3c85195eae4e90a19ae62ad5194b51d173072d928ff2bd4595c1c1ab4324cb5558e645a0617aab2f9462e59e464532d4ff314bf75867a,
  0xc9f33d5a835580992fd3e0670afcc72ec558de39abd172b098afcad418e64f89f15e509d256a0cb390a21d8a749cd760eebb15ebf3a45d9fe57ab45da7d2620c,
  0xc5449cad6792233d1523475578678ea39ae4ee244af5f93f7f817d27334e10b33f4557e7493e398a9a6a5d5789ab3d3f214e95083c9c2bf27c9d1ccaf808374f,
  0xf418833aca38181be7e8ba0ca34592d49c7098b3149a240b1cfe9ea327e53d013b4aa7baa506334b528d267b08b1e4b549d1746e624c5213b67e968f1237199a,
  0x5927032c68191ba18ab20d43a3a4eeb0ee334b515a59c665acfd264c4eb818b6a07313ac53458ab17c215568bcfc34bac6aa1c8d419b40b242aac3f1312ca1c6,
  0xb91769312217317419264588b3caac4048b5
        ]) (by decide +kernel))
       )
       (br 140
        (br 112
         (chk 8 3 2 2 4 12 (p512 [
  0x191664cc50675885445455351f3ad2222cf120c9b2be56bf163516aa7599e2f5171966251d5547d212874d9f8894fd5533e5e1dd17958bf46c654ac9147d1ead,
  0xf99252c4193eb92ae6645c9b32e5e13eb92acc990a8c909e2508a34bd2133497a853e1ab554192f47d223fe56af17a5b4bd779da8a82ea8c8b44592554aac54b,
  0xc721432d9266972ab0ab66a7c2968327d72648cb55a743a93e32cef55a842e4ab4
         ]) (by decide +kernel))
         (br 139
          (chk 6 2 1 1 4 10 (p512 [
  0xe93dd3f1ee1aaed2f572619e3310ab285aa679863b53e30cd51f4ed296a89e2b946bac33d319ad147b8c9669d6768bd3b55e93
          ]) (by decide +kernel))
          (chk 9 4 2 2 6 19 (p512 [
  0x1bc4758daa14f8ab21c9f17e9d314839563daf502910f6444cd838a344a2a0e2ad28451aeee218771a8cad2ecbf5e9313353f19671a8c7b9df11558a1b2d9ec9,
  0xeb9a94f1d53588a7d72811da284bf438ea3ac63986769d65fc45563c4334bf2b90f150ed8899a349ec788c3556668fa73071565f9de2adda895e8eb334bd1d67,
  0xc32ec615e4f11d27797e62c4433d5e7f96abda28bd17ae33bc509aa5aaec30e8a75afcfa2730751c224c239a1cf7176ef1df451da9abfc5d99e55bac5469e758,
  0x4e58a48428c83a395aef5f850bfcab334bf0ffa3a6a5467e27eeb1ed428315f2b71b543ba0e2f4659dca3c1dfe33d07758ff3ac6596a9f15d4e9d46597ebb438,
  0x8b93bcf10ef1ca225c987452868382dabc9f2adc6ff5ea3422277a1d035c9d641cc32ac9caa298bb457bbc67956ad418ef0438c622b91f51a5c4769de834ad42,
  0x1678eb1b4b906d5c9de7750a7c26a95a9a7502fa1e229093550a0c62aed863dc6197663bfced1fe7b8aeb9558b89d7112843ad0eed112769d6ab4f85cdc54567,
  0xc438af4cd56a4c61a0615ebd334c3a58c32f4712d8c732c5caf5e210720f1551926bd172758322149d44b0d06378891fe36a7f110b976d0ceb55883256839971,
  0x871072b8ff2bdc6619dd061563c912e9315764c4b90f2f115e7156af45e9e23ba0e50883af68e18b4b1deab2fd764fcc3152228ba34bb4226223baf5061965fc,
  0xd1d2b5f81f4ebb89d4a3a1d422eeb92e288cc45f8875cd0ca93ad56ed0d23d98e7b8e31c651a56bf2a2a181cd1d7eab3a8619e277afc89146779c7071727199e,
  0xe93dd0e8316a32d333a52b41b3c6797e3fc778a947ce555418c795aac67aec1f84dae5066583a
          ]) (by decide +kernel))
         )
        )
        (br 90
         (chk 9 3 2 2 6 19 (p512 [
  0xb7883e65a8741d3349476c9c1547d2b90e3c4d347222d71863dcad7e08919b071af5b74a7f4b2fd2d3dcf190875a22ef0ef35d06bf0cd35dde5f9ff2d3c662bd,
  0x692b0ab138deb9405e2cf29632413575cb4c9a2a9e6bbbc5348927e8a515a93eba622272a7b5d1f1ae7bcb6a21f28a99f451354cd1bb6874ce4fa47d3349e8ae,
  0x544219ed7650d2dda4b4ed7f85fbaca8a6cb927de20dacb14b768edaaafc5faec98ab413a656191a4cc0456a7df28715a4d47f986325eecb0f93260230a42ad9,
  0xa025db0c75bb5262b4d724b070a17c99298cb45c95ef14f8814046d22464bc4e32a23bc9998cb55717296307014557e4b5ee748092bf4193e555ae41c9892567,
  0xe4e1ec76a9a8a9d6d71d6769f23e45cab65b2715e5cbc51e4fc8f1253ca7e2e51f2d15a64a4deeab1ae102f93dd8628c7b9f2c31be96788d73acc9768a59927b,
  0x5ccd7bb24779d62b5f29f0eb619f28d96a6440d86768ff3bd013ac719154d54d3b6aa494e33c9bcaf6b8f11e276d546b9c67929b3f1c6659aeaf1723d8eb6ba7,
  0x8cef5f84d8d2ed186998c9499b43b64e4fa66989feeb19a892629c96d64c1e962eccb4c4c9788ef32cad1015fb0c78a7c759864f8e7317c8833dcbb35c9899a3,
  0xed136579fe6b876a25874b2428aa6a9ca2244501515213
         ]) (by decide +kernel))
         (br 80
          (chk 8 5 3 3 5 16 (p512 [
  0xab2d0196b3c177714c43bd554b7c95532dda4c50732dee0eeef17ef76694524aa2d2dc2116bf2ecfa384d54e4cd49c5f9de70d2d222ec5598e629772d52dfec9,
  0x222cc547ccac8aa4eaa4cc8aa34871cc54a4c578bf55cac6595e831563da44579729f78b8422877579024c865cac9f708a321df23ad350a96190e50dfe3fcf99,
  0x2bd2b2447b3a9f45bd0152ced61cc493bac1aa26d550748a0249a1d7ef92a2aca860f662c054398877c049123cf92c6fd24e8a20e91404f926640d154d0f29f9,
  0x20e535cc4c95e49aec9ad55dabf15e2bd7e5cbc432ceba2a62938acb2c549462748359ca971976c30cb4089a4ca02779763fa7cd5969450a93aa02c318655a44,
  0x4fd51404a8ad29c9071d7390e39fc850641e56195394ae62d52024c5159a92b24e173219fa5a24ca3989ec49c1daa
          ]) (by decide +kernel))
          (br 70
           (chk 8 4 2 2 5 18 (p512 [
  0x1205f21f2e14852d8a861906a1d54ef404ed0815e9572d2da88a3654a2a3c9215dccc5e959aaa973507754d3f46ce35495a51c9c1de80c867e404f996a2dd6bf,
  0x2c32dda49ab463a6c5eb8de2ab101a2a42aaa56404979df4b3dcf63bc872ec93a965c936439ec52d2d909c26d9f890b8493a96f72a2fd3b60e26c6ba4f012aae,
  0xf915e5cc555a1bce1444ed1c237ab4c53e4c94dbc4ca8817792b5c9364c8d73bcf954951404b94855a2a5212e51165851a42bd2a5c613595ae4eb19e639d2893,
  0x5e92b0ca3b9c63bd7695906bd3b49957814cb67192641af4c94f8659763b89244a0c99976399d69f5c8cb4accf2eced3255249ce12a25ed14769c28917aeb1c2,
  0xe332c9b3847f8d73857a71a7cc31f23fe42485c23e4cf80ab4264e188855722e1908f933e02a90cf384e3
           ]) (by decide +kernel))
           (br 120
            (chk 9 4 3 2 6 19 (p512 [
  0x55279f917452d699a4e2b56b27c819fc85c20beb49f28aaf41ac835ebaced1d23b57e62c9ce1578e10bf4be62759ef1b1c275957212427babc64a6a30c553693,
  0x7841a8cab33cbb7583b45b889c27512455b24991c2c52666498ead4d8f9106eb71a7c28ce31c6ab5e9da1322fcab2a68e4f8baafccb56cc48b8ad2f517a8aea4,
  0xe60bb23d06870824d8f2cf1bc5ebb4faaf0cf9390e99865bb53544489519564cc32ea27c95a4ea8cab708bd38465be5223b57620e793f42d8de7319670956835,
  0x1ccad1c2555da8726af73ad569b18a8095a2f5c61ac56a8d073b492418e121cab1564cc55964045c9c25ea0d9e2f51117a7c99f2719e7cd140adacd152165b84,
  0x49ad54713b41c5565ea2ea30cb368aa8da8aa96488b32ca370a44548709da67aa4f65693126428d5a773dccf37841c45722a4b915ae115a2b532ed38d0e27f33,
  0x91325590eed759651952b32c5e99721266658df457089fc854564ab45d996152b931dda49ceb13a17d168713a7b888ae5565d82766abf52dd7331f57a4e45d44,
  0xec4cd7e399d32b2cee35e93222cef32d92ab19e5c9990de8326641cadc21d690afdda2ac8322ca364aa45e899a8e3ea0d01758c94adc29d08abb556157454c4f,
  0x2725d90620cbb3daf4cf0f299996c90a34e511225da22dc22a22f91655958eb14742916832
            ]) (by decide +kernel))
            (br 100
             (chk 9 5 3 2 4 18 (p512 [
  0x38a8225153e43caab531a8c72fe22ab2b5ae088d5532a98ff708dea92aaad106a59da7ca8e0e3842db1cc50ea70ab4bb3ba6c2adfe7b898ae2f9485553855acf,
  0xcd3fd0635eaae3558ac9f2ab1af4b31522404f940c9f91e7bcb54b61a7c7c97e629de61aec206ef559463bdc23bcff56d31c593f1de569474b4b5323bcad998a,
  0xd73fe964feaa3353135c77a07551df4b908a32ad3f2b35570ab45189d38462a8d062389899a8b8e2809c36b27e8ac0d5a3e41cdf35945c7cb2c7cc047cbbc668,
  0xa2f4b15755117514755fa3e778abaa89445d8655d0df235c8323c4e5da7cd554b0b27ba5a2fc83a1a8e0ea90d74e559334f7988e324cab26602405073bc49a06,
  0xd5511140481969228abe4f75f893a447f0ab7f97f2d7187fbe50765a8c22dde7b8ef9691b1db354e52112270a06202cd30cdb550ff8092b7b9df2d9f8bf0bf55,
  0x46ba9e5f8f7968d71c4ef2872d555f215503449e47c9ff150ae8b87b132c31c661a3688c9ce15f92177cfc7b9c2359de3fcf9aa80d4ed6b9de3345a3c7b8c34f,
  0x2fc6b3bc63931669ff2d08b7cd5
             ]) (by decide +kernel))
             (br 95
              (br 61
               (chk 7 3 2 2 5 14 (p512 [
  0x7a0dc2969daa924c2788338ceb3b92138d8e838b2e2d3341d1f20e4e20cef404559deb90835ebae5a3be96a310e6b97209e4398ed517232bb66641cf7519269b,
  0xeb17c2192707270d4c9ed721c6abdc439da969d67bccc4d4d5a3a4e43a5ae31c64497696a040773
               ]) (by decide +kernel))
               (chk 9 4 2 2 5 18 (p512 [
  0xb6da817c8d726c4098a4dabc5da8cad4483a9762ec4593b5552cbe1852137abc5da8ca8afa186aa96896cc5215eab60e1f2e14c5218a8f92749f9f296ebe0293,
  0x952d8a88326ce30eea31467f09251a7455aed12810ed329ee27efd3be5a23693cc5212632d36aaa30cd717711083512d6888c34b223552aae119a4ea6c2ec2cc,
  0xaab8c1868e3ba6b437c826976446aa6576a1cb48ab3c8ed939012ee5a30c8718657a6c99274768c375a8e0e4b441956298af51b3414c80cb55676a75f217cf91,
  0x7791571896c055515e9926283a06bd0832bcc33281caa4af2b437a2265aab85d60912999614c4a2c8f4650b2889354b459196aa8389d2a4af378ba8328a4bc65,
  0x6c35e8ef3e55126b01262bd28e7b9f29392b59e7f111aa5ec85572d0bd0da889942e4d788a4e36cb66225a92cc4e12a35583a2a1aa8340d122ac9b106aab84bd,
  0x7115709aec72423aea23b4d74191547c9d561ae8331ca89da9083f5de229a9d45195a995ed5428cde0ea8ba566bcc47cc052115f116187513a8309d3a9ae4c94,
  0xb0432bc65709350cd7c9aa5c93a6f3b4ea196e13b490a0238ccb26cafbb8edae9bc32a02c309abacf93b4af114c901544779128323c90c54455013ae8e9a9f2d,
  0x361d6753288b1e4af0caa31469b4c9bc0f7989d679a3a9ea19354ce2e4c53f22ef98da3e4cc7928c9f89e3ca2e8347d4f22f739393f24a56a06809de6a9e642a,
  0x3ac5b3aa8c4194351a64b7972759351c93213a223e4eb14c6d22276a8cbd2bccac32
               ]) (by decide +kernel))
              )
              (chk 7 5 2 2 5 14 (p512 [
  0x73e4ef5e85e9f3311c52150d01998bd265fead0cf888a315b31185117c9113e5437f888be47b40b2c22c9f23ece908f93ac8f6188730d9a659618a85745e7ee3,
  0xe987730bd7c986892725b5317ecac545f298bdc7caee8abfc6aa223dd594d51140656b907b2057314c895e98e5cbbc7c93a669de5c8b93bdee9b0ef6a9317c8f,
  0xfd0f95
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
   (br 72
    (br 130
     (chk 9 6 4 3 5 18 (p512 [
  0xa529b15593abdf7331ce78961306023c4f91ce78c066a232b6a0cf1998f19791f3228fc9caf202ada75d22bcbb30499afc9aa73197d85799b1b4651d47dc745,
  0x1ca590620d252a4c75fc1d3650c62bad270837ba02749d6bf10675abc20d01629d2c347901344ab23cbf5548ca729298acd232e124a4954fa899a708c743a847,
  0x13858251d3f46441a8f437583164b4b20c76ba43aca8c6506a6a4abf8384051a51c747c9dcf71562dd82a68d13164a80d3c344be41a02788b6cfca6c0deebf3,
  0x7c82da0c4fece4fe86bf12745d864f9ae55952429da8f3a46697662a6dd6344d71aeaf1d6bd24eed2fc509d66ba74c560cd429ea1a0dee70a0278880d3e9a49d,
  0xe314a193a2f019ccbc4e8c77698a17eab2ed5324ca685ea317e2fd06cd16760d5b41aa63a4bf618a966981586026d9f8d733466a7cc930c404595f94f1c55e9d,
  0xb0ab40ea62a755938a8c9d5792e044f9128d95e8388d2691e5d9f455a4e8bd351916e55ca5af390d193ac23a4f71c6324fc6bc9d0394955808d72e74f49cfb29,
  0x1412d869d1d67898ebd1193c58a4e97aaf1865eb35c6224eb3a473b146686298666adcc74d91f1b49e0229a354519450727c9350c9df63149b18a669570116f5,
  0x6895ef7a1ca46191d38e0638dd6ad8fb0eb428eb3df228356e868fa97190ea2baa12a51a4e85db9cf730c94986928e741a6c9398639dd68f3c58a24ac347478b,
  0xa68eb3a60630def251465f9563dd9a28cab758bf38ce96192747d4f578f73a54f1d67bafb6d0b7b3e463a3ed0338d9215675a0d7618ae72b67d1d6609d3031f6,
  0xe90e98facf0105bafd07b3aaa832a28fad245f463e569a98eb3e4fa1d751
     ]) (by decide +kernel))
     (br 125
      (br 96
       (chk 6 3 2 1 5 13 (p512 [
  0x47b3dc3bd7e7ba6c509565693a5ea3c9f0575fa727bd0c578d57ba0c569ae57a02e31aa5e9cc26e6649dc72f13a6a9a224a8aabd7a2ac9d40915458bd3853e93,
  0x20
       ]) (by decide +kernel))
       (br 151
        (chk 7 4 3 2 4 17 (p512 [
  0x222c9d265c2ad27e51912b907b1dcf24699249c8715a791729d22d7e344f95d8791a2f967cbb4f89f2fc9344af427df24fd331e299be57a2f4c924d12565c2af,
  0x354438939dd4753cef22d464d893cfc8b1f287509832653abf262649c27c8c549e7ebb13f5da7c5f89b3691
        ]) (by decide +kernel))
        (br 123
         (chk 6 4 3 2 5 12 (p512 [
  0xb49daa2ad722aca3649963253f3112645927494f641d316ad34459264c43bc9d462fc279166d5585ca8d3f3f1aa88a4a24a93b54c9558d543a8aa68931cd7a89,
  0x8b252bd27cc94e54524a1169
         ]) (by decide +kernel))
         (chk 9 4 2 2 6 19 (p512 [
  0x6b15550f941c9f288da1b4bd49c9c78a67191075557a73c947b4e8ab1029338c2f5067b579271e53f1aa4fa4a8abe44e87950e4ae11313c852bd44499c651287,
  0x3e7b3c9251c29cc648a97a7c9c252dfe83d0d161335c907632ed39272ff1e241d919992970c643fd724c51966c544ce320eacd8aa4c23c409dc9f51c9e7e3e43,
  0xffa1a6641ce127c7b3bd46262bd3f50715a509446a9eea220c932649f09e419425d9c63fc771bd464c97c1a4e72355a70926519324f9440e6a67794263932519,
  0x56b509510c5acad75b0c5acc0455ae54dc9a8c6298eb397ee3938a2b84c72ac939c35917262c45530e78ca4e49d155d57b3517e6394688a2a9966cfc778ff718,
  0xacec88b19a4ab5181428373a0f63325fa3fe724c45b5c2579723234751ccd398c8b926277a4ce315eb3a8e639fe5ca8e2a95827ce129862c04b96a8c71dd1535,
  0x6901b3a8c4d5463ea02cd06f1fd5673afc5f8e6a58771ed464fa4e4e9d09328c9f83894c1e8695873a8dfe20e44a8ce31465f9dd2b2b29f0a3a597e9393abc70,
  0x42cd8a9253f492c5498b8c2f9361ddfe15c9f83d0d468b26a2acb915a5ca8e724a52b7e8a3a9eab52cbf2e418e3b93f073e4a59ed46558595152549a6abd9985,
  0x2f6a3273c44485f3e57a328fa6a95a770eeef112fd4554617aa35653e7925251d4d25707a88bfa29314ade21727caac999c8e324c04d98a334759d433fd564d9,
  0x4f87777824d42beb5449ab47fa328d0c71de4e8c9fabd1fa9fa8a8c73871a4e49af47ca342f66249df2cd558771b4e70fe5faac8d2f48956835972ab24d4229a,
  0x41c7b50c4ae4ee30bd998812f526719f35113626b4b5364e07b5e9349b1f2813b87b5ac81
         ]) (by decide +kernel))
        )
       )
      )
      (br 115
       (br 161
        (chk 8 4 2 2 5 18 (p512 [
  0x58ea36354c59c8abab2a5c0c6698b3994847c0ccd47d4746e4a1ff29253194951b40d0e334bd09b9fa8ebf0bf9f8bf3c8b94ea8c4d97ebb2be6a26d0323d3eeb,
  0xb4db251d2669ee4382fd1e8faac57c5ce11aa70a1d46324bd21d072ace63dd65314519373f81876aacbd3848397e5da1d061c48e9daab21d173852689085354c,
  0x2fd329b18a9f05f1cc9f4daac55a0ca59ee399068f1768736cc4234875cada258af2a4774d93e3596d56d2621ce7072622e93210a5d264a2a30f28d9ee474d53,
  0x2b06a8c75b9d48d384be4052616c5b956b9406069b47c1a278afd56c1a2e43a0c789dabb081ae4595f8bf23d52638bf5d9261facd3dc54afd360d53b56e2de52,
  0x932e5
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 18 (p512 [
  0x33a42e8dead5d9424e91e0bf2e4bb43aa73f17a895589fafcab1dd364fd6e3ace62972707d93936a2bf493bb4809daeb27292c1c275551f51958e7264a25471f,
  0x5ee6152bfa988ccfc4fa7e8b88ada6a6a5cc49cc7422f539ca5325518af56c3149b2b576649c45f9a264a0c5d9466497f254985c946bb344c9314e70727e58d5,
  0x4f19a5fd1c418e2ad94574cfc28ebf56d06928e2a38aa369b05fc0c9f31c7328e621064da06bf21ce98a9d68f1475f8853a5760995f95f3f51d3626487272eb4,
  0xb78195f2b256bf080d3c5595e66a0ec6a9841adcbf819b4819fa207693c5321a3032a49f31d5355cc67e12b98dc46a9fa4eaac9fb851251dd63344957e74ab7,
  0xdafe6a4d5593b62b63558989128a96e454fe830b6acf4f69d7e5ba2e06a985baacbb39cac28b357b880c0d53a78b8a647ba9e5f8f72fe32aba38b70a33a6c6af,
  0x35cd722ac5e98af12a6fd29f034196351d1722f7320692d3e0331119233359fae693bac7ea0640e4a314ad116fd40d07150ae4c6e658dd24553122c4287ea4e3,
  0x175093b3cd5272c63f487b39ec891639fa8e2acfd28d5340e4a53ca
        ]) (by decide +kernel))
       )
       (br 140
        (br 100
         (chk 6 3 2 1 4 10 (p512 [
  0x45d2f48391251c9cc1c6d224eb5517e274bd3b6622f5833507fd6c8ea0dee71b1426acd9fab6608e37f8cb5ac6456d5fa573f17a55a3def451c6769966297f15,
  0xee37cc
         ]) (by decide +kernel))
         (br 112
          (chk 6 3 2 2 5 10 (p512 [
  0x51cad21575296758c54567e7f8a5bfcbfa1ca49fa2a196f1a68a3948cb7fcbc17f5578a067f99b2b0bfa3aaa8e9e288a568f9ff45
          ]) (by decide +kernel))
          (chk 9 5 3 3 6 20 (p512 [
  0x28ea4c59a2fd3aab2b6658f77791d2ade29318a2e47d604c15ea3438c9d3355646a7c5ca6266a7e1e2bf3a66662ade2217e7d0c2aeb145f9de658faaea750345,
  0xc4ff14d449e283982f75e82e63a9abdce323af1468bf38cff3c46199a819fe8327e6591283c748aa34d22748717e6693f4c4629647351877afd3a57af45c8e24,
  0xf4559fe618418b2499dead28451dc46976877b34f14bc51ddebf5e87798a4dafce917aa3408ed4a4ad15ae91fe75a8c56afc3bcf19797ebd46c547789d4c4c13,
  0x3b66a2c90a29ab91e33117f1d1e2b28bf35e6a2fd4d8f9d47bb14519724f9561e2bf41a14f64c44a6aa62afc6290a8d20e0e2aa8531462a0d1220c569073560a,
  0xa55a6c3bca2ad13156b2c7f95a77996a176a4c3e9964458a172c32dcc54e8b926a9d3048532265b151a1eeed508368e67511aa928461b349aa75569f0f1314ff,
  0x28ea618de418a126c61a0d56ff4ea344e846aa48127506659824a56d35ce33bc4e95a62afc629292890e835b899a5355182850f7568d726c834ebfd5620c9d29,
  0x965f9e2b7628b732cc3186609a33516ec54ea04509d22e5d64e60e2dc8530507569294e51d1461477583b0d8a1ae60894d54c5758753163ab720e6090263b0c6,
  0x351da3aa8c3aa6b114eaac20d336b9966384e68eed4453f7f8274ff334eb5517e94b147b982855b8a92fc8318a8893a76bac3298a8930586870eb3c4ea429072,
  0x3c95b474ad9428e9d58a7683acd730d3a4a59a75aa8a330c669da50c6cc142adc7792b4581e572519a888aa50a1873527f556689adfca311275bb52956875252,
  0xa90a2a176a525f9d4cd444224cd889da690ea3498e9d06e
          ]) (by decide +kernel))
         )
        )
        (br 120
         (chk 9 5 3 3 5 16 (p512 [
  0x285f98b1721e6a2fd8ebd25e9a9d65ca3497bb5162e4cb27e204f927e8b270bfa693665cd4979c674cad5e22cb885198af4638eb4c435458ca36a6493be55b15,
  0x58c526d7e2849f438779024caf4c526c2053e509372f17a628c550a1c9aba4aa192c5384b93f4168a327cb99aaf427d7a7e9f45c8cb26e6a8d3c838b84812dca,
  0x5fa5652ddebd9a87cafc7c972c7c5d270cb2b5da62bde8b310af628a2a72b58e130cb94db16223e9f21c2c54ea3a3e55a02e9d4c7a2ae5da27298b14ed64a243,
  0x9ec5eac68f1f276cfcad7bd14a69365e8c314ba6992bd629da3dc5ec6c5ec7452c97c6d7a7bdd48db150a3242857e30d7264a74850c34ebf4c503aaaca31eceb,
  0x51f4cdc28e96120ebb0bd2b57e284ad439d3559f92f4752b24c3a5073f09f2fc873a64e8ba570725697a6a76be55e2fcef2567b41d1d458bd0cb95c1c5e95e8e,
  0xb50d1f11b5fb0cf93b5d7352963be6a8f901a1a72554e91da3e95b5913674973114e67e0f675a769a0372c91e5caf436ab50b1d1d29aa66978ed56d7225f2b44,
  0xccfc629d32b2671b18e4cd0e3e4eb22d463ad27329d218693c1ca7adb3f29aeb62ce468946498f93892bada026594f196f96192b29eed0bf6197b3f5c8bf46d5,
  0x3146294f5
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 22 (p512 [
  0x135d111c4508e288aac38af495dc47e8cd3851d7787faa73971cfc7ca229c87197b3947547071fa3fdc66ba245197e93ca49285eaa7819c8fd335c294c56aac9,
  0xb69c9ee70b1470bbe7e24b271334dbbc7c9da334e29a912d73fc5b4ef2a57ef70f24e9467f9ee8f09b77a845c5eec598862ce49cc74b690692cc45fa8e0e18f8,
  0x7ea3699d0c93cfc1df591f35170a3a5e9d288d160f550efa2a4a3bd4222277aacd79a8e123a4753abf17ad71ae5f943356097117ac1224efad9394958a475352,
  0xa287e8e93f67e7b055c063a8da5293bae664447eb54eb13f80a9ae11fabd24a4be3675be512252384eabeb34850af94af432df274ab62a1d2496a2a3ccd4b0fe,
  0xe8ea1856b54a390abd418bd5187cb847caf5270714b9aa4a50e0623f3547443a8e8ebae7e1aea3cd4a6cbe3626b3f1353da4afd93897a56fd3a4ef25688a4af9,
  0x23dc59d0e7ba36819df632ee623bcb7385825157759d1b3dc3be53717ca3b431864d5477c88fbe67e7796747e0623a5bcfd1fa1880a4e61a076750e66eb0bb45,
  0x45b98bf25498b730c88a25732074f2065f1ec51d63b3cfc4fd5657a9e6b95a1468ef941bdc2f44d84c83819462029b2ed1799bbc1d3251ee81a6b3f3bc5fb1ae,
  0x26906f9142892353a28f672034f5b67efd0f644a02e9127535fb3312f98a7e225d260c0c2686acc44c6d2895c94f4fe061866aae45f156c153e6616e56a9e2ad,
  0x7d2ec9324b312024c54592a236724b1f09330e4b4f24a8ba9e61a3f1b1f2989364c6a24bd174587b47d4f13613cf68320241a9e933c8bea0ca8a9e93448a10be,
  0x26a830bc
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 73
     (br 125
      (chk 9 4 3 2 5 22 (p512 [
  0x315e6bc557e3849cb5e0a3842b55ebd09f4957a62b5e4229eb3a7cbf5ec98901a2a8f734fce3938cb17a5db5c0cdae5aabc9b978ad20a5aa4aaf2ac9b355eec1,
  0x693f17e5d9fe8741d363bdae1e4bf28c419926bb357a0bb83af4c92a6e735d27578ff59c64c853e28ea1b345d97a2fbfcd745c54839ae35d07998d741c3d9a33,
  0xa28bf315c266c9419b512045a2ad0a710b242a0cb9a22928d72c90aef5e9272d4a135cd127e96b14579aebfaf47c9aa5e9aecd7fa24739461a2f93bc41992816,
  0xa1a66284a9328a33d9532a68d2d45698a5ae646291a689de7b579211ec4f8f72510eef4d875324992b449e7e7cabc90a4a2bd331969642a8d9a3bd991edae414,
  0x7cb84bd242a999a7fb9e7e6b9ee4fc152c53291a4daa27117a369762fa0c2f6a7258382fe667fc1ce735cf61473f1ec999469f9393f0b57caf46ba7e5eaf121,
  0x8c866220e9f264fa22c5698aa317e5198a7917e2fcbe8709f83c85c22ecab56cad8d1a89027106a2f956837f8bf3445de4ef96686299a3e9a2a325e93b5cf6bd,
  0xf87913d366b8a332d5a9f1322ecc95093f2755a1766d628a32323dc752b501989f2bf3159a1576d13f2f6b870946bf3d9217fa2c13a55db4aa24a9a97f4b4bca,
  0xc216b6d0eea9c9537070994fcf95f95262996146bf7084f4d9ae7b2cea9a7e17d0790a5e16a7713d462edae335216585d93ca186e73cfd56ff1f25485aaeca97,
  0x2ec6a99a49d5556b8493aae5a0e1334b593a8e655b511a897128c93a86ab3853af91763dd562ac5b6664f1f2a3668bb1762b4c9559b493be5c33f152102bf2a5,
  0x146773446aaec77aac5f996649ae1df4749e5a334f23853a6d0659989b
      ]) (by decide +kernel))
      (br 101
       (chk 8 5 2 2 5 15 (p512 [
  0x890c4f1def74da4e10b6d304f97084dbe4c149c56a02e143943286939832d555fe1ef331327fcc5ae1a2a3a1d2745c7f9c27691a428cd5a9b4c732446b5e2aab,
  0xd3a19af94555abf0f71def62fe2e23a98ad498a8498a2aad7685199a5fab49d285c245d1b2ae97e6c54a0d3e4bd2128ea2bdcaabb45fd0d93191392b5557c88,
  0x7499b335a89920a7f9ae74aa4384aea15d92d25b2155476a1c70b355a831477c8993b846a85c2648a10ee50b0dda16b0120cbb438c3186769927ba8536474c93,
  0x30ce11da619c30512f5160a4be428d9eec910e4b5c2a68ed3265e4be379b0ff3a4a3dec74ccd861fe9a9dc85077b1d0d4745c619ee
       ]) (by decide +kernel))
       (br 119
        (chk 9 4 2 2 5 17 (p512 [
  0xb8a8e12ecc94785fb84b731c70a1e862dcf78d8872bd3917a17cb4c94662e1534d95eb731c7095e75946870eb26dc6a198e43c844dbde7e2aa5e88f56d1daeab,
  0x8644a1d5e10ebf10eb72ec5d8bf2ca869aabe2e26cad10e6bc86b72eceb2424b5192fd0eaf9fa0c3acbf1aa8996a063acc71ccaf5d85eaaf2daa8ad384af17e9,
  0x6d2a65a465634b4f220ebf4e8bf35dee274709ae4ed542dc994d93e4e94227d7a7923c74ac65faee8e4d48527d1d384bba19474cc64b5c1f912f741c4a54723c,
  0xadcbd1558095a34b84708b5386029b15a80abd0ebf1d641cf75198e2149d3e4a30eebbb857e164f72ed360ad709dabf18a63a8d0e13663b24bb6b9bc5d89aad4,
  0x299a3b07132a19ee2b60f2d10796a3a9a9eef102b6c333c5907359c71907996a6a94a8717578b52148e9e2f7098a3b470f73f6a9db0731ca6a529d4d9011f24c,
  0xc8a9f24fd354a456a5258e7e8092e5a1928ecc4ad486324fd212f4ad28e4a5423e55b5514256c64569461dd172fcb4838ee8b8c5334ed5088b56a65c22b492a5,
  0x242a1a6b4725f1b5ec31e376b1d296aec4bd36628af4489b4f8bb509e45ee8e8da868f0f17cbd
        ]) (by decide +kernel))
        (br 85
         (chk 8 4 3 2 5 15 (p512 [
  0x4ccc8ca5a4b547a9cc47651c3a90a80a249b6385f1fead26280a72893ad164c49aa0a4690a830a97c9d64ca3c96a32ad09982a262e2048924e8cab456a362ad7,
  0x74707c89ea681ab480851ab68e8b438eb272a79439f9feb71e264c9e3a17af141480b342257a6099a80a1e2ee315a3e555225922da714065a829352ae5ed4c6,
  0xe13f1bd06a3afc717b82f2349fafd8e9b1d6578af1d681d1c17dd6a7a627fcfc75a156e484b3b34ff0aeaf93840c8475c15364b4f1202a9acf43106b3a02a9a,
  0x579151b456be432a2a5e906e11124eabd0ebf17e3e49faa68cd3cbf6886089ebf2b4da4c440e9e5fd1d1b0a9274bf3f73873d3c5ce02a3afc7f98275ba4a7ab5,
  0x23a988d2d120239cbd1066d4066244481264ad7c94f3f4f98a8e724ea7a0a7cc944c90a468c732c041be4e73a0dc2224669aa80a64c10d641a745e93a8d
         ]) (by decide +kernel))
         (br 107
          (chk 8 5 2 2 6 18 (p512 [
  0x438d5e52c6f3b4ad1f276afec938881c652d2fc7b97e7717f174187e9db2fad92f29a7c976bf808834744193a429034dadcbb05b20d3e25a8ca0e2e45abe0a8d,
  0x7ea6adcbb14db99c6af2429ca028997c149aa4213f6d20cc37b8bd2edfe1da3157f5493a578f73ad3e831071c5dac999875b234b26b478b90517345d5e5f97c6,
  0x252663ca5f55768b6cb496cd5eec9242ada4a56d2516b2ed7a5bbace13de965ad552d6a7aaa92a96c91bc17a8357a3c37aee724e65213a4c9168babcbb9a87c9,
  0x139258b85ed552540516af1dabb0d260aaaad047ab297be4fda386b9c83f64a9abe52138696222f915b15aa8992748a9f2af1f280a7cf215abf4860e3f6061d5,
  0x1e48b305014b460a5a80aaa9d2a681a6c5e932
          ]) (by decide +kernel))
          (br 77
           (chk 9 4 2 2 4 17 (p512 [
  0xd38e061843e68e4eafce363a1c7f98640478cbcf70bb418e71c5a280cfce93685bb45f23a41b56a4e89e39adc64a324fdcebba7892a0cc331e0e718cdc1cde77,
  0x71c61d6222ecb727878dcd051bd4b39ea64cd5315288a0e5693168aec78b0e7e284bb1ced10cd1c8832dc9d204ca2a69fd1cbb8abe57e2dcbf16e8317ea1c04a,
  0xbb73860ba4e330d06414c931454b0cde09fa0d5e50a04c75f8eb3f439d0263afce32b64b070b75cd435f9032069cb449fb685fa8656c0c9f9288eafc9f2b60ef,
  0x3fe2a819d6ad8549a24f9ff31a19438d84697cd11c2909a25096a5dab74f2d24685f1bd06bf29eadc067ee71527e93a4958a46880a857e51dc6c718aad8c51d2,
  0x98a59c5fad89f59e4a4fd3156c629d25ba7d2c8cab63d8e39faa63e43a4ed4fd0ce3b38be3b4e381a0c3f4ed4293a0ed471f885274c9279474152f40e4abf17e,
  0xa9d3c5f59cb3
           ]) (by decide +kernel))
           (br 131
            (chk 8 5 3 3 5 16 (p512 [
  0x38d151ce72f67e4741739e2eaf07f2157aad15e2995a9d4188b28c6495aa128e96abc8b916c31465095a57977459285167e44abc20d5f47284bb17a45ab50ebf,
  0xce6f2b6a1c5d0610c649bce7388bb8afa590a835d8759c293d2ccd8e7ad9c54618ab53246498a8a97aa324251aee4aad28e8e91d9f929459173448b519762669,
  0xbc57a4e6494228cb5cdb8c578c315f1754dd24f81e4715e9fa549ceaf688690a91b95ee34496754d1727cc1056e334542830bd789927384faa74b17c549a24f9,
  0x7ec955b14635a4aaf2b6e91e24696ad1035abd8a6485fd112355b5790ec5324be0ee98aa6c528e4ae70a690eb9b1586639a230d6a608e71c45f16a2fb44e9579,
  0x11d324bb2d4
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 17 (p512 [
  0x241ad57ec338d0e20271a8cbb7f882b0dd621ce70e71d90620dc6ad8e221cff39e875312751d7ea1cfc9a89ca25153068717578739438b8813f64abf3fdee8f,
  0x8569474f8090639c414ed14906bf25a62c06863f464a3a45d470e47c99602bf10151d7e6f17e2ba0c5f91b8a982e9618419cec515a429325d906bf0837884c6,
  0x17418a1264ad08b80a4a6695abf146619bc22f4753d525f96e8316e41bfd0e11d4057e378f166e4eab95ca9adc9fa4e8317e3e4eb305164189e8757b8c1a55a5,
  0xb0d7e32461a852517e51a2e449a22fcc392ad45fb0451992ad18656a7cde30cb71865f86f2fc9f2715a5b8bf4175e4fcfc6196e09e3fb0cb7939dc4fce94a587,
  0xf3f18b4fd534d68717418e91ec4e9fa7095af91da7ea8b1516a56a5ac1929351ce8b0e745d3e02af18a314a92d53231c715095a4c4e93f44e90a554373f60292,
  0x6a0d017c841a74a11f2749fb016183a8fe1fccb010d2ad2f4bb20dc2871354bd3f45c4097b4364844b9d76183435ce3a324e72e693d4d4320a4384ec1487a1a8,
  0xb0ca3a2e22ca32347f5087c8d2ad314c14143ba0a7e9f256a864a1326288c3147f0e5552f8964fcca12ccd3da843b916ad808bd214c141b84418a150dfa7485,
  0xc9a5a2e5ec943a8c9929f22d4ad41c542de4a0c550a2c7f0da9d2048ba53256482436d4d56a4293a99418989024197d2505fb6932898e8f93f47c8e47c994e98,
  0x1219fa62c90f24296a3a55a4ea0c93aee4c5fa74c045188b64906568e93f602890
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 69
      (br 125
       (chk 9 3 2 2 5 19 (p512 [
  0xd1ee4db55720f6b3c9521172629d45c98a9f0572893aad438c72f4ad20eb91353263255653390c95090251e63151c7217f8f728e7b9ec7b9aa3bace893e65ea3,
  0x1caf3dccf398a3ab6c9b5cc9abc57a1dc72f0ae1925ec65159f9de83a8650d470ee3f95651d072fb369e41c89107b190738e8e6f4d8e720f435790715e2f902b,
  0xa1aac9d15e6798a6397a3bcff56a64678de9b668cf1dc6ba734782935564b3e1cff1422e55a2859a82d1d0e33d2b15e6ba8e9f2a6ab2869b7b9cc5e976a397e2,
  0x2acc97188aa7ea9a8636aac5f98e509324db8d9a2e4bb3369650dee1ae7ba869cc960a3e4f741c5f17a55a727e99a4d9fee343d1ca7883e1ea6b98c52f68618e,
  0xecd129124ffa7aff539f95305767d0d4b4fc2e57a2f55a46abe0e0462faec5eabcee0de73956af27c9b7b9ae831362bcf93560e2a4af3b9676b9773fd0743b8c,
  0x334bf174ef1c2b985093eb92fca9acc1c5f99a7709f67bdcbb813e80cc4cd9ab1c5cdde7e17ef917dde7b93983a1c26a9d63a96ff2a619
       ]) (by decide +kernel))
       (br 115
        (chk 8 4 3 2 4 15 (p512 [
  0x3a2e9f8ec8f5b57f5f8bbb985fabea62fc5e97f3f05323d7a4957e50d1c6357a668bd3889f21e4aad51c1c26aaf3148f34468b2280cc65631462906bb3460e73,
  0x925495a5f8d14568e43d3d469b081bace121c8e9c34f9fa3616f033fe562dc5f3accf40ca34d9dc5f9d66789b45d46256e1474ff33ceb41a3c132bb749a24fca,
  0x20ec681cfc92dcd1b75afcc39eea38beb18cd9f88a93e4717c238be54b44ada79734ac5f4fcb38be95a7e7b9bd7e2246d22a2568353c95c067e8dafe064fc809,
  0x1565bb34368bb44bfc55abc20d9a7085da0d01385123d925206549468302fd1d1741b84879882cea3265fa833b428d0692a37038a88aa0c
        ]) (by decide +kernel))
        (br 130
         (chk 9 4 2 2 4 16 (p512 [
  0xdafca39dad71ae795ba0c81ae6a3925a1a9e5cd0114d432ed422dd063e4eb1423aa1cd1718eb1d6836b8acb0caf20cf72dc9cb5d1217ac33ac5eb5c6bbdd1eab,
  0x8c2b73f3b88ea5b0c83b3e2e4fd43112c5345ee2bdae1a3732a4a32ec6b9eeb6afe8e1426095546abca91438b94b2144b839dabd1a26bbdd3e11462d3c619464,
  0xbf34475b1552474cd428d13a4a9986d738c519868bafd1d468e90a35fa866badc5fb045b986a94753b012ae1bccf55e7e4a4d12fc2fcd53e4993b4df3f838bf3,
  0x2a49f3264a2a6b6494de1d48c9bc5b17c449532557b8c3c8e61f51a3b4f928f035b85eb8d25579255db5c334c53c48b97ea398e5d9b4719f5422fc51b153224a,
  0xa3a50e53252ec27cc96193f8e9251365491e5f9d5d63247108f619c35b78b143e53e8eb4494892a7d1d1829d4d894c1d1e4957e2f49cc9576e910e4f986508bd,
  0x669da5ecfcc11471d07547b0226
         ]) (by decide +kernel))
         (br 120
          (chk 9 5 2 2 5 19 (p512 [
  0x3aa4a120e9b106bf3de56c519e2aa471d34b6189b7085693ae17788733cb71769c83aafe564fb0c4da56730f62f55a4fa8d722569911a62b0c6295aaf2e6032f,
  0x5256cc496a628913e4c547150ee9b6494d3ac61936c99c89b05ec1e8a708e144cb4aca5b39889154448d1069c9764faf445475618e6c922a64a6e6a41cbb31c8,
  0x95bf47bbb4719dec9468619c251ae443afcad15ab7146c94ea6c50a5a4b48d4fc9da388756837cc52d4f85dcc42ecbe10f314b5d62e4eb3dd1cb7242815e87b1,
  0x9d21ed46755c93f4d42ad0671b0c1eccf9aa56b9428ad3bdc22fc5f26b013bd0e9d25641c839bc70a1d5a4c52b768b92b5ee05321d4f3de868dab4fd5b8f9384,
  0xa8acc470cad5a8520e55890bad1d688e34adfa4adda0e190c1d2b3e44acb990a5b154e55a4b4f93253977a3455454a0d015f86f5553522ea1a8ce97585eafc7b,
  0x8d1d4d12b7696eb90f975abc958289d6755e93264d162aad0ab1c4ea30ccf2acb74193e2dcab399314ac2a506e10e14450680ae5fa13554a0dda38c259da5b8c,
  0x7775af470a3a653a42f5d6485c28ed54ea41ceb0b93ad7a8bcc45ca0e579122f5d72d1da17ac1c84f7419c73f272e9a290751d4f0b91c27544a0f4595820d7e6,
  0x1c95552b91066487720da2991c66195628cc333caba188339a3c2dd06265a25151d3851e8117a164891b47d4189a9d47d20f391ef2b5cbb475a3a9c8a58ba7c9,
  0x7d072888bf20d07095a0e75
          ]) (by decide +kernel))
          (br 85
           (chk 8 5 3 3 4 16 (p512 [
  0xfa0d1b6b88e35c509f28ca0276afca19dea32329fba62e106af3fcd77ba3c0bcfd96a3255cf953c3ae5a8cd1dae3bd198b9213bd192fc509a256d1c8cc5d0ee3,
  0x4860a2a9aa72b1d1d834fd06135a3dcc83192ed1ee43ab6062dc3aca6bf10ec751863d55171c2c92627097226b4556cb68617eeb35cc9146e14ebbc519862fc5,
  0x2e29e8314c57987192e657cb5eebf0cd96a32749121124d6cf2da98b92145cc54f912d26976896189d17c4650aaaa728911a7ec54eb26236d4ca5a331741b5c7,
  0x1dab9344909ef2d3244b519758bbd0d8e6187529f0314d0e41892972fd1f32d20ced466
           ]) (by decide +kernel))
           (br 100
            (chk 8 3 2 1 4 15 (p512 [
  0xe3fc9b71880a64e3315120df1738c9b31d4238cff15c9f5684668671c5c618568eb1c57875449dd1ea317e17c718c96d25b6f46cd71c58615ebf518bf35ddef7,
  0x22893a8d50ed3a9aa62a245f25b154c871bfcb73f652678f933cee9b0a915ae16b881b848f2ece30b781ca471c5dde384a117ebb2da77ab69b76c643b47b3e57,
  0x8ac325e30dfe2fdde2a602202a12f51d3fcc30f6a9aab8c5f98627cad2862a678ef2fc7097a3ca533117f3f061add7e6b9de970324a8a91d6398a31c46c54e12,
  0x106bf27ec50837797eaf3fc44a424543a95e50be490bb57e4b5
            ]) (by decide +kernel))
            (br 70
             (chk 8 4 2 2 5 15 (p512 [
  0x2678e3618bb1c2a2a2b951f5721c2ad2ec709868bc057e38467bdd2138ce93b63215a9c93e809f32d25a9cc6529758c131cb927cbb1064f976808c156cb5fea1,
  0xda9b26a5eafc30dd6c51da5e946e14e87f9c2a31469b176c10ff4d947151d25197eeb1d620e2b0356870bbcc53fc3fdc25eab47f9df030f667bde8b190c52edc,
  0xc29aa563865a61c0420d2b2ed723e8f762915769151d27b99ebd304c54f8d11d68eb14713bd462e48317e3da0eed242d55487ba5eb917a51a0c618752156e519,
  0x96ae42ddae70a0c8aa0e1fb074565aa5b0c9fa5235c832b65aeb25e9096b4fcfd1ef2b16ead2ee5a1dcb73bd2f5b48aae6ab451da7b895c845ecd529aac746a9,
  0xad50cd72066b9c2
             ]) (by decide +kernel))
             (chk 9 3 2 2 5 18 (p512 [
  0x693a56a02ff7084fb1cd1384cf2ecc309d8097656afdf2176e135456a0cc328c7192d2aa969d63f306025dafd32132ad2ec3a4bf61a2e3d90e30cb94fc65daa1,
  0x55569af0343afc96a32314c72fd5a55602418cf11741b55292ec115aa9493b1911780976bf408fd10e3d93eef4ac618f630dd677afc519065da062b49f75c649,
  0x3153b19186133113e5172f6621b5153e6b217b472033f7587545cbd3acc1a2cb56e18ea33d8a92b441c5ca749b6b8b92a6024cb0c569522a65a8cb8ca58a9265,
  0xcef518f781bb4de4bc1da9b264f31d1863c94677d1c6bab4404a69287cc04ad35e5e1b479494f920e5615b153ae535507520ced4d9d66098a5e8852f55256875,
  0xaa98c87e9073e4721c2fd92aa4a30ea40ae483bae5a2a462b5d17808a31124d95e2b463a8dc2990fd27572578eb54b0c354a338d322a586f91322aaa92bd8641,
  0x354a7450cd5474ea5493e5e85ba0e449d6751bc9f7689f2bd2b4a4bb70ab4979178e9464be8e476fa3e48928caf32907172812646b94783996aa1ee75ae4af1d,
  0xd07fa05d2768ed38ce9225034faf45e9dec105f1b5eec51461d6e33a4f7618a33a57a225172ecbd41dda35d6ea91116c4cd28cea708968bea333cc35e902608c,
  0x9b1d66a95e51b34a59eee
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
      (br 79
       (br 113
        (chk 9 4 3 2 5 18 (p512 [
  0x65359328caf97bec7596e4d98608f8f1dd1722ec32dd03242232eb53d4661e1d06316a3bfdf610651e1c62d7a7cc1c90a3282d5d47578418de668d71759d573f,
  0x65798644878912bd98844952833c48f3dd1d0e3c5191466690c2f5d66199b2d14666c5451d7a468f91c9028710e669d7458baac8398e12582b5cffa395e53e5,
  0x95b0c234e681aa677a6ceb5b88b99a7fcb4f15690735cb72c6a9c145ba655e6f19ac9875cb4fd4e466a33310c3479d637992334da57a3a864849ac656712d415,
  0x8c8c93e4b74e426e4a9aa329ce6e0a40c570ffb39de562f5390b7c14e9b9b5d45474c31af534ae2e83186759f230f1e818e99592ba98c33e65e2649cb24c525e,
  0x89d1e45a95b0132d1a6b26217ac93c4a11fe6bad65e7b2c675c5c16a444f2593dd1c90896c8535475e25089acb4f1648cd3a490d5cb99fe649ec6d17a3caaa89,
  0x1f2b3cbd5715a7f13c8f21c2683fb456a1847750832cee3aa0e63d0d353c
        ]) (by decide +kernel))
        (br 125
         (chk 9 7 4 4 5 17 (p512 [
  0x8b33418e6519ee4e28e9ac9d455ec1432cd79693a679ee314a78ee7b9fe9b1ece60ee7fd9cf732e8610ec5344192c52b5c28915a68be41ec4e7068793abd472f,
  0x4844b173f2664fe5aaca87073dcacae25653f486b64d69e515594d54d21d25a5c9d5ea32da809962845d982c5275c2495ae60c62996a321cd75cc2d4af21ce11,
  0x9d1e69e2e4e61275caf4c9384709727321d25288c92f4e132cd17c83e481484aa144f932cf2ff8a883a328331c5c8ea92b14d13d8404832e5fead3441edc2c54,
  0x578b52f4c554892d1ccfb0eaf4e8ab19eb5196851fc9d2985d9e4552bc2f5565dc84e687127579ae182cf4d96715ec927ee7558732e57af724253559938b9544,
  0x27e09ee13243256a7098a8399ae61578715a629c3335cce62bc8395ae10ef39a66861cc4cd433a94b49e4a8307b3aa4aab5ec845599e4842cc1c3e66a99a4327,
  0x30b274b5532ce15ccc2b32d93a6aaf
         ]) (by decide +kernel))
         (br 119
          (chk 8 3 2 2 5 16 (p512 [
  0x31925eccd1b9a8eb2ec989d735083a5a142eec7458b9071ec5caec99b2c5eb34b751c645aa6640d6e40d96266735d896b2cb92d6860b6a5902f12d47cb35472f,
  0x868e8d85ebac569cd4308f56912a38baac8191d4568e52d451965dd1cb7324bd4766628b33266b199b479687ba74b54548eb345caf6620f2ab2ec5093665a0d0,
  0x3c91ead4dcb43253619a43c1c648b766d1519b2199a6ceb4185d8eba1dcc5ba0c2b56e6f39875d2e06a112d47478a62a59da75484648bd96935aa8c9a1c9476a,
  0x7c8bb3acc9a5d0c3acf9176c9a588bbad153e49b325e33517a26d921765bae48310ecb26de3310a332f0a4098a2f4b718a56a8d6a648cb2e57613243ad466a42,
  0xf12422ed92788f18ba9f4b078d36da52e4a8ae6ca7ab62ed928d8eb51517475e214d99d3d57aace4
          ]) (by decide +kernel))
          (br 101
           (chk 8 5 3 3 5 16 (p512 [
  0xa74874a0aa1768c53050533c709db07468f13b4a8a5e66884d126a795690510655a0a7533460ba53a142c11da6095a819d315156549ec99c1c2898654bc50b19,
  0xc65e7499aa1037554f955976234c511af933d3623a8d688a395e54a6d27344f6274f918a5d9ecee3343c506c18f73907b9ca5a5dd1466a8b3383c143c5425499,
  0x99a8e64c1d46819e48b897bc4c94e95a0ea56ade4d4a23ebc456cb62a60841a8d210a31e492c9838531fe70a2ea31e260a1df28d1e2176ed909924b4c53b499b,
  0x9084d932f91f4fd96890a0c9b78883bc50ead156146ab7e9da748e92ac28cab43a5f35315e29d13a8d8a92b4b28524249d4316c76c84e933506274579fead1dc,
  0x7eb141d5524cbc4ab13270b342bd46
           ]) (by decide +kernel))
           (br 71
            (chk 8 3 2 2 5 16 (p512 [
  0x1a43215063264aad3146498e618b26897220ce66f24ee983a8c075ada3b3983a6a30c64ce52d2f45aaadae26c9fc75a241cd150a8628c4dbc503404e139d8b05,
  0x30d75588339ce639e060b521486f1618618e67115661a0e32e910e4b56a33ceb1a31d739923ace752c8931cd18c8836291d1ce52e321ce75455e263ae45a864b,
  0xd626a7fd0c5ab5d566397616a62a0cbbaca1c6097a2d483325ae2ac2e5565308d36a1bdc5e8679d6b9315ce38455bde33030b97b98e5d9cc969431f2d720e96c,
  0x6ba86ab1ec6ba0cbb1
            ]) (by decide +kernel))
            (br 77
             (chk 9 3 2 2 5 17 (p512 [
  0x1418c9414414e761cc393d4b41abc32506cfa98e153ccf35c9685cc866695ebc474ed385724958ae7398f72e5861d4384c995a8e73133419af39b5c8db0cdf07,
  0xdb194859719e579dcb9a190520a831ce76a3b2b0d1829319a9f34392bdc39cfe43857d954d2e4ff10e3d94e663244759ab91725aba43259ead1ae4690a33d5ac,
  0xd11ae7591ae93160a3844cc868dae501789031da20d2d92a327fd0d1b73a1cad9394d60a8c87b56d0630cf99688340c771529a8fa76c645a98af126b2d9589a9,
  0x46444982ed7487491d6885330eb671133909d30123a279c28346881cfcf135d8b0528eab9ae758e113168be4fd3fc5ab5e5a50c41973030c335cea50bb6322d4,
  0x92b46e6a76876b9cf15b9354bdae4d4ed16e739c632404ed3c63a13267cfd4d3ac679d6f11d667c645b95e7b3bba47394f3e5254059a1da9cd1d2f3e5ae1cf1b,
  0x7418b53b496a3273b34e62d45aae423a563ba9e6bab4709ce90c6606790925c915314808e22da64cf648fd3e45ab5e5a09964b5cde172ed8c85cb0d3378cbc5a,
  0x9c78a4a892658a39d035a8c131d1a769ac20572929d6476026b89298ae752dfa2d4c90c980ab5f2cd0f62dc771ee961d4cd26490b9c4c982d715e678b9669ae7,
  0xb735c9940cb516a8cbb4759e23
             ]) (by decide +kernel))
             (chk 9 4 2 2 5 19 (p512 [
  0x7070b966982648e915cb71cd861cd331d25c8749d4e137b0d033b82117299a0cc518a709d2829bc74972bb1823a5865dbac415867694b5d8ad648bb73c960ea1,
  0x5e9ce51d1d062e6667b0d12b5467324251b0dd6344c331498a226194d52dee2b5f2b515a62b2454d4751b9e4a0f6b930c5c9cc73b1a52cd1314e25cce7929dd7,
  0x1aceead1e27e8712e4de23b154620abd464386a26b9a25eabc7385950c76c64b55c8e152c85568bd1a266ab4d62f450d5ba58deb91fe76ab4e93ba8c49cd70af,
  0x56a2d4f119a5a8dee7a2896a32838aae4ad866d2dab12152ce72190b430922b9fe8d192c39a2429cc768b519a75a5a1d06484593362bd2c6f16a78ab2769921b,
  0x5789da3c5d20ef193c65e6f61921314e95dcac2692d4cc428e6213f4b94198a3841acc53abdc6bc14cd172e9378bd1053f4a941b3474c74128e74e99a474c33b,
  0x2eb0d6829d641c0c9395b398fd3e501668ff59ced7b8b91e28cbdd1718273748cf464ad8184491a531726f25aa9992736b890a0c769d297a5ad7083789fac50b,
  0x49a23e60a4151253d72344b917a2f60a61a247cc565a4e48ba9e708d130dff311db158c84490a430f9439928c9cd5aab082cb4b520a77418f9414ad398833b63,
  0xc1205153147d0fa44b24414c9448ff8aa342260a8c9725a8a92d4ee6f1128ba8ea7a0c8abf4555156
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
       (br 71
        (br 125
         (chk 8 5 2 2 6 14 (p512 [
  0x76382b8de43c1cee17b315bdde6747713cf92bc7095eab1bc7097a9397257a1e7e6644d99512102bd20e77abc379ce9b8a857a8f3f1dc5697a17b7b5cd2dfea3,
  0xf72ca1c9e2be562967bd1d3f77a0c2acaf24e57c957ee30e1a395ea18579aaef4ac579ddee5e9cc2f4bb2bcab6ba7e08393cb5c249ce14b68b0515e2f53a2e50,
  0x2fcd70bfc7aac8710e2e57e60c4f3bdee9b136ff1764fcc718f255f8a9a6d0e7b9ff431025794b4fd0e19657bdc7b8bd3dce7578
         ]) (by decide +kernel))
         (br 115
          (chk 8 3 2 2 5 14 (p512 [
  0xcc0c5ea8cea4d42fa2abd1a26d568b523e5fbac2d525689525ecc63a16a56b44a914781946409e4829472d2be022fcd11526897a51cc43ac875fc5474b3d06ab,
  0x73431d667c7c17ab956c1d0ea32c63851d1cccf454eb17a5f9d68a93c67c0d46830bf32450d1709e0ebd23a8ab45461cd3695abc2ba862fc9ca8e2e4a12fcda4,
  0x17e688bf4091a31d0e9589917f153ae0631ce69b1c2ada4e5c8d12e4bf758b6b24bd9889b8a8cf324bf2f4b98385caf4c97f81a325569
          ]) (by decide +kernel))
          (br 130
           (chk 9 6 4 3 5 19 (p512 [
  0x72b707106749c267a1d5230c57aa5c638cbf2029d196ed63d14a2a3a2bc6ba1c9ab0d3230c61bc4c14e8c3474cf5187497e71abcc31c6439868935c6bbe556bd,
  0xda63982549a46397e549f4809e31d648eb1c6c93e4c331d3220ce9678519532d70a744696a182ed2d487659d219e4e8f6cb18667ba4ee1d265ab6389dd471971,
  0xc96baac26e3a3e8b52847d384709eea934506a18eb71835dc66f3b8d11dce63dcd7818b52bcf903d86384a130d8e182bb4045db0ce1186d743a6440d6a5798e0,
  0x618eb384c320cd110268a8c70aa50eaf1aa6899609cc33ae2e1526a96aeb30c6ab850e3accb1d7170e18097687428e149c27a068bafce97691726c877b8893ac,
  0x4cf2fdd611a638ff2d53d4b5353f465c2a10cf30d1a6a8772056a142c33859230cc762868902b543a8c378e36a9da6492d4fdc2a917e0ed063984d51a768d277,
  0x304f13b4428f2469aa773442025d97e429dd0331d862967735
           ]) (by decide +kernel))
           (br 85
            (chk 9 4 2 2 5 18 (p512 [
  0xa969e2137572bccb2792732caf21e2e4b4a92f495c94a6204cf25617ef98babc58e56ff21c3db5c8e8b56bbbcad418cb112ef5189b17abf3fcc29525fc6606f7,
  0xacf94057e3f4eb4e43e6cf331d2c3a58812a4ff52cef3ae322f45acccaf17a56afe5a55d7b3fc9884f44896d9e2b472a71b3bc3e65a8c9db1743b5c6b95e5a95,
  0x5ca624d9d6ef0a320ddf2d5a860b542b2d12e69654ad45f9c2853c6021aaeb2e4ed2f41ae86418da81b855a101b3d0c718b98a9f25d996a327ee97fa1c454893,
  0x2ec2bcaa51878abcea5da345da24818ea8a9fa78a057a40c658768bbc41d4255c9965d9175f9d319768bf1446d232bb428f91da5dc6432d51278e99f91f8bbc4,
  0xde23c4ef968b50f95f9d2bd1b5863e4ef12751906f11fa789df2d5784c5da77d8ca29e2af30e3223eada8ce316ae91de7495a76c65d7171522e47530cbb2fdaa,
  0xc3f57e71ab2a58f2af17ac30bd57a0661a8c45572548da819dee10f10766f4fc4cc4e378dd7e4fc6a97ea8a5ab38a13567e32dfe4f518c351e572717a22abd33,
  0x14b2f
            ]) (by decide +kernel))
            (chk 9 6 4 3 5 18 (p512 [
  0xf1d68a88ad8d3f2b48e95a9d988ef32cbf96b86324747cd2c17ebd1dcea628818ab841dd7ec333c4760e1dd868b98e3992d2753f709bc3f4ad1be9641bfd92a3,
  0x155f9fee127e3ad071d763384ee63b0cde15c7face222b9474e93fe965fc1c41c5475843a2eeba58ef38d15378835fb54a3a2e1d4cb5f8773798ec310663b5ec,
  0x2062e41c6e57a9ee13ad7e2f475912b923ee90cb13cae18a7780874a2507234bd8eafcc7618e140d9e40c83e6c5c91f38e5a5f8eb474ff40b54ed065cb6ae8a9,
  0x99f330f137a32731ab034dbdc708e32f56a15e873bc204ef66cc543b85e231cb90ef5cad4a395e98a3a7c8875a9febd14324e87789fee1a594f5c4af0895cb54,
  0x6bb17e78b0d7a30cbd7689d2f4a96785aa843c4b55d97e61af43fd5acf19e659da9d8cba48e95e7c9921dcbf12b5cb3e5a274a91ae998e6c93b4bf8c8cf0bf6a,
  0xfc70cb531ac91f41cefa5d1c418832ed9b619da286c3a5ce433e6b010531cdc25e9c638536ad78a1c8aa524c89914b4c93613f949d6fa775a892afc3c487418e,
  0xfd20d0371af458e7e3ba8663a0699bb57e1424dbac5798e5db84bd30c2eccb18f153adda71a06bf8c830e4e96d64bf070aa506618b94cd3639aec7199630d724,
  0x71aa45c9c6a13d8c3081619522a5730740cc74dafc639862e4a93acadac89b344ef1765e8eb61d2ced5a89b136fd40ce30af2a506e12062bc85408993bb0c4c8,
  0x2af809065ea643c4ed40a0658cc93b8515f2af27602a1618d70a9709ae45d968340ce30da42b0c61a74de20c4ea0ec31c23852735cc341a65d63acaf1927097a,
  0x14235cc74d9d612e865318f0314256a0c5dabc22ee11af33298a7b5dc61c2a9132ad152cb38c9d41a061a48940cf913a1f
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 78
         (br 125
          (chk 8 5 2 2 5 17 (p512 [
  0x2384a390ebd9785597acd26cb939e4a0f668b34af18ec911268b9c64b842347b2e6e243af64e2d4bf1bc871564c9c2f9055b25426897a7b1565a9a25fa2502a3,
  0x3cf719ee71027724a80c14e69b0ea4c91a324e1264de1450e56d29385f239ce11de3bc651213cef272770b96397a75404638ee80b24f63fc94b24e117e64af66,
  0xe5f9c22fcde19e5f2fc6fc78872ac7c99223b1c4f1fe8654d254b47f15e6b9573352c4d59ef70ab999eea59e4a586e8724aa29c26bc1506193057192f385073,
  0x3255a65864a0c73508af35cef2f45e95ea97b865a0c579c2a11c2659af1924a8982aac3e4cb43afc414cd1fd561aeab0af37afc5597f0528ea1a1ec63998ee31,
  0xcf38428a2ca6af74fd9e444bd3850e09f4b7f867ce5273ddce252c94d4679f2cd3848737837b2465cd4d782a0c579536b99e
          ]) (by decide +kernel))
          (br 115
           (chk 8 3 2 2 4 14 (p512 [
  0x8bf40ca33a6ba76a045f99ed1146c74689fadcc7172cf3b8ab2fd031fcc71725aa8d1b43a6c688cf5196e1a25ca8e0e18a5b9a35316e679dc5ba4b034da5673,
  0xa32517a4c9927783a8c2067f21d7e33440c5f7590ebf285061d6bf20d5aab0812f8f6638fe2e45faac5fb2455c0d062dcbf0f6c7345461b4b9315c20e9419038,
  0x1270b93baf449cee57a35035f99e83050cfd2775a9e21c7691a4cbac4ca0a43a22898f99e3f4688ad35ce45f95a5ccb45e9
           ]) (by decide +kernel))
           (br 130
            (chk 9 3 2 2 5 17 (p512 [
  0xb96e61be44696ea9c0cda32d47096a9a0c7bc74c94055232c6299eb72a4b51f278b2464bb4ee3b4d7474e363a6c759da314eb3ba026b9f23b4d7559824b552e1,
  0xf4ee618bf32c3ad7e659dc92af4c58e85fbe4ed63a8c5b9ae5f91a678249465fc1c8daac8733ea62dcc133cab2fe7e2fcb716ec1748b73b4c9818c12dced33c6,
  0x359171dccf32ec63ca0c2adae50a3b251067b9ae719d4e21dc54902893e49f9ec9f9923b9b602af0cd279d63d875afccb748c520d7a2bc669d6b719675bb45fa,
  0x202872aad72b27944aac3597e558f630ce3252c08f220573c897424ecf40952cb196758776b9ed0620ce331489544e9074d55069c9927c8eea192865b5c174aa,
  0x6b780a1c78a0223af1193011865ead57e67942831524399a4fd1d3357e7493310e8350c93c95d60f7408e28332dae20ccb06f0fd4c759ae8ea35c62f49297eeb,
  0x30c619d6819bd4b06f719ec6197e40cbf30dae07b7598
            ]) (by decide +kernel))
            (br 140
             (chk 9 5 3 3 6 18 (p512 [
  0x44c74dc742fcea6b9a4779c65f8b3450cae1468a120c20cb2c11066bbad0a143452d4c9146e31debf0815ab5c3846a5188388a1512214c7112cf1dea33455aab,
  0xaef719e2296a7922e5b9d6a34085ea8d11102b50a35085bc45367535d0e164d1131204d13a46a889467518275d157e1ae811d4c1284949af810cf4197e1b4813,
  0x5ae11961cc20d9e5fb2cef57a063d96e3fdc63b488afccd33d361dc709428d19626a04569c65fa2546c90cd534eb6ba22518af7b99e35cb5514cf8b945136659,
  0xa0d9e8d0a35f98e4accb35c4d90ea931d864d4bf17e959df313fcd75e8eb28c43b0d1aed296618d752cef3355e2bd7a1025e98a832629fa531d5187f9da36a1d,
  0xceb196c340a8c61875adc5e98ec34391d2e4f65144a5de388eb1d2e49498ec34d8bd1ee43b0c61d7429578bd2da779971d20d462f5350d13a9726f1d68ea8a5c,
  0xb4098ec31fe20cf1438f61075fa0c730e6f740cff61af46197a5f8de3342f8ba3a9dcc730c41d7ebd8e95a253074c5033bcff145062f4c76785b99eaf19e65bf,
  0x669d46b95a75ca43bd032e5435f95e3d9e31d23a37a064cceb0d1204ea9b41b3c1d5364a5064e52b35c7b8f73ad7e83075afd071d2528899e9
             ]) (by decide +kernel))
             (br 150
              (chk 9 3 2 2 5 18 (p512 [
  0x1931404eba38f99ad9ccb6b87eb2d3f4ac7ea7ebf0fd5f997171f280b5e6613ccb31d4326cd719f2b7f8ef35c54cef3695331256569ae894a454b3c77cfdeeab,
  0x9acb3c8719df6719e68b2c38ece891a263ab5461599abe4893047786d328835ebacb69df31322778405fa9f8df2a4caab45077a1d17418db2519260b2d7e21c6,
  0x75d9c41cd741945518c328e63335f871a2422622a8afc6bb44518f93bd7f315aaf459e02658d11a271d9c66b2c7c9c2ad438d138c66868af5012b4b5759c3671,
  0x1926f18ea356b3c5c8c31ae67ab4c12e53635ceb3c4cb19695b0d5e32c9b0eeb90dead51b845186796e61d9ca5ccde230c81344688a38391238c83086c398887,
  0x58ec30759d57e7ca522fcc761826c77b6902bf132c532d922255a13c2b8f64ca527745d06a31465a99a1f278cd5252d6724d4cd9587f9363ba0d921cc3a93283,
  0x1265d650ceb1ce52b71064d90e6b850be5317eaaa2a4811d841d06991f2cd958f98b8f73e4549f317948a2889408dabf2529b152629425c8813aa1e7e1bcd72e,
  0x2fce317e334ffc1a6c6b9fe659832918345e5e8897e2b4d7087988da754d8ad35c71a671
              ]) (by decide +kernel))
              (chk 9 5 3 2 5 17 (p512 [
  0xddd62e4f63dd561dcd11a2bd43ad4648c370b140bd324994190abf2028761893afcc57585eb0d721c665c9d1d51cd44ae0e33dee3b4cf558771b56e43a6e62f1,
  0xda648d3352b274d546893665ae471a567c97ac3192618b930d7ac529a7b9d31d9c877c748ea56bd3e465b842f52f28c87218de0ea519ef1d2b50b650bd618a32,
  0x4489b32d9e858ea5e0d2f912b0eca965b3c5f82c8d2bf7c99ec31ee9f97f1d10646d1f49d7e62a02eb030dd6bf418c343893bad46b92024adee3b9929b9a8e91,
  0xb26723ac4cdd693afcc99491119677d147fca5c35527e24e9fa66bf95a3638cc30831967e1ec8933d435acac5a8779bc5ba6eaa53697330b8d566632cf61debf,
  0x676c9c5e893c04ed8e8813b64a17a186879fc9c9fcad2f88a244063a9a9b4769d25e861c9e23075f9012b29a8bf88cfd0733d922f4d130caca6a3bd595088988,
  0x4a6c35d7a5bbac5e9924dc1cf62249b1366bb44649aeef0d1439470117a68ba46894693ab556b51865c97a4d525a88bd838819a280cd4619a28d8ed2f64b3318,
  0xea9b21cd720c419ae279fe81618b70711ad8651a046d4c8d728cad20e9b6484394caf1a2a31255fb0d7a3ad310ee519d63e5863e57a64c947cd6cb99491d2e46,
  0x9488d63a6c9f986af9a855cc43ca5ef92665ebb444bf64a1d60e13317ddf295c4793b8f94fc7fb143798ead24a8ea7231d5b0751b242b51d1d4da3b91d51840c,
  0xc443b6d33161c747e9364189f9d640bb4e941e3aa30833bd564cab432917619d3010ea2629fafd063bc989fb4547cd75583a8fd63d14c518b294d86ba8677aac,
  0xaca0cc546c83a9f331872f31eb997246cd4494ea3f53f0ab3cad3312d2b691b35418ef26c223313064aab30e67471035b97a3dc9fbb55654444
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
         (br 77
          (br 115
           (chk 9 4 3 2 5 19 (p512 [
  0x79fc0cb69d27fa56639eea784acfeb916c2a50e829d246aec5d8f698add06234669d6b731c19ae940b3ce63fc31c1c294d3daa43ae67e7b0b5649725dc1d4677,
  0xc417351454f274cad4fa38d12972917eab21c997b9438d8252854185ad9d8316e56b7095a14a92f837b348541a02bf17e37a8c265574f11946d4f5c97e809468,
  0x2b5c895a2aa17d953177074558a4a5150af1fd6a50aaccf10680a6475a35a247c3b45bb34a3a3cc515639cc5b97e3caceb18a8946ff58e621e4a7cc65623290c,
  0xbf464a344c91a56972d1172334d6405053d88d33da25489e7ea319a6499e558d2428b7358cf3f8ed3fd0e50c5da3e8713f3dafd46c71425b84699ae91d23b1ed,
  0x4bb1314057ec917e871d23b57e3ac7b80ab69906d19a7f2bc764fe56ab548f72a4a126410a5b5b90ec51fe9aa3aad235a28320e409a241cde2d8fb1f6cd17257,
  0xd344768714f41c2259a3160a5fcfc968bf958c2a3d4ec60bf5c91b532d9d6224b918a4cc14e90e2875d887264a105b6698a5b9327685dabcb710d432b3c8f741,
  0x12b2fc4ad72558bb5b8bb5f842a032b324bf5497c2eece0eacf9597e7f033e02b9314a
           ]) (by decide +kernel))
           (br 125
            (chk 8 3 2 1 4 16 (p512 [
  0xf638d71765aa8cc733d3228cc518f194545c95256b84cf7f9c68727e51cbf484ef989fe2bd2b0de5fd1cef3fdae41441aa4ef7b8c700f333bc4f09e8338d0eab,
  0xbcf7099839eea338cde77083b14c72e5466b95e35c6bab4d515e6b9dcde67bfc67a86c582a5c27c99e3baecd7418a920499e2c4fc9e3db848d51854a8651cc4c,
  0xf6d71462a4c1639726b899a5698c1c8ca56b9b84d537d1c5f97266899a7eb90d14d6569fa0c7367bdc1e4f7568e6549a238c9f95ea3106e118ed533cf615b073,
  0x2a4b92fcfccf1632a73318e56cad9a828b50c999c948306eaf256b93d8bf1c29597e609728110651aa4df0715a5493320dc24bc
            ]) (by decide +kernel))
            (br 85
             (chk 9 5 3 3 5 17 (p512 [
  0xaa3278cad1b409397784097e77b043697e96cc496a24fda38214d643ccd032fa8191995a37812572925afd54896a0a7ea04f917ea7ab643aa46abbc36ab67ef7,
  0x2d31e3e9094b4ce370123e38505b197ea998699d1e7e3ac769195a553a8a5a8daa4ef6b8b71e43a9726d17246bbc819fcc756a1c9593115a794a52b8186bd9c9,
  0x829e34f1477099b1f106b3a3f57a98d132d1128e7fc048d3058e56d532e48c906305c74729f1b77911414fd1ded50da8d152224a9304b93a45bbbd07391392dd,
  0x63857ad4ad6ba34a6a2a8292d3c505399867f1524d54529f3315252c9f47418b520b470f21d6d15aa0c5fc0438a2220ea280a36a9818e350d0332c829d7330e1,
  0xccd2650a50847e06bf485123543e59a6a90a44a64a139b1c368f23350a6b98ead0fd4092b20cda68890c652d7f8404ff20d6ad1204ef8e92115a769df1d384c3,
  0xa9726f1a512508b54c9b4968e94c992810d6398b9204f9238694ac8127a141f3051d46d66882a256a3e4ed22475ad5522a4b542864ad48577b5c8183d9ae4f2d,
  0xa5c0c50a0c2227ca0a895a9fad105
             ]) (by decide +kernel))
             (br 130
              (chk 9 3 2 2 5 17 (p512 [
  0x516a8519e730cf809ae790f2bb15e61976a13b83c4e99f9831d33da22fce12ecaf47d29252d77c91d06d5a946509c43db2c6a9da70a0e0635c5dbc5033b58e8d,
  0x7270bc49fbdd8a871c2758579769921cc14085a943073acee3058e4653911274c947156d52ed23a5d9ae7b8749c73f3556e5185da0eeb3dce1508c5186769aab,
  0x7c8be7598a774cadc5f99a1e3691dc369f280b0cd55a8d1355761a2b5518c11213e56a6d19ad1448b70cb3bad45aa8c5aaed323a4cf384d55482d4ee54bac30e,
  0xc3074a9a7b3ac68be4fa18a3ea8eeb53d45508e317eeb30cd71d67cb350a344cf1a23788156c7536cfc50e669791d4e64b03448f935c6bbac9c8965198ec52d4,
  0x27098a7723af737a64379d24e5ee818d531420e0e74ad4419d242a84ee1a4cf2848f8d2298bb508490d4fa3f903449bcda38d8e0fc78b25324b4f13dcd731e6a,
  0xaf119a7c9d671b5466b3cb999e153579468119e6aaa60e474cd1c651976d533cee3e5ae6f0f62857e8099267b845f9d6718e364881325c2384c91c2d740c3c59,
  0x19af940cc523
              ]) (by decide +kernel))
              (br 67
               (chk 9 5 3 3 5 19 (p512 [
  0xcaa35576841bbceb2ec5a9765498eed40cd78cafc50972428a32dc9ace501628f92a4830e277add015a865972bb18f39768809de76adcb911b6590a62b855af1,
  0xe4a9708b731c5ba9f3330e0240d2d31c61a22969f270c95ae5d8bb1526887b1d2b912cda3b16a2c90254bbc334a93aeaa6bc0d0650c31cf26b977333ad031333,
  0xad1dea931ddb1918e709866894b20c3bc1c6898ec51b632314711aa32dfe773456a1dcd11da7f9a3195d836b0c779ee385db19285728d0fd3e5aa1733f6187f2,
  0x972509d481948c1214304dab50775a9726285c85bc5bbce3314ea56a8cc72edaa2b4d5678cd22294bdcd538d8628cb915aa12edc2354cb2ec77ae4999de708b2,
  0x8264daef3fcf73156e51d862dc5bab4c37c91f4843b3fc81c6dda494f7688bb28a454452916e83972d530c778ee6bbdc3e56eff96ad42d4c54190208356d6a77,
  0x759d546d51316299e5bab456b04e130c28cc53aae43f5aa9a9fe679f270aa45d
               ]) (by decide +kernel))
               (br 70
                (chk 8 3 2 2 5 16 (p512 [
  0x216e379aed1204ef30ced8c8c53b4cf30de2264d51866aa32b516a56a32853b8cf28665bfc51b0cd796841b0c96a8eff1aa76ae54251c619db191872d35d7ef7,
  0x2d8e1da8131e0ea30716883b8de6d6185aadd5a2e5fa465dae90f63ad6e3548ea566bb8529408b71ae5ba04c30835bc0cda28b0735df22e5a228d8ebf23a2c9a,
  0xc1568679dcef579011013795e6d344758e33786f7f9dd6a4a51d1d6a7b543ad8a57b8475b3c3abb632324fd3b48a8dead789e4205de629a2464c5324789a277d,
  0x819d641b1435499779a2819feb53b43690a619ae31cc15691910af15c8b71ecb95a8d7184de18e42dcd4b1b478a32b910a67ab43bcc35ba0eb51be426b1ae8e8,
  0xa13bcc938c5c9e2
                ]) (by decide +kernel))
                (br 120
                 (chk 7 3 2 1 4 13 (p512 [
  0x131d7e41cc75c8bf5bbb430e56809015bbf46495238461a04853b98e5b8852045498e8988b14748ed428831fc3ba64b737ab462a562dc7b3b63a214ed5699ef7,
  0x1bc2fc6fa6c1c1b5325f63a3bcbf88adc4849935946c907b4c9424551947d3
                 ]) (by decide +kernel))
                 (br 140
                  (chk 8 4 3 2 5 17 (p512 [
  0x39aaa92b43b9d68aa0ea1a6bb45d9da819fe41d154fce340cffc185095aef20652c920e28cbf31cf60eec53b43eab59261b846695a334732ec793448141992cf,
  0x3559cb751baca385ba8d068eb8e9a2b51d0bb5ba0eeb94b541d56a1d488a6ac5152cd7b83b886ff71b0c408da4d4ad284ee3bc774d7064c4771ecc31865bae48,
  0x8a5cc7425f294456a5c885509dc628770fc8eab4c522468ae5063157e693225ca043b96e56ceb455071ec777794750dc62dc476aaef27e8ea86e3c191d4c4909,
  0x172d13bc5095a344fa3dceb3bd0b290d15a9
                  ]) (by decide +kernel))
                  (chk 9 4 3 2 6 18 (p512 [
  0x65465cb1eaa1f2c93f4b506d3aa56419c2d51ae20ca36a9c26f0769f8f9404fd1b53270b0c35df2759de639ef290cd4096a368cd304b51b532324d794ade5abf,
  0x327c9d77508eb4481a6932484db3f103510f68a9f275c6c3e4f32913541a56819474be66d708e6b93f14699354de3b4813f4f946d862649fb0cdb07051cbe80a,
  0x7535c778ef99a7e60e4a8fa0c76c74649de8eca56e29e6bc0cef131204a98ecfdee4cd3f1332433f419466f83817d326a89ea32e58e334eb474994ac215728a9,
  0x462a8cdf07548ed4b47f8cd05f54a04791f4df0714b6298e5b96a10676aa4b5838a5aa4b7989ec7fae2f9080b35211ad5acf3bb2440d866495e3d827eefa39a2,
  0x67bca56b2d2aa0f2c518ae33e56e28c7320c62aecc183812cfead35d8e22440a6460ca440a3a224816ba0e6f0b7509327b7787b3fcf935d3f33c20cf6678ef48,
  0x716e83bac56bfe52334f91fed59a8e328c5d946c51f4cd61899266399063bd4677708889dcef16e7f9f261a6b830e6618c32dc7b3b87f1ed52991323fd6e3e58,
  0x4583262d50ef113aadc8187cb34c53b8ed54a643a86a9d499369827cb0c92932ad86d619aa7cca42648367875ab2172ff4c4c7b89327512b7bb3c4c96ead6a8f,
  0x2bc344771f88e8fcde3d8ed314ef3
                  ]) (by decide +kernel))
                 )
                )
               )
              )
             )
            )
           )
          )
          (br 81
           (br 125
            (chk 8 3 2 2 5 15 (p512 [
  0xe1c4c52e45c8e13548354902871fc569c6549dd12ff06a99a5ea78be20cd14487ca0ec92f4873b8131dc4690668883345122f8ee49df2a111258df2879f9deaf,
  0xecd5404559e465a642f9968d6384f38cf922a2e4be65b1c20eb9314be63aa4419c67b438e72e50738ccb04e87409473257b2a4fe354c920265aa4bd0cb83ab4e,
  0x5d4467e112a9083a395abd27e63b9d7225b471ec509473ca143d98a5560e44c45c217256cc50539ce11c25dbe473c1cde41ce11942ca2470be5028708332c9e1,
  0x44bdc4490a20d565e87515c7753d271cf434c8809ed071aa8920d721f244d8c3bd3c809ec5fcf65e95ab1c9dc33f22a5e8bd446a218eab264bd9686a9326297a,
  0xbd224990ea5e9dcef4541ecbd989f283d44204ea5586598a754c97b2d1765e8f99687b264c91e4bd3b9dee11526897a2265a2b58e77ae4
            ]) (by decide +kernel))
            (br 119
             (chk 8 4 2 2 4 14 (p512 [
  0xd41883a588d2263211ad517e812f55627e55a0d8752c6296e55bac50996f91c24c9f27695689438892f4ad9dcbf1ac2dd425e97e831e25fc04449e24cc74f6af,
  0xa8bd54c5ea0cb7296789bdd616f2d3c4bd5c82f5e347404ad708ad2245ebac830ad96b85563dceb3341aa5356ccb5c99b471c665a0ca7a8a709d6ad8ca1c19b2,
  0x8eae62e6386f32ca1709eeab25e66a9e5c9d6a588915655234335335bd3ceb8c8e11724d30e732965ba0eeb968a11ac8e912b9173070b92fb1cf27b9ec2dcbd5,
  0x7312d5fa0c2a8f27b8e641863d8c730795b9c254a0eeb4688d0b7235425cbac669965c9cd022dc628b56abac14796e2d7ee13c5326f0e62252d20572284ad2f4,
  0x19a759558eafd4b1d67c85fbad1240532771f2
             ]) (by decide +kernel))
             (br 131
              (chk 8 5 2 2 7 15 (p512 [
  0xa6784359cbb1c2770f257c5d2d17a5dc1451cb95e8de679c39b41810d0283314ff2e462b8470bb696069a5c6467e32e133d5a17224ab93ace4bb22e3bab5ce87,
  0xcd8e99102548cb33ce756ea61927ca4e2fafce308141af4c5279291c4a1314730deeb0e92b5062f996af30e2e39c7f45c6f6891d296ff1ccc363a347c9c27691,
  0xcf1dcf27baf4409126494d1ccdec317e20e864b50527ee70faaf0c5346daadd0c39ce9409cc9e2f4e752c6f3b88ea04c93145f907431766195e7352e2e2fd431,
  0x3ba4a8aab4e310238cc53d8968916a688d11a256b9d12474bb2b50acf1317397e828b915a5cb9d052d41af16bf31e7e0d6bf20c
              ]) (by decide +kernel))
              (br 113
               (chk 8 2 1 1 4 16 (p512 [
  0x6c667f1d0e6379061bc4e22499142d52f4eeaf192c720a10282af43c5034157aab18a6f758d52adfe115225064f106bd91277578a1314cb131a3ab68ba0e3287,
  0x7bfc3250545e027492724294c143b97e5e96e4051b2d27319758b719ab59ddff3f09aa4b5158d2923e4cce455d0dd61e2bd1dd1798875c14c93fc3456a5e8d14,
  0x4c4e93f43c44491b2d1e64e4068658d538b85fa0351117469132d20241a0679a3893afd5aeb15612d649c50120d6e3b8d52b4ab3
               ]) (by decide +kernel))
               (chk 9 7 4 4 5 17 (p512 [
  0x3075bb57ebd1bc75b3c5f9c2659fe8d4288fa14ee2fc758852354d4557f171ef0310a773f91511a679d273c7cab448bd33cf91f2449da379dc6899e3bb2d0ead,
  0xfdf249c62b1e2a2d4d12a51531e3226480a66c33b4c93b8c713d1516a5f9a27e91766cb4279da668c78a99f1998b2c5488ba06831c45e857759fea9344c74687,
  0x409520239cb9cf13f6223c54713f2fe2278a0dda3b54d8ea25722bc88a254d0619de06eb17275bc58b1f0a946887688f1385052bccd04f31d323851abf132d13,
  0x64a81bad7e2ecc31d666aa44c96e77106334eeaf1d67c8f630ccd3ac8592afcc7345422fd190ab80a328182f5ce5a9dd0e2025dd3cbf50cfc404f1429a2eb0eb,
  0xeeb53c2f5ce7b9f2af418813446195f4f80a34266023accd1015a91b1d448bb39c43af4993b92549c809773f24e3350692be43b9ec76a8a39c77b6877808ab2f,
  0x59cee12bc264bb2a5cea3bad063a4194c344cc496c5461be4eb9292f1e29687eb34c3194a944cc492906f92ce8bc54eb3fd0c889c2639a222f4339c0df3f73a4,
  0x594a5727b9f8890bb4cd2751d7283297250e1334f64fc5554c066220ca613c649a240cfd038ad3c649f2324bb3b8278968951cbb5c889454f951c4550ab922e5,
  0x1d405e24bc97aca749db3f456aa2acb9334c396c9c4185310680b9d479fa4eeb1ee9389ea3a5e1ee7713cf6818f70d641c9d191ef210fd2bd0649d2180828602,
  0x4b47c9bc31e67470eea3cbcf722e7c9d2354bd5c88922a5ea5ee11bd8c474c92fa0222e97cc4f94fcd629b0cb1aa25d8a6545634fd56639
               ]) (by decide +kernel))
              )
             )
            )
           )
           (br 76
            (br 125
             (chk 7 4 2 2 4 12 (p512 [
  0xf2a695a5e77aece339abc9595a6885735dc61072b257113992739c7f95a5a9de7338e42106812a5ee2b457bdce34487f1bc739ae639cce382aac578ab2be02bf,
  0x608d7a9a87211c26b89e871af051c26b9213052f3f8cf35ce1439cc54c7f953439dce
             ]) (by decide +kernel))
             (br 115
              (chk 6 4 2 2 5 14 (p512 [
  0x77f4043bab43a4ed1fc708c52a907768ff9113120a55a28ff0154aeccf284b70d166976429c21d666afd527faac2fcff252eb418f70320e20ceb688832dd8a73,
  0x28
              ]) (by decide +kernel))
              (br 130
               (chk 7 4 3 2 5 13 (p512 [
  0x5abce1186eb808c340c7586920986b53ddae2a4eb20ccd35caf71a1c468812a4c7107035f94d3e5ae2dc817488d3a5a22dc3ae6b1740dc62d440a066d34512ab,
  0xbd8632c659bc7b3986f71abc17a77719ae38d29186a5d6ca58de7118675c04fe5d9392ec96952c333506b71292d5d661a72509555b8bf384af30d763e4e91766,
  0xc91ec6f1863f8de9fa52b516a618759bcc335d06bb196284cb4
               ]) (by decide +kernel))
               (chk 9 6 4 3 5 18 (p512 [
  0x46427bbc4e60f22d4f7549a242a0cc31125b4eb3e5015f993551cdae3446897e648eacd18ed5106ef19a989d644b5c3dcef65912b50cd224793dce641ab65aab,
  0x6e759e2d1418ed324af0f1659124197f271de78bdc81b1cf617eabd554b0cb33552335a28317e5aa022dcc73fce1aac0c334f12057e649a2e3378cd102204c73,
  0xbb3bcd120c41d553bd7e5dad477c045f85fa0d6a5bb148f9de5b8bd2ed7e57ab45b8b75a95e7cb5dd72d0895f8c72fcb73de062dc75bc5c6334b50fd3357ea91,
  0xac341afc5dab45fbdd6a202959ee7891a7e8fd62b0d6e1962ed0ec3077344cd2d596619cc21ce67b578af3345d99a8377841841d06a961afccb18677976b56b8,
  0xe17b314e5453f95eeb1453b5d71d01bc4310e37d8d7ea9418e636b855af10c55d9823354507246994bb404cb3447b992c5548cd21c4cc7370aed5a30c0628fa6,
  0xa0c71addd62f417e5b5a97ac31da5a97a689cc7b5785fa84a93f5c232cbf28a22aeb32d6a708815096e8316a8b90aa6c050e0e3b98de732ec1523ca0ce31cd0,
  0x762d4bb15a5b9e5062b5de30d964851170832e4e832ed33a29214d475d64e11fb4580afd0f551122143f4aa7bafd065d8791454d4853b4114aa3b84534ad57e5,
  0x2c6a91dd0657bbc30d06759deb71273b9764196f015f8d7242af30cbb18654475c44c3485061fcaf778eb3e602bf26617e837595e2fcd761d2d6a15abb2bcc31,
  0x59d6d4048b8eed716a609931f285062fd5e35c4fd0620e02bf43b0c3b5963fdc6668ff3f586196772ec94907a28eb3e49fc1efe658cb3e4eb2f4770ee6f56a0c,
  0x70aa57e5087b5a8b543a0c3b477ab5063b6061525ea0277a0c5b4d52f506bb2dcaf5abac5f9763f4f9
               ]) (by decide +kernel))
              )
             )
            )
            (br 80
             (br 70
              (chk 8 3 2 2 5 18 (p512 [
  0x13a5c6256f738ce952ce73ed56ff16e55982618a939cd1ac82e47d4195ad53b64218662b8cbb4060a27271c15d23b4809df3347cb08f956cb499c9d292e57eeb,
  0xf861c04a940cfb2b50e15a875588740cfe186a941933266bf3ec6aac32d2671982b849694d4a4a9256f74bc77196e9578774398e3f8bb5b8b7404cb30c3ea8b2,
  0x8a1e28ccd551515dab905d8ba5b954713b844a0ccf10680a1d5220cc2152834288b912af15e429dcc139a061542ecc12aa0cda6387ba0c8731d56c31967d8c35,
  0xc52fcab1564cd0739bec45d0639b2c6a956e32428297e20c733b59639cc93e5357d88720c73558ab4147771d14678fd5d9aa0f6a9558e7252c53564e3f6
              ]) (by decide +kernel))
              (br 68
               (chk 8 3 2 1 4 15 (p512 [
  0x455876abcab215862fcbb2ad5a102af1028731d8a39c64aecbf1aa56aadf6e107b4397e578c94cd767d86aadcc9718c92ec7cadced355063546a95ae12bd56ef,
  0xac52fd5e1f661abcc715e731fceec916e33d5a3e9fa2d4bf17485618bb52d153ddfe38cbf17ead106d575be42bceb3a474d6cbe19281a5656afce9928ad41bb,
  0x2dc405c67d8c3759dc8c98a7d99e5f8fe8131c7b9d6ab0cf758e349d8a6a8af66862abccd4195606d3aba46540d87051ee3152f3ddfe6688ba
               ]) (by decide +kernel))
               (chk 9 5 3 2 5 21 (p512 [
  0xd3fdc6414e7236b7818733fcb77b8b72fc969ce7dab43d8ed2b4e35595c3b5d670bc507439053243e457938bb738bb2e62e0db2b19aad7baac5597237add067f,
  0x6d4188742bb50215ecb2e47b10e66b446595a42b1c3ad9a6888576a043dd065690a3dcaf1ecda63902ef15e3e47b4387b3e46d42bece6ab17632c6b558a62b4c,
  0x46cad36b848090620d9b051f682be4439d63855aef428e140c8510e428b9758bf7caa47790a5f9b5da30cbb0e91ce43cfd1513595ae4c34188745e0264b341e4,
  0xe681adc404835bb8d0e7b0a9369a23e4e13455a3a87c9d67d9d5aa3ace17782e4c35498e7518f011a263b34779a2ad438ad1f6464fb54a02d50a98097656906,
  0xe778eeed3ece70435798ee1439cc398fa5d8e37f9721f43ed146a96eb90c9354ed908b7749eeff1aaeb19e65b348299ea58f26ab85061c2629da6aa0c731aabf,
  0xdcf9619724adfe77adc579822ecc32de0a30ce72ddee174ee66b25061d660adc4098e80b0c6a881344ea3555b193c430ccbac9ee2b5e2f90c7618c33055f0515,
  0xb721ce9548e938ceec315e67b345490233d9a76d1430dc6eb82867952218eba582a8db074559a355193b4f2af2ec3b55e5d98b0570a0c0ee6086d1dd5ec328a1,
  0x789dd862dc2dcc33565a7d8b730e96870f165bddf23bd070da5bbc43dd72749de659334d46d57c645db9dda38c20596a599a1bc757dabc76aed922d4c53ec3dc,
  0xa722a602c332dc68715e5c8f7484cd3acbb1fe5cadd021823bcff759ceaf6a8fd3dc5b90ed51d6809fa7b8eb3a632a59e2810d53fd013f5353de5a3fd353de32,
  0x818b9314b9c1ccb1968395e41d5263d1c408c55495e314b52bccb269fb01618af15e7fadc38
               ]) (by decide +kernel))
              )
             )
             (br 85
              (chk 9 4 2 2 5 22 (p512 [
  0xe4b468bacc10d72a9ec4b6daaca1e8e10143bac6b53cffa1857adc571ec6b30e7e08330af4c12b42067da24ad5ec855917b05a28779fcaf242b51e2ad3063ae3,
  0x1b5c6b87f2ecf15b9513066a35cfb7f8e91745b8febd1641cc4e2e62e81a1da24b5291833520659778cb474d763ab435d6d3057e569193a505348a9344adaca2,
  0x3aef0bd2e4f71ef33399513dd673fc5729e7bacf331eeef1155fa0b174188917af91f65bd6c39baea62e45ca14c71d65e9deb50832990aa9439174ac5fa5b156,
  0x6388199e7b202f954b2c2a50e2f53595a3231d96449216887b5f9337fbec084f11c5215c8bd32cbfa38735d844ad4bf808bd38496bac5ab2ce9419291073f3ae,
  0x71f2432b54c0468a322e63e10a57af482b05015f851dd6a7a02bf0872a95f1f0ed5ca031d54ba4328f71fed13e65623268a1cf70fe8181945474b54647ecb62e,
  0xf4892a8d268a0c3dd03889a2b93a8515fa609ee7ca0c3fc0cc3958f710a5c982ed2b25bc163abf256829fa16a82b447ec0cda0d6b54094d3f5030651ed7e45cd,
  0xa78be3c4f742a6ab90f110344a1c20cbd40cd1438f26b5cc7c1b4852bc2e5053f5ce2b9ee4f119a3c5d034182
              ]) (by decide +kernel))
              (chk 8 5 3 3 5 20 (p512 [
  0xfc64d5438bf2326aa0ccb57b8c4392110e7b9aeaf32c6b418af71bec759864cd2d7082c924e9c8874a2459196021868318670abd9630ceb2b680cfd29719a305,
  0x6aeb1aa7087097abf1ace975ae4d12dd067b17a2fcb74acd7618f70303be0e7cafd0620c2dbf55ecb1ae61a5a8c95b17e7b1865f9ae835b88349cc34b461bc47,
  0xf15c9a20eb3ba2e832ed7e02493d06bb106ad3445dafc6b8388330c30c72bf809de17a106492160e63b0cf9106eb6ba1c475015f95e5d85721c384fa448e75e9,
  0x8325e7f17617e553dc0a62b4cd7f071ee0c52d3dd6e5da25064055ec318615a5ca022bc571beaa3b5ce2f5de8cafc779868c95e379fee915a6b4191b3fbac3b4,
  0xe7384571c22bbe57e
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
private theorem sub_13 : ClosedState 218 (0x2000000000000000000004020009000000000000000000000000000, 0x2022000006000000000000000000000000000) :=
  (br 151
   (br 89
    (chk 9 4 3 2 6 17 (p512 [
  0x1b5450a4a6a96a2ecd52d5f2a74f85aa4a584996a98a70d1c305ab0f06094ea3b853e49d544899b055e857a4c15e4ac14d5499c35d0af556b72928e5d9cdcf27,
  0x5a9904bd4d5e98af55a15e4b9748ca12811cc2bcf91ce8a98a12990995693a62a4d22e715521453bd5096a8bb13a79196a110f4e5822d576f904ab8484ae44fc,
  0x90c2433cf625abc93808b92428485f5c8931dc6f98a6c29d2b409534c9cc8492a989734f2a64998aaf212225c2908e198af5764d4631f294a8a98a4c70a5284a,
  0xe6975c8e14ac49a5cf729cbb57af433d457093f515729885e9328199ee10deb9a38b9355319c89733e120e64d98b26dfa928c596b8426c731ec996797f311aa,
  0x77709f43c81264f2329ccaf53b3caf9193bd2b5550f3e4ea3346a87b7c9ce1212e538ee732247b708424e69f2fc445c249a5d2229c87aaa95912730bf4f26e6f,
  0x93e7a93f9cc14ad4ad297b870ab50f40421f47b6d4c26a70d1d0f15ca3aaa2b99733a315b4247e92aee87e0c8d9727b9818498357d5357cae6e584e10964f91,
  0x395f414a394ef529e66c2427a6d26d512e9ba124d8ef11143e6a3852d4458265cdc48996579de70a5d3e3d9011ea9f1ece12bd4ef913f514262752f93f474e48,
  0x6292e5389732c793a8958f33729e4a509769f0e61ccfe2b6a388d2b4b93665d4f60ca7cae6e2e4b55
    ]) (by decide +kernel))
    (br 103
     (chk 9 3 2 2 5 18 (p512 [
  0xaafa29e8e9aab5ea3449b56e9e28eaab84496da55632568d54e5214a5ea66a9e9b5c85cd1c5ca6b3928eaaa731b0e1b095b25a290f28a18c9343d9c5cd1d7733,
  0xf24d0f6714f43d1ea651c21d5a4f8a650b8417d0e2ba62a7ae43f5c25cd142576721ea649abe86bb15e568c1284a92bc9f9436d4d8b514e579964da7c752526,
  0x3350966ea680a9c8ca52f549a56202259928b14564829e42c9a9a02259cc739ea94a4ca9cae86af1ce286125787c9ab09c18a12bcb91cc399262bc6313673739,
  0xdc33160843eda4f94e7327eaea5a4ac4b94f4728a96cd5c294a2d7221e81ab4a915af512e94ae597430a76495a324ad46c64ca73626d3e405093065ea52ad28a,
  0x9878ea4fa6d723245e89b949f293569cc4fa1e8c8a714f530a7709eaf91c28cca55a549195a92112ead4652944572cb14e4c521819ea4d9162b456b847a864a2,
  0xf030ee4e8fe92892cd5f29485391250d845089543a9f354644a632f55a8ad1ea84c647f2358253ccd3457a93084a6cf52f4b51265a9fb03538a71ea46c0c3d92,
  0x2e40da3aa04f170a9a4966a9488127cad60a6c51c5ca1d4ea784b21d2
     ]) (by decide +kernel))
     (br 115
      (chk 9 4 3 2 5 16 (p512 [
  0xf926459f24852abb1765fad532207470bf958a7a3a2c50ca353aed7b310d5318e6315263d8ad335165e8871223aaf44697ab516a9924d4608d5aa4c7b26d5e97,
  0xe1a9c0453cac64ca4a99c3475f8d55c8d51262fd2b4d9735f28e5fa57295a8498d53f47370a1c84a4f295d88192aa1a521aa9b21d4e0c695a029b21edabf27e2,
  0xe40c52fcfe4e8484ca24bb133734fd53579093fd835399b1ecaf8d14cc9c3bd3c5c94e64d4fcdabd4628d2724ebb0892ed2651abe875b0e153a524d99b2e6818,
  0x5092753d5326cbb126af1262fea73f0ea4c89be0d6b51e4d5a0bf4d9164e50962cff9f993398c949d4ca35384aa4c93a52a313f939369694f5690143aeca7a1b,
  0x55364c4053d93d0c4ca8c4cc2512bb1c280a362ecb54d5264b546265830af8092aa3938af14657ad41c55e51db457cdda217e689529d2ec49d4649a549395eb5,
  0x6438cd424244ef27192ff2e48744a8c4f54b0cd462fc4cdcd0164c64d0c7b24e84a2448a024a9015a9379b109448f62f92d26af2a62434370890c153950e4e40,
  0x7094784a6c8749c84a4e891ec2fccd3fcc61930916cff49916384ff42512404873da9caa8509ac5724c5f97327b9a0
      ]) (by decide +kernel))
      (br 94
       (chk 9 5 3 3 5 18 (p512 [
  0x909bb5d3e5a93a8d4984fb5ce12d4f614340dc28ca9c4497668a7c29dfe4fab51624c49a9d2e12699c643252b7fd0c66cb5499c624c49c16ab2709545b855ec1,
  0xe438686399c68914649ca7b596b8b1aa909113c91615375514b57c87118d433bd12993c577310c6099224c6730a74a91268a7d7637835d3e5396b2713e4cd4f1,
  0x18c4d15dc60f6e1818f978a2d4e35cbf10f1f4cd35d4e7793e934b8873fc439ff3f16a92d14266e6a1c9c7cbc4ad08724d4e5f9113d9437c95ac95192115270b,
  0xea6d71ae9f26ead14f034589f1ec78be65629c2fd5a3aa2c9f87a5c7c8e3af8e34c88b24c49dad03126b55f93f2375340c9f8d78d89f2227b4eb8caf895d7ea6,
  0xbe44f9727f87f98c7b4cd438c8752b6521e43117d3f21c2fae448b34568f9b5bfeaa56c6bcdcef29caf053d2d336b8d7555ff291fe7794f191ae56c852606329,
  0x2a6e5aabc2aa85355c2a7948d2b8456cb5331c2c0c9cacc464a4f4e33442d68eaaafc2fece9b99268abc3c52a68aec4fa22789c222d1b42576a728e71a872ba2,
  0xd445b8c5315e5a9cc4993e56c942c2a6ccc99318e6a71c2ef5da24415895e55993a668790f95a122a493b44ac946e12aaf19692ba68e1344b535cbb07113ab48,
  0x66b984aa4ac9246aa0c75340d174d11b53a1257911355194267ea68af27dfe41429dff19445c624c499feaf1c624d5e9f232709aaa587fb84813f612a7459092,
  0x564e12e6416aaa3c9c4f992ac8e1b4a1c6b8535146b8a6cd82a4c21d464f8d74ac9f53a2c4f8d71aea2c152699abc14daee32
       ]) (by decide +kernel))
       (br 127
        (chk 8 5 3 3 5 17 (p512 [
  0xf94e60976b56aa4c4cdc212645b54995384f92a5cb149c896cfc7988b54f951a5c4d953a18f60af4314e99977532ce7b398bb7189989fc1be499a967b51926af,
  0x765ca7d1214d649dca927c4e55507d3d21d33534f964ad4b93d88929a94ad44a9921bd524faec7cb2cba96b4313e3dae662a30c12ee4e8884495abb182a73349,
  0x3054ea7a7c6f17b9fa1c43cb5760a97088964b5c18e52878e190a9d3632439a6cf73312a5a96125499a9e4e196ad94801a1c29d336a98c2d4c74d19288be4649,
  0x444b7a7e54a632121e9ab8c056e1315924450e5153918284c85114c9116a9cd4f5308718cf938c5754539a52439c69b0872355a5ca2d4f430c653aa61cc27e79,
  0x27d6a56b249393e17d5b22d0e6baec7c9821aa21d933902e54c85273696b2b89b49d2b4d532a71164acc9b8d3665967152d75d84db547b
        ]) (by decide +kernel))
        (br 106
         (chk 9 3 2 2 5 15 (p512 [
  0xcd473f4389f2fcad46cc112280983094989b464b92a4b50a728d536492629d278c96b4d0e65193ee127e87a1260ca449d0e49893b24b5a6884a1e5270a6662bb,
  0x652e2645ab244fae484916bf98a8c29c770ee6f1e5c229c8928cf9848a70c6b928d3393854b85091278d8b93c89984a248491220952a9a6629c8894329ed6894,
  0x38d368917e5a8bf2d5f238cf7425127343a9c4659a849ea1223faa4810e14264a9c8c9426339b438b93253e24ebf2d45aa1c9f7c896b84cd24c43ca45694e4fc,
  0x59b27182878a3c9c9b18e9a26e522d2851ad3309498a9a2d3317e5a88b66e8699a4c26d7e5c846d37535a8bf3111b5f8cd5a86384be45f96a7a8b28486327cc9,
  0xcf55684cdb5835a901496122d484c04c94da4c6296a284b539a4e719474e417f31266be82b3498a3287a52f517e3dd8364ed63dd028d8c12fc5b3ddea1f3014c,
  0x911cc9892e56a2c819729b2d42f905669019391b4b43340
         ]) (by decide +kernel))
         (br 130
          (chk 8 4 3 2 4 14 (p512 [
  0x9123267ec532c64be465a5d5e0f7278f6733158216d3db5d453043255ef95a871c8401582e1236f91272753853b8429c73314954895f270e17c89144a1d769f,
  0x684da4e5ab34548a751942af9fd144da4e6b92735d5e2bc90a652e1373368c8b18a4c98c22d926ba4e7340d4e26624686bf28c80916cdabc62aed0343b840e18,
  0x54c3f57a4c51a1daf4f1ae6595e236a72fcbbc1b26244cd9985397659d5e9332e862bc9e942d19ec870552bd019f8bf4eb349f8a2aaa4547270a9554bb5791b6,
  0x14b16a16a4a9ed368cc847c8a338c
          ]) (by decide +kernel))
          (chk 9 5 3 2 6 19 (p512 [
  0x3afc9f13ec1146af18abb09aa8e8a514bb274b52bd8240ca2b04b52ee6222c2d44b24579aef98885acc5553f4989fa8926229d13a760c5ab052618298b5e5299,
  0xa9461ec9b22c4850f434cc9090e46cc165c0c4f8909ec9b538871ed5e7303db24cb578a760d335f8c927ca910964afe42a31fa51836912ad214c543aedc21464,
  0xb51525696abb14e5d96a35d271e4bb0f25dc2706934393349c9319671946499769f0bb204a34fb844cc9f3999b15ca7519c649a1d2957be42549d60996718bb5,
  0x9cca316b4d3846317649c8d2d4459cce3a191b4452799a7c60992934a54e1cc87d0c71a86c91c6518a72128db2c8db2470a1236a5a8d9a29f1991b4dab426d92,
  0xf22662875db8454850afc3c827ab4b5a6a4d92133325276ba56ad2d53e26c4253e4dd34d74a4e15d87527c27dae70937254a44253f16a7b648b52ed3f275185a,
  0x25445924690f3f536024fc0fdb7cfd92bf56c5397e2fe129eabcb96b9ec2e4cb4f87b2b4a943a5c21d726497f31518a31232751ca7146fd0ad28c409cd122b45,
  0x874b86298d032426b90f4d25d120e6a72bc3254e4ba227b60a6e66324b90b9327062e54e48a1c5f8c52fd7355466d8d40d4e2d6a793cfc4fcb24da25920b5a9d,
  0x3d85743a9e0611631a06c124ecb25c39916af2622bcbf29d1629d362fd1287a18a72fcaf08710e4f9e50281a5c48a064fb042bd4e2fc53ace649ee7e3141ad7e,
  0xa6ccb4f897225312026ba1e44a9c43cf64492e7f438129baa12a70bf53abcf74d10e4d93e9710e4fa373114e5c8792553ec13997715a54a5c649120cd4db1457,
  0xc1043b367e272a32fe6260d7c305316bca413c53
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 127
    (br 73
     (chk 9 5 3 3 5 17 (p512 [
  0x8b0556454aad349f51c989679aa8f0f182558fe4faa73721ecf659391ce9c8ec8ca4e94cfc8c9159aa7d535790545429d466899f0727aa5c3c4b60e66abd1743,
  0x8a569093048f87905bfaaaa3c9c938bd2d67a2f59b150918295a2f4e7a5ca54e4b4aaafea3c9c0a71aab5475eca4629555857b15518539cca325231a7e46af44,
  0x8a99b331aae39c8972d29ca6f2d26f212429aa9ea60cfb3dcc9c976b9c9c6bae6baa734b11549ef6c7ccc4e65a90d4d0f0f1375a97a8793620f8f4fe664d53f1,
  0x13551eb7394fc9ca5a5aa893325ca7a38e34ce529093332d73314939655392999ae74b306275839eace7193d4c6324062a952624c4e1a5a9f21a69214a46ad2c,
  0xb14701b9d857fa38c12acaf2f63be0c56ef63bcce7232c8f5fd834cc15b0132ee699cd45d90665860e6f4b2b8cb3b8c10b662e0d4f4d0eed3aceadafe53aab07,
  0x5373990cdca5a6a574750a7a5a3e9a4d68a0b590d36fe5ed674fd4b2526595a2b8f66ac1c999c74daa8bdace634fd764fc1dcad9f9051deb699cd6024153f0b,
  0x592d14dbda7f3322283a8e522bf3d41e2a1ce9e9472954d15129455829b9c888ca6622969fa52ad14e65a7c314bd6b8539965a85eb85835328d3f1127e60855b,
  0x4b335111659ea9666cb4254bd3367eab6b8970bba8c1c092ad2bd825d95266b841ae56d4cae46af4c1a9e2494f62976544a8d3ca8e0d7a9f27e6baae43331ae6,
  0x70d6d291464b53d45494a2aa352e0e27f15297290c64daa707438569063ba7f290e2469424a58a83c552e2033d41c5ea8c9f2968294b5ecee9fca54e3147ccf5,
  0xe22334757d4d4adcc4aa7241a2b5304faf539456a6a72be
     ]) (by decide +kernel))
     (br 169
      (chk 9 7 4 4 6 18 (p512 [
  0x6224c15e9f21073350c8b4ac99a1c172429ea0a9b6794b02795a66d719729e5b5fd8f99a1c4f8e698ad27cb9d7638ce74f53321d6f4fc9ca8737578af27d972d,
  0x2ab8a9ebe50d338a84ad335696ab688b54b246495a99a7ee11322a4b564a733728abb88b54af6421d54d2f4f551441a66a39ae5dcae964ce2331242629823053,
  0x6497a4398b3d3362b3313d4054ea39514cc6a9d6a6a6688d2c80a22a186a92f514469a7ca541cc8b759f2579aecd26ea2a1299b3c3b9aea58cf66ce6573505e9,
  0x48735d760c54f1f5725489b4fcbb56b84314a94197635ca92ec3494eaf2253612b53a22b2a6cbb60b242ed4b5ddc20eaaf4fd516295154af6422be5b536c92f4,
  0x457a03219c87c90b6752c5dae7094e433cbb1c23198a424baa7b3c8490a72cd19f4fa2cac9cb1e6695d59563197b1d7d8f9e97fa285dc14a91ae319066695e30,
  0x25213ad4ec524275ad490952a19d671abcaeace739aea3aec50ea259612176eb2a642bd9e89e952399d6a738cbb88880a9c8338caf1326a96a4fd454314e57b3,
  0x1e45a6d0953845996a74f8eb4bcdc5754b9ba9e2aaa735c20e3353cdccf9fa8a52d379c9768316ac3a1241ea2c08b6b0509aea72579cc64b8ca5ad6286953544,
  0x13914f3f0ee1934b11a5ea2d012
      ]) (by decide +kernel))
      (br 161
       (br 69
        (chk 7 3 2 1 5 13 (p512 [
  0x74dd5a0bd31e6b194dc2128327d7a60c1c3567a679822f52a66cad4e41d4614ebd548a3b35372548728d726314ea392e4f4a725cc78790528ccd25e6e4dd5eab,
  0x4dcc714e9f2969b95c6395e5322aa321c21d9a4e60a51d4687e6c20ec
        ]) (by decide +kernel))
        (chk 9 4 2 2 7 21 (p512 [
  0x1d29649e67a1d6b593d9a93da39572b1314d632969f2cdc3c3167b154a907069469324dd078aa3263518c1314cf325198294b3aca5a2b33096a56cea5c3d0e9b,
  0x53d364e96a6a9ba0a9f16a66cac5cb9cc73faac4189f8a88328e4e0cf94c1535cd894cdd1949c9984f9ace393d3473a4f2b55abc9497218ce75395e404629155,
  0x2739c4fcdd4614ea6a7d8f4fca397a6488d60ca429c6b36c660a67d7739c95d1c4c84ae66a73457b3d28c9fc1482cdd2e146a88f9596529aa1e49e5b6707c88e,
  0x9cf47668b38cb1ad1f4d24e98a565a85a97b0f4cd3f5de6a4ae8ea726ae79e90f25a98a4e99d1c28e8f59d3f9ed350e2f4cf32cc99482b652c729aa393d99933,
  0xe6ea326251d8d18d3e51d1e15a5c977b5d354711a8a8ad07651dae9aa3b264e3248d29682a7ccf9bb2c9b887a571940495a3351a692ba3896a56f95dce74dc47,
  0xfd474e4c9938a395a8aaf4c999ca7062f426856511c65f3569aa7c51e0eb995f3631c7ca2a75ca5050becb9d74d29b3fb58cba66af99b3f12731d9ca8a628aa7,
  0x4a325a92728f075685fe4e49e6280d35474d47392259ca956ca54e4c4455275ed1d3517b295c85a545b3909bfa8f2724e41e8e9ac545c9062f53d3af26cfa8e5,
  0x878b52f48127e2aa72cec74385721c9f0ae1f8ee4f99e030c714e792557a0bd34a9d32828cd408a5b1d0e4f98d2e8314d2b52964982254cd1d6875ea0ae31659,
  0x54b4c902795382f4b59e99a16aa599b6b18cb673a9d1e13f314bd9387399e8d94a9e0a0da5e99e3acd5a5889464cf24ec52e4b24a52727a91336129a8b5c6463,
  0x1dc16e4e8aa52a71071b5354a89f87f2b16c54ca4cf267351274cb3427c895e8c533
        ]) (by decide +kernel))
       )
       (br 155
        (chk 8 4 2 2 5 14 (p512 [
  0xf3787f3ad3f25d1549c4c8428df83b3a7f6b5587717ab193a62e7e29b3fd198c484df9b1f246aae66296b3afe9cb2e99c9d474d47ca6a2e52e44c45314853ea3,
  0x33362f4c673a2a314244c6bd39cc9949074555f4d64e090cfd6753b2f6bc984d64e15abd94be44a521bdc1c96ac645c57065ac31d1cb59a383e0d930c9569727,
  0xbba9d4b01b5799e0b6592154f8313e1bd5f9b41895a0a596229c8fca6a22af5589527c630c133cc994c14afa2a96cf4b2abaafa72192559a3294451a4fc85373,
  0x6366c33e7e4fa576b4d42adae2bcab658af33d674fd7311129a8882ca6be4164f3920a1dc9f25282aaccbb58ab314cb888cfb388299a6f9c9cc5389f12748505,
  0x27c9ea0a
        ]) (by decide +kernel))
        (br 153
         (br 77
          (chk 7 3 2 1 5 14 (p512 [
  0x69a889529564c846a93223505266521f263b253d8a88d20e6bb8642a32beb694b5394b5c880b0687d3e5a4f62a2025cd3d9757cafa9c948a92aebea5b1e4287,
  0x5062cb6225aaab0514ea5a5b3d0c5a6c545b454d7d8ebb8a5a7e95d3529554198f74f1af5f70825501a7abec727e972ee6ba9d562a5053144698a70a52ad071b,
  0x7c9324fb8488b2444576d506f57d0f1ed8f53e569
          ]) (by decide +kernel))
          (chk 9 4 2 2 6 19 (p512 [
  0xb93e52d8ab531c96889254aaa9384324ee49d3eaf3d84489720279468f63f08d50e3c58cafd371f272bd56313831ecd52ac4f97ab29ab551c2a5a4e90cc572a3,
  0xf24a5213567e2f53aa70d527d2e839124567ac509fa721a954792754e4fe024aab4c641d154452d28ea2aa2afcc470d543162a88b34a3c14bda22afc873627e3,
  0xc629d271ece617227c8f4050f274fd56af27a49d5557d0e21e0e378c78a91549d3e1dcc704e8716f2a5923157b6535483a8e629ae9f0d8a92ec6685f41ea2324,
  0x255c218d7a29c4457a25ca767a0d9a2a47a95a4a9524bb8466aeec1b36bd9088894d49e438f55ae48392723d761dc972a22a55123c1c3d87b959354fc9d063e5,
  0xa96cfc17b3521cbbc069a82a7257e238f13fc7a5bab9e8e113cc72a41fc9c709534f0d77092b54cfca8a9e9c8c749d513869a31e235f90aac418c65389f35487,
  0x78da449ae41c8933cd73c93a4ae8a154d519abd1a493d1463b3cd719a9d078331e9c9395a97a2023da723fa3871cb4e18895b3444fc9d54aaa75ca52d8295f2c,
  0x6c528a7c9aa62b1cf6a71f25fd0ea38de58d6f51d354f880a8e3866a9f2b4a635c96922b1ab435c952aaa437836a115a548fa43890af4a96ba7c4fa3c549226,
  0xc55067189aa0d9a60a0a203775f5552ef5f90cfc648b29a5065d9357c86b4694b2a33f41d3e79083a574541a529d318cd33c8307741a1d4b1c6c10939929d1e5,
  0x6ba5c51cbb67a3c49d218294708762a55010c53869aa3b5c17b1190a8e82b1c9ea9735318d13da7c43894d54e382866a1e830e18391267d4470947329c6c107c,
  0x4144896a41431548cf4a98c82831242a5ab46b9f26aad4c6871063d8d13147b639c6
          ]) (by decide +kernel))
         )
         (chk 9 5 3 3 5 16 (p512 [
  0x62b96ad34455091cec49c6b9cfec223d0538eaa17e625cce332e71a9e7b4713d58f0623d4ba3a6a4d42b60f6364d96296aaa634d51d721ab4d51d0762a7e4ea3,
  0x265955b1cd42527ccfc8941ec73917658d563074b58d7a648c95fc5d96a63992a7255f24e55164c7d4fd05c489ca625513546c245daca98a7a9526a8aacaaaa,
  0x484955583eaf55ee3a6c9c51c5f2bea3a9a951c25ea5ab9b9965b183baf4993254753e524fd63554c19f24fd15b1af69893f554a5aab3d19331b5afe4f60f292,
  0x93d5e4c18e75b65ce3b1ce68e14f6b28e9a83b64b2cab1f21b47ccf50e8283a98a87414a23850516a5794ec905f3c90e4aaf4fa8316a508318bd9ea5464c854e,
  0xd399614e5c763949712c75155441c1438ea2cd27e7193f38cd566a0b399a827ed2b8af22f8e7630c719a9f93d27c87334c7d1a0ec617b3f27ecd21dc6a5d849e,
  0xa2ecb19294c57690dac7b2bc486d65ad6319a9c4aabe62a32234a8a9f6514f3d94862cf68e66cad3571cfc1fd063473d4fc5856b9e8a5d855b41e7e3e6722b73,
  0xbed71dcafabc19b35b390f4467a21e4acf4cdaa89ccf69aa29454e4eb90a9c758eb668afe1e7b47719354250fb9cac9e86bdad295b65a52d3d1d684a9ccf95a6,
  0x9a109212793354f6714e73d7e7a41caf2ac8398ecf18e7f2ce9ea6a73aed2a055ce6a2a2d35791659aa0ecd0c6418834052d55884a9d773d39866935534c14a8,
  0x63a732d0ab59ce396b3458e52969294c69a9ccf4baaca3848794ad74b1119a9391f225daab2cd5
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 115
     (br 147
      (chk 9 5 3 3 7 17 (p512 [
  0x513c650bf6a97a5acc4b295aa396af917e62aaaa3bae862fe31a8f632ec48a8f43554ad5c85d947631eeb33e44b7062ecc5a1bac59a7ea1abc7ba4256ae67329,
  0xc548ce4b959d1cd78f71ee3fa0d7760efe4f49e9935f60c0ea8f5995963d1eb657caf85eb8d1e96161418bd354bf98a2b6360c5d8c523cbf48accb1abdfa314d,
  0x4a8aae660a2f52b9ab8420cde4fbacaaab6418fa8ca444067aa885ea02913868a1bd832fc5e97ee17c89124ceb4f4f79aa136118e5f95b2a33f8290568e6b250,
  0xc579f93ebb498c5344bd93eeb13e4189f31c63d8450ce45fc9546f9c18bb2e44fd128a95b255f2a327a17df24fe0a83b18eb18c5197e63be6864f4f71c47d464,
  0xd96c49abdee24a932f495aaddc628b0a4a914257a559ccb583b87c8331eee39aed6735142688829d75f9a85aa84ad11e570c6bb7c82f6a593e7ebf2d49f3141b,
  0xf1ef6304e3da8d5e27e6d0919fa2ac513eaf28c629464fd3d4150657d8d765cccbac6b98bd98d64afad74b5c96b24cf70d19ea8aa5856afcd52964aa7ac5498a,
  0xfeaa31cb32be735f19a52c775ed4f13f368f75f3157e4f8f707f63a0ec627c332ad9724c284f9af9067b27eb1b4241c542f5396897eeb5189ea973f454649a29,
  0x76bf18a5db84aab343168618abb28cab2ce723e68a910bd4f9254e4496969359a7e50d4b5dabc8d8adad73f53d4b0c7b5d1602b1868c05639e892a373f3ad5b1,
  0x2f440566c51
      ]) (by decide +kernel))
      (br 155
       (chk 9 3 2 2 5 19 (p512 [
  0xd1d61eead6056651c951b1014a67e42436c952d4a55a68d0e6a07e99b2d5cb3cf74a4bd1a24a53f225725ed4c5c9eea99cc75912a31054d5a244d0c5aa4d56af,
  0xac33d66b3a7e33cadaca22b919262a4aaab865222c7327c80a72488c54fa6c3ad266897a66d2ca9b06709bc566862463696d160a1c26799b2d0bd3265295a2af,
  0x94d0e422c6b5a6cfd2d69ecd62aa320e9c89f24c59aa4fd29e4868a2434519295b36be752c63156651b84b189329dc3531666689d68a66225551524a9c92295b,
  0xa8e2b73556c6d2913e9ca0321a1aac335a20e64f5c8b50912b4c655af43ad075e956b9166c72b2c99482ba0ec5a9663192930e6ab60e4a334e11c266c44a5ca4,
  0x6ac92b496ce236b3b3c6b4acd52919e94c85722b4564e645cac7ba2a7ca0a9f16644aee2fa9e8f5e8cd424414fe679cc9891303212b36385c99b5351c82cd482,
  0xf8ad4ccc5362f5162e50959b1c82a125485f23d36459093989d6893f24c531cc92a728da52eb075669a290cc56a0eacd19e9526254e7e592628513f3dd37251d,
  0x8196a54929e467c85661e481539454682cd9e53a62f716a5ec86520cdaca6c66a9ca5ace6ab921290a0a22a7cb3505479114a47326a94d0d03222cfa96909214,
  0xc2384fd354d1848a91cc798884dc9424ac53cd2c96a06a2a53051d684cf4f79a9593847bb44759c2bd486623dd051d64fb14254f72b8fabd48acc12b2d418958,
  0xa524a4cf98a4c635a8632427ca0a4f66a835e899151515c266c1d151d66299ab524254d43759c244a62bd27a44c24e6a71251213a94f29628d14d92925290aa5,
  0x4253110649a87354a4a98faa19a239ad49aaf48086324a8315c6d9aa520cc50c335add68318c909475ec94a435375a3666a4c94c558a27c75a4a90
       ]) (by decide +kernel))
       (br 161
        (chk 9 5 3 3 5 19 (p512 [
  0x54b5988a35c9394b5d7294ae0e091334bf25a9c548e25a935424e14a9512d64a5c86698d0353a6c4fa125caec5f84c8c6eb56e0aab0be83a122b2f9bba4e3747,
  0x152d4d4e65dc4d6ee2aaadcd5514e50f3f4992d46ceb15fb2a7b35958e14257d26270a4d359495552d5b21270d7cafcae4af907ccb4f7c3a06ae8355552fe123,
  0x6d33d7f4e652425294164a2fce14c4a31c305839071c24fabca29c2871313859e2b33152d0915f5b4f67f358da4ca985d93735137399f9394152d4d4c65956f4,
  0xb3c70a7aadc6e7e136cf7b84b4cd3de569ea52cfa794f515093dc40e9e75cad2e2b71b0f733ec621cbb52d3d8da033f0f752e5694d3c9fabe2ed9ec998cd4af8,
  0xccb491bb85bccf31aa655e3d779f82a95f39afbac52e56aa93f5db845560f094083a94290c1c243074d97651b8484a56709ef3164ca4a5a369eab64946d25292,
  0x14e6fa96840643394f525ac907b5d4c5598e9c892cac9cc1d2210a84c1cab53d535d8c54955a3f4aaaf4c5081ae5aa6895b5e98a9113655ab4bb259075f4a304,
  0x107237394f5252729290156d3d496b24fed75f2429c92
        ]) (by decide +kernel))
        (br 141
         (chk 9 4 2 2 5 16 (p512 [
  0x919e558bf2ad228a89cbe577c1c968e4c56110f0319a57c458326af913166a96585512367e7ba8e819f2ad0eb41d6a8498a9f15e4458a28ecd42606c1a454e93,
  0xee962a683abcab222bb15513657aee6a2fe065f1515d54b595779a8f9414bfa9a072503b97e46cd55a33d3e26d76959f870dfd5b3ac4593e2b76da9cb42ad9b3,
  0xcbab640ccd3693305558bd2064ca6c56aac9ac2426d9a5fae44d53e62a722647d48bad4e4e7074725a9e8f788a4a4e5f212abbb35053de6a5b5250f9a9abc9f2,
  0x559115c84254e8717cb7a6c4399eab81cfc5c9162e475afc22d7e5cd8ce68198e2e4416fe5fd4d7633e47c0c571cd3d2fcf71d611ecd0e681a55725fc442fea6,
  0xd597ca0a3e49b14e88a0a4c64281d7c82bde7241e7a1363988b594b29ccb0dd54e81b35052c2f79ad4d5b2ee83907819774b07cab5763142d59262a6cbb538a7,
  0x103a8cd441
         ]) (by decide +kernel))
         (br 149
          (chk 9 5 3 3 5 17 (p512 [
  0xf4e5293e69e2ee6a14e7b23ebe07763076598de4d9ec4a69eaf9f24854e7ba225dd4d063349eaa70726a359774f2429c8d75f399533dc679763dea6834fd56af,
  0x399a9ee94ae69f5312a6499a5e88ad7d4f384e6b993d26aa2ac629c53a6d9b1552c3851a5e92e67a9f2d16b39a9860e5a4d62b472735f1c34f59be4a29659f93,
  0x525b4cd4c449696c3b845fbf4ab296546622ea98a038752e8b3530ea5ca68e2f5632e5ee2c648539399114192159a9c94a42cfaf8a2cc5594e4a3c4470ca4989,
  0xcc45fd6b66a974581833ec6b6b34b319a5fa96e110366ab259a96b9a78cf454ebb389e8ff030f6ebb98eb2ccbf4f459bf49e8cdb1a9f151674b4e6bf3514e4f6,
  0xd4b5c8bf2b36551e634f13f599475fa429c888a9e7a51cbb27ebf484206c5354b353cf5c21674757c2cebf3d28eafd2e622e4e12fe485835cace9f2914b2d6a5,
  0xaa6431566e1244cd9fd647ea5a24b035cd639f93f25a90acd63a58cd9cae48ca5a5b6b22cb6bae8fdafa722074757e965acc45fd66418cf4fd9a2724aa42cf4f,
  0x13d5ac1d63ad673db1adb5f2beb995f27b6bb1cfc41a074714b968eb3367a5a5079c85
          ]) (by decide +kernel))
          (chk 8 5 3 3 6 16 (p512 [
  0xdb462fc942d54e345673909b42531b1cb68e51c872bf3924498892a8e8e26d5a9cca5724a57324c4b0bdaaa6312ec6b9e3c4b53188dac17c83b18ebb9d1d7707,
  0xc5445d7394992532519206908af2b491849d7294146699339054afea688ad6a5a73312a6b1a22f9538f91d6424e12b4975997e12c5f3ad4e324934dca45e98a4,
  0x9b9889b94c5427b2975a633926a5dcbd57e9652ca5ca498c46a6a293982c943ad4f518bfd8d3959831a8cbf359532e619a8eb62b5031931125af94142b692ada,
  0x163324a7905a39a39ecd475afe70875d754753a12384eb1ef314f6a626d09262912b6961ee4397e56d8d535cca4b0959424
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
     (br 130
      (br 147
       (chk 8 4 3 2 5 17 (p512 [
  0x699aac9fa8c957a11e9f18c508d53e52627cc72ad4d13e55c6706b305fd453992ccca3538a7304eb1a2628c51766885f773ad2222470a3c44aa54e5ea7e8747,
  0xbe47912809eeb29aa1ec66c043da0c3da450aaa92509ca1344cb3dd3eb32722fd3992ccd561a2a32ad332ccc1a668328a166937ca535b1a3a8a3224e36950d51,
  0x911ed653dd661ef7b99892a8ccb1aeb53043451ebb306488f67583d93c91239eeb34f866d7727eb618e7a9c24fb048939d8c449d65549f344894ca8c48b06930,
  0x27e2785dbe48d488f618f0613c
       ]) (by decide +kernel))
       (br 155
        (chk 9 5 3 3 4 17 (p512 [
  0x9d1e363accd284b328ed714e7095e89928b327c42d0c4fc446b94e50dea5b5a22236d3869e53d7b539093d2844e59e758ea48bd464a8ed71af4f0f5a9abe52ab,
  0x493e6896624d4512e91324d724a9fa38cf2cceb35c92a7ea6bd1824d58dad8af3359e56cc12f6a63354f3ad6b3847a9ae669c216a892cceb4e532304cd384eb9,
  0x214a54eb6866c85296485994254b84f513324ca9709ea3152d5993c18259b84f590a9d3e19e4fad44f9eeb31ae3ad3992a9e8e3ace1324d72cc9f48d4c668f96,
  0x31c274c531ad6669d649acc49ad4498c67a8d54f9aea78d8cd3ac599ae9f0eb539ae93266669d707166538eb4992d4fa264a3ac60966cf324d794d1c2024d8b3,
  0xce60e68144454b26662bef5499639aabc32cd15a84b19a64a6d3557d0c579d62349f9084fb84eb928c994a9c14f83808a79c8e129d3eb31aa12e49accc1709ae,
  0xb689f7a99ab51254d91a12
        ]) (by decide +kernel))
        (br 153
         (chk 8 3 2 2 6 13 (p512 [
  0xdd7290e326c712846097e65ce249a9dd725558a12a45497e8728a9a8608ca5d97e41ccfbbd464aa71514464a8c9434954eab18a5fa5c6297e5b52ec1cb5c347,
  0xcf6a85db5582c8c64272b567ca5ea24abb32c4d9ea54976cf2ce29ccf92a4c4a54e6798a5faf5d62ab3f2325ea5c1a672465435363668a5af52224bbac2ed9e5,
  0x9a90a6398249a8468a6e9ecf19253f063d58e4b94e485453349e8e127b77539ef3f2ce4d5ee94d3c7b8eb3864294a5ea6ab2368c8a726d9e92ac61aa9ca9e9f0,
  0x384af3d4bb98f3f4e54e252f52a5a23accb24c7a9d670aec464e14e92ac90f6609769a94e63ce54213aaf28a60a7ab68c192a8457b44649559fa9d36126af129,
  0x14f273073dc1eca72a4bb70c84a79ab2d0aaaa30770c9441dd6a7af47a8e12d4a95160e
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 18 (p512 [
  0xaa7e81936d132c499d6516067093d4a60ea7678cf3d46597e54576871d6a71525fb842fccf334eb96a32334eb9cc1e8e252a714d3ae8e265473ad4f1b25d5743,
  0xeb4a4f59a9258d9c3036788746492a8ecd3845f88c966cd5398e2edaf1b55cfc7ba0e5e94e41d2d40d39908e192895252968c9304b52ee369f96d30606a112d7,
  0xc9384c8aaa9aa8a9c875936a771c6c324d53d6529aa8b031262a7613e5511ae75ce63658ca8a731b9292596a7e8e28e31a9cd114eb35ccc71d69c9929299a494,
  0xa6a6d9294721cc71664d95f3925b3d2a6d7a7aac18cb353ab6498bd2c6d72a288b864a324bd38cf756c7aa9d5114ead8c949c6e429685da5ad5564f53e54535c,
  0xa1e4f5a39eea74fa4c4fa024d9ae70921a2a962aa9f142cf9c89333c579c3019ed3c516a64f8eb556a25de32385354f65a465511aea8a7e7219eadd4c932cc9c,
  0x251c67a8f2d9e8f5166709ae75d1e6a9f19a3860e5395b1d666ce5351615553d24539a9a06871d670a6a7bc94759eaa7a3875d1d5f0e1a3abe171eaf71ee771e,
  0xd1a6ab340c43b84eb0669cd66758c95797641d364d4eb41d4f53075c968e54c759eb473d846b5ceb5e86ad1cc933c67abca3b5e7
         ]) (by decide +kernel))
        )
       )
      )
      (br 148
       (br 103
        (chk 8 4 2 2 6 14 (p512 [
  0x7a0cbb5c85d2ecc75085daaca7102a1264b3429152be7a9bc930389dcb3cc8f553a56e11ea991c2c9568814444088d12c81a188da8bd56a161539a2eb4257b21,
  0x166b3dc9c97a7310f5397a7bd4e6e38498c3d3f2ec2f612ad26ef75993f4e68651cf71d6879357b8d7371093ad3fb1a0670a865ad0335966a795cf42d64e5023,
  0xb29ab99166bd56903206a19668315659ab4819676b133a7d4c9aa8654abe56046ae4b34ad0656bd67221caf64bdc4b54db1a061d656a727aa0e7ea78ab5acbd1,
  0x1aae13acb3ab76340cd11c27aa73431933f53c40cbe598b38490e4d8a7a351121d724244251a
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 19 (p512 [
  0x8daa3de6337889251225493a7b0910e2ad26e122a64ed51c26ac4412256c24779529b6ad1c6a892b85821ef334266238435dee90cdc909ef339f9098ad4d92ab,
  0xe65995d4fcbf9e9435ae432b70898d1d3917a9885caf4a9a44d72ed7e172971ec70d7d462d6433303d983334fe8eaca9e3864227ea79ecac6b92128c9d708e12,
  0x9b14ebf2629e89ee0ed62fec62a3431836317eb3a3c9d0328e2b4c1819773f28e4d4b332d65534fd9e857d5b553d643370915e8af5495a51d4610abd3d643330,
  0x43893afcf724e7ab1c3dd726098e8b2b29e83acfcf675aa45facd4249d4306f2064eb6aea5fa8c5f90f6592743d2b38c71cfcdf3d126aea7e43d7e43a67537c8,
  0x2a8c9d034fc5a555488e275ccc1c50a1b497569335c8b926d195496b3116393a06a1843c4f4724e661ee49ccd3949e7e75d7c9f97e5c9eaa7a863d4eb99a6353,
  0x617a7a9ecb52e48197ac107b306d25acc442460d1ce3488ea977b83d9264ba443de4e84a6f313ac9b9d64de7e135373ae4f5f51851bad5317ef51829b9e89112,
  0xe51bac6bbe46bc9c62b1e81c254ebd0bd17f093d49b2d4c16abdc2a64e81a1245851952d7888c118a60a35c2c924e496665398f9593f53d3340d27af9333d6a,
  0xad3e4a120ea1a068b2a54e1e49d609274dc509773d2fd66e116a568f23ac47a228d15a779c6f91ed4641cad2d57e17e56a8d2e1bc75a4f4b24ebf5985fb84871,
  0x5fb04aca4e8493f4cd0f49d7ea7049e7e3c916916297e84a8c32c7f4657e3bc4cdf265a0e87568a12b456be54632c45ab52e2b53632ca34e86b94646aed5225c,
  0x8b24a77936bf18a43d275facca922275ad493925
        ]) (by decide +kernel))
       )
       (br 136
        (br 155
         (chk 9 4 2 2 6 18 (p512 [
  0x4ed551d9b1b2d6599a2384cda39475b6a72d4d93f25a9512a7b95e89103172f754d674a8b366a6e4a25416a92d4d7a27d2a66a146bb1c4b53e5a99a46a6e42ab,
  0x9a19e59b369f2d5143e59a51b45319a8e13353d35ca6ab29e9336bcad0a564a30cfa8a8e6ba9e68b358e29cd119ab92bcac99ad71aa9e95957c933dcbcb552a1,
  0x954857a485927b8c92aaa69265913a689fa237457c8c14fa6c41866acc9649cd59eaf2c6998bd2d52624c9b92a8c3465a95947554d5c6833d53a8cad3f5b54f1,
  0x32e66cf0cf5994e0cf354f290acc12cf290af490a62a7708a74e4998833150132ccf96a4b47669353852517b211334957a53d1dae9324a48a5635c4d65aa5a56,
  0x54e26ccb3842f5725acb43dd727099b2539854d3c1d66a7e9015494e1d53acd27c9aa42e11ee668f7d1cc44fa0295921329e29b598b93f427c815c8b9539929b,
  0xa384b9193254b536953dc4692a182d752d7a64c84258d732d2a458c97b8b192b4b3dd6612546d315397259a54f74d8e14ae7b4713553c5f3f572708cd3dd3649,
  0x17aa74c495a9f3d125599963565
         ]) (by decide +kernel))
         (br 149
          (chk 8 4 2 2 6 14 (p512 [
  0xb919564e128e4fbf6633f53aac2cc9b4f68ebfabea78718e1acbad3110a98a6b4f28e999aa9cc1d2a5b5592734f908d74c55916d3e5ae17acd5652e90d3d5753,
  0xc55919a40cb35cd3c5ca623da7ed7a399e0854aacc53d3f679936528ed72d651d7e5b54daccc58e19a334b933d366bd1d2e2ccd756460cc4999662075951d9a6,
  0xf99f89f18f330cd6389b2be0e832d427d6b2667ba3a5c5c9c241c63a0f653e59ab30eb81966a74a82e69e9fccd399090751ca394753acca3b467acf27e25a9fc,
  0x17653bac96ab33d17a6096a7594f5c8632cd6b53cd77094b3e662950e13e496cc48dd668e9c8c72cab9a78a72d69717296d94
          ]) (by decide +kernel))
          (br 153
           (chk 9 5 3 3 6 17 (p512 [
  0xc4f949a073f4f5070d26aa4a90a72836694f121a7a8b5f2cf631368393526cab8ca4a27485125b6cc4bd53dee4649d354559d59b470d5669ee8da43392ed72cf,
  0xb3e3e5a29c31c6c51d514dc96be1ef2d49503a9ae40854da5496af66260afdaaab23265853b855f4e4eb9e9ee3ae42254af89cbdda24d94f453ad5e46c4d9454,
  0x3047b2c6a79f8850f735a7825e6a98a9f2d4968f53075546361eea3d14e19685fcd48ca157290a357a46cd14b496d3d837c8a3a9f313ac9e9478d89592a9cd28,
  0x26a6393e4fc53b84f64485f9ec9f4da54fd1314d9c266a746b95e4dad59211966b57635143459a5ca0d4f3244b9d6709464d5729f0a2549d75f2c627c8925cf7,
  0xab8632a70a8af54e5d88951870c1c8954a6a25ae13358a17eb50f2c8a9d36516be57cf935464a5ae1314f760c9527470f62fccb548a9c04af669fa3053a1b53f,
  0xba6c5d946e196a360419936d59e0eb0831a9cb94dd2cf71f23d912a3928a30d551b34e1296bb32c6b9c29b0cd3ad7a26cc56a8d732cbf70cb45f9ef1b0d50f29,
  0x5f4f71712ce7bb5cbb5ecb54b2972505397643b15c21ae8552d7a26ca752cbd5c96b212cea59eed52626b9ee28cd75e9677086396aa59ee51af4519d6d52967
           ]) (by decide +kernel))
           (chk 8 5 3 3 5 14 (p512 [
  0x38b351c944c6069c9454e6363165a3853192a4e8e263472a725159a398e043e5d2631d4cb353c6d5628e53acca38f79ab26c58a727b354e6362ccb992c0d9f3f,
  0x9935e5a1ab6324d533acc99cb344da726966b3da3aaca5a629c90792a5a41c42a962cc9352e36bd908819271b41d21648f74f49ecd49ea731b0832cd7a7ccb4b,
  0x477b854977474385ea7aac9d7473dd4e930d52f5ee1aa64cc52d4e466b1cd7a784e572f74d4a9b06bf0f79a9aaaca724ea2cad9355c9c275a543470a75ab65d4,
  0x40e7b4718e2cd5f29eafa6abd13da79ee9ab24539eed5a989ca0638696871396ba6af70eb7193654e9e951d63adc73da3a7c9a97648a72759353ad3e166cf19f,
  0x26cb3206c721c96896a7280acd8340d9a2736340eb22cce1
           ]) (by decide +kernel))
          )
         )
        )
        (br 124
         (br 169
          (chk 8 5 3 3 5 16 (p512 [
  0xeb8697251338a8c9136a19698aa7a9ccb53126a37a9e324cd266af4d8bd2bd164f50f29d672b6785ea7a5ad3d8acb53108b6795f2b558aaa72426b2a5a564b37,
  0xb85b15e8315eb35383996326f0e4bafe5f8ae6be3c33ece6b97f4f55cac46cab49a561c283943385071d698a559f472aeb210767abe77a86952fcabb388da665,
  0x6a9cad64d92e599754e59e15c9712eab61ccfa194353c19a5ea965fa4e8e872ae369f8e119b6914f43c6e672d136578549669b2729eabe0e46e8e19b4f267474,
  0x26d4e5dd3941c75cc50e15b3f67d5914f3514e8ace59a534cb0a8b2e9ca4cbf9fa1ea7558f53354b15169ce166a9735a388a95f4d55153b3c29e87bbaae671b2,
  0x9fa9c66cd4468a7b34eb9aaac77d1c
          ]) (by decide +kernel))
          (br 154
           (chk 8 4 2 2 5 16 (p512 [
  0xf53c8aa569721e20ce12bcc995a4b674a8b31475696695d8456a724de569fd44a1a6e95cc59a3d54f3acf138456d51454e2409c2cd998538b35366ea3cae7acf,
  0xae6892e1d59a27c9d345159eacc1769f7599ab5312aaa3649c669455570afc6b922848d7335094e4aad8706c949d1c2bf3f8d91b4ac7595a4da5a24d5e7acdd3,
  0x7194f27958cd32e6eb31765a8ad196344bb3cacca2cce964dd4b11b27518989eab32a4cb24e24ea795aee7a46c9f4c443c87dcc92cce9649d464fd319eaec4dc,
  0x4055e1a2cd9ca9a2d4af4fcc78aa3665ccc5f893d9d1b9f9df251c64cdae538e335c6497ea73dcac1cd9ab3931495463254d9ecdc2fcb5354c725453b364e1ea,
  0x14d4e57346c43e37432ce9c9a25a8c6e32ce334c7ada8c53539719468dcfc
           ]) (by decide +kernel))
           (chk 9 6 3 3 5 20 (p512 [
  0x6e86cf2fe561ea77cb483d143d58339273250c926d5a5e96a10aa726c93b24cb49b3435d268a99a93a8cb293195a1e5852530545939272a55143d2d49d2e6747,
  0xb3947839b927147372d57a46d27a1a4c4263638475d9d2acf9293729d3f324d717abb0c159d2c4d9272ed152d4a117481c18a7a190614e8d25dc66ba54b9853c,
  0x2f4ad70a543c90e83a7e4b531584709124da0e3da55674b0799bd9c779ae568bd1ee962266e71a0e9fa8c9c9aa4fa368391b297273be9a1824a95b2746dc212a,
  0xe9fafd0e38432706708bb2d4af8b16af115a779c6bd1769913f4327ebf518cd5a48da8a9ea7e851645ec243cb04a1afd4e939393958c5dc9ce341c9ca5a80942,
  0xda9e7b4317a3f9aa639762ccad31c48b44bb3796a2ed02212ad648ada1a8c2ed3e2ed32508709ea8f2ecd7a58eb384c106ebb306a5976d74a88312a576697e1d,
  0x62b4e10b3baa4c77cf44daea70ac7592864dad6bf98829c8725507631092462a6a95b29dea4f531a581b29d4b2b4244a14e67ac11d639aed2ab322a4a8531d65,
  0x1c7796b50dd666af465976b597ee187a7e126a599b4519a7a89f13e5e8f6adacec6c184fd2c9b63d262fdc72d1d63ad2aa58b324d9b3926e29c936697f434fe3,
  0x386d664cf6561c24da564a3aca726cbb936af2869fa4a878db3c5a97a51a7a405713bd9a50c569026ab34548d5778bb2d4cba1959a8a54bf09fb398e6696a5fa,
  0xa2c9c8dace8aa7b371c65658e8da1e8ace43267b3315998a6e13737a18bf28e7e99c9492a66255ae204bf53a6f2b2864dc6f25d070ba648df6714e9b9765e931,
  0x2fcb31515e6b258d5b9e8e39f8af
           ]) (by decide +kernel))
          )
         )
         (chk 9 6 4 3 5 18 (p512 [
  0x3354a8c94852a43071b494934fabc58e566ad9c059e0d53b2d64ae6ab366e28f1b4ac356367ea7f3729f339eb3ca397ea8ab21264fc3cb4a873327a66b3e3297,
  0x98b4dcd4d40d1b232928b393a7c8ddd4b2a9ab0a368191b8ccf4cad9e7f4723632cb92568dd652a50d9a4652b166cda38cd19aa3cae9e232c958d4759d599f95,
  0x29f1eb9afdd653ca593e9ec6c9e94619a65cf4bf27cd567d5609e4893e6addc0959a094f54a95d272711b1f8e62574b4f4af3724e81a6e9293d4f92549a32a75,
  0x9af2d1d69fa6296cdd575309e5d4cd4deda959754f4a893a8ca4cbe32cbb2accd183244a9659364f927539769320284a6295cf460e4ea1a0696a8c99977a1887,
  0xace2ce7a29e5737051a4ca758e4e8ca06566373f1ae92a629593f14e95d2c87d9cf617a65972797584aca7a5a5b375992b9e8d761d5f43c5361e9fc94a7cac8d,
  0x51a7d2b46d0317f330cbcad1b53ec651a87310bf93a3259e66eb032ea250cf4d52e4bf3364eb314613ab31b50353c9b66
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_14 : ClosedState 218 (0x2000000000000000000004000009000000000000000000000000000, 0x2022020006000000000000000000000000000) :=
  (br 153
   (br 93
    (br 151
     (chk 7 3 2 1 4 14 (p512 [
  0x68c8e135e362b56532cc329c7faca74b8d8249d1da1871d1d3d50e5b0f15a45dde535fa2369f90e36a2a93b14af1f4956488a98277c5c7b1830f769053f5aabf,
  0x6b8451ae445cee2f9dee32367f92657b5c6ba6c474d7aaa5aa2a331f12d324a7a79ae47cd725a578b56ba247cb062e38496be569534c177d2c384896b9963fdc,
  0xa1324c518a5
     ]) (by decide +kernel))
     (br 127
      (chk 8 5 3 3 5 17 (p512 [
  0x9a53af20e3e58e9494f5bd2c6f25671c3d363a44a8955e95a8ba564c4e12b67eab25288a6ab56b870a1e63cad07297112ac5aa1ed729f292565192b6bcd5732d,
  0x5771d554b20ac5808c538d051c6c187b24d18a8cf4a8c162e157611bd0e3a5059a88baad6e45d4731e560fc95595291fb9b838f928e8f1faa8c1d01a594f38ca,
  0x87a7894d6e0a4d4c52ee3e6e21f3715a44aefebba3b7538cf2a7d467a33c3d99e4a4f3511c6959365bb05d30f16d49e429e894cfd638299b52cfd6295b0b749d,
  0xe8a37a6a551e49fc849fca5c654d2926a94dc539539071c6a3aa670c8471a0f2916e4dc76aa63c41d3f71a97174767b05098c9e5649d2b45eb61f31d3f5394a4,
  0xa3cad4f35d073146b9524acd7749463560e3a5354769e56d8f53d0e0a73d68e27a88da55b5d71e11cacd71da6ac1c9ad3cf35129662820
      ]) (by decide +kernel))
      (br 130
       (chk 9 3 2 2 5 21 (p512 [
  0xa4bd16e9ca32a12ab8dd625501196cf224f91965f97a222b5264bdd2876906cb50cbf60bad1f939652874d0bd30e2e498af1959ea3e6c4b519a3d2c49afe0f45,
  0x4a9ac3d4ee10de106d125a7a885474f544a36e310e57b2e2e08971888a0317d7982830f171a367aaae3e1968fb052da5860c5d7e3e4cf38d1933655c6e8e52c2,
  0x35556321964fd7f1717f1b9e875afcf54484b5ea5fc7ccb17f3d404f910b1950865c3ceb2fd3646c41a1ec521ecb1064f53565c5cbf1965face8bd1e8627c5ba,
  0xa03179f84197e80c5ce93ad5e31432dea53a02748c320cab759374313280891b8a3274c7c6a992bf6088bdc42ad0abbd0e371d10f4851b6583bb047b3ad7e13f,
  0x665a0e9f30d82182c32fca1c5ec633c76912679f3171bd1f57c9c759f25e8eb3e4d155a322a59e1131733cebb18eb136a699f1f10f45df2679d7433c9191c6a1,
  0xef510223ccb2fdd68b8cb47d9e17e74a44f5449f2838c561867c5ceb1d27c9eaa732d1f41cf20eb3457e0bf8ba3e868faac8fadc8c96e6291e46a84314f529e8,
  0xb48dc856923739a98c32fe52296c3186a9aac37a7ccf2ce719962cf514e6eeb6c3e6a2a32d4852924294d54659c71919e8b93e2652955d0e8e075d451a8caad4,
  0xcba58de66ca9ce75e5dc8c9049160557172fc60ad2303519e9e28c8604adc3e2e8fac7513a4f14e69ab291746c696d77d2b6b3c3d630dec5ada45d67b189387c,
  0x3377751d4b27c56dc613e
       ]) (by decide +kernel))
       (br 150
        (chk 8 4 2 2 4 15 (p512 [
  0x17eb54879153f50f8b8ab445171fad55f88ac5d461de60c5e9674cd4bb8d751ada3057e33ce928c61a2faf1aabf838ef3a61e2fc3f57ea59d7171d30f3bd7329,
  0x89af46d4b8887cb5c52e22a3b0e2e0ad7ca22f122e888d14f956b575855be4fd31288b1435a4251ab5c2bd16aa58e37c9c251c43ed6a392ba597f177a9513e51,
  0xab2e29faa6a3e6d4608a469fae15f87cab660b8457b2464aac709f2b72ea7c9fac3a5c5c5598664a027c861a2e8dbc58a3e4cf7e865be4e94056b11236778d79,
  0x52ca321e3bd0f9e91fa5947530fd2ca3e648952b457b24e19e8e135ca2992
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 20 (p512 [
  0xea591d778e31a2809f2ab8d8ef3c53d1ae789fa3acaf514c177d2e2e35d5b29eef1ae989c2f11518e8c0b5e2e67cf47ca2e769179ea1c3063a6bba48ec6e1eb7,
  0xea2fe3a4f8f58bd4c3e4c360a363c4f98eb241af512847c86a9cb062e45cd7a9bb47ca6a45d359388bd366226e3acf9e9470f18e91d94b3dd30f051be5114663,
  0x35d82c3a591d4a4c1324939154c4c1438c1284b532527172022253145ceda88f560aad7e1aa64a4c6a99280aae363049a827c7949df5f24d5865f5355ec5c4e5,
  0x35c6b9eaf9224939ea7ca5456c936ba1c77a0e49d314a90f4723a709ea47c35c9bb3b16bc90e8fbe6a21ed2527d6b5dc9b35c872549360d4c49df22f8f61f2f5,
  0x280a36c333eaa2fc4762e3d93eef1864f55efd2ae321c2196f9578bd35477a55831722f07a5b24aaa9e304cfa9a8e1e55d545358b87b41c3e6a2cc9e5da53577,
  0xf926ed2d6bd0b5b8b547896a2329f768eb3f4f56a8f53c5f34783d2c4f451a7b61485c259cf9988ab8e89b4748399f3d59ed2236ab11b5f9c69595683d1c839e,
  0xf8f53e5191d63b4f94056a47d4d3e5e21f2eb224f54a929384344cb75be5011da449f2f13cd44af2fc464e17a9f2c18b8b50a33c851b84c63c4b54fc5dde1464,
  0x47d4674a3690bd433e2efd55c648d9c278a4e7786bc6ceb0e13c637475589aa6260bd4e33f449bbc8aa7e4753f76a22f18bafc8c86196c61e94791dabf466a28,
  0x71f2c345cb4a224755590e6c6b94712ad729c6b99f1f8d9d650d698baac41c67a4e8fa6a8e8efa3ba52124e1c71b28e8e8f99e8b9bf3635ca747c51c5c6262e,
  0x223
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 91
     (br 141
      (chk 8 5 3 3 4 18 (p512 [
  0xf0a1a6e3af1688d10bd2da9d1f5c8409a2f16baaca198a158f64d9054754345d5613ac14c454b0dee4047b4951d29dc67793730ccda8e3bc1471a57113bdd6bf,
  0x8cef1deeba185ec5b4dc74ad9c6a18ef50ce323bad4e30d2195d7ca399a8296b24d4e45d059e8eb35cb933587370f13e5370f26e8f9025498e2049113666c151,
  0xbdade9091750b8cad0d6b911771986d72424c4eb4bc3ad1d4960a97823bdd2fcda8f977184d0c98ea8e8897156e0a475113c65ee3a78f707ca72b8d154f82b
      ]) (by decide +kernel))
      (br 117
       (chk 8 4 2 1 5 19 (p512 [
  0xf76a6e6189fc74c326e0a2f4ad222b51e461a7488c04c12bed1c164e77afc50d3665d3f4de564f8a1a6d7238d5a27d611dd4b4dc78b5e2e35ccd3a54b7797f2d,
  0xb89b33e332b0ed3e45ab043c5f29d93b5c26e325abbc498d524e32559c645477d2de210a93156d71af2b23a6ba578129bab9b862912b69c55b82c5ca99434ad3,
  0xafa9e0aff2be4fa865587493af171c9ca98ad278d6558770ee732adfe8195352c4f52166e7e771c27f95a28e793357280c0cf94dcdc3fd8a142a714281a6cc39,
  0x13f0de4b8a7a3abf0527e090db4e2e3494a73a60aa5d0c8e91d2fe2031d4b956e323a909c6
       ]) (by decide +kernel))
       (br 149
        (chk 7 4 2 2 4 11 (p512 [
  0xd49c5fd6b3cd7dfe3dd5e1f2d7182a2a629fbfe5ae3121648579ae6e1d3539699a3b47fba45ab36065f8f940e3e0626b2bc579d266d6c2725e2e22ebf35e1ec3,
  0x5f33c5c87341bfc989eea2a3aaf87492f5f1d33f3ddfe2e4bf76a6c3de2e7c8c9464f78e94747d176b93
        ]) (by decide +kernel))
        (chk 9 5 3 3 6 16 (p512 [
  0xdd5e344bd2fe3b4524296b5c26cd52fcd78ea22a295f1f0278c6f146522579558f9ff271e2989054b5fe6a85ab5cff25c838e82dbfd1fa288abc51993c5d56e3,
  0x620ca37f863514ff61a3e7b1867f8f731c54f17030f1b6c7c32632ef4dc752e30d1f5f9032429492982a5a9fbfc5e8d11a22740e0227effa197f1d12d7fa0a3,
  0x82bfcef14d4153e9f9057f9de40c92a07053bcf1bda5e9b12d7f8b39de9b8e89b6189b6b84dc751740cde3fc6b26d076baf87b8ff3198e4c6064a5de30e3e9b2,
  0x12d1c6be42a3e304f9a5c5c1f276a1d2f4dc3daec31ee27d0347ed647cef40c7ba331d2d681c1496a0aff4d8d68b91d30c6b2626a88fb25198ea6d173782727c,
  0x29b17274d6c3c58a5c97f179b95323b194b49fab6a93e44653725f4b4dc0c5c86b3a4fd3e697170bfb591d3e5370f8f8e908c38a029b90626e41a6d6aff49d1f,
  0x6d723a9f89696a80ba480ae4c97f8cd4161e62d3f1d262bfc5cc3e8621e93d2ca5a9a8894d3265287a04770bebda970329b175f90f3a4bf40c81a0a62a027f9f,
  0x1cdc94a3a5de5e27a9b97ec125c4ba8c7f8c9474709fe89495823dd2e98a6e9623a2bebf43d475cbb47fba5574318247452e52fd3a48796a4f5219bb46cbbfd3,
  0x8cc747ba7f4528f314dbbc1ed4b8e8462972f415371f12e608734fc3a6ee5f3fd564a43fea6a3bf5013bd051c2484bf989feed4d8ff4147099a18353989ff7b1,
  0x2ac9b3b49fa2b45233312961d50f4642fd0fa6a7e
        ]) (by decide +kernel))
       )
      )
     )
     (br 151
      (chk 9 6 3 3 5 19 (p512 [
  0x5cb847592e3a794d4f465e9a26d82e305ab0d36d72b6cb9aea78788cabcc729e57d7d0fcd9153d48099a6a9ea872bc3850ecb26c931362bdc68f877a7b0d7f1b,
  0x3d35d5b24d5a5089ecb5523256aa1be5962ce67a9a71a743fdae21dc6c118209b67a74c18cd0cbc943355353f63294cb5870f2a6aa9c23bce32a6a2ce51d1975,
  0x648b529d269b32c9fb0e06bf08e9fe5fb25c61297f9e2e317eed3e4e133d36a595b50d69415034a50109d1e5e2c91559ca523d4e1ad8709e319a1a06cf09f4e5,
  0xd2e3e2b660d2c8e86e57c974e5d2949eacb1963055ba5b5e2e26d6b474cb1971771b0c3047b182386028ac5c8eb8d9632c57a7f1d35d6338c7b619361ea66a4c,
  0x52962827bdd5f40d724fc51cf74bbfe8632547037c0ad6f750d965f5194b48e982add2d5f2a74f2aa24294ad52da5bfdae0ef0518c82c0d2d161a6ab69c98e6b,
  0x35ac4a696b4a8f4347e0a2bee33bca1a3e77d2c7195a52d8e3bd4e474ff29d2e9b64905182c91c22a4b5649ec7094382a7c5a897649eecf65c0c949fa40cff3f,
  0x3ef9a58f92331d51449a86ed286b3aeead88ebdc9f2bd2d7c8e13d4b39ae71c758317049aceed27ce33858327af93950c8ec5d2767b2c29e9a6087b9a274a6ce,
  0xc28e9da24c499f28ea8ac97b93e514f53448ec652d8b896bbd05404f10a1414b54b90560bb423b7d285ee35c9b12e5377b243ca5a579aebcab6475ee50e3e50d,
  0x1927f98e7b1aa5793e9b1273d49f1f29b27e6095b37dadee8bd7c0f355465
      ]) (by decide +kernel))
      (br 127
       (br 117
        (chk 8 3 2 2 6 15 (p512 [
  0xc9c2a1578592859e50c9fa2ee3559434d49b4f8f9354bd26e4d9c24d686ab33d5a1aaaf27c9b09f618f683856b3d36972429893d7094794a844da6e8baad732d,
  0x2b031d2aa88319a433f558ab25494a03051155c98b3d1a262973214dcdc1a4834a43a9068f24d6a106b52f4a39055e982e320226ee15152e5ab14829aaa29f24,
  0x7b051c2398c12d5263141bc835aa3c97618569728d3144052162c142d4a1a0ec561aa6a12866284a9aac5829428f5791d384f9284d51aa5720acf538a906994a,
  0x235c662a0220ea71c6af13571a0ebdaa838d5646952a714e8f14e2f4c371ca480c9c8ea8e80a4e53b16863a4adb14cf4d8e35c51d49ccf12288af43894eb1b16,
  0x30d4749cbba3a21cc32bd1e95d0c24f433a57a959aaa724e8b9db072724d4914e521
        ]) (by decide +kernel))
        (br 77
         (chk 9 4 2 2 6 18 (p512 [
  0x575590abe7cac24766294cfc3b9029d30592187513a464987294c515878c5a527c98f27d5627e5f54b0c4a487a52a92b7165596d90b24b6b54354ab90b065ae3,
  0x8323daeab10188a0a304b594ba42d4ab27e224fe528094b28e6ab996898a7b2b454a198b0587b0c8e94f5553f4a51d6192127da24c498a434f4f494a2b430539,
  0x90942145652d5439492a11c7ba84d6b912a7a9f223af535d524a5113d51d5ca8e6e252d74ad014147eb24a11479fa62415ea959f2b5304a3a56c8a6e222891bc,
  0xa74c1315924e5434748eba47ab160a4852b1d305326023dd2b51d72256951ee51d2b50a0a8eaa427dee0cc954ba86ab094ad5ee9ea42d711d08290ad4a17bb14,
  0x58e53d2b539af0f15a415825c8b517268b055676cdc172ab609ae4158e9f2428aa8663b5456946548ad62894d2dfa76b24a192a53d434aeda25694b5cf7ad84a,
  0x5f4753b48e8eda1c14e129ebb8ad2e4954e52921ce941
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 18 (p512 [
  0x25573d22e2a30363d5629cc93da7e1e27ca93044b91757c6bcd46f51d8651d5f2b1125689ad14f57c895d84f9405219f9352353d8a86f586622352160aae5ae3,
  0xaf2f51a11e979aaac30eb62b6a3cfd5729828c12f4c9256c31014c4f224e81ce5314e8bd1865ec16a24c5153247b43982ab13145cd79590529a9aa3ab5262bd3,
  0x159bc0ccb861a52a949d560f6515d56fad939958ab24f615dc959be7a28d4333260a5290c9eaa16a62d6c62c746b12e9fa3a25c892f44bb0d21548a6a228eb0c,
  0xb5c275aea32ad925dcab244ad4551d1461430543ca755a2a8f13587cacc9a18a310fb28a720d1aab30a5594798c8466ca223d532b1ae908c90ecc595956c3183,
  0xe6e4c521297112f48890637aac3da9729142c716995a96a19fa7acd65a30531202b8cf61eb90afaae5618ac14c69e23c9309a9c34f53aae1e24288a4ca38284a,
  0xb0a94b6a287aae5629695cb50f9ab5c9b9ae4dd5e5e9171ee96b5c2251e6b9ae964b50f1ac35a9666bf65625c969932b3db146ba563d8d730494a2e519ac35aa,
  0x6a829d50120294a0e82a841fabfa0d0195a6e8f96ba42148123436ab68ba5a8792d43d1a8923c835593756d214a56b53c25d5b4b51260a3494a5aa7bf6962a46,
  0x2b55163ada573f19a828ea4adda55ca487bf4a191a7e8af4dd568f22e93a862d64b9ed43828b52ac359568f0a98ba42958ab16d1a4ac5b93a866e256aa8e46d2,
  0x12b45495a
         ]) (by decide +kernel))
        )
       )
       (br 103
        (br 129
         (chk 7 3 2 1 3 12 (p512 [
  0x23de7b35156a3a7253c9f5391d3ace10ea8ebd44756a539dc61a7c8eace88a3f3d6588d3dda3050a7a899a7e90e769354152a1971d41e7b0f0609567eb8596c9,
  0x3d4f728ecb14765a0e758cd95c447a9fa8390750d2b7b8cb1ef1d2b547291434adee7597
         ]) (by decide +kernel))
         (br 135
          (chk 7 3 2 1 5 12 (p512 [
  0x3ae5864143e52630ca79abd4b91931d65cf45397294a3666ba470855c14255f282bd4e965855c144a93d5cbd4cd619474a66214ecb30ca9236e91e474b363a9b,
  0x2e4839075cb0c1fae1569728388bbd50761917938e11821e6a247672f516a7716ad182b2c22e4
          ]) (by decide +kernel))
          (br 100
           (chk 6 3 1 1 5 12 0x1f24162e2b4ab4a488bf5213c5c23f455c5c8747cf19389bc1d179888b9525528c1bd15ee3c41b8a994aaaaf26e3acb (by decide +kernel))
           (chk 9 4 2 2 5 17 (p512 [
  0xc9313353546556f71f28bc1d5a2ac78a6cad1e2a70f141556d10ed2ade2b926e4dd05268f1415a2414a926e32a751e24337aab2c2e51e414d1658cd53ad63b1b,
  0x6ea7bdcc718ed11f22b8b97b8749a2499d49f8ba3c7ca0aa7558f72bc9b2e49f385311c251c95bdc75ba4ea4f5214c53f3709f29e0a7c92ba39477bd7d9626e8,
  0xddd314a4e156cb59615e2bd062bd37568af4f96d455319c84fabcc32a63a56d6793b2d471720a9ba2e9597a5791724274bc483bdd7211e88ba4d14f4f9415d62,
  0xe3a4f50711f439c8ab25d3f051f22bd565091d09e9f44539828a6bd5153f5d25152b384ad2d670a7cf54767b3726aabaa6b58386a3451ef31a389ea55054f89a,
  0x641a3d264a53f16f2ad0627e8350a0e3f4c12851ee90fd559d64dcf1284a9749eeb961820efe1a51eab11e970c17a9114aba4559c29aa3b3d2a63454713a54a3,
  0xb2a695b2d061e23c52d558ad2ab6b4bcd54d1ea3c5d266c75d71f0e923af58c8d53e65a23c5c9c2830838c952ab232a6956af9b89726f3d3a47aabe5625ce12b,
  0xae860b66890556d2b54d7d9654c68be5299b90523b3d26e7939813f5b538aba1c14538cdc76a695cdd825dc95e6c95ab75f1bc7aaac476a695cdd3aeb1054e52,
  0x472632b968b79825ac152d16b1116b25b062b4c1abca73ba8e384b6bdd154853da992926ca79581dd5e61c1488aa73d4fcde0ecb20a3c95216af19581e56147a,
  0xa528ea5a9b5cbdc474ea26eaf3c4ad1fa6f2fe4a63b7b13d3c5379c95b53278b92a41b8b54665247c7463e32ad3b8b90a95592f190fa26e8e58d27b5cde564a5,
  0x43b5e831375c9d251c8541a6c748e92848d2d66e3e65b2b1562ad362ac9a9d51d74888
           ]) (by decide +kernel))
          )
         )
        )
        (br 130
         (br 139
          (chk 9 5 3 3 5 17 (p512 [
  0x5a023adf33d718bd30c8cd1475b360e38ccb0f73b5965ddc68f1c76ba18c328c7c8eb61b2c6196ae31c6939d6ab5091d31d3511e4aaf48e9c665986ab3b5d339,
  0x8d5632ce316a668e38e93cb3a3abd4f8a91c6ab26eaf48907214ab4d4516a337a3bac619e24643e5866693d75e0c1daeb49e7b5765830d35a8996eb3e41bd1b7,
  0x6497e789d33f618669ea5f860c75975130c66cd493a3b3d0ed4756ba88e347ee28cd16863d432d533717e65a6b3d1630dcaf6897ead997438daac32d5e32d863,
  0xa3a323356d304ed3d68a304f527a16a8f4baa48d8e8476ae88d9d1956e4e17ef512ecd1ea871ea4399b45719273c51917e66a4e60c444a982cbcd44f92a7ca3c,
  0x56a30d271bd7ea311d26a88b0e363a6962fe4ebd23e3e4d64d6364051d192a388d25aa66f20283a8e871c261be427907aba7d961f2a1b2d46af13d4d4c11cea2,
  0xd649aae30773e5960e49d27e367493f57c87a0e5f9271b0aacb548bf26b511ea74c654225c891967c9e27a9d2b5a5b0c659633dc634fd8609e74b0ce33d465c7,
  0x3d4ed32470992871f29f16a1ad1
          ]) (by decide +kernel))
          (br 163
           (chk 8 4 2 2 4 15 (p512 [
  0xba9aa1bd4e949890bd476b2c70d2d3e9fc0c538a7719969b84897ac53a49fa9ccb1daa19c25ea7e0e4dcb519ae317ae9182336e35e9c2a732e0650e4e49d7eeb,
  0xc15953763aac3d94e9f878f50f9384f54dd5e62a7e0e938ab7bb2c878c71bd0f29e363259609766cfd4f5342369b0f55b8c7a9c2a791da6982182a6bd4eda189,
  0xe11c29b11e3d5373731f431a25f94e344bf29d125b4f74d4fc6393e27df23844e4
           ]) (by decide +kernel))
           (br 79
            (chk 7 3 2 2 5 14 (p512 [
  0x54761e1bc7b98f5f8db8c2ad1ba9b4438ceb1d680c94819ee55c8455c6c83c9ea6a70aaa72648cd3ae4a8dd4e0eaf8ab1db373ae0657e1e4dceb30d0f2ae4ecb,
  0x1031870718663a3c3e5072795641d0346ea69b20620e819ac83c6c5360e1249954a6d86c527e23a9aaaea6cd89baf88324b5383864aae0624a78d3cf
            ]) (by decide +kernel))
            (br 97
             (br 99
              (chk 5 4 2 2 2 9 0x26e8faa4a34d487a7255982a104aaa4c14897741a3ae9404669ea2354227280d14f54a97ae3 (by decide +kernel))
              (br 159
               (chk 6 3 2 2 4 10 (p512 [
  0x14526d536b0de62bdceb38c559368d8f7484e16294f30278d8d2171b245463eaf85f9c6afaff6b2adee0bf316d66f2ad1f46e6f1d064c860e4ba3e81acf55
               ]) (by decide +kernel))
               (chk 9 7 4 4 4 17 (p512 [
  0x649c9753d1d192888c68910337a6aeb2d29cae2f162883aa5033042a5424da3450982957483c592a90637ba1e4baac3dd1b54c44888debd1569d17788abdc691,
  0xd01232669c27b91f4b519108ed3de521d4c98daa448602949073dcab9c9b4559f260c3c9b983035088ea02f726f0751a6c4a8ee36a0e4b89d789c263d5340dd,
  0x54c3d1d42864d154f1ea80c7436a0274aad820f73da5c54539a9a530720225e73112248f96b4d5eaf91f2a79ea708f74dd0f10f1b5594f3d4ed5aa54a6c0d3a2,
  0xcb52e46cf743c8d94d879457ba54555525ac0d1246c7a9bcbb9ee8728a719eab50f6977c8419927725458d2d64a720aa9cd4d6b4b61e1f276954f794aa60e19a,
  0x264a84a33b8b52ad1f324419930720e9bc6caf88faad1ba9c3d2a41c66b36a5c3d1b1f260c757a47d3743e068f21e46d528190353dee56d373c437a52f71ee87,
  0x2a4d12e7cca4a33bb2c2726f65cddee26ecb8d8cba52604854a4ee31887b5bddc61294b90ecb81865a5d2787d7c18ce29390711a5aa64932325791b49cc53360,
  0xb483a36f13e4549e27ca8ae36490747d0323e70a4e9ad4eaa23e53def5359c32dd72723e7ba867198e0254c2ad7e83a9662a0d432ce83b8e1e871965f87c84c9,
  0x8f8c677193075dceb20e8f8c657956e33795140432d5660c7476ca4b5a532d878bf23e4f6a6bba1ecb81a5c7ba0e18ea6b58f749d072d6e93a84ac9cc52525fb,
  0x2faac3a4c0dee9a1827cbdd279a97b3265241cbd3a43b9f2c920e8da4f552fa49c76a6af20656ccb0df0711303a9a8cbb81397b532965598c51ca5ee75885838,
  0x75ddc3d9d66f1ee83ad40cca99bd5224e7ba0e1eef5a99bcbf94a4c75b1e1ea3e54238cbf4ebdc75c9cde
               ]) (by decide +kernel))
              )
             )
             (chk 7 4 3 2 4 14 (p512 [
  0xb2a49781b2c26dea658f553dee26d4f1b23a304bfa8a36eb29e8188729cc17a903758c94e501a2cd4659d6878cb8db84ad98214f3720260b364eafdd668a1f27,
  0x1294851d155325524d8954bc7cad88d18eef0f0c17a99b031f223a7aaa5ee3d47
             ]) (by decide +kernel))
            )
           )
          )
         )
         (br 139
          (br 85
           (chk 9 5 3 3 5 20 (p512 [
  0x519261aa57e26e8f404e9324bf1d2f14f6871b1f25e84d52a37af427d1d61bd496be47acf5c62a4ed30c52d7af10a9a5a5af98f8d72a446a32305aa61bd66eeb,
  0x2c7320c9f1c67aa1d861ea61a0501344bd7489f09f5ab0cd55cb047ba7e8a8cb1ea9aa3a5e982e923a9acf51a3dc334957c986cb35ce90f523d129fcf5523dcf,
  0xf51eaf919abd26a88ac298b0dc63247e97e789ea5cb0c669eae315e2e5865ecd68b2d1f226eed7a992234f9578f54647a8ec6f4388ca44f5119489eb3d2fdc63,
  0xa5d151d27aa247a9f33761abc19a8092d92788f92f5ae56c8f92e7ec64749eef161a6f3f0b59891a7e931648f51eaf91ea7ca249ac546bcfc78952a8cc5863c4,
  0xe2a3c4f51f2749e27a8f53e4ab5123e418d64f97ef72a2223518fa3d1217c973f425dee789fa7c9eb8f2a688a6e8cc7c32d2b354eb0c76937324fd7ca2a3245e,
  0xea1d922028e9f287b25196a931454d55f8356b63de3a8aa44d73357ae30e9658f5405371d97a788e37ca6238c239068727cbf7b8cb26f1125648a04f52a98f47,
  0x5f08d7aa5c5a91d25698a8b372628ec3ea27bbe4475f24bb2515025d9af719a6ba6a7924e669ae9d0cd7b8cd3c8d74
           ]) (by decide +kernel))
           (br 117
            (chk 8 3 2 2 5 15 (p512 [
  0xde0ec38c8c53bc932a268cdc13e62b54ed419264496141d871917a7c95a3452b58d3e1d32b4de8f2d4b95f062a6f3963e9674a044b53730e9674d1ccbbb542af,
  0x787a9f2b527cbd1722e5122e57a9d3c586971dea89966198a9a85ed2ce930ccb968c53bd673a66e41cef498f5314ef4d52d4467a32c305de41d1ae118ad52c24,
  0x6acb0870953a4c28f1d51d10e9ea3a9d11e9f5a878d2c4f92683c65375484aa7d72c30de4792d3e53e4a51927d2728e499c221e52a928eb961a847093e3e4ed3,
  0x831debd3e44191e10e46a4cd11e55a5488ea4e46a4d
            ]) (by decide +kernel))
            (br 141
             (chk 7 3 2 1 4 11 (p512 [
  0x2285d2c71866586a97a6b095b6a0239b0d532becb43afc3c93e76873648c9438a116a5ea3c7c9e33f2a5869306f9b8c92fc709ee6f39896a575f1ea74cdd86af,
  0x11d648cd35c874faa6cb0f53e59a7b8cb4b47a99b0f4fd0e1ea9ead4b916ae947b0c30d923d54
             ]) (by decide +kernel))
             (br 113
              (chk 7 4 2 2 6 12 (p512 [
  0xcad51e18131a52b54b85f9291dad4a912e54e9d961550112932d2e54caeb6c30c33dcf995af41ad9b15baf89d4bb0c80b1e563252d192ad658c7186cb2f61e9f,
  0x9156ccb2b68715a6312251b540ee4e92a7
              ]) (by decide +kernel))
              (chk 9 4 3 2 5 17 (p512 [
  0x5ce93dee280b2c9ba9a788f9315923e4f14f8c93c5af4b1fa7ca32788953f4cd6495f29aaf99265a5cafc7cac3d4bd95901659e23c52d8a9296095f9fcd6b6c3,
  0xc6968f528ea14794b4f8c1197474452f2b14d9594d4ea5a4b62a9f850bd583355c94d2a29ea9b370c92d4816b94d3a66f5f2be64907290305235f25d15648fd2,
  0x3f4e93e65aaf958f910caf4b4c10f57c9ac7a94b78cac70a8607651d0c60d35eacb094aa2f5a3a22e99b87ea0265cfd3a6223a4f73d65225ccb91f478eb2ca8a,
  0xd0c10665659ae7491f27d5e5eb069632cb502abc5074b49d3d4f95aa3c3a4955a97a152e9314961d27aad5969719a658f93d56a3e4f15ea7cb08f93d69630632,
  0x8f7b095f2fc94a5c609ae98bd4fd41e324c44ad44c1879452a2d711e9f43d47968f917e1eaa92d4d77cd9c7a96f63e9b1f29a23e893e5ee404cb4e84069a8957,
  0x3a62ed44476b24fd8c8c119d22ae13355f371de7ec647e9db275086bbbcc94450717728496649aef926264aa288a0e455837ca1c7cbf65a0cd70c9cf987a7c9a,
  0xe26b9fb2d708a9aeee11c260a2b452be8c8768ac9ca99ef3164898b24f5385f28715ea2857b149543a3a93a6a0f243bbcfd3e495af94b23b3d9b8af304f51ea8,
  0xa99698217ee149c939aeef3dcf96496a304384913b92aad4e4d72d5da182ad07c98277568ef2356aed2a44b9827bb263a93232469475dd010a3a5cc146c64a3a,
  0x5a972730a964a3c2a4991cdc26491ebf1c24ca8c60a2a0d8962da70bf5013dcf930294c759228c76ca47954c949cd32af1ea87a622b53a7c8a13c88d3f4f91ae,
  0x709924b192
              ]) (by decide +kernel))
             )
            )
           )
          )
          (br 112
           (chk 9 5 3 3 5 18 (p512 [
  0x4ab454951304cb1ad2e2f5214f54e4650e4de7eb955c0c4f8788575fa6ec31864f9da7e8f17c8f94dd1e0e27cf50fd4f986c913746586a181854b2d013b556a3,
  0x34a592964a223d53f8ca1c77a3321a38fd2a451d8254887a14a925499275361029093ac153bd4eb0c99a9d7012529a8a965a02a1076d1d96808874f4cd9a8bd9,
  0x3721d1f41c9addc35d5696d4e7b1b29690a1e9b8951eb1912a3ae32972524d45554a6ea1196c96188cae4bd0eb53a4c6f232498c946493a5a544d8ef4998675b,
  0x4a176a2293afcab4b5d7471372b5567594262a0e77849abc7898e9b9d680aac6b98e49a6c315e3110c54768e1edea77cd57e53453e6ea6992a8c743169b11909,
  0x24f8bf88c1d262e5431e31d4a5564a4c110e9baac3d53ecb1297ea02669f29b17e6689f2c2af9584abb4cd3f4f94d8f190c1d8624c9589320f51a598690bc42a,
  0xd0aa66c74ed2327c8f929a7c90ea212e8ca54cd4e8cd968f960cd45f902668877c9db2961c3c2a60e2ef354761e41e4217e4f8f2608cd27d4e5492b0f0814865,
  0x3a5a9b9079f90720e4fd8c93a6f01bba5658d2b27c2fd0e4053756d562ad3f27a985faa655bc537061a7cab78a74f9306beeb23aef182336523e529a6a3a52cc,
  0x3b45ae321ac9fafd2178878cdc977c8f927e579ea7eafd2194b0c839a727d07b
           ]) (by decide +kernel))
           (br 118
            (br 135
             (chk 6 3 2 1 4 10 (p512 [
  0xd1b26e8dd4cd72fca7a4e7a8f529a9a942f94a8a8d351513b294757e254a11ae25cc15ccd51d9eb0c618ef2cef549e6a52e3a9f2965351541d7e53d1d81a3747,
  0x14f50
             ]) (by decide +kernel))
             (chk 9 4 2 2 6 18 (p512 [
  0xe1079baaaafa3293b2dde62d43182465366baaccb27e838af9b8f755ba575192a6a7f218d8cb35d070a8d2d674f92e55bc449eaaafa9655afc61a0e8dcddd747,
  0xc5f81daa49f8ca6e9b8389b93e9b464f731d9601da5d372b27d071454c596c922a1513046f6392eab27eee242ab27e9e1864fa6e624568b37818d732ca327e4,
  0x61abe4dccb90c6c98bbe3a544f91568d8972b4779c672c91725a93a8d91b7bbc47b8f761c666a9f06335c6ba6eab41831cdd8b4d89ba7a862aa8c88c4dd532b5,
  0xcfcaf8f99fa1c90b1e36ab1ee8d8c92acf532d867784b8ab54cb57bb0c7bc6c618f73ac96a78b5819373de36b923255b2e2209b5fd8b2da48cddeec332c64c0c,
  0x623e65a5c875ad2c9a9522fd4365b248aa624ae2337818c317e6093b5363c9f9399b92f0317e50c7dd62331f232af23c11d36479865ae573729a98a2a75b5c6b,
  0x7d2cc75a5558189cddc2fccba89f32775cd47c927a98bf95865be47ccc4bf85fd7ecec787ba998c03d5f1bd7e5de3e29a6f25e6f3f6195764d3f30d5318298aa,
  0xea22fcf928d3a4dd824ac91326062ef114a5030ef8b0bda0729afcddee3e63626e27d7c60a630326f1b8ea6c6b952a1a3e196974fd7e325424d8659d35f8d8a,
  0x524ac9128c54923032ab273dd42554a33dc83e050364ca4304c92e52e518c14fd027c87b548a947dd64e55117ea98188f2be371d2d643aee29a94aa4b926e959,
  0xa5a56a997ad732c659d24dca6b2d1b6b841a96b5466724dca5d4ca68fe57111ee8c87b8d2591c45ea3263ae53a4648f2fd5e57d4b2fd464dc6bc646bafc41cad,
  0x4ac
             ]) (by decide +kernel))
            )
            (br 124
             (chk 9 4 3 2 4 17 (p512 [
  0xc336c635e9a96a528e82a59a98a3a9fa3896d8cf520e47afe80a1c6593a2024eb5d526097a5a8215ae7aaac9f2d5369509b2a5eaa1618c3157532a7474d6370f,
  0x2deac32562f4af7b94626c4db5c958d73d72226d2950d2bcda6f07618c93bc60e4a94c1c26ecd52d4da29ef2b65878c9dd657c4fcdcc9186658b5b0ebef78dd1,
  0x94cb466d376492e59d7b38cf750d6a51c1c6ba6e5de9e38e3b1f1ee2d5c71b4d8f12d52d11ba2cd48fd35291ee8d91f7592d46e62cb509071af1f12b83a37375,
  0x24e31946b51ae5596a51a74bd788ab3c4bd0f13ba7a8fb2ceba58fd0bd7ba37531ee3dd966bcd44b9ef299688391d9ea56a9112a7b5e6e3c49b9e2cb2d6e326a,
  0xe65bde360e654cde561ae93bc47acb424e8eda40de4f5f64a5a5782733456c753151596f7071af6a260bac3365aaa9e31ba9aac2ad1d50ccb46dee2d70746eaa,
  0x2969b9274b496af49b2d4af3044c55296a8acb7b8d132ca91913253654c753514
             ]) (by decide +kernel))
             (br 148
              (chk 8 3 2 2 5 17 (p512 [
  0x6bf4dbdd2b3ae3a16a9a9aac116a6acc4ada6e65c1ceb939514b61ec3206888cb19a38cbd40ea640daa15eb58eaac32d6a719314863a6a942c37b8cb355dec9,
  0x6ea5bdd2b2330308ca44d77bcc483a9696bae2251c3d49d4dd4f4097a1963050b192cea7d2d1a32c9ba9e5357f4b46552054a5cc1b5c64469aa40e8e49ad454a,
  0x675aac7a9d67b95e5f9463dcf507b7a9fb030b938e06eb55b545f96a2d45cac6f740d7a2062d60f3720f192a2aacb55241d8e2d53728e6b94f35d6a53e5a26e,
  0x19a63b47032
              ]) (by decide +kernel))
              (br 136
               (chk 9 5 3 3 5 21 (p512 [
  0x7e6a2fd6a49d1fa2bc45fa0f0375af44f849d56e32fc5f91f56d4f61d2c314bf51d8649607371868d8c951cc398cb5ee1314b586f740dfa232972d455c0dd6d5,
  0x3278a5afd619190c3a58f671bdc25d86f14f937464bf0c18ca5ae31c66694e30dd27ea624fd73030d671c7c71bc55626e2ace3ada2461956c129af18d9271274,
  0x2fd9a6b94d57c932accd51453996b58e93790bde060cac325a7727ca7a33037eb24d183dafcb938c5c97e4ba44d71039594b8e93741ba456cf6a5a56f113151e,
  0xd5626ac32acb54f84eaac558d6c352d0e1864891ecb49aa5ee38cb38c14dea6bb9c6c38f878b0c4a996bf38c4f9c75f15f989824494f475e2ab8d8a916a4a98a,
  0x55737196314b528d864b54fa384fc979a93fb5a6eab196a70cd61ad42b90e12e43ad6d6771569b85366aab71a969f12d65a6ea58f64a8af4f69a4fc579ec65a5,
  0xb8d94f2d77d28f1b3ad572d20683a6260854cc1329d2b513af126241f06bf4c89113d549464889eaa53a5abc45aba69a28e9b20ca386666a5caf2fc65a3e44ba,
  0xd9568fa060c69292ebf18f306a71f56d4f7b84bb3480ad5d234f3125dfa2755b2b6f778d2c8c9e23ad474b8e9514eb5f835eda80dacfd53c4c8c73128f3f7b8e,
  0xee959631064f8c6f7939774754727c25d065fc1e7e474bf8d9212fc66d524852e5fbdd1b629fa27cc525c5596abf28c559c617eb528c9340953194ebc42fe56a,
  0x93eb8bdce33ad034b97e8709fab6a92fdee75aac20cbf43ddc55883a5cc1b58bf9f8870d2cd2d5d34728e2accdd1e6256c9fc0d1f4bbf4496a24f96b4749f18d,
  0xeb048
               ]) (by decide +kernel))
               (chk 9 4 2 2 5 18 (p512 [
  0x7dae1aaf747d034890f47d36e355831a7e6a98a38e8b811976519ab58d79ca9b4b139b498280cd45f98b7b9c663c6c9ca031f43cc58a365865d9ccd38c0d86c9,
  0xd6ab49b543bcf781a5693a1e8d83dca72d4f6e3146cb1971b1de9b1ee3dca365a3693a395f40454a62be95acb2bf1b131b3a1e35c914d636f12024fd274650f4,
  0x4e6d6a3cdc2057ef538d0f147196180c34da4eab28dee4bcdd1943d3e2069b46dde207192d4ef75817e9b61bdcef3ac619d7190f661c3c5f9d71b14f7b8f58d9,
  0xdef034b8074da1c945719887b2745ca04469ace9608b52242d5e22ae433f1ee3dd26879e3311eac11eea34ca6c2325fbd49cbde0626d0f2fd018d8bf3154f2a6,
  0xc4f97eeb938ab3361e23236b2c8f43e0747312959227494731d0f3d878c6d032a278a6ef711255c867e1e30f17218cea4694f32eb3b1ebe9bd35af93fa3bdc4f,
  0x29af5f17e6bd4c6e46c8335e7e1d72746cd740d1e35d8e931ee49dd61eef11e275d467e47e022bf1954d0f60cd44fdae6094323ccb558391c76b1573f32dee53,
  0xa64fbad0f9390f3c58f6b13d4e5ee879511ee8d9be6247c3ec9dd606f3351955bdc7ac6c2ad5f8cc0e7e46440ad5837d17e629ae43d1b3aeaa334bd3a4c52fc6,
  0x38ccb14b7ba1e75d9c609d72723675a0660a1f531d638d4b13f37d9d378f82a4c595cde363c61e18ca586b32e6f4d16338d573f16a13e518cb05ee1ecc12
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
   (br 141
    (br 85
     (br 139
      (br 73
       (chk 7 3 2 2 4 14 (p512 [
  0x77aa3c58e6e9387ca2a59afc71192952864a9665aa24a13c857af51e254c612af14b576ef26e87a8e568548e6f9668939cccd848ed49cc948869414f91c50ecb,
  0xd0f53364e5fdd621e2f4c13f96eeb9b845be42b66eeb23af507fb1ac29aaee912facc13e6e1c450ce38118d9a5f9432a4bf3b4953a55e29abf438bf22a829db3,
  0x14d1422f8a12b6867f05e49c5fa1a6eb71ea8088e951c0cdd2db1a4e5792a8
       ]) (by decide +kernel))
       (br 101
        (chk 7 3 2 2 5 12 (p512 [
  0xa1accf30d0f35d151e50a8f20a93a8661874b0d272bd9e3d505a3a7c5c95e6b8f95f87b98d1e19e4a98d3e35a34938ae1f2479c5860e6713be8650cc34551a87,
  0x143244570d6a3afc4eabc57a8415d5e3e5475fa54548692b6ef2a5666f1f2749ee828a920a811e56a4dd052cdda2e438e5c599877d1e461c552
        ]) (by decide +kernel))
        (chk 9 4 3 2 5 21 (p512 [
  0x19fc6acfe9f13d454febf2b6ef19acf7487f2ecadbbc22a6b29a3d0e2e4a8a0af51ea4157e95ba482c044769a17abf2351d47857e9a458c64796d8f59bc68f43,
  0x9756acbb2becd2b25d97e958a87696ef93d50f12af105e9ac145491a5798659a3eb656ca59ea568af5da54bf778ed3bd392b261c3c7ac15011dae79e87697a6,
  0x8794b96aceb629a2dcbd354999e95ba2ace6eef11e598cd344b96785d525acafced1ea61c14fe49cc324abf5d9535b83fd44b70fe5bbc430ea233cc3789928f8,
  0x35f1b476c758251ced1e33516e1e7a9fc76a0287aa5668f2962f34d0bd2e5667ad2c4c6a72d7b896a1f530bd2e5674b3f83980f535d898d4ebe24e96d4c4d5e2,
  0xc2c6f9cba8eb30fec35fcdc5664e579ee6b8f533cbb56c5f9af2717a8297e7f1ae3ae6e5f9ea8d619ab51cbf3dd5b222609f27a8bd1e282d36b65fc9c16eb61f,
  0xf90956cbf35cde1ead74fc9c6b8ea0d53790a4d4fc5745aa52ab314761b563586a9da5086d82cd42e5d66badc669726b90f458b9244fea90b7255f35f5995151,
  0x5ceb1ee359cd3211cbb986758388f2912b66a7f06f268f23fadc3c46bcb50f26aa45f9e33f458b9cad5b0f13d5af2705e4d60a939e27f4f8c3186d72fd5b19e5,
  0x21d2ad0df0f0e280b5d121d3051e46b8d68095af1428bf17f0543c5357718cf578a129ea0a2fe1e7f4883f97f0f414f11f261a74404e661a247c98635a45423,
  0x5dcaca394793abe5bae75330c4492ba6a8e4f54729b732b6af13195ae663a993f1772b12d49d125cd6d86d71862b5d67a92b3a43f9c47a97a749ad
        ]) (by decide +kernel))
       )
      )
      (br 115
       (chk 9 4 2 2 5 17 (p512 [
  0x93dd374c6061e32b14c98c0d7e31284cd482a7aa38a74dc78ae4a6d11f295afc9cabe98c0c2f4b94f9865fa0619ab9a3c768614354d5b5ab44cf28e8eafd268f,
  0x6395c745ea3b3119a4ac535fbe487a3e3ae8aaf9f287a183552256afcb51d35b1224c4a9be57e40ce95ad0d26a71ee3e4cf2e63e4152d3c484ae58645467d1ca,
  0x7335c7c3347358cbf8185fbe50f51ea64ac4d8f92e50939d4ceb8f8f73e4b52fc8a91298c0e6ead90510539bac81d140feeb9aa070909b17ceb9f99ea289fbc5,
  0x52614d9b4598f1d1f27bcac8ad1c26ab1be52681ab66ebf1e2344b91a25c9fcb721cea1cd532dcc32e61e2dc7f30d2250d5a24a9bbe4eb10ea1cfd7e4147f21c,
  0x695d7cf7105508545273f31d3541703271d68ad1e4a50c88a8e5dcfc889ee8ea7f315c8a1d1cb9bdc43ab439aec4d55aa3a4d2a1ef3526a1f335b2a2b5509d4f,
  0xe60d3f61d7743f5f431317b848cd51d8487324c911123fad48d1d681a75a33714326274c0cf79a8797c94324ce98eab45db068a8f1a38579369360d151315a68,
  0x6891d032e5473dc2fc3c61cfc43d475c8e960d5b19f4743f2
       ]) (by decide +kernel))
       (br 73
        (br 83
         (chk 8 3 2 2 5 16 (p512 [
  0x3669834ddd617e8299af917b33d6b60cb63be8b1d1df5f4d882d4d5f43a8f3f1ee649f2405d6325192073732d5b3bd36202cd164eb4387c9d2cd1ded52352311,
  0x7c649ab472869badd22224cf4251a758cf51d6314da7a1f530c12650a46912c740d371d0a9d3df22cd0f21eaad3c48d0e3a2fe4eef212af94f1ac794163a1c46,
  0x82a645715b48bc64e54ccf4dca9c169ef918222d5a64a8687d7c7a953234eb368cd4c8913ade26ad1c749f22b499166f73a59a1825a92c45ab5ea085a195c64d,
  0x35487d4c6a92750cf75fd0fa99755b89b3d49146c1419acf264579baa67b95b54d4331c
         ]) (by decide +kernel))
         (chk 9 6 4 3 6 16 (p512 [
  0x73bdee8f2ca609663b432a2a572464e0c12cddb5f23ccf7b8e12cd8e0aef118e66aa693c1415d666395ba991b110b349efea198f1da388f183113b5053e50ecb,
  0xefa7a6def1d0f13b5c2758a9aca2fccd8eb8474aa6ed17ea386b579d666c44f92b8bf595113b440d53a3aee6929af94386340c93d4c88a3a334f51529ac766f4,
  0x74afc5a57b9ba9e9ba394f3d412c8db1a4e2ce8ebf0bf14a0277a2477874d7d4792a6d8e244f50f966cca40cd61acbd2bc8d44afc4df026059a7aab42ce6e778,
  0x5984dd273bed6b71ea1df4f5ba4f5f5f8ef494779a24c8ef2fd0511db44dcc654d43879946a966688735f99a2fa0a914d901355053a54f49c749eb4326e92a02,
  0x84e90a46a6caf85e651823bd7a46a257e33457234eb748bb19aadbe4eb688b3167470655f9d259c04638995fb24bb4ac442989baa6a78beb71639ba8677aff27,
  0x2a98e9809538787f2dd223d443d3fb5be459a0267b545b9ee8d54d3624f5316ea398ed128ebb06fa9a8f3f28e7aa557f050d5326be326a60be911aa3f122c159,
  0xd1de64a1e2fc6e3be7e10eef26cb3a999ee10f7a9866adc8726ef74d8a9b3467a5477a6ef75985cd4f50d0e4b5271c3255ba1e53def535fbe4789d7471d69c9f,
  0x54c7a9d6b32a69b0c7779ea8
         ]) (by decide +kernel))
        )
        (br 142
         (chk 9 5 2 2 5 18 (p512 [
  0x714e5993d596aa87d4c3ad9a17f31b29db5f12b2359e4dd4e54e1e9b5b879242a8bd5012c668a42556a2eb242e92b290bc4a8c9c5fd6675ac65febeb6ce68f43,
  0xbf399675f10123ceb3b6ee1da73202b3afcdd4e14e59ddced053966cd997598297f532a6c32b284986c993864ddc3a61298a02c1d7c3a6bec31db516382f1d6a,
  0xad1de9b29ea7648a2d7d7e0f55ee9f39828a597e82a9d479fc0c7690159476ba6be4c5013b4ae4e47897f3f43caa91ea984db267e87b3c77977b29da3e50f4d8,
  0x896ba7ccb2427b9128d116bf0cb7b97e915c8e935d2b3347a91abf05fd7d479ba4e6bb2c32e8e5dabd1e4148299a74b1c74b5c4f8b3a7bdd36c32bea7ae6196,
  0xc66c659ba4a38a7f4f5988953c54c84b5c15ae0a3b2def7f4ac65a57377a8b31af3d2ec59cd49bd7dd224a8081fdad6357e6eb332c2666ea39d32b1372bcfd7e,
  0xf2acabf9331cdc7ba6e759ea3d7474d105bfa6ecb59b0618c8b09b1da8297a23384c665accf51365f96d29c3f4dd674fb1d1c66a7a24226af7153479ecdc66ca,
  0x5c7885e4f4ef879aeb31dec08c6679669b29eafcaea6b714b33e569f9ae75905196cf3ace618d3d0f578a972b1c24e52b17d3c52d45b2a72d5880d954b56490a,
  0x53ccb7797353ea6732729a9ea17266a15359ba96b327226a409dab39ba969b7bd7ca78f1414cbcdd2726e759aa809ee77a9d3fb599733cf729e9be4d0faf8bf3,
  0xc9d661da64d3ccba990156527c1b3c2399e404ed3bd6632d2b26a77acccb8c65999695d4d835394f1d6cd2fca9966739394f29f9733d0f2965f8a71f99763638,
  0x2234d5556d1ae53acc53cd753c3c5f99a7b9554168a53e7327192a597e5dcfc658b2a7a80cdca73dc9b
         ]) (by decide +kernel))
         (br 136
          (chk 9 4 3 2 5 20 (p512 [
  0x2af95991abf3986b1cc27cc74a952b327e598e69b2067bafc59922c1a9daa26acd25ab919a7b8b35fc9c5f99b59a564dadca589b33592484cd958cb5fa9ea75f,
  0xc8cd3acf70eb335f32726d3e484ed192cd2fc6099e9fae41be6e062e49b26f01136b323303085196f94a90f592ca46c84326ca53c59cdcc97c9c275b342543a9,
  0xa5b24318d549d672d5bd4c70ab2566564853120aed404e1256e9a79de2dd5351e7e2dc9918666bdce99bc0caa89580a5649ceb3a87128b7132253b35313ac9b7,
  0x8c6a721d361474793e5326c22dae2b9f2c311e2b8f13bf221f92760acc7ca1c2ce3ea7ab64d9dea79f8959db272c26587bd849ba7cb66252c3abc478ad4516aa,
  0x5391667c8bc4867a9cd369e324bf35c5f8eb4ad347cb2c3de3ea3a9e6b95b22cf9a6b0d0e13278a97511d6f92a2b913559a96cd538a79cc632bcef47cbf23c4f,
  0xb5998215ed7516b61fc8f3059632cef2e668d6c3be6b614ac958f92651e57a5495ab6cd28ebf93893a8eb327acb28e9eafca3ab6af147939ee8f1db458f94548,
  0x3dee202c346505137b18f280a0ab30b34aea23aa2480cfdd20b56b996c312253d3eb313f56dae27d6689166bf0515997ea7788354c3ada3eb31876375d1c4ace,
  0x5991ef79b9ab1cce119a7bae4d193882ba4f93458e19ab326d4e4dc8b09ba6d2732e025db0d73c1b3cb729e5a95229e93dad592d615e9eadd8c31966c19e460a,
  0x3c457489fc938f79ba7c2b8ad866b34f98e95b5c749ae4fa3c4acaebf1ae870c74f90e9fa6c59901066a7d01
          ]) (by decide +kernel))
          (br 130
           (chk 9 5 3 3 5 18 (p512 [
  0x714e5fd4cc30a73a6a687a18e1244eb07e4fb5c6b91c67b1ca599ea75985399e809aab35b9015fc9b0eb384a9466b65fa3e1ae48c7d5b535e2b360e8e3a6073f,
  0xacba97a465d6cd53829d1ccb2bc51d2765880a456da6d4c539868b2eb03438b31f246b075920646d1d6f4309b0cd736b88f0e24495b5ac1ed72fd865654d14f7,
  0x548c34897f3d368e13d4b33046aa9e54a7ca6a4533030bfab7653568e61832cc62156159d1c5997e65d4c195666897e379384cd4ced0d51a593a3a6e2fe9a8cb,
  0x4648ca4e8fd367b4f1164f8cf28e9f355662db5953465245865b8709d6b3354458cb3a4d73d51fbbb0cb74c8cf19ec357cdca38bfb0d479c94729f390b3a3cdc,
  0x132e72a2c9c3acb3ad9352ef458fa654f53061a8f512dc5e8c86bd6d0129e9a167474e4599c22de72a58be5a2cd3949c9ca4f534645fa034da28b3304732bd1f,
  0xc702a6acc59a844897ad132e4e2d275cd52d09a47a8ef70dea3c9d7e15235c9f1f43c1f26d8fa6c659425f9cd0e28f3923e5f9d7351358f8c69b1a27597e604f,
  0xb6eb1476b8c35cd3e5ad47488a9a6bc423eee5fcd547e8e5ba664eb311f51e6a26b0f51e7a13e61d6c2645e9a9c2b39695b1665099647c7dee56d4d11f6b8f53,
  0x56d275fc9f296332cb35e4e87b0d7326a4e5194d4968d7c9dfc96a72cfa390fa589ca5b471633568f1f9e87535c9f2325ba44f538451e
           ]) (by decide +kernel))
           (br 124
            (chk 8 4 2 2 5 17 (p512 [
  0x6afcc0b2d8629f2d137a8ac33566818de2a5d4cb31664de6acd09ad7d669b1965fb0e6226f6325ac31660a73753d874d06e4ae96b1a9e1328090f9796d4e8af7,
  0x2ea6cd0bbd0cc3af82fcbbac99a7330c64ce453a735151466a9731a983bcbfa1a4ea99cd4b17e80b0e9a15965ea71f65a1cafa729b86357891404bfa7d2d26e9,
  0xf13bd010bba991f61d2cbf9389a9970949c4d8b332ea6f12a70f0cba1967370e6bf53a54598e64fd4e9393749d8643d37678632ccbf0634797f271922dd7ea73,
  0xccbcba9c5393578a5b2729a75ad7373985baa62b4d7972a71f5994d23f2761afc57caf1cd9e468b32b97ea58a191b5f3d59b52c17ec32a35f2beb2a595e6a4b4,
  0x15332cc74dc7a922639025ba6eb314c54c2b34fafa6a2b94354
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 16 (p512 [
  0xca4a2550940cf52ce7a2ce424645721d370c15389959c250374d0c4fa068a98e5987089960a05594547ba42b311ac7288c12cc871e29ba4b594f521a1b2e8eed,
  0x7aa966bdad66f729e8f95395ab6564a933c31bdc18eb2a7c856612b31d4ceb2cd4ef121e3d5372e4f13a44394586232513dc952a566186512a6068f08a90e8f9,
  0x326a653e06a71863051531a9a4dc513acd58485ccdd15326063d6329b2125a9ea878a8a6acd944a9748b52853f909214f4e98cacc448819eb3735d3652d1928a,
  0x10e6bc7cef187270da7499e4ccdc9b9534dccf4a90f0f9e8939eb53234cf12b2b64e8f98330d6b9bd64a8a72d519e33d66a97b89bd65533ac5d586a9bd48f90f,
  0xd6a47cbb1d6a733e1e57cad136f143d0e136955ac9f87960d7c4a8f532d03539af530a79fa1e9bace9612caf30ccf17a50ac254c64a8982b57486b98643bc503,
  0x55e8d750c870f243a86649874b4ebc42e49f196619929d0bf93a8ebd78a6e84a0677cf4cd05fbc68e27cef939593be6eeb12b36abe60c95b0ccf9b92b26de240,
  0x324732cd3717ea5d4c3d861b2a5cc6551a58c335d37ac881d2c3dd650ef50af0d485166bf2a44c53f43d0d2a2ccb92145fa869
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 115
      (br 93
       (chk 8 3 2 2 5 15 (p512 [
  0xf4d8953597e28e9ca4a98bb48eb560e1db0784ae441ce63e535a194354ca9a86af20eb9a292b28a9589b4ad459f9f2105bbaa54725d0e3a41c5ebc483be662a7,
  0xa90e4c9aa4c4a8c5c8726457c14f14a8c512a64a848ead64abf135a189325ec538843d0cc541e4a20e632fc57936934aab4399863da3e439874fc708e98ed0d1,
  0x41c9522495a0e41d1f4aa8451d5ebd09fc1536a2a0e93ad41123d9de564c60e2863e136488e71f12a92ab7430494daa3cfd363db85270b592c760ac51365
       ]) (by decide +kernel))
       (br 83
        (chk 7 6 3 3 5 15 (p512 [
  0x7c158a43d3d474d183a6e9319a41cbf4dce64391d334c9107668cd48aa63da64a1a1c8ec153625e66a12a3a65052e267a0aa3d0d0719ea3899414cfa1c752703,
  0x1fc5e99e438ee82b4626abd0c0c161ec52dc5e99eb916ebf16e5c97e91a99cc7b60d6319a2328
        ]) (by decide +kernel))
        (chk 9 4 2 2 6 17 (p512 [
  0x8a6c2557e61a2d1e2b4712a547499192fd554e49aa3c4d92f23cbfa5aa3310ae26ede2229b49cfd079b9314d4c72dd3f1ee4144d8bebf9f99e83907a3a4e8703,
  0xeb927e9ca629a90e82c941873157d3f2fe5683a553641ccf18a5b97a17e62922a92fdb44f95a4ae6aa9a0b252627b98667a0e9545851d424ccac2fe0eb7ae69,
  0xb51c25e9172d49b4760e45d1d1362b31e12b91f23153a748e94c85721d053a52215c934a85756ce950abd1ec307b9590720e5fa7e5f0fe4ad079f9072fe6241d,
  0x531769c275444748777bc750f1424d97eb712f4455b4d97e83a1c5f9314fd36838bf41d0e915c82ccac7ca2e82a44c91e21d4ee4a881115a3cdc955f8bd165d2,
  0x14963a4ac25254597cad4789ee45a4a2049122d255fadc2fa6e428b5929053dcb562a744ac531be6e21f053dd4720b35629d2244e214d453b64aa14d90714525,
  0xd63e5b8bf2dd22959dc649227b848a56bf1dd8a74a2d4241c2fafca18f1416b641c99133059bb143dd053a8c748a1e64a542f92aed0ed262773a992878bf1dc7,
  0x913bb153245d1d23a3a84c8faf14466e324754a8954889320ab72f4b592afd3a1cc1ee3e872dc2759248a4ca392264c94ad99e13cf945d0e3b4f945d27071d22,
  0x8398e9143c3dd7e748f764a2c74a4d2a24d471e32b1d7433dc3d922ad882a3ac53a4954999f075784a87b0931dcb743234ea1267d48afc12305286f75f9053dc,
  0x49abc95adc1e34795a0ebf11e438750b927c993599eaf1e25cadc5c96e913189b11e43afc7889b5fa6e5cadce74311a0fe958768b9b90e03fcdd7e83a2c93628,
  0x1375324c4da0e3441d60a8e84ddce6ec5
        ]) (by decide +kernel))
       )
      )
      (br 139
       (br 80
        (chk 9 5 3 3 4 19 (p512 [
  0x31c276992829bccf9383f9cd6e3b4b713e829f24b51546a7ae121f09166939963c52f5f8733be1e914983d60a8f0e347a5f0f41d8628623d865b8df4b2fd5ebb,
  0x73051397ca0af124e78a0a872c27a98677cb5c6272b338c28f2730d674b26ec72beeb26e80c24599d6ef49adc64a861c6649bd4333ec6166771324f9926f3994,
  0x65aa7024ac5fb36d6202e33b67e2a42fe12e3334c3479430e647b0c8b4fd5ec91865f8ad2447517f531d65cf161ae4e7730c429273ac6b95a2a48a7d663adde2,
  0xdcf716b3919e5f996ad1c252cbf61c046196a56ad63c99e59c3d3238d6b23cd108b61afcc119667ab51a2cccb19660a7c65a4467c3dda9317e38c7ca4c8b186,
  0x48b32c80846335018a8ca3c4f548acc27ccf59996ad18e65986a97087acfd0f23c4fa0287b85050cd9a9c2cf1c213a53599964787f3bd6a38be4679c261aa502,
  0x1d7e96b2d0e1d6e13b4cf18e4e982c3479472fccf3dc5b10e4dc37c091ecb3ad5e8d1ea61861acce32fe4e31ccb549de33459952c319a4a98a6096a9f2fe0a33,
  0x168147b0c639a221c7ca0b8128f3f07725902878c55f9828f618c32cc97c144393e61cb5aae30cb71986398e313e7198e5f934a3a7280cfd163549f8b6c33ac4,
  0x7312c95a1e811ef3517e3b966384e62584ebc66a2e4b3408df022053520f472fe7e15eeb2fd013d42fc9d708e2f92de67c143995e609165fa642fcb53e50a369,
  0x3987752cf11aa67d4e4e9f09f778e22fd0f848bf31dc299056a651647943438ef54d434fb2c264709f23a60a788ef87a7d66eb0f12b8cb41d054388745883a1c,
  0x750ee5787722d0f40b3c3bc6f1dc910df535787096c9b99a78dacd1
        ]) (by decide +kernel))
        (br 73
         (chk 9 5 3 3 8 21 (p512 [
  0xb8cc5b618e9a58f941c6f5d8e918663aa4bb1da64ab5960bb479de65a7cb706323dd6488be61aa43c52a74ab61e405373bccb096aedc25b97aad27e5dabd7e8d,
  0xd6cb096c721c43a3abb0599fd6a2cde2c347847b0c6190e992ecb5976ad38459adc3c9de6496eb5a757f0f1372999e5b896a4f5f20ac71bdc611e1d27a93a8f9,
  0xf932576bf0649c6bf9052d55f50f2e3c98d81659437796e2453113754cf20f33754f3eeb0cf3197d6610967b2cb704eaddd6b39e8c9619432a6ef2cd763b4bd1,
  0x63a2551ec35a84957a77ae2a3a45011479f91d4051ec35789d315926589113fa1af52f10e8497ae332d5a1dee34dcc306e6184b51e7e3ca747794359ab56e474,
  0xd11e4f96d665dd0c2a90e628decb23a7ac1e96334af2b50118a66a7cc31d64f9868f41c2f4ed5996eef19e6499a61b2e6eb524e618ea808914053a4052a47431,
  0x3aede232cc32ed932d0ef599c69f84face862cce3478a91fd271c6548fe9acb4ef37808f96bbc7f59af475adcc91054b51e2db0c76992cbaf8bd3b4c30c317ce,
  0xde8f41d76f10ad2a4331bdc608737ab5961875f52c61cdd8a50d075db24254cd2045ea753e5d8e107f5e95270a7cbb378cf22a628bd3855ab338cb0a96b730c8,
  0x9518659a3d7a2cc49501599c679166719bd3a122b32f5522725eabc32986a3a72914049f629731614893e7bacc62bbc4f8f34b5b8b322a9b92abd25ec55680f8,
  0x1fd6671a441f274d0cf5599c665a747696ebb17a488b34a8cb0f8b62f51e71a7c1f280b84ed5997a489822f4a949c734f8b3579766f0af02dcdcef48acc16d3e,
  0xfe8099e5eacc71adc1dd3531cb7
         ]) (by decide +kernel))
         (br 67
          (chk 8 3 2 2 4 15 (p512 [
  0xe686a9b255a1ad7235cf71d430d59c1a2ac9192ed5ab2ca98c12253254d5215256a24c12b61f8ee6f718e3077a19af0f52d1e1bce365a0e38c57b25533857ebb,
  0x4adc1ad2f64a0a3e482a3586c710761abc325315495a3044d1e5163989797c12a5b22d5257e0462daf3f26296c1ca18ae71a3d86bf20e3dc572fea615d15a181,
  0x8c5b52c32597112635493156d152a62d98ca5cfdae43c5cd0ce347865324b583b0c2750f24586569de03f2395a359869d1e24e60a9971818d5a44b8cb922cef5,
  0x1
          ]) (by decide +kernel))
          (br 93
           (chk 8 4 2 2 4 13 (p512 [
  0x62cc59c3ce3ad96b62d4b56ddf2f2863b53e618a1a44c3648c33e4619f2475a8f5788d71c6c333c56a2cb323c286719dcb323ce69f87a544c922265aa64952bf,
  0x974323cd70cc6f57c14a99de649c69f8cb3d5534043b50731b2459a86b530e960e676a7c768e680a6465a030530e1f3d18635d0f719535ac80bc4c90f26bad65,
  0x3bc4f9ae35d6a87acc5b93e3c48e87d0c878f93b64a80996324b521f011bc93b2d5230d0f28693c04478c64fb2d321
           ]) (by decide +kernel))
           (br 71
            (chk 8 3 2 2 5 20 (p512 [
  0x16487a9d6952f4759969f2751a244232643b22c7713a598e646ad4b95fb0c324aea3a2a4149545686759660c525afd6f296afa86838bf0de6f470c917d6d86af,
  0x28e187b2c2d4c165b2438ce619267ad431ae5968d1521326f598b338e1e3e592c708d71996bf13a4048e8bd829014a83f8cdd24d61e9917a4aa749f5a887b8cf,
  0xb49b972334a9829e2cf1ea18de24049182a645ec3c3e4bd2e4f503318e4e7a8e6f128f0f1d22a67948c14adbad666b86baf5c69f0b967a9627ccf132b516aa98,
  0x2
            ]) (by decide +kernel))
            (br 87
             (chk 8 4 3 2 5 17 (p512 [
  0x75f87722d07116bf9fb0c4fa0a5a864dcd5f3997e192829c267a2a63a182a99e8ab2c4a9d3071eebf61a34af8e13bc1bd3f54edead9dc78a2d661e282cdd86eb,
  0xb531d2c3dcc75f1926fa985a89927d828a98ccfa197ecb0c678a5696a0a4593e03e631224e98a97bc465b266e2cca196a65a56771666599337af87ba8f8941c3,
  0x6a2644c93a7327c7ca44c657d071bcd7a9c145e99e27e33091169125b0ba4082e7909131cd4a38d6ad9bd3ef12a6bf1c24f89f3784c98d6a4153d53441cef1dc,
  0x319d22d93537a7c2a631a7ccf4a8bd33d3a2f4cf4c9ab2d1f3371
             ]) (by decide +kernel))
             (br 91
              (chk 8 3 2 2 5 15 (p512 [
  0xb98c3dd7e3bab7814fd8743048a74a9828a8bc5052bf4320a344d778a6478ab44bc432d96b5faa4fe0c6af9864727e6f037a460a774f8b5cf497ab74551e5ae3,
  0x9fb0a45e2b328e24abf17f4795843059a96bf4ad053fadf9716f8298e6e2ccd70d77899381ad8add1c779fb0c829de54d7e0765c9ea7f22de220b695855b3dc3,
  0xbf8784c5f2829ee779e53e1f30554d6d4ac7aafc5f9052fd169916b5fa1ea91de82a7e5a35d0120a7ba7c3ba648b17e7bab46b9d63dd0532aa43dd0a1fc3c9ee,
  0x4ad16792a23aada5e93735cf227a9ba976b54d7e10524499759de7928e
              ]) (by decide +kernel))
              (chk 9 5 3 3 4 22 (p512 [
  0x70f287ab4b96597308e44952c343c54b1c63ab487a0acb718d73ac254d72fd864faa4789ee3596b18d3f4e92a3ad072fd52b918e4b57e6a8bf27d9675ab5168d,
  0xcc1e80e8112a5b132770ed8607f3bc9db5aa6b32e4cb12aa913d5493a20a9524a40a6aa92772e1e292d1cb92767ec345afc20aa393fada56d72bf07619de3587,
  0x4b4b6a927c9d61a2c7c81f48b31b2c4552b71ad4912f438f06488c51f46598a63c0ad630e7ea94fb2438cb34586f0be3f986b32a60a1f28b30d92c717a38cee1,
  0x9a9e46f3bc3bcf237d4d667330c3a4399d6d106f6ac6e3b9027959986b587a7c5e84d57ad71d55382854d4e1e43c756787338ccb1970f4f83f862cd4ee16685,
  0xa911ae18d6a83b0c1e24d67ebd245660735e9bc5ead52aeb027aeba999abd0c63362291599e60a2443f9deeb1cc82b5c23b0dc62a5960ec9ca56a3bac2cdd6cb,
  0x77a9374ac772973f618a99eb274d4c3758f5172b517ae91bc4ea4a8a90a569ea790995a9eec318667bac95cbc33c9a902791225b3146f59a55e23345e9eae918,
  0x8d5b33d3248c3c829052d6a6788ad43d9e2d4eb6190524e789de2dd4c5ca1ecf0bd82b54c34a8bd489fc6b9aa939637c8d71cc6b98e6e1aa31bbc56be4f79694,
  0x7515acf0d73a88135e022d4e91ae809c66f30e0a35de22d55a990c378a445e831b
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
       (br 91
        (br 80
         (chk 9 4 3 2 5 15 (p512 [
  0xcc11fdd6938608ee93a756739071599c69bada7089bd35d624ef53ac8d53c641673756ce318671d3cedaf88257d15221eac338c4fdc701187251eaa724d7705,
  0xa471b1e021f263b0d0364861acc3b966730f293186c7879371c4e326e8d49c38cb33ba4e7b0b375a0671a9d3e167270b393a3e80a5f3d20229c29e7f037a8c53,
  0xed28e5fa4c76c0cf24bced1dc2fdf2eb1db034384b5ea7897681cbd019eb8459a86819c61ec75acce39c9551e4e32da53acc719673f0993b8a75995f451669fa,
  0x5093d65e5f9ef314c95f1e29b1ec5f9eac30bf49d023b9593dc3bcbf02731c675a4d0ef91223acfea2840566819ecaf0d53d566bf0f51ce566b9789d3acbb314,
  0xeb30f25a99303a3bb40bb37a2a4a346622cce397893acd09186425124e9534d91abf24e46aa6f73aebe0ad4da4eb33dd9e0c35fa5f2d17f451673915e61bdc2d,
  0x93d55312724c57d596be2fe7ef509b3a90e2e4f5a6b06ef30696bdccf1e20e7192d656648b38797626c3c4cf9094f3c5e
         ]) (by decide +kernel))
         (br 95
          (chk 9 4 3 2 5 18 (p512 [
  0xd25a978e3a3cf60213f979d6e347d4e0ee93dac4e93657c2d32442c324c35c514d7acd94c9b5cfc6bc0e6e49ce32073716671d1e4a2b2b4c953719b59d1e8705,
  0x794d8374fd871d70885334732d477a449b98277a64aa8be9b9de3c8ef4de7e9d206a788a4c5154d3e65e96890d342ce433f4441c72f49eaa38e9e8fd143468b2,
  0x81af49ba12819ee8089b30d0963ce37c94564a663a1de789ee93c744d95540586f9a99154fc9ba4a80acc7a992789254b5f22ce5ee3a389906e3ca02b30c14c8,
  0xb84b78d67b9d41eb473dd867794e9916661d0e3a3d55f3de061aa8eb0c732cc53bbcf93c65e9b1a2a2a7e21cbd1275990e4dbe4c3978793447b9c627586751c6,
  0x638cb33a9cc4cb0c51dd63598687202186eb40cb3aa8b39fa2d3b112d247ca7a99452cc7350c92d4e8e468f13dc3d986b33ac47ea619b06738895330c10e8e35,
  0xd355872f1c62cd32618bd18660a64a71cd1620661a2ce311661a650e40ce31c6a72aa459865aa651a28acd2145e99a990eb5348739a9d220feb30bd29dd68196,
  0xe2bd4e8d18863fd4d4713ac31dee34383e90ec32cca71868b4cbe46a87aa4ef935493a3a3da9dc6a98331ed5349cd5598993d4ef7089b916f51e24e8f5405331,
  0x95d4d169908b1ed86384bd3547b598f52a2f1a187b71d1c758599c67f23e71aa4b5aa6a730d2219a5697aa91cca74585eb8d1a2d4a722c63cfe30ceb45d7c489,
  0x38cd51863a97a9d1925e95a53a443fb841fcf76197a22d92a9186a9880a62c33f94e3dc81d7c
          ]) (by decide +kernel))
          (br 135
           (chk 8 4 2 2 6 12 (p512 [
  0xb5537c8b978d1c4c5f2415e27b3c885355053b4f597acc5d98a30c7ad0d4f17676bbc5db5e48ab5364dc98be4ef4bc4dd7a6298677bc56632e9bbad4326d4e93,
  0x98b799e9b05b53a6e958e13b4f941536737598743186ada8eaf880cf49cd7ccf0eb3d4c63dd1c7697a6295b217887323b530cf4963a8290596d7c9e9aa5a466c,
  0x7ccad773bc8747c449f229e5e679cc3e4ed9ca8eeb182c5a5616af51ea21d123dd34b7cc4f94db0c48487a9b0629ccf51cef28e9b3
           ]) (by decide +kernel))
           (br 90
            (chk 9 4 2 2 5 16 (p512 [
  0xc969c60d581a6e5e13181a6e223ac98a22759db5f49837a6cf55d89338cbb17a5dbc63aef082b35ea6b8ed3d476b0c3b4f54da86414b693818d60c74330dd737,
  0x89f2414f92b52b428c352c870893d97b054e9734994d159336bf0509fa875f8299a7bc75474dc947ba22769263d44163a6b9e5c65d8e32a6a1a56239c75f75a9,
  0x1db03b697e9620ae31ccd10c33ad1d7187bcb4d54851da192d444773c66295c06be3d4d54041c9127590352cc33dc1468c4432a561dd05346db1d38a6c8aa566,
  0x1ab2f475c62da732ee864760661cac2db0117dc63acf156ea640d533acb61ed6b47c97d4d032a73f3785b1766f4ac25f6d828f99686f78c070e1dcf91863d4d1,
  0xf6759394b51268c147a9f26a9053555f2f15a6892f112f1556db1d1e2414c38e9d688897a5b053b6da0f6b5c1511ad8c3a5b5c52dae0d6995d8d53e5c71f1d6,
  0x9f
            ]) (by decide +kernel))
            (br 70
             (chk 8 3 2 2 5 15 (p512 [
  0x15c6689825da4c3893244982c326f031d64dceba399e30587434d87aa6c3bb14e38f89d0f14045b9f93ecda3e96b8cc13ad036b857c9f97b8cbb27e67c0d4f05,
  0x188723ae323a88a6d3761830d0a7ac768633cbd32462af3113b526f108771926455e2a5a6ef9182232eb304c98899e49cf17ccb48e9a31326f449a231462a643,
  0x6b8e33bdaa67cbc3bceda288962c747198676bdc488d760a7e11d3744c447783b9aec350dda1874f49c49def453ae23191ea61ceb9ea5e25f117
             ]) (by decide +kernel))
             (chk 9 4 2 2 5 16 (p512 [
  0x79da37a7c751e30124a344c5789da9117a7c8b329cd73c9271dcdeeb18a24c7f3284da749f2a49137b0e0a0e24d88926ddad764897bbc599a26b9923cc160737,
  0x2ccf1862b7592b369929713148ebc6721c664a734f96d7c49d2d3c8a7cb539afd1e87052aa9295f889f2444cf3e48e9da5ec868e19f1d3e5d647586978ed1e29,
  0x71a4249d1c4febea38f153d6629f5f565474d9476bce438cc32bc93448794e8b3345532d928e31c6791664d8eb7187a9d6e323d7c27cd77883e47e065dd2d4e5,
  0x56d125e34f18a2ccc34c87b1d4c960cc18f7014ecb536296b32ecf930c52d6671a748094556d4d97a7a911e2378c571a064fd5ba5a6e3e20671ddd1d15171d7c,
  0x96d12d7c838d6c5f78acd012b6b69732d9395152fafb8e9e1326f3c4afab656c80ce5219f880abe88e5e8ee30a5d1d1d30e724065ed725e202e33b5922735f24,
  0x2cd71d0b338ebf47a1bc493a8e51d393a8774f878c9d39489272b7471db2f2b65b65e93b0d036b8f51ea4edad5f1aa4b6daadd1c3bad2276024e53d486b73f71,
  0x292650abd8e8a792fadb0ceb0d1a7911476423791153d2d3e4f2b30f956d9737959afb8c486be35e96a72961af4b599c71fa39154c47bd4c5cc9e6492152cf25,
  0x7197659b142ed8a76972750c93293927cc923a744885b6bae285888a91ea5ca144bd4f6199e49592324cf3ca74648ef53c9338d7675966ad075aa9662e475922,
  0x5da9c2066abbce333e5e4bcbb30df2244cd31423a762252c32a9699384cf18671d7e3a9b1c235d86499c66792f554a6a2a97aaaad3b464a7497ae2857c84d94d,
  0xc313a6a9326f1de76b5c6b926474d771ab44caec38cef6a85dabe71bbc4ec06222254b8eb146b8e64989123a84d7dc6
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
        (br 67
         (br 73
          (chk 8 4 2 1 5 15 (p512 [
  0xbd2764a9c819966193a9188afc38d072f462ad58626ca122ce35f8e36386aa5e7cd1d4f0f070afdf23e65e7699e0ae39afc6f579361bd521d2c320ea3bd56abb,
  0xf0c5416866585a942cb40e5e53aa629e8e32e0f4b28e28ee340e5e1870151c61a3c619c6918298f31c6186e4d9df551c67903b32ea68f4fdf215e70c04c73242,
  0x5e65a44678415c661d3c7199e97a9c78a0a64aeea9a3c81bbebe5b18e578cf51c61be60e324e128431a32b5658c338cc732d1e41ce31c7734d8c72f4d526dde6,
  0x93a0eb528505119979e2ad22249cc7829e301152568e36a987470a1619
          ]) (by decide +kernel))
          (br 95
           (chk 7 4 2 1 4 11 (p512 [
  0xa224d45a7e3d45a9d280a63110ff056b8a1a3f5328f3f93874c7e0e28a65d1d074c441eaa51d075796a2705495e92d568e8b1dc5d507a384aaa4af64cfdf2c3,
  0x2f445a8e5db550515e7aa62f908b3bc649edc6a99967326c64864a6ccb63c0c75a224052d4547
           ]) (by decide +kernel))
           (br 93
            (chk 7 3 1 1 4 12 (p512 [
  0x33849ca5aa1b0ccf8287b30471a7ccf9a8ad404a77c95b262e330e5f0f186458e32e4a9112c3488a9478e317ccf4c92f21e3e68e6bb0ce34d84491e99244e66f,
  0xf9a9a0ecf0cb27ea620b5b1f31f25e809ea7cd3ca791f4361d2ce317220e67ab7394968638d5
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 17 (p512 [
  0x3978d73c55f1ef0728ec386e18dee3f831b0c76993053e4d597ad481ab480a0ea9ae4e33786327c33eda3d8ed3c5721da1b98c9f5a8b57cb0d2f19253b8e1e9b,
  0x82b0ebf431054d52d326be18ee753678cf1727a996324f109f7b9e27aad4b9131b5aab4fa594fafb0c27dda6a95307c47648f532e0b030f964942538d53c55ae,
  0xc90ee319922553eed3547abe48fa9e4fc4413c7b719da324ed52d113e4d55a8f9384ed508a59af25405e2a9296c3a6a3f8ed3aa02b961851dda88ae432c4d572,
  0x30c30e9b051862be32648c953a0ad514e56e0b0f978af0ccf70f14155e14244d7d52c315e6a9275e9932f7cb8c3ae8638cb929ceb11ecbafa961fc78b24d5a98,
  0x93f0a39bc76232b565c7c35f174f41d863d8648e95ea9c8ca0aa92e453a32ad15a8ca0a61a0ea145c0c258f6198c787a2216b18d5253d5f056186b99a54b24f1,
  0x7ab44152fa9a9c57d5e57ca9ad58743648afd1c4bd117887729cf582a0f532323ba960b6cf1fd72c3047468a5ae586534fb2c679110ef56b25054f98e1eecf47,
  0xae3aad476ae4a98c625e8291ebe9d61911414a104f5093a2e4b5399d4a9ab59e3e44a942751c27ca44938ad51ebecfa188f1f50531467a74204f9619dea9ad49,
  0x8643ccf30ea641d5b93953187875ce7e19e7330ebe14e7330e8e1e3590535398630d1f0508f6194e67cd41cd4eafd1e86eb0a754ec6264369d47ba968fa44509,
  0x27c5ec14ed4e98b4c8230ed071e287a6ae1445520b64593482b2f3fadb5c19e73a18f623f05405113e696284d752c508ecde2849f0c78f8463b1ae8f9ee1e8f1,
  0x4d4f918a5c8e93e543010af8ca4443d7274abe3146f1d262d7e0a7cc1c1da96
            ]) (by decide +kernel))
           )
          )
         )
         (br 151
          (br 95
           (chk 7 4 2 1 4 11 (p512 [
  0x714f59976c71c61b9772713f428999aa9daa3bcaf3e4911f23bacc39c0d7a930b39b90120a3c459bd49b4d454376b81bb5cf5988254be5cb5e7e12a5cd3e4ec3,
  0x20acd474d714ebd18e3bd7ab30ef3d54e29cd75d8ef599cc9b1c64fe4e77866b8ccb538ef40e6e3349b2ec8d2758e1eb031329fd1c3
           ]) (by decide +kernel))
           (br 135
            (chk 7 3 2 1 4 15 (p512 [
  0x75a93754c7b50acc2b4b515cc9136b330e6e2ccbd166659dce363a4c7180e2dac665864b8cf66785f19e5ea327b13195a3262a7d662b7631aacbb8c50acd26a7,
  0x11d649aae3116414cd4d8a926dae51ce335d8ec308b1edaea3aec6b98753186afa6a7c9aa5e93e09ac753166df33731c7b35cf21867b1db373e54
            ]) (by decide +kernel))
            (br 80
             (chk 8 4 3 2 5 17 (p512 [
  0x333e4e2b4b33bd011eaf9638e326eb31c7275789317223a7c49b8d4ed50cb0f1268eec30eecf0777c8ae77ace6e33c9f53cef9389fb0cf93bd8e1de5daccf6e1,
  0x76c9848bb101a29eb3729a7aad4849764db2463a127aa666226ca949c4f9767338d5ef909b3b426296bdd36b938c27dee76926b56187c9de2bcdd6619a4f986b,
  0x423250158c379343727c598421bcdc59b1cbb618c312176d142456671d3c3da9d5e0cf9ca02f73d59a19a61b2c29680d6d86b393c147196631cd13b5ea132b31,
  0x5db0c6199ec91366591633e06534e64dc3eb3d669f0436199e3bcc97ba4e539815552b29d675f2c6648f260479325ee32e4e53a4c0f337849ea2ccb5579e2992,
  0x5cd3740c09b9ba4f473a94d48877
             ]) (by decide +kernel))
             (br 90
              (chk 8 5 3 3 4 18 (p512 [
  0xaba4989d27ab366e077a7ab76b0dc631ea5999629aa2bdce93a83733d9b3719671c9c66caebe13626c9f2db5d2761d5f9fb0c2b9ae35c82b0c619aab93794ebb,
  0xdd3649d3e47d4749cde10534ab24c9aa8e881535214c55262db43a5053a99b1920aa39ef351a3cba9f27a59015ac67a9a1257a252fa769ea952da5ec148c8c19,
  0xa29f271fca92e65a3de32cf1354652757b2c3b4bd7b8cd9b95f3d64e4753149cc96599e2324dcdcc549d5b2024f97ae3579372cd5b3bc9fa0a59b8d4e930ea1,
  0xc917aaf1821275b519829da4159ab35e88e94ee36489b94e93acdaa1de4ad151ed364b55f52e4eb37c8952047d35431be5370de516bee357a7c5489aabd1d3b6,
  0x2cdae3aaf426d4e
              ]) (by decide +kernel))
              (chk 9 4 3 2 5 18 (p512 [
  0x22b51d0ef1ec9fafa9c54b5d36136ef2b426ce324cb6a733e0654d0311629dc6a9a7c27c6e538f293659311db3f61854cc33993ecb5789b30c9398e6f29d76c9,
  0xbd82a32569aa6f5d8939dc9b9c25eb5c4fb444ded668b1cbb242386025d8bd6b9473dcd74f490cdd3e7959cb466d3e1de54926a72b48c9de9f6686ba7c49a9d2,
  0x9897b3761bc420b53404ad27c93678af3c5f22bc35d3e6399abd20ad5718e311f26d9ea9454c1089455e2b91c63c6aaaf6184da4cf130c82aeead9861f0d1304,
  0x67893bb4c549853af4c5718d752c931dca75d92b19695d2c7195e5e97238e4f5f2424063a768ed3857226d76d711a4488d2e4e90c68954a2a13acb578ed19515,
  0xe539ec6587759aa63dce3618d730cf64dd266f0cf27d962f4cb30dc68d578d71da6b87c499868d0d7ada3e166d7b9b0e35d8e6f5dc141dc1f0e626c7322d7353,
  0x32033f344638c371a3e8d31552166f93b462a34d553859a7c3c94e2326f2353ed70de7cb34609da7c8933e566915e8752f47194e930ba88a7a9a926719969f1a,
  0x2b0c9e9de7ab8c76a96619c6bb19e708cf24cea489ae354d1335270b67335d3e2024e8ea6a99ac309b274ee931aea38ed1de6e9f3789116674dac2cd3d9ba3e6,
  0x67a4c1dc9baf8cb578936
              ]) (by decide +kernel))
             )
            )
           )
          )
          (br 73
           (br 83
            (chk 7 5 3 3 4 14 (p512 [
  0xfb07479b90354e965b1e2649aa2e8cf3c9d23bd9a28e9bbac911c675a6cf582875b3dda4c5352729a9ea26b474fc149ca6a98b35f30f2328297a2f51a65936bf,
  0x19a57a02789363d54ba39d681cdd5315a48882c9ea677819b4f50e0a9f46491598c91ab111e31d718b31d68184faccebc
            ]) (by decide +kernel))
            (br 136
             (chk 7 4 2 2 6 13 (p512 [
  0xe38c478f1244e135566573dc9b01f2bb2ebf470b31664dcded6938749f2b329f531969d4fc22cb52ccf2479a2f7a3afc7099a5d8ef649863e474b0d1a2757ec7,
  0x1c2b332c1fa9e81996f70799b96a7729e7b82d922f12eecb1eec198a9b11a648c532c3e8f9bb0c65a9e779ee61d4c16d6632cb316a8091e5b07c65a0661bde6
             ]) (by decide +kernel))
             (br 118
              (chk 7 4 2 2 4 11 (p512 [
  0xd788c327c6b1e56b1d1760cb373dd86186a1891afce44fa72f709f24586596d737598a186f9ca7a87c1c23d87377489f24ebb1d2b56582a586e921eb332d8f05,
  0x51dc5eba478a1ecf212749ea77c9c579862bcc3a1aa6bf9def71523c992c70c34953126b3749ca9d2d2a2969bacc61b2deef91d23c827cbb65b3cc36484eacca,
  0xf
              ]) (by decide +kernel))
              (br 124
               (chk 8 4 2 2 5 16 (p512 [
  0x19965db1c4dd4341ed29b19671a3471cfe8ebf14f50d7ea586f2fc5717e7752e4e41498a4ea3afc3d52b0f2734b8382f4713a95ab33bccb14f5999698a45ef53,
  0xb063d1c2d68e3b93e61b2c67ace0a30c4fa3cef2864da7298c1ca19dd2a2cccb28e571dd9b0f2963b8ae93935184459ef430511766141d6645b84a1c9c49e9e7,
  0x16e8eb319e61b2def370cd284f13deee828d17597620a7bcdd977324e6698e7b827e6e48acd01b58b330d3520a9c89cc1d2a357377bda43d5968d0b62fc9e8f4,
  0x30c96aaa66d1d3f286c19869a883e668e2ccef5e8b326ccf3447095e75d1d830b32d68ecb8294760cbb99ea3ad4c9668608a1
               ]) (by decide +kernel))
               (chk 9 4 2 2 5 20 (p512 [
  0x320acf6382757eb32a42ce0a56b3c4d95256b54818cd679370dd8647ad49285aace6e71a7c5989bbc4ad389052fe4abd0bf80a6e2b59632d52c97b8c943ddf1d,
  0x6a6191a5eb3cb58b52f59ea99c7272864dd43192692b9c7477885742505404e919674c1c1dde28399680c9c59a7e74874cdd2583a4f475f89bbd4e91c646992c,
  0x80aec28e67c1d663d5770f3c89e9054066eaa90587bac2660ef55a8eb136a5a4eaf1a265aa4bb18a30dea719d230ccf3a5970f0cf828f25ead51a30d923a5051,
  0x67e41d76c307793936719254dcc31866f43e0e9f0b32fe8e38d86f71ea74b1d23052da92859936c3167479b947718cd6584dd3d83d1ccf18a67a4eaf2a274af4,
  0x92859ecd13ef50cf669ea9b26e718cb2cce3c0b0dee166e93d53f0b32edea404bb74dac166d57a9d34720e59936cf63875a723ae4b071c67495e38cb3192aabc,
  0x994f4a996928e1a58bd9b8c33ac75a154b26ce1878e1077afb0ca9b2cb6a8eaf37c1c1b9ea3d4bb3acf6176c3748f12bccd17359bad7b274f82da7d39404e307,
  0x5f54d873917a7099e6182f56665bace953ce11b8ef0f1ea61aec61b260e2cd832fc7b1a25f9d4c92ec618cb649765fc1ca88b560c7b1668f2a6025d9de4e3a45,
  0x4faccbf186348af3714b2dabf2bd1c28f696555349e9631eb24dc779ebd50940cef19a759016186aacccb33c75abc153
               ]) (by decide +kernel))
              )
             )
            )
           )
           (br 169
            (br 95
             (chk 7 4 2 2 5 12 (p512 [
  0xac9df251cf78eabc49df247d7fa8a6249c70d1d9623f2751ca19294749d73351ae9fa6214caf25a7cace9e3a4f95563e0e12bd1cd795c448fade494f5255ae9b,
  0x10132cafd0c93abe83d148fcfc1dd527b89d265663d4e92e51f1d0fe4788fcad31838ee57d4728e8fa3e4e4b50122d317bbe464aaa20e54d1cf723e4
             ]) (by decide +kernel))
             (chk 9 5 3 3 6 21 (p512 [
  0x320f5f1bc4f62a539ccf72bf4320e4591e57a0a7bb0c8ea8e829072b4c5242c3789de9f6584754ef13bc52ddf270aecf30d761474f986cb13e53bdc65bbe06c9,
  0xb3789de35cef2ed6abd1ded5147a5a9ec3888af95ecf15bb5b0ccb15b51d5f3c4c359a63113548099652d86f97bcb4829ee1b55226d071eeb52bc8f6294220f7,
  0x6f0468f6bc3c668a78b356d86d709f404f6749ae354cf5a8c31dd521d278a7d7a1dcd7578af3d57727828a13c50f1052556623d87277c875bc5013bc3a5660ee,
  0x1dc2b6b32d826e86a7e1ceea7829c251c2569ca6c2649f4d9ce0e2867353accbb6782346f4f9160dc9f4d8a1478b927292d1d1f0bc1d86234b520a4148b4052a,
  0xc49d4559a7b07828ef2227787bdcd074adda3b5aab340d6a48423df2939d29099ab557c9ea8a4145dc453f3e56b1f61d2c5a9de29c50e7292d1ca3cd5da48525,
  0x91ee88865a7cc33864f4522283ade67cfcaa95b6bd9632def3516617ab332cd52d86324ea796d9e3da9ebf0519677a0e5e8a3b8495b3632d2b3cc4507598b332,
  0xb02a2d6d4359996245ef2726cb69fb9865c750126cbb1669fa0e7ba7c49d864f861c9d474f5ae3a597873783b51d619223b46f4f865b3d5b938b33b4cb7ba233,
  0xd2196ed384c3909394fe235f076a7cc359a063ac8b1da7aacccb3847bb0e861969f30efe3348f2bd1d15ebb26c758636b860a867a96a50acceb32e4e81826a9c,
  0x93a0e0fe7bc9cb640493a0ecb3acbb26c2e5ee5b67dcc98a4e8e8d73b4f93dd864ad074f9272427bb0ccf41c7bbe4efc39bc5993950cada87356191d4f93530d,
  0xa787f
             ]) (by decide +kernel))
            )
            (br 100
             (chk 8 3 2 2 4 16 (p512 [
  0x34e14f99f35a38e32ec65e0c1ad0565b3c5f99a15d3f31d07af98ac319632cc32fdf21f347718a778a6e3b430a3a7cc365861a2ca77b9de405c65f8ed30d3703,
  0x635495e8b7bb0c26e7ba4e6365b3c32d15a68f731e6a56c4fbdc3de6a82cdcc7af84f9313866a7c98cbb6782fdf27bb0ccf1f2cd24a76c242b5dae117e669ee3,
  0xbf11a5a98a5ad37217886352c4e8af2a4eabf3349fa6e9387f2d5e24fdc663c142a60ae113a5fa8a32d5e5a98a71c74909055aa0eedaf9070b56b9c69f5ecbf0,
  0x4061e4655f43f1e65b8c5fa3a82882a54a916aa3b2dda17f4d415771475fc9ca39c64157f357c8a7a6f0735c5a9536b1365c55e
             ]) (by decide +kernel))
             (br 136
              (chk 8 4 2 2 8 18 (p512 [
  0xaf3524e6ba168e399eca3986bb0d7355664dd869b0f63a586af9aa679da77c0d3eb5137459361ee6b89d3faccae938e10bd4e922f117af926e1157af72668ebf,
  0x953366e9b24ebb618398d6710fa631fc30dee75b5c61a3cef0a3a547f59839a55e23ae032b06698d635e842a0a4cacceb61ba419a6b98c1f59a9c93a56428579,
  0x3acc14f9764dd5f7714757a0662c644fe969b9d6174e944bc5868d11e4c8953de0223a75404f9659d65d83f96c3d8ef0123aa58f6af1d2a598a8e9ae8f0ee414,
  0x99586214a89f34729e17a453866ec302f59b53ea27ccdd6b0a7d44f920a3244d1d66719e53e29ce31cc5b1721f29d264bd16c8559b3ebef112b32e060cdc613f,
  0x3b43dceb598cd81af4d538c29d821d2b34e8eb5e976cf2e6598af204bd2645e88b3e5223bd2c6b8a91da5ec74917b88f74
              ]) (by decide +kernel))
              (br 175
               (br 163
                (chk 9 5 3 3 5 18 (p512 [
  0x1a96b31ec8b26cb638cb36588096caf27c50cb357b2ceb67a9c8a8a2a0f372032d4fed20a9aa95c70c1efe938c3a8a574fd078e8a1aaa4295e6a53d1d58deebf,
  0x5c33e86819e48285749cc774d55da415213345981767b06797083a58234567631e46199ae1186b19c6bfc9c4a8a1475d22cd3e571f2c747b2c414632cc8e2b4a,
  0x1d20a7cb1d3ee30f741e3a75a4e3c47499b97555865fc30e5a58c6d9ade45159f257c82e9f2c340c9aa32b331c8cc1c5aa0659dfc74895284ae839076793263e,
  0x5866085b1cd3f375984fc9cc719a74b0eb63d4b920a158b657acc59c0e8630cb31f2749da8299e3fc1c59987374da3c2bdee3c63a5a57f29eaf30c928ae789ef,
  0x28e96ac33ae0e1fc50b0d8e26ec726e8cb0e0650d3920616b45335668e95f371874f7ba6c3b4cd23ae9619153b4e9474f10e678b3c4b56a3c87383a5681a7c3c,
  0x20633ca7cc763e86f920a8784fb34af678cd6192133cad27de31d13e27ed6618b950b84618f7335051871da7c9c335867583a9da749bcb59374e6c69f50c749f,
  0x4dcf719a74b3c8795a488b94d5434653e29f192a55e33d16ed1ea31d374ae6a3dc6391687b3d5
                ]) (by decide +kernel))
                (chk 9 5 3 3 5 19 (p512 [
  0xcd459ba8626eada6ce34f92750e7238d378ecd5ee23a57262a5a86f71d63de0aaa877416021fd072de1fceeb34fe3a4d51d95cdc2656a4e83b9cd6657c9d7ec3,
  0xc6af9389cbc4459660deaf142b3808b20a1c0acce34f9593b46f48c14a78b332e6ea593752e8a2a4b598c7427c9c8c680aa49cace0a08aa7a8a46cdd4b8ea6c2,
  0x8f1423f89ca324fd6d0737acc76b2c66b062ccb93a65619ab33a6c23c5055859671cd452df2272b1acccb82d340deb38290552d6b1d2b6658eec18cb7695baa9,
  0x6b23077f2344fa027731cfe2cd01556d618a7f48c145b6565a891828f5464b5415d2414b566cd4659014d8e91655e93a7f3b5e2334f55a89a9daf12d51b1d9b8,
  0x91d378b59da92c151903b6b7394960a8e9be7e52c3a8de1dd525ca842a60a8ea34a5a6b2d638b51d670a9a928cb3a4272a2dc5d270a7dda27d0128acca7e80ba,
  0x543e3ab33ac7b98f56453bad4f06359b3465b860a3ac4fcdcc73dc2e56a78ace6a4dc90bb474cd63b431ee8cc0c8e89cc151d28a98b8c9cd6e9e1db051731da1,
  0x49c2be6e879c22e629e6f011da40a7c3864e1da9f355734e66f3f43e0a27cad15eb595b3732c53cad0f9a8bd3b50109dac97b0524266a0ab
                ]) (by decide +kernel))
               )
               (br 103
                (chk 9 4 2 2 5 20 (p512 [
  0xd0f93cd1d2b28e7b11a254b6a8eb32e56b9ba56c307b599cc6188398e633c91b434dc3c50f0613cb1dad830f8eb02359839bad97475ae1e0c69f2647b2da06a7,
  0xe915ebd9ba7e0b3528e0c67756c838b1c1d5b3dd1d6630c172c39ba0ecb1ec7706186737b1a0eb313716747839cd3e12141586a1c1c399dc1d5863d8eeb34591,
  0x314330d72f1286f90bbb1a865968ea8c751a28f3d3dc568c37b8f79e8f966cdc98c656a0c39bbdccd3865a0af59a86f91ecb9a87390f91ccc337aec31ee628a,
  0x2dacb344c3ae6f155432c9650e8ec189f61cdd6b1d12b7ca864c4a3be5ee4c4e18c8b5af42cce6a19e44ad1d51e6ef711e59932e91372ed664de869578884c65,
  0x24dd974d9c854a8e639bd9b5dc143a4d132d522f4f2344bd28681d1d1a5646f3a53a30c28ea7c9572ed2644796623e8ebd1399b830d3e4da3479ac9da9d7886f,
  0xcce9508b32d52b592869ea6f4d8090309ba7903b996c5e9277498e196c326f0618ccba38b3a6cdd3e1d56b4044d9d65dd3e2ce02e926e93b2c59b06a1a074720,
  0x6de21ee8c9bc3dd86a29d7375a9273c4508f24696a8095b371375986f57936f7166cd7cd1c5a89284a9cf32f93b4e91ed66758b3a1a0611fc3a6eb350c0f678a,
  0x2cd432d5012b48d1314e5e23c91af720ea18f713eb350c849eec38f759a8719508f716665b56958ea8fcdc3dd211be
                ]) (by decide +kernel))
                (br 97
                 (br 154
                  (chk 8 3 2 2 4 14 (p512 [
  0x2f71ae21566475093a42bbe51e3071d534bdaa91938cf947e7e7b859a7e3bcdc93a7eb693f9bc7ca396d78a0674cac4c97a1673749cde3e4e1a3dfca3ae6d6bf,
  0x65f2508e35d44f9c28792250dde0acd296b58c504ca4566989946f2869ba6de25fd370dea58c13e66f6b65c9bb2f1d5a86093f054751a51cb5a7cc18c582a454,
  0x21a7c8fa6e4deb24de5ad72b68f976b0c9ca5c3cad97671b1eef0511943c8d2d5da2f432ed31d74825566d72ec9bab6b4865e0569ac937758bb54a877782cf42,
  0x4acb512b2666ea1c3d2d1377a8f93d68eb5865be56a46d2ca88b516675b897a0852f4e3b4d1e3ae913f8f93778aea71ab63a4
                  ]) (by decide +kernel))
                  (chk 9 4 3 2 5 16 (p512 [
  0xb93813cf72cced548b35e96b4ebc49b93738ed6b513ecd13a274991ed666755e1fcaf22c421ae8b9fafc274993d57e74a3c2654d43d6a3d4f9242f75fa6e8f1d,
  0xb8b34843866e83afca5a06b5a290f5fc485525a967371e25aae6722d49ba1e83afc71b36625ec431e2c1a6f6d30671a0b7f2ec5dae67e20a5f9fc9b97ef720ab,
  0x4d87f26c9b551325084e932573f9368f11f2728a92cfc5fd6949ce1a383b9ccf5a292798dad7ef9296958b6aa4a79c2a5cf47cd6470a56596db4d0eb3f9aec59,
  0xbb89d5ac93ad74d2e28097a2a347a5a0ab51451ddc2385055489f1ece393a852a2f4cb26ca5ade8fc159a32c4d86559996f10e3b5b2eb520a4ca85ee49415cfe,
  0x750df4759c635cde315e256d372a51a9127235e7e4f696ad85997e919b86f23cbb93dae9b0526e5993749e9a718b6a4e489bc26e63aa49d3787aa7d425aa4f59,
  0xb27f4529e6b95163ce459ab7270de479c21237762adb37b5837e1c93d2ca7c3d3716a5095b49d374fcbb378a149d3eed0b3404cb15ec13787b3dd6a26d995b53,
  0xac3c5951f41e869eaf66ad1f93841cebb1cdc4f56654d6d4526f4bc09075d88fcdd4f09b5a97a8f8ff5b50c59d2d1e24e5d9dc5a91a4de7ad731e7e23f3d25b4,
  0x65432a49ec648197ab52325aa345a919509190a19ba9675b897ae916b4f56a50bdc9e94b4656aca91a2851965c8493a72928a92f4a132e42f124a4953d2d48d4,
  0x5
                  ]) (by decide +kernel))
                 )
                 (chk 8 4 2 2 5 18 (p512 [
  0xe05d3c98e6f4320aac90543ca73c88f1da7c8e982a1e6359b2c7c9369aa3a23ac7b54cb87b8c125da8c8b3166d5116ed152e14fe0a17265bb51926e8cb854303,
  0xac5a93d828a14173a5ad359698a5b0c650a0a7ba6c2d4f926d05318634147e18d5fa30decd87eb5d8e6e26ccd8f70729e1eb307698d660963196675c1ca731e1,
  0x351ae31a9f274f60a3b44af36e13563ace12ee5a9abe5e249d4b66ce1508939da8ead78b2970753cc79f35bd186b89e9e4a1578de3e6b74b53d87b183987e635,
  0x539ae83a5a3853f315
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
    (br 129
     (br 130
      (br 146
       (chk 8 5 3 3 5 19 (p512 [
  0x2748b347cac85bddd0f8eb9c1daacbae1f53a8d0ca8ace30d965668639c2bf635993a7b982c39b8a1bac739ee61b1453dce67abeb31d6e39f8c32dceb3ddaf39,
  0xd68319a759538ea7cc94d874d2ceb6bcfc61a5e678cd52e9e26e9f9514fdd2c36b93f30220ea33735ce37585355f9ba3e67d4561accd4c68f76891d609533364,
  0x9a2a6c30fe539265b9ce9120cd775cdc476a2af8f758c73ac6eb3258a594afa531d3256e3048f8b7b9aa7511518e8d395694c7511739c6749d6910a5bde3ab19,
  0x16359a9ac34745649f43d7f599822fe51b0d536b9
       ]) (by decide +kernel))
       (br 74
        (chk 8 3 2 1 5 14 (p512 [
  0x65353960957a8c3ca9a5e9ea8e1ee6d20cc54b891314e9384f544864aaac39f89eb0ca34bd6648443ed664b0d822cc59883558d6f530d9e32c9b2a33d485af1f,
  0x92aa6099e2cd6d2fcea38ccb4f97f1773ca72aab04ab3ae6f211d64b9ee4d97e53afe27d472ace128e9339e6e2aa9cbacc11eb2f32643432869b8eb4dcb36651,
  0x28aff1fe75166539fe749c65fa44608cb64d8670a7c2fd86708e375b36a5981444afa0c608eb4739c619cea39025ea4438696559969f09f7bb266f1
        ]) (by decide +kernel))
        (br 159
         (chk 9 5 3 3 5 17 (p512 [
  0x724d4b4d49cbadfe1397fabf4d4d4eb61939738ff27b35558c32fc6196ed72fa1226babe74b0cbd14eb7acabb391daae8d69caac5f9dac994855e2d4b2de3f37,
  0xe31eed6a5a9e5288cbc4b96e679534d91d20ccd55a9618b58efe6bdac9b52e7a19ea38e155825ce2c31eeabbfdac9b9a94b1ee74aaca79aeb32a69b53c7c498f,
  0x718eb6ba0efe35cf52cc64b8c4e9462758a4b99e315521ae71dd4a7b15023d4eb2dcc550d82324c148c741ff43192e3b09478ccd41d6e7629929b53ce41ed8b0,
  0xb8c738eb24475aa48f38ea260d0c7ba6aa5a86a99dac953ca4759ae54d89719ea16ed72cd433042f5c6a1a463a0c0a463a7ab8c38dd661acc75b5c3ae863d4eb,
  0xab3afec3146c9126a5addae35c55aceafa8ebf8d72feeb1feab5bdac25d5753718ab3fcbf8cf418e71ce972cccfa89831d1aa8eb26860c5d2d6ea9b5ca38aba9,
  0x2c34f38ceb0ab20cc5b5dfc6ba96a1992a7106b18b331
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 19 (p512 [
  0x58ab18aa7465c29ab04a39929ad3439dd61cf2147dc255acca6a3e75d166e0e2489975130451d838533c182a7759eb214d46297ab1a428c891608ab59cde7343,
  0xaab33047aa3b3d8f88e99a19345556eec9a9a3b4e770c8494ba569978a991aab43d2f9a96352c7fa8ea9d44a390673c8519129488a3aaaa8c85ea2fd2120d197,
  0x6316a5bc642754bb3abe47d35214bc24377acabe8ca9a1376346521758c327d196ba5eb32529792929b1918a8c9daeb4895d535ea6155590b066f390ed23a5b5,
  0xa6e5a4c1488b4d2d3e30d931197cd455ae65446bca5354854e192cb1fe8ecf4b4d3e8e4851d1526098a50d9ce314f6296e71a6aa7978b8aa63990cc2a2c5597b,
  0xd1417e63bd4cd196a7b0c0b341d65ea65b3c153cdd35562a59f458fa965c4e15454d47c4669ab330227d5347eae23f5174b066e39c9f614615eec1536221c6a7,
  0x396e61aa72910f57d5339ca5d54d794d5d4d485d73714d5dc67a9b991473269a67bdc25d965f9c6244cb27d67111668fba65e444e91c2649778fa5f4d9b91975,
  0x55a7e32911ae32e5e44519a68d727dd2c32f63d642a591197d3c4d9da559964853d4654ee16097f47d2122290a1f4f196a58c37bb5c3b6428fa32e133566156a,
  0x7b2f0ab6b4d12eea38d7a8d2c3a5fe7a91eaea2632c0a5e24cd53246496ed70a8d4eae27e329ebd42a9ea16f93614ca1aaff57f07810ff5b4ed94a3e7a83a696,
  0xea2a3d343568e61a9eb316b7a996cf8fcf490a520cd3d63e71ca52117ba79c6475218fa9e8e2f6a591d5550f27d961c2b7a3f5352d4f21a68cf23b6923acb536,
  0xb3b8c0ec3477f35d6326ea2a5acdea74c7c65a8e19661abb6b187932b216e61da
         ]) (by decide +kernel))
        )
       )
      )
      (br 151
       (br 95
        (chk 8 4 3 2 5 14 (p512 [
  0x23b53a22cb7a3e95adcb7926e70e7459dc48a1e39e57370e78092309598b1a56e73d48ebb464cd447537769fa9d28a9ea9a7ac266239d6f2d76711173cae7ec3,
  0x9a8707959a7e60a4d362cc98992449ce9d126448992f58759a2c5b9273f23ac121d222245bb04322795bcc573111d22e4959968b8a92e6352b474f53a4c5b9e1,
  0x932cea1a8e7e0ca39946bd0c91a295add36518fd26ec545ca4cd8caa6d6b28e86959fa99989011019fc744de525ecc566e70bd11695acd9a4c4b314eb7195809,
  0xaaa1e3d43ebb47ea3a3d50f475db432f259ad298a3b4fa5921424f516e87aaaed0f53b6aa3d6971d4da4c74a5262e124ad6f1ac4055353896c1a6c4a494d2e86,
  0x53c24a5b1a7a972ad43cb78fe52cc94d9c6d51aa51860d550f10f4b458e322e560f54853176a9ca594e9ba0264c7d36b72423d4cd
        ]) (by decide +kernel))
        (br 135
         (chk 8 3 2 2 5 16 (p512 [
  0xbadd17430a931543135458b6bd7f9aae30cbd2e8653529086afd0d3622dc693030dcea92dd9e1da735389f6a876d65319b9968e9c628e9b92e7392c4da4e86b3,
  0xac46b2c648809e4cd386568e9ec62a523b4ff4cd4d4e9b0e73fced53a8e5a6a651c961ea90ab26792ee1404e965876a3aa732c3b51d539969f14eff0ff539364,
  0x609965e992ff07b6499e5b9cc875387f9c227caccb5cd3e8b1c24bb0c3d9fe619923b476d343068e3f8cd4eb8490a5276a666e1ecd5b0e5618a46b84ed13e5bc,
  0x4d45393e2b4a915a0e4f246942a77fa02e13a4679962f8cb1ed3739c
         ]) (by decide +kernel))
         (br 155
          (chk 8 4 2 2 5 15 (p512 [
  0xd25292d36961da9f06b6093ac3136b712931a9e56b509b6494628c519bd421d47b93651b24e116a59946708afbb52ea16187fcacad1db3d0aaab5da70b253ecb,
  0xc59486b5e9c34b98b9c809313fcf56099954d434e9ee1867540473a347f9da56a64aea9e7fb544e982b71da73b26f60b777182d3a3e9915d569932919a689feb,
  0xfd404ef0c54e94e891475b9869709f77b0536404ef1ee7f9da77d2d162dc45b14c395b2425926618c338480c27022b4c516e6297aa72f695ac6b38a8e13247e8,
  0xa6d2b5bbfc3d54d264cd6a8b77fa7c305ee129aaa8e9127dda1b4c57f9353fd692d39751e562ccb74cb0c354a34d8769e65626dfe29a59cad3e3b586e1126618,
  0xaaa4c8d264519665bb546a83c
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 18 (p512 [
  0xb14e7b926a291d386422dcf70995398e5b98c4a54eaf98e93a5a6c51e629f8b3adc995398f2b0f729ed6a596912e9eb183badd3617cafd2d26b307525b3e86e7,
  0x973998f471012b6c2564f71ec8b54a6acf122a7102384cfae8e619e5edb473494fd2e438496b5b54bda56b4a62a91fa933a8971335d1cd224955a53d3d6624c6,
  0x24ca3a2ed6a589733e56a707b8ea563845aa8cc730e2a9b136a5a564c9a73f4c76297a22d7352dc331a7880a8a9ea7f1d09bc1b844c97b310eecbb0c30c9b245,
  0x749632756a5c9474e5af6389d3856e29729265ee26261a7e9b22ccf116ad0aeb73b8d13342456e9919a2e5c24c9ec3fcc6198d1406d2aaa2ccf53867a2c55569,
  0xd9296ba1da47696ba1ddc5ce8eb7b02486d63858b3be53310b550e529c8b5779c616cc32d5437f9294e55b5512b12a7bb3d5a555291e5825a8973dd875f65b24,
  0xbce3b5e2c778ef94a72ad16f2baa826d2624c9b5bbbca9ad645b8c399c64db1471a963b5374318a71cac95b0ebe304b50dc7f9465a9e4a1ca460ab4948f7958e,
  0x58ad0c37e9eec5959013bd2b34e5ecc422ddec1a78e11fa7bb1453bbe8628d1d1eec38f91516c970b7779c68b17522ccd77d2c3fccd719de4b888a4266bbe963,
  0x2250ada335de7f9eed51264d996a708d5b5113bca19deed3553614e9296d263d98630cd58fadc748c350d6630e3e77af42dd25ba8d64f8cd26a5acc532136b74,
  0x1d47b3049f24cb90c1c76dabda6a51e56555a73fd2ba7a3ec32
          ]) (by decide +kernel))
         )
        )
       )
       (br 155
        (br 79
         (chk 8 4 3 2 4 17 (p512 [
  0x49092126d4227b4730d532624badea1a2aed9a96354d431d24aa2a90b0490cc5fe30c60a2aff125769fa51cd59230ca91824a8eaab296459fac93b455c9622cb,
  0xcac8ff2e559a5d1cb998b58dfeafa0e739fc769ce4d96639d56a79595f54d2b256e71ce6695f54ca74d986ab1cec9929513dca89ee55acc8b1565c96ac190c4,
  0x4227a9cd35350c912a9eb86967bc649ca8f214d9218abfc4c54538462d265c88323d164dbfc7f91ec3a5abe14b9a8b3a2e6cd517274aa5562cc4b9829faacff3,
  0x73cd498982649aa9a824ca9a6a86bd354b6183352e54745851d35577099b53466d0c41aa55612e50a7e60a2c4194eab145a68ab4b98351424a7ce6564e55355e,
  0x3849ec255107939d2b55a9721297312968a8f59594d55ca5a5725455da4652b1565a6568cacc74a7b15
         ]) (by decide +kernel))
         (br 127
          (chk 9 4 2 2 5 21 (p512 [
  0xa2654e25640a22c32ee9918634b2475d4c4d9226493250916569568d60864a424c9a4a6b0d532429aa528d8a870d4c538ae51b24bbaac369ad23d15a3b0e62cb,
  0xad2e17a61ae4c52129fc5461aca55a5e523dc5eb0ce7186a59ae73ca4b2aa7159893927331445159084a9529b3dc5492a45b5cab64a8c5a8ad2d5321bc8f1fd1,
  0x7a9ce7bce4988d72e5397bc45362ac49922a10eb58e5655a628aa549b1d25e9566b33473c451ec31364593f2f935759122b49b20daa536222f4d530c93222f72,
  0xc7d3ca4311468419d6b9c86a6b7136c18fe95b541e58354d215386354cfd6b94b3dd1655b242a5164b92b13154a2cb70d6936b95624d0f51c55bdcaabb427e95,
  0xd31454837393f5555752eca334e9a18bfad329454628778c9199e9564f5d365a6873aac334d7b2a8a8b1ce90a6e22154bd28641ba47ea867912624cf34d12e66,
  0xae7eb91ee53a56b5739112e52127a2b4a717c8f41af4c146aac279213dc4ba358214d3f58a688ab2b53279182951ce499826b5384ab14ad2a5ae9b2964189cba,
  0x9d194848b1da70bae96bd8c122ceb284e735a4c304bd49a649e88329da228e459124aa567ba0c479d57223d8214b50d452d5064ca9eee55d393a43365290a621,
  0x21ea99ce832a6eb041af5168d1433
          ]) (by decide +kernel))
          (br 136
           (chk 8 3 2 2 4 16 (p512 [
  0x1121564f251aac51a42c90f319708a3acd9a28c2152573a025ad64d76189c8c345d2c3b5829c929565659fa6c4a6a6a396aab988b325d212aa90a33514fe8ab7,
  0xfdae1ce709d276a458712725486a6c309899a9b1132b73921262bf3dd8615253b9c9345996335311c266d4cd530d5651cc339c73c9521a2b244da564aeb24a52,
  0xe7252e1558fd3b53251d7b3135c2029fe0c80a434795aee5dc59912e7131738e75fd2d451cea3a57190e72fcee4792f3f488465ee76a56914067232d2b197772,
  0x9f9668caac559da5ed14599aa5198e2e4cb1599e9472930a6aa5719183211ab01558ab2aa60c84a3a971949b84539c22f4d5598a9a660ecd18b738334bfcdb16,
  0x1074fc
           ]) (by decide +kernel))
           (br 154
            (chk 8 5 3 3 5 17 (p512 [
  0x9cf5d655ceb495190ed5f98eab24a8cab2bd18ac9988b28b29926dbbd2ceb5b57f296405d664c9475c667e232849d262b3495cf62a5ecab4fc8099295c9586e7,
  0x56eb70a02649774ad47768a5ca5ee47cf7a98af982989eeed3264a2852b51dd2c317e8c9aa5e92b4a5195c92b4f557465c22034b296acae75724a80d0d19202a,
  0xd559e0ed251d2d3d23419b77595c2fd2cae91d26ad0e8e11cf715543e9aa19d2564e992a2aed13d33652e1159335c27ac7ea6424a3abe51b84d533592ab12b1,
  0xb33aca30fda59d6e119a5653f13655d51aa89b56b549eacae1948ed92a0245476a2b97958
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 18 (p512 [
  0x3708ef17b52d7ee729695d1c355daab0c1908e751b8426cfd4262a7b9de4ae0ecd29a929967098ac316e61b5c385566350922d4b738e7a38ed3dd4d61cc59329,
  0x5629ca132caba9986cd159465aa628b3257573f5ce7a86a9cf5f059739e46ab34ad50cf4509ce39cab418eb1549ec2461a3255e1caaa96aea768e2ace7569aea,
  0x7a9517689732cb339def471ee74a1e6bb04a39da92a1e6ba9b31618f50f54996f4739d4316e2cd09738ad51d7f3d50f4ad572130c538e743d6e3bcfd3ad262cd,
  0x738cd3d4246c69592b5bd7c2cd91c189e9d6a1489519ca421370f48491bbbb41ac59a4d6f75a1225685316b2e72728785f8fee73b536659af531074aceb2cdce,
  0x60aa45a8d219c8669469ca87b15b55da3bac1d68aafcb92cc76a46aa35515a39255551516e3453648acd5b090bf50f367ba9652c669517696eab568eb52e8f31,
  0xcdd620f2128ccd1ea9ee1cf7ac8cd3dc93b68ab3dec684d1daa41d1551c3552283d64b19daa1ab24987f66e562acc529c42932bf28c76a4acda56abd2d2258ea,
  0x7a5495c75ab29fa355643cbf0f5558f53ad26458bf43cd3532a66098e8d5b8eb1ea3dd36ed2c64dd647b8f52fcdebbd4c499392cdd6958c147c7f13709a9adc2,
  0xab30d1f2becb23ea2aa28ad35070575567990d0cb88eb13643392a21426196ab390b9c5656590cc43bd4326cbf29c9710f5fa
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 159
         (br 115
          (br 146
           (chk 7 4 2 2 6 13 (p512 [
  0x6aac9d2a29ca84a317e538b621d56930f757d6f5b90e33539499aa64a6e53432fe9c97353e23530e921298d2c29e96a9bac29f02988a1ba9d27ba6e860be9f35,
  0xd32b94830e57295eabec53f4576cabe92baf853adc935583dd6e64cae520d55a6ca94d449597e49a8b5f2be94b16229b16e6497755afaaf99e4e4bbaaccf4986,
  0x1770975f256afaf460cf795ca4b991d5a6a2afc442
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 19 (p512 [
  0x62e6ab078439c233d1655df54e14eab2f69619a4999eab1593c9466689c992a794d2c2f4032ad2954d4e67bae8629c53d2ceb1562ad37194757331ab7d3d7f35,
  0x864d89b4b93e53c1d67470c4abf759e83454e59d0d0794a564add2095add364754643ae5016a959aa9293fe2a1d7295ac4daccc314b59e3af762ce4b6afed7ae,
  0xb0aaeb727d367599e0953d906eb0aba58e13259a4052aaba6d4e254cd10d8624c8b26ca320c9f106b18c64ac8cca462a52994da9e0e16eab1577f29c1e495759,
  0x1434463a7f8b3b0eb71a311384ff95895ad51594aac94d4d4e50d071d76d2863ae0ea716a8ea02a9a22384a1ca553a59d64a453c75567fcc5269b06aae494956,
  0x594a228d12b8092a992527fa22d57b92906d2d49794a0f4b23a7f88d2dcb5456522444316c1b6ca948b6a94ccac1731156466993292665666c5920c813260e7b,
  0x6146bf18395acc38686b0aea1ec8b2cd8a4acc95aa9e97290126524c88e4a4de3b9fe5593f2b1724a45f9ff4398ae76f358ab57d110852d4ab95a87291652b4b,
  0x8a5ac76b28acc55317eb192e6794e262489c3635986b33d86564a70d66794f2b19e53d0dd6232afb072b25649a86bf1fe7590e3fc873aeca8a9435aa9d563aea,
  0xde1ff514049edbc335c2936286f2b4bd1c254a14a79ee9eaaec5b29433dca5acc629225cafeee5756d5dcc55a88c895314576b25765888ba895a96bea65435b5,
  0xcb3b4a97510bfa8c663af71ee6688327ab334622cf1014f5113b4ff3d8ff0e1464ff8eaf4cf4587bb16b187975c756616a5f0592fc4468bfd56a727a3352680a,
  0xb33b9173d0eb1ec8b599571d3fc265664f9561de227f9ac5b42a
           ]) (by decide +kernel))
          )
          (br 100
           (chk 8 3 2 1 6 15 (p512 [
  0x123e95a5887558713fced958fd92b0c564d73865252e6a24ca5d4c4bac64991f47493a9aac94884d2d568ed1dde4ad3114e56b1452e52fd7f8ff156cd255c69b,
  0x715acf2be3dccd57e5633654a636753d390e14c5aea1d2d461d49545494a6229e56e34583b3344ad0ca955bfc7f9fa1c4954589ab5c95af91f23e6b0449adae7,
  0x4b1c28e97e71d7d57350ef5bad6958bf53d6b57c66a5557111fa3f55d669ee09f45b5d07af8930d75ba0c9f08c51a3f73a585cdc28ebbd5623251c75c63de574,
  0x35d6b2963bdae958a59ed2b2fadca592b4e6be4c53953ea6ab14e77aa6958d71aeef23b6b4aebe384d58c870a3f530ef43ac670d7c6a9c31955ca4a59
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 20 (p512 [
  0x547bb0471a56cd55a7c072849c5ae9587b92e5ab5d2b5cb0cc4862c44e1958c32ad364c52b2869597ac55393571a5433c4bd1ce3958e39a861cd52b4db5632ff,
  0x2adee66cacd728d7238494a3b433ac669ef2b23a95aad4f9b1c659ec6a194356867bae6a4d67250ce995e248e84d54d6b94f4b28a71cad7a4c4974ac8d708974,
  0x67a8c6797a9308325c6697a41922a77195a5caac38ed661c29f355e96e2f4e149d2d4e67973644a1926a7558a72dd397589cbdceb3a4ab28ee14dddc959ae2ac,
  0xebe67cacafce4296ef3a6322ad5f5fcd6ab111d28e8b911d3154e5cd0e52253434ae62889314a5119a8cf0a77187bcacd745adc20d6e67a5c7ba6cb597aa59d6,
  0xa70d1c2ccef4ae8ea99073dcef6a8ef76ad48ea56bf177599535f88ca5656c32563bdaa629773b4eb4c52b5f91d4e52b1dea727d6ab7a5861aa2afafc8c8b751,
  0x59d6b9122956199b10f470bf7ba8ec31dee1558c33ac8e92e70a9e75aadaa1de75c74a3cad6e3f495b0c9b354eb38495adc74a9eab4f8b5acd2b678f70d566a3,
  0x5851bd4b36784a51d56922ab24caf8f24abd68ee127a57e529a9398e8a1ca4992f4c34ae621464595f3ad56618c3495271d4ac476bea9d557eed1c21477e9369,
  0x8e9d6ab142608e2c36a91d3ac75cac43ab59e4c539494eb1823d6c67e9de95875ae4ef8c91d172eb5ab56972912a518a12cdd6474a13ad6e4752b25295d7cc35,
  0x53deeab0eb3d6a25ae62133315a8b6972bd3d4eb5344baac7aadb5f1514c5ef478c8a3d44c1aab0c758f7958f5a18f553b3c262b53d6da5c8a314675a3a38adc,
  0x404a38b760c64958bebbafc809d6a392ea584dafd2b
           ]) (by decide +kernel))
          )
         )
         (br 143
          (chk 8 4 2 2 6 15 (p512 [
  0x2cf19a4a9464f50f709da648aca02a8c3ea629a8a8de6b91943c47aad2ba7dac668e98caa264aab47136aad4d861c2952a33d1c2cd27a66a567ac6465b259f35,
  0x2d0f21ea5a9ac316a5faac58e96909d243e0f4750e523052992d4c3047e8f675ca4cba3a568e8a196f47187533f67a3ac9ea8e7e8cda88b5aeca6322b2cb3f59,
  0x4b35d824e52b50c9ea57552870f52e3a2327a99a84b54809eb1d09d3851d879462359259bb68e2734b23a305368a8cd59d1d7761adc83861afd098e9c21dea6d,
  0x309469cb241734b8ea56768b93b47b9462e69e769d71d9caee33487151669c3192d42a672949c2ed21e8cc747698a8eb268ec3286232f5425aa464d75990f465,
  0x3ad192d5090d26aa32e11d6a696b23c9d4f5293861eed172959099e8e36691951c741c28ed3515
          ]) (by decide +kernel))
          (br 161
           (chk 9 6 4 3 5 20 (p512 [
  0xd1573adff4b0e15c9c68705a6cb3d7f9922e45e8ab474e15c93d599e5ce1333d5359f31079495cf012fd3919e263012033d739da19ea599b2b7091da9d661f35,
  0xb34054fcbb9cff1fea71753a49d73a2b475a87697a75b9d7e31ce751d92334ff1cf477b8e703ae52a3dd49d515ce599eacd1eaf72be75cf59e33d47454305d73,
  0x52d823351d4f59eab1928ea7a3dd29354cd4745592e75b9ce9a8d1e56ff1fe2acff6694774875b1ea58bfacd3a262ab3fe5c3af1e2ae9e7fa9c4767a74d1dce0,
  0x66ce72a23acf5a5c74b2c56625956b5a4cf19acdad652e7b1d0e99ca965754b8ed7d0f53c26cc4a3aa710653adc5b94f6bb398f4d0b2a1ea79e4959891d5352e,
  0x2e71193accf73a02464b333e0e1935987b3429cd5625594e5d60b3a6eea7941c53c3dce8ccf431a8e3a23b390cb95a1ec912b94a3a3a642e7256b4cc5db4713d,
  0x265683b9d9e2fcb33ac35cc53933eee32429dd6929c29cc3ea71d0b329dce67992335310cdaba42eb0cd4db25199584e5d6719367ac3d2b075dd6b255529a8a1,
  0xb32cb9b9889b57e7ae7156b79263acbf3bd6f6b2bf398796d26c9584e4c6d6a732e4c52bb5acc4a4b9b794ea31379b136b5a4e0e1970f3250714e2bf3d3359b3,
  0xa72cd9b838b19a23856675b9d6b19ac967cac5b84c49d5ca4a75b9c73966759ff2e7185651958d4f5ae6275b9d4e5347596b57d66e70a7abadd3e1d6b749424c,
  0x29c712e4ac955489639cbaccf12e3f9c675856696b2cc459e6c2e525cbd7c66bddceb58
           ]) (by decide +kernel))
           (br 149
            (br 103
             (chk 8 4 3 2 4 14 (p512 [
  0x9dd6cd739478c9197bcd42adfe7b8e78093983b242e5c266952153215a4f7598bd458b961841ae4e15a51a3fcf53dd1d2a290a729ab54668ab7baa63257d934f,
  0x4c3c30ce7a38b71564768e5ebfdee355314e5452f6422ce2215fa68a9a3bfce74ac6461875d5e7a668b4ae4b35142cc9d5c8a3ae5d643d4761cf4aba1e538832,
  0x75a52a3ae475ab4c318647488d45479ea8ae10ab31cad668cd7b9314f4ed565454aaa49e9458ea8e255868d12a1dd9657ca91867fce4e14c4cd9
             ]) (by decide +kernel))
             (br 91
              (chk 8 4 2 2 5 16 (p512 [
  0x74cd5a9218ca6e8e2969e9e4cd7f875ad757879155ace364ceb43d7ea72626088d7199317f164c58323a6a9ceff4d826d9b98b9eae39d191312cdce8c97e8ef7,
  0xc8c3bf83acf274b9e02644b91d2c892e2f1921da793a45e5f41d1c51511486324457ee30eb544f24e94bcd8e735ed63d42027b73bac3ad1552cf255592296792,
  0x2a88a9a7fd7c7583bb9cff536bea2939a58ff2ceaf9dcb3cb90f12ee724339d58772ceae7f1366b8f51c4d72cd9a3ac734643ca420b63acc6119e4e973a6cd75,
  0x87a
              ]) (by decide +kernel))
              (br 112
               (chk 8 3 2 2 5 16 (p512 [
  0xaacb3123b4522219a62e1e8f3d19b590b3a38bd2ae7a8aca4444953f69622d9a335473fe7b35738326ca94bfc6694b73cd61e19aff39c62a5418365a6c8632a7,
  0x10956587b41ccd485525eb248c84aa42f53258e8782658e7922c52d3da3b07852025988b2b68f312531573aac33521a38a2a62ff404eda58a5c85151475ad8a8,
  0xc50f291598fe9f2aa25566a912aad1ce20ce7d5b070f19a90a1e2cccb41c645498e2f4ad39c4ad163287a3466a9627a66d1c7f9a95a7f87f8785cd2ccd2b632a,
  0x28b8311d4c9361f52b4718e61ae4474
               ]) (by decide +kernel))
               (br 100
                (chk 7 4 2 2 4 11 (p512 [
  0xe52d1d53555a7931abd141ec9d538cd7e9da3fcfd3dd962f4c1242669ee9f39d1619b1932c3de9a98a7dc605171bfd4f40465aa49b19afd5592139cfd3358747,
  0x14b2974f5a50f32e26cffa7b9c76b0c29aff35e52888ed4a9297bce4639fa29e8ecc5ce39cbf61931669ef350c3475f
                ]) (by decide +kernel))
                (br 97
                 (chk 8 3 2 2 5 13 (p512 [
  0xe9563aa42b922caeab29e90190acc17ab341ee2e973d1c2b8d509d22dceeda38e731c425d2ac97e752666a39cff2965fe7a9a83bacee741f2e6b1d290d1e52a1,
  0xe8b94a4e91d64d62b5f7384db9c90b5e1e7f121888b49db1da2873a963fe5e625648cba4cd076e72fe6b4f22276a427499a182a6d7cc518b111d329476322d45,
  0x3acab1153ac77afb9cb541c52e5241cff9ea6a1019eb9d19516ce27aa2b9efe2c6559594f5ce39d7f5f21e474ff4d6bf7f2be0c4
                 ]) (by decide +kernel))
                 (chk 9 5 3 3 5 19 (p512 [
  0x3e41bad7a2f52a29eb93ad66a77399b2a45593eed0d15591a4f8d1234c5c38ab7b8d12ad3ae7153191d25986bcd4a9a58ff8caf4739823dc66d2d568cb556b47,
  0x5914f5ed44f71325e95ad140662ab41c614433dd36a7a7a9086293a7ba6caaad34f1da9ad157226cb927c5caf662b30bd27c96eb15668850a648d628cd4548b1,
  0x31c559ff2e20ec52ad4ee71ce9896aff88a7c476a2849723dd5a425856088ea9cc71123e98254a7c7499aa5c44b35e894bd4ff6a93145453cc73a4d14da2a2f5,
  0x18eed9a8a5a334f15190a327bd142d757a899b3d1675f01cd66b93348b1169b3ac639ff2e33466af54e4c5ef357393d121a68792566229d834f7f8b509d2accd,
  0xbc288338d52ab31dfe29c75c758988829dd67fa63351d65aaa439d0f9ad945c9eddabd16a4e706718b3059da4eba8cd53922c2fcab2b26b9ee0ca7bddce7fb54,
  0x757d4f1beb2544f7465024e49ea73a349481948b49d2599d663e5cb4bdc668b35c96b5454552cb553d1998a9e6a38c569ce8b12e739d68308325cb94c47499a3,
  0x4fa88b4a9d53454cb9c2fe625c860c3ce77f873b1c8a98397af8bf2e55247418d36e71ec879ceff18e5aaa53204b75907a2a6a8a98ee732cff0f755b051aed10,
  0x1d59a4d55a5aca66218e9b3fcb52e52e4a62a088d66be25bac75d15351216296a3c89b3fcc6a72ac55b1c94c551a334ff1fe315654a6a2889117ecc4759ff391,
  0x2636757c6093a5c99aaf88d4d61e6256b850c798a9a52c975aaa453d3a549a25a972296a79e46692a5aa9c5acea4d565569355ac74
                 ]) (by decide +kernel))
                )
               )
              )
             )
            )
            (chk 9 4 2 2 4 20 (p512 [
  0xf1fe94a3a66b0c9e9d641e529a9fecf0546ea852d6b6972c52d52983973a7b9c8ca9e7394f22a992f5fe950ad335153c92a18a5691279304950f8cb67b266347,
  0x2159bb67a3fd1d0a5b8632b9a7a8ebbc7799ae39a89cc8466cd48ea6a2731d4d67aab07fb06429adae9e27d1d077c75293c93acd564d2c84a69165ca7a5ce96f,
  0x3d4ff566428c8c18e8ed4ad9e7232d2909bbda96305965cd66719de1832154d4b94a32b4987304b59cc742860e689c660d8c285673459794d64759de8ea424a5,
  0x7499a6195a688c3186cb1969b09322c9b32eaaa783875d54a6a2aacada8e9d6ab13a45a4dde334d18cf83d55661d6ab0609eceb21c9755bfc8cb25c647471986,
  0x2cd4e4bf26260c969e7794f2e76f3be32556533516e9891da79964748eadc9f3fdaa23a7eb5cd521cb7618838b341d731d4a5ce1579097f1d253353fddb3d1c2,
  0x35d67aaca494c743f94e5351d6ba9e1fe75c74b3ca5862536b3fd6e0f23852145892ab4c5486a31d4a5cf311965f8cb9283b573752b
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 151
      (br 113
       (chk 9 5 2 2 5 18 (p512 [
  0xc1432d3553986ffa18c721c4154d4f5fe788c11fe89456a63fd05a1b253645cd71ae4c4892d48d182d53254eff0a759bd44d45f31c59a7c5d9fe2e7fb0e570f,
  0x55471ff4d18a80b046b8d7202c14b5765b527176c153d6c53a2a60dac93ab28e8d7cd915b5cd6a62f45db0ccd3a4f51fa3d49145b546586197b31789d31d14d9,
  0x7a6a83dbfd1622d553f53a10f7549cc5405827a860aeaff1665db567249cc709f10b657f9ea78a0aa7a38bb202499e2c9414b31767f926d51fe7aa7e7a27261c,
  0x346809972d27f05c3bfc4f88fb5caf3dcffc989fa8e9cc64f747d171477fa2e474f978aaa2ccaf8f9bf0e232fd3c45da33175f8f94e44fab6abbc519afcac949,
  0xd6b0f761b2e871f0f5aa896af6a62f49b32cb68f7a6a6b0516d8297ac927a22a9f8c94d829050b68aa6cbb9fd6c4fcb6454f749c7ba4e5b65ad743b994d32c9b,
  0x623ac916a7aa02c31eb056588aa4ecb359872fc61cb462c1493987431235b5dc5c3e52a77a2a2dc5eb5d1d30d764b4f12af734d8c3658c3adf730fd6197e8eae,
  0x9246a0a9699b114846a88d326228b23a2d4af65d867cb2c6aa3a61e536ba98f5136adacc2dab689202b5ab6d524ef9a1bdcb6a863c4a9cb5573dc2f986b1cfeb,
  0x9cbb111adaf4d516e4f9166586aa0b81232fd20a5e9933f6193fb593949c7ca4e586733d24f4d24a649aa93cfebe11ccb5ac9ca9a93d7c939bc3e65a64b57361,
  0x10ecb2
       ]) (by decide +kernel))
       (br 149
        (br 93
         (chk 7 3 2 2 5 15 (p512 [
  0x761c3ca59865ca3a64cfda2915484f31f070a9a63a58a150c99212609fc6a932b32dce60773796e8b6b843d66734f839a8667bc51917ee75788fb9cfd43d8717,
  0x32aa8c8c761a849f8f2b52123e4c16b90938587398b7203873047c85ba2d657097260cc47c98309a18c72123dcc47cb5d6629cd7424c114e6b9cdfe31454936d,
  0xe7045b9cc132536c32627c8c530d935
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 19 (p512 [
  0xa1ad5e172459526b51c8cba49f89b91664aa501ad8458ea4f96eb94045ecb9dd4210f3e8a6cdea6730c16ba6ec30d761cc40a74fabb6731e1e7ba9661d0d96ff,
  0x5d5e9fb0c62a1e27a6bc453119273a027ace4628c58c91b2143d5252c649ce629ac7f5b8c525c4fd364bb9d0f5c8b743c9526494a733f2749ca1e5b8fe809ed6,
  0xce2c6b325c7389aa22bf232a1598f55147f4bc5c25e2e4d9670f1cf317e87f19eed39c4499eada2a1dd3e2fd2f177888aa722fdce1ad1f7e884c64b57a8bf78c,
  0x2f757b3c50a1e9f3856619e2b9e2a73dc67c5c8ba1eb315e73a1b2c8a897235157a9c29c82f9425996a484e145cfef54061e284b72d447e6a74ce52118a59c3d,
  0xcb510dae0ba4a9225c9ae4bbb52916efd404a196e1af35135a98b615af85f244d725d32f939d4f0f11a4ca7a7ba3a889da8f87333ca93142fcc71727ea626e23,
  0x75089daac7c4048b1fe968a88b2f4b7a28e71323d96f018fafc4fab27389954d6367c5e1369f1ecb73f8f90beb1bd4258f93d66a3e56f3105b9db3d4dc259e25,
  0x3c9bb9c849fa9ca531927311579154e4679aab91ee9c9d27cabc8cbd56a6bc5c1d4b72f62e22a90b85595151d738cf2f5193dc73a656a1cecf1ce991c23de32b,
  0x713f4b730532a126e738f63b4f94f89f33ce73153227cd75ead47b8fd1dc12ceeb92971d738b9163514cf848399ac8b5c8fd66cdc27c5fa5a9a9cc6542384d53,
  0x2dcb489aaf49933d218e9453b490c75721169b344c598b9c2bcb9121769f3374a44fdda94c659e39d6e404
         ]) (by decide +kernel))
        )
        (chk 8 5 3 3 4 17 (p512 [
  0x2235051cd4570919334c5233371378cbb48796af54a62a0f2ad4249ba1ea115ac922a64ad5f23e47c9daa130c54e9ab5a5252d0ec92028ea1e7c90f64ad662ff,
  0x664999f2d7c8aeb3d3d1c24fbe62e29acf16370a4f698288284ac24917ca4e933859245c8aa5c4bbc527405861eb1d415d30f2122bcb547586878ed648e93de5,
  0x93b3d924c5594b5273be8ef71928a909324cd7bbe47090130eef3dca33250e2eea6966b1bdd156199f1f063304bb0f52ec74b34059e5753d4245999e499eb151,
  0x2fdc34756c9f324934742cf065d91d406963b46311cbf514c31425aacc7acc451b3e4e8ac5c2d69ad160a19e82accefb1905142beb043ca528bcc4
        ]) (by decide +kernel))
       )
      )
      (br 149
       (br 113
        (br 91
         (chk 7 4 2 2 5 13 (p512 [
  0xb31e232d04e93892c5e5a7eaaa21261be52d3a63e45deebf1fa45e525fe3a49cbd29a4fe52ff2623ec75ee88841bdceb5f855ad6f75395b0afb090a8329e4319,
  0x4e44ea133d1fe272ff35d7d1f3dca38bd2adee75830efe2b4d53cbe4f524e7a8bef73a62e1d35f2f45fe7a74c5dfe27a98bfce
         ]) (by decide +kernel))
         (br 136
          (chk 7 3 1 1 4 13 (p512 [
  0x925c96a7a9caac78a72495569d8bb24b19616491929cc9558a9464af4b8759e2639f34718b3d12a9e9f28095978ce62e9f039afc977e8b33e4f154d563c62f1f,
  0xb62e9703ad06f1464fd61895335febd0af7f851d9aff8c97ed519a7496d4c4cd96a4226af10ff30e8e9e9f266cb466ab29ece62eab25a9399a49d2d4c6c29c8f,
  0x45c578cd3a70f1912d8b9522f95ebf25a4
          ]) (by decide +kernel))
          (br 142
           (chk 7 3 2 2 5 12 (p512 [
  0x7afbc43acc91e27aaae3e4f93d485ff551d674891668939ee9d29d7a24e9f97f29e8abd0af7f9869d2d47fb35561d2c31eebd4f8ff2fdaa0a72ad8298bdd9319,
  0x13d1827cc5ca6c9c27cab7c98654d63938a2c5ceba194754c938bd7b9d69ed44544bd7b9d6a2cd6d228f1
           ]) (by decide +kernel))
           (br 127
            (chk 9 5 3 3 4 15 (p512 [
  0x9648eb1933d4648c842d4e1f21119458c92d4d5398f94198d7a2f4c9095a6e1d4f17a649ee2f4ee834f9352f52966cc90d7484cdc2c646686d624f99ed0d56a7,
  0x49393ad099a91925c61d7c9f8f77c8c39a9d41069523d6abd0f93066aab96abc4a99a174cd8c8afa5457d2b613464f495af943aad4c98a3290927426cb472cb2,
  0xb0a864cd1caf90620eb6bd0f94a9ee66cd64e2a46199a64a2f0f192948da46c6450ca918335a391a7c8712562f2d4baaca39650574d17648b057a3f4ab3dcbd9,
  0x3e62e4b5ee27cd725a6b992f7336d23e55b13ee9334a698296bdefe57d0f12a56a6ad73de7a4b444a5a7cc5c9e9519693e8cb5d1a28ac906f6491a7cd3445ca9,
  0x576bd1928cb36118bb04665a630f20e2e14264b36c33b9ee1ddae9f12a7c92d43c6acf5211aa7c93aeb1ec879926aa6a8b912748eb4a92d90aa586972627c931,
  0x7c93ac321e37847a5592bb354418d71fd1623d2910696abf61648bb6aaa447ab44783f91e95335861868f0de6b9870f11f5564a64235520fe47aa43f91e37ab
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 17 (p512 [
  0x50f549cc996a1f3d8b8669eb171edee2724c67a669ef174f9553ac84a03171013e58657afc43ebeaa9eb3d1868f8eb8bb340cd4abd5314053d8ba7c7cbde6ad5,
  0xd6619ee8d09520d4d759431933d7c99a7ba7d7b1715325a54d545f993298fa1e25a8ca5d0f29d2755828a5a8cd1d43232a1a72949d6cd0a161956235015f99a9,
  0xf906e4d5866b8cd0deae65aac3ad2a64c6464a1e30ceb32cbb2ad2a749ee8d4f8eb10674b0c6b8b32464e389762fd3d61be4f7122618c3789d27b99aab25a789,
  0x9f32907aa3d1fb18955d917355589135c6b9ac25d6a4e9425d92a5fb0c40860cd52961aac489ae35d4d359bd1a3c44a9e29918630e6a549e27bb244f55264a86,
  0x53361e99078b256a5987f7c8b3102659d6b59a8f53e6524d5294b55297618f14044baa478d0cd1ac278b0c424815664e3c53da18f14b552f91013dd927ca6461,
  0xc549965d8bb37848c9c54b5ea6668f92fc5a92d7c9929d2ec808f14b5f2324bb9a90f94aa45fa6a949667485f9768f2cd0245a841d35120cf5275e223c953acf,
  0x35e6aa2da46597a109ae45cb43f67aa1935aac7d5f12a9ea8e2044a956a127a5fd44a98a94d59258d4754d7e35d563ec312e418d778a7
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 123
         (br 101
          (chk 8 3 2 2 4 17 (p512 [
  0x151a832cca98a28ec9c1bcd42555e5592759aa4b1a6a7fa6e6e3242bdf3532cc8b9fe2f93735968a695a8d59493ace3258c7c89abfe5a23632b1a0c8ba5e86cf,
  0xdcd71f264a3b379485995a54d7eacbb68e4dc7c84e66ef9466c6834b5fe32460c9cb33e43f4a97c92eaf3fe2eab093ad49d8e95341d5749d6b24e76d1ee61592,
  0x9892f2d8bb244757376ad22d345544a947df224e6bbb418d5e6bbe69655c5796a6f9689a9da50be54d32521474614d718254c745aabdf24b9bc3f9b832552ab8,
  0x11e53bfc8c927314fd4dd2d11e539cea62a47cabd0620c5a95f73a18af0dec125cb9a3a9892f190f9
          ]) (by decide +kernel))
          (chk 9 5 3 3 6 15 (p512 [
  0xca5276942b97391716ba7b0ab6b22b994f1d165429ea4c4f533e9f298c8739f34717e8c8ea56ca44fd472b53d2e46573a324c4b9407271d4d88499af939e5ab7,
  0x5a41cde5228a98a4ee707e66936426533707ea19eb2d9a8b95344793e8ea2eed1da8ea12bd25a47706a1cd4b09369aca632cf12593aa6a78a590b1d3b5290bd3,
  0x608b994af5571719a8493649ca9d58cda19431fc78a5aa1be4b0d362e2149b2e6274a949e8ee78e850a6c4dbc5da078d65475495393c748488542756f99b82a5,
  0x4b9939632a3354f63abd7391d26493a12286b566982f90af2e4957889726a669765a51e324647f1c56abd182ed4f8814a4c1182ed252e71fa4d44fc644fc9ce6,
  0xe84af4c1768304d793825304d73366a2d4a14f4cd4d85ecb687477c8c13b4ab46428a4a1d56a8c8ac92d355eb9d538ea7c60842a44ed314adaa65c95b125aca4,
  0xea047695ce71823c5da73cd4a89f25ec76a623a93afc971369aa321c47f26d5a54bb68e2fc9b9cf5326e8c93747519569cf4794aac3c57a24ebd57936988465a,
  0x3f3e49b8d3293b456a52d116ac50af51e4e17246522811252e6a290d1e3a7691d94835a4e750dc78ac6a8c741ce4e4663a919aaf44d97a17a4dc75279a87
          ]) (by decide +kernel))
         )
         (br 91
          (chk 9 5 3 3 5 21 (p512 [
  0xf9a5cb5fa4050974b0e2e4dca728e3d96629e6e96c05d618392b5c3f94b5982f4bb0d1630d3616a4f54b26d018f9d653be461c5c8fdae1e3b51f43d8339d56bf,
  0xf4ed405212966693d94c3c61c5c66a8e35e2f2d8facca58ad3b501598d503f2d8e617d2f4735c96a96939ae27497359fd1f2129ba528a8e19684f5664bd2d190,
  0x30ced3f99f0f10927ce1274793ad9a74c641799e52ceb30e6e3a632a11d2385ea1ac9920d09335f225d4519af53a509a58355424b8f288cf4e97ecb62e23a56c,
  0x9d3538791d445fe1ae419da798baac1e4cd7c8a6a633d25aad99e53b346aa62618fe27a539e5f2768a78490967ca61e8e8ac9d2a5e5ccf35c2ad279e9531eaf9,
  0xc8b14287b2f5333c52c31b3dfe9b758769e5213a4e72a6878629e62e7726d7622f4b43c80a2e1a33d7caee3e1fe8b0f987a327323ea5a1ebb53d0c74884a9690,
  0x4a84b50fd509114a56ae93345aa5e2e132e73a4b520249e4245dd2a1758a6a524dbfc4db361ec30e6459971fdd266874c647f3262e26e1e1cd0f4a47fa524fb9,
  0x428c9064592eb909fad4c12e484a85da475328891916a7d94ba45ca0256e962972953496ae67e1cd4b9b95b1728b1cc9fe5ebe3151d2e64f3d23a94b35fe3146,
  0x10a77f9a26bd2c8fa1e52c832bcd7262969ae792b6bf93dff211fe2bd271ddce4465a09b1e4aa96bfd015aba5775317274a028a9f22d4949aa8ebd498b9c4a5,
  0x52c64c85098ebfc2aeafc3d362d5ae3147fa02e709f90a843cad4ad84a54f0f286421fc4f61e5aa1561669dc7c9fe9b14e5ab5ce9398ff35c8334475a12969c3,
  0x13f3e50f1675fc76cfe9a
          ]) (by decide +kernel))
          (br 127
           (br 161
            (chk 8 5 3 3 5 16 (p512 [
  0xeaa7ab12a74b3e4e334e927a66dcd5fa389f638a590f52d2a6698d4ecb07f2f847678a5916b947874b1d36a394724ecf12a67cc4f90c6a58991cd2a66a9d96ab,
  0xd3e33c4091aa714e9f26ce95a873afea733d2e39d1915ccf18a2b99ec354ca757867a0e61a4f2da3bac1e49b569865c96a2be953a59e30c87b3c9f8b90f2628,
  0xc15093626d6ae907625a3f9ae960d55552d2f50646942953a516b90271cd6341cd64db148391e1164aaf48d06c2b917535380cdcea718d3643c5c9ce8324e83b,
  0x2a50f2d435a6c4655e2655213246abc
            ]) (by decide +kernel))
            (br 169
             (chk 9 4 2 2 5 16 (p512 [
  0x69718a7389539c798794d2f4f95a84a9013e4f2c96599a0c54849564b2ceb1456296a9c976e7057628cd5a862a4279325392738f26a9cb9d770f3983e9e506a7,
  0x193e4047315b3ac61ae6e256a54e913144ad27ca0d76e70f9cf963a58fd4b4cf56dd258d4b3159a33e1e05d4b90856a1e5ab3c9f1fc9b82b1fd1e83b0c5a9cdd,
  0x49d9eadb0c6a9f2eb578f9384968c908e8323d2a43d4b3c83248e8390c9c47a1e1c32d5a54b3cc5d761e4619dd470f275987074da841cceb0875b1fc4aa6c8b6,
  0x99f5f49c2ed9656bb4c5152e14a8cb2ec25aad2bca965b864266b245c952468b92b53e398b3d8c4fa0e3a51f4756d8616a54a8e4fab6c375867cb4732d4c920e,
  0xa4c642bba58c32a4ad1d69f0f9619d651d3d67abc51d866aa6c3e4cb4aa42749366baee5a1ae8baec35ea275d6c619769b33e1eb50ad25b472ec5acf59635cad,
  0x117419164788ba0d524faec33d066bb0c3ca6e758ee9b19a7499f19f67186cd3a67241d93908c324293d1c3e6c63c9179ca8
             ]) (by decide +kernel))
             (br 57
              (chk 8 3 2 2 5 19 (p512 [
  0x64dabc6587b1cebb27e7a3599aa708335e4239d0f748cb6686b996c3cd8d12b49b29c6394ecb80874996254e96bb0c87aee2e2cebb32c485873125cb1b065aab,
  0x7d36b51762ecde4f8b98debbb1ab41ac2ca2c159328f0ae64a32cb27a2ca42379354a5d215d96a10a1224d665b158632439cc98391ec3192635d88f32c73d8cf,
  0x42bb10f07ccd4bf2d4783e6088f1dcd74f89f5093a35ccb096a6e8f23a1e73ba432e0e3269b3d13ecdb184a9d2991e44e8eb2ecde8f1d69f41839e8e3fb0d2e2,
  0x12a9743cc53acb1a0e4d89ab14cb21e969cee921e969cf3d29a61c85
              ]) (by decide +kernel))
              (br 97
               (br 87
                (chk 7 4 2 2 5 14 (p512 [
  0xd90b2c4d5218c96a4f5212f65a35646a3c514979a9928ea228324329739195153d3252d7eb144696a8ca6a4a4957e8f9045a8cd65a12d9aa55824b5754e642f5,
  0x192e2f4568f13294a8450906770432ac8b4a9fa8d1063b85ed6c2b47942b5083464a12224cba4f94a95b66857c8b2d65d27a38e9335fa1d25acdd2d3267a254c,
  0x13566952830cd255564
                ]) (by decide +kernel))
                (br 80
                 (chk 8 4 2 2 4 15 (p512 [
  0xf9e8d566cd47c8f53a4b53169a2d4f93262e6a8f53149b91a7aba45da6e5acf45ab366a991ea156fd2d4eb74865aa4c92659a3358a116f5334b5314973064329,
  0x765e0d4f4052a32cc953d01909213258a26dd34d1f264845b54c94a99a74c5c7e9ce7a99696854d3539a5a026282ea3946e25710953d59e811da97748fd4250,
  0x1d632cfda59d4758cb7699321192cd12a64aacf918284ba45c956648ed32cc90f97a9
                 ]) (by decide +kernel))
                 (chk 9 4 2 2 5 20 (p512 [
  0xd1ae1f9ce5ca2d561565156a96ba475b14d729696a1e6abd5322223054b22d36e91368c8991fd52d71564a56a4a5ea8794b73ae44268ecbb1474a5a62bad2f21,
  0x194735d0f39cc94590f4645363296a1ea91ea3f8e95492a3aad5360d5b9ad42d6323ae1f4d47511196c94f8a940431cb9446969b182769769f1114e54da59768,
  0x4d08b3fabeaec5ca8a02cf87cf44592e4893e2656a46440cd52a448444fe9acdc7751c2d506eb41d9625a970eb4b9ea4fad58a222ab2649f13e4c956955eb344,
  0x9ea952a24fdd3375a8bd2a53f2021dcd649d2ab91365a952c522dce2a4628cb544c54ac44e928e888e762af45ab565a3145496a9398a956488091b750c248a03,
  0xe67a7eab968ed4d5171564dca50113e4cc9c41e8e20288ae66b2d1daa6a6a96d1488888e44a89834b4de9aafa533f5aba43d69aafa6a32e4e29b514fc314cb75,
  0x7097759fa9fd8d8b4b0c15e8ab20ceb4f825506bb548bd2a52e152bd4d49ace5277388bce475a4e36aa49ca329aa4e9f9b8a92ec88a6ae714562c6d5493e9712,
  0x51a0ee4d62eeb5a87569dce1dc96a2efd3b496a62a96b846ae455ad47f1ae93952c19354b757636587534ee7534d5808a91dc60a5a5aae441a35ea224eb17a9,
  0xf227ca9215d6b50ef0112d5c99258d5258ceb2c664d6ced5a97ba3b2c8897a9ab9c1771941992468e75ab145d4fd13e3bbad064b90f4dcabaa84bbae5a1fd113,
  0x4648b92d25b0f555ae4daac45ac631ccf8795683152c91da8ba5a1dd
                 ]) (by decide +kernel))
                )
               )
               (chk 8 5 3 3 4 21 (p512 [
  0xd65ae95d8cd3128e99b270eb7499a3acaf371dc83b1c3ae6ab5a3a26b8356ceb3c8ed74a7c2d507758ab5498e0bb286a32d2a4c79a875d9589156f988a559763,
  0xed4e33c3c99e7b579674fc7b2d4af18d3e4a5352232d1c2969274252d3ccf45599e39daa40507568b29ab4b7a88f49cc724473abd8a9520e9f8bd8c96a2f4b54,
  0xc92d4679d690cdc3db1d965d8eb73a6c3da5c31e627c8371c22fb1ce75daaca390793b3ec3883b9c8f0dd1d4d54d5d921384cf75abc8b86b334358f23358a5a9,
  0x7707f4aa7a9095a549da7c89d2a5929f0f256b9c3d9527690728f6b1c27b5db1c0bd96a3c3b4bd479115948f2759c969430731cc918ee75dcfc87a7e9b94d1fc,
  0xcf0eb67ad4a9314c91427487b1f27e97e967585ad4254d94f947454c44a5a1f359387f284c918ccf83aec
               ]) (by decide +kernel))
              )
             )
            )
           )
           (br 139
            (br 85
             (chk 9 5 3 3 6 21 (p512 [
  0xd4a8d539c4a98c8ea1291096d8e128e8e71f309474867317248c9d7e2548d1fa39e02b92f4d10c313bd55e54cf907ccb50f3998647a554b23e61ad2a5cf5aebb,
  0xc6598687d4c3d4fd61a36b627a4a97a4e8b6b3061ce6c6bd9ce3ed72ce1daa59ce64c9c5cb0d539e876c54cf3e423278b3c30c2f9ac551e8fae41068f938e6a,
  0x74d4c831fb431824dd9e7cbd596af17a5cd8fb691d5c8954f5861ea849fac30f531916949157697ab3a38688952f99a4facc4b5377c9ea45489748fd3a4f59eb,
  0xa62c3196ed18676a642854b59922d515246be4285aa4c8d59a91533d97274abd447509478fd3354d4a5422251f5f88e8ea8f20dea1f254b121d0dc9f0fd39a96,
  0x430cbf4b66a22b354aba47e9da9784ae42fa4e159a5d6c837c90f768cd6a866c9d962cc8f966a108d9aa528eba586186cf56c61cdc87a2ab51476aab32d9e846,
  0xa7e8fd3c51e3c4fd5f9013052d8f81fd1f272c6a2b34669fa8eba47e99a74a3a5ecf47389ad6d1f7e9e23a4f188a556625afd33d967688130d3d2244a8f25fbb,
  0x7f273a58665c74a1ab2a9a8e3a51f2fcc7a3e8cab69126a2f4d539b36c6605194064e25b5926afd4047cafc8e97ae90bf7ca0274a858630c39c7ccf65c247492,
  0x8abc5d2c31d22226aaa64fd8d455999615c6d0e6478b26897f110e24a97e4e5295172a81325f224e38a6eb332ccaaa449daa64bf4e980b34a39da8f99a1f2669,
  0x2553d12a9ed6d4732c2bb5b47d471117ca6a54d6439cf48b08a39a2acb4a880d15475f8fd2f5e216a
             ]) (by decide +kernel))
             (br 87
              (br 93
               (chk 6 3 2 1 4 11 (p512 [
  0x1194f422d7ea917e46a54a98e6990c9a98e62656668cb9284f22ccd66f142cf27a1e35350e969f0995fa7a2cd4317f274a82fdf359446a6e708c9fa50b152ac3
               ]) (by decide +kernel))
               (chk 9 5 3 3 5 20 (p512 [
  0x69f1d2258a5d0c318e1a9a86953a59623c9739c20dd2628fd4659673a558652c3c4789cf592c31183a54658cf2f4e7aca22e945883d1c23e37d4df274b2d7e8d,
  0xcb2a5f24cd6465b243c496619961aab330c977ecd54241c4ba3264b2cd74584b33d5b1fb3524ea9c45ce186f13d433f5e6339c2553d7399750b8473aa49ac65d,
  0x963a40c74b3c9d2419aca59d23b9ae5b30de232c7a9f27ecb461bc52e1fa78d1c78d6e323a4cf3d4f93547a98a789d2c35a89bacc3e68a8ca4ecb41c24e68acc,
  0x9fa2ce3e35ab6a933d2e1bccb324c31aebf15a6a9961d0ee319ac5998630d1d32eb288c1d1630c952d44ab84a97586b2cc3a4d6731bc67a5c64a2275a2dce991,
  0x77c9e2475d2c31ce78bac38952cf45af416d7e5a996648c93c450cdc386ba3f652224f93bafd866783a50231aa632ce6b3378bd0e65091f3f53756c96c332c61,
  0x18b675a0c59a3d2a54833c6f4a50647acc41b0d3a4641ad1e3bafc619d6e71bd223c50921237bf42fd86a94b8e71ac0d6b32253a7492ec3398a38d6c19bc4889,
  0xce5f8eb73a542fd8673b35021fabf64b54335023a875b9c3aa2c3ad06774a895192759e296a2d5220e74a7a834e8eb30c619963c45754e7c6b4bb3c035d8d4b6,
  0xa54d7831d25986b4184a9426b45d6dce20c8b20ebda3c84ca4fd1d266831d9c6e3260f1f2975b4bb0c4b9523e9225a88b3acea14254accc325a8c825d8ac31be,
  0x2fc284eb2d0f59aa23194a8bf106cf8dd0706e61c88a6b514f545358acc4507a3e0ca596a66a7b97296b196341c7741d6e6e2cd071163148f102a122c9118a74,
  0x17e7cbf480a7a0ae09e8e8fafd3d4e93d0ee2ba2c9154824a5274afc8311e3987e7550869
               ]) (by decide +kernel))
              )
              (br 75
               (chk 8 4 2 2 5 15 (p512 [
  0x775884bacf5212fd22a96a12809ce2a5facd1faa589ba97639693584ba5875b1355cd060f59aa32950f55c9d28f054ba49522ec6776183e52ac36596332e86cf,
  0xd3291ea548cd52e8afda39633ac32d3a758b384d2cc10c5408d27497e205612d4a9284eb2d1525a9cec914d7e8eb535ea60c663ec318a5499a54c8ca7c4fb2ce,
  0x4b1ad634faccaf8c62b266a04998f8fe1fd3e27d96eb0f13157e23cbf405d2066b323dd6334f93d45992ae908aa55ea8091d7492d515e252d8e8f0f511996759,
  0x1cc5b265aa2543f9cd8b378b9738
               ]) (by decide +kernel))
               (br 80
                (chk 8 5 3 3 5 14 (p512 [
  0xaacccb0d51753743c70b9d6673106a39961eb2738566eb1594d4ba648c935b0e7a32c658f53f4a91528161cd461996993add21ce75b84619fb35186993259a9f,
  0xd4c1035d2cf143d1e63aed32c31d62450938566153879ce731725a98a809f2c30bb358b62a72730e96b310637a0e7cb2c709da1ab2d3c4cb20e8eeb4a8709aa4,
  0x5ca2c8308f20e6a45a02e92ed0233d0720c8f1fa808bb7aa547a9fa738e794952e928aa3a0e47afd1a0db47214205cea3a527e83597efd4a66ab3085a893596a,
  0x1cc4aa0c8b73aec4a97e668e9176951d27567884b3cd53acfd39c9ea9633ce73ad163bb8532b313a62976649525984aa0e8f5f8f53f5d20cd2fd0a8f1cc12d7e,
  0x833ace667b2c54d1a3c90627a75a0d9e
                ]) (by decide +kernel))
                (br 93
                 (chk 8 5 3 3 6 14 (p512 [
  0x375883bad09192c530cf5093925ce879023c47741c3bb9d1a20eed23d6ab923264b2d2a31459aa6398cb2cd2a61c3c6b0eda5ad296ad4708fa50d7262b9e7a9f,
  0x5c78bd53216656be4f596ad44797e24e4791abf13247a54678e135d7e39e7a43a884a97e7cc9c59b5e5a2cd16a912a1724c9ae35cf546a5552c3048be56621eb,
  0xce6ba2c39d325e8f558d9e950791cebf4688d2cd1e67835c75d2e1e793c463a02939966bafd320c6cf0f15c9ae39a3433caa39a652aad19e2f4ad4a88f1cc31b,
  0x29696afd0f3c45f9e45f9d63999e8f1
                 ]) (by decide +kernel))
                 (br 79
                  (chk 8 3 2 2 4 17 (p512 [
  0xb3559ab3107759ae3d4305354656667bac7aab2a5a02c30f55996d2a3aca8bd5019e814344696b393952f939cf566841d8119d44c120e968f260af4ed39dd2b5,
  0x1ebd35c2d9d66bd2ce933d2a4d42e686aec9c1fabb5b33c732143c9d2917389512593a86bd26467cd4ed8784a87ef13f50f186399fa445e273a1ee98c93533d5,
  0x114f519468e93c4fd31478a1e8d5e992c30f216341bacc387874bd54b8cb04648bd32c9a9ea96b0c7598725748d51d30f39e7aa92ba5452530dd220e568a63e9,
  0x64d4b0b6a58eead35c658a8a4ea3b3d9b1cf6341bac7327a7488eba48151d
                  ]) (by decide +kernel))
                  (chk 9 4 3 2 6 19 (p512 [
  0xfe1e254b32fdce070afcba429a67ac3186d518a1455f9cefd4e50f61878b0dd63149ab0e5a991617cb24619925fb2c3c5665c996cf067ba483a54bf61a3516a9,
  0xe2cf464eb0265f283a8e8fafc953ad06c318667992cb4e8678c34a91e385315750f1d24abd4d74cacc598f593986cb968c590128a80bf5294b57e1fa1f8c89aa,
  0x4c99e3bba4cd598c347d7e3843a46b4c902b3166bf19e65b1c2351f39d2941b0c5f84c902b319ecb93899204eb232cba28d539cc732d199c87f6190ea23d4e11,
  0x88d7c859a54e9789963c4e93060223ac333cb343cad7aa3c9e8f27a9d21d67aa546b3a51e20e8f4a57e830ae3c4f5334f90cfa89ea9693a7c9ad1e7f4cad411d,
  0xe87acc45966cb56a64598b308f61996bf1662ccd65fcf473ba53a08f1fd073d58658d9e2f5da831870135c30ce733d665f8f565a7465992ad4a8c51c4e91d674,
  0x4aba60afc5f9d45fb5e5a1a335454f574911384eb3e5011c261afcd73c52a564ed1ea61b3cbf8782748b37a6a3186f3ac8ba3837a2c9135c77358f1254bf8f99,
  0x1939cf193b3d669d19a4a84c5195352a3f9bccf2457a7599649d92254eb46ab44067a16c5a68a768ee459ac76d1c7ea031f5f9351c223e83a1ababf7893d1c28,
  0xf13343f5ce26e749fc51527ada0ec1b9ed24d415071205066f30de21243f3a43ab9cf196878b0d5325a78b1e76d6e1e39ce9424ed47632bd27a668e933516659,
  0x98e6bc185e3ac6bad8f14648f4b63ee70e70fee94f57266b3c658c71d661a3465986cf1e2bd478751fa65afc359d275a346f458831f27eafc5fcf4c1a02a391e,
  0xc30fe2d982f93b47c9866a9da31c3c429d2638c76a97e87c64a99c2f10eb22c41
                  ]) (by decide +kernel))
                 )
                )
               )
              )
             )
            )
            (br 135
             (chk 9 5 2 2 5 20 (p512 [
  0xf25eb34bf9aab2768f93b612b32126b9cea7aed563accd3a4345d655d4c669da74acd9e0f93b48fd4caebf26a7e98a264a1848f94eb34bf99276ab25fcf58729,
  0xf939d01305aa952b275afe7a4c44f453acebe2cc9732d3761829d6661d7d3ef933ce72a67399eeb0ab33d6661bd59b352727c8f95d98e205593a521598f90345,
  0x2ed727395aed152aa942768599861aebba9be55654d5f315ce1cef15e95f39ced6494d156f90bd3c93ae74f8b340461cc453966e73b4545317cbd4b96783d6a2,
  0x67090ab924eb37896315161a876b1db5f14f537a87c9c35158c8b1675f4de0359678f557cd532cbb1374d8becf12733ebe5da7c57dd693931404d53f572e71d6,
  0xdb0cfe739533e45e956e75d9531c2e753a7d2a3b4a7a4e5998f61d4d7e27ca70e14c5f2cb0a8a0dce385e2b918696a86f52622c73729f06af893a6ec3598e110,
  0xabb43d5f2808de70ace35cc7454a196676a9ebe45435c49cd72baecb3aca96f9386a6ab1d618e5eaccb9ac8c72ad762145dae4ad3f85ebacb353b9c454eb6184,
  0xa6285da30ca949d9245502ab4a9372a33d5ad7f4d1c27689f26ceb2cea62cca8975a9aedce106f53ac599765099625cb5284e1428acacccbaabe4544a17c88d7,
  0x6bb0d933d0768edaf992cf54e7a564ed1d665bd4e1176469929b1312856a4e864a2c9d54b0c938a6418cb61a7c49d373d49b67861245da33d5340acc33d1faca,
  0x1d6cf39c6ba6ec31559c9c2a19398ad6426cc32ce5acd0ab4de5abf2a34b2c684aa25c4f25f87a9865fb0b51ac8
             ]) (by decide +kernel))
             (br 85
              (chk 6 5 2 2 5 11 (p512 [
  0xb013b45e93247be496a524d5113b50152d2a111809279fd44a120296be57e1c25ca0cad9e90190acc638fe1fe860feb91d25cab5061cc39a44b95f87354d4ebb,
  0x2fd2925d1525a8a93
              ]) (by decide +kernel))
              (br 143
               (chk 9 4 2 2 5 18 (p512 [
  0xb52990acd4ee71632c6bf326b1b3eaaa588a9cc4b20c9aa5aa2d8d4b1525694b618bf1fe4e4b5274a4895c94b53aec4aa42b993d516961869b4d4b996acdcf53,
  0xfc1e48ebe551418619d7734b6fe135a8a0cbb5c85ccd5433d0791d55188c845caaa90a332959879335192ec3c9cc39b06a3907474893acf95dd0c1e67a3ad2a3,
  0x4d6d61f28341c9ba3d0d761e25ea0e7cd652d0679c2aa96b555425ecd4ed446b2953222236d61a6a6a89b52ca8a65451354556ac34b6024d5114a8ed475355ea,
  0x8f6792d663cfc3a49554942638f76316aa397a7e929509013f58a16b4acd51d25b0751cfd5cb0c2d6b94d8eb41c793e5427314b33cbf4d8fe26a809dc7f3e586,
  0xa7e96a7c87ca5b01325328f0ea9498a8ea6a404e93156a4fccf41d729b19e94a0e769f2a118a4a9013b4f95a87697a95485723b4f94d5429761863a355d15a50,
  0xd50d92a3a5b6b46493b5e5cc4bcb68e32c7c8b3446e6f13272d83b3c25cbd41929153731cca39f34314358d292b49d41a645693abd5f89f93a4d5834a6c6a91d,
  0xbf4b4bb15e7499a27a88be5012e6b3a5b0711d275f8bf4b542045aaa2a94afca1cb52eeb0fd9e8f
               ]) (by decide +kernel))
               (br 131
                (br 103
                 (chk 7 3 2 1 5 16 (p512 [
  0xebb166444889db3793865b0d1a15ab3548c35cc835dad424eafd8c8aa4e9548596c909b599862d4d12cc93bc466a4ee988cb45db26b198617668be5e29699343,
  0x71094567a668f19087492a90b9cf14d878a84fe24275548f154d113a4f54764eb328e94a4249c4e622a3a552178b2ca3a22272569aa90d444e6f65c92159aa5c,
  0x1154e4f11d24aae4f51365e9522855f370e98aa123e5119cd8c5c9432
                 ]) (by decide +kernel))
                 (chk 9 5 3 3 5 21 (p512 [
  0x911175a3a8d5faec222f1474fda99291db470f99f8c5ad8c535abcc113e121bdcfe8e4a51d24296b2f6b3597b31563adaa4909964a98ab5618fd23abf32d76c9,
  0x1c14e92b14ad75c74aaa4274ca4555d6949f24852da392951d8651ed7437384697aa71fc9b50c3b88e73b0c8e8c550e8e61a7d6a3f42523fbac9b41863476869,
  0x5a186f9079a58c59e9da4844195135d154abb4f91f2afa3986f11453b53126cc3a3a853ecb2860e9a39f2c37894b5b4b8aaf595ac62cc43acc50c645a6d6661d,
  0x3360368b274c129b7339c3e68a2fe13513460da12afbdcdd874716a1455648515cf1bdd1d7e28a8a8953795f7b1da788955ad6c2ba8e57e0c28b7ba3afe6e51e,
  0x423c9da892168d5e515212ba2a164b31bc571fa8310c7e98a9726c598b262a2cc5a367e08b42def3ee702c8377b41a4a2a54376a22909d2f11427e952889d72d,
  0xf4992fdc254a2c629ec4ca6d661ceb9aaaa5d4c96d0c3d85eb9ca1335c23c58a4b686354ed4dca139d36b34f8a2ded3f1da951daa29f27edb412dd67c9faa9c9,
  0xcf29adb0c166f1889ce0f1889da50acc27c993989127d66e72fd4ead93761d4c1989b11a4c9cea64b68650cd5037aa4a71e4914dd0620ce64853d254bd4bbac2,
  0xdee6e4fe86e7171256c62a49e398b098f110e735d324ec744c93a41ca5661725aa74991f2709cea14791d4f95f063d4788d7315325ea9b110f52e4e9af8e92e5,
  0xc183ccf4c19e3212554eb322204729474f10e65aac76b9bb1e2d688e1dce23a58d1daccdcf1111789631cd7e1cd635adad2d2fe475593ad8b9fa5a2cf299c88e,
  0x11156c9fa5a9ce0c669295fd7c3ddcc732b276853d7d8394d0c39b2694a864a83717e0de692567eeb1c20ed9fafeeb8e95f50e526b
                 ]) (by decide +kernel))
                )
                (chk 8 5 3 3 5 14 (p512 [
  0xf1552a91a78a7ee1548bf25a60c04f916a789f2b31065daa5324852d3a4969e22557274ad5194f89a96a953b4cd12a7899af91473788ebf4e81acbf59be542c3,
  0x425a9ab534649ea42484bb384d5c88773991daeb9d669f0a59e3593b5ce3c6a64b4c1aa6e714b73a7df216973aaa9d30478e3473d868f43102708b52fcc17c87,
  0x8a2fc735e9aab305ac45329a85095a831fdf2bb0a12b57623ea653b3c0cd9e32c770ee6bad4e712135de2509ce73a9868973835cc65ca77cad4d5284485c2379,
  0x7b54c5aa3a399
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
       (br 113
        (br 143
         (chk 9 5 3 2 5 22 (p512 [
  0xba8e9f95eab969554b51722e88aae8a1def1485290877ccb478a5b254d9534154728e471f28a8a38494793a7e4155eab156a391d28f053887cd4d4792a6e86b7,
  0x3a7e8bf7c8f963b0c3c6731722e4b5f28391d78936c91668bc168f431f28b87ca0cef3d4bf9de7adf67a3e4789598ecf51119329aa85197af914266e2e94aec6,
  0x82aac82b2e2e17777474f71ee78a0b172ae619eeb0d4e6a45cf13bc7c9058bb2c2ba2e13af1424aad4d226692d41586ab105619e29b649533bd1d3f47aaa6306,
  0x4255ae32e3af1212ef4b90530430d09b1be478c450eab4dd4c6a893be505439774b8972accb21c6aa0a9c9777725a87a524750f24ebbacad753618f1464495e2,
  0xe1619fcb4f151d4554aae2e1f30527a9aa8f5549ca2a3a3e6aac345c6089ad65f282cb59623b0f22ac920b3f10521d257c9d27e8cb9acb43784b52a82be487bf,
  0xff514867aa394da2983110c930dae668f984a8a4fd3528d9b62d891aa85486da30cf93352a2bdde414f1888513be3a97558f10fa5e9ae61cb4969e2514fe3c5d,
  0x67051ea84a1e6b90543cc13e6da3545465af95350f305063e50f77905928ef41525aa9053bd932919b3550f5b43fa6a83a8a4e414f1929273d4af77c7482aaa2,
  0x9310f639688e9fb0f152c92bc41542578c19acb57611a4ab5c3d6b32d2155514f96aaaa8cfcb387ad44953bcc9969e33d25a25b3519af79f89ac3d254869a35d,
  0x355199ca9aa2aac4f5358e93943d3d3e5e2235351564dacc18a9aa1e2f670792ee2eef96d1c0cd565ddaf2acbf555861565fcb68f3f242aaa8e8790f5cd559a9,
  0x17325c3e52d
         ]) (by decide +kernel))
         (br 161
          (chk 9 5 2 2 5 18 (p512 [
  0x8bbcbd23a5f9eaf10acb0e4a9a9eb051862f5e265a0e82c6577170f95552d356a63c52da39730bd9b56dfe1fe49cf57895b8c92582aac8292755aee2e7b936b7,
  0xc8cb10145996878cb4053f9ccd4334e94e4f94fd5665c960a4fc9f966973a4f50f24eab262d5b3a58630deaab5ac5e87ad1d5155c75e24f49aa5430e6293bd44,
  0x30cc965877d1d01b5cd61e1294b982186f73049764b2c6a97a25e6a94a4f5b19619240a5cb3196adb066a9508f28e62689426092e4492a4c48d49d1d4a5eaab8,
  0xaaecb9c9454fc8aa7e9f41eb630461a3a8aaac6193e212d52f442b0d563549e97a61a149f458877fcc4c695980aa274c946a97a23a66aacb32198f391fe8aa02,
  0x28790f3ae8eab12532de27ca0283b0c11f0f7593f55bfe4f1d27aa398a658ef9496b156ef9a89aa52cb4fdee2b29aa4a7f9f2ab8a87f95a5a99a4aa4a77aacc3,
  0x3538ee4e54d305317f87a9de7fcc466ab29eacf3528e758c94da6b394b866b0c9f638bd3a46488f5148b53bfcef272479394c6da22dde5dd1c909d2c38385f99,
  0x9177aacc3aa94731c336aba9a8ef17c816e5b530873a69aa3c3c6b12db3887cf55528e9aa3a7eab7fc9cb5996398e94f91e1ded533b0511e74a7c78936659d29,
  0xa89c4e94d8891565ebacc3928eb5467a29e90bd4cd30d2519261a6e724e4a3967259a8cb1825ea9c15d86304829924fa5d572d1926a987317fc3ca38ab2fe5a0,
  0x25c43ada649eec30adb0d19af848992c32429f4bc14284a99494e989464fc8b061ca6db2d27b314b96db9bfc499fe82be427eda51d697a9861d6
          ]) (by decide +kernel))
          (br 159
           (chk 9 5 3 3 5 16 (p512 [
  0x8ec328e9e94268a7e5aeb2c26b25a2c65b5093d66b734a46ba035f25eb68e8a3474ad35c9f75a2c4a52724ef1adaa6176d69875b8288cb5cff26ac396aad1b17,
  0x528c9199c95b9a8d5a6292d6c92d4d863dcbf93bc4414f7ad8f95486ad6e3235cc349cc630d2e7fcb5563fcf9414f156d632c651519475e22c363828b7176d52,
  0x5f46529358d70cca3197c4a4e1be0a415e387192bf25a78d6d635d85fb229ee2c6ba4f5b58c195514b35b9a96e8ec1406d25d3e6acd52949eb7192a61f264c95,
  0x5cc354927f8c324c9f19381628d527e324bd6c5e9398299227cc935de353146598ff17b3b8bec3146d7418c328c6b9fe47d6cb6325392cd2e12d7ea945925575,
  0x4d54a45ebfc5652528e68986f17ca327fd6dd7271321dd7a11f6354d866b849c953517b2d4654628f3557d2d4646a88354a335b24b534f9253c457e8e56d6d6e,
  0xfaf8d72be96b0c28dd645a4c54be4aaa32ffb9d6c585e2a7a5a2bd5977896bfd7641c2acf1a9a8e51dde57e0ef91479485dd4cab2cb2964bfeb628e96afd1d55,
  0x6b3ad8aa895151d37210419bd5f61ca461dd67caf7258290516aa393e485317f9214c5469b64d4c1164dc860a152458f6c332652187293e44fa12a2c949cb02f,
  0xff23a7fdcc30e335f16d29ebf291511
           ]) (by decide +kernel))
           (br 147
            (br 100
             (chk 8 4 2 2 7 17 (p512 [
  0x951cc1272f7948b74a5550f7cdace33672ab0ff9cb2c53ece5faee5a31af756ccb13131bc47fd54bb06f2cb1b2da295b30c7ca3a43bc52d156ef43c61aee6b53,
  0x724dafc4441d474e6c660909335df2917645c7bd7cf1288c3c4aab352f2ada9e83a022c6a7a8eab32de27f88f1e260a227c9eeab0ffb0b2cd5af3552c6bb9c93,
  0xde212aba4b173fd1e494f24e54710951e2e6a9f28f1e71290aaaab28e51461cc5158bb2c29b677f9de7caec28d9645f5e2a4b7b99761aaa2b131759cef55898a,
  0x1df47115afa1ea3bfc8b9
             ]) (by decide +kernel))
             (chk 9 4 3 2 5 15 (p512 [
  0xaf472ed2959dd67b8dd55968bbaaa949776745dfe29b171d6ad85ea22ab7b95f451fa68ce41e5297596735c92afd572d0f188a53550d54454674aeca2bfea6b7,
  0x390bd78d1487cd6a71d6187b99a30d175dc8d5e93d9489c90254ca446af61f5b7faac9e911a88af345561e4f628ef7177171d7298c8d52cc45d42519bcc71562,
  0x9af673365a8cc5d7a0ff5b3ac9a982b1cb484a02789013e4eb17af1439735854d20d7e58d5b3fc5c7e93a58d616365a12a78d4eaa45ceb8cc447b9f2ad9d7291,
  0xa62bf0eb3bc23eaf17adc65aa22294a1f5b0a8ce4a2c45e26a95b494c6be5299691d87d4ca9ac68e9ee1ee31cb456dd659bc51988d1cb1ab60f9a2a451d788ad,
  0xe1d46b3a5432d09cbfd2a43c3d76c316a26a9292aa2d4d7e3bcf708757ea6379ee8bd9c5f9ee639693d3f50958c9ca8e9ac5cb1c74759ee5653d51d7660cb4a3,
  0xd5a8eb13d5f1d6b313a7b8eb599fcc7196b1afc8793aada1d52305071ff5b1ad5e3ac535d619b292beb6ff2023aea635ac7171e24b5d6f9508a3a2f5b1fe8395,
  0x84cd4f56307b2eeb7191d72d7f9532cccd2fc5691a23c8d5a8b35097f2d13d5dac7198bb5413af141c48d6dd63e475ab67b982992b6758eb8e8f77f8f72fdf29,
  0xeb78a3287d6d630de0de74a54cda9859ea6f15193d3e57635c5ca983b12d4d521a9aed6387a32ff1de56d2d75ac6139adc
             ]) (by decide +kernel))
            )
            (chk 9 5 3 2 5 20 (p512 [
  0xe9011938716af911db3a4b3978a0a3e47798a57d054f96b3aaf431546b72b47cbd46493137b347c9923e59631462af49f5d96eff2c6c30c1235930996d16a717,
  0xc9668d7334829931d4c546748ef3145cea268a6264ddd61ac8e95656e584f13bcac99a3acc935459629532d1d660ab70f25ab74a68ea6c9429a92e1466ad6628,
  0x88dfd6e549574c4ffa891177cf4586a2b6b0d772d27a9ca2a58d593d48a98225f228327ab3bbc6199284b2c9eab2cad6caddb65a0c177cf5673a61f29192548,
  0x347109af8833ad6e1824a9e48f77cf556263513bd5d2a36f32e87d1eb63fcf930c2caa464986ad9619ea3461952ab6596f444ff10f1faf557037cc559b3ac339,
  0xe659df3d18a3bccb9ca2a146809ef3955cf5455e33117a58c5127d7fa8ada5444badcc513da898a9513d6aa22a397aef0b74fcc466acf6d75898d45150ef5b66,
  0xb64b45182568d530dd65d861cd4ef2644ca34d52bf2955c2484ab256662a68d5948f53fdad5367a424e9337123364b0fad8a8a0c75bbcbb32c10671828f76296,
  0xc7aca34c69294c5ea1bd9a58cf79ab549a88f4a6c67bb0c7c87ca0ab1dd4c116e62e34f53365a2d30517a1febd46e6cc99a8c9c4847cb4f13dd861f3319e85bc,
  0xc994d6c788bd35496b3461d66620fc6192e53b390531a62cb54543e4a58c7335c77a6aeb3d4336c678a327aa639b26255cf5b6abef90bd3e4b6b5ec63e5ea3e4,
  0x405925449e99b1d1ea66c166a5a4eb1d6bb26a9ea9dff532422f4c91d67aa4cab96a7a2629c953217f818284a9cc5759fad521277a0aab09767712bbbfc5ddfe,
  0x354b5cd4d11753fece98cb422e0f2917a6ac94759663accd9ca7a18a77ce63a0c362eda9ebacfd182ef94878c7505
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 117
         (br 161
          (br 127
           (chk 9 3 2 2 5 20 (p512 [
  0xb55d1e4e5314b4c09a3152b6a3b9cb729c4a99a2f4e91cc955391e51880a9e0a8b232414e9679ce5b88e8b64794d4f3f9b87f25243cfe67a3c9f9824fa9e4eab,
  0x98cf2dd3630d1e1398ea628ad4e6e1acc327298d4ca9e8e0e41453e7c6b19e5b98643c3c579725694f07459471ad3e9705b4f9164c52d4551d4d821caa44d9c8,
  0x191015a97a335730f4fe6b2d0e71464198c29e9673c9f1e334e93448ca0b6b11a30d4282c1d1656ca70e9b2cdc668cd54509629d31d26e8e8a782a6b399fca4a,
  0x32c6599f8339cc38c8a5cc5093b5470edb2c666f3513730e6a83a720f30f2d51998a4f1508ab2c9b57c5cc3c47a1e4d9fea62e4cb27cc326e9ca0e98c5527a39,
  0xe5184c53c3ce793868996cd15aa309ec3ea30511ae98ece443cd530c6243d513064e80aa639d192973720f3943e3b31262414d59ca122a6cb39e4f4729666a72,
  0xb19544b8907041d2ed6a7296cba88cf29eaa304c3154a8a8d3f13a9fcf452ea2749f31da6887d46a6415192353f544b530482d4c8e971a5d368b270430e66196,
  0x5a9cf45809db712ca4768
           ]) (by decide +kernel))
           (br 154
            (chk 8 6 3 3 5 14 (p512 [
  0xa04c126e4ba5af92c3016189cb548d3b51d10f4553959b0c7a9e28eb3e8e584a34e45857e68be45f6c2b8c046685857e68be4cd9fa1e3c68b590f19fcf5cf1f,
  0xd4cd6793d335cf19182aca328ece4708c3989aa7cc542fe1230461dcdf2416029ccb40bd4b98f1e21c4663ae93353d9f8b988e55cfd8fc1829d0651cfed61d2b,
  0xaf96757314ef0a72ecc573a6f4b28e61afc9b8aa4e9deb8b34ac959a5878da6a6c19673368f2514e2ed863
            ]) (by decide +kernel))
            (br 163
             (chk 9 5 3 3 6 19 (p512 [
  0x985588e51acc7f09d7ee73bc768cb828bd3e65a29d1a5a82f73a7c0f13facdf24fa02c34e877a7c77aacbf0bf59adc2af0f4f94d5597e2fca75be4c7cb0d8327,
  0x2ea206382816dfeee8facc94b2e5a2532d7782e49521ac2bbd4482cb46183998655a0dce2156eb33bd7e29c0dc5731aac558b329cb49f285586ca3e52998adc5,
  0x2fe3a53aad671f25a22c98a7c6aa12ab8e91d384a721c638fa0eef18a6594e1ea3d45e3e82acc33f85e73dfeee1014f96f054a6c28facc7891f87956a713e61b,
  0x4553e08359b9c872ce26d664fc165b071da426529c8e1968992f49e9f49092a2f546971464dafc27a4f59af9475214b8952536d495375f95ec317e1d4f5948cd,
  0x8a72e53105eca612caa6393909e2878b318c8d9e905334bd2cf1d486721094e5ce22cb32ed5f2918a598a3769831d618bd139344e92636d419314e5052a54f1d,
  0x43163a4764a214f927b1d0a78ec85665b420b67b696eabcb42ce0b2523b214db9c544f52ce4232b052a290afcb9929093d67a26e5390c92a6e72ed0992f4d594,
  0x855d2b233ea38d27aa9953b5a6d6e3055116e432ea60a6e7217e2cadca725c4c52555de28508d184e140a6d571d05fa14f93363ac31664f96e485253a53d8ec2,
  0x3544f8b7179964309fb6a4a9e96d2b325486a69b0b2dd52192a7a850bb27cb6a62b796be42d4cb4b9764d9314953e4
             ]) (by decide +kernel))
             (br 148
              (chk 8 4 3 2 6 15 (p512 [
  0xa5da0a21cd1ddd530edbb9770517ef96185dd4d6b23a2ae733f678833145fe0d8f17618c8f5997f593b4c79daf973c9c5393716582a9cf533e3a2ce723a576b7,
  0xcdc79dab59cb9c418a33a66e3e52e1dd0e2429fa73374b49fc66ee4858324a9c9216296b8f2425f972ed27e909252861359738cb23a5d9a3b5bd59f1f3bc9ba5,
  0x63add643b60a8ece49faec5d5da9e8d5ac85f6a2768c5346b31d9f8314d1acc76425b4b912ca89438327f092df215d98f096bbd8e5a1766197726d5ec5554414,
  0x11d122b8a3aed2aacb9
              ]) (by decide +kernel))
              (br 130
               (chk 9 5 3 2 4 17 (p512 [
  0x39c90f9695b176475212ed0b5961853d4d5f39c2ed0aa99ce4b1ce814fc1c54c5daa687afe4e598a9cdcbf17a7ac9e4243cacac6a6ace4a13e51d4d6b30d96ed,
  0x22e74f8bb2a5454dd5b43c749762dd5b2eed6c318f65b065dd614f5d2cf0475669faded667aacb28ab33ce940d4e9b27062d463aaa8acc75559ba7a46521242b,
  0x7f2ec40840a3c7f9ba1ecf1765557e2fccf47b9c5fa0259aaea61d2879563d4892aefb5309d61561a98a986e40acc28ea64091e5399fa944865b3e7b592dc2f5,
  0xdce6790c2eeee4dcbf21dce56cbf5b94e156a767cfc0bd662dc8f176c57399e659e4c68bd55dce1ce20acd3f1ce77a58b7083a2d56c22fc5fb9cc34299e9dac8,
  0xcf42fca8ad655efab4a06da17a43a04b7afcb45fb2e30c5fadcfe2fcc32dd76166a933b45538bb29d566784848e9056639c7397a5baccef4b17ed1a9611eb32f,
  0x169079a8e3c39d5380ab617f534da975915973adc8e8775ba4b3706594e4d99759cb9d5c8632c4745c76a209f33ea31d60ce45b
               ]) (by decide +kernel))
               (chk 9 4 2 2 5 17 (p512 [
  0x57404914c8b5265255e99f594e93f76b9c27e4fddeb27693f27e4f9e44fa77028c8ed678b3618f914f515dd01a9aac59b1e7390118d406cb535397667ade4f1d,
  0x963c4b5acb3c2b4b351a42788b57c86b23c594f8a92fe92a02a327c860a9215323c4cd48a0c80a8c9f9f9575f4a88392460278d642d60278dacf22322f5036b1,
  0x28e3eab769373a5210fe77936538ef26c5f9367330e636b18ae7182a8ce4539df3d19e306720efb8c854b4e49b9eacb5f5b83b91e43cb54f97e2fcbba9b0d771,
  0xeb5314cd9ca04484f2aa93d46d64b5ab337139c19764c539b696b9bb0c61d4e0e1ea9bc84bf186566629e8a330e7307078afdce4fd9e39ccf51c7c539ce39c79,
  0x351ac9399e8970c53543c67281b5b1e2ad8f272990f1b5902bdac97d64525151424f9accf4cdbbb9c4e95a5151a54873a0cab1e4a925b3e3e595454f48d2a214,
  0xb1e4e76696543d155fc9c4dc8726ecf8f93754cf119ea9c3d7f21e56d5327d0f599eab793d34619ce5467230e6e424619cea8ce537408e719acf2627ab0ca5a4,
  0x84dad7d2dc5f93757d6e9b14e779466196e4fcb31e47890f7727361ac93743ca
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
          (br 143
           (br 97
            (chk 9 4 2 2 5 17 (p512 [
  0x3a8eb332c5f996236a2b690f45d8b0940696314b3ad84195e3599ab328eb1afc5fa84aa8bf17ea170895628e946c248e94d9ac066e2d69cd6d3d22f094d63291,
  0xe79497ac51f327adcfcb9a5a12d1dd9cb380859ad72d7a8774966e3d67e45d378c9672cc65be45ad6196bd44098319adcd44a5352361e4d4949c29ab9e7e4949,
  0xc222f1939d6620d1d5f8a3ca51d628c1385455566e284ab0eb4722e2fea28ca6e3b88ed46127ca4e831d25c9aca394784acc8e97262966e7a58a94647cdad470,
  0x749272a2bf1663ba2f095e91d4e501739671dd172a2659ea80ce44a6a28cba4454a91c28cc250159daec63e459d1c2ce8e949293ba0d17406b7371174a51d8c9,
  0xe5a464e70eca3cb6ce60d173b85154796aec8ca5a80d9c73acc1e22e97404f918ae73f8772cd2925af907f7cd1e4f5b28e8e894a8f6b45ca3db5af32884c5d6b,
  0xcb09f27a8c1a2a2e51d271068b97644517d1a544a612b911784b2e7a1125f9ea659293e5074722e7caec59c065a21caf13d32df27ad4480b15199cd2c1c25dd1,
  0x12d10f4b477670b0ca53d5f9294b57366acc41d7694c5
            ]) (by decide +kernel))
            (br 115
             (chk 8 5 3 3 5 16 (p512 [
  0x64b50f28cc62f4d5598aaafc88a9ca3a02b91a2556025c9daa32b2b32b28b9db459f93f4b66e2ac628ab2f56643d64b5a8a8c9013e525acace23d56a3336b735,
  0x7351ce470951386532d1013c57b33673370c618dc2628e129cab2a4d5599473d14b3352d4a6da3353dbd9c33fb18b993c94ac24a946b30cf29d0659cfeb74714,
  0x661aab5ce52524e9ca0345888c521eb317a5ca0e5592568a8e535b0474b22bafc971d8a68391d2a52713f26538a9c18b9b065e9bc55a5ca75996d059db58363d,
  0xa893d2731d45c8bd65523e4a99489bc752993937495394f45e95628c7e316bb1728a559ab111c27ca2276ca5674b1375ceb22b276ab46aae546146ad2ec3783d,
  0x953555515a5fd6480b14b6a5a8c983aaa8c4757e4a8bd9eacc96d144f5598e8cd9ccdc8889ec75171aa46ad64dd8d93
             ]) (by decide +kernel))
             (chk 9 4 2 2 5 18 (p512 [
  0x73076763c1a2f19a9525166ea3c5cb5a5a4daab3f518a38978b896254ee4fd173a4bda1c971dee683232559e2769392ce66cdcb3a2f2d22eab7c8bb6aa8eb6cf,
  0xa39eacd571710e16af143d2e0979ba5a4dcf25d9574760d57b392d43cabc79372b84acd4e18b9355ec9ca8b175ac573b91d137809ea2528d35573359f85721c9,
  0x749675e8a3c25722f4c12b6b683078ab57a5c8ef3b51e6b93f354569ae9baf4c111a8eba4769aab941d8c4dcd577a328e8f9668cd3b4f92f52a3e4953348eae3,
  0x296ed3c458cb3969e2e14c8ef2a460ddea8cb5370b59f5462556628d76f123a4895e39a5c3c4b518abb35ec63456b1f2a5bc4b5518e6875e94735c6ba7e47d6c,
  0xd2e314cd5093f4dc5a8b5cb52f4b318c55ccb518aa318abb4385d8c650a553d0ef62a8c519cd1a4545c9834b56443aed7332c731428cacdc218266ad43a95aa1,
  0xb1d2971125b3f1da9fa225eeb6a585749cd78edcc60ced385356aa222234b27a6bafccd8eacc35583599cc235da252ef6a9113563aa30b95a8f24a99a1d4911c,
  0x577698cd53bc3bdc2239d
             ]) (by decide +kernel))
            )
           )
           (br 155
            (br 127
             (chk 9 5 3 3 5 17 (p512 [
  0x6baa8a7273142879ce5ba4e4221f3d52d054865a32d4d16f5711d464eead9ce23acb2dd15a6a4c9f8932ae9683b98a75cc968b78e87541d054051d90d4d469b,
  0x32709070505723ea6b394754e2e45a35964649cca494aaaa2cfd3505325d098e8ad90a4f5327ea99264a5cf4b121476a635add4ea310f273058e905273471093,
  0x9c1d8d65e849b0ccf478bd2ad0620ebd35450b355a1866b41c83107475c8931dc8f1264d5194a8d55492d5ed8c47d4d8a264e13e44999e0f95ab519e830cf3a9,
  0x41d6b9f8ee119bbce5072729aa0e7720e9acfd261052c95b214d515143312aa688f2839092a63a4e4a932e42774fc9c9050ecb52864e8aa62414a139e4273a9a,
  0xd6a253634150f28427483ca5869323ce1548b19daa5aa67721e7f568829d422e8eaa922296adc6672c318615a419dc37a2d9e2ba34245869957b2c4d4b92bd16,
  0x4845a84eeb9618e713f30c8b45c431feb667a0c60a4d561554053961d6c6098639c5741d8a9357a3c9a83bb0c634789e92b671075b0ee3188e9dc5730d3a50a4,
  0xb9862e7171dd3f56e9a2e4ad464d112ac39cabc748574b8a12a4c54986315a419a27488d4fee69318ac31c3531867757c1c35868ad52656c49ba4cf10f39d2a7,
  0x774fc2356a61ae6cf13217b1730cfe56d7f27e3f55c8e56dceab172163359d2b961a2c5c96a1d282ab662c5c8b61a5c5152d27b151d3290779aabf73a
             ]) (by decide +kernel))
             (br 131
              (chk 9 6 4 3 4 16 (p512 [
  0xd5055e88354c8b60a4c52d0947567176a9294951d2cc51a2e2551748d648ea2ecd25b3d152e911d4b95143d7e39d17475475318b4f521334833a65276d6d8747,
  0x4294b848ea52a921290aa696a2a66c8aa4284d4d5b94a6429d5b17aa394a5a1468b52e3a8d16a23aa712959ab6af62a4dce18a8b2b6830a725d66ad91d5792d2,
  0x3589153acc5662ea9a0aa30a2a7b1d2b44760b3962a4e96e711d5e996519c228d1a25d5e384c654d1d1670523a568a329caf6294543d825eb852614e31a2ca2a,
  0xacb292b30945482d55223145ea437d56ced1a266972ada0c2da6f26eb276a46724f4cd568cd926b5d5d090ff552133d09cd657a316ae28c93334e153d163a197,
  0xebbcf445a2ebbba52613d1dd66474910ba4ed61dc51b2cb31469743ea62442a6b276ce5630a9459227482f6b276c16722a4271dec72945eb6c30cd416c6b58ac,
  0xe414ad56c9ea44bfb2cc17089115cad4748e95e8d5ea4c57d164fc8e88739ac993455170bf94ddc4097722f5fac9aede026599bc8f23b5912b175dc099664b91,
  0x5cc2bca325ad7630a3a5ac622d5f9709928cafb18afcb98d5b08d6595
              ]) (by decide +kernel))
              (br 147
               (chk 8 7 4 4 5 15 (p512 [
  0xfce555153378fe472dc60c745eca5d25452d3b43294b54d1f05658b31ad3f5f8e91f294ce55527243126cb977789f33f2722f4e949cb4598a2c14f950b04eec3,
  0xf95356c2ceae5edad7f2ae5ea3b2524a4ca3a4652556a453ae72024744e4bd2460a4063a89126b59ce415350b74dadcf482c6566139598bd02c1501628b323c3,
  0xb356c82d7ccf1ae5f89fd94b38ed4ca99672951adcaf8ee414b32fea6244ada595f2d47720a599255fd4c9a9354955b4b9696b54cd52ba9aa535b2fc678ee839,
  0xa986b91e3fa4c59a9e96ab16b1e46352ccd09d399792aea6d94a71d1ae8a898e454b7cca6a60c18e8bf3d5e56529c9f9af5b085455f26ad4ca6a7235ea75f598,
  0x57cb5dcd77027932734fc8f5391d2b5963f84794eb5518ad5ed4c518ed5cebe454d71ae778b3b34c147a4c478ae259fcaba2acf2fc499669f876a7
               ]) (by decide +kernel))
               (br 139
                (chk 9 7 4 4 6 18 (p512 [
  0x459792a3291828ef1aea33a4a99ae3053f599874b5b898a549299705768e935cef18a7399e76ada3bcc55ed8c315867392d5e9db4b1de46a32a59ae62a55e339,
  0x5a2b68335da2ab27a68ad4475a256bc57b4d1aa3349132cd7548d7254cb468b58cbcb48b37956d5302bd0bd2bd2ac1779531815658655ba44b6a2bd1662a6a3d,
  0x749814c6e75d516b623b4b3a4a11ea41495489d267c3cb4a3a98bc48ea0a9e99f3fa99470cb3163aa3ab691618e915b534f62a1cca5acccf11a953a4608794fd,
  0xf0f20d126b9a256cb47cd16b3251566596e1da935aeda28f7323a3e4f1c0a45666645596e59a454632dd208d3e5277311a6ac24b9848b54ed848f93b5e34b166,
  0x7630adb1ab7a3a2dac26ae978a52769f22a2ad2a34b3a52a52ca5d1d293a53526294bbd4654d2966854cf15999643d533bdcca3a260a1a51d30270bbcc33b41d,
  0x3a7b2da5862a5ac4ada43dc353028d270994a3ab7a5b4b096acea64a52da5adeb258c2133d4a5669333c17d6e7e615890ed4f5674b14667a0a2f56d454e74b56,
  0xfc752910f82ade94d8d151293a65a98ace8296957458d1d9aabae92bb674168e3039312d94d4d1d9e865cd42cccb28eb7a54e928e6a475479ec24b4bc45c55da,
  0x4149
                ]) (by decide +kernel))
                (chk 8 5 2 2 5 15 (p512 [
  0xf25a94ae76b0cf3b44f29ea6b986299e79335053ba6d26b72ee5f88b51ed651c23d9c2561223a7292ace9629a975cc4bafc8fa9892afd7324c4e54d59d2d6ec3,
  0x796154e56cf933ce631a2c948929e4cd4553911e8e13c636785aafd213145e16d4e9ba984f612608f93b5671d56c3bd093167b2924ac994db9d1c1e63a92a52c,
  0xa5eb66794e2b9cea63b492d8c40509a9ac697139a98bd2cd26a7a3aacb98d72fc1d9de1feb6678892123b56d4e7328e354f9534fe23b3d53acc3e5214a4793f8,
  0xa3897b588b5fd475ad260da7894eb92f42d4bd3355b26d4e9318ea6495470eebdd6c60d4ee6cf136b58cf14e6b8c12d4cd2ba4c498ef1fd2e53acc3bc829da49,
  0x2f4cd2124dac659916a71decb24a
                ]) (by decide +kernel))
               )
              )
             )
            )
            (br 159
             (br 139
              (chk 9 4 2 2 5 16 (p512 [
  0x125ab68bd3e529add2c5e8f17ca0d322b7052345b5253c519a591dafa4c631e2b35b866c15090d121927c085f5b2b6c5aec599052f905928b34a8b341a4d56d7,
  0x595b6b6afa7a56e8f2d12db091da5aa73946c1c106a993c9120abd1e2f94f80fd2c5b13e83315351f2f146526173419469f09e93e5daf4ed82a3293468adc14f,
  0x5db9cf118a829ea689e4afa84a59ce5f1ce2ec2b1c26f39e964152d39d47251867389f6ac5db05667a8bd56a54a58b32b54b344bd54a0d2658c51b9d6b54c5ad,
  0xa52af6a8b09c49556ca319aa5a0a78a3aa94c857eb72d535312c61472530d3141ab6a94f8a120aa31ce78a0a51ea6a5acc4fae4989468cab5c21a24f58a56887,
  0xda34b52509373cd48f82849e0ae7a9aec2fe2392ae1465ce50956a3c2451882a8caf548e71ce94abea94642e59b94a8eafd6d5361898a4aa9166ad186a118a96,
  0xf107e829eac182f3d5225692d4c4f5aca536309f2b59b1f5e226b615660b471ea6a83bda
              ]) (by decide +kernel))
              (chk 9 5 3 2 6 19 (p512 [
  0x71fe749067a9471bee61d26291e769ff3951ebe09307a8eafca52d7392149d191cf292232d5cb0c51929486be23893789394155f7384da8c6bc14f192d4eb707,
  0xc524a9e92a9094e68acc4aa6ea623a6925459aec29a22d1a5b9d2622276a0cc5a4cb195f20c6f49bfc14ec5498965ca5a3fc1f4945d8bbc59fe935af0624ee6e,
  0xa58768a9b064a578e2b3344de15c8f41a7c4a8708ee5ed2c5ad4c6616a50d2d2d569a2ff23ad3853b14d1464ed9489eca51d28e72314ad2cc9b96882892c1522,
  0xeaf9645e9768da58b3a9a8c9691d98a4aa9b0d3e1426292b5f0a678d4c78a0a3782ccde438bec515e59a6ca717660ad4a16a8f16184958b0570d1c599361ec6b,
  0x4ada98a332926294a65522ec61a2c77468b92b536837396320c53bfc47d4c4d92523a4148d4b6db63419660e71bd4592a62509e2b370d1c4665a98a4a39c709c,
  0x9cc4b098a98abe8cce45d95ac1cb40a65fa2e8e29d314952256d4c3b8bd2648d518f6234c55dd2c57d59c19ac176b36a92929d3228d1a9b1dab7a522bf312c2c,
  0x197e4b68e233293473951d2daf84a68e8eafd05a98252c58288d8ca8c2e55337b0c4665246505a5a0caf97a445aa356972d7f857d46a72e56d46423253519195,
  0x1d59566255251f30151d2928f551268289359dcea61069f03b87e0a3c56651adc30373afa8eab54eb6d72e656d7303f28c535ce964e5614c6b2add4d56ef1194,
  0xc446e6c2d54aba985f24c830bcb9aa6539f68f051016094e4045f351ce5babea38ea2fea38a6e75da3329057d42b727daa9abd6b6b32d217a76a7cab14cb7b99,
  0xd59ca235f2ad4b11ea32aa55d4c51d8320c7cb0c2ace7a38871bd8753b9afc2eea655986358913a45ea72f12ca1ddab29c61c46d62728faf8770ee9f30
              ]) (by decide +kernel))
             )
             (br 147
              (br 78
               (chk 9 5 3 3 5 19 (p512 [
  0x9c3d960ab599475b5382e53e49bb466aac4f6a2bd6b82f10532e8f531dca994f6735d7e4f4abb063e525b9d1c2f52955a8f5304fb851124cab3e5e25ad6ddf35,
  0xc29eb2c44547a9afd0761cc4329ceaba8a9697a4149155cb52f45e186aad2d5fa6883234a30ed4f98630d05598e133c6b25552f10654f5862b5dab50ad2d6c3b,
  0x991c288adc335f270aaca9aca6b94d45e1ebd59945494b29ea2ce1e446335b117a3d4c5388bbe553264e12331159982ab0b341cd75e8b3539feb54f8b53c5012,
  0x1eab0bbc60cc3599df7fa38ef30da30e12bef9599461f2b3619cf5b9eca4b9845e8ef11da5b97ab51de53aac88afea629cd717a5a94f535cc5cca75bafdf251c,
  0xf739fe5850761af6b73d0d1a397e8e96756e0a8c88cd2d5a3bda31f36730cff41c8b9f2665463ff0616f0f60555d195551d875b9ed345adae2c3532c2969eb5b,
  0xe838a396f050b7608f168be482a8eab14ecf0fab599683b0cac95db5aae38505a3b9c8294e839f2ff147594544e2489e29f8286b9070543cf17c99e709475550,
  0xb9ac268a7c8341eb7113fd7a2d34743c0bc75a3a1ebd17a66bbc49696a3afcafa2eb5a8ed77ccb45868e8b8e730c709ae5fd1cb7b98932dca7b3870c5dde385f,
  0x666bcbf2dd6741cef2aa808efa28419d2b3344efa3d6c5f91e4face05d9677d4e2252c1714655bbcaa95ab3708f11596ba8a5f995515d251de30528e1df47a98,
  0x3d4e98395353880d6d070a993f733d6b683d55670529651d4b61afc2d56651ca75f94b77aac809252034b5fafee714e2236b2b6b71916a2adae8397e28b513a5,
  0x12a00c44f93a4b39da83a8c3716a548b5
               ]) (by decide +kernel))
               (br 150
                (chk 9 5 3 3 5 19 (p512 [
  0x911a61946669a29f21ead659010bb5e89f405e22f4d517a6a9de2f32d6a254a352d29739575b1aa789c2559cf555985a97259aac82af5ae2bf6728ec339d7f35,
  0xb816e9959a0e77d6c77d4cd7518a9b5c5eab29ebbc77afd560d5abac29cacc3562e55bbcc98f961dfd0750ca4878b91aab55187097aad304b9558ac8a361ad4b,
  0x414ab7cacab308934482e368f53126a99674b5eb5ca2a226a8d57fc1c30d5f2de225144c986559ae779f282d1cc5acebba99cebf2a6618d71ea5fd1d395995b5,
  0x27abc89ebe5114fd2e8e0992554ba99c2bb07c95c87a5b04ada7a59e96bd55bbc608b344482a221be8f7312582d2c88d4d6e2221eea6f90bb5ac1556126732ac,
  0xa22284c12e4b333454dfead708b08b4788833336b82a8e8bd6c386eeb388ba3eb6a3d2d86cb0acdc545454a5cf43ca7abd8b991444e955474837d5df23a6235b,
  0x37883f8bc389f49382af419b395157a8a9d35301be7280c1432be56a3c4fe5c5010ef6b55582c314227cde02e6f3c6be1430551d4b17cf2aa9ceb72ac28c9fa9,
  0x2ae74a7cb8d2d45222aca2a355464156ae71320fe708bd3e7385db9d274721e17c7fa3926888a
                ]) (by decide +kernel))
                (br 96
                 (chk 9 5 3 3 6 17 (p512 [
  0x5a8aa69813ca42b3ad843d2d2177aac45cb79e973988b36185dacc41cefb9a34778b7829fe52e229f15fa29079c976c3adc64b987c9daad236a635653d4d6ebf,
  0xc26793e65c3d5a8d076a7cf954d2609fa2c15293b5962a69ca969ec1461ca60e355de0f9415074c482ce53ed520a8ba523b8f938b0c43daab759a8424caaaa6a,
  0xf107ad8a720e85a59df450b335cefa58a782cd42022ba5cc4a396e2548587a6a45c98b54ed2dcc3a5cf53eb51865b85bb5ccb1970f1ae77ad4838c3a5a0d3e1,
  0xf529d66605455ea7c35c5ea7d075994f4b41c144991e3fc52cee5b98a932cd4e21e93568cb2dcc31127a9ae5b98b05101619ea67a553211f5b0932cc599b6b7,
  0x44a97a9ca629fada0c404d711e39a65075988f1dc52d66a9b5ca5a7b074f8cb29c83ab6b31012a67aa4d4eb988bad35b59cd4489354cca4f21451a62e25586b3,
  0x4d454cd753a0e65a4c4a5aa28f3d7c96eb31f2708cba39da6194e33d1722e67be
                 ]) (by decide +kernel))
                 (chk 9 6 3 3 5 20 (p512 [
  0x850530e9a20cc33c6321e282d3463465ae5cd7f5faac558bba98acb0339159bba5220b5f52c5f350b582947450aca8ab55760a55d619acf45160b19adb9d6751,
  0x5e8ad315e28cd14a1ad94b5fadc5f8e64047f46473ad8c2d7efe2d7355854754cbf0918088f9ca5208f57c251cee705aad6cb8dfcaa83b0c3f8f25a887cf4954,
  0x129afd6d0f61ce60e1355e9c2a2c14f143c6a976262f14655a14d7c9ab3d8784f60abd6b997170cb2fee6bfd1cb9aa678841555af98a8c9e47cbc4afce5294c4,
  0x186afd9cb39ae1463990d6e15798a4aa37398658581187674a42eecf451e22b56173cc4a665d4d7e41531167a5a8aa9a62ff05d8eea9dcd3d4a54dada62c32a6,
  0xc878b083daac6f21ce7161e287adc3c4aa3caaca62d50565d4c4f9462e2c1acf3518b3d8b99b3e49e8b743cf18b95773af89328c559e2430f155cd531a9d6dae,
  0xa8a3bc55aed0f115b0f4c48bac33db99170e94f8fe7f972c3ad90cad977595113848bab23c66a98d6ee63c4b0d1c70cc529a99e59651c8b9d265ac373161b9d9,
  0x4ca3a988d0a982d4c15b17ad942314b92b6a651b842b8b5518e14a4a950b0c5a8cf1f48d256e6569a29905c95b4b418ad33cc34651a245429f26a51841a8c995,
  0xa5b959605015a947535e252dce5cc3553eef1deb32020ec772cee65f9decb9a887bbd0794d4c0ee4f954790eeaca530f19ea3c18f143c770f12ac959ca8a98a,
  0x11727c6b97eab183c6a0a5a93d8b88735d5f60cbf5592529d6e32dfe7398b94a8c5867a13f7362c31aae8eaf96e73a0eb33
                 ]) (by decide +kernel))
                )
               )
              )
              (br 139
               (br 162
                (chk 7 4 2 2 4 11 (p512 [
  0x9d5b4698b5310925dc2ad9695b8cb2c9a88723a92abc8b788519424ba7ae12b69eaf65a4c465e8e5d8bb56cb51d5b898a6a45bc45b9822557b2d558b1cd632ef,
  0xb6a72d06555ca5a8ebb2b65b3d0cd446c627e8f350b33c6a639cc33155196a3239cc32f4c53864a1ced13053d8ec1c4d672928a5cd53d8298355c7c9c34b0a3d,
  0x3345d8b7314c3a38bd5
                ]) (by decide +kernel))
                (br 154
                 (chk 8 5 2 2 5 13 (p512 [
  0x7c6529119b1ae694ce5aaef18617c2acc33f8de47cb9252db6722b5b65865bb4bd0f12e5da5ea128d17b1d6b8f158496d6d4b23ae114b4f556518ad5ab55df47,
  0x6a5bee67aa7ac316aedb38c364eb6252c396b2c56c9cb2cb9768349732ad3d82ddd1d5e8b92f52d424ab4fb5c21e9533443d06ad4f53e4f56d4948315b9b5e88,
  0xb9a9b090d1466ee9f2eea69eaad0c33a9ce345e23c4f596dc4408ea4c9263453d4653ebb23a2de8ca4ac3879779c9091
                 ]) (by decide +kernel))
                 (chk 9 5 3 3 5 17 (p512 [
  0x912a16ed73bdf23bd153157a15aa3262acbbdc32d788a59966ba0f6d58cccaa759314b1aba41eb3252c6aed9c225071ae65dec83b164ab0ce4314e196cf60b47,
  0x178c66f4265a139b3a7b2d25325a5bbc4b57a2a6a6af4d552cf229687af52a30dea76842a2aef54612b3559871593c9169f30c59c3d51062d8e6259d073be4b3,
  0xb318a879da5a94b838b7385673d27a87967a5ac3390e10aed6696f941e5a4a61f255083e5970f41c0c559b54c3838c5385972d4b9092c6498d518c889aa9e964,
  0x3adacccb9893192a530f06f52c88aed7a6a860d6c6b9974b468d75b98b2d5a877a530f2ce3e8cd52eae7486f3459630e0f2d0f91aae130cb7968accb50998ac2,
  0x8983052b7595eb5c5c4ef32d763e5af2996d2c5d926304e1469063bc4fa969330d9656d7325a3bd7a205516a84faa649a96ef5b9e566334255f283973254a416,
  0xab06720b36aab307105354aebbcb0acee25c43a56683b1aad2eeb35b1395c4d58385dc450977cf40c55d93ee130ee21f2b3b0e72cb19b5b89f182b77c854c8da,
  0x5e7b2d059d6ccb2a6ef8789ec1cc559c6b9aa629d36d18630e0a5798acb15931577b7af20f18ea0b53566a2564839df53b1c9477ca474a52b0876d4d2992a324,
  0xcb9cc949e8305deadcf61eb4a63290bd3a5ae584c56585e9f2ef32e2a9497f43c7099e56862dfd76cb0c15685baad76386e287bbc5b9f21757791a952e4c55eb,
  0x3b32c76ddc30596879df3d1512ccb1bc4c19ca9a84cc41e2ef0fe39d27071da5459d55b5c
                 ]) (by decide +kernel))
                )
               )
               (chk 9 5 3 3 5 15 (p512 [
  0xba4c76ace3268cada8e1df4757d4e56c779ae286aea6cf4a8aab394c56e27b05425ceb30779e94757d668ca4c51d67639484fd1c98a7abf21251d0e65d9d874b,
  0xc71d23aff988566a6c0c14b3967929971d09f2ac8ea4ab7829215351d769f254dfe3fe62c19c8b32fcd713e7789314e49d9d97a39cf259a865bfc32dfe768a75,
  0x4d8accf4a75bacc65ab2152ab3156670d8e5220b7520a84ca4b69c32d9285bacccb0e759ca4ff98d6c7f8ff768e78384f96e7387397b0735d6639cb359ccb2fe,
  0xa4b29779590efb4a43551a2bcce5670c594a3a77cf60f53182ac8ed9e85772eb332ce117657d6641996f99690732cc79a2839071de6149d4c83212bb8de739a2,
  0x97e24c631ceb7ace7b290b96566a41e5a24e5267c94538f9598870c6e13556b49841b8556ef12d13d4d6aac308edd52561d9d7e62d67475250bf29ece9ecd496,
  0x1672ce24cc3174bf1965fdcc9ad9e631d03b65a12839073167a59cbf98cb466
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
         )
         (br 127
          (chk 9 5 3 3 5 16 (p512 [
  0x588f29dee55c8b604f752cf23e5473764cc445d56212ab7499276882a1ef508d74b05010ab8294676d459e2d451cdc64c2484c3df24250f10f67ba69a1ae631d,
  0x674aaac55a32a5a8e6e33cab1ee4eb0ca8a2e87be49ca2a7bd4d6a28f274650f27af996834c649f384709daa58a329cee30d52296e14fc9d0f13d8bbe447b02a,
  0x4171a4d98f479689b31df22ac9530c70b3cfd1fb1519af99ac3c4fa72a39ee2e27ba737730e2e594f92ca7c9428ca561e3e4a118630d42f7119ad8e19aa534b1,
  0x2ca7a87529aad5a8b58b8ad45ca5f24e45aa8c6350923a2e3854ecd8a93954d673dc94a8a8ba5a8cb05153e593371924e5710e96099f471d29ea2b4d30e4e0e1,
  0xc535179eacf1513e68b055614e7bd948ca4c76b0ccd8ed73a5c9c8ca2e3a4953dc55a3522254f75695151d29969294167251c8b2b459e72a6aab2728f1945d9e,
  0xb9ca12465af5cd9e8acd4b3a7a5187b8beb3965772141a329b1a2e51ebd9e0cf456a64568e7358c709da45c6367a0c51dc27696ee61177a9c3054b43d60a6930,
  0x61ad4c52a2cf3e5152963b4a
          ]) (by decide +kernel))
          (chk 9 5 3 3 6 18 (p512 [
  0x8c843e4c9a38f53e4235f339828f590cf4afa2ea3b348b893a7ab2bd42acb9afa6d9ee9878b53c50f15645cc9849174590f4fbe43f926970bf3261e90cc5df1d,
  0xd44ec15017481960aa5d452919e70acdea3d47c94798b0c8ba628c94e649e261a4c30dea788f998aac51de2b8a3e3d4c35664e928c11f261d4673050ca4c6a27,
  0x7099a8fbe517090d9d2e3d62e93b0c30e2eb2b06a3aac3f94e609f230ce1458ee4d62e8d25a186971dd1749dea5389b74a7e0b0f1665188b30464c25f280a4e4,
  0x4d4e11c29f1224f5474e716f98b94b2fc98be4708bf1713ec4c9d9212e9ba54cd16647d3596a62f9159425274a99a60c9326a98a54cd7aa027cc5d2161874c94,
  0xf17618849c219a70b26739ba0b170bf4f5054de2ec37c89140451a4eab2ba82c5ea6345194159f1f0cf28e67a6eca33c4fb1613763499399aa132d19eabcc5f2,
  0xcdc44568e84951b8e1c61d2ca28fd3e62a1094c57f155170ea5986c9262a298e1f2c351697399bc5c768c921cab3b50517270a2a8d8b9051fa848c9a5a0282a6,
  0x828d8c8af30c4f9761eb51404c951d5e24d86c118655acc619da7499a7acd4536eea988f61ada66c94a88abd455976a02e1828a8b36bb9ccb4a63471d25fb228,
  0x949863de72424af30cada7a914a52e7cb26963844bdfcab26b390977b9fac918364a8e4a5fa709eac30ed385ea9c9fa9f26a30eb9bdca33a5063f5565cd2e5cd,
  0x5f9934755ca467a9aa98b30b34e50664aa6cf94877bb505a3bdc20345608adc2662949454c6727c8c19284b9f3711f23e6023e4ed9c9275dad44f93584a4a
          ]) (by decide +kernel))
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
  (br 145
   (br 85
    (br 155
     (br 144
      (chk 7 3 2 1 5 13 (p512 [
  0xc7f823253bdd955957d738dbac3b68a9f8b332cd72e45cad46a90a63a5622ef15da399e9f8d54151d538ed414f58d955474adb56c951dde1c264ddca8d4df743,
  0xa7d5ca79db11266c313f474c9abbfc2bf595150a63bec6a8d535ccb2fdea7486abd4bd384ed54ab2384a89c3593064697aa97dc6
      ]) (by decide +kernel))
      sub_0
     )
     (br 83
      sub_1
      sub_2
     )
    )
    (br 79
     (br 155
      sub_3
      sub_4
     )
     (br 74
      sub_5
      sub_6
     )
    )
   )
   (br 137
    (br 69
     (br 139
      sub_7
      sub_8
     )
     (br 75
      sub_9
      sub_10
     )
    )
    (br 133
     (br 75
      sub_11
      sub_12
     )
     (br 125
      sub_13
      sub_14
     )
    )
   )
  )

end OMA.W315R1H1R1H2R1H1R1H3R1H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 :=
  OMA.W315R1H1R1H2R1H1R1H3R1H1.closed_to_goal
    OMA.W315R1H1R1H2R1H1R1H3R1H1.init_r_bits
    OMA.W315R1H1R1H2R1H1R1H3R1H1.init_b_bits
    OMA.W315R1H1R1H2R1H1R1H3R1H1.main_closed
