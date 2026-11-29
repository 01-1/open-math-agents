import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H1_R2

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H1.R2.H2`

We prove the 84-pair transversal step for left gaps `3 < l` in the blue-endpoint case
of `W(3, 15) ≤ 218`. For each allowed pair `(l, r)`, any 3-AP-free red set `F ∪ X` with
`F = {108 - l, 108, 120, 120 + r}` and `X ⊆ {0..216} \ [108 - l, 120 + r]` hitting every
15-AP in `{0..217}` missed by `F` corresponds to a 2-coloring of `{0..217}` with `c 217 = false`,
`F` red, and `{108 - l..120 + r} \ F` blue.

Verification uses 512-bit-lane SIMD unit propagation (`step` / `advance`) with 3 stages
of bit-parallel `2`-AP auto-splitting (`splitLanes`) on collected subtrees, checked by
`decide +kernel`.
-/

namespace OMA.W315R1H2R1H1R2H2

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


private def rootR (l r : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft 1 (108 - l))
    (Nat.lor (Nat.shiftLeft 1 108)
      (Nat.lor (Nat.shiftLeft 1 120) (Nat.shiftLeft 1 (120 + r))))

private def rootB (l r : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft 1 217)
    (Nat.lor (Nat.shiftLeft (low (l - 1)) (109 - l))
      (Nat.lor (Nat.shiftLeft (low 11) 109)
        (Nat.shiftLeft (low (r - 1)) 121)))

private lemma bit_shl_one {p x : Nat} (hx : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp hx
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega

private lemma bit_shl_low {k s x : Nat} (hx : Bit (Nat.shiftLeft (low k) s) x) : s ≤ x ∧ x < s + k := by
  obtain ⟨hle, hb⟩ := bit_up.mp hx
  have hlt := bit_low.mp hb
  omega

private lemma closed_to_case (l r : Nat) (hl0 : 0 < l) (hr0 : 0 < r) (hl15 : l ≤ 15) (hr15 : r ≤ 15)
    (hclosed : ClosedState 218 (rootR l r, rootB l r)) :
    let F : Finset Nat := {108 - l, 108, 120, 120 + r}
    ∀ X : Finset Nat, (∀ x ∈ X, x < 217 ∧ (x < 108 - l ∨ 120 + r < x)) →
      (∀ a d : Nat, 0 < d → a + 14 * d ≤ 217 →
        (∀ t : Fin 15, a + t.val * d ∉ F) → ∃ t : Fin 15, a + t.val * d ∈ X) →
      ∃ x ∈ F ∪ X, ∃ y ∈ F ∪ X, ∃ z ∈ F ∪ X, x < y ∧ x + z = 2 * y := by
  intro F X hX hhit
  by_contra hno
  let c : Nat → Bool := fun x => decide (x ∈ F ∪ X)
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have h0 : a + 0 * d ∈ F ∪ X := by
        simpa [c] using hap ⟨0, by decide⟩ (by decide)
      have h1 : a + 1 * d ∈ F ∪ X := by
        simpa [c] using hap ⟨1, by decide⟩ (by decide)
      have h2 : a + 2 * d ∈ F ∪ X := by
        simpa [c] using hap ⟨2, by decide⟩ (by decide)
      simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1 h2
      exact hno ⟨a, h0, a + d, h1, a + 2 * d, h2, by omega, by omega⟩
    | false =>
      have hbd14 : a + 14 * d ≤ 217 := by
        change a + 14 * d < 218 at hbd
        omega
      have hmissF : ∀ t : Fin 15, a + t.val * d ∉ F := by
        intro t htF
        have hct : c (a + t.val * d) = false := hap t (by change t.val ≤ 14; omega)
        have hnot : a + t.val * d ∉ F ∪ X := by simpa [c] using hct
        exact hnot (Finset.mem_union_left X htF)
      obtain ⟨t, htX⟩ := hhit a d hd hbd14 hmissF
      have hct : c (a + t.val * d) = false := hap t (by change t.val ≤ 14; omega)
      have hnot : a + t.val * d ∉ F ∪ X := by simpa [c] using hct
      exact hnot (Finset.mem_union_right F htX)
  apply hclosed c hn
  · intro x hx hrx
    have hbit : Bit (rootR l r) x := by simpa [AtBit] using hrx
    dsimp only [rootR] at hbit
    have hxF : x ∈ F := by
      rcases bit_or.mp hbit with h1 | h2
      · rw [bit_shl_one h1]; simp [F]
      · rcases bit_or.mp h2 with h2 | h3
        · rw [bit_shl_one h2]; simp [F]
        · rcases bit_or.mp h3 with h3 | h4
          · rw [bit_shl_one h3]; simp [F]
          · rw [bit_shl_one h4]; simp [F]
    simpa [c] using Finset.mem_union_left X hxF
  · intro x hx hbx
    have hbit : Bit (rootB l r) x := by simpa [AtBit] using hbx
    dsimp only [rootB] at hbit
    have hnotFX : x ∉ F ∪ X := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hxF | hxX
      · simp only [F, Finset.mem_insert, Finset.mem_singleton] at hxF
        rcases bit_or.mp hbit with h217 | hrest
        · have := bit_shl_one h217; omega
        · rcases bit_or.mp hrest with hL | hrest
          · have := bit_shl_low hL; omega
          · rcases bit_or.mp hrest with hM | hR
            · have := bit_shl_low hM; omega
            · have := bit_shl_low hR; omega
      · obtain ⟨hxlt, hxout⟩ := hX x hxX
        rcases bit_or.mp hbit with h217 | hrest
        · have := bit_shl_one h217; omega
        · rcases bit_or.mp hrest with hL | hrest
          · have := bit_shl_low hL; omega
          · rcases bit_or.mp hrest with hM | hR
            · have := bit_shl_low hM; omega
            · have := bit_shl_low hR; omega
    simpa [c] using hnotFX

private lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk

private lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2

private lemma closed_4_1 : ClosedState 218 (rootR 4 1, rootB 4 1) :=
  (br 142
   (br 99
    (chk 9 4 3 2 6 16 0x01190fa992e6262a5192e657454d44ed3d919f2505519f8cf27e995341729733e83794f52395c145b91e23d3e415560355bb2c9f890aac8e832621b64a770555ba3d320354acea9f23572494918da8992b92aad4204dd175ba1e93a064a9aa4443c5d256ab40a8566cd0a59749fa965b25d2780901534930ba6690e7b22e4a53cb928c1ae1e8b8adc3d9a518add453b82c94a18bbc2d239f8ab15691d0e4f015992d28c82946b311948d668b4ec598b32b659a72a38cc2e6e27614aa45f494ad87fa692554c04b92b293c0c4fd5117359afa6f0b10142d199b9019f880cfd1727ea8c9e9a1ed2128c8b4c8a340d0592ace5628c87a5e11e7e44a9e6b1161fc50a355614f879ac7fa1f5b5b946137599565b9233f85ce49494f3fd2f43d3fae92f22c2f1527dac8ff1fe256b33f92b4ed173f1170fa88ab42d7111a112abb2db4b8ab6122ff146cb191261ad123e8f9599fe725d0fa3b93b5b84c46755916508fa773f82ac9322cde1f4fe43cfe169913fa88b31659faddf215b35adc6646735aa61f258984e54d8c89f9294d9591629b2b909ac49ea246c144891622cfe22d1a4cc4d4ea50b348d1325689994959135b84fa87232aa368a21c8f4dc4ba463feab2b07f4b8a1a17315593227f0148e8b133a8450b748ca449d1e59afa3281fd0e669544399487c4d6e404b31fcf92e93f1dd3d91a644f91613e6b2848f439d64a12230a4a5c90342cb99591a43d0b4592b235468f01426b0f8ca91a1d225190b2330f45880a6e9148448a1cfeb325aa288b244aa1ad6e1169fa5a6b1dd455451a0633f4b4809fe9ba2cb33f93722e3f8b2d65510fe4585f1dd576d2ecfe171307b22c9f484d64b48b89a9d4aad (by decide +kernel))
    (br 103
     (chk 9 4 4 3 5 16 0x04fd374644d63e4d8c353cbc47ca932a8c4fd2f46ca9a68e2174a12e5414f63e2064b87145ae6570507713d48c9c1fe999eadc4da5c4ca9cd6135489375ba641566a49a7ca73c87ea3422d1b4d9fa918289b1fa9119447cd546bd03f499328ea7926aa35ea744796e1754f59a5e06d1d6aa8f14e598d45384d917434de424388b21d66992069391b9b93726e8b599760229a23c9d90c9c93cdc8b1164c93aa711e4ca5e5642c4ba6c1665dbac144dcbe3e0bd419669989daba730b08b46e6e59c0442e6e4dd01059d448e83938834bcac478974d92759845acc2f65a9b5bc7d46a51271423ea2c9d09f29cd33d4390b51865cd65e07d8288d09f9f48789439c41f6ea5d1513ea960214b2722c40d725354a93a9c81a0a9388f52820e9a3891f057fa5c2374d9392ea39581cd0e33d6443a5e4cefe8b10e51a5f51087ac959becfc3fca3294fa27e87a1c82adc9fcdca313746cf4bb75216978a38c87b2f67b398fad410c479295097482be50e08f59c0c1528b5994f0f2a24aca781a1e4dcbc0e66dcc8a5adc9bae821c49ace862dd4f4b46c5ba6ea30526e8f927959362cc80cdc9b8da8d4a49c32d1f81a1e4da1c21d4a136b37ea8d3b25 (by decide +kernel))
     (br 91
      (br 143
       (chk 9 4 3 2 5 17 0x019448d764594713202267673e501a8a521375fe7e99a0829ea291a7e999ec14415f227eaac14da1fc6f03512415460ea894b893d54a2c0c9fc3d0528b13a08b191e55a5c44c8dfe4c4974de4a25c8908b519941d70a9ecd44fa8296a030528aa0a721166325488754c42e94634a2432a5c32a7a98a3572cd0ff4786b2e48f27ca74684151ecd2cd32264b32e52e4144086d46aeca2903828819b51a8b11a36a26750fd82a5d3633444c9a9ed1427e4fe145fd333daca8305488972648d2e49b14182a4546bd032cfcea7c8a08ff4ba627566a7a2ec8992322ecd203133aa5c22c4399532b3a28a890c66a2655194753e64aad067669362ea92d45414e512494ac88d56a4a9cd8c92d464625c2352e8f2b4890a08ca894b91e5690350a1c1a52e44a2cab9425e8971b51a348468d34144a6e7e0ca4dc95f2b508b4df0a22d321948b2e88b28a1ba455a1574dc0d0f25c8793645cdc308bb0113948c959a5fd372e440d3f1fc97bfa640fe23a66025d09de26baa8c960a2a3310924b8771ad2d5149145cfe262cc489dc26502468194abada1757449ac969124697a9b22d46a5 (by decide +kernel))
       (chk 9 4 3 2 5 17 0x0132ff3f44d8e645922cd2d47f94d4fc334b52b666ff49d1e6588f1fe9b22e6e9724e5e4971672269f2735893cfe8723020e7f1749ca692e46d073726e8b47856c9d365352353c9b46c8b53a9452a6a2f45d0a34ca9452ab64eb314d09dd9d9b3fa094a2a6a5acc296074d081b3452c155653e3624d96a5cfea21639fa1c4395350e7a3aab45067e2ab41448672834323d2e574aa95b414a566cd13fa183bd7450ec7518286766a961e4fcb30fea514eb51667c9e40fe43acd4aa3097156a5a182eaac49c6cb92b494aa2a559b362f251f22947925250c94a66b29dd32cd87cc411f4321e8b4b54a14e8b49e4624ea5598b33c94b29c53d4ab30435296aa5c9d461fe87ad67b1916d5453d368829b446a242d67ea15d850ad63605f9fab66227254454c858598c6d4a0a5988a550cfd2e08321d5b3128411e7e45a6e972249ba8211b3ba8a5211a999ec142ad224d93225c4b9d4b356c949da729e8bdaa75b3e46690e2ed5b4dcfe8621c9b50ad42eeabce53f3b8b39b95111959a2cab0aecc53fb1841cc5299087f22d666bcb846c8b7ca47391f33717290cc54e243394c53b121419373f13f46cfeb3ada961e0cd4496b5b2962af5ba7a8c2734f7c92128446af2509ae7e989674baee2f13 (by decide +kernel))
      )
      (chk 9 4 3 3 5 15 0x02a2fd82a6abb2742469981a4e4684953d3789ec0d2591a6576ad09d81a4e21d764fad491a6238af4a509ea350ead9313f430acd98cd66e8c8b59287f56c23556b926b194949b0ad234f24597a2cc91a348b4cc4d2e1234cc1422d0e0e3233e53eb5091c9532ad12e98af54e3343a8815a919468435688fc4ccd4eaac2356a4c8ad48a9c2e53d49c9ab0b256687556a7d962cca512f4666e93c94152509bc234df0589a6a166cd929250ff1352a5c5e94a08d89a42a5988a57ca9d870f06166b1f2cc599198fad4439353f59b254f837ab41550e4fad4bd53892ab2ad2d4bd8985dc949a93559a560b37ecd64a20c404a166acc92a5e5192f2b52a7c56e6a7c94d4689aacd4d3e5315e887a426b44d4aa761c5c4485d52819b1b95c5c296569fc9c2e4a5458ff37478a6c0408f26cf333c388f938939128f9fcac4cd3f95cdc4143fa94a19fc4d2e266975344d4cb3121e49cfe9094d82a26a55384fd6347a6a2b4878ccdc4fd1a2b532988558fa5ade4a14c52f1313e224b54e466a0a9f26d2e05cb34ad4389f2844fd5cad4b9ac4dc874f53e5692e9b9193598c7c9a84f53751533235360a988a2ace4d4798fc8d315e90521d4d5a8bd2653156a9d7623ca920a4393e10e9f45ae44148fb353ebb20a4ea9c1d4a2a650e10e87a2d3ead07f9f90e5352353ad596ff (by decide +kernel))
     )
    )
   )
   (br 82
    (br 146
     (chk 9 4 3 2 6 17 0x0414ca2da4e194f6b30de3da6c3b9464ae4e8ca3c7c9050f98bacdee3dc5198b285ef3b4ac4cd8a8ca2e0e0fe418d68d87f4db361e9f093bdcda11e7f21e9b66a5c9693a20c7b7b89d11b4eca6260697bd347bcb60aa710322f071370f1638f9178391f899334fd37879a430c9b20e1e9f6686156890c6ca192253c5c58d9a988cd4864e131336cab330dee23cad53c0c629270c53e7ba7e19b3f12d2da62f79d841a469f30cd64044f129669ee910a69f0dac329d1707a681a5564db366a44d3b08323d321bc8f1fd22cd2b67ba4f2d10a36d347ba4e2044493c2ea459a3dd1f49e5a9f8288f8cf1324e22ea1cc5ee4fd1b89ab41177bcc55b2d7cadc8ba6a0ca4b9ee06879f21265b25e87a2cf99b86b0409f32d9d83935a8c3e4a64ec9f8c837a458a3fa2c49e0a5ca4c548ad629ee0e12294a6a22d271fe0ac30a1a9f1781a0a081b1a0aa7d2c7f4ee0e3361e7b15af95987f12ac54142b55727539071516693b62a3254d344b552a7c1466cd413f059fa5b27958a8acd3b2a293cbc66945978cd61ca429d8a53c45cfd2756be626c705d4bc24e939789dbdc8b2ec1e9a0894794f2f4e88db0c838f795829cd26d8d9361a55196c9e0acf (by decide +kernel))
     (br 130
      (chk 9 4 2 2 5 18 0x1231332d1ee2ab216b54d1872d6792153462cb56e4858f3704ccbc93b3cab24e85ade422de474325a28a93d0e424b636a70cf8da46157554d4a1cb466d164eb30994a8a4d8d3703aa153e4188d47c2d865a887b0d276794e10b49276adc3c9988b1fe7e11b6d93c2d6e42c85b353b10bb6c9d45598ff035bfd52c708e0f75b07720ef68b46b0c27e99d65870b29a4fe97272b645a4e28c30a2d1a2b66b618b1b3461e7f2785ade421fc4fa4248616b714d25e0f4b39fd149bd6642c313f94cec11b619fc9e5b0704da5ca749e424cc999472149e0e14d5493f2a545469610ffbda14a34dc853520e94a9f0b09b7fa529ac6c5ea9a13e939f85e91b1b9ac9c8d885d864f2d678a74ec1576727f3bb6a5aa90b32aedaa6c9c4fc9f66a7630c9fa0659cecab908ab2c2a69572d93c2c315672363cac5e82147d30ae51651951969661ac8b46c9b12290af41475b9aa525c8a39d93726abd93c2c10a48d8e921dca4a466a93be4ae8bc8f9486c25cd74ba42a34a4a8aacac22177f4c9351f29993cb56f1f0474b8c32a285a4e459aca7156a12eac521ea2a4eb3638a1b3442a34c324f0b46d6e14e970ba45927bd8b7ddc46c1ca9c9c87a78a117b59c2ca93148d9f8770fa2aec26b29cc597b1c9f8b0974974693f85ade5b13 (by decide +kernel))
      (chk 9 4 3 3 6 16 0x0286b705b25d376191a5596f170459367f7b8915b855b1e7e97c4ca495b266339ef2b8b8132ab2b6da98b1c0ee8da1adc31d073de9eb38994944e3f29163256f78ba9b01129839fe9384592946d0c1fc872763917021e7e7f51d17072531313facc7d6f210b89a6321063add6024042363da9c9b8cbdc3f9eea30539371947dee4051f51adc29e327db1d1a4649f23c205eea74e94f21f3149c8d91f4661e9f087cc4ee4666e0e701939ef0b06b8c9190d6fb50cb6cdca725e4245d462869c90a5989753c65eec32aa27cb19214fc7e020ff43cd3210d2f78c88fa8698c84f785add7a22ec342cf910f638ada6eff2b69b9164ab1e42fb47c0a353eae48a7f5b8587ca6e4d879217fadd9b351065393342d278384d537010de4bc1c83a9dee13ba694d4ed278ca3f011314ee3293c1c8384ce0f4d989073dc954be4f0b6784ce0e8fa2c972033b1278093b49c6b838f949e3ea314e9dbdd6e12b23d2783a8ca6a0e8d91928e168bbdc5191785907aca4e16d94a570b26e4aa5f199db1c27efe9d891a769fbdc46912a38388dbde028fadd8a08d4cd464792e93c1c93a02f704aa92a6c9c26539b6947a4cd5f6166c548d2123527838a322c4f92aad2cc9392724e7f22e7efb0b3254ad3f93e4de9a9acae1680b1c1a4992251711641c8d274ec2969ddfd274f8b322c839fc2e0eb70a35255622e0e9ba364c5590898dd6e1680c7d9a0b31dc9b1f4990fa975ea52f722e4e58aa703f89122d59a788b25e7e6942d7a336521a48d404acc2e3eb7149a7a5e2b54f4bc97a735962b1e272d (by decide +kernel))
     )
    )
    (br 146
     (br 124
      (chk 7 4 2 2 4 16 0x026ea3056946b72763f031fa5a91b22e3de3655ab4214b52b63e9b5b91763c9c2ec4fe62c75696615a43aec5694248b1d5627f4557c7f47c43a844d8ab26d42c513f49cfe105563dd5f0ee8b906459273f49c49c6d2227e9394536ad15ab55b93b130cf59848c5d421b53d22e83a858a0813fbdcab1ee8bcc48bbf53ac3 (by decide +kernel))
      (chk 9 4 3 3 7 18 0x016ead15a5b93b1316ec30b387a0e0515396f0f8996a41d43091a7e1e18e9f83b149b0ba2169a41ca320f4d5aadd9a26cc52d4282914e84ec058ac3030d66a8a3e9f2de2e1877e8fe9f2d455b1c4faec2747f5992ec30cb2ad1b599124d92eb787b366a8116e31c2058ab72ad222d4a72da48b1c42841c9b1d522c52d682b789831a5449cd2a48679a52afd5c8b525648b1c0bab94483ba4e81509222056a42a7c5588a214a226cb50a30ee51a046548acc49cb540a5c1cc9729a5728ca22ea268220c8f0ba890ba792142db072ccba914fadd9a4d50f11222522b729a96c1c5997250aa2850459753e5189f0b74f9465d48942cd61c142464e087ace2741123055b98e14e6b1655b8bab314f87a373505d27c915992f056184dc4d2a186c728c43e6a7ea7c94c1c9b0931aeaa41c9747a3e57e8623d1f20c4288f43c6b176879bcdb3f1552a88f90f1ae34ba20c8b311552160a44d0647a5c40d068f90f4dc8e8248d0745c87a0e43e465b25c82a2687a0e8394844a4693c1517141448893fc3e6ab71271fccb24283226771c58e50423e82948b288b41989b441c8d6e31c8f1c52eab66833d810cfa0a444d61f317ea52c34e887a7a454bc54a865b8a741cb732cc72cc4b93f5b98e27e2fc3d668fa4683130c736a865b84c68ec725d2311b4fcda24e9f9b5232aade82cd0ea5d89f5b96629c40c15cdb0f2aadc22d6eb3a0a6d5a99 (by decide +kernel))
     )
     (br 130
      (br 137
       (chk 8 3 3 3 5 16 0x15110f0dea76185e90ab3314b6d0c1de9e4bd9d6e5458e0975998ab70d62ce162ccc555b1e7f2727e5394b49c5d54f55cfd8f2b04d9fa9729d764fd862aca73158f2f09729d7616737515275b85159aaeade7f1f0995d92b136bb132659870f49d2e0992357643e46132bb30e5ea5d452746d4e4fc2ee7e8d2b22cd3b215225cc3c12246d8d5187aaea289128a8d9fc7c26ee255aa225e7f270c3599479fc6d6e24f6314351292ac885cecfc4cacc0ff91a5e8755b158f3d0e27c92e12ecd5984a91a63db4b34c83891a429bc2352eff61825e1ea285464e87c1c9746eda8d0baa04914dcb3a4b356e0bb2dcb34cd8d1b9eca41fd76509522f566254c52f41328756cb35dc7d4e41c5498655d3c83a4662cbc6290b315664ed533f6382b6c7a7c1d1f1232cc978f846d2d4f2860f491326292e2ec8b2ca975e91f46cfd6f2d (by decide +kernel))
       (br 143
        (chk 9 4 3 3 5 17 0x005f51546bd0975ea6c2645ead6b22f4fd4b479a28fd137598b8a149f4da773d12f2d0bd4dd14ab48adc5b99ecb24e2522549b9b87ecd53d4387b089a8bf410e8da8a654f230a718aa8a7eba5ec1c2f66a09f339a491047349223ea651a2553d7e936975d8a914211a8b538959f4a74bad42668da2d4ebd6787bcf49702cc8e7a4ec4f92e33d17354a4266529dcf68a25d292464bcf5228d09146a7b415bbfc4f89aa4eb512a9f9e8b49a44f867a7cd2957e87f8fa7117422d52fd13646d4f3d0ba7e871174ff9ea7d1a1faa2aed560ff46a2c48d169f13eb312222c854692e9b5e82cd563792e20ea325c9b42d0abd02ed768212f6304baaec33f46c3f67e55a2e6a12e9b10a8b282ab9ea356eb914623c48eb30f1635165a97a669fa770708d28ec29721efd4f8fd21f374c87906a91224226029b9728b0fdad846c879f9dd16990bbad95b57ca2ab7412451240d45099ada8a42a7e4614981ab7414a42653fadcb5f29b11e3e48d4d84c8e27ed15164fa5c1984da456349df22672d22e0e28b2d91844a7d2ea35b8aba8248d729b10f25eb683a4650a7c41c8725d3e3e52325d2d0e24792e475ba659643c94838a3499245f226cb909c8b4b89b91adc7c92e968b199e4ecb55897091b090a091229f29728efeb70bfa456eab2c69d8b748c2dc6a2db0848a46b7bf90a9f0c2a44895bbf566cd (by decide +kernel))
        (chk 9 4 3 3 7 17 0x05eb3cb316e4ccb43365e56e769992f25e99a7e9b067d75ff3527eb79b8b733e865354e50cc71435eb3e4e07d5e8c766c9d67210cee049114e6bb393d3e8a7628accf6864d4b38a7a19973d4b64e17b351672250b3d0a750dfea7d3572090d94b75ea5b27598cb2cc9b50c93a9f2d66c8c4b59e5593f5b89fadc61a4ecf9b8a6cf52d24f375384dd87591672d67a96c9d3b59c6c5a93f5b8c2aa4c52d69a146b730d7a2f4b787833c47add434685b56fa15e85b56e8d61d145086711a9ba2c2ed3e61cfd52045977672867e2e6668d2f56eff12a468a1ad69a2dd0b30d7b2704690a975e837c2c0fb5f91a7e8d4f942286bb4c8b3123429129f28c23d33458bb22e7e23527a1a656ecd908ae85a91626f6d5daa413fb3db51ab790bfc10f48a8ab7142ff46b0c2850a10bbaad53e27ca35b8aac2d4312147a8615490a2eaab74cb365248462c8c3e94247a869903590adc91af42473b53d3e50acc4cb0aa482dd32cd132bd90b0c17a28567619fa472796c1c116b92660e7f8b3012785a45673f4bd56cd0a1315564fd5207d29ca146aa642ff10b49e421f646b96384b546bd2cd1b0f746d2d25d7a9b2d423593b6a9a9a923a294d0fa5ea9b414d44dcf64eb908f18e48e06a726c972557214293116a725d6a29c8d94e9b5ebfd9e2ab3f18e314a9266b32d25b351165667f290c25e93b2e863a84bdac84b9164ca349faf423556a1103baa7e50aa5ff211122254e14e8d67c6d872b (by decide +kernel))
       )
      )
      (br 150
       (chk 8 4 4 2 5 14 0x0264a3a5a5e7bab2bd17acd09196f13a097545d5245cc326d1908b0b238a456f1308d205190b34b92f53c4d86655e99a055b1cb746c4ccd08b2456e32af55b450c789863c4e8a2edf2063956ca38a6483a824789b42c9924d234faec2352963aad9a11e8593f0715a53c4c89a6c85883a16a310b48d469b93b3d7a950a326d3a4a89123ecf5e8256978ba368d2328b9ee28cf729ccabd6189513e0aac37d82aade3f0b66cd418efb2dc66c1efa1f693a1ccda6883adc83b0ccd20f130fb639765396e216b78f828d6e53b0e0e2dcab29e261f489a455b41468ab0f65b9664d14e9d18619b0b4490191a366a1664f8a329c9f7b851c6f51a3c8b27e0ec32328fa0e1bc83106a389889bdca34dadd7ac5 (by decide +kernel))
       (br 154
        (chk 9 4 3 2 6 18 0x0811361373729d015b98e2ccadbed869918e29c8361aa44f63e4bd174adfe11f9eadca14d82a52f171f71b61a3429c4d2acf243c85a1e8db3ca79fe988a899c8b80aecc7978b7a571b1570f9eae454833c876198f2f1e51a750cf26e4e25ccf4052b12f1761897a7acf27a98b0d729d10b46c566468da626792eff5d87f9a425cd29f33d729508fb3cb77e8cf858852dc1d59e95878808a33dd371f11f8088fa630b46c4ac3d36cf9388fcfc282739b94e9dc6c39c9c7d89d5989549d3649d4f0f0954063e8ca5c48447c8b42a8e0211f42a62a385855c84a5a431987add7209553c8c4794e4da5c11b1947c47dee5d97c2ee33659187bc642e53135c7d2eb71214688fd4c484d67ba6d6e2353a43d1b5943c9368d53b3dfe25c4f93649d3a5d94645d2f210b35862f2b0971eeb38bc042369f274a73dca2a8d9e4cd0f0854dbdd2e46cf759c6421e85a1642958286d8c3d0a698c834a3434c662f3161af425c8f1369084dbdd2eb712a46b3dfeb505ec056e0bd8f91998add364ac4de1e1eebd598f7190a78b82f62ef759c05860a7236b731d1a5e93b191ee0877ba369b4292228a94a345397d8e0e2fb29c9b0ba5f5dc8c5584e91a98a9d8611aa75d9ec897fb144c8756197a2433f5d8c32f5660f30f058d569987c852326e2ae921569990c5d8e4dd3d7f8fd10e113319b89dcfd2f0f11a90a928dbfc11b857ea623f63612eab8795b1fc3fa26160a34c9dcada1f41245f2b702557255a7c990ea4789f3fade1ecb01fa813fa7c4b96eab2f61e2b6244fe45946b78590b2ee2eb38f8c718e94c5d1f46e56cd (by decide +kernel))
        (chk 9 4 2 3 7 15 0x043d4e9f97608d5393650c3d3f5b8631f58f13136137135bc7c8993e0ff89aad8e26251a6cff2c68f88d879ff135b83e62698c3d872913961a763fc27d221a6cab791a62244c33ec5bbfc1a5ff31a687d2745d131558911fe87a27315b8284bf3161a8a8d94c64046df50acb8f8b70b787d040feb787a7f6518e2b56ec512e958980cb40df49caeaa1a34ad0ee995bc7c30deea189c99c8b6294931e4e2349bd9456b149bad56f1394824d6f1313216a8546d0481d34a6aca4cca64216e12759c4c59c6d0a4aaf6023dcb749c4bc7c5d966145435b84faecab18ab32de2e10a4cadc26d6ef70454dd6f3f18f2f89cc43dd3e2b692132bb30c5dadcb31872b8b8990ff19d8eab18aa19feb70aba7ace2609f2aceaad20e4faec98996216928984fa827556adc4296ab38fca495a3e0b78392a8d948b72468b4fc9f93644e4e47d6f414c87fa144d923a1aec8f8bb13e8b83932b75ec868acd02da859cd949ca0246e575509f9673fcb74fe8f3189d148b898a8b131139fc9d1722f236399e952722169dc4d1bba818e899f8abbfcb716e65cfe8e247639cc4e8a8da0830c61c5d4e163a2a6444b158e12a42a9c628a797a7ec79893f3154527f2704da24a16293fa2cc56f1314e59a723349109b53cc576678336624db1498d556f1f7c830d8a4ac5c6292f4fcf9aa833d2a66946b8d8e8b1f24e26495234975d83a9954549d1f3156f134ac48d9e93a5604ba6d2a51d64254ff33491acaee3e5642ae85aaa8acd5b8bb09162a8ab789cc48b9555159e4dcb35b89b47c61a9b1733d4614eff12e98b0c3ab3e5e1274b8915d8358d32349d6f658981a6aacf4ac657afd (by decide +kernel))
       )
      )
     )
    )
   )
  )

private lemma closed_4_2 : ClosedState 218 (rootR 4 2, rootB 4 2) :=
  (br 82
   (br 103
    (chk 9 4 2 3 5 17 0x01fc27e97c749d3fc0c9b033172c73f8830c73face1661845e06930ce4eb0d1a20693895acc819fc59c2dee45d3453cf7618b94994f4049f20d168d24a94a750b0707dcd65e2561fc8b9b91e80cbe164050f475254d9669924e9192148c8b618af2d45596b3913a30e5a4682b6c32f99c9ca5b013e92b071076191d4b4ab8092a8f091a772d80837c7d279cacc1bc8508949cfeb383a0e16027d865f20c958391f0b2463f83fce616b37b92716b4316b0747c41d1a85a0c4a50b45c93c74feb3818f725e7bb0d36a31163dc3aa2e462870539882a150648497c2d5612245936f747419cfe24f2d5550f0bb1d8286d12741a473943def0b599050809ac6559844916308d3014d92d4749b4dd070b25a202b311680a5a46a2e8385c1d4610b4bc852ea2c9288bcc52949494a4a6da68a1c1485a1ca32964fd47ae963494da8b8eacc59a9c0db2345c1c9290b2ac92a7297a2e3a4751a246b351c7e06b7 (by decide +kernel))
    (chk 9 4 2 2 5 15 0x00a303d51a347f26d0b3390143d2510f20d6620d360fb374f9055384fc2e0e850da878a91fe2e858419fd369908d9093692a2e9c8309ac7d2b65cabb0b4fa8dee129265ef0723c31cbe9589cca5154fa8d0f043d0a7f27dee8390f5352d9796713b63a5e8da7d47177db0c4bc854983fcd4a911e3bc2c478777ba6ca6bec4ac5d4d64212947d0c2366b2b8294e29dee4e48589c6c4ce4694811b6d9cca626265395064223ca912b42a9a8d82c1d86ff097a1e16474758294347d2f4dd1323e9b338730778e87322d1a13f9cc7537130ee19d370320e8e857c8cd6235414a491a6f1d8288b2bd0323a9ac6e4250d39139b6a344e4992968b23483358af25d431d89b0dfe2530b046a6dff1320a0fe83599214c52527246d1741a4b4d36828a824cc0441a270b13f179690120c4182fa7d0f20e0b0706b42a9c9c87fce6531346b0deeb7 (by decide +kernel))
   )
   (br 91
    (br 142
     (chk 8 4 2 2 4 14 0x0555022ebfc818a342cd2cf14e9b84da86260da89a64fe0d6a744d521ed1626d2e0fe4f9748b0b22eece459ac4f67e85a3c175392651246e461326b9fd0c4c841a7e45a64d73106d1fd7645a1c47a8697848916992e90d10b9fd0c8f1ff3143c0d9642c4e67f131464ba62a6c0d8e27f0f22c3333159d3747d43458a1b2e7f2308b14c7f4c9422d4a18291f25a45a6d470b0ba3990e21c5aaac43a659623d4e1748713253a2e3e51c0d9e8d (by decide +kernel))
     (br 148
      (chk 8 4 2 3 5 13 0x10526259c2c91a5e2ce994b438a360e0af4fd32cd4b498a345554993a6e2465f0385b2c8199627d478d93f335669188d1134db3466a5b5527e23cb34c943391555257e215669f8591b27c142bf28c9fb1c2e2ef7122284a93a9394c97626491284ba0b59c9224fa04619064fa667a20453a4423653b0cbf83a464192e996691332c9723632cf79192e9f0994853f83923636360c76291b47b3487a6aeca7a6e42c8dc8e868fa2630cc72860e4bce51aff09ea0d0212299083245325d04cd052f81cf50a3dc29e4214f3d8fc0c47e071705190e83146bb81997070ee509963dd2f23ea39c8a3285055dc2d1acf (by decide +kernel))
      (br 154
       (chk 8 4 4 3 7 13 0x056e5e9db2c1ee9a27d671b1321467b2b6a191ac38dc5c4d854d35315f82151aa904f44a659628451142810d29959c2c284a92656653c8c9183f89b9794641a644e61aa121e23e8b1cc914d891cbd322ed421329b7b88ba0c4da65468d85b3c0f72054e4588d27b0f4db0d1f11fb1aae4615ea1c8c93a46a1c3d964bd372fc15ecb97a967bc8d1f23ecd85898b0c7ea46234ab08d4fc8e7a26662cb262bf10f1ed8655a2e4f6634347e36ff (by decide +kernel))
       (chk 9 4 3 3 5 16 0x040c98c2c669fa41d0f989319ec8c3fd3d80c4d1f09f7b99f2d05b5733941d3d47dff2110a3354d989fa96c5c3de9a2ec4369b033dd1a1ccbb504af12704348cbe62a0c0c0cf230cf27a6847d768789141a068723ea3098ce5169f92f4fe5a4e64f4d46b3c93aba2625d24e8991e8d9685f9664e45fc9d962448b28eb327d073111aa1cb69af785833d3420d461470b40e9a8d28667a1659885824a0d0abf29c92acd01a6bde2e2065d48421e6b61bf443e7a14b9cdb48f47d3d908c34e5fa80a342273923d5590a3ecd10791885a16021fb1b2ea7ece48d9768d98a2e30c3597e41b2e2b4d7fa64658a3c9d2f4fd2381832e8e4fc9d1f7b8a922409b3dd661e51559a393e66a144f89793ecb66a649193f8d9455251f8190d33c45a0691b2e868d9091340c264bba1c84a1821566cb93a3e2273f97b344c86d2663e226435d20620e4f84dc83489b6ab0b93d368240c33d5181c3c4694b4bc9fd0d86215432bd964be064bc80d0ccf7bc8ca19519792781c4c67a5e4f9771f16625f4d28681c8cb308946a7d961fe9ba5e9fa1e8d0aca853e87a158640d2f1ee2076944a7e8d4cc6e7a13e2768559b2c59cae93290d0d9630c1fe9b3b2cf3d8d8cd33e46f713231d9a32c26682852923398e9fb361e3a977039285d91b48d3e8d0a1949a6a5f0151e362429fc06763148d287478585351a5493259c0646f72161770b50b3e5b05 (by decide +kernel))
      )
     )
    )
    (br 85
     (chk 9 4 3 4 5 16 0x11d09729c8d8ec3cc721e141bba6443d1a4e97f3521f2f02fd9a999aa524791b1b8bbec4d47729c8918b31455862743888b1c491a06ff1d11e4743da821e63b2b5384e91e794ba268d26207b95a3ea1a366a8eb1dfa2872310f91c042733d272cd53646187392374d3aca421d0214e4393930ceb231fb314ec745398e43d2146d1d4e66249d1b11b9790f1da685ca1e6716aa721e468d659315344d8be4491e46c4fc8d9a4c4894e8672467903ca8646cd2463f53598a754e29cfb44c66a26fd4bb0c8d97e4e89d579032be4e1e4bf49d4ecb4cbfc1972f40838afc3fd035fb2c8683b90653a3e797ea4a2fe528122e9485f8bf8fc7439d0c20e425fc9e061dd27050e3b035fbf5fe22e8fa4e65afc448af3bcbe16994e82cf1f49ce70b23c87b2c938a5aedfa22e92aec8b9aa641f69d65933294a885c0c4bcff1328fa1897d2d358f85ccbdf645c2ec8b85863c2c1cd764bc5df7354abf48ea6a0ee7f9790b0ce48c0c544fe48c3c973583ee1eff42cf22d52acb4681127ecd48b9fa9985a5411d7e449064a4659068fc2d029d11e93a2e0ba952d50323e3e8d51b3c11a9731d965f8892863b93550d1a50c91b36369902d6374d2bd122a4872bca791b2dfe25417e959aa470b05f0f30f3f8a191f2740c49d1a47c2d6a3a90324f0b1414d6c30f4ab2c24f3d4ac959f05 (by decide +kernel))
     (br 76
      (br 127
       (chk 8 4 2 2 6 16 0x02ec48dfa0f6859f494a429d246a1c7596af09f429164b88f25c7e8790fe559ab343581e4ce419ad1a3f811a9ac3cce419ad1b11b25e6aa17ea1413187cbc9897f1b9a8319064f9e48ea629ea6a6b7ea754e26acd44c26d3e12b9aa46cd53c6c4f9137ec1d76415294e51d075a58f27f12b48e1e4ad233ee5e224bf8d8a115b909428925d9b3515d3ea9622a7da692b94a3a2266b0b17e38887a754e89bf55e3ed2b43c6d13535bf40ef070d62d9ed5e3f93e3dc9f1fd062fd2b3dcfb4b9f417f4b8e832cc47b25e6a9d0be4187da5cee25e7ea9c3dcbe9f14f0735a3552c3 (by decide +kernel))
       (chk 9 4 3 3 6 17 0x0fd40c388fa65936af01e683073edfa3ed36b314b255fa4d88acf47e8b0a8d4b46c1d03a6a6abb11f5d8af1fc50a368615ecb9389c9425d967432d659c9e060fe93c1e2b290fd81895a0287abc12b7dd2d5e7f2343a8f74f8a395a9aa9096d05f6fd2364054e137579530f4ac9fa367ea7c8da0df7356189f4d48d892cd46d2147d54bdc4e94b40d5b3ec7da1a96d35357eb3d6625c3f9527eabd3503ca34e29f051a36c657a4a147417e8959ab3d771713e27c8f4be0e5f8fd87817e468f29f51827c87b0cbd5f0743d962fc1163fabe727510e9c8fe830cd9aabb0f20e4488dc1d0d4a5312f907389662a4b341a7dee22d071072d9270ba3899e720be45a2f6b4d5222c28f9f4852553e80a8c8fa529fa2e4b52a17ea592b1e6b228d4b46d34ba284de1f44d906a340c28e829591845d1f96a8c8726e8b90e959aaec8387543d961fc2c72352c5b618f64dcbc35996a33e83eb2ca34aabc26f2a57d754fcaf3dc9ba68419374d948286464dd344dc344053f22e9afd428b2cc52d107294e8cb1fa17ccb4e94e6ab367c2c1e43392348946b30a34ed6652d4e9d0a32ecfa24d67431768d0fd59c9c57853598794682fd3a45accaf32c22e6e8ba8eb228d030a34eaccaf91c2d9f1d15205d48d3ea32be168193529c57936599f49fa0e61c7d598b329e470f0ba2bc9bc3d9a29c73469013ea7def05 (by decide +kernel))
      )
      (br 70
       (chk 9 4 3 2 6 18 0x041c4290f4b90e6391708ebfdfa974e87ec8c9712ea0bed3e21682b2dee4b496a429f4160eb91294c5fe4fc3169a989e51e3dc1ec856288ba5d1e98a36ff8389aa3a94bfd960798bbfc09d246798e9adfeb97ea9c1fe83478f60f7070369adfefd11b7f9ee26b1740a154ea112906a7b8f735b2e9a09e358a2a70b220ca727a7c87428fb4f48711321eb31d7eaa42854183907548a96587da858e22ea727d397b84c65ec78ea8c1c61612b479747183847d5c34d05fa217351032ea1687c749792a1e4951768749dfe08b1bc9795a1f057ba6c2ec911394be6a7f85a7c8b814e468fa96871372f256162468fa6dfe5644d93743c34c7eb232d1f81a1d2f8ebf445eda4e65a23d214f90b51d2324e9322e0b075c815c91419ed4220e8304d6772d9ba3e4d8f225b2922e9313b2865a3cc8e0e81a554623d07206a78876590343e0e20ea151b0d4e1f624d769f29c85a1a21e3a175264850d43d1d4b85f21d4ecb256809235d845d0d278193926ea786e0dcd2074371a4ce5450e4310e9d10e8b8586590d3e9062f90b91cad017ba8d6acf (by decide +kernel))
       (chk 9 5 3 3 5 18 0x12b48cf724a518b323cfd28df7171faff1255359a20cda3e94629cbf14e59b2c1397dabce29290b0728d3a0975f8fa2fc873dc429b55266d349c82a495abe0f0baa845c7b5797f1b9aa4a9d3aca43fe0e518ff28c29b1b9e843c9f8da5ef741e1a85196534839c44fa14de10af7918cb41c977f881d34ea7d548485ee838f741ceb0d1757221a854945f91e839469297543050817f94604d9ec97acbf55243c9194e4bc8ba9dfa32c5c4ce44e2e23c81dfd2efd3abfd3b1d13d1467d0518af3fd0ca59972704312395975461753f0ba6a7ab5244579665f85a92f579670b0f7859fd278381c53e48a5608e5d41c2d1f12b859558fc0c50c5d460ff0392a745f9f6659362fa7d9422d585286ca9d15e9ccb61695043dee9790f5997f0b07f43a5e53bf42cc38afc659fa8385a8d3a1470b12d5652f85b2c28e167dafd2b3540829b2b93acc27ca159c2c9512d4a44ad652385aec0ea85c35361ee9724d0b5a8a186b91cf47d13f2d4ab2c17648a530b256852e838d0c4ad972740c5368294c2d6a4b50313ecb25b074aa8c5198609b9ec3d962ce4683838d0d2781c960a0519c52781a16b50871c43fe0643ce5252bc51cfe93cbd967ea763acf (by decide +kernel))
      )
     )
    )
   )
  )

private lemma closed_4_3 : ClosedState 218 (rootR 4 3, rootB 4 3) :=
  (br 103
   (chk 9 4 4 3 5 17 0x00b08de4893f073ec85a472b24f0152885cec51c9d2a2572345d19a2891adcc35150112759cac22f1b61a76fb9aaf413647a8cb38d87fa4ea90b92be36b565824d1e14a2d4a53e5351433d42c9d66284b32bc46a6ca551c6c1f4a126dfe59849d26a925c22c6f25d1a9b5c8a125c9557b2e562aaa08a3468a326e5550ba0a42b35e827d6685d069a29ab3052972855994741958a0cad4d96895aa4af65c9c2572359d1428d224293e05d80a1ea910a9f2851a1ac3b93e35a1e41a154ac383c1413f3d938c328e95848906b330cda1672b96c9d4a29a9897465a742cd032766da69412053aa520614727e9b2782ae56b25093b2c9e8b28527c49a6d72136b95b9171f40bf2a9069928d862bc85099619592655e552573185cd45191b4949b5990724ab357be4b94e849d969727c2b3278589592b93b2c27c7593c6d0b82820d6685a8cb71023eb2df2af5a84fa8ab342ca2bec0b338a16361272350a9f2640e28559a760e10242afd46c31274289f85893c050f4ae0a3aa6c42885838855bae57b0d (by decide +kernel))
   (br 94
    (chk 8 6 2 2 7 15 0x09151c9f12296adc1162e53f3b3e45b8a3a4cb793ace362de07052364a60e09f8cadd076691b0671c53e4080e227b5a452707122244a326e1ab793825a82c9d2645c1d72107272c548cb6270b0853161a9a93b1728cc2c86a5b135b895be41cd3e24c1c5229f4064eb38dc5c4e60685a36ff286869054353613f0b7d849acc59c042ce1b350a726c6582a267da9409fada1629f392449f8bacc538def986838cd5f64f626858d8fb1f69748c89a947da4689c2c48e3626e1b050919ca26f95192d09dd161a96c9cc50af489320b2914990a13e8b1ec96a458a1bc9321f7513e852651a2831b17f3b93c142454628d0e2ab051d55e03bdc449d566ea494d5255538c9c4b66f3b4fc2e0ec3 (by decide +kernel))
    (br 97
     (chk 9 4 2 2 7 16 0x02655f14759ca498c8cff1135bc5c91a0e32d1794c6414aa362829d1ab7216a31fe234236ff53936a55b88d65b363280cd422685948a79a935629321662656e29cb794a14c57ccf45299a141a5946c589865a33351228c9174a6264ca944d51a44c17d3e89a8d4ac5859450539bd224f906a57ccb429aa3c6c27e9b3348c5fcee0e1d6263e496adca303292eb752881a449f43ca14ca6acd8bc9442a4a12253acc14f2762adca311bac8b3488bf20c8dacc59a46622fd5b1318da9d9a9911b53a34236da334652451210ecb53c8d9169959c2e6a27c22a9c12e41add0a236b729e6a46cea9913657946147274ed3e09cc9d0e8ba4ab716e429171b28d42c51399387b216365185997e2654d27d4f1b9a95b051a466b3907b578a33fd1e4a9d7cc344bd554884b5f2335671b26f2f4f86291b1b4f5214be1e1225bb1453850c71a6c6c9b5b81a69aa965a341f429cf71b45e9a2b3431f646992364d883598219371b1372f4c88d26546a5809552c6aad0427d2f99893a7e172113380cb48785253f0b4ed4346845a1441c2c4be1f3b52ca496a5250932224a996e916290f24c45adca0a9214e769f468a691b414ec20eda53ca480cb54b1b29a94893d365aa1894a5b59a484fd6d299d89fa2a1f2383837a470716e34a24a116e86891c1cd29105d5b8f641c5d4884f9435bd8d3250b344fe0e9ba862fe3ba14974d8a19369bd343360241a1f3340e9e25e3fa449f20c9b5364e2024fa6c97c1e76265412c32196a964b05 (by decide +kernel))
     (chk 8 4 4 2 5 18 0x018b1b66a2e2650785946bf021e9b4b88b83ae4ff65828a8285b2c2ea148982153565be54e4f85f85894a1a82a2685a15361134c6169b3aa4440c85c4d36414858ea9111f44df2a765a34818f91366589b32d070b40e1a086cd49ac3df250e0acb8f8245967fa16851d62649d0f2470327e4a996690b1662bd460c6bf4d89b50be440cb34888692540a448589181b34ff5fc1423d078584350ef989a358a206cd10342e0a7ca6c869fe10b3aa6c8d21aa3ab681a5d4d12e4590657c1e0a21b0f495f2cb5a92942c1371386a5a137139282e85acc6360469fd0e8589c35294b41fca7d1e272565be55ab72324e6269a90b40e0a47d0f04dab64b0342c16e37946ad92c4df2136b72b5fea5 (by decide +kernel))
    )
   )
  )

private lemma closed_4_4 : ClosedState 218 (rootR 4 4, rootB 4 4) :=
  (br 103
   (chk 8 4 3 3 5 18 0x009d2ecbd28c51a544aabdfa15e5197a9596cc427426d46957e8525717ea7d3996c9c17a9f20cb728e4e08351996b527432d3f2f57c34565354c55e93cac4e53a4dd7a95b0c7e8b30a324d7b6d8291b92882c6d0b26449426f5998c6dfa93849d0637bf50585a5449c9386a4a5bad416b1b51a169d5783883d8e29bc155e51851995320e224d3f051fa938dea342af410f0d42823d475b92a7587074748282ccb7b1bf64a10548af4b52752b10e599275ac963a41c0914c6724e63a9d7ec95870325e46c4dcb57a8a88ab2d6afb0aaa4f310ab2bcbbaaa8e10b5595f559c821d2abb0bb4ac6e6a9ec7dfa40c4e56acb1972b8e84a97b1b1355abee2aff (by decide +kernel))
   (br 125
    (chk 8 5 2 3 5 17 0x02545152d43d0d49c93cd49ac6d9a24e86cd53a9910b4c5356682552b6699c914ea8c49c9b166998d859cb50d8385926c8aa4546bd0998da0e455469f0939959a4284de1a5d628af5284e97555215310bb127adabd9a518a3ab6cd3157f35146898c54d57f1508aabe4e5fcb6362b210a49b163693a6214642b145f95151c9e8b0d0bda286f52cb60ec32b46290a26e24f2d8ba26cd5290d1d5150af86a7c4dd17488a38aa955a0af4cb0c23e918ad1fe2f2d66a960ec704d4ea51a6447d1b26b0f3a9062468fa36754895a0e33542c879dc8fa1c974a887cd51aab668245fe4fab62a0951fe6a86abd6acb (by decide +kernel))
    (br 101
     (chk 9 4 3 3 5 16 0x097c4c82c7c11fa9bf4b537cc4408c7489454695a5ac74334952d63f2312a246c756c940ad4c6533d283056682868d4cc142e95a9cad63a1294dd9a50c1414594a459a82a147eab443e0a4e450ab63ab589825f53569fb1f0091b1d4c82afab456ad63e2b65f1323e4d8aaa7233c7d2f56c764ab704ad330f66b0c92885c14859468f94742d1f91bf52a2444c4ea95091ca60a25ead4287509937cb52b0b216a59667f6682590e954151a0a12647992ab425f255691a910859ca1a82a5217f131322153f23a294596b3482897cc55a25d6aaf5b819e4b1341434a8a18c87428ea2bca2a5ab74cb3587070b789a3a9a843add0a4d483a3e4a50a9aadc5b8ea9f06390e7123ceaab113a28546f21feaa758e93729c8f50c57a3a2867354e371f9aa659a26a8591b2b47c49a464ec579d6568fbf429e1e29e3644d1f6688fcd44f487ab8eefd57aad2a12a09fb195f558fa56087288873ad549598bf40ff31b293e264cb1d568358499754211d3a9fc91558faad25442827a5d48a3ab72ad5b1f8a8af96d948ad4e63f1d4d48fc542b63a8a9392b63e95aad6aff (by decide +kernel))
     (chk 9 4 3 2 5 15 0x015713099989315ba149e8851d6622269ed8d22cd24e23f3d4be270514e2a2c2a7a98a648d89c742349b5bb1410b3126289cf51d5bab426d2f8991f939132cc9b8e83a9234d85b915222de4ead55987251460742db1d87a6d6e272ab2dd174bd5a16e0ab33a9e5e54443e167251c763e8389916e2ae3e97c749888f8eeab26d5a0ab8fa5eb726ccf6392a942b6cd0cd91c766a42a2a13f312dd8a4bd4929d394f51d17715569350a781c754a08e932a14698afd23a4c58a5b51d2462aad028672fda29431424290649bf49eca58a8e85db142eab494c762ab703bc743bb355603a35c751522c8ea6d6e14255d0c265371d56a96261315dbf60e2942fd8a61c4790aa749d9b352722666a1c46522f4528a992849d1324ecd57e27cbf1567f45e9613b352167afd0a59364592ea58e8615378ea94859c83aa444ca62bd3143da16a11314ad4e8510a9d7e8c547499c5637130a52aa855b98a214579434555421627317ec1d86ff (by decide +kernel))
    )
   )
  )

private lemma closed_4_5 : ClosedState 218 (rootR 4 5, rootB 4 5) :=
  (br 103
   (chk 8 4 3 2 5 13 0x015e87b0c87cc66a22e45e622648f26dff3513e57937158d90b4644f8ff4a498a424ac2d1957c560ebd0fa42857cec46d0f2bd33312e66a27e87a7c42cfaaf26c87842a757248487cbd5f0726a8bc6d7b0d15e8aa5209538abd7ab500af4ad64e659cd63e26b318a93504bcd57abf0ab9a9524297a4ecbc14dacb0d4f9789f20d2a27487a7c975eae42e57a135559ccaca4c834aabe2e07d4fb0cb913542aa483a02af26a9d93b08d9aae49acc6b29526a2153561a6226ab926caf4de8b2f145454954c8262954cabc9fb0e6b3d91bf415e8cc1d1b1318592f214998dcd57a2bc878bd57c849546e2aa5 (by decide +kernel))
   (chk 9 5 2 4 6 17 0x028a42bf455b142fd0a5793f4c442d35fa96a2a0afa2bf43299b2d046bf68a3f42fafd0b4d4562e9911b0aa42a1e154858ba859a628af2fca31fa978f6225464bc5d3a56c95a462fcc743d1212225d775b10d97cdd6d8bb3415ecd448fd5989112226f2f98c344bd395792ecd8b91791a75321fb3f0a308daad46c512efd8ba7c0b93d92f177eb1d1b350bf08d96c1c83a8d8b2909d92b83abc2349d4f83b8fe9f2465b175193111e0ce62ce55ea31271b2329bab296c1c2bd4610157a8e5b0b6692b13e48c5c29b27132af28e17210bf1b8aa942965e48486a5a8a94a24652c9d3ea31274ae5e66a2a9094aaf838fd87897bf48090f4c862945276cb190975da572d0f6598654b90735455fa15b3dcd51529636af0ce5197652851d1d2b2ed2e28c4caec94a2b2b57c1c485665288728c51a5dfa0b2af10a90cfc59ca551c6e0e41c21526972965e9f8b8559662ce1e818618f659a44167019a9358aa649525e95a4d5e15b2166aa3b0c3aa4c7b0f69f4bbf451d22252af9593f0709515e8f558434d493d1d664352d4d480a8297c9d3149851d66498f6734fc6c498c34be6a40a52a08851fa38a54a7a1ac514549dfa2e4e315489572cc971278dc560230c61a631b1fa8ac9d3ea326a3d93e4c5460b39a8b98ad3d134b443d3328e8f312625993524d5e0e49a95f1513eb351c9dfa13eb919a27ccda5a8c206761036395abc4ea5a57ad72783c2d7ebd00c791cd5968d0f69192e99668286c74cab62a085a290b43c832ec979aa6483b151561861cd41e62a9a84d53e05ec34793245c557f1b1195789f0216168b4f95ebf2ee2b072b57a41c5559a242bd11ecd8dcd44fa371528242c7b131ba95f415344654345c1e2a9ab1d4aff (by decide +kernel))
  )

private lemma closed_4_6 : ClosedState 218 (rootR 4 6, rootB 4 6) :=
  (br 103
   (chk 9 4 3 3 6 18 0x05149513a59c951f0835e93a30b39428bd2e5514b4b0a3eaf15ea31035cd2c22d7257cbe8a2be4a04cd04835d996af2e52b0711b5782450a92a8c5dcbd864652523292b0c214959cae60717075102204eabdaa883ad697a76266b214d4be4e99aace42664e8fcc50a4346195e5c8b95861a98af62a24f2d4542660e2735593a63414ac2c23e95ac89d059954954c8b746d644789551956659662fc51956b38fa441331f4aa5eaf938c1d641d52223d1b01618bb0aaa16b64a976468bf2557b1f9882aa4410a14950911954b4390d08586a6c2ee471f9783cd652a8d5ccd48da8e2551b5d85da5457af62a12b2349e7230cbf2ec958c8a726c2555ebb8f85fce44e4914a93aab2165b91acb0e69190208f549369521d1a5eaee6aff04fd8421e4897a9b2aea62f56651cd64e81935046c6d235595e4da44236062548d918acafc8d11e46aac9b99aedfe08561ccd2f0ac952c32566697d0447d23a28352469985491f798d923a1a35872d0af3aa1e2ccafb3c9e0e5049f20f2708334ae48194141e4e9592c1426a658588b21e062630b13251c0d224dd2d4cc16e8b2ecab81a1665e155119681d14658a385cd51a0bf28e17851275f90e264b31d4ab819962066551d553a2fca310e48c0c21c618fea39a897a9651d16068d808516474b03ad553a5485553a755f8bd27547038c89348c1c4935f9d64b1d (by decide +kernel))
   (chk 9 4 3 3 7 18 0x0235725095e14923693a57412b7255155250a145053e87a358705056d540bf4e9d48d87b0e3a25c2e50a44d1ab70b34ac9ea572387b0e0a47c93a3a4763e2cd2f898b313b92a7b2355c144c92f1772512ea692f91cae0a48d3114e95a269923298a363ac363c0c043c8d370b11d4dc0e3e246bb838264a15dc145165ea08add167298c762628a514a6cc53250c53c8e6a48e0a0daa11068d2b63b2b1239e84ad3653c8d439a84149a8d0794c91aad15aa78ec7c4ac232b6625153f4e51a27e6d1773032f9ec8c97828a10991550526a34a2ab5154c63b135593912224ca120d5a12389a3e9bd151b1d11d8993d4763f050bfa98a9284bb2be473528a9c848d0e8d05fcad2312b9fc4d19a282459b2b47eaa989d5158e85ca351d27a53c8c8a915a191d1523cb1d3d91c7e6a48c12aaf4fa3b1f0a7448a791cae0aab65889d144ece4a6aaa4bc4e853d354542cac16e8b13989138aa644e4a1464ca1d489996a6863c4c53cae4650c8f4ba368a12e17e754ecaeaa2567598a2b1d22a4f51525e5e13f5395e45cf64627b235d8a0a363a267414f49e8a6d053d3dcfc9ea5c12e538a74698b699ec8e5650d334bc5552209fb6aa50a08b46ef2a946d060f0505f9ce3629c29d328edcc1143ca754e639ee620e650d8e5d93aa72bc2a24e902672ed4e6397e460793354e4da3438a142657e9d4bcd586ff12e25f718d89799aa791842a9c9c91b47662629b41b54f2311e43ca6c5c9ac757e66a5d0595842891abc91a2e8aaace414ebf99a5e4cc5446e9a97cc60e13229e464bc7450d0a132afa2ce5154c626bd (by decide +kernel))
  )

private lemma closed_4_7 : ClosedState 218 (rootR 4 7, rootB 4 7) :=
  (br 86
   (chk 8 4 3 3 7 13 0x055ca41274a4eb454cb344c4ab8988326c42e82a6aad3315091d163e1b4970ea2fd162648c8f9238084bd0e26755591f1133aa6c2e9133aaae2b1d06146425f5b8f86748d4e22cbf984284ea4c9dc3594e3ba36271d03ba1e2647617155589faac97a831310e908970daa1145509f430a36271d4da941562c93275a292320c43d8d50907312ac10731a0945a688dd054d55a662a11c870591ad26439941fc7343a84a586b80a0c1ad6d4051f3284741a645aa4639a3616a871d4f68d10e2d44fd9a899fc732743f8e6338a163a4e873a82533fa18ce1d58e7ba2889a448f843d0e26758aaae3acb (by decide +kernel))
   (br 101
    (chk 9 4 3 4 6 18 0x091a14950819f8b75964729242ba92a99113a0a0247d131235bc1e522542dd0a8d8cd1448c21f3fa1942284bb91a3632449192263f35053a66562be81c7d6e0e24cd54264eb454d67e2ba50a566163f3523e5088f9d5334591819cf6ab2640673daad224e93355a68aa84d9b4892850e0de533f0ea43a3f230ba9ccc42a4a11baab4d047a0d0311e9344c4192b81835899ee7e236622628fcf6464491315f311274d48d0eab04f46e5627222ce29d28421f4346d52499a57e0758fa74a72850ecf5ac745255597a829d84dadcaba18bb4c84fa3ab78f88da3453aae564f49ec749eaec0a92ee7a2ee6a8d358fb014dc2866b2b13e8ea6a13f350b0a35773d4756f1f26a0e24cabd1b8e89ac061e95d0e4623aa9d0d354849ea6b231758ec7c8da6e538479271b9389ea855f2b11d54e4e50e464863640d1b0a12eaee3e214ab2843ca9d372063c8931d4a18dc9e568d04d91b615d84f64f6327aaf11a29d279ec6e5695678b712f53d494f491d0e368d0a74f5865597633c6695667a9e36156b55798e3345aaac142b58d95ecf93cae9a11b230a99588d94c6ca6c9c4c85055253c6d1ac322649e52116bb2be4250636b783c148f850e1f135593e28624e365bc14548cf38a9b1d11e29b1d4491f4aaad6b15 (by decide +kernel))
    (br 131
     (chk 8 3 2 3 5 13 0x016d226a4aaab7226aab1527949234ac95c9e420a5a6c8e32c30484f6c72aa54a268b999630b7458af31603219194550ca0833a3552c718a89cfc5e4fa2851aa198b339584dd41b195b2f6979f90157cad23938a4aab3329aaacfca1a7e09fbaa16932911e2a4fa23c891f58a23ca715b5b9cc8b46d06364ac54ccc28450a9c97468a762b0c9f2664994227e8d90d868f0ba4bd1b1433351642a081435b5566721a6adc418584d65091e8d2a586995dc14105549424cb3d76284549424f923050973d8429f436add1627c4fe9b472bb2f8594789893d352944e36a5043858bf1e6361194fa2c974289f2bd274caf58715 (by decide +kernel))
     (br 141
      (chk 8 4 3 3 4 16 0x047c4daec2354123d5614e9302e64f792847546aac9b2ec29d265fa165629c9eadc244b79eaac4f56ebb8fc1450d1e8085baee3f15027f794dc8e9e5f845e4eaba185397e932420e30529433a4f035c97eab26c8b97abb26a52a66571d066ca4a087b94cad8a0a5a6b56cd08d274f64854a29ca55e93932b492fc2954f2b16f4366c666a2f453a86a513249c9966a6a484a5a6acd52cae3a2cf4d0a7a6aab211214dccd412b2aaa6654d33a0d0c50ca746cf44ce9a2146293e57a3e8219a892941c4832feb74d9a88d01aaed1acd2f4a51436694a9908d2c87f2351e50a154e565414d54d09931512564c550cf64f2b82847c14c529222d32bd0a1d34292bf4fa14a75e94b198a84856f1d1322dc95a3a719f94b0516e42c5626c3 (by decide +kernel))
      (chk 9 6 2 3 6 15 0x034cf44d9428d07f538978f90589b3442d562a254aad0b89881d3c4aaad3624ecd2bd4ea5029ea6a54de3a9a8b49455a6473513f4a54b53d0e0a43c7f23c9722ca8a6a4baf490832cd57a4ad2326d278ea96020a2a62a563c74ae85e94b0f17963c7501a893f2be8705899230c64da46bd0a39deba42d7b138ab0c26cbb31e462249722ccd09b22e0a22d9a90a9422e3b1514d52b14a188ea9b43528a76689b62c8d8626ea197f1d85822d214dc2d0310b9b94eb511590a94a794f52b1c4d446cf58a8e852c8c8f13781a9d9ac320661afe324e50b2c619cb525e3a16b1d55a730317abb01365f5b8e98a469364e57613966c761620a9b81b1e3e099a2c75290909dc2e8679c9ac8b075252a799e724ca6e3a1325b5571d8aa949493d26e5ec52ba669018e88d9ec1450515ae8c59e8bba5242b159a56d3f33450a95318e9334542973d82c3c4592e2659a0f6af22c43cd6c712e9b52c76860d6990d608335943714a53145e3aa59cb0e26b7 (by decide +kernel))
     )
    )
   )
  )

private lemma closed_4_8 : ClosedState 218 (rootR 4 8, rootB 4 8) :=
  (chk 9 4 2 3 6 15 0x11d12542c9292397c754ac30569d4b52642459ac38e812eb5668cd13eb946822d720ce87a7c975494653a35870583b2c5d852e374d024b2b96c9d660faa925a8f61c154a0a2ae45064f6d829f56a09311649a7d9628d0f22c9692d22e8647c6d865dc151a16e96cec8cb0c564c348ca096f1b82c9d7a10657ae48b84d967212fd6f3b0a390a5f270839f8af52c4de831b2829ad6586083a948d42d053527e14685146b7a0aa29aaf64f0510752890a7ea55ba6a5049914a4ac1d392dc5fcbc52a364d5464fd6e65c164f2d01dd36855c84595e93adc42a6a9920a42a6aa35e84d5024fabd6b0d0b732c9b28e9a1224cadd7a27e93b2c2255f1b5a85ea2f2128c5592d51974598b39b93f4dd349f8a39b97727f434dd6628c51a65371b52c761610e0e28746c74264750e2b58eaf49508fc940c723686a790f4b478998fcbc90a3e97adc4ae4a978b745859d2e36a38ea9606cf (by decide +kernel))

private lemma closed_4_9 : ClosedState 218 (rootR 4 9, rootB 4 9) :=
  (chk 9 5 3 3 6 17 0x029c93afc131a8cbc44c9d7e0ea9b09fab698afe4a995bb3421b2708f8cacdaa866855e7f5543c7d6ab78ec2c235725397e24686a4a21a92c8d32cd15193a5e2cd238f9232d64b1d08259c4c2253656c8fc8d1ab95b849e3a87a6489895c8e1e8d61c1423e3287556d548fa963a19aa744d25254919234c86690f23469234ab2c918f2a32aa5448e99e4a51a944bac249e9a97848932cd9285453659b3448d1b1d24b278f85492f254be260339236366a7649d67133a8a831f8ec942a31d19d2f559371352ade0a2272f0a14c843d365ba4e998ec9494c1c43e4a85893a5e51c9429e5f2b29e878bcd465f138ea9426e539472b15152c4e5e09b91a645b9329111d11e67b18ada471da8922a592c1586c70ea10ab91730b5e85f90ecb0993ad54122b74c89925e5cadc4cc6cca3aaf49d8ea1d44ba344693a5d6589322c3793acb28c22d6e65c6423422d2e4e9d59651c7d0eb58e82652f28d271d0979d4519064fc8b32c9d23cea878ead64a08db694e8fadc5ab2c1b683252360eb41958bd8e8c792a4448d162a40ce5d54d8c7922c49e469746927127b1cad2a4353d2571d13d5596610b2b49c9c22d0aa78d8a7063d663aa291d8fa356e4749592ae44ae3632c22d9623ca78dcad1a92b0e0a08595d349d28c47a36257251331f97843c940b92cca7a5a2d0f1f5b92b06722e3e5ba375b28624527598ab2449d8fc9459a568351c7449d2f5ba36147339419394f1b95856d552672b93d3463c8b9b682224174875998f8fa8897aac8d9564591351163a19668fd056e29a43a3cb320d471d92c154acf (by decide +kernel))

private lemma closed_4_10 : ClosedState 218 (rootR 4 10, rootB 4 10) :=
  (chk 9 5 3 2 6 19 0x0046a2d2e2463ba7c90c3c7520d32cd05d11fa0a7d1ab909f1d53225d6aaf0879382be160a7555ba7c8326e9dc3d324bc175525086745946127274cd2e9f042ccd3e4b90d53c3d1ac309f5e89113f2d32e4e14a46e15550fa5d51acb8e84fd3c17a5ca5b1b32d3f27048e86b79f8719981bc9b8da366e50ccb16e65947371965ba6eb5a6c761a12d9b84aabc46cb64ecb95846a7c4facc122b331e664ad3348d7629654cacbb32d5f4515e48e1628c918cb0ba8b99a7c3381432dadd25415148b6385d99cac23d0d286b222e5629d231b09bcb5214ccbaa2a46bb19d4a65691a66216870f46863a9f0b07d548b6b1d1b46a1e8528a0d68d4f922a352b0c13f4b918267639194a17d512954659a7c3e8af5e92b558590f2e4af65827e83538d8586db414954d28292c6c2b271a28bda08b5a6a4aaf9592321a9f167599592954665851a969b2b0add86572596c9e0ecf (by decide +kernel))

private lemma closed_4_11 : ClosedState 218 (rootR 4 11, rootB 4 11) :=
  (chk 8 5 2 2 5 16 0x014189a655b1521a8ab0c4c92146d1748d2f0ca49c51d2d070b52893c8c8ca4ec3a2893841a952385a8d2a2644cd14955d8979f416ea38591705da0e5293cac106b74889da450226e794c92b0b5790b5c92716b5248340c2d86bd1464f890a7695ca5862424aa6445a14978534bc9551d8c13e7d63e764ee9b2b8584890ba592aa38da962a1f48789f28b234588d5d8bb555152154623693a147543d3a4dd192dc24e99a296b2313a455330b578a2c8d0b5caf61a0a35aa942cc9d51933230a55aca64acf (by decide +kernel))

private lemma closed_4_13 : ClosedState 218 (rootR 4 13, rootB 4 13) :=
  (chk 8 5 2 2 6 15 0x051a6e26e61a8e9e988a1a63399688dcc459ae52711b93cb63e4d5374be56bd04dd86a30af9dadd7a52a62276988bd9acbe5715083242579464e51943b2d1b0a343a3eb75a91b1462d67226e32b75e88caba45e6f1f20c1956627337518ad826d6e72a38fadd1b52c7442a62578b35942871b2657e43946c31270ce87ac9464cabc95cc4b99a82769d1942d51d652f2356a48d351362e57e90c6c4dd86939374ed2797a724dd1b4e66241a8c4c4832ed3626d46b75e8bf28c5650e90935518264b926d7f358d85fb2ca39ca74142871a48d6596e1968751ad63b0d (by decide +kernel))

private lemma closed_5_1 : ClosedState 218 (rootR 5 1, rootB 5 1) :=
  (br 101
   (chk 9 4 3 3 6 19 0x050850c85721365493eb98f89b284a715e5ca7c348a6a2d721ef4d61833578faa9808a9045aee3eff057c7e7b272564851a9e85d1168d0af959f63eb90af2573d1664dcb64f254a888c9c5cc840fab0c9d1d9e90311d99a1e90a2d731f07d888b4a82a92dd7225495cf429d4234e0488a6a152a12cca6b912688a067d9382256f038ec953b0503ec1d4243d512224089959c9c40899284ab350aa07b83a1e88a0a8b20a973e840d3512a992854c149ea648d8091129f352a5158c892a0e8ca8426566415354a815542b324e8ca4249e6a952ecf407f449a45b46993a564a9d0d247e0a8d24a24f0510540a5566495f27d5789528458c64a923e58c9d8183eaa603057f93d4ac751214ae9a1f4a92e8eb2509321d4220e7b24d3a13b354589298d0b216694a81c4694592e479f553050a93592a23e9506b4592e47d1ea982a357221cb112faaae49a89396f714d6073d1329e9439587ba7e9929c1750e5396e8b8192b0af939ee99598aa8fa4b9d48d265530126a9396e4d49959849bdc9aa22c3549351123ea1caf7cc9422e8618634bdcb1548959a567198ead43a91a2744fcff2bd62959e84693a954f66241485234b109b5891a95058d170581cf41528d45cd5720912ce7a98abc46962b97d845aa4b9129549f25cac42e60a1055ca1c2c90648cfa54ac6069d15e4155258834963055ca564a09aa7d1ab92a6020f29e88d58894bfcb94ac0e32fd (by decide +kernel))
   (br 125
    (br 80
     (chk 7 4 2 2 5 14 0x020eaf14b334fc1b6da2c67a152c33fcfa5c842cfab304523e3211f19858853f8524fe5cc2eb28704591e4bc64ba5250a26e4ab103f9360e9b418cba3f93525a6c842ec7f2be4211e42b1d628d058c64ba3e85d9251a929324b6169552c54243432628fc2c95968992e42549987cf52d9a8b1095b1cd64acd (by decide +kernel))
     (chk 9 4 4 2 6 19 0x03f53d054d644fc554a8713acd17a216bd98a7a4ec4c826617593ecc423c8b85af54a20ebd4d887a373d4b4ba9362ca591c623350f64394b0b66813f85d3c9b9da952d115a7c7d1b13566cf44dd7a08b52e770b27d4b317ea5426c12b1f09598c866b0f0957c94b0b66866cf4a50995354b317ea245159a5e92b8a817b215dcc427d155297a5aabc13952d16b2a0b363e27acd19b1f29a61a833751e37010952953627a2270a679a8872bc669fac79d852b3496aa45ad44fda284a54afd48452b366325029a7d254bb4b48498a3efd5293a2bca54956a43c888a4c1e96af0faa511fa2a772110757a62955e81faa563ced63190bd9085aa5c9b5b62246488a4687a368ca5442d974b85c6173f47c88cdd1bb08a6dc633210974da028ca9f2f136614c72551a6142749b42db485a5622cd9a810babcd52a97897912a94693f43c5652a97cd57b1f17a91949a681532f4dc9f28cc45290e27e6f599ac6c19b455567e9ac4488a9651d4997c649ca32b17e89593e52c1c535355a8c391e07da299d3f59528a927d1a87029a6a23bf50b41c974649b5e897069a399d4a3f51a95046507c3d354a12e6b1e4aaa1442a22955e826d34695051b2104b9368caf6669184b8f28f294859091995ac62a0a990a8ab516634b34445354f8a9515159092a97a94b192ae4889218c8651f495469361e4a2c5426d2f909430f33108590a6d354ae2ab913d9891b26f3d4bcd701057cd4e2126af4688b25c4590a4bcc490810cd4e2af4da54242679691b1e4959a8a3a46c72574b4ce8a26a7198c657a25eb923e9ba5f4526e25487d2d3d11b43d7a4fcbe6a2b297a9497a82bda4cc5fa1294ae86929638fa5eaf1332332108ca7a8b9092b358abfd6aa7 (by decide +kernel))
    )
    (br 92
     (chk 9 4 3 2 7 20 0x023ca726ccd11627d215a9527516649d3e4da420fa9f1164fc2c3aaa5355a82365d939373d4ac1416a67498ba23eb529c8b9a92f3dc8f88ea2b4d5165649d419ac1429f2f9abf55226e8f89ccdd2b6189f11d8da8a8b53c1413d45a16e2b590814e855ac7429f2f4f66afd818486bb05093152e2fd4aa342f34d468fa484908d429d59bc89b40cc7a7a144aef2465792156a20e9e5d8e88d16a31e9e858a81f62b4d051a8b0a1dc210b39f9239593669549191169fcbe6b1d928476069fa72929b45365ea9019d1665a798611fa8cbe4b350fa92a55faa52561ed52598469ee494d83392435091cfcf74d89b1bc83a7a141f8ca52e0a10b1d7ba948aa0a911363384d9a50a1a897c163e8d16629f358591a53d369545824e829ec151910a52c748c8a6d3e571512b42e82b33e8b320c2951648a3c479ee970f69b6188b46c4bd8e1948d818a8cad2e256c740d1648c8acf5218d9ac6390a2be961ee4e11a8b8dc154ebd133909624849b12a5acf6220af16b4b2ed41a194185828af7a1adaa5a2c515ee9b2ee6e126a3d165e3347f99b6d99c845983b50c2c966b72a5165d899a8653c853723121998bd9ec7ccc885dd58e28691d15ee246ab92f2354165e974328aa942d5f2b17a7fa7230d334e45a987450f628a63daec34d085bdd0a46d064252c50d5f6d24224d5f4595a7b278287d25e4cd4190a340d2a0a349ec4642b52629393b33297a628b6394d061d84858284da68f28d90a943d9632d93663931152588a524d2a4dccc98c3c20cbe4da7d160f6a74c53b4f52f2543d93e859f55ebd17b4cd16578af5acae2a22c7d2564eca949c93c852b88ad45493629626d3b211063d9372b93c144852b8896211181a756e242b14db364b07 (by decide +kernel))
     (br 89
      (br 140
       (chk 6 3 2 2 4 9 0x04545292da2cd4a394a618c32d64ebd09ac954a2957b1d04ee4b4d29e49d4ba49f493a629d986bd8a93a12aaf276a54a490852d265288c956b07 (by decide +kernel))
       (chk 9 5 3 3 6 15 0x04ec14cd29e0e33b578a0af64e4ad1f48e0a1415ec9e5a1bc9dd0c82853af62a4c96b279e92909ba7cb44da469387126d164452949d6b3d66a54163279489ca43494ac959374aca6c326e53c9c1fcb593cf42467a95828a730d491069ba424ab365a0b593c1449d4e4a8419f692a58aa8425699a294a2c69b42d274a90b17a29f0b52a2c13a897c94ac366827eb2b2a5442ece132a7c2cc3ac9494f9f43fa8249d0b4aaf62b31020783a7c8d9a31d5e95829e7d8aa944ed86b5275522744ea24a55b8578b51eca533642245f2a4d2c29caf4aa2a2d6af5a95316b589934d4459a1434d5254b2b14b4f56a27a7d4b59b3b938a310f8aa94536c6163b5c8d27a4a7695b3426f811371bed6a9be52b2964e2d76366a753725034d4c92a7cc312d9392146c4ad4396c9d861b49fcb64b0524a44986fd0a1a66425385466a891234d58f2b26e4b1d528204fa61c1421693b0d2512792a060aa114749d379088b19c8f8da3a04f4ad1250c8425689a6a064aa566895d2c2736127f255053d93c1442ca74954afd08fd0493a8646e832564b352a0de952ca85abd1d26c1228319a6f268bac742049193a3b05147153e8830631fd067d1fa4c64e6f4ad04429074a90b4d53b3dd4a22aa3254f7578a32bca1d064e11f8ad763a9908b2555ea711b26d223fa6e3790641d1b4dcf745b0d7a26a2664ebd5140f695c9e0a92a167d11b07b93c860a54c9f2435d9e8a39ec27e4f059289ec6d431fe822570585b34116a12a4ba5e9124092b2266a4d5154cb0c514bd4e60a10a7d8a89f92a6aa50a21c57a4c94a0e2999e8578da43a64a544c756b01 (by decide +kernel))
      )
      (chk 8 5 2 2 4 15 0x02dc4d47d5488d8dea92de0a8d132232c725e568d95e4d91640d6ea503e9faaf63a544291d5452d63a061fe93cb5464153515296aa24bb0ca504712c8351abe56093274ac52e0aaf3d9212149706293a8c1954649e0aaf4d87d10a52b1c4bce23ea3eaf40d1627d310df5340ca78df1f484a89172b11690a57378d84b4af51cac938710e3354852b5792e42a6c4b64e7b23f1b09b3292e46838994970c68d7fa2d2abd04346890c6c2554582cadfe12b1ec7193af4414c60ff319f57a4e6428d0715ec755e13e7d235254754ab5 (by decide +kernel))
     )
    )
   )
  )

private lemma closed_5_2 : ClosedState 218 (rootR 5 2, rootB 5 2) :=
  (br 101
   (br 134
    (chk 9 4 3 3 6 16 0x00c327d4f3d7ea325b8a72cf4d938a326c7f10f53bf44ea5ab729aa2ccc4c89fa6c9e0e099d868e9b8b092a9f2ee7a2bcbb96bf4a3d0d197dac45895e15f43c0d6e2b29f083cf4a3b08a758a35fa0434cabe8605f51d8caf14f2d14da4a8b039384aa65334db2425659a8c99a6c990810f3234acfa9f27e97846cfd371f69f918a2ad49bb0e57595885796699132999628d2661fc9ba7ebb4ca549886f5f4e24c8a349e72b564c2c5c90e9984ea9d8628b57159b28a79ecfc2bd932f7d85896627f235d8b3c9c5d9c666991ee978ababd6391bec91a56c385cd414681d7ca38a2ad5337bd0cb398613b3999c2cb498653cd656187034cc7ba669b12f25e95926f75a92f6192f99d0c97ade424b537186518b781a675f2ae97cd54305bd156a96a670b918b113a589f45a68a9e8abcf545b082ca74b0abe7243d47a8ad4a893a2bc9f2752d91a5643cc910f27d3b5b4ae06a793c14a690a4c899ae89957c9b2cca8a4e4dd352f16739999394be760d23e87d5651ab515630c4bad51ab916a538c321c399ca5e30c8dac927918b529d6e30c8d9aa744cd2f4287d2148da6ac41172f48d3f5b84e9c66a13b5523c2cd6b3f93a6458946162b79e8b1a385ba74adad499ae897ddcab22e6743818751ee8d2c42149f5c9633311a0fa469dd2e51ad40b9acce5864e4b15aa745f85bcfca6a72f707f9fabcee2dd27598a32c4714fa66171d (by decide +kernel))
    (br 144
     (chk 8 4 3 2 5 16 0x049d430b34ea7a0bbb2d7c2ceca4fc9e0ea19434649f7dac42cd314f607352ae4290729f033ee724c8fb0fb234999ca766a2567705bd9cfb4690a8393a8b1195d88d0d7238789d11f3d81a569558bfc22481a192b21e95aaa5917d9390f5bacc41a568f21e25e7121cb716ef7ae98628e439648312a3dbdd174314e24a45d3e6a9f4e8a7087a2d03a19072ee6641d3f6d468a1cac2349d1aece59c1c4aa56ff96c144189d9585bacc165372b24e59cce0e8a84ed2b2c91e957f89bc549d7d8b114e5893220c8b3ec99a19439a96e9d0b241943958b15d93e8d81ca4999667f85f9665c96335246b70b1264b5b1c9c93a624d4bb49e9f3911e45a56aa82666a9d98cbc29658a756a0ee368e254cb341a75320b298cbc4e9325890f4745d0e071d (by decide +kernel))
     (br 89
      (chk 8 4 3 4 6 15 0x1270fa9112d93a5412b0781a865ba4e27632b12065ba64a6891cc41bd2b2d6493a2673f0fb2b49c4c92a9193a93cb51958c2c2c6929e8b17e822b273f60e40d2724631a8e16b1264fa24f0714996c2c2ee06fd1fa7bc652a102204fb4d4f56a2722de93234acaaa569c9330b1022934792c653b2907bc953a918c3264589329d255278789f28c9921e7ba4e951397b96210f7bac58624ef728d0f4ca7617351415354b95814f3d93c0cb791895a467f246b70fa5a94e83c9e1e2753941d230f795c3d2785c14a8a325ba6a1f458a9c5ba744ea667e2649d2ac9ec8c3eac535938991324e90ab120a9ac9e1624aa1c143e90ab1264465624cc2e1e1330b146564b74953a2630b2dd33030a358956498ab24cb19290b4ccac49562202854ccd5ef1d (by decide +kernel))
      (chk 9 4 3 4 5 15 0x0a18fb0f286163434c61e4a632ff15619c4a5155ad0caf46882d0c8f4c53a20a58d74fa4ce5a4c48f1f4bb146af4cc2c2d4e2505054a4247254dac491abcb24a663070ff988a1aac45a760a2aeab9a94e29d6226b310a0a756a2c52b53c14a696e414c99c9329a89998c2e4e29a4c8999ec04959279ec15350a0a56162d64e16e9d9acc6461634f5624ebf5272dcb3c144cd462354d267434ad6216dbaa728d12e40d356a2d4c34e9330b9485aaac970faa7045d0cb23ea7495ca42549d58853986b187a6a4c56f239287da8646a4a9d05853a5d4966a4ac53df723a6ac450c8b176fb4689592b2ed1b4d5a9475553b298c846916b507d14345a656a2d4992c47d0b13aa2d3a03a2ea647d22d7410b854685f9eeb54b9221f53a0d28d574438b15768e466464fd2f48d6e9d12243a8d165906f5594e2c5322e428e868d458aa8129929c21d724693211e41d0d628b4ecd47baba2d45aa35564884497629743aead48f1f5322bab5538438ff21d6e8b2ac47b0c9cabab511ea703f916bf21e8647a645a9f53a6d8ec0c326ae266bb2bd0f8294618d57a74b997829f234ccee339f4255233ba6562193059381fa9fd9cb22366247a7426247a74e24aa666a10b3ea548d14725f31389315391e3e89ac7525464539323ec9d7e9d11d22c8f4e91ab909529c9922d1e47429b0587a3b271638ebf48ea524764f0b3eac60609b91a667d2768d2bc42d5e9d08d22e0ab9125578519f6ae87a66b113329e0b2705e4fa98bf52791c0e0e2ce9bc8d1943c1633f8ca5e1625cbf51991c0df69f (by decide +kernel))
     )
    )
   )
   (br 91
    (br 89
     (chk 9 3 3 4 6 15 0x10f14b2d0a52461e8b0b187a74529622c4a6044a94a1ad9ac2952522aae2e2948726d160e6486b70f41d3207387a653a4963af70a38b88ba468fa2ca306964a9d9a10ea74157222c45c7422d0aa75888ec5c8110eb1508acbf51d10ea10e620c5b9d916b14c96524ab124a828874169a6d13b4590e2470f58bf4a0a4a8b88fa7e4b2864e68e4862f4b0dea58e643c8d160918ba8cb1287219d822e87213dd571d5284764a5b21e7b0a59282dd051714a9cc161e08992d8e3a214be6f246107b1c942e8b1b1c5c92a3f0522e8386539c8d221ec69085258fd2cac61e0d3393f49c9fab915b4fd43bb8b10cf233993f9dc963a8b040a44ae349053d8909a47b8ea9c36962878ce205220da914ec17f6392a2cca44a653b0309b428cd3dd2d28c40e3e838f7a7a2e9fa2d2208ec5c8b42a8d624fd292054253d1f0fe1fc8f21cfc674b496a8c4e65a10fa19b63a43dfa47d3f43c9ca1f4927e87a0e7ba0eba2933908336847cfcf79ac769e8b24e9886d2bb4f4c4fd1469fd0e3a28d2780c5d4a10619522f708381a6a40a02a30ce475ee23af72f88e9fb35418a18691d80a153216222e2e9728ba1c7419d1945ce42c549575161ccfd8bc3c23a652fa653b0b (by decide +kernel))
     (chk 9 4 3 3 5 23 0x1213dc11745ae63e20d7e6386924448bdc9693a814349ca2e41d8ea15189d08bb5a6414a3333537399460893aa96bac74dc2c3b85b046a52ac52a0d1620a58828c142152eb10ea41a96868b478296468b8384e9322649d4096c40847a16b94948e88fd8c8785c142ba909c48514347eba2e68339282fd4bd254363a692053a1231f1212d4c992a026526a3fc116b6331a9c43346a830759290680a3d0d4c925214752644ca0c9da5e8f07347a45628b16a3393a19a9902ec74d29d1012e93a9145a8c4586f08f8ba5e8fa2d2224a949211ef2538b3532204991052da92c751611d254c9c53aab5f87b2ac418de4c9471f08eced3a55946bf09194947075087b11a4e9221cd4b4be0a102851029d5faaca30ff10f074699221d4a4fc3fd1a4094a5899c4094a46a7e9ca447fb2408d22878f88325ea2e2c878691e8b53c0c2d4c785820d4a46c7d07818294b14360e8b11663c2d36bb (by decide +kernel))
    )
    (br 126
     (br 89
      (br 142
       (chk 7 3 3 2 5 12 0x01b57e912462cac41b443a6a99648b958a14a194342841c2c2a35f20e071f2670f042d0c8f22e074b4385ccd56245c8320249d07352a2115352462e93c0d46a50a34485e57e99369624d5232c8224da9913548cb2b11272ca8e169d (by decide +kernel))
       (chk 9 4 3 4 6 17 0x08c85296341282c99289f1499dc3c4caec55e1e4888f5dd2e6a2b65793f6308b52962bb96bec07f27d2aa52c68229252d059215bc1c94254c9669633b1657d87b55eb74b07fb98b15653a41858b26974f0f613a66d94acd6e8213a52d9563439a853c73589834fcd63e28ca0a6aa6d8c58b0e5fcfc9dace9d93c0c28d4a4c9414a9863077f4660733112254a34e83c91e2ba23e6a98c7d334b6b28708122a9690f93d044ce2a96a3f5933a54419672971780a72a35287d4b410699c5d1f2972751a95920c73997612a8731d161728529487a745d87387a562f351453e92b150bb8bcb4275175a66a9696da0c9d621273ece52d0ba3287b26c833e92d1f54b7926a26a6552cc4890a31f54b0125a406829c88f9a92d25b7958a55330b1224e4894e82874b9a9e4329064e422d0f4e57937d042175920cd52a6752883a168fa7a67295921225d08b539f4574fa40922a513b878de2455642d075da54aca828390f85a7419d3f48841c353e27a8399c33cfd2a4d5414e94341cc945a156214a2b41c4285352a1c83cf49ea748590b20741bca5456e1ab490d2747d1572ea8295bcac5320a0a44c9a5a772d0ca4a94f0d2764ee82324f22cea7d04b145893ce53b030c94e50193a0f0b51c8c0b1ab98ec94e432264d3ee29cc9e160bb9664ab11514fed69f13fa7c2e3e2d652a46b11ec24485588a329e57a4451a949985b245243eb26169f095588a3529321324b81aee2e4645893f03139439195393963cfc9f9634a8256c661cfd6240c47b26961628f26577177d8c90a79ea3e15f9d8955dd5d455464b030255779158925a0859a1a67170cd26c856492a28c952ec91528a54ed260f29 (by decide +kernel))
      )
      (br 92
       (chk 8 4 4 3 5 15 0x027c918b93986bec2ae2e2552f7da660ce3da2e071f24627c3923e869260627e86c8df6a70a1a06918d641c5c4fcce3e19a8b254639174a906af11797a7df621b03091919064fbed4e450ba9192219c5d94ec71078b88f85c3425e459aa3303469154b42eca1ccd4f23e16544ab22e069184b8fe459ec917dcd52a1871709f85a470d14b47c3d8a66a9e93592c0d3a246fb21b0355461891cd50d45823f039aa1aab3bc3c1f70f9aa549142ac48b87a42d03809350a3a2e6ab141891aec8b12f819ac56420c5cff9ac7c13e8ad652f8bbecce09a92b03808fb20c8b4fc5c4d48725602186c722d032553f0b47a946198e22cab0ada5c9f4584291a8b5593b1f0164d28b4eafc0d68510e8f528855886d47c2acda8f46a9e064cc5f91e618bf99c0cc72a22a3355889d5fc5e171d (by decide +kernel))
       (chk 9 5 3 3 6 18 0x014a5798658c2c0af85a649d9a87b15448d5e7d2359249c4c92b2358c3423caf22c83b0e1609539c7d2d14a4aca5f6c711d10a9a88d268214ab294bc7b474229024198cfa4787d146638692a8b0488828526a45a551d2356229592ab818912943362ec70107231f466069a883a5e479323d9ce2e21646b109320e2e1f48122c4cc5e46af7d90327c4cd23a3a3a2050787ac441c8793efb978429f562a50834350221efb4fa7586a709aa8ca71f4338855591751c0c0cea73ea7d920e251b34334715583890aab36838838c5d56cd45c0c40c9b092c0d76c93ea7c0a5930d4c85581dc8b8188baaca34f9c66a86a6426aa3858a70ff4cae21c5319aaae062ad3f1d4e842d1f61083479647da170d11e27d7661883132a7496061170b4dca7869f494845881a2c83619a84fc2e1a855885a5394c66a2073194a640dcaca52ff8ba6a091459355dc5df621a1762ebb11f50e6b0f85883106910967fc3c2529a8dec64a496155febb81ac52abf (by decide +kernel))
      )
     )
     (br 146
      (chk 9 5 3 2 5 17 0x0132a58e88ea966b2b13545d332324220e562673550e4628e5a69b272429b2973547c1423a718f833543352744d5171d3257e2c481274a187ba894f4ed164e92b7b93b939fd662c35126a8b2569d538cd066aae4e5dac422d56599354f89d9c927959770509dcae7e1439ad8e2e27238cd63f2926a2e686959294044ea532b0f736aacfea50a113a5ad74286ba6d4995115d3f9b54a28422d7e9d1512a34b4ed194eac4588b37b87bcad4331a966b1d4794d4743262e8eafc36829f0317668a1a3ebf23d3b3508fa184ad0491204c90bb8ba3a4ecd57e7f0cd1565a9c6c664859cd63b274cc0c95a863f8ab2cd1d9392309ad5d4391acdef0f009b59bde9b3f2eca58a8a7667474be325362a09559942cd151a38a38ea40d36325444fe8e9592b18d3e61a7451cf748b34bb9aac417eb5a68428fb4d1869d58ca425497d349d3dc2c68e7f9a863d2c4b5627bd1e32a526aa1b262e0e264977172421b4fea1142156bf05dafcaf29e2ecd21e1771766a54e33521e9b4cbec2be2e45e0629a94a5eaf959512ec22d4a4a8c32eebf2b0cd274a5176535f75122b5f95951a4ca46193a51a5a2752d95c8d3613a96aa7412d34d52e4f07 (by decide +kernel))
      (br 131
       (br 147
        (chk 7 3 2 2 5 11 0x04e499afc326669b04194741147334dcacc72024f589a494950427e668526536644253414dd267613a9697da6d2416283aaa724ccb564c344ecb14aa66162d54153457992156d65154d9982e6726f2d68257d4d2154f0595acc56e421625154d1fd665ccee4703 (by decide +kernel))
        (br 133
         (chk 9 3 3 3 7 16 0x04b44ea9b29049b39161f56a4293b230b97b83891a4cabd366184cc8d765189b1364cabc7d85cd64ff324a54182af2d19b454da6646bb096a657650a8d2a2bc1594cd7547572ee4d89b91bdd6612d4ad644da8a4a830d074d106cd59ca6672b08394a2a20c952b74d9692d5c8b31014092b40494a5a8359a8eae4a49926ea492d5269ab1050a565a948154daa146896a556225a6d01d65ab12ea55335917ec9146a55d82c6518b34cd64a55d8a308951932b364cb69628c5197230d672b2764b566c915912ac9295069b864ced7ea5aee671709f6495e2ed4a0bb0527229a8d28c9594abc4292aa50214a39597e6e4aac5420254ba528de8f8bcb453657154e57229452e828bc042c4fa2154b4914a58ac2408329432d4a4ba42a721494ae76579753937a5566c714963c47e5b594f8342a12e4b3ac96b45958a10a12565626e5d96d657613713ac3aed667202ecaf61d16b32b137a293f2f026efb30d1e51976b32d16ba6a57335885daaf592d407b459174f9674545412e8a57a56b2b14c89592bab8a30b5d6562995dd1426577339184faec4cd394aa8c2d54625b3b25a494e52a0fa954cacc9c85993ebb0fe97abd322653999a6d930d (by decide +kernel))
         (chk 9 4 2 3 6 18 0x040c56e7a26eaf40ca4458eb0520a2ecc98b8409932981afc45ae450d625292922f43508a5a535121ea89ed3b599212aea2a9690aa31718e5daa25fca42c4c98bacdf6175275519885ddd55127653178182be56f7051ac542bb2ca22d5e9d8571a60242ace467f082d350a22c22e6e0492f9328b41b0c41a8d620bab104ad03b89f4bb290a38ba42930a31fcd63b880d3c3bb0e8723137a1a44a50934a9290da4b52b17a8bfc1467d4ac1576252c3252fb0991edf60e2955dd0d5e2bc52a4c9f12aaf92d2954114b438b8af57d3382a46bb086a2c87d7e0a216462668b256c725f518bb0c58a2f035c92b43c4a50632441992af8ba1efb11f94c0c30e2f0d091a7c2c66743e56c728d875f53a349da66263532ee3e12d99aee56139a0cac4192d5dcce424cc6f0de8b26651aec13f6d2ee424b48b2742e58e519770d1425894a4ec3e56c38288fac426563210f6c702873345a0c52a7e42c304ac56563ec4accca590aec0f649214994aace5230c618b32c642f728c1664acb496c853238aec147415d972588b12724be1e519f6504715da2e42534c325632916a310190a6566535571865895f0f86d0e469b (by decide +kernel))
        )
       )
       (chk 9 5 2 3 6 18 0x00cd43616b52c503057a550358aac2bd374fe168b89fa2e8140d0f26a94a7df625c85a2d1ec31275aa4ca1a521227113a8ecd44ac9e06203034349508b9c6662550181a2c38a7222f3787a02c385afc48c13ec34e92b0300e4da3ed2b1e46b4fc0d868d9a85f93aab93a9c48e1e8683249f57a670d7d866c8c57962618af2fcb115e959aa7c27d625789babd3364c36169b1054351d5985fc1523618832d49baec939ee9b08f47c4156a835097e5ad2b564c92d699cd52a192f721d1f45c3449cf79aa6e9f1352d4ac99eae5351d133350af82cad4993885040a0d169d08b41a948e87f529f4439024a532a17bacc5798647d4252c6f59b1e1630c2ec5da6ca795a54504bb4cc52b0d3653b1dfe0fabb30cb50b9ab705325355064e8c89d4f6528e833e5e3e28650c85191323a8fa9d9231d45afc22c50bdc285ee93a74275ee47858294faf73facca88990f6812353a4d48d45a9e062c4b50bf03095c156a58a3c9394911656d334fd8d0108b1fd9ac98b897293274de1a1322647d4a9226724e8ba3a9d0a1a3a373890112ac93fa2e06bf02c6562648b64c3415d9ba2d5ec785a6c23e95d4418d628b2766a93a9e5ea3 (by decide +kernel))
      )
     )
    )
   )
  )

private lemma closed_5_3 : ClosedState 218 (rootR 5 3, rootB 5 3) :=
  (br 101
   (chk 9 4 3 4 6 19 0x12b43c90c44f911941a1e80b0c30d0727069485063aa06b91312a66491f4f16f3d2433b9793d49d312ab218d827a8546ae4af9592b46d662222e666a92225bc0c81899599374395f352661f606f94ae4a2e50113325c932258624c8922d724691ea91522bc8734ace331d2aa10355ac85b672c39a932648459875513b41c940aac3266da116559dcd6221555c8b74d89b25f55aea2c574ea2ea852e81d50a3daa5274668e2327549a7210a98c6d399a8b155622c305230ce23ea64b48b15f8ee2fe6a2ac3e9dd364d657258e84cc944ca14b11dc9a87b1f51b3d4642ab3b4c63629b3585a5e1953d4d51927b1b0fa3891b4d17397a642ba6eb9c963a28b350de711f4589794c8e31d88b0c1c5924d6564c8abde52b495f2181469c4a1133012aa648de3b9f63a324752b231a0c1c59255507430b14e9164b9f622af045a1d2e0f47d4993a1dc9322c4ec642333749916a93a93d0672b46862eef3f1062a42bd3b8e93ceb8388ae56a222b14c49a895c95f24e49d9432d64e8388abc2324da0c4ec9b5b6724f88ae52b0d046a8586267215c8b99385cc2c24d729ec9e562353328eb52562b2bca6b2b50d6aaf0fa54851eef694e4615c9872e56b270b12e4a91363ea76664ccbf0c242d274792757cac93871b4aa33d5ac744dc7b49c3da367250e1e54d3d2b34d4e52f8eb0e1a1064ad43435728b0b92bd162d743618faa910f9582ce832b27b0d8d893d0d2b9093d4844f552aba5f2b8ead6022a450e4281a56b913a4e459d1e1a4ce6a272b98189aac41566a2ac95a3abc121b5a4e8258ae6572708f30d524ad479396e4ac5c913034ec764b05 (by decide +kernel))
   (br 125
    (chk 8 4 3 3 6 14 0x04ac3433b3466a5a133311864ace48691f2d0e218657c36b215e61c3663358ba531b0bd4ad593261a29632918b394c1c07d4fc34b52f8e211f192764dc34b56689ab348908314b396684e52241a54bd2d4a5a2c644d5065e93a10a9d07b9aa168ca559a4d89f20d5f0d599234652f13f909194dd2f2ac99a0e8e1264da149d11e959c8b517a8f4fc340eb452557a465396694b2d5cc443882bced1e2840b328663355ab0c0e3355586750b353226a54ced624d4b11354288bcd532cd918b51364a94327d6ab904668e8327d6b451664ed63488b387b36222a4b3465352849aa3222e8c9373550b354a2cc1c53e515662c542c31428ca965325 (by decide +kernel))
    (br 92
     (chk 9 4 3 3 6 16 0x1050a9c7c7427cb182a3b0d08cc752612b548e71d52c0c5f834c14829414dca88cf2b8ea94bd5991a243254d82824fc9ca3c76562ae2e5eacc2cc932363b034781bd0b4587f49afc25893a3b2b4cd56256ab49a3c5de0a06749ad49d08730cba0b5a69a527050673caf50a10a4a97562b30499be6692892986932350a9b86896bfd2f8cc6c4760640d7a5a88d9564588330c4aaae16bf09d24e3a24d06b32f292a6c236bf13b5f93e8b8185ac6c8316b0b598b3559368f86c445e85fc0c9b092c754a5eace0211d999068b2ac13b99a4abf45c0c4d88d99d0f4e97ab386adc1334bd3b86a2c20e772588896af410e692e9624f921529265b84dd152791848e87450fa92c9e5705092d2e071159822d6a5ec444888b87a7305030c3c52ce60a4461a8561827ec6484a7987499cc1447cb44196323d3e5ac34aca46528a5565414dcae1707 (by decide +kernel))
     (br 128
      (chk 8 4 2 2 5 15 0x039a548689b3fc499331d5e96aa311b8e92566c0c0998ecec8ec6d075a89d87126e36a341d7ac316a0b75364aa5669394d57a2864dc6c2827d4d96f6321a14ba1a24ad922bf8b8214669f6831b4e49cc5c31f4ba085ad868e9ac96572720f450e252b0e0a20e852dc49d6a4a927429465bc15351332d16b310b74c59b259189fa4ea503ea3c2ae8ea928ca0aa33552cac26d4a26aa551c8c5a8a123c64ad49912ba8af64e54854a82854dc265256ae4f2b5285ea42a548d371b052d06461239aa964a136a58dade3ab3 (by decide +kernel))
      (br 131
       (chk 8 4 2 2 6 13 0x020a27d2b86ccc8311b10b82a464ea305bca51166c0c7c8f924b111277ca22b5868a166850a8a8b2169f2a60a065459194987d4f899215370d1c57ac309927aa7933274a891ca42469b2de533d1365b93185a472d0b52949594a4719010e91d168f038cc459a186b525661a4e90a8a0e2cda48b59ea844d8c63893d93a560a5ac4f92a53d5e4150f20a9f61c6c618cd30c4ace49941893cccaf106c34c53e12acd64c2c4aa1e9b09bc9ea6a382d60a4cd755e43d372b8696b086c9e0aa3a522938716f296694b1b25303052537636689998c8c19a9ba285aed23fc14a50592960b4193cae4ab3 (by decide +kernel))
       (chk 9 4 3 4 6 20 0x028a146ff4a89b1468db0e6abd09f13546d2a5a9ee222256ecd22250826a91adc0c5191f0b2669b075889f57a19b0311293a669bc456a95c745195d1871166c944a91b2dc2853592c744fc460646cb703dc452aab8592b16b95a8c17e225b92ba18bd51842a7d4313f1b262a34a8b741c2d360cf1d0899aa7c33a0c9b07741d0c549563f9260a4bd4f89f4dc6cb58b5c6e6e165b5ced3346c8dd0c9b928bfa871141a648da664d9060cd92a651120e867b0bd9c91b07f8dcdc4ec963a0fabd4fa8d8627c651020be5d2053ea109ca63174d49f4284e4ce8b5b9654153588838cfc476b6a7ccc42c2c41d0c5950b37053c938ea1e852d699338854fc6d861178dcd55e43d369d0afd6d1b8ea1e2be0d251a1439d7eb71d13299b249f0b69b0998dc3ce227c9926d0f3e826e66a321e1f53e8510a9aa666ebd2b64f95b20e061199acfc41cccadc9e1624e8ec2e6e17a4ca7d4f21e4fb342655e11f5b4dd3f2719247cc42228538a6a13e854d66f1d8dad48d8434d424df240a1424e7b6490b4183fd6d374fc459a0f64ce369f4da542763a4749b27e2214d26f3551d3f2710f15523e4e9f829872c423d6db1c166acd13e4ccc42756e9aa8e27e6ea7c763627c4fb346196e55a371d50e07251359c9359291b495321630547450e0a219379a9358e9621f28ea4b274d431a7d0b1b669252624cc3c2764b1d4dcad670d (by decide +kernel))
      )
     )
    )
   )
  )

private lemma closed_5_4 : ClosedState 218 (rootR 5 4, rootB 5 4) :=
  (br 125
   (chk 8 3 3 2 5 18 0x011e11626e37314ca22950955165625483afe3646e5e02aab39dcace29500bab34acaeb34509559c44cb12b1b1272f5790f44429eb25fc6c17e559aa75870d12b07f4d57e1435958c6c9588d8d89397abe1ab514e5796a46caf5091b86c5402a31146e6a71aba2e955584aa656a0813262e95099a561b0b0ca193314350a434851ed2a9b042c1c879ed3643d2b51e6a15e5dcb52b25b3386c444a90a04391e958fd5d470e3379ac6d6610d34886af52643a14908bd86864c4485a2a544788f0a8cf52b110af4aa64e33512a1923da560e4c897c3c9120c9342a6c46d074aa354ecd0c32bc57c9b2633557a561a176a926f3526b1b2bd6b25 (by decide +kernel))
   (chk 9 4 3 3 6 19 0x059b3461a3f0528a8d83aa2c3aa64a70ea42e8a7d6693a5a84eb343350a42e8a7d2d56731042dff2949c2befa5d54594acdfa46d0b49c49d7a4cd9ab396a0a2166f13959850636a32724cacd7b2d2065d8bb40e82272879bc2f5369317566fd98866a2c26d2710f93c1454e66cd59cac26688acd9b039ea5413d4eb0c539872782a841871b25a54e5613f1b09163e9a536a6a5cad394eace4e2372712638b0c9ca744e64e57a5413148992a3c6d3abf7e89f2cc28d1b49d7ea90829eed6af5ac94495365c45aa4a24aa395c9c28c9f4d9fa54a8f1b61895b3576136cd1921534ab250f2ee6229213e9b3e9120ce9d38c144fa148ba5a9c90f378aaaca4dd0d27648c9a3a54b56681be9e95494b557c6c4f925578836387ea4e8327e6616b3b8792713333c3c508e29f51e36c316a8ba4a08792d2a3fd0c5aa672766892c6c7122c93abd860e2a2cdcb5a544ac95372b5995908b45d76639371764fc5ca7cae660f66f2ac0e651c1d174a936c92ec22eab4aa7c4d93f378db342ae2e1431b4f90644656c32361be3e61e2e4d506254649124da8c999b8a7d5e56af1919b90726d2aa494244866cd49bab7050a366ab2b59c9330f251b34a7abc5195eb5649072bc5aa8e572729e95a4e1272d5174a9067b106b71272dd06991064ca2e2dc9b8d89f4ac4aa36b52571793a8d9a52495c444e5fa3fc9c478a499d3f1b13a8d8bea361afe170d020640d4e957fcf44cd2b317e88aabc10f0398c756a23f3d10a1d4932352b3112a90987052d60e20e950aad456a4a816297c1e7698a7eb585abc4ac2bd3715f3f958398dc2d0f5ab0d1d86858b0c7e90d041ac676fd57a541d65657ad411f2fd6e3fa247d30d6a4ac0e4acb (by decide +kernel))
  )

private lemma closed_5_5 : ClosedState 218 (rootR 5 5, rootB 5 5) :=
  (br 82
   (chk 9 4 3 3 6 17 0x11922c8ccbc619f422a548920244422e31205352ba1689669494c49da624fd3c9493ea0a169c86f20c79216913366292c1c9493f19092d9e8288a252ab3031d1a659188aa2f3529e8393e20f3143d65114a91117b1f29298a4b3597ae4444fd1f6323f47d8087ea2d2a4485899a7e8fb191758a99a273318da224c498ce51927dfa9510e66a25015981359d9166d1f4419d62222c5b8daf47f94d639178d8083554a90e6d121aa9d44387f589f6231509f44483c2d2a26a835889f1198bc065efd5c82a572a2c544ab349d915909350959aacc61c659a0649fd673b58c5c3e92a3f563290fd5c9372f9284662ecd136468ff1509ac5d9a2562b1b0c34096294937250838ac2d428f23624297c4455451482bd888872c6371513b2511b31eae5890e4065e92bf5721664d8fe54a1cb10a7989612730744572fd0fd97963253e8fd08dcd4fd42d66cd448045ac6927da6c5426c26cd62b1b048a463fb366a4dc95428512fb98c33e8ab4a9120f2c74d8a9085a554b4862b070bb43d2a44bf421c89136957ec0443840676a5bf52b25598cd25b1526292a6b5312566cbc96a2a97a6a80c2c90a4a2ccc78aa6d4299 (by decide +kernel))
   (br 94
    (br 92
     (chk 9 4 3 3 5 18 0x00bf8fcd52d0a8d3c5fc0443ec74909f24563619aa324d465254329354ad8e5b1719a33427e9e8ca54ce136cd254b142c8c4398614d3e17e9f338a7cb4969d424ce23c822f4ba7c65221034ea0c8b2327332814d3e8324c9b3acd417f0b908aacd63e18e562b647342c1d5427cb323d3e320958530b2c922974da54aa955c39214ac54aa8b8cce8e9084869f638b826d07632cc4fcce3f453d841d0c53a8a8accc9515220d2a4db1c163479a94b8ba4230b354fe57030834aa5d1e26a29a9e42c9b0fb1faaa0c3e84dd8edaaaa4422d7e4dc3c9a8aaa1b354552b2b42c449a85469f018b845d3c9b91a3210f52d039d903a7d542ab51819479995f3512d434a34588cbc3fd11a3888d15154f9459584acb453952514954dcac121a29762e51622918914aa7d8e29c4294588c344c646fd8189507112afdb1a7c216acd14e32b57a1f070852561a0eb4f2565a8a92b26e6a1312552f86a5b65046a569e50e6315006abf19ec6c3aca6295cd62e2028512afd4b4acc55359180ce9322e6a851869a9168f10a47a6dff1b (by decide +kernel))
     (chk 9 5 3 2 6 15 0x041c710be2a446e6a9f0e69338c6421f17336930d0b118c937fa544452f45a364444fa2c958392e9b1177e8ff26e370125a257032eb2345c87cbd0a48e2a48e6a4bc8f1fb2380895ad495a468ba5e854d48684ca42c93f64688a5408d42c8e37011163f64615b38cd49b31245a829588d8d9a15e8ccd4579154d5871722f2312a8c85f1368b232cd4b64621e530710319a4cc6c50d1949c5e1a43461a64435014ad33239acbc27d2a25447e033591bf66221aaf21ac326c86a0650d9a20d360838692b2b57c1c6684dcbccd9192afd1470712be5ec9868551f53f1122227e8e95c668a4b496992950e31910a90a32045a164698c062a2665a2c4994ad199ac6c23e33117fa9c96a4610d66aeca5a1a1c52aaf858cd26c8ba5291abc15f498aa4457a563248c669c49686f06748a8a98abe52434cd8b827eb33191a5430e4648cbf9a90a4ac045165291c65fa09b4a88b8a853a566b3122aa884dd2b317e8fd4c63213e4acde6b2319a618cd7ec5e3626c9a89d8591b619351f49512a90c2d5e254854dc345aa6a4887b2d59a12aaf12b350e2b59d8a89174713ebba2c6622b3 (by decide +kernel))
    )
    (br 90
     (chk 9 4 3 4 5 17 0x02849f0d0bf86c5c5dc2d1524a4940f73f97c353d2753243531263238d91b35050d653586a4ab114b8c8369c423d3da2a04b192ca44f9065da2a50c5dd153592c4422e623256624b295088b4a8b308740a432527e9ba5e2c64ee7ec991c359642c91a2c205238692acb2528b92a85acd322aa514ee25d164ac344d4fe859258cacc8ca9e22af1528d92a8694d1d4a69f450c1b4eb35ae9434669a0baa69f68b251193d90a215064f853d3a57a2c3590e1a526a927ceb0d88ae4888bb8d8a1a544c8a74391958c6d119f89ecfcaf05da1d1a58d854d252a6c1c5cc46420bf88ae5318bbfc2eec62545592a2a30dac9fe8f236364d50b11b47a9d9223c8511e42a85620713ea2c25c3492e8545ae449acc42a9c4957e8126a2cc8a4953d0a5914f7193489aa4ac2acd029588931223254341fc7fa163fcd57649a549285da3c971dc48cce8b1ec839a87faec49c3c833f834642cd61b2f85a8532cd (by decide +kernel))
     (br 102
      (chk 9 4 3 3 6 18 0x04abf4852e4495424d80bb50d8e4b1747848a828ba16957e833ae517272852064d9124aa7afd46cd411f255592520e8ba16955988ba3cfd1ec9aa354ec912d46a324d8858393545d0d4f5197e935166913241ddfb63166539432392ac44d5665396231d1b4bca3a736512b4b58e29cbf8196621422c6a75c28274ea5d9074f26ca8ae32b8684ad0a48ac6db35083428ba11521434eb455c9352c67a0eb5d0ab274ea07547ae563358c8a3acc38d8c2ac6922d0a2573b22d3ab9083a39668cac6b10e28c8999921c6c6739aa444087b58a6e4a1255fd944be72a8a7ac293d9281ed23474e68b19119968a2ce4af86c2c22bf4a292f0595f9ee6a1fc12653ddcf6a0a5f359e859a77351fc428f69b92b2448d2b5989daac2caccaf928b29639aacc4d97f25c2a0425e7142c4868aa7a76859370d5585592b4d89b8c9ed72754ac4410245c5c3fe6a889177e93645e16955590d1b422e36a42c7929110f7351f4771175666a6d869c413641c8cff638da8907f9dcce26d925f837a4d5e955383691a2470d0ce8b40caa045e24a72ac352197cd4339068511a10f90cc53d97a5450e6a3f850e6b0d4d921257351767f8bc954299 (by decide +kernel))
      (chk 9 6 4 3 5 16 0x00798390729e46c92421272b5490b558b30baa93481572b3daa4ea03da5cbb3531c3d9fd3e1bc639d51b215364649721443c862ce7e32c8f43d167f085a5cf646d151167b3f90b4f041a5e229b5885d5642c5973546ae44c49f91865977230e2b325e46aa532232b98889f93f43d973b58abc10f0d4a5176489f2a4b1658348eb112648d20e8cac52a4449ac94b1080d154e58a35860fa1f5362cc2fe6a3aa6d2a990876189565a36624346d2a44b97425d0730661d3d062066d48ac42ed0e22a9f4e48a4b44193eb68878cd144193f352e91926d352222148a2e8574db1108ba0cf68ac366b4f58a544362a4a8549152553f4f2ba438592b2a94a99427e5e8921a4aaba9b9aa3572fd0b117f1126e40edb358696508b3d93627c8b27295a6cea535391d50b112562672f3d8bf1ed1922cd42aa9521622a688327d612ae3d9164f95548ac66a08b2293f3546bf57209157cd41074f5029557962b32aa9a92516129937355891ab916232e229a9114be0687888a465b66acb12588a6ab35788549491d949687f1bc9b9c9034282fe5697cfd03aa87550c9b1793ad554d92c448d1031d57e24a96c45234ad1743d6246cd5730d9d894973031125ccd4b32549f8a29e8b31673526aaf4c83eb2c9b2fd930d989fe9d (by decide +kernel))
     )
    )
   )
  )

private lemma closed_5_6 : ClosedState 218 (rootR 5 6, rootB 5 6) :=
  (br 101
   (chk 8 3 3 4 5 15 0x119405252824384ea44fa2a6022aa43a76331d20a9493f8e8444ca9d8c8a380b0c1c47528cc38e8a346894c95354ecc44953a232273352163a9d58845a744b93524f395253b25829351631d06545c151a88ae48ca46889351169a85d48e4b0502b115ca549e94ea7819158d3c24562a79ea544a953310bf2a44592ab1a7ae6064741d53a5892710f53ca52b038cbfc11aa9948a9255055ca62236030b13a139a7ae442b0e0a6489514e99ca42365258b0c4aae6070713a589575c92524ec92560e4c458ae44093958b0c958589526ac326661c0e230d (by decide +kernel))
   (br 95
    (chk 8 3 3 3 6 15 0x015959a5636bd0b3a4c14399294963628eada2c406b31b61c5c92837b3525948bd334c32e602254156672ee5e93ae44fb0e1a28abd2542554593c4449d2b298c8bd2ed19988910a992a74bd1722449914649d2c2e48729d16599271b1635caad0a46c29f3faacc52f0a325c99adcd57b018ec0c8d8bb0b15dae62e30c2f4b13a89491eb154d2b038cbfc292ff5ea2e45d722f43a81f53aa3998a34cc9c3289aa25321333509fb88699cc452acd14f45aaa1ed3e0f6b15dae44fa925c93f45c2f52f2741b0e1a08b1731742c74122cd26b3126e26c91aec7516bd13149e6a95041a6cca1929b4292a99012f4f8b851d8e4f355eb0e030b (by decide +kernel))
    (br 128
     (chk 8 5 2 3 5 15 0x083cbc21c8f4ad6422c97c5e3e23e22a34173a7cbe3e4792f2554b1730e173523614f4c63e45e0e8b81986bd08523cbb45a2e618ab22c4d51a5286b16e47a949f4589ac5c44c95571f81c744a89b2548b5758e27c496973b2771b30e2e2949f0a5cc60e66a7f4149c9ab0c107a093f3b528a0c959a465590aba0d9e4e61c5e06192852f4147352db4108151a651221c526828ba8cfaa509396749d1283814cf2735191f41528a29679aa2e0aa9b28b07a0a95325ea5616214bd0a9448faa510a528cdb98a528ccd44917494bd8cc0e3ab322e2943264acd17a29f2f9aae492a6ac328214a4ca6b4b14a4c9755ea6b6398935262bd10aa3a78a54d5864c53d2ae4f2301ccf74325f4f0bd9786497a46cfcf61e46547a2ca3a597314648d4b61d3e36235851c452c648955c7606a7 (by decide +kernel))
     (chk 9 5 4 3 5 15 0x02c493c444fab6c308fa7d4e156495675724a43d0aa75889f4657a27293acc2152e4f9274188555a9e22b90a9ac899cd410e8b45d2abd2259a4549558840af59226c4392b59266cd26661d540fab330cee448954da7c0f68bac52a114b146aed730b0a35286494b492bf031c64a0faa52a49d206b18c8495024e49f52a4f030ba4894a14e81264a53c94937c6d2a206950a5a0aa60fa5052aa5818a527ca2a73535ecc45292b1918627c66b0c989874112ab1276c9818c9a9c9412a4da7c4fb0d7a589930d9184ac645892b2510a8c8244fb29929492f44fa952acd12a2ae9f66892a8c94b3636af14a2673958b0e2e16391a66cd49cc3828a50834e54b3b14b2719a4c9152556264c345e83e8cf492b33952cc61619b490a54fc5c54c9f82939254338fe9f5e887a2c9e8de92c6c9b58c8c5280ff41ccd173922e9143d6221f4945c6390f45c8c9293d4fa1f1b82b0c91a4e578619752322ea54f8524b345986bd45d230b12a4688ba932524632858a0cc77fa5448c41d262e8d8284152591b1c3284aa4ab14150697c5d4abb14b23e4aa0e72928a592b5d1459c859a44a7b2ac44ee1a9888725672bd91c0d7307 (by decide +kernel))
    )
   )
  )

private lemma closed_5_7 : ClosedState 218 (rootR 5 7, rootB 5 7) :=
  (chk 9 4 3 3 6 19 0x020685af45aa171d2062068b07585a559a0ea5a92b0342c61a164aa8d7b1121e44a9e5a85e9d433447511229c516b581adc5e85c92abd96817b55a3b0ec39a8186a3a3af62b1b08ba4ec3958b52f6162f54e090a6e168b272bf22ea75b8179b1a86ab30cbd95a3d1f1165b92a42a6c20b4352d214592a61898d4d1f50c9692308f9957a4a96a8ba7c844552aa1c5c0fa69215718292a27b054756b2b51a9c2559a5a80eea6098d3d164cd4cd2858a9d3e3a47a8c98ab6c35e817b052d51d51c9e5624ecd13151af48aa562ebf8dc042560a5548f45d7a5556a236bd0bd82b34a56184c517172f41a60a668b5335864cc136a1a63535189b50d16c35e8415522856ea38bc6c5159a16a93a8c96c6c262a34accd7b0b0cd5193120aa149d861368b11e96905389054da8e372b082a548cad6428b811fa49ed114ac1552bb5f91514a14ea911e0e34323cd22b72b4e6668b49c5493693b1e0a11e8bc6cc78ab0c2a454a3e0a24228280a7a7b82aa56a52aed73070b9163194053f1f48c91f163199da472113a50cb74593154855c61cad4646e429faa602142b128c55cee2dc8745afc0ba46a4e37519629faa6331d5a829cb58085ca5b1b8fa349d02ecfab927aa195855caca128691ae63e4753d28a7d11d2e4720d53d1416195f2ba691b22c734285391f2b3482ed0f2ed34fa8d80aa493a928daaa5b53d24f55286560b55dc854308314ba0a8e0e2bd4e0b541abc2867aa393cac95c8e3e9505491a95a48b116a589165ba0d1d08d4aaee7a2a427487a396e8b5cc0e0acb (by decide +kernel))

private lemma closed_5_8 : ClosedState 218 (rootR 5 8, rootB 5 8) :=
  (br 131
   (chk 8 4 3 2 5 13 0x14d2343e9724aaa4b7192b50c314d92acd4acd2365d8a961af428c1676b53a142cd9240ad57a0a52be9530e62a7a7693af65a063a76b353592cd92c8c9092a09da0d2a30d7e5caf65b0b14d4788d8af9583590a7d1a07b50e7238a6c8d5e8aac6c2cd4e1c5872b25650d951f62e15f2b48ebb3908b45e36958bb5c861e4a2f4a548d869b246b759d8d9a02a69b7161c6c22e8f2a58657ae446b2cc7a78af15f4326c29aa95c93657aec564a526d724ad6696c2c57b2c14a58e430b14aa9958b3a1b0e8a059829586cdaa94f1b9caf4187599e8a7969599c84994a9f0b3b5ad496ce48da145ab2e8205296b41599875f54e4b2b2b29c8c34e55e2ccc3858c34e64665c864f05 (by decide +kernel))
   (chk 9 5 4 2 5 16 0x04688f12645a36995f8389128da65661168da6422c8f12f9aa4e998eafd8608d8ec6d72b50a70bf97c5d8646c2474f8da1c46c8de551626a8da658613e712153548afc50d0e488855bace3a05397ea92cd0b1d1521063da154eb75caf42974349d4e085146bd4354f230915394229c34a3ca117e4fa8cb3938b546c763648c25546c992817e3ad75225ac748d23a1168559a8c22d0a4899246d431ed7a47d1aa75bb3412bb190f2f8e821d1f1d8d88fa2d6e23ca949c2328f668cd8ec944651d8b91b9388da3244c7552a32465e917495218eadd6633421e6b1d1278ec6c8ea642431d335560ca7321d16b753a94435364145a92b5908790a2e81a94bd478334a58faac26a82af4329214d52f4157a2f61b4f45a6d6e22ecd26a8caf445e8a93c14334af8b8a4917454c66e2bd2b93ad42d5925e8c3283278284cc9d37968296864c4ef1749ca09732262f378ec6c11290b34aba7e8da4ea0c754a1329b20d7ab7598b326c48a8c1671747522b718645d1626e87a2d0a1368b5b93708b037429231b66a4f170754886540b0d461944be4e09f2acbd87354b4216371d4caf44bd9a45d2d4163624ec9262bd4ca549c97a4159a12712d465c987058d882a8d6e10d97cd5322b37d4dcb78ead57f0b025d86b94f90f215522e408936a64a14391f135618a750d0e1c4b91f51a5bcbd1610f47086a16b25f8999ec9cb78d88d112468a1a2d2e5082a9b45da2c774ca1e7f1d10e518995f92128d9249c9ca831b236b9093cae1aaf8282cd0e57cfcb195f2727f1b8ec2d6acb (by decide +kernel))
  )

private lemma closed_5_9 : ClosedState 218 (rootR 5 9, rootB 5 9) :=
  (br 101
   (chk 9 5 3 3 5 18 0x10f49c5552ba7a4eb912f21c955a84ac8d624cd252d41749fa747d9296b278881634d9fcac878b14d657234443e893ce5621475b2572f2b73f9a89390eb124e53cd64613faaa7d394d6229d61c34555160ee50a2c7d9989a90a4cafd4e0be43aba8b5c8651c45485f4bf0e14f3f1628f1c6ca8510b5532a2e7594ae5e2a4bf49d2f88a733561927143b2cbc0beb74d57e51d44135439873f4bd7f310a15f8f6172bf5b993399281d67e9726a51d1c196e628e565fc9c2866a25f3593c9450a622229a947ac99426b87aca8628699388fa469433d13f3b9163e942bf869331f43ba242ea864a870b30773aa3d3a549275083d93a694b83a8ee9d2850e21ca39d5161ac22d2e8727a95c351ab926a4585097429cee9d22d47438c3112458e250a1d7e2349722c4597eb954c656b1d04594e9d10a3893a50ad61a2c450adcaea1ab59282154f9e84ba09f42751b9390e4bad4234a94d4722a5359191d5ba2c95955566864ce7a51cb79c85ad8e8a2743993a8dad64f0d04faa51fa793d01cd54634e8755acd45053b119394149d6f255c84ba6b2f2372705991eb9172a11f64e8ea7422e8a4f55911153ce49eae69f1350ea279ed3a5ad3546cae4e2575914d4694d26b394e963236a32787c358705 (by decide +kernel))
   (br 131
    (chk 8 4 3 3 5 15 0x00fe5ba33294445ba525d63288acc409325b8958882547f93a325bca44a96f1159cf48b945588952d44f92227c954589f5dd1622b928a59888afd529387d4652752864d348c96f291164f92b111192cab791887c649dc9cb78882c5559dc64b794acd9a09d8ca4f1117658d2b22c4aaee22cd5cc9449d3e24a7f2dd626492b6188b2dc13dafdd50a5d68a4aaf5724ec8b232bb03f96e3894f3d9189d9989f938719593b92acc2ee9e17b4521454a55165164a24a9f12345d6d2b538a3ddc9c8b4855aae419ce25489d2d57212f4eed69f24f2b5fb0e230d (by decide +kernel))
    (br 134
     (chk 9 4 3 4 8 16 0x029e58db4a7053d3e3692ad493a462161629c718e841ac443a7e93ad482a6a9d08ea5683324e2a70bb1353db24e22d43cb24813fa562249d432ee2853e58cd493c753b48c2549dab89d389512748e9c64f119284ea668b0b14290f4ea9c518b9c753b25102895bb349380ba8b4ececbb9289fa62b5275062dc935384c52b0b474a4855c9d4f2f05dcbc9f1a51e49d4663cc94d63b25085266ae4397f4965e0b64794733264b51519592b55c964e2143ea654f1109d9996a1a4892d64a10e8b2254e42d32b766afc2160a53e3a16c8e97a5aa0b4f4f84fd1c2ae4f05959270a90ad4e21455cd4a9a38711fc9d2b695b364e6714e1fe8e93a7e2215611b4e99d1e2ac9f889052c4998ec9d0f9294909595727479462764d657278e91d24e09727d3b611ccae232512b5488123a95aa50a47419e4f2b51a9d7ec31764151626a9d51d861dc8724e51c870ff278e9d421c7249a356a0eeb5116b314795b0cabafc5aa4d0a0938e91d24cce2a34f91a154e167a8d144a858a749f255674f0854149529ebd4b8b34388512e8f978bd0f612e58d3d1e41cac558fe5490eb3a3a2c5f92e24e91acc49d0abf4eb0c5592e41a4e598274eb354782ab2b559d50ab508b4b9062a9565a87d1e4cd20a9d106b53d820cbd4990e559c42caa50aa7889354e42fd271d2c52309ca5f2715f82a5e5fc75262fca7a4e17587059a82a29d8ecd5628f1274fe869d838cbeba0ef3f16653d3ca1e04bf181a7db411f813ad566a27f4349e8a2fd2b29c30d5f959564af0727a8c464a22297a724761ebf2731f0ea46d7446c46aae3a21c82a6b27878ab22d06a70889a54e588226b71d44422d7f3b4ec956eb9 (by decide +kernel))
     (chk 6 4 2 2 5 9 0x030d29222bd093c45254fb345a8752d64e4442c527888eab592c744459a49ccd9284d522bd116b58ea8c1d63a13b1d5c912122ad972755e96ab7 (by decide +kernel))
    )
   )
  )

private lemma closed_5_10 : ClosedState 218 (rootR 5 10, rootB 5 10) :=
  (br 131
   (br 101
    (chk 8 4 3 2 6 11 0x13913e9cc845b89b48c99c2c95a4685ad49985ac2e468d5d92342c504a7958a786a342544ad8e56b557d141469d92846abc9cc944f87b54c4eaa6f608da6c3d733315eb58688594e9d2842a546b11360fe9326d2a0fe7b0ce935993eb91535394154c4acf64a12b6b5aabe57270b350946458a90735c94243d391ee1a1126956e5727069599420d2adcac48f0f0f187aace61b594e861692a10fa2529f22d4549d432b037cac4dcb90fb5c351ac3 (by decide +kernel))
    (chk 9 4 3 3 5 17 0x08b27c46d1f391224f8a512a2ea449f8d88d95f3985acc42d3a08599a6ec617685a05422ec4d93f1b42d511624e9132d13685ce426f0e4193e26ec733136b1cac268a7a8c83858e22054f3fa856625a9cccc58a864d93e2dc9b27e368583f9375995acc4d88ba67593daed7228e2de36b301ee1d665d9872e4bf15fc395f9093986987a9c6c0fa29e1d67234ad2f4dd8e4acd0c74cd222ded6292172959ea46962f47d4d93e07ba5abd331fc57aa49193e9b9590d05093f338684e52da4d2d5eb314f45886a2e6631caf59ae61609b3e91250b342a686286939580e68d8b96a5d858832d49ca83590b52e9272b10d535115495985cccf691ae48f92b4a90b4acf61470b26d9abf5dd1437824d170d0b145a868a4f475ac8accaeae5661e13a5487550d663643d450a187922a911663a6c4f906514c746c7150c2d664452527c5352da2cac244b7c2d1f39071246c69c95f14aa995846922a2cac47a7c2c55945ce616c7246ac8672b28f4f81170d47a7b599c95b15f50d5b34a2e571b2729b8a9998a99588526e870f054d651a0a12ea8a8d47aed72c314104e9370d99a830b51843ca32757a54c344fa85862dc6188128e6e538e2cd274952169c83dce52b51523256af5384de730b2731b2e2a2a172b61847a9b395156a535512a345155a9ce6670d1234d8b1a7e361635e6b3332bcb52b28d98e57b0c244af4ad06573d5992b09d54b0c155546a7398d8324a52be735513a4e65b410c7d3555b192b3319da684d9879d2972dafcf656b39283cb1c639ec548b60aa4da558e27a7f4e94124a7f9685aa4ab59ed5e08d3da5ac761cac18ec34dc8c31e662c3392832b5990d25ac761c2c9c89296eacce61a2d54127b2517ec395c6d7327 (by decide +kernel))
   )
   (chk 7 4 3 3 5 12 0x12b06f2757341172b523a2e42f6724fb0c45a6d7e22e93c749526e8ba7d664744d96645d76b90725e8acc749f5f89f59b0d1e4dd2724f1d0a7ab33766857cac9b1ce4e2263b391379ca5e49c97ccc8b4d9374bd1b49d86bf5188b2ac8726c15b33a759a22d36b326626cb38e89ca2d06b95b9371393ec9c51491c9d720ea2af45aecad5eb523a476364fa565344fd84267632be9b2b167399392b97b0d970d (by decide +kernel))
  )

private lemma closed_5_11 : ClosedState 218 (rootR 5 11, rootB 5 11) :=
  (br 101
   (chk 7 4 2 2 4 13 0x08d916468508fab324295a22955783ac457228a1534d93cac99c864ab51253e8af5a8b595eb51875916ab2a5aa28b2b0c95ac84ceca952d64f235893327493c8c5aabd924ec051d6ecf3b4be4a9cc9c49e4b3301e4f7455d822e7692d8d5e2fcb92be4e9508b9996b61877578b90952cec6af93ad6230d (by decide +kernel))
   (br 92
    (chk 8 4 4 4 5 14 0x0272695049f12a0fe2e9ed9a5345d93cac4a892b3425916859192b2570d4562eb11274aa2a2421fd2726e1a854b445a564615f451fcb74662ebd12549e2248c48ceb651622148b63a4f451170ea8fa2cb44ed2b88c557a21e4353a4f8bb115ab0c5b8a2ccc10abd4468ab366826cb1a22a92bd7b450c7baa568513322d062153695869115a89f16b2b8ac2c07d8b974f61063c9ee2242d2307d23d3e23d36266599ed2b112359a0da25725548858ba7b4a8a986c456abb16e4864a03eac51f2b8a9151628f6188f12b4790b1585976a5 (by decide +kernel))
    (br 89
     (chk 9 4 3 3 6 15 0x05251709c9654c95f318587d1bd11095c8e62991ed3642d1148e4e950a6c2e6261a4e4ce7719088913192854a2670b2168cc5c126b2a4c8d114a82050b290855894a4b5294ad24284baa56533112b19091a562f11a288c99238a54850855148150a32147234ad2b291214ad194ac467acd1270a198c2e52295298ca223243fa33292868cc467ab512745d0b5e8a345c95c2c9917642a6ea9529432bd27445170c922e630b25685a22b51759d927152459754617a990ba4852b4cc2c11c831be1642c7d54c5e62a54a84296e8b9498590b4aa95421025baf4a52ea5e9675aca633151861776b0b766a6252c6c58e36466673ba4854ad429536cd958cd1772112a4567629ab5095a8b364f2b8882a56a5b8c4e1d9b1b0b5545532b8b9190a951a94c3296a7a8a959490819494a38d4cc327cb14d96e292b113ba4d1d398cb3647251215a9364ad272565793669085939369f24e8c936c35e8539168530c9b05b936cdb2c94955883893692a54b5648b51029196530c47d02af41866a57234f8cd26c995daf5590836184cd06856692ab11655f453e3696c9d2a27299a559a5789088998ae2cd5ab261603fd657a64a8c27eca215255890b10bbead52564b342fd7a31d1b58b0e2e19292a549d13e4d9164e49f85840a5485ad5762549da4ea8ad44dc9656cd1274f84fa54b5494cd49e5655c49d2b4f2aa93ad616af0e26765631caf0e28b2329d419274fb0e230d (by decide +kernel))
     (chk 7 4 3 2 6 12 0x026ccd494435315bc5c4c96a8a915286628ca4a051c9e4b2b24a1528ba28a393c362211b86a4aa9020e1a96a2e67198bb0c28b31223191172aa9b907336493388c359a16f3113e959214ae8acd26315088895275933351888a633345c35361462627d5ecb44597b1517a58afa5194588c3498a1b2709f86c6d870b00ea9986892a549f8bb248da664f6568ba4b2904fd163213b51a54b58693392c459abb (by decide +kernel))
    )
   )
  )

private lemma closed_5_13 : ClosedState 218 (rootR 5 13, rootB 5 13) :=
  (br 101
   (chk 7 4 2 2 5 11 0x02625485caa6322362ab5222988476aaaf4e85f8af2721ed6051afe4e589355ca56661dca113f2763a3a84e4929546ae44c84b945aecaca4a5f19408b148495cbcee27335257114aabd6a15240afc4ad3f2f1399f9674fa1c4b89f8da5699cdc8e885b6859c74ca2b33595c9c8d8af2322057e43a5c222975f9632b9f825e7f2b9789a9592cf35a687f28e232b93ad5870d (by decide +kernel))
   (chk 9 6 3 3 7 18 0x012b11262095668b75ca2c8d946c39a939272b7a2af48d845a36a32dd9ab52362e4b55bc540f651af423ca3aa8fab58885e9d4b55bc745897a2b27108b66a4e95648af1927319a839a88cad5358e84aac4578f62c59b352f416b593366a4d4795e9629f15e4d59abb0ce2c59a4d57a21ccd28d375ac742544cc9d3624e8ba548966b263604cabd4617d364599432a6661936850a39b8af30c7d93a749a83ea749b27d0acd17f083bed650e1599babd460811f66ea3668bed64cd93ad41f53231c6393942cfc565473766827caf39d3c9595eb54ce4e9588890a6490a6c9d0834293608b33c753a44b356e11641ad4bb0bd29a6e59c4ca5c42cdd278889549c42cde365b84fa148ba3613595a9f6d23ea7a571129f2f46e4e9505bce64e831399391b272aac9d6f3751b342f40fa9d10e4e9bccc8b5191e0d27d11143a2d0a4cd3112a4326e2ed2a41a1c25a1e6232b51c9d322648b20d6e9b04c91f370454c90a10b4323d2b9bcfc4b89723e6f278880a92653a5e91e7f8e93f378d827e23374bc50e2f1b0379bc9d46c35f8acad445499cd52ab10b1d656b1d26abd1165e8bf2ac2f4c29b2ce3a8503d8ea955d897086559668da144b9ed1627459d2f45cd495916b2a545eac693847e0e6eb38bbd3d671f65f4599825c874bd274ea1586106b310685156755ac441232ce7e1674dafc55d0d3799a2d178e823536bd41add730d (by decide +kernel))
  )

private lemma closed_6_1 : ClosedState 218 (rootR 6 1, rootB 6 1) :=
  (br 125
   (br 99
    (chk 9 4 3 4 6 15 0x053459a9a326921574717262c5caaa6f0b9fa462945c98b1748e56fd0ad6482154a3eacdf243d590954c97a91d05fb311014c62624f3187cf44a927528ad2f45595a59d062610252cfc2955a509412f52b2785827f0b5354aad28429aa550aa3498b87b22ea489520549aca26a562cb414b3fa282467f0b1c49996a562167a2ac7eab4b34a8469234acb44f51a2cd2b2b0b6a056196896a5656a5628bd5cc442aca14a8ab2ccaf4fd4d9394123464d56862546484fcaf80c2d4ab307f42d921c4446c2989d532153a19fc9f95721d5f0b52ab451ae68a10e38ab4a11668081bd174fd5e992c444a955a5349550c2e5b21090cf53148d5621e8ba953d1318b92b88a16955991148c4ae2287a2e91a3408d93c2d4996a1e26f6188a958a0812667b21014cb69298c5c13f636db2198a570b50973350909ed124855a4c9274a8c916d9f8ad8ba1f471614855aa548d6207b9390f62a94185569427f43e4eb1a681fe4e9507f9f8b98ba1eb108921e8ba466d1132156a6682132a2ab4264ab11751e269d9fd5a5cd0c1027b52b1622324994ac254aba394749e7a58e670f18a4aa765cc466b25 (by decide +kernel))
    (chk 8 5 2 2 6 16 0x04949a8bd98a273f2ee9a888a6aa54a8a58792d0950674acd63e23f3552b15f22947ca2444a3c234891752552808a8133a94b1509dc928453e488a9a90a4a7752ab62e5eabc96a425e85c94c90a266aff0e250972294c94a890816d329598827a667aad7c8ad2642966262cb62e484b19297b0726a809359283f8928f6a53babd8a24f357c97ac31621174aaf42b432a262e224ee42c9543a955e2f492ac492a960e28531223251354964e495358b892a6a44c5d0f4b89387f8bb148f24e9aa168952925106a550abc49d0b4b838c2d5f0761acc4d5075791e1114bc3c988eeaf558ff41d1643d112acb15993518a27b219a92d13d4a933358fabc4c53d4c8994bc1df2cb (by decide +kernel))
   )
   (br 128
    (chk 9 4 4 3 6 18 0x03fb1c2ca7c225215b95e9d2d413d45a5c895b93e18f0b26244adceab905b93ecb81a42122b72bd029b0ab49e4a4296aa104fa5c918ef035b98e13ec72d4da2acac92e44ade42ad02270b174295d9287e89a368594e942388b70ff85284ab2508bd056e03b8a69ee164b690b7c29352250a1444ad502b3040abc9722d336581553a9f1272dd2526d3eb99092724a83aec2056aab020e6f90abe4e7bb0c205220ab7b8de8dc944289d2e90740a2e7e90add661563e88f61acc48d71484fa116915bae499a4a5d9022572312b9facd5661a858f0511f14f91c151d6596a13a8eadc4756eb920a4e8a693334c15729f9088eb2c224b98eadd078191d3162e514c54aa349391f51606638aca8aa4ce62e54440ec640ef34d12763e664a44c93c6c2260a2be9b2113763a4f1d1fa10bc2a848949c286a89fcaf49d8f2b8ec5c269422a33f4ac25751073852692b44c741ed2ba8b0b4d408c72dc83a2e50d36432511d44976b5598a88599850a2e211ea68a70ac736c7446e932d059d654d50c2bd6d30d162f2118e14643255689cd152aa5136097a9a172140d160671709592c1c5068627f41988fa20d1e1dc8f97c4c17190a8313a288b1f65b0b638a0a152512145d254b9365dad424e9bb0c45d952bd134590a5a49c9b92a944954122f2714196c2d8e9559b24829228592a4c5fa4281bcbf2320a4cd0a0d28545a5c216429ec1d175b88b2ecc309740976b523aa5058d27c2c75078ba148ba5566bd (by decide +kernel))
    (br 131
     (br 92
      (chk 7 4 2 2 5 12 0x04cc42c5191ab78bd145b68ab127e1f51fa793f9996a48411a9f5d96f17b6890a7c5baf45e8b74293327d8a4aa2c2428d4f9767d20690ad67b11090db666266c74fd45222576c33916d5a8add366721075236bf494f847b1ca4a3e50e428b5b893a167d23c288c247ca1c8516b75ec1431c3e8454ab16224d8a329a90a7427cc728c156e09098d971109f2cc8bc2a928badc4f89f3685545a9290a6d6325 (by decide +kernel))
      (br 98
       (chk 9 4 4 3 5 17 0x008d26edab716e45d2344a7c22646952260a1c4d124a91b171e492b0845d0e72a511630e4e8f85d8de7d4cc8fad446adcc31237ca96c31109f4684da34414085b96522528a54a9912549ca94adaa8f92549198a472911a4cd6e61899be42b667234ac81ad49996ab730e2232cbb2ba8b2d445adc9ba262bb038790f7cb0e533d27e1969f31caf958c710b9b9972716a63c8c2bd872b9c88d13e20a0491034be6735594c1410baeadd162275d252816184fc447d0569be23330aaa47294f84aa2d4b5d638af2cc4a8d244a8c518f62555e43aec569114c40c25b439ff375d9669f0469662208d88966da988a511b6d40adc2ee9e9884faee6e26e9fadb0e2e4445654d8ba66a513e57b0e572d0814795e19d170b26f2d4a10d216637a74b56b50222e5aaec814ac442062291c153e0c7b7a5ad68a7d362e26cc70feb327eaec5e52810f263c156e067b7cfd2b176a5c5c23c619bcd24c529103458de6d488958f68b2623588a9126c5da1cf21b4912ec2ed22c750d741ad6e1ec8f619362449b1e576415122566745d428117622ebb94a554b25 (by decide +kernel))
       (chk 9 5 3 3 5 17 0x0242b3122a681f345274eaaf3e81756e4293a22ed8ce42dd0b8bd154af922ec909f488855ea52649f567311218289f26440857a7e2327090c448158890a7e0a9b3e91126c5d922c9136187054e912b712726cfa9f14d324b2a489f938bb4dac42de422ec63a8e49d2ba4aa34d40a95672515f4da163e493885be6629924f25579114956a4b48f22ec727c3d8d23189f4da16bd10b5262ea52224dc9566951652d6522c65a15e22d62c725690a7c48ea34982898a7c918bb2bd029b103279285320a4959649d2d49586810f661a9242c4f98e7f255279687f1374d4a64aa525a459868b8cb1ed2b1769b306958f64fc9e4ab159a842dcc8a66a52c49994858d649395126d275294f45d624cc58c5cb55bca69207f42c1852abb528a1a55325bca662888c90b722e31cbb4cbe4b2a9b213fa95451620ee98be543083459661fc5d1e4897c88fa2d3eb716e9b49d4b49030ca4ea25ea3c2cb753d6208f3eb1d92112b71849088f9e4897ca2d4a14a3a89fc2c3a9dd8e4fc844189a3c83fd5cbb3abe5335505792e8b1171703fa2cf244b1d4a4a42edf3314c86f265929596821516b710327d6a136714a943196a7c9cb7948bb7ca64999322d56ec928a45955516664cac67a1112258e5ad11939362441b4948e4c244a7d6ea506d26ea2243792ecc788892991421f43e914b214ab2d44196de2273f5162e2465ab749e9208bb2a9aa2932b707f6396f2790ac44c92f52495939032cc9b5bb264aad (by decide +kernel))
      )
     )
     (br 98
      (chk 9 5 3 3 5 16 0x018e1dd495996948cb31dca0a24a4a823bd3c2ced3279a84e926274eeb304f505494fa260b0f0ccc0cc712b48d3a5940814e1e938f73da741ecb2274d2919a9350b37b95e694ac443de0621c8d254d28e243a3c4d56aaf7c88f28325599371378788d93a067d1369392757c953322d3e11e45d2af93fc948ada25234c66a0deaf598af7c89527e59a467cd3c9a9f2898ba7d765047f10537905929168913687c8d311338288d2b491ad65248c891230592c0c81a5a26c2ca76521229f24e9d86f28eff4182941051cca87250f749c40a6ca3928a1d05173588acc2ecab87a229e8274bb6182856b075d1fa8299453e0b414589f263412064fa6244984506868b28c98a76665852908f2993644cd56af911a44a621b4893b84fa05667cc5d6e13e85891aa6a2cc535818599f283a7adc28a41a07351433294320eaef95bccc4692d4d5114588b29eb38589527c7ea6a96a22775dc5c45c914f89f08981a4416d230519134ca4033d85229f9ac44a9c5d6f2552c7c1114aca4a56a593b0c23c96a4a4db0e22f75982963e6727a5288940c9c9e9312633d61bddf211247abc2248b529561f34f22438c4424a7b4e916b35783f5f220622af47b0e2e045d3e7a92c44a09275258645c152913a1fa9b4495a14b23e7a9d1768da6ca3619395156a498a2cc47b85599e364167f1f24d16f9112a08a2c9d79888bcc465a2b52d94a6210256c452992c5d6e1fe4690a45912a32b41166d8292509ed94d23ac452a22d1a28d5aab0799889fce60a94882cb52b4a69e53e5e4c42b68b290f920af3118b92f92a958f13 (by decide +kernel))
      (br 101
       (br 146
        (chk 9 3 4 3 6 15 0x007f50566b1137291371d09f93a467b84f9564cc9d8f0511d598c729a2cd624cc864e1029f4dc3c09fa863b0f4087d2ac40a860a0a0cfe261ee1ec718eaf58bf40a1cdc7529535ee2258e15193b1c939276163af7b5827cab7eb1e470327e4fd037b858ace1e2ce3e4f81633f59bdc9727cfa4a823c9981e148127c27d5a4cb1c27d66af18e579669515a5a92a97938a1bdc2ad0f2be7e7b48c974dc4403f9bc9387a253e156f7093acd3e0b3618c194d3f3d26d4214c5ab0d130f40859a749489f40a841124ec3d3e63ae60a244164319a53e958890f0f7034ac57a2427e1e8895e954ccd443c9f598da2c50326d0a26a7927d032068fa2d3a11613eb348e0689a1eb148832823aba9163849916b38987f87943106458fe43acd2381842ace42b1103228da1b53190a655a2d40da9aace1e819031d0908d44f2de9f878a193598d04a1c7606990994f8512049981a920812670b2790c1512b7 (by decide +kernel))
        (chk 9 4 3 3 6 14 0x091adc4584c89bcf69f1d505119f84cd0c7d28646c70c72dd0f23d628888b102a12b43dd16285873d8e8c749c63a46a182856aad6ab3035a14915b95e1164c8fb3d0b750c93aac755af91fa2bc94cf56a07b9ec452327af94ca543a875264b3a0a52136910c7a29667d04cc74eaad7c83e52357a652b311219a9038e9f20b77ca153e19bb4a47034b5210855b95ef94c84f53f2313d4ca244fa5c4fa6a55acd4216a9a8b716f2345c0c7b834a2d6e58acc415333792341497458893ea7d7213f4f63a94c0c3dcb78e8559624cd567a57a5af90b5245f258acc2dcb116e753feaaa2a229f568b54f488a047516a7b8b557a5af9095a5cf95aa344d61e5792e968811b4973e4fa4d6669f246089d7d3543d5f3d7c8af27c90ab512994a856cf41124c9fb03132f93ad541bc30a7df22ad1a2272d4ca5494d148e972282b74592b15e0afb5954a2892b2954ccd6631f (by decide +kernel))
       )
       (chk 7 5 2 3 5 12 0x022c1dd5f171173fd16b112110a575fa85a2d1749562c718e2148959847e8a2167b111669b87fcfe7b1d1418ecc45567aa2abb2123f05458889a5052bab114558d2448c971b56225e0ac72232192812345a751d3488b58c962eb7 (by decide +kernel))
      )
     )
    )
   )
  )

private lemma closed_6_2 : ClosedState 218 (rootR 6 2, rootB 6 2) :=
  (br 127
   (chk 9 4 2 2 5 17 0x02533f2a689c1d2365adc16e83162bb65cd442c8d9fb2b24294c1cbf0429847d46912a7034c860e29d128f26a256fd2430746a8421e94a9dfa9088f06797a369ba866a9961850529469054eb0c83ac444a644e90a225291f5414687d58891a7f274cc8448d1946d16539121129d619333565a7c3ed7e26501324468ce0e28f5da02a1618315334ae0e14ea17e89f8a7ad89da4ca52b4b5358db0d3f17011b82cd52936a9d8616a53a349127cad26596116132a70a79a89bcd652a136b0c50e521873536932cb9f84f91a4cb2ca0890adc1a66b1b8288dc8532c3325121fa5b8b73f53ec30d64584d54e8d08d53a7d8a29cb13eb2e470311e20d6e7e84f9660e2253f41c2430f4062eaf22e9711e42a6e83a7d4213247adc5b947031322348b20c995ba7c3164648e06ab2421f64627e0eb165827d018dc5c45d867da5c7da43075fa040a09b5972355a545b99232cc92dd225c8c956850b0cad12950d26cb2de7e42d13142c30fa4b69aa30c95592d2931948562ad0ad2e626b74b8c315ac944846a167da8c2528d1ed4ebb14f20652a49298b92790ac44ec7f89aba15abb8badc3251a20a46c4c46a5b174854244b0e0ec7 (by decide +kernel))
   (br 130
    (chk 8 4 3 2 5 12 0x0a7061a3c48ade4ab323624c92c0c22f0b46d22b35b853e368f91b8b91b92acd560b381add076389b11aa72fc287354e6164dacc5f94e0514182e9953a892c566b709ba5a274a19cc6e1a29c9b63c1c143354fa0646d2d2373986a6586f70a727c928ceb787893925a6add1229c92adc5bc9d6649d2511a4e98a93a9c5be5e9b93793ade462562dcc3ada5c8912643c40a3d561fd0f61842ac428a24815bacdee2428b24662923225329f08962acc186af29e1a6389d5992948485d1c90a6692c8c1564a208fa814fac42ce93a7e46276c313f2386842c958e1169d29c93a369f59ade0ecb (by decide +kernel))
    (chk 9 6 3 3 5 16 0x02069aa348ba8232d6b292064fa1a04fcd491a366d98c0c40e4f0d65a6495a068b89d284a3062b2e0663a3423ca18793e2848dace56146fb1f68f18e4fa9cfd46c5e6a4342dd0f435965fc0c3a87d4f85594d8da7d4e898a70a140c3c750adcd54ebb7dc5d322cc9b99659977031672b206c710210b5fa7def1794b0c5da1e16e40c5b9664b0f41d6608199d670f53828cad83b1cf71277ba561f72724d8e4fb2c2dcfb6192f2dd8e1eeb331c9f65c645085993ecb22ec72c87d1fad684de669a59285032913720e2e8e6568fa462b44c95a97bec3d9025998e4fb2e5b0d04b841add66f76195b28537639035c810ea7a1efb59936f72bc9f8fb59b1c9f265973585ac4989661264a89151acc1c5fa51a9c42d6621d46ad8b859ab429298a87035b82456eb38dafc5b88dcd44fadd4e2dd66c3143272ad22e1e61a9a92b1b5fa0e2fc46d7ead2264ac1c8b88194add670b7b9392ac8fa8c12a318f6ad2ad8e9b1279889fa632786afc2bdfa4ed4607b98a560eb32b22fcb3a485f54d5057f4310728d7e59c2ca7282a698f27149a6a366206d97cc47e9032553251a9cb39a84092ab3224a1a4f4d17ecf8b12556644cd64b177d84d4b35389f20e4a562b37bb0e46c9 (by decide +kernel))
   )
  )

private lemma closed_6_3 : ClosedState 218 (rootR 6 3, rootB 6 3) :=
  (br 101
   (br 124
    (chk 8 5 2 2 5 17 0x0264b509b4d54e14e29d0eaa99453936855b81149b38a56851d55626ca724421d3643c488ea9b6185ba154e652160ef39445367d588811368506942885409644c5867d5a887b1c2264f87a8a8e922b711d4ad0522a9caf14e2c345589f4b54cc342651d89847d06992356e9a81062f5ba1426a8528a467a89122122a71f5620a221d338691f8ea52b7428ea42c4ce1a53d334c62695926a71d5562ad32098ade3a995aab4a3a360974493f46c3c835b90d1a41051e810b52059d95a724c6268d55889cc44c50f0d0a73caad5ac52762573581829ca890e07357f8b1a673d2b6221273126226c8d88cf626968bf26aa72d6b515b3325e85a4e1a95 (by decide +kernel))
    (chk 9 4 2 4 6 18 0x026a6d19c4d4da7f868ad284369429363cfc5798f0712d476aa1f68a2866ab318a9aa4a1225895b33494f611692a6c99838b529c44e3b25277330913890e4e9ec4ec8b4e4515174799c1c13b333a9321ec9140a5e1a13645850d2faead4c52333516333a5f2536cfca2a7a9486295b3d97820522c592c1e0612e6508b6288b51e4a9d086a450f51e4a9aac445a4a8106592ab56627e49ad4990489be661d4ad22532c709936836a66622666d8cc0c87ace16b712f42c85b1e0e4990b5987b22c99c1c83b1c404834589d2c54eb302051299a5f1d92c0d6e09995897cccee9708129d1e87947a783496b538facd5705092a326f51d0b48826513251171914d8ca6a92a5f318e844d353180840c1c585394c4da4bcd4136591c5024593a509320cab129c99284da1133d89b48a049a942994b89127438a6a99496631d1020ab3da053a2749cc1d6227e3f90eb125c43a9cab48841922714cc44268ee4e50f83c161a21a50ac4273730fe4890b19328875093d12750c943fa1e579230d0ff0140c748e826b166a585832ac9a96b191394e8a39fd22c505fa3a3b259f89d4755e24ac509d2058b3587c4487a3a2bc57ccb0f86a0e80c1566c31558ea6a14f193d8994488cadc22c1b56aab30c458da9aac6333f08d538b7ad55661d36064b446894a6a8d53c652aff (by decide +kernel))
   )
   (br 97
    (br 76
     (chk 7 3 2 2 4 11 0x02c31145c31c9ac34bd88a2e7110f8ba241f28bc4cfb4488526ca2c1d1b4c44d6726493e41cf613e4ec151d53a261a43c8922c8ec0c9f2220318454e6d44c364abf04e63a27c7782c961a83892cd42062f0f20df6a1 (by decide +kernel))
     (chk 9 4 2 3 6 17 0x0606869b94e8cc3cb0a7a8c9364087cd7cbd4166e9f13186a32bf04f94f0d7c91ac50a74962efb0b30acc6eaa52a5b0109cc9c9b4cd670d2b697a4f2507b86b160a26caf1369f122224e2bf12e2d5365394a2af3729d3ec57c8989f3451398296217f375ec342bd664d8f94c5195f9427185c1c368f62cc9aa749126ca7388af43c9f0716397a15f2314b2d09fd1ebb2506e17b1724d0b3559bec25c599766a4e83dcd57a5a8272bda2a15252bab53eafe322443249b1ece220d1d4e50a2744d93f8e906852f83f06b2aefea1cfc26e6e559f6670b6a1a0c329ecfe1f5075793eb312229c246f27b039a4672244cab324e92c1d0abf8682ea7c2ca6a8d14d599f2468b38790643453c1d3e691662cd25879074fa042c88da7cd243c2ca7c44e7a86a4a8159a444e91340881419227b10d4d53a2748541859bee1e21ab3235227162c441f288c369e41438c0c4fbe60e444236728b13940c35030a9c361e41be626274a6a6aa503fc452241a1f13414a788111d33a74be0b69d20c973f94f46c8ec4e1e224834fc344b8872be91a6e1e4192520d3f0702ea4425a75278294b0159898be505445254a41d6624452d6282cd031d4a64b130408ea894c60627c98a72598bc042cc9f1c62294c64111494ca974089f08541493288ea9b4888b1f2910f962a6a929a47521448a053a11baf89f2462e9abe48b9278d86d9dc151d0db2544c357e1224d54b11031c4517ada7cbf15f45d8b13236225f2495234bd2981c1c898694290e4c44c49f599f24160f1b26d221b49d47448acd12245630d20e274a559c054eb7 (by decide +kernel))
    )
    (chk 9 4 3 3 6 16 0x020e5ea269b0ad5c896ab4bd83c2c47d1388a4a272a532602ab0a78891127a2467ba1ab5920de44592ad086b255aab26e16fb07d07faaa8a4ac355a0f949a16ad818a2a6b1704ac355b0b7d89326cf908cad6164652d7d9ec85885c35f31b137075e8632328b3144057a9b2363da321729ccce0f0b4f84ccf70b3fc629f612b0b98c6c7d84a922bd31626a6c448b89ac353209b44d0b4ac34c58890b10b49ceb133155af90f72555afc222fb1f615e7f839ec88c5d9223317588a526c9510d58ab4649630785822e85ac61b1149886be529474568899fd1f868714aa33114955623c86c442171786a0e13a4ac443162256c5d56f920e22e7142c7da1b11217074a84754d28a5293216ab09523a8549c5c9f56b243890542901202718ba168c89f09526cf62450a8e8954fc3419c9124e164783ea44879c4f616a718e93f1988947026d0a38d16330b83af57eb301d6223e626266169b8394d2c682c94080c8cc29b8faac223634dc4c44d3622e0f0b6284dc0c4cd3683c2d7218480c5c3e5058f9058087326e0f2303fa2c9fa4725558244feab24c8f8ba531305f41e7e87c2d6610d4bc7494abef91f23e51e4c61a4ed134c48e9197fa0a8941c4c5298992983be516434a6c4462be53703226988adc5d312224462e98c4cf6314ad7caac47511459018b84173e276824169e4da2c4e53180a6b178d84c51d7c856a14c58887cab6528b09125cada293947e5a8ec5e262048dc164ab3222948bd969118e86f2641569126d1650d315a8914ca0c264a2aa6aace64e0979f967118e93955445ace5a3251d98c4c4e496d0e7e98ae61a4c53912e59c452904e936714596abd8c85a88b999330d09b9f916b383c2d7eb7 (by decide +kernel))
   )
  )

private lemma closed_6_4 : ClosedState 218 (rootR 6 4, rootB 6 4) :=
  (br 125
   (chk 9 4 3 3 7 19 0x011783cc48b91755c3486a5a21a22a468a0a2af61a69236ab21c83a37271fc88a369b4294a2148da266ac31352be3616aa294b2705747a1e9b838852944296252c1c1567148c458eb3075a288993647aaa3aa449d2661a17430e8a4d9d49d10d3aa651220e26e36888695e9330d5a89d24451932899aafc388c917a64a6a7110d42e4e8f9fe8b92743486c2c49e168fc5d57390ab9a9371b518239c43d90e0a5559c93b9eb260e324ab4d49d85165e9b5e89b558c99acf6223fc49c3c4d57687a4e1c67226d0f4d46f9889b49e1aab4ca54214af879062370d5a82166aa717ea3489072730b43d355889121e97887a15227155838a440715fa45399ac7c9aa7aff0a724cb32bc9717e3b98e6a85c3c5790f3ba352acb0959a4514ff47cee4362e93a554621f116383b89eabca78fa3697ce448453984af9e81de7aa74a89ebfd260b238c2d3d1669da7b1f4bd2f0f6585160e436229726c243074d52e4da241feab29d1b42818d4e4b8515790f3d83a741ff1baa9762571746cc6a3618894ad1118f3509bd86222266a61a8d4ac5025533655f94363897132bf24ec79c843d2e7110ebf21e1bca1c8d8e5f9fe31d22452647f9275fa567a5941c57e4507f25e7fc2d1f5f93145cff23f55638bb98f65939d65a12b0b49caab1c0e216acb4349d2a146378f6438fe8563cf59214e7f0ea4281d65b558592d93b1d6226f0b41c85d554aad (by decide +kernel))
   (chk 9 5 2 3 5 17 0x05153d88a528d814d9593e5da2440a964294d14534a6a26565dcf60e9ab141338587ea941170b96d553d5dc1d5a246a720c2948b906b7a28b79ec4c28b1729d7707628ab1fa5195a28c8d214ad5596e45c46a9e3ec5052ace6214a5bcc42c50b3d5683cd14b71172f86753a7d8b0781b1c12abf0ad97b1d5614753c3d864c42529b87b141fa854d91248932ad5b82666229d2a252a76292913662b2b3d4755a9f0a746843cbf26cdea721d2a0c5becf51d2629ea3b2356aac475322148b2467a27c4da9d332d44fa258a14f29022d4e85246fb3d474b52655ab78f851a444594e214b55b849a9cb555932ad0ad5b89ea34ad55b1442cee4a52143d1b53a544893d0a72dcb14287ea7cab3a933552d55a50488cf4ad0c64c91a91a9c5a90e26a46c0d4eab4a84695aa7033c0e5656aac48e8212934c0d4e9f62c7dfe25a912340faa33a8af2145147d3a90a9f2dd325acc414eb1b2843d0353a66b754429f299e939aabf50a0a345a662175596a7cea13f554c96aad0614696f448f24b845a369fa354e4cc4f51aa78783c9133d5688923446a9e8b1165b91256ccc2c37f10e31a7a829851aa74f845abc9726c0ea90d152e226af5193e8961b1455e465983c967594b44a5666f1f66631406330a9f234cc875da354e17657dad330afb5a673d030cc646999472d4ca560ecb2665790e1fb235385795a15a5dc8ed6992461f43ea544aab6160ad3a9f5fb3315d9190599a9cc54f815f2b85a5c9b136b113f538a75f89726e1e9127c13eaf2c4853e9369961853a66ad053a1e8a2631b42a44b52656f0d (by decide +kernel))
  )

private lemma closed_6_5 : ClosedState 218 (rootR 6 5, rootB 6 5) :=
  (br 127
   (chk 8 4 2 3 5 18 0x0c92944665a2254d9c844a7b21649192872d58ab45095a0b9b2cb56264c1c01c52e75a2aacb11458c91989a955a0f69fa3448a8a40a958a0c52351955cfc51a8a28e9d95643cb632a54a97311088a4345045c1d2790d555a20e93c8411353cfd2b119ea645c829d4ac52e623352463d8444999684891b199aa427b26a4e6332363935464ad25a8c8a19ab1d62cb0569228b206224c842e42892873d64afc96852c1d8a808652149aa844f5428cc1ca2a569ac458ec31274b5194a9061ce2225d2329451c053561863265112924b4918cc1d355f856e233512b0712e83b1d72bd (by decide +kernel))
   (br 133
    (chk 8 3 4 4 5 13 0x01398bcd55f0d0974d51740b140cf5714252abdfa1bc324e2af83acc528a52054212b073f44ac45924d443d3651c4495c1d7a07b4b88551ae4a15889a99c9fc350f2c53210d9ca5aa0a9b5515d9c8914865aa5222485172233f4dc19e231f2568a08b3aa649ba6c37a561ac956b1c4d55e11987c456641c4b50d466aa464779ab1d62cb0cb8696620e8123283ace22434aa92d14d96c9d2e0732798a8cb884ad066226295122b99abf44fd2a4fc973aa5614f8ccd61f111028885aa2cb313b99a8e8f075e8556722433f11f88ace8aad048bf44aa649ca8aad9fc344acd4be84fe4f2fb28b2ce42b6025ecbe8a4866b3105989399d469586c1d92bf (by decide +kernel))
    (br 100
     (chk 8 3 3 3 5 16 0x09b13b9a9c424a59a6d5611355cf40f69b55a762ad3b92acd075fa543f95e07b2655661cfd8e50e0f0d0fe87a9a59a0e1ed3f03daa69b92889a77254ae7e2cca0a963eab63ab49a89acbd3f1b606073478e20ca8f3fa9c23d4aaf5992b03fb0d327ea2430d12a324a4ac1c052b0d1295a3e4a112a57e87118d463f60eb363898a034528b0d2860ba894c682113431212051259c9e9b250619c45184798e826190a5448793a768992a1a4351b166214a344c947198cd57e1212ce634543448682a6c944c68a928fd2b8a1c95273f6822cca543562c756c5c15f1741d664d8a511f2bd0e3da8c9507b26d2b1114a4ac1c4681b5870d1f461a24954c83f857a64670d49cf61ed1f51852933252560ea7055c5c871367b1362867ea2e9e494839dcfd273f9592c5414f63e15ca2a1aa7a4e1fe0e7b57ab58f23 (by decide +kernel))
     (chk 9 5 4 4 5 18 0x04366b2b46451ae437c1c4ae461cc528bba2c8e3222f772c61a12251c5c28b194ac8d7311236135a4a632d38859a5487a5648c35fa4d6328087e8e28525e389fa95116a6a0e4b9d416aafd4d418b93d2d53597cac29e59cd632615199ec3e22bf087c9e4a43cfd4b48d18f195880e30d3f4958ab2540abc4c525225324091ac79a83f61e24a8cce451e4b0f4049147b1c7715b398fd4044d5fb2540abc21483a04c69752863cd4495123b8272899ac958e224489de1a9924a2866ab10a119489112993f42454244c1d8e1ec99214eea509aa5f2b41e1a8ca02bd53825d037e946a56288ca6aa52c44650a5882161e3fa9caf23d4a53d2b9abf48791e03b27126fd57c6c8c92b57c1d662442464a8f24aa3059245fa988b54d63280af42c6812464a4d61a995f84acce7ea0495acc818774ad8a0599fa44b1cae1a2cd2b2ec25d66910caa58ca9c4d8a8a9e4a20614e979fa4459ce45eaee3214b3f2ec8192b25cbb9fa9c3794a236565dabd8b0722e539462ce3615138a0f6d18aa70e259c965608ba067e83c342462eb39cafc2144d9aa7a102a520629d6542cd42748724c49a05673d62826d4f032a615d9f8c2996a79ac668e4dace4b0f09ad1d225286d12245cbd294cb191394c8454d5230d53b1e22c3 (by decide +kernel))
    )
   )
  )

private lemma closed_6_6 : ClosedState 218 (rootR 6 6, rootB 6 6) :=
  (chk 8 5 4 2 5 15 0x02e4bf23a16694a2f2583852c76024d61ac9226628b386c442ae4a2c541296270509892b4180a1b0b1232854a4050759b0c28d7a5b84bc4d7e25403999d2693c0d2353a945b8a752c4c5b94b1f6288b1059ccad3b13b45c9f1ee562b4c591aed0b838911074ca848189f8382454ea504552a7e32c561bfc6291a49e1a89899ade1609b946c72568ea9e472516b2c72392adc91a2648e4aab82862a7cb12347f23c409052cd4e23a9123a82a853f0f2fd8629b390c398ca4172c75b891c940b1c8ec38592cad6305838a10ab8ea6e2528b1166d8ccfc28a8b8cc8c8927a8f93f29e0e8c96e11aa755b1c2dd5d11aa730c898c89f94eb10a161cae0e9f13d91cd453a55fecb (by decide +kernel))

private lemma closed_6_7 : ClosedState 218 (rootR 6 7, rootB 6 7) :=
  (chk 9 6 3 3 6 16 0x091a8c42d2651add114148cafc256a78883090356a46a75296e14aad14f2f4463e14a5bca453cbc10236aae7e1acad29d4b1189b14a6a46628176a791a16bd9c94a11f969435063a50c77a6a9410a4aaae86c95692311212f8eaad5b135bc048c98a468c55b858a47194cc11333359064cadc8d09f8b81ed4d29c5c25c8d3da9d4ac55d8bf0bf458792fc88ab68b330bf5155a9911615a8b0ea5e93220355a68c5aea572d99a8e170709f0de0af46a5f0538af60e24414391a0e8d82af54646c2cc5d6e40d074d427e0ea112e21616b3d8d8889c522bd27e0e50913190c649d1e224a120a4153a50a2e424e423d2744c6c45993078b88290248c1d7b015f84856e2571b47a7c4f6364ae224ac14b42e9b37528694be52b725694a7a29e6b1b029cc73552c453f1909fcb6224a488a06071325696893c84a312d45d77331470b17e3ba02485114a48147cac9ea7e95c6c2532b9ea153f0762b0c9098e234b52768b08b81b0e3215ab70c59e9434ae3b0331c19c5b8ad53a2e061bca74f94f29d8e4d42bb3546962a7046aacb181ad4db190ab8ec067e06da49511b67a2ad8ac70416bac79691d9e8b12dc6da483160b614f66b1f0a7c148b908b763c04a794e5a8aea9d561ed8627cc78e84f98e8d948aed14b5145a4abb2914f50cd563199182825a9026304fc0e32809d51f8ea0a8b20246a0aa7080a04851d63a828699ab0c4f491c7d6e99449190bb89a4641adc8cb0c5150a8280eeaf28d1a4490ac3628a722294a0a4a4a129d8ac395a7c48d3e4c896d845398590d249690b50d54216533d46562c7839210a788c644666b23033a46a78c9ed2acb (by decide +kernel))

private lemma closed_6_8 : ClosedState 218 (rootR 6 8, rootB 6 8) :=
  (chk 7 3 2 2 5 11 0x023ab326c2956e8391d53b0c0b786c945ba5e4dc74599471714697c2d5a24a93c5c56c2d2ac916e83af41bc4dad4535315b94e166b793b0e3a2bc13b5990a469f1421a53a2753eb3053d8b2325f3313a4690a9f10293ace4263ade0ecb (by decide +kernel))

private lemma closed_6_9 : ClosedState 218 (rootR 6 9, rootB 6 9) :=
  (chk 9 5 3 3 5 16 0x0415110a758a4a5b90b0a32631d64848ade0b250539e495a8847ac4b7122c39bc45670d09dc95114bc9792f859670d6497abf0a89bc2c6912960b2511e8fa27175bb1427ca89ec7d929460fe5bc956625e49e7725172bd0de26cbb4ee4a4cade222f42ccc95bc962e11f1145d8707099235195390d0cf252248ca9a19e4b0f4bd6e296a11c44d4b71428192a32891511d65f315f853b1459c640e2912c49906d5158a8d53c1c5aafc4964e27a9a93593c34b1a4f1910f20447339332524e2d4c54d6322c4819294357d5915653c9e1a7b9f84fe8b2f16b2716f97a1f2524f19918ad4941968a4fd275a9453ac344fd1a5655f489254e87545b160e06543956912044961e8ea742769a94a7cad59ade2226a6d02fe6a9f87c64a2a6a43d8611a9b5a8b58f8c32d61a242ad0b51d5361226d3b93156c3532b71332d63230cb52644ce46c786ac61630ca131cb721614389c3c24ea795c7d0b5589f61887c3487c9415f92c9cee9f47d6eb315628f275b9334d61e0b72c52fa4a6c58d4f9ad863e156c713e29d571f958409321fd62c723aa71728eade4b2301ed339ac9e1e8984fb149d29c990738789f9789f8f97611f412ed3213a812649f20e4e1574c93a81103418ec95135ba260acb (by decide +kernel))

private lemma closed_6_10 : ClosedState 218 (rootR 6 10, rootB 6 10) :=
  (chk 7 5 3 3 5 12 0x059d249dc3453857d4c4ed2b92c8c4eedb334fa6c4f87995843cbc99a7d0243647271728d29e13e7d998969369f869335cc2c6290613a3091291b14b94f95d4cc45ae5252658e1332e53eb12d445a74a713987906998684e9ec830893794e9f59adc2655e2dd3915f2b458176b291a842bd4229e46316232b0de5b89905daca84c70d4f84490e41abc20d3a5092f0f0891e53a50a7d66c3 (by decide +kernel))

private lemma closed_6_11 : ClosedState 218 (rootR 6 11, rootB 6 11) :=
  (chk 8 4 2 4 6 15 0x09088ca7c87999334513e1d6670d2d44865a31c5692230cb6525a8ad4ca1a4fd5d11fa28a289f3793b45cfd8b3329a40c949902672d45a1e27e94ccd3e8d6296a2749992c8427e764c82fd6b3b496a60b5266974513f3b49e4625ab89334527e2453e24a4393a8b27d7f3b99c343f8f245858e5b255890220487c953ab388adc379624845558a8ca6345262994fa1a2d49ea5ac5119a3a1f2504ea7d0f62c849384bacc4b4a746a7d8b2b24a5a833b153a4941764b3b4f8bf27ca9a8b27097576773f488b54cc3622c3 (by decide +kernel))

private lemma closed_7_1 : ClosedState 218 (rootR 7 1, rootB 7 1) :=
  (br 142
   (br 90
    (chk 8 3 3 2 5 16 0x05bcfd2309b9fe7a469730f1365bbdc16f3f89a56979ef012322aac31169b2847d08b4d8fa8f09949415a6d55c7e7e877b8aac9c9b4d4409331f26a2ad372504d9b5572b46426e4a8cc3d2e5352324a8cac54e4f49393f8fa33430977b82ea1d03015bc0c1ee5396f13aa84d8976189b4cbdca714f61ade024bd1311e4ac9b2b47d4b8b92b69a30d12f729c44ade4a0979aa9a53656f744cb18caa46187f89a32125465014e887a7e814bb0c997b925465134dc404ad4ca331f438f7539271279abdc286892b67a42e2692882c9cf70c2871be029957acc2ddee4ca5e2663e2dcaf56815b69099afc45454da6af705950f3f89a6619c50d1256a1e3eb72be4af9 (by decide +kernel))
    (chk 9 4 3 2 5 20 0x0405192e480a344ed254093116f3f31d525c82831598cfcc73e51b1303fe564ae4a4946d8ca8455ae50ab1050a655e22a7f87a7e7b897843a64ab9f92f4bd54a18b73694390cf43a897c553229d5731639314dd0f27e8b29c07f879fe50e5f1598a655257c43c1956e8b4deab5d28622c4cb1c9badeaa55d3c1fd167ba6ea7093aaa9f2f2bdf21624ccfc45932f743caf59827d527ccc4087578875bcfcab898751f259aadee564ff978196222156ef92cd63551f2156a0cfe260f95b94f555894397c544f9524ad034c8b358d1427e065984569e95acd033688b0a74c9622dc9f2c50b551595b94f152bdf33d8f8369451b532c718e7b822516f75bc0cb323e0e24496647d2f3f5b839246455fe9924e5e10b657baa449e2a29e8a3fd3f2cc998ab48dfe4ce5e18f3f2be4f154cc860240d5d2dc16f55514937b93e9ea5f33152a2a9c91966b18c825d8e3de06750c70be59adc8a10e7f1ee9b2dcda2bc6b27e40e6259bdd1354a6421c10e5b9d5ef5d36898a643aa1d8e2648759aac2bc6b97888b1caf43a7c919664f8a145881da54d27f413dcda3dcb70b731e7e21c9159996bab10439fcab4f6263ea6e13f4a686b78f9139782c499afc44932a44fe2699a3eb77b854adc9fc455ef992ab4206b731c87a3e8b5464a2a5720b963a3f3d0eea193e458b92be570146c1430c8fc9626204b15981fc8b1dd6e912bc3a9133fd32a95691f52c142b792ac42adee4b8752c425d0e8b2aa995b8b91238fa1d3e53ab49e88129c2e61e5364e8fadca8c8e4b0581816680a4b0593a5eaf26e53a4eff089549662655af7958f73fc2ceb3272b51390880d666a9d (by decide +kernel))
   )
   (br 90
    (chk 9 5 2 4 5 17 0x01079fa921ef3f88a32b31865bc0c7f87cabcff2e63e10f1f8082268a54d35230f761ace33351233e412f274d532b35789ec8dfe27261cac4ad2409b27186b395cf60e41d0f2bc4a93962be412b07578af93cae260a92cd2f0711246a26ab5c88d48cb9089468faa909d4c893abc7f8392b7b8998face03050b7829624c83ec14f72642c3113eac55213a0f70743d2ec903fa75eeb123e994a8a926420b1f64962a72424fcb13ec3c88a5223d3258888a833f252a0acc5b55af943921136f92a4faf71074d82a936ad7c952b789859c9c445f2599471f259c45039fa5e2060be695988940a741b6229a9f29b06b44a64fe1f36d13d89a4e7d12f23d152ef7116409660c99fa1e5165ea92fa6487d88a6d2f072664862629e6f242819533f83a1e204a99393da2add864f441d32ad1f41f5020f63fa74d20fe7d0fe4464f451a5920569ecaa34c9d32b32561fc5d2b5323e84358a541ee9b3e8992dd5af957854a5c8f1034e92e8791f1109712a59c45ee57aad732503f890b0cb944d533f0a99f9328b136950fa1331315246a32c34584d91a3ec4c61ae67f0f4b832517135392541c9e95a4688b11a56cfc235370f7c9531349d6e4d51923223e6aa903e834979fca3d8c5396f0f90a2c2ed0e23cb7458b741d533f7f80ba2d4cab45ca347d03b4ad1a2329590d620d28941c34ab32b4d5329522697a3e95a4a1047d56be4508ad6490b4cacd5f15 (by decide +kernel))
    (br 86
     (br 146
      (chk 9 3 4 4 5 15 0x025c9f091a648f83d9dd4ec9819f32f107595f210e41ea6c9a6c840f703948839ddf2f702a49b9fc1d2e131a28599f2873fcfc28ab33e4ab2a67f1f5b84c9ec549224d8489fd6e4a556f905b2acfe484934d8335bac5ee1623eacd218782c73f5bbe42f8de978fe9907f8c8655bac40b794a76f9a787f16f378fef90b71acc548c44c28fea8d067e97a1c3789fd0d513f8a89fa7f43d2f589f58f1318e81952226424a8c718e7be140d67f4caa44d922950b2a6d33218886d2dc7b96ea4a4430a913f84551f2670a915bacc3e84fd1388e1522c712226c59932877b90753a556225c8725e535319083da9d2a25d529b648b14fc9c47c6647e8a9384392a88a7cea1152911f49d2f0fe97976267baa44f8a29127da0a63210de4fa0e59912954c89fa97074c488a460eb31244899ee909f552992da2a626b77c90f0994dcbc11593a5f1395889a4e49e767d90aa4226a94c92e43accc3a7e25c9b21e0e97be592af0a7c9d3e54840d6f5d2a49518e55c4cf73a881adc3d90e4ab1c3e8f24e8792765124c7d45a7d62b9 (by decide +kernel))
      (chk 9 4 3 3 7 20 0x01b494a228d3245b90e7b87f14e4c5ee871f62629cb711143a7d5ef918e9589888b488fac74687b857bdd16a964cb41571313e872558e0ab8990e4a8fac748410e55c4d2f4f49563810ae53d90d051a25b134fc3a88b98824eafb9c1e7e9548416e45c4c80a5e4a92798abcff26c838af43cff1fe267d5482cd0b2ec4c8713d4c45a956393d90d053209543d5f3f3fd211556389fd564307063abe8628b2183cf4548ae92787a828d90c7e2208d89abc4b89b548ff23e9b458a18a2a363e4ed5950e6247e5e8b57c84131176429922d5eb3648465fe41d0f4651f5ba2c939167da3e5154d8ca7cb307d2667e4580839fc9d0eff2e5f60fe5c922fb1f448529a1a2d2f159438a722cfa48cb6261fe87a2e32c7589133248b1369f25288b1c4451aa6a9c26307445322a4a722d92af9591f4bd2b1163e85493646c7c85a655e2bc9ea5297c3d4e132488fb3f25eaf6384f52257a4294c3c8795e9f891a0c7d6f137cc545750e8992a3e881a1c266194fa565218e872822234522cf4639571321e7f8972bd414fa551a3fc4bcfcb340d9213f223231411f67f2d89a32c7053dbcb38cc0c53cad6210e9f10e5389f57cc49e89191b3d8fa5614f9f98f3d888ab98c4df2fd (by decide +kernel))
     )
     (br 78
      (chk 9 4 3 3 5 15 0x042cff12792c3c48c648c8879ac8b2be5e42d0e8d04aa261e2563e52e4f110fa27caf4084aa26af156f727e4a125465eec3246a71ef3127e6aa9172123898da4acf4d21eec34ec92c9e6a1f67f222c32bc5b892c3c48c65861e49f57cd51340acc24a5d2cc9557881324ab2354e45849c7d57a553e29c96b248d7bcac49c8cb0d025b861c1e2224e7fa9c112ff4c632c39a827c7baae2264a5ec305b8c355bde22979932712a5bcc64b0305bcb458c95318992a30d0b09eb15031116eb159853e7a24f3d4ce5258c6494c7c58a5325818a0c4d3d49494962186af89bfc14e9f4a88b4cd631f958b32e51124a8895327cb98fcf45b8af4f9fe8704f5f6af2e53e7fa566afd123538a755892bdd624956e1d4598b3939a480a9c4f6b211e49d6701224d2991ee14d22aa49509740a7e4e918589324fa9b27909f55e24f2114d2ce4e49e4207d59e561f2524e998a69f5012852f566430761814e4cd44af9ec8c57857c8c89549170124e4585355245c0643077f85ee0f4b1072cd5f27898af30c970939fe7d5791699a7c53e7a16eb348e4b03025d234fc3c53d0387ade4a206b78fcd413ec30d28b80a3e3dd4d2fa83842acc9f4ae9b2792c857305 (by decide +kernel))
      (br 126
       (chk 9 4 3 2 5 16 0x089a2412782a7d5e098c7df2b724e9f21d3612764a561030f61864c4c8757acc9f48b147c9470cf1f08f64c9c95a9cc76289b276939564ed3eaf30c27cfa8582aa42a8c3215f218713414ea2ccf9112c50a6abe0a23ef94389cbe6264150b6d408faa120230c63a1d1324e89c15420959123ed06628cc4d528d10e1f4a92ea561567923e1171f9acf463c4d1a4acc709f87a4e42c945b9164283ea7ca946c7e0ab90fa8c849b1d7227c3e5023e90f61a842dcdab942ac45398e039c4ca98fa1e93c942258efb5789b16643d1f49e224960a47df2af09aa1e532527ccf492c155ea11f618e9aa32fb88834c960ab94f89b464142b30ef0f11a8f3e887c4c91c6459c9572c718e93a9c24a85cfd1963a560a79e9394fe4a9dc7df2af58a541ed425489ed36222cb2358845cb531282504a198a4f4fb5d9197998b1c28eaf9f98f2b89829d4f14ea7cf64698c0c5c8255769fa7cd63eff (by decide +kernel))
       (br 98
        (br 150
         (chk 7 3 2 2 5 13 0x0093c455f1308f22d92f709f83a261224a96f071571328b1994889d647fa4e7d8291524a2bd3e5495955cfe22c724e7b9fe24ea70a793a26f75488b5341ec155e2a444eb30515f1123556415860ea46c4455cc693c153f2b0fa0fa2a4916195f3f4ae2212b839872724e1228723e26f70a92052243912af648548954fabcc382acc8f888bfd2724f2f232f7488755068a24e7fc7eb335 (by decide +kernel))
         (chk 9 4 3 3 6 18 0x04d91330d52f9324255fe106a961c14649721929126cb93c8b313ec73e50e11eaf1e4649f32f08f57986a92e40833540883abdf2a12e836c64548989bd4e29d6e1529b559722ec95ee30c20a6a92895c1e4ea120e89092cad12b9053aa64a044db61f2541d2b619fe6d82d3449e1e8c87fa7c4fa444f956465228109fcd5fe55a562258c8b1566913e952860a254511371324a9895650b0df224421e267fa5592214af10a45819df71f49d074bd0557861c1495c45fe9f0fb7fa4c55916156fb7f89fa244d523889f255855dbe4a4195919cde9f57a544a83695e8988ae446482948c6c948b30e0a1314fabc4ad5ec37ca84bb3d089c943de267fa4e9524a24f2540a454e2265d22293c148910254a455e2041eeaf45aa49b20a495ee40c8191e8148a9d864989e9ac40c7f059cf60eaf88820eb39eabdf295081aa4bb7f9722570731d5f0508b116a9828af4a90e834f9f44a55e15e99c4445c552a2ac9525e4a96f0744c15eab89845c650e4a8ab29d3115e2f9225bc1c7b9eca426f194cc94a673f2272b9ec458e187194ac23eff49d4e41d8729818a108522e0e7b88b43d3f3de269b14129e62889134468aaf087a22af4f9f423e95a7e7625f451f627157c85da7c7cabcc722c48853c3d3722e320ff4fa4f3f22cc7979ac55869244c353897cc5f21f6ab639e42ec19d1293abdf653916156fb6388fa62af7ca1c13eb905da253eaf7d83cbfcaf53916952224c4ab13733b0e3280bde6a29c29dfe579169f30c1fe88a46af1febb0be61a2d3e7d03eabd3e6389f1ed1681ae60a8d (by decide +kernel))
        )
        (chk 8 5 2 3 6 14 0x04b492ac449d4e4f4f98784b64e2da46b124e8763c4c4d89ec9c9c92d9ea6d625587d54bfc4565620e81ae89f0fab1a489c8ba3ea649f107959f2b19e8549f5431672d1213e883db65b3b27a9684fa85664bc9e4aaf0b14da6a1355798cba142b118c83c2ca93eae44b6725494f25aff1fe61c1c3ec4d420c79d9f32d036a2b617fa2c1aabc44ee244f0224689ce4faa19e85da7c9511637aa4126859e4bb4f91627d527d14fa4971ae895dc67aa1018d12672a53e41c25711b6a7a4ba7cfa12b4ba0e9f079a2add171f14bae93922cb763c4d722e49e8ff49eda3e8972bc95a428fa2d729f042a2d7213b3fe434d6183fd3f4d3e81a8cd5e12bb58227d4caa6028d (by decide +kernel))
       )
      )
     )
    )
   )
  )

private lemma closed_7_2 : ClosedState 218 (rootR 7 2, rootB 7 2) :=
  (br 127
   (br 99
    (chk 7 3 4 2 6 12 0x081a2644d5aa70a393a322328d8788d8a887a364289bec87a3212f95d04a749a864a4586272d49d2f0aacfd2da09f73b22c9791651e5a505574fe528ed0e2a1414ee273f27f2910b4f95b2f13f9493b3ee2a53c9c4ed29a886f2355513b37a4f2d8594f2b12baf92b93c860eb1035d051a10689a355a1071541d62b7 (by decide +kernel))
    (br 154
     (chk 8 4 2 3 5 16 0x047aac8797648a9c4c68211b3155847a347518a5fa05869d10e3f97657946174b711aaf2ec61a8c854492248c5b946414ab3688d1a48144b0c1a4892d90538846902c38d87dc8e727ea9d3a9f097a467ea373f50ca1a37312256e8b08f11d4e8449fd1a9f6192330df62343a90e2760a06b4fc8d4346add16b921e8ea0aae82de464a487c14bf3d8da449d46253a1ac62e550a7ea048291220a94adc9f3f4d651a35860d74f15d3189f94a0ac35388d262a1ca413f23b1a1ea3aadf6a916e122b704866291d756e7116e41a260640c8b28c22d861178181a7e6d15e43d2746e627dc8c7b1865ba253e1b498845cc53fa79f64d13e40480cfe861ac21e4f9ace2ab20cbf9891e7da74134d68d54a642bd0f7d93253a544c9fa49a5e61a0630cfb26686256b09644e90a5110f575534313e5dbee46b1 (by decide +kernel))
     (br 144
      (chk 8 3 3 2 6 13 0x00d73b4593eb72468aaac24eab11e42adc9b44a645a88510748f2a9d2d5861654fa745d5b8b39635b8c5ab93d9cc8c5788b5bc1c979865bc551a2dc9198623d6eaa9c533290c34e9522c8fa2baa0e258a29e61c6e0e2345bd7c4ec2ee26ba96b152791c144e95a548d63e83eaa457a375f186bdabe36854e728b89ade7e2ae2a5e55f26e9ec9e461c55d2ac6929653d538dadc2eb5b596375f98c7487a32264a928eb2d8626157585524ad7ca4a7b274664621497a2c2b6324f64e952c27d11a9ea3aa98a8ad09d45d555f0bf5d93ea908b56976b715a1f63ca7e4695c9e0eb1 (by decide +kernel))
      (br 129
       (chk 9 4 2 2 5 18 0x014e504a1952b529d6e26ca929d864bc874f8c90441ac8750f0226f0a714cc7493c6427ca72a4990b73a8939868f2debe53d0e10bacaa5337915197933550b526ca92b56e4e6be4cd0e3a49cc327cb18c8c33142c49947d0e52105bca5e3dca75465657ca99e92fa1c742b54e4c8a1c756b272aaa1a16a4ca42a5ee1524fdae5319a69ec11ab527ca929c7ba7297adc54a8653aae3a13e102875454e51956a1c7592236c32dd2729c1771b16e8b5a98a2351b475534d82864d34c28fa5ba871d4ca2485a4e2c54e0eeb11b4894391d5253d49d19085c7549ab94e9e949939f6f228cb12aca4929274c92acb17ea9ece273492d48b5b88327cbb4649fa7a2ded72962c8c4d9462b55629c5b93ea8a8654c6d2748e9a2b54f2d49543821d9255ab429d569d045b26bab50c3d648d085a8a86c90755fade9a13f87274b555aa63a056d365e9e92b0f24e85b24558f7a68aba1c76820a275059548f25ba3454ad454a74a396e2a56a4754953dac9f943c293f8ed04a0a565212750e374d055bdcbf85a871d0f646d4342d273587d2b49d49c8e9b57e1c47d51aa415a7927ef7276162171da1d745759294a553331 (by decide +kernel))
       (chk 8 6 3 2 6 14 0x0f722ac324648e3616e53c8e5e12d91a9d2a43dee25f151767b8afb19164bc3eb0ee32d89b242dcc3a18c31bc0cab74ca167a20429d862d56f5f1867506b23d6e998994d2e69bc4def1d1f620f1b30d239e87b7b847a0d234aca48c9473f65a03b8b4b28d13a2373d3ea1413e53a2c83a785961a8efd9481351a538594a4fafd2163a049c4e5a1949ec8e3b594a532b109e0333ea9c8523e0a0c65348d3da628f0a9d34f698a9dee3dca749d232630751882904a5a8c8289eaf618992bc44a624c532f75581293ebf5860fb794cabc266f2a71fa9da3d6249c649568d265292a28ca5227eaf43d1b2ecbc315078d8536829ca261e5da4e91c144dece2f92346e0e93a8c0aad8e832946e0e25e27694d9dfa7d91ac53e2832d20b394a45d87b589f54304cac4f68f10fa090f49d1b64cc52b2b (by decide +kernel))
      )
     )
    )
   )
   (br 130
    (br 131
     (chk 9 4 3 2 6 16 0x02933344c754ac2fc7f868c795889a4ea8c3e5e2a68e930bb86a1c12aaf9592b63c2c27a939170f53c8c859238789348cfe42d3ab3092a422bd33a39bc3fa4a9324a81127485714290d4c896cae4b233e8969f50d4a83ca4e7d1063cc94994ea7c9788d2655e43c4b95e2eb1457a4697c35161333dc84878b8c3d2f4bcac4690b91abd522735924d5325f331369498b230faaa853ca58a57cac0a71b43c43e5797ac849aa499aaa670d4f85492f0f27c42d124c952af59b0c494855492d8592725c9d9fc44932af0aeabc7f15e9b15e93a5cfa15e3f9f65aa902af5f5dcb4afc3c54d531b4cc57c9cfa1f48962a7c574b242c9f49d66959592d5a4578fe4b90b49d3e42c9f56c579532f09fae9fd32589f49994e2a4719ea925767295123b0a5e46e929c95eb586b24a384fd9ca793ec59184ed871b49cb39164f8a726577238684994e4ba149903fd25274861e9d27d660b1576268b4958eb7 (by decide +kernel))
     (chk 9 4 2 2 5 15 0x09ba4a5ae4eb729c2a58655846aa43fc0d6e30d4ef710b27cce45a8e5b85bd464e4944963b0321640d679ca868ec345796a9c9262653b495572b7b855cbd4330c3d854a172f51d562a586770a9619435ba2c9792527292a8d3355cac2d61628f0f25292cdc5a94392c9d6e325374ad8703ada5ca9849a7697aa65653cab23d2b15727054a3ea32f0b5aa52547a865465eb7818324ab99a5ef710e81853bdd5609ef75b93f27097aadef2b054937334edee15697962f7958a92c495aa6ab2dc9793e29d515bc0e4e7b8682d48d1167b99c3415646962a99dcac435715896ec71620f32f21422cfab14f8974ad4316a538a793d1d5618a5496a970c697a9d864e54349c9ba87255bc0e1e11b350a9479274bc4f29d6f038d897cac5b932264ee7b2922666a5245a93257aae56a9266c71565b895b0c991f5522de97adcbf43d6a21f2b21b272dd630385d3427d21a384aeee976194f2ea4ecae16275214956e089a9d4355d1c1f53f0b31c27d320be43d1d4eb79390f21eb110a2c28f4c84a8fe4b9f44ba644cabd930b09521ca72651e1fc39c2e1eab0e61934f2bc938d9359995f24b4326b0b12f3387b0c46d0b49d0a49453c6d0b49d3a1124b21e854caddeeb3095acca94f586559354e4a7a73574f442cf74729f274f90d13e27e9ec513d4ec9d4e1819eb0c9a98a9b2163167a10e2fd86de0c3a4c35532f09d539375ac9d6f23 (by decide +kernel))
    )
    (br 142
     (chk 9 5 2 3 7 20 0x0b387f4b94f3f133310bf93f979fa9a5556748e8e9890153adc338b311ab52e49aa64a94b8975f823e5e91e5c898b14cd1d6e23446ac40e3352353a9953c3c5fe5e0ff4f9d85891b5f4ec752641ac7dafa764cc962629a890469535f99a5c4648d5a94e2748d5c96257cb725d521f5333f139534a6a53552c8b13ed1ca79395467f2f0972dd5210aa6aa51a29ea94ccc60646d2f25c4bc0c2667b4e6273f21ea39262656e43ebf319090f01d67ea942d548d88b81825c9a9954cc4b19a8adccd3b14e3da5e204a72e6733f152534879f93f4e45a9534d99a261033f9d8854d532970395493f469792733f4ccc61a16e8ca7427f4b4d64a4650aa924a0b73f1fc8328f0f428fab1089a1e4b20d525ba6566f710d14d43d552510143cc43f91743979512acb727cb3a866b0c34b8b750d3255c4c24e7d2153e53956b18785bdac5b94e22c488ee43cfd2e1f485246632f0fe5392f275f854501978b724c49c3e76a944c156a999a722ae4e18655abb519894f2a2a7abb3197c0c89811e8554a4f4f2bd56544a8c0e5f2b04ce9ac32ad522ae4e5b8974bc5352655caeb22b4b70f64ba36722b49909347cecab0991af469da7eb7133c0a7e9dd7e630d04c5865bd65329c8a7a03311411576398c0c4ca0287acd0b357bb242dc975f898b0ca1add27033923aba4e9fa7a86b187899a4eb16386d4e424e733f22486a5c9fa9e4b897af95643caf23d32b313b5a825c9e995489b21cada6299506066393f23d0f59adc98aae16f579f9312733f8694f25c4d93a4c9533f14da7a7f31818972742be859f95e87a6566c30924295a1bc8f4c98e0ab4795f2b13f40d534fa6861a145348741a1e7d0faad08f2def29959ac5ef0b (by decide +kernel))
     (br 133
      (br 91
       (chk 7 3 2 2 5 13 0x01eec726e91c0c87acc44d9294a365788d03acd63296a6220e52a914d4293ab37b8f7237831534d11a87166b125e9bca606c304b6b2c94a4d6a691b2ee1a09ea97b84fc9d4bc3448cc4a6d045fa6f1b13107756a1e5e58c8c549032981824f139f8e70704295a979f91ef743d6699186234c37b8369ee5f89943cc519056dad5329818ad4c4bb1277ba26c9081a690a4cac61ab5 (by decide +kernel))
       (chk 9 5 3 3 6 16 0x07d25a44e7ea90a34c93f5ac3424cfe4fd3337932b313b216ce4c95a4ed675d8319a45f2654609721946ad97a7c2c3334b8389330d4a56a27e3a93294a4c948de4a4e62a486dc52995a5d5a224349221cc9186a5c434de1f696cc5228f5593f0954d532264869a54f55a3c3ea5a7f59bdc7b902234812aca2a629a902997d8495a82660f132529aa5af7548f718c7b1bc7b8f7a2a656612926547074fabc0b527e632f8184d6bb2b7bc3c0c6ad988fd94883a665a574455494c53993a5efb0de4c8fa56cce1a25c859a891131939b4938ae9781afc15f93d35ee19951e9b27a4844eb2a098ef75365a25efb40e3213354d2b63bdca1c0c5498e10ec72bdf681cfe521293e927469dc2bd7f0d1479b894aa49527e7e27d0f57b1e2a0fb4d234999f72d09f999065d89f49ca413f94d0451ccd3f2b13e1472d4bdf65356a03aa7e2aa4aa34d99c3457856a566f51837a8d3e0f67d4a84fd4ca4a8df60ba4a95a28d0a9f9988d254aaa2a13e5a7d2521f69a12e1b3349b1e0e04fd065a24efb4ccaf86c1d0f918519768dcec94a36870fb64a47271264a52d7d82eca428e833ed34ab2651e0992fab50ef713fa093f8aa32535419595f3dc1f73b37cfe5225656d9e4ec72330f598f75047ba5e578c727e9afb08790d7b93e8507f7ba75f6b348c2ce4e918bf3de5a999aac4a09378189714d57c553115e4bca42fc46a8d9223691abd630d22658acc4b6ae5c93f1332e53ea321b2f4b84ea7f2f28cbba644ea1a4cac55f2b83894a5c6d224157a3cd63294cfc2631b41a7246d930d04f989392c6322729794c0c2c4fe252c94b858a0d3a15ec94cacdee0ab1e662973ec81afc2cc8d8cbdc8aac61ec3 (by decide +kernel))
      )
      (chk 8 5 3 2 5 16 0x0671572bab6a7d1d2728e156c5979624a8b1cbe4ea71865693e5495649d2a970469230d4944fc8b86a1e5e11b0d4952958adc2533d5352d9396e1fa2cd6e4a89bd7d53252822ccc54fca497cc60624ea6d8c4cd274fc6c4cd81a69e40fa4aa7ec64394d21c9526637690a9b1a364cd6443d1b5396a2b43ccccb59396f4909b18c992d4c387a3615a5ad364f3108d21c5ba66c26184fa9cc34beb32d8684aaec4b949ab8fd316baa59e412eabaed3f2d95858892ac53efd0fd6196a4ca4f0d1fa93acd5f070878696659d3e3166a1ed2f2064c5394f6363f666524a4a9b0d93a7c10efd10f2786abe0efb (by decide +kernel))
     )
    )
   )
  )

private lemma closed_7_3 : ClosedState 218 (rootR 7 3, rootB 7 3) :=
  (br 130
   (chk 9 4 3 2 6 15 0x025f0d25f072764065eab14e81adc1d483494fa42c438f675508514a7a0e0f0b4a84493a7321a7ca1c12eb586c2d9213b92a0c5ad4c8921a15296a0e4aa2be424ea9256564acee975592508d63d8c5161a43525a6d0d6e59abc4292f9e8932a224d1af92cc8590ec90a19e8974d8b52855eab0b52867a2747cad449a653657966b78688729a2bd5263aac8698eb72ce020934dbe449a022a512ab21a44a06b72cc2250393962137035b9669d92c74254de276c70c6954990e45886c2d661bc4690d839128b31c22d2f0308b4eacd6e234a925643e1a1764a9540c1bc7523552236068907123e695aacd56b923a5491a4c9568093b54d4315289a6bfc93a7616e9aa767229aa90b7aface1e1536b2dc0ce5fd7d2f5ba74f98e95523a41a1e4daa48ea2cbf11d979dc5491613b1d0eec943c9a9700e4c71b4956af90654753a499923149d4755e4f57787ace1a11d4e91aa911a4ea2c2a6428908d2ab4326887945979344e91a4beb721458474b29d54a5c2be3687a66b3808a9c6ca7ccc99cbc8d2b254d2f99a8a8b24e96a66978fa878889f469aa834c3c43e772f4592746c64cccef0d21e054d369f1b4ed2562be44ce1ea2ace0ec3 (by decide +kernel))
   (br 127
    (chk 8 4 2 2 6 15 0x06493f47c44d16b77c8b1053a1d6e588f955d3d0a1035ba2cea2270331d2b53431d5689a2921243014c895aa48cc0c9e93d22e42142a98ca0224e573f5341b4994bd4dae92930c932dc44aad4d27e56a655216f1f4bd1b9a91b02b6be4caa6af1390cc429f5798a562b41f4adabcc626f95ac74a0a8698888a63534aca7cfe2627ea6aa65a4453113f88c4d1925628d03574a78ca033513f53cb55627b0326a47d357ca9d6e2231927f13227033e586c5 (by decide +kernel))
    (br 142
     (br 86
      (chk 8 3 3 2 5 14 0x05567f130f6117459994e2a56a1233f4cc341333f6384b9d499868752652f81c9427e75265524ed8f1f1254cacc1268725e9baa8499fd2f928499323796a9b2443b96d889272555886a3e97915290589b54e1628745a144da0686836a1e26b514b8187f898873d89955844e7247e669fa44afb587f4cd1ba3857a649397c956ef90995490f639660c72de7ea694d2ce8b331669958c2c2ce165481947b45add0b5784beaa98c0c262b789c8428e3e5abe43b87b25c5a9b4a2acd6e1b45bace4f0d02cade2680a150ec9 (by decide +kernel))
      (chk 9 5 3 2 7 18 0x0bf0655b52e3da2c991131ee7ea713349522b309b137694e64a26d393a93d2fd399a9190fe5b887aa48153cfcf6075aaa77350ca22c7b3aa6c29d024ca1457e7f134b89b17e1325f54a1457ca24cc94ac933359881fd0a9acf499c64af59b0c1369a90a97153312cd864d4854cc2c4e5319ab2410e8186952137032a42e73f3295e4dc36224443fa6688a4b1305b92e755091a98c6409f579f8b749c5496f5f1532f92971504992b6978083da044494d4fd035524aa18c91942c8ca9b474be6303059206a1549334952f25e020eabf102a90abc0d02a18c9015649924b0398cd41fd3344552207579889925c27a9b4ccc6032124a898994cd214655914bae87b4689b20d33110de9a96ea88a11ed020a4a14cc967e0819f93c9789eccefe7ba68931ec9b5648d11638a66630d618bf9262be1612647c2cfb0d152256291645447d209212c9b61a12643911369963240c8b21a6d10336c2d433f5896923c43cfc3292e2775b2f210e9999cfc1ed52afa4f4d9e84babe570d1033895e4384f11654cf52b86951097a5d86a942cfb310871f4438fb3181a2592156872bc9fa62534a394d43cf73d869572be021027f15f272bea7cd64a24a44cbe57d4d8795e818cb0d661f4ab90a12d323ec4c46d7e438991053626c1ad3418536852c8afaa311214c91114db0cfb0d09721c7d26d0a08786a4d32a109ba6d2657d35438889467d284892d644889cfd2688a6c88a07356189b0a91eca788a25560ca4a49921d2f50da458d4d21d13115bc95f2b5 (by decide +kernel))
     )
     (br 124
      (chk 8 4 3 2 5 14 0x05894e4c89fc2d5f29c9955854aae4b1309684d54aae4aaf12f95864a1c9b4ae262570b4bcc9264acaac50adc88a56649f55e3245b4aa943599aa6698c6d860933b9a4b11119d8afa3a0c89cae4ab513b4390d8589eabd0b89881c7c2b30d5aabc4e5114d90f4ad399ec4c26d6f9c8af95c955610d33c3c8308d2867a4350f4da4b1313d89a4aaf5b8a7ccc9c8c92ea8a4ecfa2eb5f4e4ab4ee63134d49c84daa4a18dc341fd464b9422867241c9586c51134389b13343c4d6e04d9b54f1355849cacb713b438aace5624c89894757e665aa1c995b9314ac9996a872169155c4c4ed0e858b55b932af869319684dcec0df03b193227b5f1fe521233da3a62b711113b889269b1322ce52b789aae4aad (by decide +kernel))
      (chk 9 4 3 3 5 16 0x00a6beeaa1dc7b2666d569130a643c1c6d4a87dcfe6a07ba6abc95c4d6a04397d232713a4ac4d670d26a15a9986889c356a5553512f1173b2262cec34748c94514a2a5b133a9454c9270f612f134591359d16665154e44c44d632121a3a932c71724caa451493cbeab03162226b148ace4aad09fa1d8e28a8d9092196a6a49c245164ee7a1168d96c4c89a766651d3d4d68202dacea691086a46bf1353893cd50d3329aa7686a1e41a049a891869d64ac5022d0ead89840a270d57ad622b70629564aa9c9986855aa44ee0e4ed2f0d2cd5e0b72ae7e28a3ec84a99eb1449e7e23d664fcb35b85b9233f2cd564e5559dc36260b52652e59826b395894655967272fa958bf4bd3593ccc994884c9533b03dab5f65acc420d6a970b54cacd5f0d18a13b3311150626c54889957cb616c9083b24908818ca63356285a840d54b583ac4438fe9b8b55f832d1d3924440c652e24663351355f89328c990c5acaa477838c52d6620ef6d226914bb24489321fd6226592b3868874ecbface25c96cfe7659cd4206aa13b9f93c7f2bcbf48c942ad3a3e8b706381a9cab4689d29cab40896c4ca34d4539468d1169d27e4593b44d2ea96489fcb4a2cbd351279f95e37840adca2a2e321bc31a064b4d0da3d92e27e4d1b5668727e0a960e0f2f0c63d92eaf1533f86ced224b496aa44e95319099d1e429ac9426c59a74a92ae7e57c3506267251665491b3524aab4ee1ec50a98c83facca91b47d92892a6a93cfe1a24a6d1025cc3440a74349027daa83ec853523629a9a9ee4e4ee5e25c8da2c35922872587ad622c3 (by decide +kernel))
     )
    )
   )
  )

private lemma closed_7_4 : ClosedState 218 (rootR 7 4, rootB 7 4) :=
  (br 142
   (chk 8 4 2 3 5 14 0x089a842aa8598bf410f1f5b9474bc2fca1438fb1f98ad42155608b4cd7533021c8b5599a156e14343a9c558a76489994e42a1d6f558f810eb7aacbcb6854d0eb7aac7d6aad050da4b104d9bd561636329e4612958cfca950c226a654d22bf08b27ebeb5aa73d5bab413fa9a8645a1d6eb58f83aa1c98a245f9f4326865482a4c64c9573f22c52f125753da1a1c4ca6d6ead97c9423eb8a6355428b726c5ba86991331f1265b8a3a6512214fa272891f63f315a93760d4329e222a724e6ea1d949ba87290fe64d1c174c92aecaa3cc45395e2529caaea59239fd0caba7cf4a184cadcab4ac9ec0c132655b9564a6062c4ab51d0eaa11a98a068b29d0a2bc558a1a1d6f555ac7d5aff (by decide +kernel))
   (br 127
    (chk 9 4 3 3 7 20 0x02a44594ea11522aa6b3111264853b0c6190eb75087d0fb3d58a141074592943d4f3d5894155a544f8ab899224b4555132731faca627505ba8331aaa142350e9545855a54273135591b5050e85538a7c7d31096d3d62753e8ab13d50529a19428b236b0aaaa1956a7122992429485d208ea7d08dd1cc7122b70fd44e8e638af9b8639956f5d4589dcf5554b5234c93d13255a354ea095d11b43b24b725a8da64519f4ab29e871f13ebd8af1f4a695658cb5290af90a6f61858555572d48c2ad0f29a1bee2aad0811d5364491e2bd0e18e18e8756c4d5648ca59297ec1d3e0d28d2b431c3c1454850f469024acf6be46e9ac924c4aa7c5691b4a887a548d136ad89aac22aad8d9131e491c6d76234772055e4fa1d4e159568eea3146af11a4a88d2044692a879ea9c26b1b3696d46838a1c552b33d56aac3493731eb25489aabcbb46e4619d261a45151258d294695956abc1128d9ac6d469f7d82263da6c892048d08d53a1d5f3d21e8da065054648cfd2468ac7c4dd469181ba52a348e7afb578319bd030cea320c755489521d4e9f3e82867a3ca9c4853e50abc578faa326208990a46af9ec1c55942549462255f1361b14176b78fa5610e2555e89b14106b23eab49d8b0d66822ae6a3ec7e2ab5 (by decide +kernel))
    (br 97
     (chk 8 4 3 2 6 15 0x008293e7d09f51c355209f43e7a5d1d4a324a3ac154210521cfaa758c1ca3a522429f24c2a47d90a5ca77d9031039ec3c9f13eb713e2054e45a8444e364861e8292311ba690322e7b210893386945c153e2664fca34d0baa2cf42e86545d33cf45b131d5054baa41d438a52852244b9f53e53a8c1f4811d52e1f47545887055a2a048b5087b2276d12b90d345193e21d2b4ed0f2ecf43ec1512af83b1492807d4bb16429491b98bee1e26690a529cb14a78aec4e7e4ac831269b5f96e1467d284b757c945c57e2570b57895cfd33a2893236b751ca398c360eb5 (by decide +kernel))
     (br 87
      (chk 8 4 2 2 5 16 0x02ac97c3c2253b8f810f719fc8c48e6e4548d15588cf63e9782566eb387ced3e44c4e51346c7c236270f55b149d9922270f55ad421e5e14e8791a1610b51a4737046c558a454a992c7d2f16686c3c4aa4b314fab402ac8dfaa114f50a7e0a4141f502fd2162733d2352da7a4a48c54c961a4951f434911051146a8142c496469f21dfab14a90d10f252aa4a8957e8a912afd92a7d5a216919f4750753eab41d43daa65e9707d3da24388ea4b87725d12871239ea34216fd4494149440a8e8594742cde7d4a89ed649493d7e9f4254877ea4b310c69da5243aaea5d16460b63fa548922c4a44a7d105a093d94a35469f62812a7d5161697a470d4949d8ee40aa221a97859134d91ac95a82a626ad112408d246a4a1371345b1486a26a2ad56f07 (by decide +kernel))
      (chk 9 5 2 2 6 18 0x08d27297a533d14b9195610f335bbf431cbf8f81690e90c7cbf5b82c6ad3ca6b1f97851bf51b91c944947f0fd91c0c93568992152a14e95246876293b0f3232670d15226695869234bca356c959221a1330392ab42b493234f24bc9743916c55b93f246a714f0d0bf36887afe1ab75ac1c18a874bd0f10f03539414cc5b47d568932632f62953250ad92bf49e96d1f64b052be43862a1e4a48dfa27b234be0aa78390d10e85ab57e2fc8731c48cfe54c5454c943d89b1ee4b030266a79ea548d8295a1394954e9da4c29c9363c8dfb0710e63a0f0b588912fc2fc7f5688aab63e24b3f48b1d0f14e26cc52fcc79289e91b2f8284398f1f17f5f29dfb035584c50aad28428232498e55292aca9266a62449b13648a2c99afc7c286559ed22989932f5681763ead5ac945092f4dc1457e3e8793d978853255a46b1420ab536887c151a10a46a8b057e8791bc8b3f494c9499568972d46291a7eaec45a667e95f1315f9267f4be4aad43816753f0a49964a1264b392ab48d48c1d6f13 (by decide +kernel))
     )
    )
   )
  )

private lemma closed_7_5 : ClosedState 218 (rootR 7 5, rootB 7 5) :=
  (chk 9 5 2 3 6 16 0x05fc345fab44fd8e18f3f09a2feab357e8aaa2a9ab1cbf20e5fa6b2786ae44b576a08f68a8599fb5526e091568952af0b599fc558f13088a6b0d4e821c1d2a1070d5aabc147074f90d5fa4625ebf2cc48c2c59c8e262cd0d043c7d07436769f2ac9fa26a2a6b2f27a21c7f2a67e4f66a838870773faac162a73b956a913243acc4358a9a85492246b14ad8aa7e4f231fa11aad8a863cee1564c9dec25f83ba767b56c9c91a5e37c1e1a135434ad93a8d3e28cb51214fab49959c2d5ec90754ecb3868758a812757c358afd4960e2cd0d1fa838970439de4e2c4994bc879fc1e1a12144d022d5332759abc7e88a9151dd47272bc275329786afc2764e2647e92162ca44ca42a383890a5f3f13b5658a4e8c597c9d5e9f062cd5155496602ad034f2e66ac590c3e1612111221d224e90d4689096143a7c914bcfca314f90835a9c97979470362859abd035ac1c0b99ac849aa433b6285482253e6491b4f62c862a92c3e22c32524a5236486b2224eabd561f4a2d94af8c32ae7e30e0f1103eb248d2860f295048790f9392741c8348d5e1f5461f5774d9081573d628a2c4d5ac9445292c4324ce629624c8af56827b4544b2419cafa28ab5ca34949f443c933f8675192743d5ead4f9110f64c956468d243b248c93f56ac52a2c517218a855846a7ca6a7eab90b165a1112c52a29d52b51464095e3a88d1d5294f8a921c1754749c873f8909b4ce115a3c6d2751a7c4fa9d56c59a88d2632d4844a90e89cfc2429ecd5024d42d1a4a2c550f4689da9b2113b50d0689cfe22c52ba9f894e4e3293851d764fd4c89a873f8582e9f48b90ac58eff (by decide +kernel))

private lemma closed_7_6 : ClosedState 218 (rootR 7 6, rootB 7 6) :=
  (chk 9 6 3 4 6 17 0x053c9c12ebf9b8a793c4cb93149991f58c2c13f235c863ad28ec8e4a898a6a469b2e5562469b11d48e4a47d1ab95bc143e90d53848d4e5fc35229282dcab4e8872255a54cfb2514628a9ac7d0f018e91d2fca7026d5b1f8eade26c9125465625049782a7a898476322328553ac4974f427ea0a5ebe4fe8e98c4c5dd66042a7c97bb8fab327225ca7a7c8e4b058784467e1731d42a5c42c858ecc44e8b18ea621198ecfc10cea1d4fa414da4fa752f275fb0c2af259592b096b16b30d6193902bd0f3d62c364e15eb3898c730c9512b6192b292725366608aa355f0d4ad8694a82b12764b529548c32bd6618aa4a72c386b261621624aa9898af9dcac5789f5c8a727cb0a460bf3ea4e4a14f6126d431311a0a192c8d2aaf04ee46a3a564ab995ac45c8a11734963adc8793e6753a28d2721e972fc53acc11693878b92864e9f11646abc27d1b4595b0e0b0720647d075493d4553f1234fd8f075888ec4c27d5d4688727d5ac740c4b491a0e89cfd8e48e5611943c8e06051607193aab41b63220a6d4664623ec74662a95aeac456b2516089dad025151a47e0b0313a2851a3148957502105629a48d4aaac8283db1489cfd5218b2344e06c92569fa2a0db238fa0e4ac91c0d5a4ac4165681cf5420da8545436a844387b94a5632b153822aa4d9c256c75899249d54ab568ab14e55b258b3f19255a7a62c8c0a964d25455555a27ea92dd8a15595cf52b0711a1128d15a2354eab89cc682444b110f5b94f1322658c1c143078284154f1328d8a1725098a2852948e0b074fcac156a795a6247529534b102fd154262c8c428235434531653318cc0d862a448d2ab10b14aa9c14f2358d3e6aff (by decide +kernel))

private lemma closed_7_7 : ClosedState 218 (rootR 7 7, rootB 7 7) :=
  (br 98
   (chk 8 5 3 4 6 15 0x11f22313222ad12a819361113ba255e43ad44d92b348639ec2266936c3d2a10e8d4153e57421633351359fc450581a9c8289a9e5058192144d055aadc0ce8f12d31a9e26236a728c2632353a7c8d92d13e12576579f49ecc64627d47070a38392f8a92d98c7c1f51e53844492a721d2b139087b2272d29a96a0a8f20a51a9c89896d45712ad294150f53a5441d2da0887c8d4e29e0a58d469f95a06c91121ec8941d3a44d220814d522938510fe63879aca309d44cfe49c154e41c83a043f91915f0790974579152265e325294d53f919ac9188d446320eb2d4a446c860ea320e91c153e112a34840f251a3652226233d12298c4e06c3 (by decide +kernel))
   (chk 9 5 3 3 5 17 0x02065890331d19057d7545ade064c513639d6aa47d191199f88b2ad1291b1c4ad5d80a329f27e1125580c845393227a7b64aa68a1168d0fa2dd161b52143b24aaa42b14288ca832f11b1322657a64a711357b24276a6a528b4682c28b899aca147d314c89955907554abc4c24f594c9173125e89c7d920b745c4c89c7d1958c84234ba8994b438488e641974112a1908da874c84aa7e90a655608b266869192d4fcb789a1c4fc9989c2c4394f1958b1e2aad16e2cb1b98a461365bc6e0207d2867f3d0b7afa5255933312631f2369097eb88b73a828ce3314fd3224eb755c0408589cfd6e27a8f55963195496d2dc2acff4308d27f3955d47b685b932a957687312464d48b2a6631f2625184e8a79fa6245a1ca3a192714daa94d45a62b75f8a148d63198183693147d5a80adc97a3f351631916e8f96255a3211f191631f9a8b747d19227870bb5bcd4b14598746636324508d2b729cb19faa44651f232b127a98b264247c8cac66a958aad40919b5333d1491b58e5262b13186a6858cae7b075088191f40d6e4fa2c7d30d7217657a7c5b8618fa7f2bc5ba2d3eb90594d516558a0853964d244d35862dd322272b3eaa6021922356f011231432b9e92328b211239ecd602a909ec8e3f035a815181a873d91c7c46d6e21eb71215ba4ec30e242a9c2be46991f55211b6192b2e69a8903ccf6ce8fc8c7d4fc045489f5b9012368b27e4646c2fe375f0a147e7aaac9e57074e809e9b562bb176a727caf08d1b562c78fc8cb1a46a192f46c5dc8d435899289c5493a36a49679089ec9ca494b49e569b036d8656a4821cb3415ca3495a92a958c1d2b05 (by decide +kernel))
  )

private lemma closed_7_8 : ClosedState 218 (rootR 7 8, rootB 7 8) :=
  (chk 8 4 2 2 6 15 0x06296b3517f1d21a08b629e49ac9ca3918a32fe3a49c569560cb2f47c32912b525ead5b8428daad5fc750e2d64da62b7043aad6e2b57f2f89b2486a4a2b298a6b0d4956e53c4bcbcb7098a765e2629d5fc361626292aab2f2fc48e5e9884bd6d315fad63ac3090cc65a4c52b928b512713b95cbcf649aa42755e9f099a8ab9267279098eb70b79984dcceb293a8a28a2749ea82a2c4d2e5f8a757aa44e992274a13ca7e5613a5b92e9dc3c9f276af51566c3828486da98b242bc4b94157a9aa2cad86515275b85569ec35149ca8b271872b4f825d3ec32bd6663c161707 (by decide +kernel))

private lemma closed_7_9 : ClosedState 218 (rootR 7 9, rootB 7 9) :=
  (br 130
   (chk 8 4 2 4 5 13 0x033925a6aacb127c4b8978696d92adc4f93387c8c53556534b56493e25e22d2f0d17e4ec956e21e8f8b797c3416e634e53b25918b54bcc72fc27aa19188b5a93d4ec7c5b85fd45234ec950f1d0c7918972fd561169d23e25e3a8d5bae45a92318a5c936555529729a5ccdc48d3d4ea9e1e4f45ab034d21e5b8ee314a11f4755495516ec52853e9709f4e89f1925bd7e1eb39390f49c2ce4e9790f91a763a13a455bc8f13a9f28a54cbc08f93a6e9da6afc9e93653a5614e958bf4ae669bd352e11f2709f93ddd662b3971595ad3b7f26c3fa5c9f054dad3aa8a9e470f86b0c458b95b845adc5497246c3c62c9d86314b9558272af94e3fa5d870f31c21ec34eadd6713 (by decide +kernel))
   (chk 9 4 3 4 5 16 0x0083d369697946ad01e64a9d62a1b35097946c59285a98b4916f97cd5315161ac303cd2413679628c0a6cb15ad34b294e5acfcb2962267739794d87cd54586c9c25d0f3d9569190d43ca94f8bf31522494ab8984898a13a9113647a66665ac344852f568a7629455a8bf13f3153a56cbd2325057e5f3d15b4528b339f89d5993f127af945244a997ab4a2ad64a2248113a4093c4f66657e4a9162c4c43892ab48698b1345ae56e24e8c91413fb0a64ab5352f93c953513a469224b94508b909474d4a53e1298993d6e49424b4d90d3e1ec524a24ea2c35255b81e9723e89d93c961eb561c444d54e929472caaeccc3da9c92c8e5e1d4bf0a7939451335597c342873f27b3397c4c87967938bf2a65f25569132c5592fc15671494ad2265e875a88f9f45b93643d233ec941134bc3cb727d3601b556a1a5e25aac7c5b859aec950ead24a16e871ec5bc8cca494fa16e4ba6c5988f9f64a2dd232ccca8756809e974dc3c47d5943add6b0d648870a9329372f08a9791e4d85d1363fa8f134b93e25e8c9ad4f0f24e5b935538af9327f29c1fd374d4b8b74d52f98afc4fe268c84b93655e6b2f2ca2669786a33275f84ce7ea10bf9989ed668eadc344493356d7f2517e97cc44597e93c656eb561c7417eb5878a32c42fd6e58ad63e324b71621611c64e910bf8ea62ad5ba6407b274db1f1312fcda9b5bad4329365b56a0a9b09364fa765e4d47523ab721c88a6aa6a5c2664e3266f3123a2048ecfd2eb55fb0e1a16eb530c174795bc358b0b (by decide +kernel))
  )

private lemma closed_7_10 : ClosedState 218 (rootR 7 10, rootB 7 10) :=
  (chk 9 5 3 3 5 16 0x012a93246a727c9396a07d41a7d0b1493e91a354a85552b0b24a9f508c0ad48d088a764a9196b2716b4586abc167619595508737acc8da487b2aa95126c70549bd2ab39292712742cfa1f51ac714e4e90eb350c4c27a7d4b64e4b48585893c961a09395a1a216167d22d3a0fa45b1d0d46ae44f8a893b332d61a2648b314b52469d57846b1e2622444c4fccd8e47c3cd751328b2145a3490a7443d334e43dd15164e4a3cee4b0d5cadc9285f96f3b246a72645f96f3313a8dad61a42e56314854f8494f6a921a95a741678186a56b51254e892a74b586966434c554ced5e10e9513a9692f2fcfa0f6b512562aa55f2b89b240973e95ec55259287831ae492a741367d5493a5091246b153e0d25b69f332a634c6c91c3d1626c7328c94aea1a50f4bd3a968379f51a97093c94fa5091aa721e4bd2ec50b3a5d72509460519f64f252feb94e8a325a5ca5d8a9f1424491a2258a112c54fabc07b34aa61e13aa95f88d4f98a57a2e564bc9f43d1b216af1634e8c392f4d5561e13b0f9788d57981554ee2149590f53d553f27046a8d3e0a74fa741c53f558d827c869d2355e4ad233073b87d642be564ad1a4fd161a0d25b891a754f0f0691e43ce1d3a9f10d8588b27d8a21a6948d0b21e1393e85a47874eabd66c3 (by decide +kernel))

private lemma closed_7_11 : ClosedState 218 (rootR 7 11, rootB 7 11) :=
  (chk 9 5 2 3 5 16 0x029299b1c525729f264488a6d144f97f279995f0d0bc93f5e477a6abe1ab506fa08af1314caa4236664c962c7122b318ec58a828b4d56a661a15f0d5a863a425983ca2623e9158932c713a4cc8448ace4aad13d274d2639132bc0c2bb43a3642c5133a2a4a4cd25938a2cec992744ee472557c3415b25898af86952b588adc27d391318995f2113f24426d2e950e2a989c44245521134bccc99ace1648d2715e91c4c4f8df3b958b72173190cb58a4fc5493b959332be432725e908911f5524ec6f2bd671309795f2b89c8c5aabf319289f4fc5493b5792b48c9c16a974a8ad4f86f488ad2624f966992d55f0b8a955454585525698a91c9459ad44e42465f5b9d939536662924f8a35fcccb52be1625421c48ab34d53b140ef81a695eb591c9c12a62a9cb72d61e4b946254534f2c515eb5ad64e09b8a8bf4aa6457ad6173186b2443cb09319ec8414721468a911a64c841d5932b96c2c4f50e093449be264e82ea7b2f44d4d5494d21c9d12e2253e1f552c913e8115e51a3427e94ccd3e8b43e4224b2727f1313b44e7b2f09d234634fa8e571162814d9fa5cbf85824a7d4bb245fcac4ee570f88aa42661691a5227f11898274d71142d5e42c88a16af43acd6a12d4bc9c4852f0f27caf16a1d451b1451ae2b56495915e5190e07d409d69b550afa6ad5630b2ca4ad2f09f25eb73b9289dc9c8b27c2448708b1770e8d31abc90848ccd0e0654bcbe773f62851642974bc4ee5625c8b41afc42cfa5193a46932af5ac461ac3 (by decide +kernel))

private lemma closed_8_1 : ClosedState 218 (rootR 8 1, rootB 8 1) :=
  (br 86
   (chk 8 3 3 2 7 15 0x021e83be5173dc9709746898a4af92358a8b046a2c44d7a909ce2a21d8a83bfc22e7a8991f0534592ebd2cd038089740d2d4c60e9b045cc5064d8234718aa62f9495178992508b4fe2690af44fd218aa4aa923685c5e0224a8326e0eaf24e2947d89851a941e4f69583851646af295290a589a7b017e815d2f43c4c9992d22e5ea511622cae3da5622e5eaf0b32ae8e7f8fe0da2666295405135288095398a94388fe3fc7f9fea67ea1d162a48d17429c5d4591e46907130fe871277e91a85a8d5efb2761fc7d9327b22e4c9544c91a53cb54a0ff274c5134bc22616a357c1e2a48d2b45c2a54b28e2e45e4e87bec4c64297947070becc459c9e424ec7cc9d0f3f5f61f20faa2524732783a94544af93835a1caf548a583c4e4ac7 (by decide +kernel))
   (br 98
    (chk 9 5 3 3 6 16 0x01527d0fab59f854cb62f132067c91a83a1e23e6959c92cbc1ba0e7b52852936bd040d3dfa46a629ebe47c89ec55294c4e292c3d07065439225291a2be97cb60f1789a9c4e497c55294c5258988d08d4dd5c97a0a771055494a4887946a9c4894a1dd522253d7c91a878f8969419291a9ea5e7d3ec29e7a92be60e296fb23e47d4f2f4950110197cc50708b2448f1255991e897e90711a6711a8f96c4e2eaf12d89a0e7d88a9463184aa94a6cc6a6a714e8f41d7a0da52865438899b51f4f26229e8f14e43a8e5b072262e81bfc2051a53d3a7da26274912354623c770895293d21c4190e3dc4d22b31f69584ed3d2b89aa44590e519660bb4b4bca37d859ce48b0a62751232f6d56e57251132d89c5d5e4f52f0ff2529c989524f566262f953c4e1e44c8914ea940dfe21c57a7627b2782a6211e57c9d3f0af9fa675b92be44391e3ed5e25aa951c5c0f69123c8757acd0383859c5c13b317c82bd13171533f96c4c98a5b077bb0c29e4653e2a40d365983ba8c5e8519232559896a8d3d496629b22a4f5162d4b6c95317c8a0c8c519ef318babc54d175ea06ff8f81e62aa30df3f20a9884dc9d3192be4518feb30af5192da5c5c0ee9d51c0e0e08fc948b7e8da89091cf622828632ae62089ca9a48d98c8b92a742628b9ea34489270d53626d1611a45a6d4ebd21e1169b4492224b1f1bd46b3059a7e93db6721669891a8914657c1e5a15e48a24a4cb49d92c5e26b7 (by decide +kernel))
    (chk 8 5 2 3 5 16 0x047c54c7d8fa431345c11a90a2f135eabc13305099a6c8dafc557a2d62eff1324d9319a84a9f64a44dfa3f51aa51fe2041171338a4e952643d916af22625e3dc8e0a7d5e9fa2f496a654d1f52522635bf54ac722e534fd4e83e912c752b0c49d137ea0a0558a9c4652343488d40cbe9b5e9154956ab724a5389e9f50b899761524d8c793c949684965ac74ac554a24a9ec4c0d27d40e4ac35a889936955e89e9531312741cf76187d1b54e4d64a0c326a652508f6193b44d362a0a39aa25faa504954a7d57976b515e2bca583a2e22d6ebd20e4398e20ac7529369580acc89915618af9e863bf54a27b255a93a13122e718aa6a3e87d52927132ff1f4a563c057a1f4871352264394658c95faa515e5dad40ef1780af56609aa6d7a1365488b87c56262947f22c4cd7a9b2a5fea7045846a2d4b1553b1d2afb (by decide +kernel))
   )
  )

private lemma closed_8_2 : ClosedState 218 (rootR 8 2, rootB 8 2) :=
  (br 123
   (chk 9 4 4 2 6 15 0x08ea2e45c878993345c4bcdf0785a8c89aac137acc36564c4a8c1d394fe5214a98a1e2efb04e65255c2d5a44e0e10e578b88b2b56eb315a28e5e83a9c8183d85f9fca53185885ca5318b91326262c2c2632785c351d1274b5298587d06d85d741ee170d8eab67206d42d34ad47d0d0e62633942c744c50a56856c5d2da1c2c85a2e23ab343673135b9352161534f8e82ac992569f0b8684fa76a313242a2c94a4c94a5496a521529f1e48fa68a98e9b62e1524292b179acc43e87d25532435354ce3a26294d3c86cce1614d48cc52926299a4f1d29e519325baaf2d29a4292b358bace361670d1331332786893a7e99969332771b988b34c6822b456aa6c71673f94c2e0ebf09cc4c775196e27f0526323838468f6a94d481c344d66291bec29a9e9f552224a59ac6c46d235491b07040c0cc74348d8d71746a8c22e8127c32aa51ab753836a7a272b702caa6631b8ea1425299989f485c1d7e4c51d0fb2d4f441c2d3503ea2d52498933f91343841d5d3e8523691a170703fca44150791a273d26a9c89a2c9131d42add66c3 (by decide +kernel))
   (br 125
    (chk 9 4 3 3 6 17 0x03162e87a7a20e45e36c5979171072262f1b51a7c25238c5d5242d178388da7d461322650e89c5d0759abc4f96251a5e20e52cbc9192f83912711294ad2f495fa22a94a355225e44a366a9914a1fd1b1e49f46a3c4387f07183a051a44a8e2ea714e9494612f53a64a354828e9b1b8bbfc15a53d3409f48d25fab3079256065794d8d94924ca6aec4fb0e7f072924092a0a342bf4ad5484c9527d25449d2a54ab56725094946fd488a95642daa994d2541292244db4d4292a0a33995f2949d25095bcd055b1529251a5f0d053d4d5a25497a82ada187d28f0d21451ab5522b5412934d93cc427c3989f8d9166d4292b358b89f8912828593bf4ad08ad8d2703dd6d662cb5b5493f3f06d5993322c8bd4d53497e88babd5b2907d8389556cc4ae8adb2a933911393a5e07d7ec9d2fa4883c9e7204cc560e97a4e9598c34292b37ecd616bf04fe6293c552944d39569534a4254b12b67e2b55f15838b144c8f22489a6cbf0855f9624a44d5c5670709b52a1a4dd334d51f1fe8ad0d1aa309b28cb32629c8eb0d83a5493a5641c0eaa383966a2cac2556699a873f9484dea64ccb350e7f291468992b418a851a4f398684e54356d46714dc3694614e869ca5662ad859150da52ca44397e51cc44a94a3faac525598aa8215b1515ab30fa5694ea5948439e4518ca85224a72fe6afd25623cad0ada8a8ca8a7ebf13f8aa5652868b315e81a8c4a95a42afca1d3663078b94d11253a9aa5107215621154a549f49515d2c84393e7f1c52a54ab64ac7 (by decide +kernel))
    (chk 9 5 3 3 5 16 0x09aa94a942cbf07d3d91a8ba9caf94f50e7693a3e49e1614a792da8f9264499e2eb3097a6d4a4a8c31128ba9d1aa307128d4e4ed664a9432ce522ee624c51b070893393646adc9392726d3e4956e5589888a54c95139792f0da44aad4e02cc74d653a3e7908a49d4eab24e1acfe5b9565a52728d0eb38b9314dcbf1369b97e7d25f3317e4a53159c5e16ad20e429070b583a5d36226839f418cd68d1073ea654e0a797bf50714f1b2a2a30fd4b9464291b1fa51a5d3654494bf4a5a64a353aa656153051334ac8546d3ea3153130a98284baa62658820e6b46d0244a3546a709741e664b423d0b154c636bf8b9134c428d2e4e52f252b789a6e9b02a69a4c9f48d12f2c657294e5fa5b88d51a9c7ea72978a882fa163aa998afe0623e379dc25f3383a3ea307951c0c22d1708345d0c99c2c41e2ea95185068695a2c4a6871755c4c226ad9f8225467ea9410a6b22aa31e69240a358612e518be8d0fda4a949791f518a1ccc8792e5989ab5162a41532f858a989c1c50e5e8187389ab4fa9b1464584b9334dc1cfa1162628b21616a340d5abf044d170b49d561432ca67134d84d91a8b45d4644d172ec44d525da6e0e950549ee666187d89843cf6c308d4b9121f46752c0c11b2d8b957137e89b08d4d8fd55c4d5a23e8aa268ba348aa62227074e51a9551a9d8eff (by decide +kernel))
   )
  )

private lemma closed_8_3 : ClosedState 218 (rootR 8 3, rootB 8 3) :=
  (br 97
   (chk 9 5 2 2 6 16 0x02660a9d132a504688891a439029d2456e2349151c354e152a314c45a24389454b69e0de9d244a728e7228e3614622d5e5594f391174588c34af90d485714eeea146f99ca36045d3e433b48c3ea46f90a7b8cfcab88cf6262ab3910e448a72a4fb210f613f234c5f21f4888fb5b46e433d1113d89f90cb421c7b4e8715484b463299c52e518b697c98a766b4f93324e51c2cee13fa7d6d0309182c6d4f0d1317ca428583b148b846913112431b28a27e91aa6233d0a91dcf62431129e0f0d62bec5186508a18d1722ccab70ba9551232a666a16e652647d3a80ca44ade9227ca3264ab53889418fb0d0ba4ca6b0182891091a4a7448a9d0108bce53b130328c70d21a96c4d1218c7f0ca80a268b4e8971ecfb44d22a309d09ba25f24ba8c7b0f69186845a249d1f41ed169189c443d93a1b49f1ed1242d020f70d40d230762888a6ac542afc14b4d63a0f6878da661a4760216193a6285c360e22c8912e46d1714f22c450b44d22b7082a16b71ed224bc1c09188c4c919f3079ea158a10583c044b6229ab154ab3 (by decide +kernel))
   (chk 8 5 3 3 5 15 0x020e152a30b797aad5b0105b8e2217432ad148b88f85a561ab3085a2ead02255ead85a2f1386bec2dca32ac59af49994e28e2e958691b041cdf0d99c2c888fab314d5c5471762883c2d297d888beca745c839453ea650111741c28d4986bee161131155b140f95e9fd462644cc1e16262a324df69d093c35261311994f9b824cea7f41931a2c3616ad578ab07d5684ccfaad85a2e2168ba444ce168baccab62cb42455624c48aac3155e549ec7d8fa55ab4a783298b3948a8c1f4ada292a99858c52a4990faad08b2258a444a948a8e2e09729e22c52656f0d898a995695c4c7c84a9573162cb422637057f8429398596ead0ca42d3a1465b8a344a75222741668f82c6cfa42ca2abd5b0d098a14a32bcb38dc063abf (by decide +kernel))
  )

private lemma closed_8_4 : ClosedState 218 (rootR 8 4, rootB 8 4) :=
  (chk 8 4 3 2 6 14 0x009da94bf14a1634f9f536ad92c1c4553d475311f4227397ec1d5a1157e8fd156224ab95c467a27e1f53390a6293a473d83b1586ff09dc7c99d0c09b9fd66873d56898aaa8aab61a9a89d81fe7691957314d89b5793f2daa950e262771f27c89cfc3fabe4ead9291108dacaa942e268f136a307d459fe5789395e7b838af15f0d51b1421d360893fabc2560e9b1fec551a7413f97d162207b9f947134c51b28a4892b278680e295a4a571b8aaf4484fa127438fb138691b27aff236af8a8a949c5493a2a52b6d043a751649a5e7d11621e2e4c65e45c8b49d26af92ab57e15e7d13a09d51c5c51afc2fca3a68bf1475b9dc1e4ac50112a32eb169b1502755e24c893890b0710a4ea8d8b3d08f438448e3070ea18d1311357d1512a36291123c8d92593a2e6294ea34ec3586fb (by decide +kernel))

private lemma closed_8_5 : ClosedState 218 (rootR 8 5, rootB 8 5) :=
  (br 97
   (chk 8 5 3 2 6 14 0x00889f6429f26aaf16a80c541223ec5c3ea964afd15e87843c860f0d22e49c91d1480a931586901032913254d5323d91e51c353a06390323e2e6580bf54aa708daa4fa0a323e6a41e1688c353abf12f3ea4e4bc88cfe7a27c9186713f4f902af29e5e6b8693f49d0e2bc4f60e9f09f18c8759889a9c9f36a448990e1b4439f53e4d88ba9c83abc4397eb310e92a7d222fc8b94f074e85393f2f5299dfa1664352583abc0b39da42af83c449ebfcf611b3fce62cd03205365593abf11221e5d46e424451b4942dc5d7e1154a552bf27a92c860e11787a0f4722e7f43a7d0a15e0eaaf48c340d2714693a1ac7148935137c0cad1522a5f95f4513a912428abfd12092a262e839ac7752a7c488918d9075f832a454e7faa546c5 (by decide +kernel))
   (chk 9 4 3 3 6 17 0x08984aa6f754fd1398a46147318b89fcf5172aa3dc2d5e15f311312764dcfcaf56c2e0e13d56abe23151232ce0e2bc4f95f0713749d134d8a2ce55f0b27211b4589c5d5a04fe4685c8517a2ab40b385cfe420bd5792aa7d16471388c3421ca3918588bd91a9c45566436469491f48c8f91fb7ced2949d175189dc8c46c567aad578a2ab53d4544e53f56a2f2728a808af21d4f86a7210aab9ec8e261131163f45117b8845ac4db3924e9183529e6b0152bf42869b5689dab55e1573f899434ed2128c7e8ab3f55a2b562a50b12b5662bd46282ad90c9c4494e86893acc93a94a9abca956c4e2e12aad0a2a8d5aaf4c42b4fd8f856d5d439fc4e472525e3148aa6a711213e8a95693b254367624aab24a3f52555c7c18b0d0bab2848b161a29d512bd7a7b9fcbe262542ae36b302ce4a857e90d5e93a9314e3170e2f4c58d93aa30a9266028690721a22c9344a8d8a262a324d3a12543aa6b328c4494159a4d5aaf2722a6a0952fd12a44ab64a4bd4728e1b138b9174bc16749629499cc9c2ccad9cc4c4ae0e8ba8a24251e5e3dcfe2607263c4c132af7eacca30226ab394a93915f65a4c1e4e1272ed36952745155ead98c349789b7e844566bd2755e1470143663350bb4a8bd0a362bf64e898810a35fe4e4ee0e88b155e0e24d44d5b1585afc0954ce0e44c4656516424fc894440a5aecc529a1844d4b430f643861428fe9b12a2674343a0e7e2868310e4491aa31452bc4d5e28cafcf49e85650f3f99a522b30f5754145c4fd5f5398d0d16ad153a1a4e4c61649e0228c40912af15f11051a7d7b1b6288507b5483daa4e68b0ce8da8c42d16af56afe2aff (by decide +kernel))
  )

private lemma closed_8_6 : ClosedState 218 (rootR 8 6, rootB 8 6) :=
  (chk 7 4 2 2 5 11 0x056c5d2f053d51a0c9626618ad91c1c294439464bc7d4dab48ba4eb31664dafe3a10a51acc8eafe6b010f2899870d044d6d151f425a7d26626918a0a2f1351c1d5a46c2a4e253cac4292e1c4854f90317041a5c3d8c6a725a9ea8b2b25a3390a51c5d5281c4d86ff (by decide +kernel))

private lemma closed_8_7 : ClosedState 218 (rootR 8 7, rootB 8 7) :=
  (chk 8 5 2 2 5 16 0x082a2a950aba1a16ad17a12ba8aec294aba8c4c2f52aa35390b5688ea3e2ca1ae2aa0a3a9b136ab8996522651c7616ada181166b89a169b5bc0412a3ea6d7a528a91324aaf4a58987b26d1304ccb5361332d85af57e0fa4ca6d0b0c9a9d364c8579bc9985c555b07019552994e8978ca9927d4a0a313e9ba7a6f212372b04f52d889ec8554a07131360bb2f4b897a5ce25190a46c8504491a4eade6642929859238dc841252d38834d3451cb529a8cad3e26654c85152261ae464796195a372d2162f076282e9330112e4294646d014f84b8753dc1c8510aa315125e0e9f9590725e2e81b157ec3 (by decide +kernel))

private lemma closed_8_8 : ClosedState 218 (rootR 8 8, rootB 8 8) :=
  (chk 6 4 2 2 4 9 0x012791a644da4a59946a5049d1d4d89952cbd4ebd12f5353624e8fd0c518854dcbe3a1562632f2ad3652c745763e4753652c8e4aad (by decide +kernel))

private lemma closed_8_9 : ClosedState 218 (rootR 8 9, rootB 8 9) :=
  (chk 5 4 2 2 5 8 0x088a64a3055d8e3a07f4d9e6464ce16ad15a146952b61abf0a512f98c8d362472730e1b07 (by decide +kernel))

private lemma closed_9_1 : ClosedState 218 (rootR 9 1, rootB 9 1) :=
  (br 125
   (br 98
    (chk 9 3 2 3 6 18 0x091252166539127b9694d1766a1ecf992a947f8f64183f6529a9a50b1179c93b888777ed64458fe5d0ce9f0a71fb292a8b9459113f48b1664f96eb21fb593c9ed4a56493ab2af3fd561e452a466f2ec9f1273fe2a1754aab02bcce458aa0c5c8a727e96d664e7b5e888c547114e7b27e918bcc4488974718ad9d1a950d62f83dc45125087faa4af419f2106894683dbfd5a5147909fc2c7f59cecaf2321948bd3eb2671379dab456c9ca78ee2f8b9224ca468f27b296ff5292704546bfc2172757881445fe56d65568712d88925839354cd234ec48e6a8ad3c4ed1620e7ba7a940d648906bd1f5169f5c92d13b85a949f02530ba595ba797c8329e8b175796f465592a2246fd41c4d6ce8d57826abc969e522bd096d969e0deac90f0b57a9442c8357a7e4e3134d233230a79188d2449f839120d688a554952cb42344f91abd28ea7a96a596853c9d234ed5f157fa8c0f2a34fd7a4ac7ca6a8cc9cad891dbd275393f0743d5e2bc33cd441d0f948679aa344a90653c44232694694d4fd2b88aac3e8f24b51911b114a88d119444be954f92241c57a5b1551af5ff3d27a3a95a0af91c5c0e32d4952b3f8893d1d422e468aa7f454688d4f44f51aaf7c843e537524e8cbf4a4a727fa6e0d246d3e7e4488b9a488a348951cb442c8d2265aa2ab49f879225f3255288a93d9fc8c8aa7f2711a9385268a8d2448b918ab122ad9f8ad52cb57b13 (by decide +kernel))
    (br 94
     (chk 9 4 3 3 6 15 0x0132652b6a0c545787d2ca889965a5348529a718a89092338bfcaf9ac648a88b25c42a8dfe57845c548589c0487846a2c88a8693cb48c89197ce3357f92724e9197d070e28b57a5444c89a4319329193e85507bbb93efd4aa94ac897a28c2cfc8b8a851531468512c6323ea2c456324c92e54a4e25d154688325c8b235193ecb5fe48c14f0714e7ba2883405133acb44f8f623c992e88b23e262166151c541314fd171520c86955787b4ed3d44c3da5446891c655e9387b234f93888f2be171548898a270b49c1474ca3c35a7e160ce332d0f280a3254e62fd52ab49585295f2748e320f34b0a52149589d666248d2b15f4793ea79318b91942c8d276b1879197f93148d4f89a2c4f91622cc29ae2627c9722d622b2fd49cabc2d2b3f1194188b898939ed62514fd42d19518ad90d0b4aabe2a29ca50a5bf62e888714ae2a0797fd2e32a30ff5288b28c46d84ca14b34c5c8ac3e332113727dfa4ae168c89f46a566ab9 (by decide +kernel))
     (br 86
      (chk 9 4 2 3 6 17 0x028c042267f311fc7d247112ac8ca463eac44a8833a8a9166954cabc2c622b92222ca6d2555996a5214f4b10f9484ac2d139f913a9d6662a50f92650e5892a2348710e4aa64a58f64388754a7c20d0eb17f93d083244674128e9089e9fe46b117648aae2607e96d238f64fd666246a542caa2d864298a47134054a12e12e4d3da9490883a6ac57221653ddc26d4c4aca47eadea1cec1cc7d9ea62294992c686247292c632ff04ac2c8d13b4c6a695a4233528236429546562b9099a082cb0b9fa94ff908a1cfe4694c4d163e4468ea234a72553e152874c88ca5562ff1434652a7f899922959893b939f2a508b9f9563fd27588accfd2752c4e5a20c968f729116254fe85c4493be425616129899747e84346a16954593b202873d93b21d137ca6425313404a7909292249f42d2a555f2a557c543d87f889f29389f9ad722a43d0ae955143e51ebb1fca09f27d08ba86839fd16445233dabc1b42eaa6261fe4e914c843d3f48c4d5628e51ede0fa489fe7e87c4c4897205da0a54f9a3c9d620f6af03bd4d239fa8f134ec589298787b27e8a9dc641b6264ec4ad1652fd2424fcafa68ab7cc9d4b25 (by decide +kernel))
      (chk 9 4 3 3 6 15 0x024a2a4811a4b14665a9529a4ac0428e5a89a244784b3b8f61f28f3191324ab13e4953f89293f219764c6b2a912a349fc893e4de3e4ca7d1192e8fa25b5923c1364e9aa325db0824e9596cc532186674291949e4a2325d4944f93b85a1c21f199da4eb1a68b696d2f8c6c849a1f361466265d24289a3c26a14087192e91e9546a844589f46496c9c7fa228d4a8ff12596c9c4b64e8d589193fd2713293cb626a70875491945a9a15293db4458cf4d3e84a925112151ab90994a843a266189ccc6163d9f43c94689a242325d3f90e4ac8985849e767f3da554a0798ca9452a556230c9f059c9d3743c9f4a880b0d1189a944ad2944e32294af4aac54e2164f9154682aa04751469ea35872906d4285f4aac46190e29d255892b465274a8a4aa69fa57299886d89a944a9864f446b0e6210f4ae629da4f4b52cd5422329507b23d2a42917226bac3cce19d1322688a5629e6927ec7372b251d0b4aa270f4587b4aca70a322c8f4f0f653a7c5393e49d254d48f0f3c92b2b288a5447a23132b23c87b32a9e44a1e7ea51192229a9e488a569628aa589a3445445ce49cc654a43d0a246acce52a1b48592ac572fd (by decide +kernel))
     )
    )
   )
   (br 131
    (br 98
     (chk 9 4 3 4 5 17 0x00f2a31469303591a1a4f2a7458a792d2317d4de5a53dee6f518a749891a2ca909dcb527358f745a5e47a8c9348c4c498459bc56e9e5f15d3791685a2e8f5192b11a414f28b53ae45386b0cebb1230cf5399cec968cf2b518a329d26ff24616cde0e22581e54f5d31c8c3ac44918ca3c97448a047b8fe6f459591bc96c5c53a2f11232414f3233d93945c3ea2e4592a530f648d16a749abc3391622cba56446ca4aca525d4452a56445ca45d11aad898af45c2ea2ea7a2d33519370f74f0f7a6a2a12b659194b7fa7625e8b2362623c8d119a5a6e91ccc9da461e4859bc35cbe268b51d741ec8ac2eb2a687b2351153a672b12a15188a362629e7f9ac52cd68597c46a9e37a3c4795e99a9e8b5184e6f31397c5e5a4ac2f52b5e62653a9e99a4f3908b97a569da671502067355286ba46ca423d3f2349211a89d75164ad3b998354ad4f2d82894c4c9528c4ed51ae89d8da465035d2a69a29d2b0ada778faea9a4594cbc1aca3a6a52414a3598a30fe49c144c56695bdcb62765ca4e6d2b4813c9ec45926224459265b1e4fa224a156be64aa50912354611aa99fea324e66093898529226f225472d8b894d74af204a514a49be64a04e46db288f85cb498a52a7c548d89a023e64aa512552ae42068223c77349f2498771be1646abd16b715a2468ba574d5665a185530faa32564a53c28e9e5f29e39a5407f358be6da6a5a5692a3ec967623c54c953d02f9ed2b37af43d9b4368e68b0673d9f445a35720deb92a3331722e54a3ec9495a9c528bd0a72aa94a8ae4de7b28e4e2b40f73f2571137a47331261ad46469f42ee5a12b2d17d471722e498951c4f6a77f90b1ee7b1ee8b0b6224f71ee7116cf645892a2e5b4a94d5e9f (by decide +kernel))
     (br 94
      (chk 8 4 2 2 7 13 0x029f1540b0c4acde4b90642bfc41abc49cbea527a8a889cb6328b1fe23438a0c7b4894a5ac978e289a169116e44e168ca95164ac2865d3fa2ca31ec3da9c52c8d459470b578a0dad5925f232b220c8b4f91a97bfcac8de3dd4e918551c43a9e4a745879518a90fe790f2a741abc3f9fe4c519458f644c7b1166b41898cec1aa2cb78a86f4aa441fcde0f93b8d65ba2c4589e7d0f6a73c86f10b1f4bebb1433f8a7939ed32a596ab424d3e5389f45847c85525b92113d2df453eabc30ece3dcfe4e2ce9da4c52b0d332268b858a911e8990b588859ec8d24d2b3f0f653d4e9591785abc127434c51a23d315b93b536324fd2b4bd3b44d3185a2e2ab9 (by decide +kernel))
      (chk 9 6 3 3 7 16 0x14d1298989dded4f29f5d21e16ca337943293e8891f4a31123e9466f24e9da869a24e8ba9f5915d85a531316592a3250ac4466ba92a2ea396acc88a9a22d5d08b519634d3e83eac447c451ab90bc8a6a91fc6188b3ea4b0102be5b272991349cfea15990b49c49d2b479273327693c9445461c8616549f57207d8990b2bd321ed2703fa2ebb0b52acc5061654ae52a505a50b7a0dc42178761c855d12f5cd2b536be22d6e85d2415b516cf3f4ce422a53b444ff958af16e5054fb3cfe4f6d2564fe4e22d6f3d46c1420ed614645a3441abe525553d888af098c4d3da0a35115b82e9b425e6d53d171311945a8c28d165248913f8ba66ff49cba89c8430813b23d74db0b123194580c237d66630b8b91a9511345a9d4a1419e9745783dc9c08b2beb247156630b52a55322cc1fd765993e419f49914553d2f5c93f53d2f89a324fcb7465fe8b14189927a6820cfb13295672d5891115ef914224e837ca2211e53d3d729f152244b3938bb2bc92992460fe951663fadc4a87b8896f2748822d6e8f1f5275cac498a265880b74f47ae458a5f130fa96cee324ec589f28b2264c5f2bb5b899a8ca5a427b2de99be4a793a964aad (by decide +kernel))
     )
    )
    (br 128
     (br 89
      (chk 8 3 2 2 5 15 0x010507d95aa5329525aa694b4c48594b49e2e61a4b352463bd65137e89594f6b03ecb64ec34960aa509ac5d2544d4a25a92c9e0ac51322bc1fc8f133859b98593a24b59ee5464f2b12795cfc50d519aa4e8995f9895b4c70a9b87f01f91f45b7c4ca32bcf795c5c4aca2cdd358bc6444a4e45ca2cdd278c95149c54d14a8a4f3595c954b1d05bc84a98e857c764a1224395f1d8a837abd2a1164391f1d4542ac9fc85274ac36a43378e836c762b17095e663a4aa4293c954aad (by decide +kernel))
      (br 98
       (chk 8 4 2 2 5 13 0x014eff2bc2471949d729893f22f313fc95a17279a9199689792d50dfe45d2f98a4ea714d4c57293cae2abd29a9a845d3d258aa164bc6906f95a8c4ad720d32f29e9f8ba2a8b2964388bd2cb6379ec8bc2d1e4c5194552d22ca29358bbdc4b672565fa92a5445cce3d9e4a2a4e4c4ad8bcdd4ea526a4fe2a24695a9dfe4dd2527e4b62b2b93c148a853ccb5917222d4b194c541123458a7b88ada0cb4566a69784beeb79a0c557a29e9fabb391165394b2d5060b13 (by decide +kernel))
       (chk 9 4 3 4 6 16 0x03d9524b89f9ac8b0a93692e8f9b84a84aa3d3e5508b9a90afd26a25e0a25c3ea0c8f8aaa6561b454a5c579171589af424f254994645845cbd8622e9e4d4557f94f07b9296c9704d13c14af4d68588e9347d2328eaf5173722e9392182a2a9294d1174aa4b357e8f78ecad1e1179cae20655ea8b394c6b2fd4147e9b13f62e9f93712fa8a8a9fbf41f46b5191ea92de9f1d89a94534490d27125c116832a92332a0428cd21ccda28cbe4b85f25ca1a9e7b5ca1404751cc48f32a6442a5a2fb2d2bc4ba2e2a22c93c8e0a7d5e90520aa907d4c41167155c54977f85f57af52a4752523b3725a06a655e89aaac559b4652421e47ba1a263a11e8b0bb4ca4a42d44fa7f24629b2f8aa5a9281ec8b5c9568524636963a7a6a52e872524a1229342cdca2c4e3b1910a26e90a3c474aa939584a88a3cd3d2b3d850a427f55c9c4b8a1a59564589bcd48b9592b2ac8b1ecf24d48bd652a525650af8bd649b93795c7626fd52a9c54a427ea6e1bd1e10b90a2d6e558af49415e95bc91322d0f150ff224909533fa28f72bc47a1e4a0fa369525d116878ac753212f1323c098a7e47d95728b11ef71ee918ea141ad1628dfe4ac7148895a8d5e28698d1c9fc752f50627151190e2af282b98aa5a45522955e8ff08b28e3a4754d8a9fb4f2668b8399587ea2b2f12236a8650e431d2870b4593148435c9c7bcac456873305ba584a96e574f3da3c0d48f2aca1847d0e5e9593f989215145dcfe6f1725697a8a9bd3e3a2ad4f968968bd8ed3e2b130790be45c84369123cd4496aeaa2c6455c9e3a564898f31d7e845c8435d362aa72424ad858ec954aad (by decide +kernel))
      )
     )
     (br 98
      (br 137
       (chk 9 4 3 3 6 17 0x03f49fcb448dfa216a548e5a4fd0f98a2abd27a2473f95846a7b3f96c149e95a2b49fcf662f914a4f4ad87ca44652b2b50f5291523256a5aa547cbc88a0a4552b5584a5672d4547e8b35dc479b65a69528464d2a525b1548d7a48c2b46b96a9487c551a50ca1ca5f297d3c23d5e4b54f4c52b22a8b518a49bcff02f23d16af5b8952cc5f0874aa2c459f2892355622c45af443aac8d12d4557a9156d0428c9791b4f504a0ab62a235412825f91a621419ea8ca922aad7c88597c8f129a3a5e46cac17653190c2ad2b294a5e12c891468f2a697a2cd24151a23c9787943a2df34f529f449d2ba0897a94a1216af092ab14b2b9c847a944e6caa2c4632156ad4a4558ff9884597e46bd06b23c4c4927ed65293488f25656d65298593f13785a3e5e46a94479415dd6629646245379fc465b170504fa5f4587d5d8b2bfd0f98856a34829f5f217d7fcb40e32f46a2e2a082ce51146aec5bcfe87a5e8b1260f79b9fd172b0d6096654591a8f0611f2469e516ad528469a44465a4688d56a9556a71418288b2bdf22dc2bc444f4ab0527a3f85b55aa1a7be444cbca093d7c84ad0450be4beaf559294fc8295a95cbc478a60d68b7e8fa05189f39b6a2afd44844466891e4a756be54b25 (by decide +kernel))
       (chk 8 3 3 3 5 14 0x0af14afd49424b4b52984529f4262f75296e8b0576632f45a6649e4a45c5369eb914f4b69a22e6b314ed11151b3c9d1e2634d0fa5e52a7ba7cb3916bd41cac4d441c8d7a2569f12b41c8e2222e5ea169583ea2e9e10b45cd66225e8b25f259da3d4a4cc52c964f3712f4d5234ad7a8885697b3111a4faec4f931214d2ab0989b69b2b0814f9edfe22b2b1ed5e05ed35fb3122a43e6a96bfc4c4559769599e5e234f67907eca6624bcfd0fd229edfe88a544c48a5150f458ff5587fd3656f752848e2e7b22f4f0ad52aac0fd3c93f4ba6cae4e29ea517a5352d161534933552cc5279ba9c26e6f10e454d23dd3ca6885d366b3114b9ba4b3b5287b22f0b4ed5e2564954f29e96a503dc94a7a5aae4eb3 (by decide +kernel))
      )
      (chk 9 5 3 3 5 18 0x0aad644fd2e5956152a46bd2722965e5791e2940d517235ec649188f48cb38caab1112a2a685b292b256233d0c3aa897d754a4acc454545053a2d63554c50a28c24653a168b4ba157a12f5512e3196246a155a113313a8ad2770f1193bbfc8ccbcc1a3d2b07fa24ae97b194bd2b4589c8eeff518ff4b8894ad1947b0c9ca8a23c974dc8ce166317276576722cc8fa2843cfaa92deab4f09723c4991f4b12ebb17b47a9e8797b97a2e3222d31116989b52146898bf656a752c74a4a427e853e7654e5e8b30b3f5e89510b4bd16ad097a2d3f7e95aa7a946195e5384be6291bf4a7add16bdac92b4ecaccbc3f489c2a5629d5b310ad5bcf63a42c45adc16e8b4295a2cb3f4be16bda0c540d717539ee10e4b93f5982a751a1c3c87cbc4492e49cff3222c479b54e2ce56a502a68b36a95fa54848a2d6ead8e8b1a093f1235b94aad88c94aeaaa9289ccac255625ed544be73491664b9873d16228f3f1499fcbd4b257e89f92e52c956e4ac4e54b2f12b4bd7b418592b515414f41632b7ec964f05 (by decide +kernel))
     )
    )
   )
  )

private lemma closed_9_2 : ClosedState 218 (rootR 9 2, rootB 9 2) :=
  (br 130
   (chk 7 4 2 2 6 12 0x0509271271fd66529f5630317229d626294d12b97c0d0b4b8a942d1f156c526c44d72226ff4d91f392072552966a321656c8b21e9b12543d373b2730b618c529c25e66a30c551c4c5dac4af8a113e855484ba8c8548536c37fc1c4960e41e1618a9488b9788ea5ac4ae4a19cc4dfe077899254d91ea5050a96a34d18649d3b92889c962e8face06b7 (by decide +kernel))
   (br 91
    (chk 8 3 3 3 5 12 0x006d50cfc50a9452ace731302963b2589c5c177075096645d6715187c4d2f8ec0c2a9411566e4da3e47cb78b18795a8fd456643c8b2b261a6c45d429489cc3d56b309fd044fd8628cde55c75299cc4c4fe8294c1def0b12d4753f0aba1ca62640440682ad23eb9083518832ad5a0a5b8c744688ea34fd528469ad5b414dc4d1610f4590a45d1a4b90624297a5a7545c52ca5431310f22a754a51da1a061d425c5f1d63aa560d2989a6d86ff (by decide +kernel))
    (br 97
     (chk 9 4 3 3 5 16 0x007514e8925d378ea52a12264788e1293e91a8ebfd36a50a57f90389827c0ca592e46bfd3628531479032151329a44e2aff45d4f2f0a8c4d354e5318e85284754a55c054228f4d539732b44e5e14297d3d132b62974f9aa52b38b894ce52b27d0f1472832b588a10a1a3ac652296a125ca327c21cb15c9428d9a8b128d132565d8ce4fa9d4b177d8b128c71046d363ab913d2c5428323a9c87b2953d14a5c9e44ba8e569b06b0f2a111d43e5ea50675292eb122ea395a9c5897222a4bc75420aba0a6ca702e903718ea854b137fbf43dd424bc44df659d047da3ca33dd4a1427d0fa75146899eea5948a123c819463edfa8511e539427d5895f54c51856cf34fa5a27174bc8994a4dbde3b2525e25e4fe2657e42a5a0875589154849884fbed439092f7e952a51fe868479068d11e7ea8576b18b889a2ea52664545351f2d504ff95ac6162143fcfa8d07d7fa6cb31461fe92a8d133dd213a8fd1d50a1767dc5c2a6264ad4690bfd1aa11164991e1fa54cad0a1fe5d90aa146ac4989177e8a4bfc4d4d9665352d25692962fd50a965307 (by decide +kernel))
     (chk 9 4 3 3 6 16 0x04b52e8aa7e5d2942eb472e94b0308cadb47295594a4953dbdc56d3f176b35365a12b9fcb68252d3f50c56cdc59cae522ec5c976a51727b28c5dace6a1cd1f4dc9bd0606fd0bfa685ca8c479edef2f050a4cb394a1a4a6821427517259a44bb08f2151651a7c959764fa541f4912d659b89598686f4aab5f707116226722568991b1722c50a9dfa1f6a0c2ca1c5d152d28ac4c7ea86116fd899371d28620d164844ad0df62554e8d5687729ab91529b0fa308fb47c7da6d73391f63de1642cfb1217d98ea62428b3de6615721156f78189fa1d7123e50aac85d041429bb6ca6261f66311335a349b5181e433a592d4ba8c14c798992b0ee46c4d16ab0790873cd04fa0c6794592a9b1728991522b17273294abee861434a6832b2831f1368fc0c0fe379dd5622c4b9f53713252938c589a9e5ead2820a356d061612aad2e4778f9152542874128e168b4d97108bb8d3d1712d8baacc1a6c4ad2d5698b41898568ab53d0f47e5e505174ac0c95846aae5e18aab45e831353bf449e661273c946ad2e42b67695a09339482b65a2b52b4b12d5c89556a8df652c93216a79f68ba8c8ba9b335d850a92fb4ac5f51a2e55a968499472b4cd77419086286756a8c51926bb146428b9568ad9da6c51826cf245a5d5b2989c1d4a041ca494cb516fb25a22ca4cb62aab0ad17f4185906296061555063b2b14b2d89849c0d4efd1562ad4e2268aaad5b2f1171e4857e83b9f6b4a94164721751b15568975094ea31fa54842a0ca30a194a4296ab5f6214ad14189a9250972a313e5c850ca6669385850a8c44e2efd10b9694642e264ad0699a42ad5dc1d62ff (by decide +kernel))
    )
   )
  )

private lemma closed_9_3 : ClosedState 218 (rootR 9 3, rootB 9 3) :=
  (chk 9 4 3 3 6 18 0x04c93351c2c0deb74acad528a32de4630c23d16999870b83ae4276b9839fe0911f4992b6170789afc28c7b23d4aa3a4627e7b28b23172514a32ac5151345c649b56a96221114ad722e6770b48cc383bec09b16e8723b2a9b011215e87da0e12313919563daf426d3b27eab48e26b788903246ff4ec57c1c1169b43851936ad5e829d339c88d56c4557137c82db39506268ca948c8a79568b45e27110a9a2e2e67e91bee22465074ac7d92183abc83cee16246a32b4b717752856a2e165b9565e64711091a8e731789af497a225bbfe5ac50ff8097e4ec53bfc85966b7206f904f9614de76a57da3f1162cd444d669a8a344d5a1671320e4c56615d45c4626515330b5b8fb0932dca34ec9dbecaf85c1d135e847d315691f11f2b2ad28e72ab62843a145594628d5e4db156f137c901222b961c3491855ab4a0b162648caf1075bc4cab0b747e0657828e7248d5aab89b143dada5b89dc0c9c9172af3b48d5b1304594f1356aad8aa57c9872514e146ff436062e5662bc48c95d05729dc1e1641c4ca944b52116e2853643e772303ea7e430b83a0292ae442e0e92acd8705088c2d622231342d6e224b30da1172f632b72a2858bbd3e7623c678cc454a098a94757fa6c2967e91c455a4ecc392c4d72444858bd8c9131670b88ab5255f861956a70a728d8725226b709191f4ca9e45a9c8f97af47fab6031d (by decide +kernel))

private lemma closed_9_4 : ClosedState 218 (rootR 9 4, rootB 9 4) :=
  (chk 9 5 3 4 6 16 0x1231470b0264f29b282a38592f2aa15d458de4cc2d4b3189bf428c7e90b5184890b45c55571356afc8891791a1625e0fb439eab45397a5254a2ac4293f5594aa798bf48badc2ab41978999bc19c8d55a9e7b1189828d5a5dcc45b8a75dcf60ec50b1c94bd24aab56891a6a5bcc4156a79885593ea71f67a29e6aff14e82a6aa501f517569e43ca8d4a54c7993c94998d23e8934d85467298bf54a05299e5e8bbf4a327aad559332949b5b82c69c99dfa4788f28c63112ab56a9458c9b8fa5eb792c4d8a16e9b0994a66225e899473156a9443d42c31065297e44c5d9462653693a940faa548d369f1764dadd5b25049a465464e9f24ab74d853cc498ce42776333894a76ad3ca732552b160f0312d49e4a2872313f43c989d557132aaaf10aa1c9c28d4e419235784dd554a44c1fd0eff13d10e4caca3ad55fe93aac22d3f252ff4b53baaa9687150755781213fa1e762433b4fa9498aad3627f17286a502a6a548cff3fa1aae262449f13f55a26579bc8b9434b556a50ada962e4fd1e4f255688aa7b13115899752305d5169fd54accf52d8abfc8aa94217552955a26cc31372386c1c216ffaa84194eff2962a15f2d4ce1b115e84e6268508d579fea309ea4a6f27a44c452326e26455117fab441caa1219ed8c2fe7b4194f3326691c1dfe4a5230919ed5a835790710626e8f9fe371f5124450746abd469f05d48e26455fe10f3f0873890a46cf42148d9ec4c14d5a3a91aaf88826dfe3fd2357cf60ebd17a839114544fc954650c9083b1675d4482cedaa1c5d033c8a09e45062e55a26262247951e4f2556a958afb (by decide +kernel))

private lemma closed_9_5 : ClosedState 218 (rootR 9 5, rootB 9 5) :=
  (br 127
   (chk 9 4 3 3 5 16 0x099284b928c27cf651c4450d358aa32454951169f919528958aa15721169f2321bc4fa6c8b4acb41c632232bb27d2a12a9f8aa9c13e41922a32565ab983af427e95226754b84aa630b9183a8db3f8889b1169d92108d4190cab45083a29d41d5369188d5191926c8d41a560e0da8b1f4459464f8ce2d71325616939e40ce8b26e16991118590b4aa029152853a2d71117332424aa4e831274f86760c978591aa312a25546a52524fd320c220ce3651463592a5148b2649743a528d2a614461189534fe9a94c2d7a15da0a5313089d4e8294a54b6a8d4b4325a09ba7a7f334b6c20bd4ee5a51c2d3faa93f17a55cb529a18a0d7c4fe67430954692da193ebd9ec442461feda8b2ab3f20e8641c5065a91a5343859331073f27e556171190ac62aad1190319fa472d21621d2946c557a2531329c51c554a12d28a7b468bfa0d134d25a28d5f1511a538a79ed2a2b6273f0714382d25d1a48853e7f1525d0a4b49695f1551af45593503aa548922691bbcb44b5734d2268d5191356a96224cc9515ea304a89a4891b11223295354656cb44fd0a1c49111a2bcac38a9e0932d19c633e86b4690a9f5184f9c43887d338f2a35daf60ec5 (by decide +kernel))
   (br 97
    (chk 8 4 3 3 6 12 0x044ca32c4ada9298a26107a2a96a32c5138ba84516221e66ab91365391322717508555889a947112c5728510b5ca321730b90946534b128e4a0f2809f458a26a111e51ae427cb144d4e11ea312dacc4d7207547ac45dc4d43177e851ae427d3f26b0f5cbf622a525644e328091927e0e4fd1310748d3fa285542c36224fd0f032a354e4b52e5193e25c8f52c5c26b0f3d88551490cd67e5149f91887a154a14d9d5162b1112d456220bf2b1469f85c1d72bd (by decide +kernel))
    (br 94
     (chk 9 4 3 2 6 16 0x04acf68c975231233d95652c545192d01ed173f96a3d0f529154b68e91c2c8f97e47c8fcd49aa3f235c852ca35ccd49a8a356a944dd4156c8e62146a509b4fa1eb90a352ab67614a20498b06b92cea59695ea348e4e25d1527ea0a2aa50b9b8a832317f31898a2a9ca2afc3dab451d59255354b4e6203599194d10e4a93e56d64969619aac50621c3ca5a971474049facc8c57c5546b910e1465f14d2b4652a0e75928d5a4794e25b59101a6a6a2b6b2a35ca944b4404835ca5e7e163b2a33454b6460be5791f19528ad52683138bbf451890c8ca28fd4a91990a0c379224fa8ec6296832b2a39586b2b41ad31b7cac1d506a1923959eca58c53f441e5ec69f57858e7647d2b5c8c54655aa32ed4a08fa8e769384793ea3568ad04a9f5ca942bd8a8124227d0d524bb93f21a289f93c8e17070c59f84fcb48383937254a994610f592455b551573d8a89482469aad3dc5cab23e9b8e70b09151865c4147cf6ad419364aa7e8a18b1f1224dd5a4dec7450f6a791818cf28511996a569a88ccd61e7b145315350f70d9995345e8627c998999ee8b0b4d899d3d0d1212c4f615a7b3c87b4aa7c47eb290a871741cfc90a5699853c5c5c5430caa3a2c2e5b070532aa95a9a2e2aa959d947051a7e3f55a2c5427cfd12b2d62862d35513f451d8b2da79478a84366ea1a3f59216436e321a2c8d7212a9f10b9bab5231674ac64a714628c2458a85ab48593e9b9b830902c54a856a56333b1174b54615516478aca6cda1ec439250b174126aa754a88b28d0a13efd4d48f89f23a8cf2b95285c936489770b12243c5c4d922ab12daaa7a6d17625d5a5788f95ead4d94527a96b152228aad51d732305068a5cd86468c8c514137ab4b92168f96a962711 (by decide +kernel))
     (chk 6 5 2 2 5 10 0x10728441cb35cc3416651ae4a595bf496a1a23d378a91551813f2d4feaa8cc554aad0b97e94a27f1556c9c4b555568ad88a8215a4fd2188d561a13fa1ab62b13 (by decide +kernel))
    )
   )
  )

private lemma closed_9_6 : ClosedState 218 (rootR 9 6, rootB 9 6) :=
  (chk 9 4 2 3 6 17 0x10d1728c94a8982b6024ed1f2731362a94247514d4f211f192fd0749ae62ebd051acc9b09b136bf4caf60286c2c9383cd6c9293916397c958aa51565bace270526a1327d2854a938a58b82f53647a950d0771aca143c8f5284da8f0f98c4d7243445d0189a95661769dae4b383b0c2c6462f5410d6a512b588fa58d4abb26e262f52909544c898df4952963410954da661641420e2eb125a15b82ab33914d52c653107d2849ca160b3d91b0c8a90b0b0474dea55182ca8c9520a21e32a4a9451adc3890e4552351af42544aa8c935e88aa8d6212b82ce450c7d9cc644560b494c54b5d458234e2429269b22aa31365da94b1538a527a96887cbd2ba48974282dd254b050858ea1e45883c1498a7295a1506bd618b2a868fce54918612ab12957656cb43e9432b04b6ca6b52c762f135c84ad7415a41cad76b120e4be2a25f15558930adaac1d155e91d12f54d2a56a3abd98c4c25d15589154c5035ec657e2224495a112ad52c4c2ee5622a4b51991a0e3e0b952cae0e10ebb2dc0d72d5da94ab1652b65b41096c1d4a2ef4155cae271712b19c1d52b0b839178f825abb19d4626d5b41899f44d8711ecd206b898ad19c9b559772f0951fd76419a44a8858fa0e9f5e891aec9894b8cc0c18d36569271352a9d8aff (by decide +kernel))

private lemma closed_9_7 : ClosedState 218 (rootR 9 7, rootB 9 7) :=
  (br 98
   (chk 8 5 3 2 6 14 0x0a79f45fa861f63f332665e85d52c4c144975da9c456029584fe66bd25aa5898358378d68d5d9564daf459c9196a954e26d0342c11b295393f8a88d96aac89879156a796a9686ad256538b4ccd0b8f82673d56cfcbb890a255aa589c448a83c92e8891b3324c4b54f235d850515859bc29a94ccc927d25a25c3c9ad7717518bb28c5387d2254629d372d56895cb47911a3a8b69b019d4649cb4fb0b11a97a464f84da464f92e499f666276a314b5194e2e0cc9692c31a97334ac17e5a3cc8d4ebb5ec1c9f8a7cbd118984867f13242888799eaeca3839054463e52c0d691a973383aed032821770796c4e2eb7 (by decide +kernel))
   (chk 9 6 2 2 6 16 0x14d0619f4fe939371d032aed7a9504da4f0552869186811131953695176992157b070b3a0482824cbd198a9f48b04b95d361f576952157aa3052a6d86859219584dc1672216a547d6e20a25b3925e9dcc52e8aaf42a5194c63a48e0a5d4858a88ec2c48c3396cea4c4d69b9ca941368d2149745a2e0ea8b18645a720ea8b5ea2f1d10b1552845a948d2937b12e1ad4b3982adca190509b5ea0ab79fc46262c4650931d4339f49b51a949514996a7a9c8a199829552939167d12f46a865608b5bdee261ed770501174f5184da2d0abd2962625498946a55dc560eb90635288591a97a468b4d90b07942aaabd046a5d36b710b5d86351835a1ca0c8536a58e9191c50b020d1653af4a550537438a8ab25e29e9aa52464842de66bb44d2b978b72caa28a745d15368438da75aeaae871d25e4cca78e84bd374f47c53a3f234ad7607545d9497c549fa5a26c48aae871d898b2d0c575164ccb616bd8080fa8d4bce29b13b136971312ba0e261536d11a97ade661654d9635f91aec8980fd2d469192a1ad3125d231f66644c9526d330b14a5b9622421cd2a9b14a1be6645a8e162528b165418acdfd1a37af4a08aaa5c6f85a9441a164da6451ac6271583ab4097c4e17155d91910b899438cc555642d0115b1315644d0b0acc4d1d9c97d464ccc4518aeaaca78a32f699aecbe27152ca9785d8a8564aed94d297cb5362555515b1350c5c92a3eccc4c54649a644f95a15a8b99c5617075e85b55189af60abf (by decide +kernel))
  )

private lemma closed_9_8 : ClosedState 218 (rootR 9 8, rootB 9 8) :=
  (chk 5 4 2 2 5 8 0x01733149c56852e5f515397f1d1438e893cd423eada1c757b0b04ac9b4ca9e5e5b8a341d7ac3 (by decide +kernel))

private lemma closed_9_9 : ClosedState 218 (rootR 9 9, rootB 9 9) :=
  (chk 7 3 3 3 6 12 0x026cbb83a3a44c5ca275186ab427a86cbe26c518a9a899a8a3a8994a25f0721a62c8d7217f191195fc75078baf42f63a2f44aacc3eae61a23e99cd58b0b055acc26556555451d0bd88a4ab9166b78687924e5b84dadd8aa5222528995596eb389c1412f43e3aa523abd042c457b0d41d72c3 (by decide +kernel))

private lemma closed_10_1 : ClosedState 218 (rootR 10 1, rootB 10 1) :=
  (br 91
   (br 137
    (chk 9 3 3 2 6 18 0x024e94a1ea55042e49130e1f050fe3f4408d32d45814b7961a832d12d61cf49e89b2b733258883fb0c43d568b82cfc4e48dae93a14e4593a24d4244ce41129d2b5795264e91d04295365690a50913317e9314a43dd3693decb317631831c3cf749d36a713a2b68253a9e8f8c69f86911b714d95924d5e8b20e26c4e9fe629b82f93b0e7a26caf4fc9e93d9fc8c2b6924fe7b272825264f298a83dd168aa368a27446d3ac304ec9ce69b28c57e364467e2753d7ba4e2371f0ab40c9caea7a4e9373fcd99c54e7e4fd4552dee2ad4b93d0c4fcaf93a4e4af91464786b4e9560ab3727e98a75365993148c348c6a7a832d15e4e53d156b3d3ca7cb480a5b419f92d13631d06371f1f29fa3241cb30b3a9a965af72469891560682455314668649c3d160854dd0445836a2d728d294988a52ce5a4c5274b62b530d23c88b46c8a9a536f953af42ecaf9c88fce67ea09414e4af2733f939232228907f358449ad7685a94294a15dc1c9882be234b4fe0e2323aa44c3448a70813791e9fa166b52a2c276ca20c8f22d5e2eca320c83a2d222326908faec2d4abd0a529e56c9c1a54aab3f9222953f4584522d0b51ace5a0a528296a7e6dccc452929e14a4588b57a25fa0ff4b057d051251aac379568b4e85d4c4af0f2a556be64b17 (by decide +kernel))
    (br 140
     (chk 8 4 3 3 5 14 0x08dbfca31318fbdc9d8a77fa0e0811b54e458a730e6a8d9e888a8b2511f50dfe30e63357b89ec1cff0ff9ac7d47032b6838a68ab8891a8b5c88d1371034d52a0ec323e2460eafa2853697370a5c8eba52c53bde9a09f35d2c53aad3b3526e83cb5fe48d4393847c8b46d1423e8f29cd2f71ef2d98c5c10e8525b27368aad3d2726b254e885c3c7f20e1439aa2f4f4ee1e5264e790da9684c4913f91245906c39abdc85a6293832cd4fd2765d459355153b49e4aa352821e2e11b53d3d3a2eb0c7ba922a74b8bc9d02b314e4ed4a8394f8b93526e5da9dfe29c534ff17939175790726c244833491a24f2d22c5c1fd660dcaf8fa0e4da2c0be4d9feca9a50a3fd1aa7519111470710743d7257a2c8da6e83a4e08b34a148d5186906942ae4f2a79e84291a7f9369694f9aa9c59851bfe6b1714f5ca2deebd (by decide +kernel))
     (chk 9 4 4 3 7 18 0x0234a729536419165cc14214de3fcb929506a305ca9c88d048b918f71070542d4a29c8b0b946c143b94ea311651a6d418a9353fd2d1355049b8aa16a398af414b5951852a8e522d45aa669f49e0b030295ee51db43dca3b6a766a4cdfa4143b93ea38a81464ed66663dc7953a6e7a2ba53a8c29c8b4e959aecd429c99c0d373d98be4519721ee42ca341676a5085a95fa3de2282ae51620c5ea0ab907f5587bcc516a553acc7f8a7459667c8b93fd3128298c545990b3b9132d5188b4b5ef171867b834ae52d4a531458fe28c43e7a98a4e22e671509995ea0c465a22cbb21e9b8fa623dcb393cfd7a29a2aa529cc9c2a3459389b28a8b5792961cf5f2306a730c4d987294460628d314a4408873fe962f45ce962ed3eff13ec32673151cb62f0727a4e9469887b9471113625b3f2e683055989f8a398cd529818f78b8829469b0cea1a92a522e45d5f505ef317c87ba6d3b1457b8ff6f116930daa88cca04a388a530310316b2ddbdee398f25190328c9398a8a1271bdee51a6c0def74d97651dbc8b618a2a048b24e91a4d5e49d4af916d8295d52cb45289d7c8f92e6971783c9428c8aa4b175284088f29d17170778f89b7ba7c5193f159a88b8814d5ee0fd4951a956624f1747c54c9f8fa83311234c63e53e2e48e4f350a722cee2153646c544cd17074b4469024cd224584ea6ca522cb329f179abdd7a09b4885152a349d2462bd0b4091a1c5230e29cc1d221170b52af49d92530c4b64b3f93ace0b01 (by decide +kernel))
    )
   )
   (br 97
    (br 123
     (chk 8 5 3 3 6 14 0x025abd0a5204ee4dacc535431853bace6b1714550d4e09f9aa6d12143137add3d459a93e9b0ffad856e9f358189ba375b26d3e1fd7a22e812f4f6a75282866946cd6622754522e9ea6a4d65b1128a1c86b27ca9a624fa766a0a9a7c44a2cd65aa526a9b89b937adcd52da793d93af567191038c9f22b24fe7288c9e0a09b9bd343693b88a7c2be6f5393b49ca54f93b57be44bd52598b590a9b20a8894b3b276a28fa8b4fcfe4a2a4228be929832cce29f96c1c46d494fd7a7c8579425594ef998888a927f13f888a7ce48c91654c454b1722e156489174f29e9e9365590f3f88acc8ba0e2a711122715989b2ac559c67ebd96840a8e13a52d3c9b3f89d881a0a755e0409f53aaf284ab9e8a553be4a787f2beb652c1669e29e89a5a74a2cf5f21fd5516654cb53d9fc464b13 (by decide +kernel))
     (br 127
      (chk 7 4 3 2 6 15 0x12b44d0712d88a0a205059aa9c29a7da6b1b4454a9880d68f26e5e12b4dee28f51a963226c4d86b28d4f190a353bee2a0a331a56a711e98cde2625647abe0ebd2328a91929f154ac88a2a5e9278ca573d359154ae0a0ee9bbec3791944cad4617a57cfca8cae0e9f0855391e4657a05f7da7c80a6e8f17aa704dd59b1cb5f695c1d46142518bb5390757cb6271726a4d54608d98a9c47cde7b03 (by decide +kernel))
      (br 131
       (chk 8 4 3 2 6 16 0x06940c44d72bd16a3cbe4067b2cf606459033784467b033e61e9d2042edf24685582a843e52f05d226979b4de50cfc7cc3d168190539a9481857e33030754ce5b175e84154599dbd277ca8c07d4de0695a0652234b54acb388850aec8b7c915465275e82b67d40ab329115494cea5092d354a5d08ca2d0f37af65e2770f2ec06996a5f3f5e9297ca2c13fb8d65172b8284899c892144553d2f47d99a2c0fa6b17cde22c85224b69d12795cb41c45f8884552a35469f1664cc9e9374f6224460a46cfc28c81928b54ebe53e87095dcd468980b338c2cdf3f2272b9680ee6f9f86f95a5f0b2ee0a9e92b1052e88b529025b928792567ca8c45e5a871469da4f257d897a2c7ca4abb87abc4165610e97bed5e1f64966f175d88ba56bd15e1bc6347be5461299ea62f98785754b2f088cac889029b03099c7940aee6e87cf606a7 (by decide +kernel))
       (chk 9 3 3 3 5 16 0x0bd234274fea501caf66a3ed1929e95c550211e488f219d3b010cefb52cbc40976469f28703ee6a795e9314551a7ca8c1774f0775d89f9ac7d14cff597da3246421e02a72b24484d4d68d52bed2b978296328f0855e91a445127c84493a910fa8d1fd4afb51a7c9287da232d4956698895a75f25d8f951c4c9494a15ca59348329c295f3258a85868b491667c94f4b66a95d661610b51a949ac5443acc92a729ac16020a595a0288d2c5ecf6324ac8927450cf416444512f91253fa32814e911415222169599c539ec8f52acc7ca4a46622958f9388f641511448baa911e23c8d2387b2348f53af6261152e8e253a4afb14b010814d4e241a4a53888ace32808a7a7ca129d01aca1c1dd562ae3207927d22448fe777d9313e54ea31113e495ace4e0a62829d44a56f904ed7697290a7a76820a74ed2eb69fc464a296b7d3c0cea5a7cfc8887952acc2a6228996a63138b842e6a42d7afb07b4557aa70a75ec4c21e0211b80aae5613e92902a508740a25f65389fa94894c6271797abc22a795e9270ff3d21d6604dcd65e9ecdc43acd3e17b150bd275564c636b32954e45c54966871665ecf493cbc4d64e22b4f22a38a2519033cd7065dcf50e49e5e9f1661e5f252a9df620c29912989474c5279ebe493af443a4e27b1b22e8eb3252829154c57a415154c4bea8f3d7ca9e270f (by decide +kernel))
      )
     )
    )
    (br 127
     (chk 8 4 2 2 5 15 0x044c2d53f072ba569294465afb0fb26caf5294e1128cbec9b55c88a028fa5a8ccdc115373386d3d88f94ce2a74fcd409523a1df624698cb6261a4815391908f468eb070bafb20f590fb94a6207588c1d1910788d665a7ea540a8a365b0735a8d3e3f441d0e1f683a1e9a94d2ca305794f2d88c4d4a1944a8ca44bec44a03374c412b6746a5b1f0586ce95a294da5a5b199ac5c4d54613753a7e7a48c94a0a9f0954154ea58fc0c47c9b4666e5793723f334787d204454714c4f2952068aa3c358fe4d5530d22898e2a36a34379151b51a9f5384652a9f0714a91525546a723c529471f08f96c4e2e3ed13089cb51b1126615e8d07d479370714ccb688a553e7596c5e0ebd (by decide +kernel))
     (chk 9 5 2 4 5 17 0x012a11a874667a4d41f52b1f9889ea1d199d81864a458fa22c96c947d9da9416a878887d829118192346ae60e1463721c1fb598891114f7da3f3546ae62e9f10743d7a26a92d3cad464254ad9b93543c7c286067ca9707092c1e5f0f5280f2873da950512f8ba0682a3572a709aaf443ab6322f43ea8e4f885a62bd2344d541b3a7cf93ba541dd3e2368b504fb5e90b4edf32f41427ea924af92b4ee174ad1ec9f5991e87262529314aa0a43a9e3e4e53d2772d11f31153291154c61f2f043cb496a533d4be8afb03b2853f251315ea0a284a592be60e234614ee83a0256852beca741d0149492be43e49f59892a960e5391e87a582e8fd4f94f41d195e91e5b20e8091e8cace8d1193b8f947aad2a03395a77494a7529f2fb1638ac7c45525a5a870797d145ea322b29508f21735b1cbe3e0f295598bd53a0f318babc1f7577c8f92cc19cad1ed66875297a2f452a1e1e4c48d2ee98a468b504968b1a2c6f8aa635313659d562df6321d4af912a52acc9e897c553148d7a52c3d4e222b324af929c22caf9e897dbc9da8245a3e7ebd8383a9f48b272918a5071a5c1c4992a52acc88a3e5a23c52e0e2547d59a964aaf08cce53752a8224719559231bc459f62468d889f4ab07b1a4792ac8d4451650a965a464ad2e47ca3288a0e20e953395aa592a9e2f13 (by decide +kernel))
    )
   )
  )

private lemma closed_10_2 : ClosedState 218 (rootR 10 2, rootB 10 2) :=
  (chk 9 6 3 3 6 15 0x022f032cc8305d8a9959672983a1e4844f97f2913f48d524bd4b4089799c9f52bf40854ba7d2b2bcbb9487b52c1c25d5212d4ba369f2bd4a4bd1b224a546a8e2e04d90f7f5b8b746cd48189ccd546a50a6a9cada163091b35091a367f032d0e1e8b59a26a55b8a551c5deec3030a158629aa189d8db0d6e09d2d50a45c5f8bf4b95e9f8382867a4ea7d6e4f4797e810a9bafd2fa69b436902fd083afca3a68bf1074fa8c834adfaa93ab0e5214e309434788f206799491325e85a369f253035b88da3d461218b92b1ac28b6390a8e529f83b0d1a242898a91f69f13f1b5182354d1a8ba9f227035b8aea5e90a529f29aa98391326294c0ca91469f7eb0d4aff059a3e3624f354e493cb48388ba45671b12229e73035b8aa94a25e9b45ce49f0a15f89f5384b85141a2566b71398d95910d4ece52d101c4a73339092f50d0f27d3991c1c2ed6e46cee1073f12d9189b9794f22636b712f95a46a307145e56146a54a53d9193f8dc1d3e0fb4d0894f8d23a9c41c4faa354bfd8705 (by decide +kernel))

private lemma closed_10_3 : ClosedState 218 (rootR 10 3, rootB 10 3) :=
  (br 97
   (br 131
    (chk 9 4 2 2 5 16 0x00a5172a31c53f2104868a85a3a7240c34388bd235460c65eafd6653499af54e528bf21c9686d2067aa913fa692f9d97e27e6f2fc52cee4b03163a696e4e51615f4d51e4a27e6f2bcbf9dc34518e2136972fc86abe7621c3dafc57cbd16bd4888d2144894a46d14909214b53321a57c968a54c9b25b0b938929c4a591d343890a4da1c4891a1bc9121ce21844b42d0a4d93348c3890b4526d16bd24aa992d1867eb4a1b3b4f9334ed2587c443d844afd4618d422051b5394a21a29abf11745a3c94ea29b2551c4951609396e6e854dccc9fc2c869112945495e712149b92a633b14d93a762625798e1b1b14b234f89dcc50d87be43baa654d7e26d3e11659d341beb75303da5d7b2fa793f0bf8088b26d3f21ac821a915f95e1c53e13e432ed644689f246b6b726e9288d56e4228ea6a58d8a0cfd334dc96a83271554feb25b8a352ce49ca7e91859514f54d20217aa34fa5a9e923599192f46c489259ca1f0d26e2469fadbe49284fc955525a2de1b39adcfe7705 (by decide +kernel))
    (chk 9 4 3 2 6 18 0x002e7f17c4693aa70409bd4e97112bf1521527d4b91229c7c9f53a468899178cabc54a5d4a830872bc897d90645c86aa57e4d8971fcb31638ba1aaf08babd3a36a9440aaabf9283facc3ea4a2284554afd169109ca1e5e937a2a77211399fa8a9dc8c29e7f2f28a5489f26e915e84f922a7122b94de071910e4fd562cca94189ddf523138894548df21174be9e5b68b1132a234bd488b0d34bda2a3698c666a0b559a0449d1759af43f94e56c2acdd3ef913a4692e2cc59a265faac9b0691f8de97a2ea711a9fa0e722a4a711752d1b9cacd222cc892b29d97c831525ecdc4dd3926f27599131b15259a44599f2a714f2f4fc461a2aa1b4538bf59a0522878a3ccc4369610d9fa5efb8bd15232aa9aced3f1128e9c95509da7c6d3d89be64a8509ac051921680a2e44d179ca5c48a029c8af89c8d7a22e9722c549172312218d2e4e5130d829171130d3ed1310d5f93626c1bd7b3b4952e4490345e469188825e427fc048b87512e91273019a91792bec908bd8ba4b135284957e3ace426cd25085d448429746f1255f8ef473ac35f213744c444b9f30d4c5011f32517a468fa2429a92311449354e490c464649c40525489dc46a254afb4fa8c9294f0c65fe2ebf14b8b83dc5d02a7216b39a821693d353ab3093a748da6c0c4ce6a96c5e222924d9662fca78ba049c89f1ec815f94e4fc56e7f47083ad89140a7d671103aafca72ce730510518d3f20e7224ebf4cd1b2253ef911a46d3b828a7c6df30f8682062f35117051213fd36a526a48d332668da872782ace0214b8bce44e65a46d0413b711ec21d366d4589b5989d20c8693b81a2e9140845e7290cb54a20c22e1a8193f8bce51b1117e112a125c8b0da9b2950651d3d87be626b7 (by decide +kernel))
   )
   (chk 8 6 3 3 8 13 0x10b1ec4d93326e227c888a6aa320e246221ed5b4509f4d8fa7dc9c8888b9c827f554895b1196c4e16146478f6b30f95182b511a29ed66af27259855cf6b348859ce65b138baf447893c450a2271b09ac6c92c4df2a308351a271157aac3897a22f1b42d6606981a2cb31671707b505164b62e13345e5ab385af6262f49996a53a4a40c834853989c444fa1e41be47c93e27e06267072d617054dadc08fcd505aac0cf95b8f946d7a089a5e228daf47b13e989f2b751844a627cc6c89c4556ff (by decide +kernel))
  )

private lemma closed_10_4 : ClosedState 218 (rootR 10 4, rootB 10 4) :=
  (chk 9 5 3 2 6 15 0x014b87cf44fe662a72b55454aec4bd1e62fd05daab314adfa94c6c998449572b9ec4446e5650d46155534ea4fcac4991ebb12b89977459889b09bdb642949639f94d9384fa8c9799cac23ca2a5e56999292f48991aee7b0712b86895a74ff518451d413a559ebfd5a256af1ec1268893aaf0e6ff95a8c167134b87d0aa93a2aaf498711434be7a86c4d16ad5e826a9d49893a6b1b1279ea7546ff4f92b10695c5c9e8af25d7e4393d2fc2857e3c93aa79585794724c9b5fc94ea13d499214b8b0a7cbb43aa40559297449d0f0da2a844368a890bf40844493c9502bf34879484272bf1ae52318f33d3ea74e307095c844fa731740d2e27c9729e1e07f494a743a7d0f14eff8d94d206879454fcf44f4535153e871450f2a79e87d92a5e0e850388bd17a3ec9ccf2b17a44e1a3e9d57e1771146dfe14a439dd5e46c4a55e8dc943a8fa8daa416c33d14ba3ea24a50fa3fc3e854f81a4a731cac8b86b2264e4f5fe2fca6a4f253ea7ca54ea8d86fb (by decide +kernel))

private lemma closed_10_5 : ClosedState 218 (rootR 10 5, rootB 10 5) :=
  (br 97
   (br 81
    (chk 8 4 3 3 5 14 0x02428a91217a972257f2705da4e4665b0d2564fc857a94c1c54891d252520e4ba4d3e17e9d1f48708aafe5685123b18f207786a4d7e910514890e428fa9f12d4bcfa3c90a1d4931f522975e84d54f2f12b538beaf0714ba368a8b0a1a711ae0e17c2fd047144a7d1b171014f8752e5218380ea3c9dd22af03b9d5220ba4ecd5122ee674d52e2361265a7d13a6b46a7e2ea517637a062a3039788517c928bf1517696a5c9aa5648a2a890ee44a4aa50b253c9d81c1d3e23440e0f2f53838a4a4e9132b22634a4445696456369f5f81c51348af4928be388a54486f17c37a948983a7d5f1105d888488fa93cb54a46c2ec9196c1c06a7748a9426b012465a9088d1e4915d8969dd0793a5c4890b155e891cb52924f19089a683e9123bddca591246cd54a4de2b110779189aa354a17e2b1b0ce57921939614553d8dc1d3eff (by decide +kernel))
    (chk 9 4 2 3 5 14 0x09f43d1725e2c2bb43d3e2a481579ac2bd3f4950fa6c84539124b82ca052627b0343d3e48afc5794f5d8912bcbb97a1e8706fb6846caca909d1be424853f10e2d54945598bf1526f81c467a1173ed164b2910f579763c8144495da1ea746857a353e27d0f4e89da1f112460b53e3b8df2d4352243c5da4f4543af4a28af2fc57903179694724e96cbc25c205775997c5cce21e5fd245165e5f4bf17759bb89fd2697179487125e5793e2052e5f8bbc4c4bcbccf170979796d9e8599c497a7c3e2215b14f7721c5c45d3f4ad5e4d93f0b0bb90e2e5de231352bf417e5e274fe4380b2819ca572f24e52a731357848af57e585214bc57afe0e22641ce52b08153ca6db67295abc90857cee564890f070679584364aaf46d22bf888a909fcac9154c45fe7b2269c9132f88722643ce4fe4354d97a560ff1b0a69752c8dc8453a572f4f8bd095a5d7a253391027f8dc5c1ee7e29c9f4b88192e912069f8bc457e12fa6a8251d4f94bf44193d4393e13d59a2b6d5f947454489127122a9b9069f07d2e6425fa5e9e53c4427c5f93f4f9a893afd2f7ec2e1e09ba333f5e88ccfe529709f12594ce4acd1d2e4a607172561f53ea285e8873b48829e7267244276429f0b34fa5648afe0687c460e2fc8aa9c5397e2464494e9f246bd9e89f8ac6c09f3894f3d8dc1c27e7a44c1065d9097f0f88a5dfe85 (by decide +kernel))
   )
   (chk 8 4 2 2 4 12 0x026b5b88a2417623150a756848a57074be1616651ab5352ae499672b8b859926ad1158ba8c54f2286838ab52b85a2f079d8a305b49946ad03d8e2937e89f1ec6f5187b56a4424c49abc9b7e859abe0e1269126d470b939494fd1f50c2b67f2f145504b1cb5fa232436033f97c5c4f425c919fcbc9fc5d5a0ad439233fa3c46260734fc6c2bd26ad13ea31261f4910ce88a7d46970715793e1f46905f19d1b3ea7c915189f4dc1dfebd (by decide +kernel))
  )

private lemma closed_10_6 : ClosedState 218 (rootR 10 6, rootB 10 6) :=
  (chk 8 4 3 2 5 12 0x040c2060697881a04bd3c946a750c2928d9dc3da9c979789729425ea2b929d472b25625e068884893a42a5f2b5eafc4f54182a8e25c53c15119592b27eab0959b495a5e7b05222a54c60611195c649fcb499a931548ca3cc57a53d4714950545ad94b91cae2f131364c6362448da7e7e283050753894f291235392f4b5055ca7c46d462048f5797656d133aaf6562f24fa52a3c6c5055196a532b0a71c4d63d92e4991ebb2062f07 (by decide +kernel))

private lemma closed_10_7 : ClosedState 218 (rootR 10 7, rootB 10 7) :=
  (chk 9 5 3 2 6 15 0x02fc3b92ebd17e9f48d2b02e69b479597e2568dca92122a9aa8d4a2a49f2fc52cae52454a714a53a2aa30498aa157b1b13e05dc0d43adc5d0222f3513f2d5282fe9a11b4d9ec0c46a8696c5e52b708d275462757e2957a1372b07d5e9172f5455fd353f9684deb69fc0cbd9ec4425a974557a4f45390aa90852951553af636103035b895ca44ad2e204b79f82ae575154cf49f93f54cb42ec914792141420d1e959233f4b841a3d4abd88c4c82a6a2268f14f234c426f2d85a2690a5c9695f155e93e4d6561235397ebd17e9f0a5908a5051d354abd969178aa3e364d49693a858a726e468da7d6f0129a0a7cce9a8dc14818097614da8c4452cb428546284379c55e5392f059592941425e56489767b9f891445154280eb615d93f56cb9171a3a7e94cb6164d8a6a944cd764dc1529919414f41374dada829fc163721031a7f518896d9494228c26f4d51a9418ea3119691b4fc5364249e5a949d49092d38a860b2b4f895a444da569708153aecaf14551e5a11a610c6795d896aed36a984fa472d13e919d6561239ed9cc39d636a325614595cb4959d55e2bc126bf29c8f51e1e3611a9f29c5388e8f5d9c446d3e25e7a172a395a157a2bc4b921358bbcb62614f2d9191ebb0bbdbc5192f3396cac4cc54cae0a4cca6e1e5a42c6e2f07 (by decide +kernel))

private lemma closed_11_1 : ClosedState 218 (rootR 11 1, rootB 11 1) :=
  (br 125
   (chk 9 4 3 2 5 17 0x04ec9ca293b1ae4f071272ee0e87a7c3e4aa24e899748710e7f59abc10e1e4967e8d83ea7c9957887be4b15644a52e19d1b4f9f4af508a691a9ac4572525252ea42a4af902b70b234ba42a327d496429f1218b896a9b2703e9125d90c5d5e83acc0b09accf2123693a8d3eb91668b89399c50cce1f43ec969a7990919495623e626a752c5441d2e11393c04243358ba4f195794746535878a5454444ca1254a4f50f4bc1ee6245d66719a842d362b190a34866a14d7fa2e7d8ac054e262216a1c85139f8792c51393a5d1b0f28da8c46c85c3d3e1cd4e14a23c851e62aff5192724e1967f17262466430f4bcd572bd08ca569aaf54e2831321d6628426e5e2e452a6d3f350a9408a14c9134e96244cb152acc98a6a26e5e22697d2632bd878bd2742f8caa514a9ac942f4b14b83590a815293f190fe25b194962643962b30a5c55020a3c669aa7a26815292f53ca39a8792e6a7cbd3ea124e2cd2b43c54cbd4e17419e5e51a955926b114fae62efd (by decide +kernel))
   (br 131
    (chk 9 5 3 3 5 14 0x0242a9136508bb16e8b4ad3e5fc45bfcb72571154ae414d3e92b086232107d4c43e9e64222d469f27e45a2651aa57242cb708b5bc3ca727c3ea5242e42af5982dd1a28485a4e7d1172b4f89712e7d54ae40fa8542c7b7b91649d0b57ace0aa513e3fc49e569f17f22252a827d2864aa95c89b2a50b0974da568594c2ca3dc852b5ca038759a744394a2a48b4f622484f713e4582ed3e5d47c464a09746d1493a164fc8b95a7c22652a5c42e7e8720cfa2227d20d1aa9828486da80c9d3d27b291114b95e93cac95a7653d6f1ac52bdd3617f37a1e97548b1c4435a963325021c2c9b4f67e878a2a269ecfd191368ca3d1657c5566b512152838c845f828af28e2a958acc54458f715e4bc9e0a49e2b01065a2927484f7528579f62b195993f027e66afa3d3654847a6c34a2d45a18a585c848591622e664cd472b28a26d0b90809321428b3a7745b0a5e7e9e93b28e57272ca11a319f8fa1ed0b3c90a4f84c47911ef69729c9f879651ec7d214998446873f85a328f27d1626d751e48b51c5572bd (by decide +kernel))
    (chk 9 4 2 3 6 15 0x016a98c7427eff52c5406b9f8f743d2ea58e82de3aa58a91d4ae0a087a2d6e4bcfdfaa912e1fa6b29d472a2a391b53a961e4fc8ead5eeb309c95227e59ce662a54963a22ca4cfc5bc95fb171fa51e7a51e324d9474551b28d0f1369588b21a5dfe07b87a5d1b5388591a4d946977baf42f51e5151549451a5e98cd45ed66560ef2b24e9b4549b9054591b28d7a28e4e8f13645a2ea1a262433395a5dfe4744dc1450d134baf5ee50d133f515243055b825d0249d3226b310a38bc549746bf47f9ee8a84bd342dc6a4ca3553051454cd3725e909127bd363a9a94f4ad258a88aa3a8dbfc90c5cf74f8a5925265ef1d4ad3781a940bf3132a0a1ec409323d833479948e92124337829f54a14f51932ff0359f68651a57178aaf54e13582a942426f14f358284750e81102995a91d14390c1495cd54a23b21415354ad7aaf26a0b69f08f29a9f5bcaf8ea4b2144d4a10eaf5a835a7d132bd7b17296968d5d6e6a2be4e4d66e5145062e495354deb71d5a89ac9e0a0198e2993b96c9722c2b28ecd502488fa26d4a579fc49cba1fe6a9f5ebdd6701 (by decide +kernel))
   )
  )

private lemma closed_11_2 : ClosedState 218 (rootR 11 2, rootB 11 2) :=
  (br 125
   (chk 9 3 3 3 5 17 0x12928c25ea102365aa6a84eeb1868a50972ee7f292bd5251c7bcfcaf59c1c26b3f4b881504759c8979ef3f28d3ebf04bcadfb0f2365c8b12e60e08754c6c204a99fa5d7e1fc9741c204b34cbdd0611b24afd5093f54a144d566274204935392e857e8851f47ea420fe4ba0e4ab347ac4a69520b929e7f357ea345f94e4d54140828f3f4c54f3554898cd41529d9ac94fd59a645094e2348f25c5366a09d97d25fa8ca9d0208f10a7f4ec6c9a95efd598af25d52a587813a7f20d030f2bc1fc3f8a0bf47b0f5389d26aa0bf52e11a3da0525106a757ac4538545434d2a61e14eafa58a78dcbc0e2815792e5c88d2754ea39589716241e0654a8454843bf490c1c8f28d1a52a9d7616a236853f4a34e8a39269d3a842a751a25b0723cfd10e7ba3543290a3918814282152f859faa1a6a8299044a6444a8d3a204632a4409329fa744853a3dd21509728d8d822ae44cafca37e90f2a25cd355b2e6b8cfe5f35020c63599433523636215fa1ac3993535cbd1e29aa0d844bcd4fd51a953f1728e2bca594658a9cbf8d8b509d46cd4a517e14e6d274899a9211754a850bb4dc1c14753c3c5fc6e6a9920e46d72a34f838ca432a46db49a8a1dd6533d8da145d93ea304be1eb1176a35390f5fa6552ff (by decide +kernel))
   (br 127
    (br 131
     (chk 7 3 3 4 5 13 0x020a9f22658a62bb2462db2948e7a51a0a1ac99a5cb92bca8a9c8994629a42a360aa154cac2f8a7a7e4ec6d6e2948523434a740af1b4d9720e28d5dadd164acbb1769fa362f27d99943052ce29f454f5432954c8480a8e4fc4051733ad85fd341497e89fadafe8f2913f4fa8f2128f2d4c63613e549fa58a840d60c74551a3552a75d820ca35365296a84286ee428a958a9e5717 (by decide +kernel))
     (br 83
      (chk 8 4 3 3 6 16 0x0256a11f5622be2651bf44fc9d1fca3a793f526b69a8a395c6c408ab4287f5b86b25c2863a265fa85085989424ba345891a115327d25608285256992fe362726b53d3d1329cc4c4cafdfa104bf5b9b41472b1d82dd0a4e91a31a847d3d91728c993594d1432355a04ce3f4b75dc0c20a35aecf743c51c0d1a43c4688d534858e8a6d4656a30d63e91387a0212c98cd65699979150d285242406f69fa569ea64429234548546a8410aa32fd320df2b46cc636256948a7de6e29914619d2b4fc834cc744cac49f89945cce0ca7b1772b4754608a7d58a341ad021066b4c84d46a7487821e6b9199ece205424fe62857eaa42948d9a8a52a4fa235421314e91250cd426b314e94246c6c7d4c87f06b5da068d2748511d285ee2757f1b5b8b709d465353cc6d1e1871524e94b0f97cac07f4e9b442a9656791154cafdfa9f (by decide +kernel))
      (chk 9 4 3 3 6 15 0x028c97103338fd578909fb2f2c52e2069751a8423a82aa44288ecfd03469dd6e3f52e23afd1fa1dca5c6cbb5bc0c5ba3721038c15295b90f429faa950c4c09758a842bca950c4dfa1772314a27f4354882a52a950c4d6e830a325c295137ea2e2e51c97414828bf6d2729793b3713d235192e2fd9fc4e0614d9a9154d6871b08352bf48c96f2104d4ee6723a6d528974ad379fc0d7228c42d6ea10405131b3f4a5a3a6e8b91706f52a8cfd5ccad3e8f099a8d1b4792e27e265299cc4d6e03dceaa5a58979fce452cab9ca531b27f2f14a98a9a4fca34bcac5351e13a40ce5462c56f37818a1c6ca1a5623aa37ea5d5201ad772340d6f374fa6c3687e9330b4b91b1ee8dcc50a43c418bf1b12f859334ea5d3e0a6a26ada2c9f99bf40fd54d6e2a316a92842a49951e86a4c5652969439a9350695ba7ca998c6e2e13597ccd1b908286b6a6adc9a94d45e6694bf48ecbc1531d3a88b4c92e1ef4d4d4da45c03aa1532a12d4a92fc6eb6a4897a72999bcc606bf (by decide +kernel))
     )
    )
    (br 131
     (chk 7 5 3 2 6 13 0x087a772512f48c4d942872bcbfa19235b923524a991b0f555520a75291629537232929cc6d3f211374861e9c9394dd334bc8dced3f0d16ea1aa62949b9985793f4991acc94a62525662730515541ac61b0b (by decide +kernel))
     (br 81
      (chk 7 4 2 4 5 11 0x0529fc57d233f9dc5792e45e46a112343a8625c90c4cde10126b1d9bcbcfe09c9966f1d86a6c45e3a5a82dd5245c747b988810faa909dc963b174bafc8091b4d44e89d8d88125c3425e1b13102204899028d274cf038e84dd138eaa6460fa4ed6c5492d018ba9c2de8285885d052e9f (by decide +kernel))
      (br 76
       (chk 8 5 3 3 5 16 0x023a85c4ca389dcc4a19a8a945e862168124c7f0fe6b11d434ca13a6516a7136a2c2c4854ba0d6e1e5298d93526a98c6cf6bf15b8ea3622681c742c5318ea1e6510640cf67d11721c7d4187d80c6d5213f45a371d43c4588b899124b40451486c5ca7a4689c750a835b93920d0f0be0fa869a5071b85accad9133d854c8c4ec0e6a09359a6294a46a90bf40e3a87cd63614b8ea466b05b338961fd071b5ba9c87a3a43c3ea529890f9ac748ea6b1b5489fc742ae4a89c3d015989fa942cd139f91b42d352dd7f1d40606262bf4e459c3c9ca1eb786a6c989424c426b1d42a847d9283cd6e3646cb708917d0a9b2b698c2d6626a9d1367d2dc4150dad8fb1b53887cd49ac142af311c93148d0553c6e6e9f0ce4c4fe4fa1a2a50d42e8640c436b69b90d4c4971d20654a6f0143c5ae362670dada7d4f2f (by decide +kernel))
       (chk 9 6 3 3 6 15 0x087cdc24c812f8a1a7acd13226252b14141aabf352042f8b9b3a2693055ce6be16c891f61e44c44d3d06a55984f0ea7726a81a948110587840d7e3ab34d9fc29f1d8188d1130586891a85024d4a921e13b5f21c813fc75664cd312b73514f59c3e2ea71164d8832049a833aa50b26d031d0d22e927051523f927175982763a7598afc81a0a8b94a2429aa6c29536390a582a9e6e1d57e4149294e8121682a2ea559a7c13d0d458a523aa914a24b1d54a0c9c952818b113f8ec962e8590394a841399fc0c9cc363a9b8984fad44094394a0a9d106a910a42d1740a844fcb594d9dc76068ba264a48508e4090b394b61625a94c2c87a5317a1a5c12e815a88554814b89c767e81509ec2744e53b1d3acc57e45d2f013b054744b5b4488d9894b1b04da7e072305891b3f48c40a963b135386d2051d2e444972475174a502a109fa0541485358e93586ac49ca364fd2344d4326b1b8b8b1206161031d10b40a7e522b723246506173910f91a03430a19467b1b82a742260a10a5f0b6859fe3a8088bd3d2342d138783590430a853e56c263174169f1b0359fe2f1313e575351b4ff0b41a9566b7 (by decide +kernel))
      )
     )
    )
   )
  )

private lemma closed_11_3 : ClosedState 218 (rootR 11 3, rootB 11 3) :=
  (br 131
   (chk 8 4 2 3 6 14 0x0832769f0fb4193e93acc3ee9a9dae451d7ef91275483e9429f4049e93b9290f405524ed011a51646d0b4fa757e42ca0ada49c7d2853e54c85720d25aafc94c3c9f51422ed614a9b8793f2305397e4fe1d4f49d3a4854b1b1730b59c1429a42d556205d26506538a74fa1408748c0d3baaa8f258891b49492afdf22a50b27299a16691464d92e3d9178756c45cbcc18ce1c4b3488acc6d4e9f8289924e46d2759be50517e5c93f115a82e6228509f27ad44e67e54916878634fc151b0d071a29455982468a7188822c9757a444b93238a7d0f24296888ccd1b15f93a5b3b1279c88cd168f0b9b91b10249d4542c2c46d0b05a4afc5987da14f9167054fa1ea7868710a33a8754288588c344fe76978bf4bc914fca59c88d98caca22919c53e22d2f04dc6eb214a9b30a161f055c890a6d1b2aa45afca1ae493ace02bd (by decide +kernel))
   (br 125
    (chk 7 5 2 1 6 12 0x027d7e990995983291227e9a995fcd4b10a33e93a265665157f2903fd1d452e5064fc44a7a6246c4c66aa713144e4ab34c9460c60a198cd64a09f3597a648093ea35a8a38585f2e442a9c9dc947b22692acc265664fad6230d2021224ba1b115f8a292214529e6a858cc45015988892e852228bcb572bd (by decide +kernel))
    (br 128
     (chk 8 5 3 2 6 12 0x086ce421d165ea0686a6c868a1c15034349f4dadc9a8a6933254d63a13a5196e2dc991ee374d24e9bc8e0a4144dd1391a657a0fe89c0c32af43ea6cb752a9c4ce6a133254d63a22e13654a66631d04bd6d31818a8a84894c66a4d49da36992062f255a84bd6c938b59756e4c88b2652e9d828194754ba8d7abf14b8e9272a4438294a414a54d9175153148c9aa4e4dc74a191d93a74a59291d09fad88b1ee6649e361370f49e870528a4d9354649b8ea956eb3 (by decide +kernel))
     (br 137
      (chk 8 4 2 4 6 17 0x02c244a745a8989fc526b248d1c2ad524dc750b1b16a5e8911ecfe0be8528f2523ab52f67e274912655f1104c994978e8854961eb721628f257c8854e41fd6e42855cc6be5b547258e88e89b44c9420d1d9fa16222868dd1c8d9d49484ea8df20faf913a868fb1741c943884b4c6068b8b77c96929731869664c413650a666292be498a7b21085264b798c344cace36494409f30d2a299466231d07cc363692c3d6a1323d8b22768548c4423aa3244997cc6c097ad95d5c67f118ec657abf0b336a42548a78d824a6b9faa5032cc9887f92c5d6e1fd2145d460975291a4c6368b82caa52145d471d5a91723651a731d0b392c4444706b586859c742fe970feb32963b1109ca471d4b87f52a8d7ab9 (by decide +kernel))
      (chk 9 4 3 4 5 17 0x0038c0c81c956e18e231d07d0b5d2e3ab30244d73d389ee228daf450c22d6e2349188a14bd17a48a8d3620a5188942a7423b1142af54e0f94c6921a48153cd41fdf246d038ec94329164883f8e6910bb1d44c143f89f9952e5666275032c44ba3490524b1d2fe8b9024fc452e98a142a5163691142d1b3e86529c53a7c9fa0d129913e3190218e6223a828ea328dc630c7257ca8c829f2204f90f6892db1da693541493be45ad3181a771d9286926426c99a7a2e7b137496aa5b84fdad32f94c6362dc7b2664cee63dcfd553321f5f260d123dc749f88ad442c4ca9a634b9f28b827c919b9730b10a8b23a48a6c51532f908ea9e667b888a7a9c1f5464cbe636bd5f8939369ac749fa74245272631d4ec0c8e91d13d3dc1517879065f8815393e244bf20ca72d69f4c96b24c43d6b38cd4a78f94894f8797e083371f53e855e823b55438fe49c3c8303f9c57a9f063878714f906995ac6c13b2742e7e4dd7e0a73f29c3dafcaf10e3f94f51ca7ccd3705e97e6e55c2e7e1ec9b136652257e678e8329a47b2044767e991263184155a2e14e55cfd323da75061f4712bc578af3da752203f85936bd1a49105b2ad7a4953a712243b93625c9d3e912994fc449f816e375f3f885a236d5f8117af96e36859fc4451792afd2249c2667f5b1314454f9f9255fccd170b12e902225330b10509b6b5569f1b8e91d49441555a7c6e1e0be5c92f5b4fadd670d (by decide +kernel))
     )
    )
   )
  )

private lemma closed_11_4 : ClosedState 218 (rootR 11 4, rootB 11 4) :=
  (chk 8 5 4 4 5 17 0x0026512b798ad450c545157a5ac1c2fe6214e29cd33110798d950a2cc4e626a724eb289111e51acb27a3afc2fceab2a6e4a11e28ca3c94a75fc9d0f9a8227275f8b314251a7c8a824a3e9211749d46629aafe362fe2228c49e92bf83c349584fa860e021a5d3586a9b3f46c98a743a9360b49b1fd359399c1b51e3ea7d7e22e9593e2fcfe9ac9d5f255a829e7e4f61e214b50af95d164e15e51d15552ee5a13f2710a28e62a706728d361f552bf8d88b90aa72fe230d5e80733ec9e2b2529c24f258aa854afb (by decide +kernel))

private lemma closed_11_5 : ClosedState 218 (rootR 11 5, rootB 11 5) :=
  (br 127
   (chk 7 3 2 3 4 10 0x01292c67e578a6c5c4f973358d846ae622236a1046d4279428909f5469f2a54b1529a29d1b8a890aa64fc541d60e71065428e24d51551a9e321471b1272652e96826c5636bf8089a848a3c4788f52cd5158d99c23c9b528a59a84dc6c7d214798aa8c55622528a91e54602953646d3e233542a5d72bd (by decide +kernel))
   (br 136
    (chk 8 4 3 3 6 14 0x02252b12f9a9fa5645a9f452db5469f2969781033952bf49fd154e27c5793ebd2d5671914644858d534527297a56851764fa56bd2754e2d4578ff4b272a5c4c48ac5670d226528466769f5ac9428d72099c9a9c652324853f23e0651a144ed0a9d24228c8f27d72b58685da5a958bbb6ae62a1064fad53b92c1c45e965384fd3d722529310e0b31675595a32b14bd2eb929dfa1fa5485a94a8f4f9215eae62a92c3c0faa94289f5c88bab653cf7355147d1464d61e9f895a1442cd52d4ba0eb95e92b4bc2160e2e49fcecb22653e2073f4b51b44d22bd14b9aa362773f97a0e9d8684ac90d557ab98a90d2e56a13e89a8ab543e4abf (by decide +kernel))
    (br 139
     (chk 9 4 3 3 5 16 0x0a710d4cafc409454a4a2cd532a11293ea6ab112249453cd566b9054c064a21525948a15893b14e5990301122a19a8b35c92f2fca31661c48323c8911e8dace6a9907d2fd02598832451eb186a74146a723cb99a858a02accd5450a3949621227b10aa70da9f9aa8429ca90a69f2c66ab97ea34102a72fd4229b0d6149aa85624d4335c90129658a84b946c54a8a1a15ba6c9eda17f6d0bf86d66362364eafd4607f204e244afc92887979460ff254bc92c6d7f0d0550aa8728cb32fe1a43c1550271127a285d1b5212aa8487a564866ab392d35324685154289899204a3aa5355fc96521330d4942fcc62aa8562b504960e977e95229a24a7d8a89a9e5faa316a51a3d3e11f070b143cbe226fd2655e16235abc58a5d1e810da4890a7ea7d4222a899417eabc4547990a7d6609f4864f2541c3f8f620d0a2853e15f014949d04fc9cee83a5679253199792d203414662620c9158bf54ea522a5290a13e771472b16251c6d2f16297c1e1a3f44ba7e91a0f454bc3f4caa54d63225e52cd5158091509a8fa91a494e0cafd1571ba38515fa4fa9e560cafd4bd3187c347114783838a1428c97a3d15fa9ac642bc9d11e999a856d2f357ea3611b2bd224c8b2fd8ac057e0718691580c9c4392b329452963208f1ee4ebf0bf26c54a580bf486a33075990112b97a7e12e8acad7e28ea8a02a4cd4a5878488f3350f315106a54fbf44f854a172d51a07070ea5287519ca38a92b1469f073368a728cf6bf9ac6d72bd (by decide +kernel))
     (chk 8 5 3 2 6 14 0x0fd29426626b322a5a886ad5294c96252806f93a8d4a9f12f428bbc9d46bd5c8275322bd7a2bd4b2113f4bac5670709912eb10a94b9669d0b94052e0ea9751af5fa2564f8a927d2b42bf4b50869721d49a926fd2648180a5e4e132979faf65e21a9d21ab523226a4e5caf44c97aa310daa92b5e96aaf83afc29426b315e852cd52b59c045792e5248d4f9662cd4aa10855884287123e4f351499ac557a52ae5fb0f (by decide +kernel))
    )
   )
  )

private lemma closed_11_6 : ClosedState 218 (rootR 11 6, rootB 11 6) :=
  (chk 8 5 2 4 6 14 0x025c28b2b4ba62852064baf51513a23a9cad29d50a2a08581c76625e8429b44284693f4ea2e0a97153a4a9452cc405bcfcf64ad2f3d8291d8a83b99cb752aa44ad1e9891522a52a3cee21e455313fa1441a1e95a3ca353826c9d2ca62850691b536418834ae168f08347a2d2ebd296a888b9f820d3aa58c939a494913a5da965b175cc4c8da324a49d10b3195898a931b5e84693b05176a5096cacbb82aa425c7945d464cc4592e5da342a55395a929d82a7ca49438c8b1c165a23e5642d2b10aa317e10b89dc46d47a2e724652f2155998af57307 (by decide +kernel))

private lemma closed_11_7 : ClosedState 218 (rootR 11 7, rootB 11 7) :=
  (chk 9 6 3 3 6 17 0x1032232b4c421485a8d2e8daf40a2145533ec6d7b15050d6d1246c2267a98c844f52e989112763303273170afa2607055a82728d9331d3ecc57a2f62a206445528b931156222674b8ab5395f5bc0c5baa44c6731752c742dec223a9eade062dd1b10fa1cf5530512e2154a2954629d2d14ea58daf42956e31f1b5ea43155cc4c1464caa425ca913689a2d6eb91398b899a5d175f8a314eb72b645a3d3e46ca744c1ad4e991f5529d82890a2c23d3e54a8c549395364246e2eb70469368da7d6ea70d69952882a2c23d3e13e5d4e6424e5154762e4e66aa323a23a22e2b339a8a5c76562435b9c92123b1713295a2f3145636bf5a8652d490a3a8294ea514e8bc542446f4787d4b82053649e1697227151371b5f898cd411a45e27431f6470511a8dc554ea31234c5155da669381f6a3050bf15518488cb2f10b9acc447a268dc557e995ec042742651aa912714293aa67a4052106980aa446e029f4eafc506b6234d211a9b2dc7d9089994d90a7b0114e22d2e50cacbb548286f6b7046a6d1e3edb44b53d59e57274fae60a01f517332630b5f8a6ccd4713685a7c4588f4faed7321172468b9406b65d89690541ae4bf8dc5e2a28c4cd1e38aed2b22b1b1478a8999ad3126623e369b2ab0b22a4ae5b278082bcaac6d27389d430f1b3ec5632bf22e3283ea169f26c1f4de8f528a34ac23c93a7ecf1b2864b93e16599a6d1e8b82842d3e589368b236526164da8c53e8e858aae57b07 (by decide +kernel))

private lemma closed_13_2 : ClosedState 218 (rootR 13 2, rootB 13 2) :=
  (chk 9 5 3 3 6 15 0x01362a47f147a6a4c4da7c52499939364cd292569f0b59c6c0f69308f3dacc49d2959c6e16ad13e2524ce92b31339694d93c3617070b54c4f641e0a2868b4ec4c84d637171d4998ecc44d9160911d94da1a4c39a2c2064a45a6d2f058184fd3a912e4419729714329a9f2062e205322444bae51693081a75165a8b54ca6c262a927e2e459324349b5a9074ea8e16207390a1cfe1a8bc2e2622c8e899509624ec6c47552508c245826cce4f97c54a0d134c826e9289a2c56c9a10b6189a653a45c9956c2d66b70598d9625686d47499042c749aa9a998d95a4ccf6ff9889e899ac499a68994e8a94a9371b162244b1a79361a4a12756e56c2d66ab24e12f1713fa15365a25b17a0943564932c73f9493321a5992a9112e4cc9345a7c4a89594a6625532bb8392d49c83a86a6ca4a09299fa0eb34355a4a422c9756a1f17292a6c365e14f4a93f4cc42a4d2e56d66fd9a896a651529a851329d28690932ad1529384b8a95dc1c2aab6429aac5fefb (by decide +kernel))

private lemma closed_13_3 : ClosedState 218 (rootR 13 3, rootB 13 3) :=
  (br 130
   (chk 7 5 4 3 5 12 0x0048936a6a7556890f62449b7c853d4d9389557936f955c34a98bd2de770721a54a5617a80c5c838e29f09928eb3c0636ab132b7938b74d88da4d5eb313f2f67613288aa73f2cd562769f1254ed371d2e56f03156156954893627c5362e4ca44a6c7453df259abe364756e4ccb52844997aaf838b72244d96e22c13e48a4cfa45ccd7b072ad730b (by decide +kernel))
   (br 127
    (chk 6 3 2 2 5 12 0x01562aa98a2c459f2ab2730b2a62604e4e68b2acea58c0d2b8c90344cf947c11634ade271b24e85d356b1d11f4593695a6a15a40e9e4aa2cb585888a6e267ca02bd (by decide +kernel))
    (br 91
     (chk 8 3 2 2 5 13 0x04fa2444acc459463aae42ad222ae3a3aa6c378b1a48758993222d3622e755cc2c8d8b9c7428d1655c4c8ea6e4af910b8e88589a1a46d138084c8a72cc35014d889c2c4750a9722628a5161a8b85c1d72bd037c750a0b389c34589331d13254c962213d459328d84453d4fd17138180bd1636c4d57257c84c9112f49989c3427f1386a324ca631d85886a4b112ac558bd8690d44d318ec2d72ad2064762611d21c348ec4e162630d4942635f89c75f2b5 (by decide +kernel))
     (chk 9 5 3 3 5 18 0x088c4d2b13622d6604ca6cb92467e534aa361fc2cc239b50a4aa44b95684cd2a9b10a14d2ab92be0f0d0f6a6a368391925d1b8ead413b83ae5f68993f2cd5644cfb127839133dcec2467e59aac4d8975ca7e1a1f72720f1309912afb57899088ccd2a9104fdf711aa9f626ad2564fd330914aa8aad4ad3989c64146954b81d4791c5f64ee66931f69b0754993e8b83ae4308fa8d9021f49f889464c84a96b56946223453ecccb5bec4de8a994892b4ed270ad49d674f0eab55789b5a488a142b4a326c85a280eb71b9a4e4e444a9051984ea3ea4c8b26e67075c825a533dc4422242ddd22b389c36162c22925ca5673130a3d16231921624e26145a6abc15654a4623133d80f65197d232722242c22d2228a933e9fd5b1359c362e0f646ca34a93b42d370d40414e4bd34b3869398ca02af9a851a444fe3251c4c8c93586824e8b191372ce8b0d56c2c4b83d94cad2bc9b137a29f4b52662bc9b9bc3442ae616056c2cab3dcfc13245a14b585956b389c440830d4053559c6e3abd059a3d268584caccaf244266169b4a83e92b4dc2c81c9424e271d5a845e4f2509393a450b5685161695277271521227f5987f24eb3498932568ba9eaf122516725ae57138588da16934dc344ee1a4e62f1d5e82cca393c3411b5aa4f0d85a6d3e135245460c6a30f221a3c45e1644552910a94ca6d2a1d442d224da557b0d09591789a772593ab556f9 (by decide +kernel))
    )
   )
  )

private lemma closed_13_4 : ClosedState 218 (rootR 13 4, rootB 13 4) :=
  (chk 8 4 3 2 5 13 0x024b1589859a1c6f4888f49cf64c842c5947a453a2168f09357a64a303fabd469d5589524c9b4fc34127270873ac4c15f07444fa7b2661a49e4a2221f51e4c92a9b4fad425a54a36938912c686ff2bc49e8655c4e2a25e4549155c4c4bcab8989393a9e1a2cd7d12a49aad470918b8a38fa48a4e4e049df5232755c4caf92ab48d842eaaff49c83974a593615e21e630785dd44fa644dc452a2869b096acacec9ce24dc6e2a2549784ac461654abc51e9226d4e4a8914cc9c26485d1d0f9792f93c4e1a25450eaa538971cd2a124a3236c29114c61695578ff49d232d1297f89ebfca1c4ca354a1658423785499574393c555abd (by decide +kernel))

private lemma closed_13_5 : ClosedState 218 (rootR 13 5, rootB 13 5) :=
  (br 127
   (chk 8 4 3 2 5 11 0x02224ca422ca88c85624f56b1510a5c9320eb1b968a350cbe10b51a3210ab925623354b896d4d274a49a8a9ccd5a25b53aa9434d67b1112db0a6213328a7c939524dac692122b11724aa7e6a4d44f95b19226a910a9ba9c6e2a2930b09f95a6c45a57432565690b514ba1215cab6ca25c5f2162f85f31a553ea305d2c6560cc6d569454893e4ba4c578632369314985a873310b999269f45845a7d3642c1c4953e94b46c7949d729f51c560ebd (by decide +kernel))
   (chk 9 5 2 3 6 17 0x088a0e50c9395f074d4898af83c452b0d0a61594a95f0d12ab993849c3acb4b386d551589bf444e1ab505567693c3449ceaa6c557221b5545626ad22a8c88ad261a5044fdfa51cd6024555a55c51967474a9451f449d194c4ba9543422a713f52a868fd8ccac8d8957ec3c2b2879eeb6538b31666f4a8952330f49ab428315938a3978519673509b417ec055e0d68b15a07121a450a3f423e36515fa4b1bd167311b9ac0c3d83dab63249e5a0718dc9e2a9a8af40ca693e4b4af3d93b277e8568f6a2bf52e931521530725d4d9691b9a893a5d351edfa1344f8f69a9267126a93bf62aa35c880cbd2d09fd1e8a2333f9781bec6ad96a82fd899151270f11fbb9261231718c98ccc95a8a9328d7222aa328a9357a2616795d144b9665784f8f65d26caf0f6b951cd42269151d1c5183dabc8f22ea389a4e4efd09799826d2f330a6cb49b2e52ea39390d9d94912b9a926a3ae68a2573551c7e86d25c994ea4c60c405839a8e64ea3988b5cc53f51e272f042a4c61662a284a8caad0ea851c5268b2664cd3b49a8d72204a321a2da8aa1b4b56a56935789326c15a8759abc27c4eccd26a393c1e160b52566b190339c62aad12b0d14f9f92f8690b2171f10db4cbd1756d142aa4ce9f358792d21b351478ba3e57d1499d3e7e21e2b47b9f99418d164da5421a33a1d1611d263186353536854b92d2664d886ccc9b2db4396d160e51c95a8f1728f4513b8fa5b558aae49f93f47c86d1d2211729d16242a90ba8723e6324d2f3f22eb356c4e22bd (by decide +kernel))
  )

private lemma closed_14_1 : ClosedState 218 (rootR 14 1, rootB 14 1) :=
  (br 91
   (br 86
    (chk 8 4 2 3 6 13 0x03dc988a7cfd1929f3d15147ebb318e92143c8ea8b1f42e2a8b0734b8c1c850b8ad048c9318ec5c5ca4e566625048e35966266ff232a494f271595dcc48c87936ae6421166b24e91083504f2b90e220cf2af9e851d0f0ff3fb2965a0cc48594f278982f955171bc47a2c388328aa8b3ca0c4fe8a89851516553589714545955ee9b1160ff31444f94c84c91f45c2c0fa7cf2a51452a94a2825d525171170b899ee9196c1c98a8245c8ba9ea0cfd1b8e883a2c4769ea5969af2a44bd4c19132b314e27f598e91a718a933266af93fb2cc52713150c9eaf09fc4e2e9385954a4bd655d9b89926d671d09952cb64249c3589923a61468ba2a6a0ae50a26c8e954e24754148c567a2944292e099d650a61116992454a59c75ef01 (by decide +kernel))
    (chk 9 5 3 3 6 18 0x048c4563683194ab05d9573591a0e236832ae2a690bea1881994518f890c160e0a31f8a84c85f429c42748538cf49aa066598a6c34a3a2472d4762622dee82a9449cf726cca8a85342d1b07142a2b17276456268b055408914c90a45a6c4191d8ba9602b3023a818fd16695292226d1d3a88f9bca704ecd63e17e9f170b38f9fe8b428a524455d4145e36858a80d46534c5ca1ccc9baa6a7234329274dc7449d3faac56421414ed3f42c7c47d1926d0b4f2cdee0a639853378ee91053c8d4f9ca34a08ca29c8b4d81568b5063b3fa7a160a1314692242a6c8f08591a9c53916b31365388593c567a10a974144b85e1aec690c54b3232a291faea469884deab77484a089bc7cf724eab3f233231268f93fa0cc63a2149fd3e7a15d5063f3f12e8ec8e0a4ed3d53c48d31a39268cc3c216821dd562773fa2c7e2a8b23a0d237a15664864649c6d054cd28cc3d164d88f9ff538da162a07739a142431d879ee8b52843d1f8aa2d1aa715e48e729b9399f93726f1904bcfcafb2cc63b178984d28253a4f1310b210de89811d16794694f42cf48b94eba898d2d1657a8c3c90647c4dc8423c8d4d907333794e23d2310b50533a2c7c5256d4fe8b2145c160eb9 (by decide +kernel))
   )
   (chk 9 6 3 3 7 17 0x042c27d2e87885a62af8ba544d62e256624b50f89c64a294a2875b5062a2e6989dc57cf44567a578713e6620e33187a6c329111c536ff4a9352471704aa96719aa5a4f52e2cb3591a5eff0ca3e92b3125ea5037aa48d254a5b2a23138ca9c5151524687a6c308f2a5538fd25a226972968a8c94f15990c5663172422be8d9e9315045065b2122b3d37c7c98a5b2f57852a2ca929b1901aca28d5392f157fab4414954b88a92a975692f2cc9ca943d91ab1c8ca4a2aa0937294af2e7219acc45453652a0628e6b1d538af14f53cd49093e4895f1d2325784c54ea58ec4e2e2be4b6329709cd260a1aca39a8a9cbca5a333d2bf330e3358a8afc5535989190469a4e240cd427cce988fe5f4a83292a670de4aa654a54c3191a9ad8c8ea6b370814da6b3314d44d1a3fc5d2ea77fc048984e617139692d8a89b286af9e8650af9e8af8589f25d36952164f8faa52164c824cf29538c56620998a94b311314b51f13099a192e8babe0206525d169dcb632203234544bd021ee4690a2e4d9671322650d2a12b233c911535474be322554f8a94582abc1de024d888cb632a52662a497a23199688d25b7b27a46a9a8b27c97838a2d1a1f53e52d251780bfd4e15f4bc8c29f453e8ea468754d95524445a6d2e123a29f54f131134bcacd2446949465171724721a28650b6469c43191a791dd2a1f5590be4d83f8987c8f3aabc4d89712e9b58a5e0fa971fc9192aa70d68f46bfc4692e1263c91a7d05d3ea5e2623445922974d84848e8d11690c6498a9290a9f0b098975419fa9f2f15998a171757897bfca7abc9b53c549784b86e1613190a2697c2d191dc243311951385880a472f4da32970ca3d9f2a796a955b07 (by decide +kernel))
  )

private lemma closed_15_1 : ClosedState 218 (rootR 15 1, rootB 15 1) :=
  (br 131
   (chk 9 4 2 3 5 16 0x009289aa42ba468888f2bc497ca6c598b38ca422a3034865e7ca9409122c4df24c881cc54ab709b2da971f2b78989b25d72b124226721264a6c054e594448ca50c2c3e90b98a768ba7ca75989721c9f14e7b0f648632549f40695164267a689099e228d5c842d5e47a62990469e54aa715e7f8ff4d91926c3597250a345b55f0b5290b2947fa2698a35415b84cd365b94b3fa32ff2831358a2c4695e495322968d42d4a5883397848a5c45ae453bfc52abd2b1712144c6b4694e4fd215044855e8996c486628d4caa4486261ec98c2d5e4b897589192430b52acd5b1504588b5bab4a790a2e14156c84b3898a72cd4a1219ec449084d1f69aa55c82650e3e89b295671307da687d3a8ba26c4d9534d52ae64ab514a16e8b27dfe1628f29caf1322a64a4f94ea507d29d4ab55982d6427d26c4fcfa27d4aa911f4453e29c8b13e5a89fa094f4590a357305 (by decide +kernel))
   (chk 9 4 4 3 7 20 0x02bc5281ff4156a2d62294a9116ff8ea4b212cc14b317fa4a2c44394ea5045a9c9752c75257ec5c13f1713526d1d7fad51a04696b374fbfe0a27f4f1ac475133591d4e536ff5284be6b1f0258e95f1744c951fe4dc878f94326428b252663a0974f1ccd72f132871fa9508126f1d255fb138b88bc74a789acc4a79371d8fcbc4fa560622e89a6f1d49642a50994ddfe22aa2c7e430501ae46871fe7d409051371d1f51a0f646a6b6d26b1d52ad54e3fc505128ba7a12f1790adc40c4d91f214584fcf6af16e454b748d4f1d22a484a71b47b8ebfd52152ff2bd2a9906bac9490613f9b54e0da52c6d9ba631d89827f458bd0ca2cdc89c551f4964229f1d47c8eade064aa955a41492a94ad12d3f51d52a9c44c9f2264aabd4a27d6a24aa556c5d670109a9215093528d73174f87d23490c4c4c4fa8f87d0fb318bacd5e26b3144cb0c5c9943d4e0acc7d5e53a945097211a52cc54e13e2652a1725d52cc61f350a54553e0b3a952ab304fcd51a14f6352ae68a2cd255044c94aa789c5dfa08d8fa9c9fa2f4f49494a4a22e47a1c8aa954f135a8a526cf908aa2e424a94a7cc4c21e8bc4d324950f12597915469254c52b175282a6368ac4df2a708582d0c51715908398e297a1d5226d157c83e4e632a1c2256792a2b174a8515fa92c5c9888d8ba3e92c8490cbcf952abd5a2528c85ca366a222b92869a4d4a19e89f1369708d4466a4fe9a51ae48b88cd8e424ca9d4a13699252a52c498c5c538a2a956c55fefb (by decide +kernel))
  )

private lemma closed_all (l r : Nat) (hl0 : 0 < l) (hr0 : 0 < r) (hl4 : 4 ≤ l) (hl15 : l ≤ 15) (hr15 : r ≤ 15)
    (hallow : let u := min l r; let v := max l r;
      (v ≤ 11 ∧ (u ≤ 7 ∨ v ≤ 9)) ∨ (v = 13 ∧ 2 ≤ u ∧ u ≤ 5) ∨ (14 ≤ v ∧ u = 1)) :
    ClosedState 218 (rootR l r, rootB l r) := by
  rcases (by omega : l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 13 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact closed_4_1
    · exact closed_4_2
    · exact closed_4_3
    · exact closed_4_4
    · exact closed_4_5
    · exact closed_4_6
    · exact closed_4_7
    · exact closed_4_8
    · exact closed_4_9
    · exact closed_4_10
    · exact closed_4_11
    · exact closed_4_13
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 13 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact closed_5_1
    · exact closed_5_2
    · exact closed_5_3
    · exact closed_5_4
    · exact closed_5_5
    · exact closed_5_6
    · exact closed_5_7
    · exact closed_5_8
    · exact closed_5_9
    · exact closed_5_10
    · exact closed_5_11
    · exact closed_5_13
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact closed_6_1
    · exact closed_6_2
    · exact closed_6_3
    · exact closed_6_4
    · exact closed_6_5
    · exact closed_6_6
    · exact closed_6_7
    · exact closed_6_8
    · exact closed_6_9
    · exact closed_6_10
    · exact closed_6_11
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact closed_7_1
    · exact closed_7_2
    · exact closed_7_3
    · exact closed_7_4
    · exact closed_7_5
    · exact closed_7_6
    · exact closed_7_7
    · exact closed_7_8
    · exact closed_7_9
    · exact closed_7_10
    · exact closed_7_11
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact closed_8_1
    · exact closed_8_2
    · exact closed_8_3
    · exact closed_8_4
    · exact closed_8_5
    · exact closed_8_6
    · exact closed_8_7
    · exact closed_8_8
    · exact closed_8_9
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact closed_9_1
    · exact closed_9_2
    · exact closed_9_3
    · exact closed_9_4
    · exact closed_9_5
    · exact closed_9_6
    · exact closed_9_7
    · exact closed_9_8
    · exact closed_9_9
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact closed_10_1
    · exact closed_10_2
    · exact closed_10_3
    · exact closed_10_4
    · exact closed_10_5
    · exact closed_10_6
    · exact closed_10_7
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact closed_11_1
    · exact closed_11_2
    · exact closed_11_3
    · exact closed_11_4
    · exact closed_11_5
    · exact closed_11_6
    · exact closed_11_7
  · exfalso; dsimp only at hallow; omega
  · have hr : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl
    · exact closed_13_2
    · exact closed_13_3
    · exact closed_13_4
    · exact closed_13_5
  · have hr : r = 1 := by dsimp only at hallow; omega
    subst hr
    exact closed_14_1
  · have hr : r = 1 := by dsimp only at hallow; omega
    subst hr
    exact closed_15_1

theorem solution_aux : OMA.R_Green14_W_3_15_R1_H2_R1_H1_R2.H2 := by
  intro l r hl0 hr0 hl3
  dsimp only
  intro hallow
  have hl4 : 4 ≤ l.val := by omega
  have hl15 : l.val ≤ 15 := by omega
  have hr15 : r.val ≤ 15 := by omega
  exact closed_to_case l.val r.val hl0 hr0 hl15 hr15 (closed_all l.val r.val hl0 hr0 hl4 hl15 hr15 hallow)

end OMA.W315R1H2R1H1R2H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H1_R2.H2 :=
  OMA.W315R1H2R1H1R2H2.solution_aux
