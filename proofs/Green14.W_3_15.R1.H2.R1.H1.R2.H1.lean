import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H1_R2

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H1.R2.H1`

We prove the 37-pair transversal step for left gaps `l ≤ 3` in the blue-endpoint case
of `W(3, 15) ≤ 218`. For each allowed pair `(l, r)`, any 3-AP-free red set `F ∪ X` with
`F = {108 - l, 108, 120, 120 + r}` and `X ⊆ {0..216} \ [108 - l, 120 + r]` hitting every
15-AP in `{0..217}` missed by `F` corresponds to a 2-coloring of `{0..217}` with `c 217 = false`,
`F` red, and `{108 - l..120 + r} \ F` blue.

Verification uses 512-bit-lane SIMD unit propagation (`step` / `advance`) with 3 stages
of bit-parallel `2`-AP auto-splitting (`splitLanes`) on collected subtrees, checked by
`decide +kernel`.
-/

namespace OMA.W315R1H2R1H1R2H1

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

private lemma closed_to_case (l r : Nat) (hl0 : 0 < l) (hr0 : 0 < r) (hl3 : l ≤ 3) (hr15 : r ≤ 15)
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

private lemma closed_1_1 : ClosedState 218 (rootR 1 1, rootB 1 1) :=
  (br 90
   (br 138
    (chk 9 3 3 3 5 21 0x0284a50672866614aa12e519a69b488a6aa0cf426d19619f426e022e6565367b1d07155844d047b4bd92ad07120e8b23d8a50814ab928513404899f8fe6746cb13688c8ae4ad3f61a04aca431119e29b2b1169fc85861864dcfd2b46e5ea511b92ac4fa40422c3ecbd0e89ae51a14f26e7e51a370127f134ae3a12f9fa9295a3646b251d56aa44a5162da7d2b51fac9074065e5888b4bc97c951f08b548fe5bc1c8e96f3d4649b2b64211b5195e50a953d2c43165252ad7074746187d2927129d8a48c8d2957305057c9c8d5c98a0af93c864a9ec4656051a5f4d95a928f92b22d4546b1408f82cad1ab91ff190b94695f0147408726d194194e6962a3a1751d509733d9aa7c2ac5d888696487f4f84bcfd6226d2f4d4a093721067904692ea7c4855993936b19e81c4f72b11b0ba40a8c9b95a7c1fd5e4da36b13e8113b6ca69264cac2c6561a66aa0d841f67b110cf9593eb94681bc871c47b2eb248d27d5a951072973f4952b4bd16284839465865ec520e95ae445a269a256c310749d2b4f92b1115213e41aa47f61a94b13e883961a5a5ec525e449170110e4a95eb946861c063a1468d4bc4f94146ae45068aaca5ec9116b74755b1708b2949f26e7e0a127e430746d051425d4669a415412944588da4ea53f92746d364fd2ec320a949074169a8c9369f3e9050ce9f93e57cd44f90128545208d23e9fd190d29b9e8c956850e564ae2289ae5010d240cf49b2b63ab3 (by decide +kernel))
    (br 142
     (br 139
      (chk 6 4 2 3 5 15 0x05196e28d56a095e2de7e284852254a1c485598a340d332cd330104497268cfe03132b45454a4e541819661674107b52c0da28995b251732b1fe0d1a5a3f394d5432c606939039995f19 (by decide +kernel))
      (br 104
       (chk 8 4 3 2 5 16 0x025c711ed3e5388d29c892a5564dcad19097a4693a048b11aa58ab26ca1a2e5f3f081aac6c4f96e55866aac9f21ca34091b89388409f4a315251976ea529271523892714e91cbd035124e3ad064b0107d97a76a0856712719395b28693db656257759b89fdd63ea6a7a2dd435949fa3693d454192c144495222cea5093a20c8b468ba22d4626d014645ed3646a028c9ec8c952439749c93a45a8d4a1395064a495373f47ca314b4e5414067e8f9128b5bc0ca5845aac3fa3e56ade7e11a45aac2853d2ae7e9bade3713 (by decide +kernel))
       (chk 9 4 3 3 6 18 0x12b0999aa529987527c99294cd50e570326b37052a248d81a0a0a6c860b2714bcbaa481a3535958a9565353fc9ac0c4f847aa47b27d274d60649ca34d4a988caeaab91421373f599354e4b71329b50c4696ea1a2427d1ab98189f0991d8fa53962a19370341440cb34c986021d0d96994089b9aca38894e5591a8911a55ae6573d13faa8999e93624ea1a6a8122c4c91a2354a1167e91d3c28d324696e204e28916e6182d9651a13a8dd6c8748c23cb765cfd333d0852653d46cda4e9169fa6e0613544936f72865b94a5c95650d9e8b27c27e9999cf64233c41a64b72942068f1173f678995295597d3c408813e8c33891a5290a891961c53252a6d5226b6b133414dd3f102143274ccf4529864ca6d670113d9f8226033f5b8405867f59816e50a5f555b67f731732b54c4c49e7a4d8b70afbdd4348eba9b49e0649ca193691c0d1302ccfe5f27e7e9993693c46562962e67a539376f4e5412969f9664bd3d26cb3a8c0426c9bb2f2b38a7b119a91f48d270b37bcfd1b0cba8a6529ed233d23a0c0cb1103445869b236888b14472f2b0da9fcbc5ca231354c942e5278889b1729f23eb7818aac44ff48e428984ba4a99116b922552093d0ca94cb2d66ad14b5c851d2d522675122caf8896627cb32948148c0baa34f69e2dca58fa2c5292e91847cbea6a475d2b68a47d4b19f239ebdc27c5654ac6060bea33dd334bc32ef7a996fa2a7619699bde969ba7a97da499a067bc8e6a514b32be2719 (by decide +kernel))
      )
     )
     (br 130
      (br 104
       (chk 8 4 2 2 4 17 0x03e8fe91d0d3525e4b8eb2720622e7e93895a8e46534a38da34494a21fc85409423a8852540b6a6bdcf641d1651b142066a4a9167f0e63a90a20c81254ff271c4ba20e91b1459a7e3f9169b0a31fc971ceb24d90191c9cfa1031b41cff12b26dee39a372325d1a9f24a1ec8dc959a24b514d45d081598da8d8ba4491e7b1354ad9a3ea7cfe2da978d285535354a41a4668f77b36c953628c9726c6f29c668fe9594d3e94e9f4be4e16d8da3e80cd51aa509fa6a91a348f12b46a94b33393f224449c4584369c67ea6a351625295a468d08d388f63aa6d2e1c48923645a3546102cd27e0d51259cf490d344f92b2524a469131f93aac9f9424493d1768246d1f1fca3137032268394a8b4684963693c8d074fc9f94a8b4f53eb7 (by decide +kernel))
       (br 144
        (chk 7 3 2 2 5 14 0x0294b130c83a3e52a6cb70e2559369524e9f885284a50a12b93f872048966861acc9f4e92a41c81266bb010cd508694e9395294d52d473e90319a4ea823d92b3f0fa50d341f5924cacc8fa3693a5e069b6a4e4f9f461b0956a54d96d504b727e4f92a658b295f3fa5a83278396d27e7bd0d472827ba8f2795c94679560eacf2ad1612ec312eab29423d2325cfa5293b4ad3a9f2564e223252266ab9 (by decide +kernel))
        (chk 9 4 3 3 6 18 0x089a47452465cbdc48dee41d5f4b23e33c992ad5f270f615ec549d564dcfc27a9b2be7e23433cd59f1b2729aa4a938716789fa2c5f495563032558a74076acadb3f628cf46e7a1112ecf4a5234715c852a6e6789733c4b6f24648c834f13f629421446db682edbc515ccf49b9293f56c9b2ba14b4b4fe9e9e9372380812e8d5c93d47d23508678ed2b3523622d1f44447c954f6b2889ee7e4a424af73dcfe462db3f4e60ec511b22cfa075a4d647d5095e3892a9b09fc6eb292825ed31f9a94d888b952c9e569f2822867a4f64a4a4334a51f4c3a7c96924fd1f4a52516d5167e1ee972b2460fb3d445294959252913619fe860a680a7ca79015b5254f47b2ac9ea7d419fa8b1f2972b07f9e8692645ccf64a294950e29f2ac9930c3f92b5995c6e6a07b9ca8ab91022bc971fe0f251326192e4f95640cf494d042e53d8f853d023f94e4b3512a16535296da4d4952847ba8ea197e4a03ea049f679564cd044bb0ca19ecae4e12b3e94a4c943251639fa3701059648da52d2446cfa954dacc2563648c2866b1b123afcfd279e91127451e3691cd49ba23275c93da193f1376194e27aa6cfd354fc6c4fc9d4fc8d8a5b5294d4a116624e7d50cb70fa8567cf446825e568d1c51618c8d1c53e52ae426e7e4483ea7e7a94b163e14d4e9336f1724ccf44eedeafcacaea3e9194b4f29e9f94e5063f4315f20c649024c93eb3a788fb3ea61f4a125c9da6a862d31b4ec2fcae7e4e54b272da1239592347ca67b0fa8322d3e44586c5076142459567a52adc7ba364ac7b9f82859b852be7d27646056cfac99fd849959831ded2e1f49d52a6e4b03 (by decide +kernel))
       )
      )
      (br 154
       (chk 8 3 3 2 5 17 0x027b1b1492663f03091a969fbee2e81a3e48d9a0cd3da471b9eb148b9369e93d2e4d14fe3f2125666895a04992548fa823da9e9fcf44a853d033f629a417b50d4262a833d4ad036d03da6d2b4a85154d4153d2b4089b53d414ad32cd19a618ba95a94b981c942363e97a4e274b9918344c9b68d12dd2f26d4aa0a753d2e64b010da2e67a4e87b2241467b2c95244d14b9a680ab6d3dd021a48152a7445eda9da9e7dd352f1f697cf64b1912a0a7bdcbb4d2541ed2bb090226d2b38b34a502a64f21a699ab992895c956126c29e4dc959a46cfd8a0b2e152aaae055104f99e9536a9b6109f1752a4ad1ab99e899d7440b16322073d3dca32a51311 (by decide +kernel))
       (br 146
        (br 136
         (chk 8 3 2 2 4 18 0x1632b46194a5bc5c28d9e5694a4cacc26d193e95a2e9729f0cd13252972b31564fc5cb19fa6629f3f136528b91c4997ba7a58d760614acd132f718d3eac64e6d132559624f8e2528186974da2c569564cacca5a184fab4a55b9652944cd3e2956695d34132cd4f89959ab64f2107bac70345e325b83dddc9f05d3e87b4ae9ac329a4cb34e22069f2ad2b62a045c8e230d3327cb128c9da7e91bdcfa1541626191647c194ea0a568b9f4c527e14e99a7e7d506c7452943dcba41d4129d434ee4295ae69a0b328cae4fc85133dd5aa9192336ca348b115e992cc7b204569c4b29569b0e32ba18991735d5489f334c9628ab3249f0dacd1f64e95 (by decide +kernel))
         (chk 9 5 3 4 5 19 0x052c0d172a4cd2028383ec1d6620e9d9f5521623f9f51b4860641e2e9785b51746d527d529034e52151c24e4bc1d13598952652350e0697b34a52a6cac912f276f71eda22a4af26cc595a2e04b974a5b6aa53d26cc5106b79f8ad13a668d14f6da56adc9f8b18fd0c9b27641eaaa4a86a295a2049f5967b1913e48d469e89f66b16060b15494b3f52457a5652d5b172968ba5f192c71b4f5f62bc7bcac57c5cd12931f4be27291a22acba12e5d33483cf41a5174a8fa80a740d4812eaa5921369d2a517152146a927cba7d58880cf49d4c8b93a8bc8b70fa9f9ed2781b24b0a655b410e6344c94e8a57b86f27cb7151548c3628a35ba044f83919c812a506598f62a2a905d54b0c7b3e82e99d422a572a5127242bda6ca559825c8f3ec84a329552c909f20419d7b4d91e4f8c351aa4fab183826e5e9da94b10a1bde8a1867d588692427d116a152c0e3249d3f02158a9e9bdb41ee761a3699b8d19fa963613a458812cc8322d5f4b1173f145a599a27592286a1242a75291b29d625be7f038b89496223253a5699936a590a369f18a15ea52c63252d2724f47958c956c5df74d (by decide +kernel))
        )
        (chk 8 3 3 2 5 17 0x0954ac27e3f0344c48e069fc1c94851a7c8d9564091264a56571111740d9252962226a0b24b19e844edad1095176ea0c2c956d244ad5552502c512b6286795a59a471f818b34ac93a87234860e484d12352b89cf652295272cc5849b6493f21121235933d8088d2268f93ead3145692913e589332b818b990840e8695a645953e690a34cc9f46caf25c7f186568d4a8c54088159cf622cd102514af91a0e09b97d029f28e2319 (by decide +kernel))
       )
      )
     )
    )
   )
   (br 98
    (br 130
     (br 104
      (chk 8 4 2 2 6 13 0x0a3256948a4cb52992c6c4a5171311b3f87f47d3e1fc6b20d4a1028f912914d86522683a35592447912d4492292a954614b3f27f1f44c4dc8fa354a44c6d16b70aa8d9164692a2dd224b47ba6e8da4f2525a1b64a3da474d52a9c8d89fa4696c4d2b6393f46c5d4594602ea2e3e89cfc36947234b52a47ccd13f1c63ef90a346d9b2312b8d871899ed1a44c53a262573f34d2d8fa2c20c7723cd2a352889a466947c45a9512ab (by decide +kernel))
      (br 129
       (chk 7 3 3 3 5 10 0x034c9f22d3f1373f93e30d7234c7b53c6c53d3d53c8c939369ba9e8883da951148d4e05b919873f1493e93aa55c85093a4ee473f3e4a55bc949ba7e48ca55393f53c4693a1c64652a9e6a13aa748c48d4eb79e83e9169f2869ba7a91a9c26ca213b615253d7cade4b1f (by decide +kernel))
       (chk 9 4 3 3 6 18 0x011a5b578d64d8f6a50b4915a5db40ceab23c7bbbcb54a25aab2bc8d9f849cfc456f29ca6ea527e8aa5ec9aea2c44516918de969794bd37529932503db262a4688b2bc8d1fc9b99c649ed4aa75049da464593a0da318206da534f5372e67e5293644a2c3dd27234fe45a364ea9e3e2df1b26d5f4bd4f10124d5e5c8ab244db3f13f49e3e8d936a527a8d94626c93b189fc069f2392824785659363d94aaf25a4fca52e4528fa55973154deba8b0af2ac8b44a0f410fa9b848cfa5294249a055e55c944e8a35c88b2754a3fb0c4551e389239281b4f67f1cd420fa81234a545a9e569f0a53e95611a93a9ad32bca553946294a31f489618af4fc4bd3955d041573f45a4ec304ecae4e4f55e45a9e26234a513e4181dec6a5326ba4bd4313f5466a5b6529ed3d560419fd4a4e93e44cfd6e8b07b2749f9395e51916a716e53957418f9294f49ca26a7a4ea7918fd2de4995e538a7b3a7444d56a689d5b847d5653a74d38115e5194e50db4699161029d57946619f43d9fa958773ea8e499a61163cd75ee1024f984773f55e0ee7ece49b5189da72fd9385594e45d849f0fa4acee792053aa592be483a469fa2a11b2b4951611a4a9257b89549c1c49a9f232229187d92cad5e32c6b20c4a9ec88a2c8d5387b25a97a228b07b83a469d8409ec9f95c9496a4a97c4c8a91544535458a322cfd92ae41951615f23c9395a2cce3da9d4a48d151160f69fcad134be2a91a544565648e4a938a6cac7b5385b89a942952748d3f1c47b95a3556c7 (by decide +kernel))
      )
     )
     (br 100
      (chk 9 4 2 3 6 20 0x08ac6d0748c92a8a5d07f6194e47916131349fc8f52a8ca094653c4c5594645bdc4588f41d233587d0622eb0c8b43a2224a41abcab21c45b0e2630c8b7bcfc80a2225f15444da4ecd4546565791abaa3e266a7224ad0ba4695aa328aaf9e83ecf5ee055d3cde8b29c294a73ccad232bd2712595a662b4a92364ea314ba79462964b2f0a1ccc5d45a7a469259788b11aa7495471f8aa62224938a0c7d2b4fe7b1112b57a7e2832f45c545395aa0a4e9fcc43f5524e9275a5399e8a58f2478faaf0388fa33459573f49d5b258989b28d334c4348fa3ca6226c7f24d5252d274cd5a275460f2af26c871fca352c960ef90b72acad2962a1229d22c45a942945f45ab64a968d31560e2f95494e5293f56a2c96a6b1b0ab29c8d224a569880cfc369f34f45a0f4b43845aa4408f922492c551695889204f94c5a6ab1162628b1154c516ad23c9e22cfb33a4ea7052c95151f48d4592644a5a23e8b2eabe5e0fba48879290680a948911b312725691229b2b5053347d2f8a856a92a55b527215459289d2b662f912242819cac860ba7723c8720d4a918fd7c894a2d1b328228ff2d23e0e0a28724c8f1fd5aa951849d2bb6ce4938459525d48d5a83c944795e4c5172d89c5c5186a529f28a86f1f4da28d1b4ac959f28892d3ed25899bc446562224ea2b3d7ca2c12b7cc953a4488b96c5d5611b59dfe8aa4a4f6232b23e95838a362a1173d496264ebe47c9460da7c8fe7128e571753a542372b47d4645c4e44e54ef74e94f46c7e6a2b4a708da0f8b48c7b3fa8c539469547e4b03 (by decide +kernel))
      (br 136
       (br 84
        (chk 7 2 2 2 5 15 0x0aacfca548cf92b5070834f9571f1f2438fd4952d2b456912d31fa83112419f53e1067c9f48da668f9f695bf53504f9f4899b87dc5d0645d2baccb4534834b53e3fa3f2552844b0c7ea5a9f23d1f55a8c8d9510fe0da839f899a6ef94d441cfd3e2764d9b48b5289f9366d48d574d116ad92852c94ab54d3596bdc7c81ee7d34cb48928afd52a5445d3f96841e332d9288cc5d2b24b2d5588b4fc51a258713 (by decide +kernel))
        (chk 9 4 3 2 6 18 0x027e8b12db888b2ad7238a4aa32669b9725288192b348388b10efb9f9372bc4491ab91c6562e64a4089fccd194ac9fc4d255581132d22cdc36ae44b52945947131225c95640c954a294246a5898f651cad4ec70fa568d346d2d4dc29e5b613694d56cb18a6d86b32d45429e95a7e2a28b614dc1228d1f65a225fb85ba9654616425a9f839563694b6d66a4a24c9faac13796a4aa2a958e4967e8b89852a32fd45466c95031710222c91246a72b4b79e89f1372527a95a4ab92b42064aa2906a56689ca6641a6e91cf47e9124690748e7a592952551c0c8993d10a51916fd5582ae26fd3dd5e3e9614dc7d916256fb50533668a73e8aba2cf41f5334fc55d167b15468551f4715687d928890fb226c345555152c2a295b2552be410a9f8b9f2466ea928b6cacb6c7c08aa529e9b194689494f4d2575b9693714b2513e5282966f4d8ca352d7b8f9244b929426d2b4dcfb7c8f62dd2247c914ad3752d845c96152c959a2354f1f64ae6613f2bada244f8c75597257cfc4ccab946afc7d2b4fc549da3e99a7e1a512f99ecd463a364885b519ee4ad1f1f49e9263e86996c943f926fb11249a56225471722e24df6929c55e3dcf94ac8d46d4e3f48d4d47d87d3ed1a3ed251f5261a430a346f24489458891f506af26c5792246a9d4a27c7b2368712d19b35348f91b5253a86d2469593f3d2e8894692528c478ee5b21d4a612268fa4604ccd33d7ba14af7c896abd338b8af4f52d4ce566f0da5291aa70a7becf70fd7ca823da2a46c7cee23e7b91af99ea363e6262b29ec54f913dbc8e33f9592d44a2d5695 (by decide +kernel))
       )
       (br 124
        (br 154
         (chk 5 2 2 2 5 8 0x08b11a4e9372754a2752a51a9ca914656d4d95a5e15d97a353f8f8b084492b61b69a44ad667b15 (by decide +kernel))
         (br 138
          (chk 8 3 3 3 5 18 0x04952347c26d2392a3f2f0accbc872e8fa46ab492a3e95a4ea724a44a3eaf09e9bcfb1f4832e87d4694e950fa0ba950c23ea247da3e8d5788d47d2f20d16a312b50d1347d597e8229b67a1b53d1e495a24a3a68491c48522616a7b454695aab10e4494e495528984492c5d27d46c30e25091651899a1c46a8e3e2bca31128b89adc25291a8693a669d899d76c34b26e4a09f5e696fd958af4ae3e17b5144a6feb4d3d3b26ebb254ae5e29294a4e57dcc7ecad258989b47d1312bb0a4a94db447cca1749f9592f4d912fd51949257610a2d855e5d46897a2c7f2bc0fa2ec945f29d134595e519e489a255aa5 (by decide +kernel))
          (chk 9 3 2 3 7 17 0x05049537a533d10224d5a5085d274f721ca3548af49cfa06f7ba6c93254a30b63c9a6b683e9a4792053a50abc1f4f2ad5294151ca528c8f4f586266919a4ad2843c84996c6f4e94252d2c4e94aa35bc94558af29e560bd7d2965e15ab5d2d434dd2f4ec4f51622d5654d042ae93cbd3f22d56d1093cbcf75594a57a9ca3aae9387ba4f5f4fe7ac39889caacb728ca595a9ba5e93cf65229c22d8657946688fa3f49d9587949c9328d5a41a949fa4e51852a765649d3f24e9fdb5459e8a548c8f3dc9356aac5784ea2e7e4f54793ade4b1313e29e529ca2622c56ca50313f4a5962633313e4ea2c3c9024191aa781a26b79e93949d3f28c9494645c0c9ca4e9fa064194e49cad4fe26a527a89ade4a3dc7ba2c579173f55c7c345024ae925188b116af4ac534f24e4e2ab9893f1a699cac55a5e09fdad164fd576d8fa964dd6d2daa4d3657397e87d94e951ec8b050a04d3becbca313e4a8ee4187b34d6d20cfd0f240a755e29efd49c7d21c9d5383eaa4611e49d51a9423ca151b0c1fa8b20e9651845d2c3ca8d3a50adc4e88fa5ed12594d127a5a5e9da7aacb38fda28a2a9e4fbf4af5b69651c9f9394549e9b2b22625f3f49e623e86d1fc8709e3da565390e7952ab64b17 (by decide +kernel))
         )
        )
        (br 154
         (chk 9 3 3 3 6 19 0x05251f4c52b1f73d3344fb0c54aaa8fa572d1464a94b4fd2f27e91916cd0a7a9749584a7cbeb69c949a3a95f62ae3e1569b94d4feda48ca7a4f4d52e92fb14a919fe4acac8fb36521614fd35234fe4a2b71b4fe631709b4ad3747d464c59a2576b47e7a1ee66a0426dee51a9a9599aa524c294a34dadcc31232dd3f4f9873d92c0c21c55bdcacadb3f4e85793655bdca32732d528d14c51a28caf1562ac9b5195f234c48b978acc8d2f0af91a5443a5e2acf628d4b91a628d12f3695e1565395f2f1a2a34e92a0bb2f1fcaf1a2a32551aa58bc044ea067ba4aae880d744f9a22bca746a8c4e89d57a372f2927fa86f79192f0af97a770114a4695e7d96314a5cb4ca77f8ff3ecaf9dd2c3456f7fc6c45dfe538a5a7c0c97a068da86294b1b0d5d0db957f8aba7bde9a54c52a8cf730c9bafa438f71ee51a9489a6a468da28448fb4054aa30a3d3d4b2f14af75165a2e453d2240d6e5595e5cc8e7a1ee8d29a25375aea7b4b0f74f5a31b29a4e94d51d4fa58a6a95ee29cb99ec0e631912da48a58087fd34858ca6213e52d352dac827c894acbb4d15613169a24418d638bed3e53a0213efb1c51f45a3546124508d2389124d94995a34814a8a331c8ca6253a948115e58c99cfcafa68a596c065e26669a7d3f11a15e9fa353e61bee7b15 (by decide +kernel))
         (br 160
          (chk 7 3 2 2 4 14 0x01e4910fd4b556952a44aa5b072563460e48d079e99a7e857697492dd138aa04236ff41e7a08948c95335f68f89598c5c5696e45a631322e0a38ba7e45adda26392b0796931048a8c511ee4683cb6022144495a96bec9f9730722c7d94e45aac3ecf256a0e5b841d3d314050747d46107579165d4a91f97c5e2a8d (by decide +kernel))
          (br 70
           (chk 7 3 2 4 6 13 0x0292a785f22d466692f8c86d31dfe5153b1360e13f1a9a6032d0c722e5e958f226771809463ed67a4c550322e8995e558147495b62e292a589bed1f22629e99c5d3fb6c1c15b4d3fd4a32e0f19968913352b2461acc77fc6422d4e22d6e618f7031f71316e61c1e7a26241c7dc5c8394e91cacb2a34bc7da0e95c4c12507baa562b29 (by decide +kernel))
           (br 64
            (chk 8 4 2 2 6 14 0x02accd2dc2adfb1f0ab8dcf44f942579192855611795aad9a34c794a9ec46453c0caf9ec8d1324a4962e1ecfa3888ba27254f56e1bd1354c1c97a265092a116a929c7d0fd928fb2f077228fa83a553e2ac97a7ea927d136196f150579265225ea5a56acc5c0ef174ac97a571fa4ca44389398f4d2be5f1944dfa22e95a067d95f4b41c4892383a3627e06cd27e63a0f2f44c9190e4f89b2071b45c46e02ab202af6693320ec749caf978d10f64191e4fc0d3f4adef4d92831caf4fd2faec944a89521d2fb8bf424e99a7e4727c874bc9b7ed6424a4f22c87979493cd362aa5 (by decide +kernel))
            (br 82
             (br 138
              (chk 7 4 2 2 5 14 0x0a31f64d171519a411546c30ce7ea3eb8cbc51887244893d891224176ba224a7a69a65ec71124892b26c199375d978892444a4b641915469f061d34d222d2530c9f3e8fe449060af479264d946080d34ba69459dc195163792b4d9f4899786b0b67d23d2920c898991722c559124da3f2f43aa427df61f4ba0c75165e7727c9b7e8fd494a71423cb124ad4e489ec4962e9f93695cbc53a7e5295 (by decide +kernel))
              (chk 9 4 4 3 5 16 0x04bd1f4dc57eda80dde2e899474bd2744c5395ac798bf46895e54a462a5f60a32a6c24a92491ce43da5e5793ead8ba3e09f2762e16ed130c9a54d6c45d1f4ad5e4f8f6950f69787ba2c8f61c4e0e1b5492a49512a9f946adc7c8b95b134c51b7ecb41352b96853d374ac897ece49b844a8d2f33692538bbab74b3354956656988c34bcaf1360f2d8b851b0ca74ad3322e14666a5e9fa495227c7f68855d4e032d8d86d26f5d28ca90ff29e96978a39bc5c1a49180b4453d1b4dede49d1b97d243fe972b256f70c730c8b29cf245c8b86b5251623c7d53912c79791b4e52b0d21fe3f884f24492245518968fa93a36a34bd2b54bf6334d12a8184aa7d4f29e569694d4e4296339de92fd2b4939fa4f94e57cbc2ee61a9a97d25fb2b4c62e0f655a57493fc4adfb1b04aa2ca77ec0e3e4bc28e9697a9f4d2b452d4663bfc22cf21a657c5c9b94ec7978835188711751a0d52fd8c818e5b62ea34fd2fad8a94acb60e2a691a721ed2356cb52b89ca46692b3dd3f8380da3ee260ec72620634b4bccd53d3134c5c20d46669514c4f25a51928d2219b8950c0eba41c4bc7b30cda9106d20ca77b94620c36aad9a6919a516893f27e8b946691164ad233584d9bc7f22dee26d0e5748f16c9f1fd47070de4191651c0d524bd033369213b2b1223c9462b74b4de9e4de57172925481ccad175192bb4c642b49ba96a31e4958b92b26ca92567e3347b8fc0c8b9478cbec4c4b3a5645344a9255461bd2326c9528d9b072567d8b1ab669a7efd8b8fb1a3455452b83cbc83a3695c4e5325 (by decide +kernel))
             )
             (chk 6 3 2 2 5 11 0x0334dc459ac1446d54a1c549162460e3ea8ccd1fa950a299b491f7254c62e48d318ca26ab12d0fdac9b552c315a334ad819a2b7 (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
    )
    (br 86
     (br 138
      (br 91
       (chk 6 3 2 2 4 15 0x028292d2d17130c94453b45822511648ba8b2e6824453e444b952a3b211214f90e4c63a10f4946c5c42a2e8dac42228b64acc2e91a89a4a2968fabd234cd96f9 (by decide +kernel))
       (chk 9 4 4 3 6 21 0x1210de97be4255114bd1d9593d4951f908908f32b48c9ea431f4bdf29f1252145d9091112547d273fc853e7cac492a828e943116fd12b2712b11474ea1337fa2ca705b9891648a2643d051d4451a22c91235f20defd48c98c9d1d13d65837964be3894e5052a8d08924a754ee424392a4688d9ec445391148e4a97be53e0672121ca71b444a54225191f525908da5392a489ec1885b2252a53a35130af3091253cbc53a26486631d0a1a1c1b4852f4591222d22f95284b94e7b1257c92a95925a6a925b49532c48aae7f270fb5350a0662d9852a538fad30fa53917255492da348712b7d94e3e9a690c6562c71629792f08b3da5e9525a88a5f3f5044ad6238d758e594b14bd5d0ab41908a2d0552564ac845956db2b2831314128eb31f09b96a95f228c4592d99a7ef9093a7e1445d4594657be43f94657c5eb254a431f2568b95e638f61ecc3072567c854d64fd2368313a48954fcb14842434dc4a825895297d1421d629790a1ed1629222c9e797c8794aa964a1e4851b4516da9517163a367a0877f91a8b2669d8f68388d2ef3b50c3a91b41ae88b4f4879fa4e41d3f97b1c2ef297dcac59d5949ca9a0a5f170acbfd4749d2fb2a2f2198b2415dacd24894f51b1f21f25d8fa268b24294941a2c9447e83174c5928e8c70fe26a3e8b1f517127a491210e48c958ef94754a1079f8244a12cc9492c5c96a564e3c9fca324e9726c3ec651b588b14facc1469392a90a7e2214b4bd17172629e92f4f6828892a9f4692f29697aac43a5ec7043a5efd257194592e9f116a303c9ec498669fac91a95098c749547d2f69a33215289712e8d2448f21c8c8aa8da7c7d89724da646a5562b9 (by decide +kernel))
      )
      (br 142
       (br 82
        (chk 8 3 3 4 8 18 0x12522c28dfa46ae4b4a4e9593b4ac3dd3f36c962298891a5e6d1fa46cac3dd4e36c65fe0da09230bdc5d14b4dcfe7ea5e6daea2ca327e5195697c9626c714b516324fe62115464653169a3613222946948699573f4a416e63a1d168d95669d44db250d35a4db197ec5c4f877458454c5461ef3b1ad434c54b1ee988f27b2768ba1ca36386d31ca322d9a13f9294e8b47c9b5bc0c898614c585081a573f2bd1fa19ee49d764a0afd760693a365195f258b9122b725224929168b9127f095a2d1736c652763acc266268ba6644d33aa88b2ba819378b8a19153753a673129622e7f4bd131aca37e94e99c952763be45b5727f81a65f5b98f1729cb9988b789c843f83f96f254ad2766a428f92e22c2e67e9ba66a2cbc95c851b335fe19b0325df211a5bcfc4c67eff46e2623546d1 (by decide +kernel))
        (chk 9 4 3 3 6 17 0x02acf90c750d6b4ca2e689722865ca349b27ccb7f849d4543818999128b46d035bcc499a2e68c648f9a2126438bf31206b3444f915943a56979fecb1114dcf243b1c5067e5798f134c87f89981b2c9592b7fa229bb1c9bb4488a323c8de7f91155ae43e5969087f2a58e0e35d5055713049c0e62449522e5039092189adcea2268cb1c88acc264fe5bbe563550659d45067e45ae90344e4247d135496e0e33f40cc759921588b32067fcac7fc4da226488af25512b2a96e599652116e59b467a194a90ff91b45172cc63a2e59ac6334520655445e14da548b790a262b28b31d038ba3245c65a7c65addf20b2c705f63a7cb72a4f94692b59489c8453be4a0acd1720659a2f1958a147e83da4e22d724b997034f84c4876589f59c0c32e06206c734517988fd4f513599bc32d6657a4c26cb324c7baa607234c8638c77b96666a7a9f04fe0663bdc63b36ba99132a98884c9b43c936458438db3f3ac0c81acd110ab2be7e8dc4d6e09d1b5a7230ea3e89fcf569369671105a67a949b606b744c1dd27170b923e0611e7f6392e5b8439324994e6d25c8f196499197b9464bacc4b93247b1cca1d4b78bd756207b29cf74cd8e9e936498a926d969922e9fa46ab136639531109b52c9345cfeb113d63c9c4f5134584cc0c195328b65a4e57addf325 (by decide +kernel))
       )
       (br 126
        (chk 8 3 2 3 5 19 0x08cb2c98adca931c6393f2553e5bc44a09a253863c9d3f92892b1e2e4f62219aacc5c8fc453e0cb89c9413f65c4e4b650d1928ca449156ef922e0fa9fc952b2825052d3fd17136386d45c8907f2268b92be56e22f2524a89a37412552959893a56c728a4acf4b388a644a84667b034453e053cb557134dd2946427b3f4668b113e58e504892a48b45cf95b89ecfd728d054c4eaa4ce8a22ea0c4d2f1f28b9d65a516524a67a23e99cf50a0f70329294acd410aea0aa52f099a7c5c13f1cd41cac4d3d3e8f297946f992b249484f8639a699ca52795d241a6979b42cd9a639466995e452969b9f695a7e521e49bcbca3324b77cc94b98ba62166c94a495253312e42ca3353f4925653258d8c95242ceca52d3f325f3252247d9133189899913969f36188896a8a4507912536a9253cbca363ca632a5 (by decide +kernel))
        (br 146
         (br 124
          (chk 8 3 3 2 5 18 0x02ac8b1173da2608789a2ea5459fc9f823d07a5a427b25aa329d4a1623c9ed322067b4cca74f82aa5b1144d3f29557272a40726f28c9321c639471740d1354913a18b0acb212ad2f44d3f52d1f4b64e0f653d0ca917db0a5b274f4a49369ee54fa13b310166434d174fa389541bcb21650e388872aa56da1d4851f4a3162a591f13d2f1bd365252d939e54ac9156b6889a2ea53f9471263f94ab3938994db441e54e9f93f40d114c84bc0d9249849bdc8b4ccaf87f4dc8b7ba7e4bc444fc8b649114c93e91c0c3dd3fafa0eaf4d8852543e9d44584b914313e9221f4913fa64b6a4c9f54b2c1e4d183a2e0b148db531153506431f1264f9162c6da98cfe0614fa59a30740e664f44d956c99381fd974b2ac558ff278987912217cf2cb5791349d4ab7 (by decide +kernel))
          (br 136
           (chk 9 4 3 3 5 17 0x013f3db34a69f54519a519144d922498972cc7b3286525c732283ca7c32accfab10c725ca3b39037b87f2de267504d87934cfe4bac60629e3f91f274fd8e1649b0fa992956631d170971e5624cb349fa4e5cbdd3e96834e7f8110a22d452d2667a1f452b344f513a9b1c3364e9e9a699a7f2b18e26e55cfd9a69c5f326d15e5b9a60a566a7a7b0a54d86d25cfe47ac46693f58ade061d49f91eb1091d0c48b4c8a992ac246f74fcf6184b121c44d16698f6912648aa5638452953d0933dc975894a034e3430cd52a6c53ca5639265595f191032ae7eb7598a345c52a7e5cbdc5b936cd4f53f5d069a5ca326c7baf8589fc8f24cda19664926559733f41d1624e7b41d3f11e5390a51ac49fa64872ad8e34c1fc992ab2c2664e42b342a99a3aae53e34c99334b1103b1a5a9f95e699164cc1d6e0da612e4872641a68b6498e5c9ec9b07b3fa06479265b936b11a64d86d5b9729f528715947ba149f09b2dc9fb0a86a559c843d82db2d621e4a748c97649322acc9334af389031fd3f47c36966991924bac4909d46493e30a94af4d8659926693369136a54fc265962659a6d9386f5ca544387d03fb1ca0cfe264aa4361658b3154185a082259909f5925c810f418393259c84915b8b9133213dd3ea9 (by decide +kernel))
           (chk 9 5 3 3 6 19 0x040cab0fe219a655a26c7226b708f8ee9b28c97919264781f44db34b99192e49c0c2827d9192624d2326e570745c3352e69c853e0fa7dc8c1ee8e91a07170ff13017d247b91c1d21639270ba3d9031e46546d22429fc91a7c3fa1c972269083fbdd964ba4c46e469b5990725c83d1c50d2e4f9572307f30acc3f93e34d7281a4c9b4a85383ba153e4392627d360fe9f0fe9321d6647c0d6eb11661b4b38ba368385998e55909614a84b9a218e7b24ccba89fc68a6c1623da5f0763b4c31ea64fa5e1d596a909f81ade5217c63c1cb31164d9265992e83b4444c912548783889b2d2e4a503598faa928e4996e0ab074fc976899b21a0a6430849cfe47b1df689a361463d9a71746c939a65ba86aecec9dc86062dd361848ba4263c0c1fcc31346d660fe598f6c74a87909148d3b63c641ec7f2725e488fe0e4793db4c9b13e90adc3d94621526908f2b9047b1cfab10a11e7124f89f0a73c9eca36388da42530fe7b9a653b1d6219a9f4844eca65391e4dac56f03093a7d724842c34b4c4da90c5cb789a5793f1963bee9a1ef0344ca5a3e48e0e2ce275146ca793e27c2bd4f488fa7b4bcb1153369e58f1910722cda4aa3668a329b22e8192345d2b83a5ed3045cdb03668d341d6257a26b794a9425f17529523d89b1234d926af28c22a5c1bc7f0f67d4b8428fad31fd1e242732cc7b4cb1c4bd2309996c853f24d2b69897dbc9393891a8e2e950712b83928c9724e4da7f2f24ea5d04879898b44c874bcfaa98393749c49d62a51ed0709728c8ba9879274975886f1e49d3da475f043aa2b1528f6a195222ca921c9b37d3c5b9364984e9fc855895226459255432a50e46e464bcfc4d90a4e92a4b859d059a90c7e06c9 (by decide +kernel))
          )
         )
         (chk 8 4 2 3 5 16 0x02660ea6a9481b247fa07412c49f8f2578b5c1c68c4d3145c52caf8ba9e1eda3431a289d44fe243074d87922d132bd6f291273a95128c9f49c9b528cb065be663234849495e9b4c890a2c7cabd275b94f0fa4aa6ca32cd924854925cfb588a55142944cdf3314588b57adc295f3271f24ca5264a562e8d9272568bb25410fe59ac4459a2b789cb456d1349d214292a226909168da143ed132c88991365b6a559207f2be4e4d89bbe5293ca55322526509d4fd239396e8da15633d04ca263ca6e7524e899f6a50a1b1df659d9450d27116b327e7e90a0745b089b116998fa5893f4526464899184934da567b11 (by decide +kernel))
        )
       )
      )
     )
     (br 138
      (br 74
       (chk 8 4 3 2 5 17 0x02bc55b1c4f83f916cf5998e5589f7e8b0abd1b0511a444f92348b55aa43e9164d9fa2a47f27c8d2243d8d246d849a8ba9128d27e925d17995a4e448f6808a7ca66229f350d3319793efd20eb693f254458ea504ace35d4f5564d9464b5115385d0d297c94792248d1b51152b249a87d3f60a3a87d31229f5997a5610197cd50545cd2448a34fbf45b4fa9a9357ec443ec954a1168b9247901dccb45a567dcd6ba3e9a4b392b4166a9ec454146ae41f6538c27cd24446c2a4c965a2cccf20c7b34cfa4d8611249b469722352d1a646936888a4d3d41429f60ab1 (by decide +kernel))
       (br 82
        (br 92
         (chk 8 4 4 2 5 15 0x004baa44ba7e422b27b4384fa329594e4f22e5e2ef253ed634d1624590725c9fa56d32a6431118e414870da854940e4699090a92a2c44c45a60d25893f2146d2b2ce3213eaadb41a47583d34022a34ae9a43916854944f92b45d4643c45527d26693a569784ad19aeb1a54a027da686598a4a0773ed652b22495c1692fd1015b69a888508842b34f97cc443947017e93f3511116621cc3a79123f667319f9113f4b6cc656333014c52b8b8549a7734ad1190853c897ecc443947014852b4466b1d1fa3690a135328fa35a2c851b432a3f2f43830e62a9898a4a6ac7829358887d588f28d (by decide +kernel))
         (chk 9 5 2 4 5 19 0x092b1cb3484fd097aad9223d864b48b2bc852a58e116c3599361175485d2ccaf90d364a147350a36190e5bc5c44ca7a8d1e43b1c549864197525484cb0107923da64892526cfd24f1327d2e0fda3c4c8d4bc79415161d51d0f9234ba8ec4d2f1165591a8706d3f88f3a9024386d19d1d4295d1951ab111a7ec158e119496428b2044fa3ab32c4af2359e1a69f07f8daccf92ac9b5ba84101ba84d97cd4c91352dca980890b0d2b4be3210761c6430e6a54a769fa3701326db4d2e841c3d8cb1c9f119b6924c946902235f226aa69521a50b010d3318ea2214e45b1cb7204b3464f911363a6664a636d7ea24ab9253e65a0b6d85f3256990544c26c8d41e0a3f6274929251c9fb0936a784d8fe3cc8422c9f2a46b90c1e9a2db639492188c94939164691d5483c916998ff177e8a992c0417551a5f2b051d8c4f97a769590793c869b196181fd3647c951910a216321a693d854d4a64ac758913202a322c5d11e185263d8f945c955e1364189b8d9fc8b08521d425352b4a52392a320c23396d16c759861c948c92e1624b93e97c955257cac49e9227cb14ae32808b192acd9e7d (by decide +kernel))
        )
        (chk 7 3 3 3 6 13 0x09f31cb718e45b0c22c8f49cb72de2be56a0a03354fae444cb331e023ea4a8c85b913010fb194687d16ef91f25b9d45b4aa8ea044148722e53aad8e27c81102a72a58645c9f5ba35421668945c4be0295aa431d451dd5e224b72a53d809228d648a34f44ad5263c750515d5260a8e84fd164b95f3d9a89fcc443ac335445524fc972848b10e97a329f63935585498ba3572fd14e61857e932b44d72b1 (by decide +kernel))
       )
      )
      (br 130
       (br 104
        (br 74
         (chk 5 2 2 2 4 9 0x04fca513d24b2d515a646a4f2312b69c84112fd24a51975560bb273f53e3a94a3f48f1751ab9 (by decide +kernel))
         (chk 9 5 3 2 6 20 0x044eb650a3412e51cbe425452f4de369389bc75291364fda7210fe969225192f4d49e5656c8923c8349e0e34d0707ba147b1dc8f174d250d342969faa6d349ec2a4a9a49ea32d099a8c764a4fc972144de5a95a52929fc96a7f2789a9446c894f90647d254d92147c9b23c5fe3eb3a0689a424f51d2367e8924e26c8b4fe3e2464af920693a3652d3f1469b46d1b231464b51f48d1b074c91f44c8da0651a35422769ba4f2125a92a7f1b44c28e469ba2622e3e93936f923e5353f46e5a44e528d24a9b94b419a61848920292df48d4591f4949da05471d23620da620d4641c53c7c8d45a7d4ab708ea42484fa53b4d3513f95c9c8d11a93c4d4ac724e92a562466d5092228c8b2368fa456e16e4b8da9912e246a11c47b63cac27e993f49fa5a49c9d8e5bc4c69912519171f4683ba5ca322c538ee44d1ac711b45946b712246d3f45c7d4aab135b890227e53c6c9f13e4b9231f4c87eb1d1f22c24e5d7b92e9f01165f9fa3e5d558fe0fe3c974409f53e916694326cab0489748d88283494fe338de559161bd375307d459254ac7d42820e4ecf488a59749b21432a2496a44fec324af915b4ecab7cc7c09fd4e87212a7131ef1f11f53e5b1b28c6d3f81a9fca34d9ec1dd6e8f92b24a95c0c448bb1b3f98e24a7f9384d9a48147c8951c7424acd1f50a49c8d8f4691747d3f83fa0d2b1f5469f52acc28cd24982ce831f091939fa9aa4a9f25c3d9412eaad9a4ad1f2471b1ec46d1d67a2c24c73959168392e8fa7c5151f698791cd2b3da4e4491f4592b48c66c7d1305f4993e47a3f2722d2eab46889214958a68932b47c5d699f4a691f2dd272ea4b1d14342a4f3523e8ea354ab9 (by decide +kernel))
        )
        (br 74
         (chk 9 5 3 3 5 19 0x02431f1faf926a90a4f232570713e9d1b14e45d3f41a49b37907256782054e3f87c9263dc9c7f3e85d1fd16cf3f5425584d9f46f22d4a2bc8b4cacc4be46106b320e9f24c53aae4e265fa13e5f2ad1a0fa2572555b4d2724afd11692c0444c8b95a0e8d52b1c48d210e2175174911b47d2f69a4f259682464ad34e8f92667a12f2746c338e24b53d48e4e8da9c994fd3622c8fa5c8891153a9e40e4a7f10196a7a8da4b3514e5b5659283fbe67b2707f244971eca9c6cfa15d3245a6d66c925a528da0cf959f20db254e5033e49348e7b2723657a6c3f90243b4c69a154e0feb30e69b2bc19e4a49c4198dee49c7f4445b57b2c33cfe2aa3c137033dc7323d927b11e59a464948f48caac70fe638c64384993e1fcdb25123578fe3565892b1d1f3db4c18dee9e93d51541938f95b50769a14fa0c91264f9667f9387b4d84f9eda7252153a28339444516723da268fa228da9d1a0f93e8da469fc7c91aaf2469f9256982a8fa3dc8d1146b1d32b105064e699bcba4585d1a53d0b31ecb627cba552940f72549921494a7ada92cad4ad33e8499f4d322d3a09ac7d1b52a2c3d89f24c9ba953934c95fa2223d833c92af25c79a09f5350f74fd038f8ab47e228da2d1ab9 (by decide +kernel))
         (br 92
          (chk 9 3 4 3 5 16 0x03eabc8b27f11088a34cdb894b271114b9122931f52bf46193d46d114594e12727444fd4fa9213a8b2c49f2dca78f82829dc2a4c93c4422d3a42ade4a0b727e4a9d234a791888c9492c7d3748c3f64a8fd254b0309f25cfa378670d27150449916b71bcfd4e94105d229263788b1bd6e9d08fa573d4e895b0d1f2ebf6e22ac3d9869d13f47c8b81adc92bf6ba24a58b36920a4bf5164ea4e3152acc1173f4e453c8c9e94b1d44d1a4aca511a4f94b1147425f495290b257e86194e8d19a1f4c329d1b71494a593b1c5999e4f95e6688d9e84fb353d9288b0cda0a7c4dd9e4facc4e4cf29caf5985a5619eab69d4f94a2968f258d9430b4a7e8d1d59e52a2c508ea3f4b71c53a33d3f4688b2354a22c7353a7c6693f4e93e27c9d52ace3e27c4fd394e91f66a7b2591cd449cd32de4aa18a724a12baed1c4aeba53c7d16d33e8a6b0c5b5a72b8e82e94e2be9a378c324ce21dc931bd6eb32563a89c9a4f72254a8f8c31d493389072951f5ba2c928831f4539c5419396e9f4e8714d427e574104e95e519064bac46f2ac3e93a9f93a6a5bc959b21 (by decide +kernel))
          (br 128
           (chk 7 4 2 3 6 13 0x0a54ec9b28452a7e50adc9d936af1865b912990a1b0d4a5194e559a6294895ba2c4845d9287d0fe5ba364da2d224483364b2726cc30a393adc4f8fb3f4e8a696ea1c9493b0c2ee9b2dd2750e4b3f14f4952acc112b74f892a47275056627c89618c927c45b0d4b350ab9383dc8d1330d1d1214749fcb54fa59572724693cd54ac71868d (by decide +kernel))
           (br 68
            (chk 6 3 2 2 6 14 0x09ca6a53932b32acb74844eb0c4f9354b5665596e32d4e44cf961d240853f59e899564caccc90599fe26c30ab2eadc6195e53956204f94c8f99cc753a30c4acf98ea751b3d (by decide +kernel))
            (br 158
             (chk 7 4 2 1 5 13 0x01227e9021fc8326d622ccd32bc8140d962cd2b27d86585929d13e618f96384faccf95b81fc3d8fe93a045d59b3c20cde7e936c30819299661adc1f481b2e4a61ac53a113af9faf94d45390365ac44b53f91854646a722ca8cfe262460ec714e67adc83b0d1aa1 (by decide +kernel))
             (br 70
              (chk 5 3 1 2 4 9 0x052a0eaf28cc70c747d1b57a2c1b4855898e8da9cb729e4fa26c3 (by decide +kernel))
              (br 164
               (chk 7 3 2 3 5 14 0x04e6568da3e3ea84205363f93e0bf96c7959a6d6238890aa61c4bab30819287f1855e9f143409257e936ab23e50c4fa3681a6e4ab150b349694ea1a5615ec931cc327dfa30c812c4a346d363e54f04985e0ea7a8e9da56c722c30a7da61664fc0cab25caf079578c28b12522cfe4db3ca71354acfe7e956c7053bf53726e3683a26c3206678fe57add42a5 (by decide +kernel))
               (chk 9 4 4 3 5 19 0x00ab1275594d6640d6e4d8ab20c9b2dd034cb344fd1f49c6f2563d91d45906538ca4dd1b4ad23474decf26566132539370309b81c753520469922f927d6e0f94ad075993e6f4844d8b312ccf29e3651cd448a9e4d851a460eb761a7427d3a09f5059a910a6264512046798671938c33f85126481585fa0decf25d234da75664849b2049193232d2334d3e4ad4b7c88f9dd929d5784e592f91266d0fe4d926b327c2d9368120640cc724c6d2829fa882749359a062053f859383cacc9f4e43d9475d16613eb18839fc449381a4e8d9b49f95e814d85994657c9c9b27e42cd588fd1a64fb0c6182235d53482c38183d9336159830ec2992c4612c23f6bb3908329639b41131df235d2093f2a69ca56a38c791b4d2727e57966afa3e30bf6c25b652574fdbcbe49388b2083dced6d1364fd074e52fadb4d4313695a972761858c735b51d2763c8481529f420551928c35b9559a8474851753592acc9b22c22e5689a6a40cf72067ba143dcc64d8ee1de06970b64ba7c678867ea2e4ac311393a6a0a75453724eba9ca26fd4d52128ea8c9c4bdfaa7aae4ac704dc0d865793eb75292541c4d52152b1c658409f6ba10291cad2103b408c33592a7c11658c9b1fe4b534084ae5293aa3250939fc94a4e4a7b52824e523e84994c4d9f503254facc638fd48535458a5475230ee47656b311f9aa469f24e52c849b92aac40cb5a463e88b511668d92381a6c498fb27127a3c864a127aaa56c726d034cac59a272b32c41741bce23fa049b598b32bc8f07d16c935994b409fc7b1f2909022ccf93ea6d623dc6f32d561bd1d2456f250ab40a9c16ef92c45d928418fa48c9566c30408f63f956619372559a2d3aa1 (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
       )
       (br 102
        (br 88
         (chk 7 4 2 3 4 13 0x1494846395f4d29aa4d4419251c1c9345e9a15427c932ce563de14578af4fc86232713e36a42288b31ecaa9b2063e932899f68b85763a94929a1c0cfb2caa6c1d2120e5993e8da2e2d70745d1ba6a3b2712359a42535292c323819f69b92a84a2a2e174819f62146d1e4ab65535079291710a2bc979088f24cab258892545e3a20e8e8da40c3cacc6d29c948dc5d6e5853d4751ab9 (by decide +kernel))
         (br 92
          (chk 7 3 2 3 5 13 0x01462cd568527c81881a0289a2c7945c891bd6e9d15e22c6d3456e1a2458da894f9567502ea4d5e1fa951c4b31755626b251541bc7d939fa954f845a8d6e49cb712b353ac449e89ea568fa7cab45e2213f286064ba2cc727cd18e82ac8b359131b45c9ec7427d2e3dc466a8d (by decide +kernel))
          (br 91
           (chk 8 3 2 3 5 16 0x13126a2763a26aaa94af946d2115b4ca86999271d98c0c8193eff098c8df210b3d90c1c45846be44750b3d20683131371b5169aa371709bd55354c88ecfe06918ab4fd038b844a451722c26d234c94b038f9fe10a90a5a939468da64a3a528e9fe8da5aa5898459224cca5210a32268b528a54ccb60ed113d45c9f3451a22459d563a02ed35278eb450323a12d34d3539215a32113ea69fa49d31147338ec5d4b01055915924fa521dc8b2cd4123a7127d3a2064791b19c6d3588b4fcfe23e91c0c9f94a6a22d018eb454a88836c0c4545d1d14148e0683b453325 (by decide +kernel))
           (br 89
            (chk 9 3 3 3 5 16 0x125225350fe4d9270fe4da7d4383822a54508ca4ac95fa89925274494b22563d9372550a7c898e8913448950422e72494954f9131728245ca12253e38c0e6a8126a112688e29aa153a47d0744d174abe445d35448451f64a11449541939bc26e3e8da268b0e2494df3514645a6b174ab2441d13969558e88ec5d398094d4a5031a5134748bad251902a9929899ec2d889c755350cae4a44c90a068ea3e95b4447cb7011f2344f6959014ae3b1711d0652e9ee067ba2725a184acc5034051d534224915854d969018eb448ea2e53cab4ae864ac964e08ba84953f88e93e949fc9592c0e6a1ec8b0f68e848d1b379ee4a4fc0c8e8a1204792564b014d91b44d011394d52a808cb1701c8db5d2568123a4ad4f8b95e8dcd48e85f95ca54220446cf7294ac95faa510226cab3883ea6cfd0f95052b1ec9345cd493893cac719a88b4fc7d2049f4dc952a50ca327d3526d4b11 (by decide +kernel))
            (chk 9 4 3 2 6 18 0x0127405254d51138a7a9512a9b12a0eb1345d0122e88a55fa3e44c66b1729e9fc44e23f47108536a042571d44dfaa550891cac714c495a5298a5417d3d4a52a4b54238c4c1b45f185422cc751146b1c13264cb53d44942242a15287dc9c9c923485332924ea54a8639169da7a8928446a563892108d4ee62f91f290a57294ca544b5f64a52d4a942a58994109da6683317e84a94afd486362829e88b50c4e3a12b4ad04fb9a8a7c7d2320ec710748d3f25d1b2b137214d5418884a5fa90a944adfa96a7248e6a28c9f44a423e4e283a543d9264693e24c9f91942246f91234cca5414aa3a5966b318b89f03e4d921204fa9919441d3e6788ba0e94cac7b48532a1090a5691c459e4452e83a5420f4d3fa3a9a87f7e9274d427e2e8dbf52aa59284ec743ed2563890925535028f1fa898b87b20d3ea528a9511d4e54a4aa3602af (by decide +kernel))
           )
          )
         )
        )
        (br 74
         (chk 7 4 3 3 6 13 0x00f619494cad4aa08a9295120d69dcc52d524688c4a25334189b1d1f05494b0367a264d5418bacc52c9f52a7b1b4448fa2697840eea659895929e4fc0492a924fc5c0c2a33b90e3d91245c6e6a2e25793f1b2962932f529124f95f174688ba27614dd394ad552cf35113a2a349991646cf622b9 (by decide +kernel))
         (br 126
          (br 82
           (chk 9 5 3 2 5 19 0x00771a93e4320ca70baa9b1c7f2dc3d8aec766219eb324cc78ca02650a49751620c6b4f85f33c7f1bc9f599f45752b1b47d8c8a291663dc44ceba614db192bb2512baecc63aa4ae48906398613eb33ec5e4a54662f91120b6549165994e69ae4c7a79fe0a9a791232b1cb71258e853ca3259aae62e29b1d4b5494a53526aa6a53318d88ec5ca92765a62e54a9ab9206b311ea793e4494f3f952c78ca1c8b9865788b5998e22e57a3f351f6a5916c78084a58657d253729263acc831025995e5484eb0cc747caf94859d8643c5d1f7cc9496a6626e818ec04fa1531d47d193e48ba664ce32266627da3e87448236599f48a4ad53194cca5a7299c5c9da569985469e8bccd3b1fea7cac8ba569991737ae895a2c6546d531d1fe93a664cc23e4aa4d2c9f8b84f8fc658dcd422f19b39514cd3995a4e9ba6b1122222e6aa4c7d72a31358ba364f88b92e8d97751d85498fa3a0814d62e651f4518874fd439a94f9b853d7385999371d1179ba671b8084ce9e22d3329e3693881952658fae4c798d64639720b947ccb3546c0faa322e9e26a8b2a539535455c993172bc1966a475351f69ec78084d5731b474f909ac058e8da3e7c9966247c29ca3a595e0fa5c942c72beb634c63a845a63ab995c5e4a1865192e7d494a934c35a6619525535731733c2de49dd4fa5456f153653294d1954e5452992b1c536924094eaf8ccbc6496e12747a6e9d9664dc53d2d3b8eb1cb78c939474bbc648c8af4bd8e54c94fa045c5ee71d08b4e68b6111d6396654c64459527d8ba9948cc758f3118598a229ca8b2b12f6392b9fa368fc95495c8b8a4a6d16611d8e9ca0542475311f680a04c9525122bc9fabec32c2c713b22ec216d8695a8498a25f313 (by decide +kernel))
           (chk 9 4 3 3 5 18 0x11325c4d6362262e28d2746e26b711f89a0628e2e256a71753544e36b31a29891d23ab747d9e23b01464328de3ea656644a22146638fb257caa413489156023e8b30e240c95220e2174fb2554b2413ea32cca92052f09fd85f3136195e23a89a2ec32068bb24b7132b3809550818ea268b91d4a552518a08f2c957893204a359c94fa1038e95289a2eb72cc67be49eb240ab1b9ea3a814485d4d44c52597853c0d0e1e4ab51c7492a6b171523e9255392f1309e409263f89ac6e7a204679378fa2e990811f62e49e3e9f5181fe4e2067e8fc9626b36881c90294b0c8badc44ca34a53d92ace329d16e1865796e16f134bcab25408c30dab7146f93a832d135b953254d41c8ab7c9d41f29ee04aa2021c54689d5445ca944c974bca3618c32ad8e1974b44d6f258ea041bcb71fe268b8c329689adc51ace3a2368ea8c61a1e6a9942a84a2889a6a8daa6620a34bd531d47c5bc5c9fc4d3d8085494f350a967a9a9595198c75174f4539525163a51c4c196eaa591b9e8b2c9d1b22e2628c0cb4144c4d52b70719591d4f55644c98c7552c76880a2654a5113a90aa98c8652bc23f3598935448f6870c79a912488f67ca8c42c4d422327caa463912d13ea343691225f256783792e95c94894f82dd0e51a2e8b13f67956a931d0a5353f33ca91569f96d4f68a9a976222a43692e8ca56854c4a2913112024fe2e8d84b91267934344c38da9e6393f311334ba2e45a3e57c065e0cf4fda24397133c89caa671b9e91f88cd51ab9 (by decide +kernel))
          )
          (br 104
           (chk 8 5 2 3 6 17 0x02ce9e5b85b967259fd2c45859952999374f0cf1fc9d2392820c8da8a325cd3e6249c939749748e5613ab92dc8b4963ea348423d523d9363f9022ea1e9a49d5191a28c8b2747f484b71a822d0349d666396f211665ba1c8f96e25c6746d9e2f9163f93aa34c81965a9914696a3e2af4d4665f752863f833d469fcbd1f1ec8bbacd4ba5554d515270fe63c9f48c8726e5e275475192c04988ba16e59c969616e92c7c8d20c9ba9692c5d4697be42d9161163f9a7315b88b4c499638698d322cd62eae422d3f80931176b69594ec708b3594b61c6e5e4d45bd542ee995967e2b6d331d3322d1ba6a7216eaaab7334e697311164dcdd2b90bfc50c8d3e586499660891dd529327eb329c549124caac2e9328b6383f9f2c310ec74b88fc05461fd1f0ab8fa8d6e30a1067f22d6eff8d8b32de4b13 (by decide +kernel))
           (br 92
            (chk 9 4 3 2 6 16 0x1031a688cad130a7a160663c04a795195861cec8b47d2b50e0620739556671908da69858ca5717051a4c7b9591631c8e4e895c4455a2da627645c0d1144d6e116491e49d4c51a534116b73bc0c22d1a3e8f69f11747e06b318d7422d6e232ff233010aea2e33136383da8693a7719043ce70b3147c464d314e45d3ebb25819252344dcd34ce3240e4a26269c0eb28712581a6e8fac418e4b2f117138b9272cc88b4c98a36566d0ba872c322e623e82df75a5cae3225e2ecfe020a3448ee3f2349708f4ad0a2e9f44385b3ba2e0647d2b8893f52c2ab732267e95b0e262ef0350d134443dca381a2297d3ca1a6e89a5f19226a5a5f2b9288cd1452e0697a27254ae2ea922e999695464a9b85198846c0d3331e0222d1747c5bc051bac82b74f69d2d3f4cc27e8745c052b46e5e45d3747d33274618c28dc0d0111b27607252068b51a233507fdccee44a86214892e25b94f4d808aea8647a2ea94e6260c353662a934e5721 (by decide +kernel))
            (chk 9 4 4 3 6 18 0x031d1f0f28f96f0344c1fe8ba5697a42d326c8d6195e137035983bc0c9b5ba261335bc0c26ca27cb0c2870345cfe46a6ec71f24592163c4c61a469b90689aa513310f79a899cdc9bac6563e852e6ec329c61cac5eca6d2c8b53b1dfe4cc6d20453cb767a0cb114d5894b35863cacf64d96e45a9e06296619423eb4c21e9651b1c0f645a9e9651907038b857696a1a6e9da5ec71694c52b5158f172de27190b3959ee9a8872c40de934ed6647b1c26d52408f2c32de0689a5e4d4bbd0e2e30ca934c2ccfe54a4e15d3fd442091695b4c94aa5870325654c4c1b4811a67baa4a6a9ec381c648c8de4fa729b27ea7a4e4cd3f5166ea88818c9531113f5995253428cc32c4ff5d0de2d90e4b946a981936cf3e826f694e6974f4ac4793e1fd2759842acd9e1665393ef712eb16186f2c5362771926d6f034bd1350c94136b392a42a788c9ad3726f1b30b3349c5349b2648f998a2a9af752e762a66303097112a922c9f2cdee1849949547352e60954309a50a6c679463fa25322dc7d50c9ba6c858622c22ca59ed85448af48e9e7f045d12b32bca3a5c9c89a862874d0feb32bd2d4d69699c642e90e479461128c8fcd6a928a96a6a9995253aad8f01 (by decide +kernel))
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

private lemma closed_1_2 : ClosedState 218 (rootR 1 2, rootB 1 2) :=
  (br 130
   (br 101
    (chk 9 4 2 3 6 19 0x00ee4e8a3c6e0eb725c2d686cf11b10fa1a4ecf28621e919034367c84995a90f46d2523691ad592097a6e4a57c1c43d352be7a4ea5b2319e48e0f2146d6295276838cf2c4c39589d96eb529e4e25cc30bb2c52661cae1e1464b97657ad457a76958b0ab2b55767a9ac3cc3919350c34ed6b078dc348d9161e4519a72390a56237210c995a46af30c91a3648d5e0fa41a472751ac60e9f08ecad1b4dd2349d254a4975a84ecad214952946c4b8ee94c8c4693a4ca4a42a9d862468785192f1d43e8608d50d2ef72764eb567842b0d3e2d4535358d9438e84f932cd30c9d4754190a245a94e928d34c843936811dd2521e9951d3a2149d4953f23071224a714f2523a92a2d3acf5b84d9234cadd7627c5193a3b87d4349d2352a12a4ec9d3ecf09e8f640a6c991369528c9faf8a7947252349529c999a88da38a79eccf07fa793a9f93c8d630307d49d0324a95c1d62c712b6795661a362d691a764c84ba467d2653f2734e0e1fc6f05aa74f648d4e2d46f22d433fb3c8daa251da61ed414964e9f135a7b0e061332b46d434ecc3092a567b1253da469d67a760d23ca4a9d6189d29d6213d42a4a91ac491a55267f052ef2a7cf53550e462d4999dc9e1e27c93a0e555274961e102a730e369d16286a4243c8b4ea656eb3 (by decide +kernel))
    (br 91
     (br 105
      (chk 7 3 2 2 6 11 0x09905d448da47d1a8e89aa3b1b48d1f52b444488b4ec84344539068d4c88db0c8ea421ee3e8b0f659a47251024c91246a4ea74e92149c91a72a0a5290d2417c832668653c7c47a7e8f91f9193f2552c0c4e88d083a591a4b494a363691a95a2282a52369188b494f69d59a1b07 (by decide +kernel))
      (br 89
       (chk 8 4 2 3 5 15 0x02868ea430f24e2844cb0c33ac433a4b1d09b58912cd16333a949293d6194e4ca761f230654293e5185893e851ed2213e6194e5b1ed421122ec746d0b633a1444a8c3da454a4c816c7b9da9725224081679ed3b929bc142851fe4a44b0c44a9c994e824d32852944fd2792a746f13d50d414fe4b1f4d90d1392694e27f1743e4a9d05fa1e651bd3a9923a92a94419812f27392c7d170313e868810fea18e8995894e2148fa7e27d1f81a1e916687b22466a2c9929d3a11651c752d27d4a1fc4feb63f83dcfd0f53a143d94e4ca75871b (by decide +kernel))
       (br 129
        (chk 9 3 3 3 7 19 0x01ff1b4fa148f21c8d29c10aa72dc8c8914e7b2769ca4a2154e2348b9fd255083291a3b9ed624ca4c1451220c7b19491224369d4155069c84f53a3525509622342256a469b532bb1129191f4948fa4b513d87b9d9232fd1f8da8c4288da142aa356a3364a48a3e27b1b47ca1a369c8e2539324f9868e8873351a27c9929c8321ca1a351d47d6b3f3682d49e10aff2d45e4f8df5b24c9fa9d1f3d88dad4752651d09e8d132469866d2049f44a6c9282664ac31ecee4f84853b3d93f251234313e61d34da11e4d90ac350c8309926cda44aec3b8898da8e3a29b3548d292833947433a371f46a94529123d94e11e438f6449b5862472513f36b0c9949821e7e6d2948920440a9d369d05747d1d1868ea748ea649b87148a7c21d1a4e90aa709d2354e3b91ea19ee7e0a73da6e26f5b26c6f6193d4fc6ca0a8e9da864ec845a93b1d13e8ea831f44891234c492246a3ea714923686102a723d1d92a759e2728f96a448de7b26ec318692a7c409131d23627c5d186929ca3a8fa354a8b (by decide +kernel))
        (chk 8 3 3 2 6 19 0x024a45d1694cfc9f94a3f84e88eda48d52c5d2141d170f11d284999f9072251634445bfec620ed1a194a4d53d22f431350e645a24a5689354b62eff5588d13d2e91a852249a90a990891dcfe96a949b10f41d350ff2ea25320852ea0c6525a9a9844b4ba0de5d8e8ca892354a8b09ecfd071dc7f56d3258c34a713f4d48d3893d44a758629b1724247e1a045a36dead9632d50e2f0751c6c14dac9277b559769f986039c6ca1a7aa4922afbdc3c4887fa7ec52d4a73da3a27f1b5150f1dc9350d2d41d1a10637a3532bb09fc6d0f41d1a448551b5323bb0c4c94a49a148d95ea3688596364d61eab4fc244b52853f10f9aa352d68aec51926b108d2152d28da2c38bc8c9d92741a7a45d35224a57f891a7e2475b3fc6c09e9fd6d3b8dc1d869f (by decide +kernel))
       )
      )
     )
     (br 131
      (chk 8 4 3 4 5 17 0x010245d6ac913646ac4bf07b27c6f2d4994d9213464e087b3c9d294f68b927492c457d3f928854596a4ca6c4c9414ed4b54e4b279589b1fd17139435294fd2b5aa4a49d328bb2636b322e4c98e4585096a2851b4326c4aa952511a4dc8d9e294ff16a499322852a92cac2428ba652a2568692c8d62bb25694828cbb96b450d918a4cae2e18f2d21f1b4a6a218f2543414ac72cebe4f9163794987cac4fa1aa89671b0528b64bc3d664fc8d360a54d97649c84123506c2a52151ad110f4fd1ba4ace864b52905d459464d93a5284594647afd3f1b22e5da5290a7a9cc8c4d93a5189f22ce32b62b0c458979fea791e3793f20d2510b2346da263a94bb619921f49957966d3 (by decide +kernel))
      (br 141
       (chk 9 3 2 3 7 18 0x00954d94e10f03435172469f51ad4bf2bc5d91a5a9a64e8c9429466289296b2b1499aa86235353161f1718a5fa1e8b9130d1064cb469a34492cd54f49cb53147fd0c9a98b1791aac1a2799690347935214bf1f4c94c88b1c48f234a1a656a10653b450f40d4245d434ac50932bb142a71928b9fea1a56b502e936997f85dad4fe3454e34c7f1f4de264a34fd6d121ec3fd365090d4c93eb508d4949a8be9950aec274a19a992428ff4d4896884790a50c0d3ea79f827e5dcd4774c94703042cd53251b444d4855396a2d5469f0ff55d0e46c308f558ab255921128f4b490a4a850fea30da3fe5a484d11b4990a4bfe5a4ecd4fe2148f28d2f10a36b45361fd1746a2ca5824a7d4d89b4793951d2ea211e6d698ff23d3f9a9394d49b23e6f03116698d34d52b26c9594e4dbfcf74dc8d4293534d469f618369169693ac31124fa6cab20627d2f45e6a1f48990848e5e4f8fef72ada2a362850d352252d458fa4b52a9923576a522e8197e09f5859b3550e464aa7e07b4b532955d94a13552a470361ac445c639a87f1bd7e25448e4e7ba7d9221e632fd5621eab34536698c92ec18d563453e27c6f2c6072727621ef295ada9a923819ee9b27691a3ed34c87bb2517518529621746f1ed3a7f0bf21c693f9ee9b04fbdd364ea6586b3 (by decide +kernel))
       (chk 8 4 3 3 6 17 0x10d33c6199e26b5b33e429494f8ec0c8ebfc6795727096aecc97f852b0cb54f96614ef74dd2781c8c22eb333e1e518954d445c9f2fd37458f2a315d19b219d84aad69a93a7b09d51a962eb116a5d94e4f94a588595164e9234329ea1cd42d4e2a0a7aa5c7c48a6b2b08ed6dee4ea572751b3e0614611e9d0da428a72cc714ec5e6a11e68aa33f4853703135a5ad64f6560d19ecad330f61859b24c33344f9b4d10859e8c3368b1668619c53b3529e8e99a619a27b977432723dc9d30c19eb14e9873527e068ba8e4614a4eb0c4aa7604e9b54e4a541485394d47d5293e9961c0da725121434973454687a2e13d4cc3d179593550d21344345437b94387b0c9a8c5077528ff4f936c37ba9693a8e4631c52a46a188b24a9f4cb0c5594ec52924a83449fadb0d325fbfda72f (by decide +kernel))
      )
     )
    )
   )
   (br 103
    (br 91
     (chk 8 3 3 3 5 15 0x014e3b9132f8694a235a30f009987a1c939fa5a51a35a2bb12d2764e324455051d13250ac42accea5122cd242589329d87acc23ab150816e76852454a0a14287b409126f29d3a4c899091c96764ca74a1235260d1ada347508d295518b9333b0f614a5b29d029d5192112121cda99284a32c5762b29aa831f4eca0c84535414c5320fe8352941908452766a3d91b1723e09aa314e9d40931344714c841a2ea34854a13b51a0c9ca9d1b291663894e4e93b13a809074329e4213b47ce2a090a7ea4a6903a91f2520e964e68256dfe995f91f2968f94b9d975471d45c0c08b59d0c4f5359f8b12749959c8e1e7f81322c8e2858e89d8ccfc16c811b53a33c8c4748f4ea532108d4083bcfd3225290a3ab52648f4eac606cb (by decide +kernel))
     (br 126
      (chk 8 4 2 2 6 15 0x04944c94a27499324bb2967628cbf336321665d94b2529e3f034d439956a8822d324d52aaf6697ea583351699274951464c881264a503351d2d3ba093e08152c5d51a74cd254f6b3818a31e52d1fc3c9569794e40d469d25e3f9032ad3551a958626a57a5419ec64595e15efb96a6529099a772d4948fa97294d433a352aa55dc5c47d19458d140d7665815653ccd2d8ba329d2069aa9586ff14e5d94628d0f3fcaf3e834a2c87a2e539469d88b29d3b8193ec332c5f836a2c7b4d4a381accaf4e8b3235920bb29c8923e068709f0611e5668fa2e06a34bd4b1d (by decide +kernel))
      (br 131
       (chk 8 5 3 2 5 16 0x005d23e90a647b5f8596195e5dca45a95ec9094a630352d3b4b4a5cae2e7f864a825fcc52112b3ee42545458bca4ff09596b412c5762ed668bc8e867f0448b485519ee878a1a8c7ba1e81a1ac32a2cb5a88ba474319a3ca5a45ca1a972368a8c57d1545d2320c4a9c652a125a3ca950d5d8cb20d0d20445d0348c73435769515b4eccb81917869428aa8d620b53990649c5d2312abb434cb57a34918bb3243d932b14a98613eb10b14a99b291239693aa59092b4cc42932618a32429930ebf23598a386a6cada7665936274b124c55d45536063f8b15352d28e96b313a4c84eca5214b5624355e12aaf0feb35ab2c4cc4fa14b1265669b91a5727 (by decide +kernel))
       (chk 9 4 2 2 6 17 0x007d4f63e2d4c32ee465d44ec5ac7cbe49a7452a76f713a3e838d3d1f20cba8b23ea8aee3b0305dc7e064d6320ba3fc0d378ebfc4d4c981c34a692b30e6a1877f4ac5f95e284831f57661963433f8b3938187355f96a529630320625562bb49d1e0b526a99668fa8b0b123ca59aa829d5181772b4a89b688bb2bd670f3ec7ba7b030b113b352ee06a39184a88b47c5c23ca317671a18274e34b9a827e815a94b4d274cd24652d518ba8e3226aa38fc0ca6c565209aa74a15f8995996a648f71a231a8d4a2653529576165272333554563030934d95d4d527818b18b9a30f8ec9443d3b4ad2909b11a4d61a68aae1f2309fa42af4b53386bec9a94e469294c464a352111a61849abeb7357dc5d274c9234352b51cbc2bd332ee6a8a8b14d4aca829acac4e8ab2bcb54cd1a3254d9393330e6b0d1434d5920fe37a55620c33fac53a4cace1e434235624b8275873f598955dcd4a313f5a87f48563278182749f81ac6321624c899ae84ee147d24cb322cb599a770d16a274b59993b274a745810a7f1f5629d24c995988b49c498b34ca7459ac6430f27c1ee4524e992863491aaca469d29ca35a89d2656622d760494853f9073f4e94e4cacc9a8b23ea7d63038e84f5022472107bc95031916b2709faa291c664a93932b14e83dca35a9631927d1a3e92b03456524e42ecb128e3a23ab52c6330309958485589165ac85fecb (by decide +kernel))
      )
     )
    )
    (br 139
     (br 97
      (br 151
       (chk 7 3 2 2 5 14 0x0bf27e25b5ba6862d6e82a4a865f963334ac4496f52864a24a51519acc447cfe36fb01168d5bcc49fbed2b1ecd614252a568b112a94993f4c4a69515254d98c6ca6cad4e2928ca86a0cfca714e45a834d998b74ad338ac3c2a32b7e835aa54323c8ad7e0ec7 (by decide +kernel))
       (br 131
        (chk 7 3 2 2 5 16 0x09193b1b22cbb0295f644942c72871b4cc8b7f81c51a5293a4390a3e93c890472a4fa99b1d3e16a5254a92bed3347a8c8d9764298e09d3a9c42a6ee9994a832121a96976519494cc2951e4093a5198e4cca49fc3463cb51a0a3a4a4a7d0bb4c90a4ea0d52b118d8da669f97722ca3408399469f648949fa4a47154a868b13b1f6668d8f6a34c85b9cd62bf (by decide +kernel))
        (chk 9 5 3 3 6 20 0x0ac8f6458469fc8b5193723d624c57f03050afc9aa6eb129676455354c6464dd23a5c3c132bf24cbb23a8aac521126a59772387d0c5093a4294a4a53209bcceb281c745a94e23552629424ecc5151f6a593b294b462853a15521b4854c9423d903524a14e9035989fcdd43524b3a5cd50e1ff4d04cd34a523cd146cc49d14d5294d29d337fcb464c3450dfe9994eada6f1d2a21669299a96a1ca44dede7d8a5cad234ccb2a4699d0dfe294894fcd54650cb2828d3a8129692a1ca45669e10b5998a6ea1c744fe6ea390fa1cd6422a49d2044293a21471549434ec81cfd334dd031d10a3ea5ac925253442d0e6296903598f6990fba1a6ead8bfa938327f5b988f640c7b59cd57e14b494345b8a123d0d0e6a742847a947b518854e89d3fa0422a834693a26b0d454a5429151f5464b54d29d32a90a75250a528fe5253a81acd631b085548bb4d45dcfd2d21e8b4c8b7265422d4bb31d1e1ed2323d3a1f743464f2274a10a73f91d04d54e9650a761e96adc54a6a3fa6418e409fc675287d8aa5a4ea3d6204fbee6a4d4b7a0a747d4b64213f368f6589667f09d2648f27e36fb0a91fc998d92609322c9d9f9b4b35b85acfd1f035f8504fa4dcb547a947b13f232fc4646746d51a6a5a9a852c0c811ed3afb51c940c51510a7b5387f0fe7b214c710aa75281861e5f1fd6629641a6b1b2dca59f6a750c53d3229e7e7b2664a5f71513229c46ca7878ff4b2ad0ab3438a1152508a4ccdff152742a479499161fcff4cc811f69f3e880cd480a046147a954610d3f93e41aa4a1092a1532b308551943151ed7efd (by decide +kernel))
       )
      )
      (br 100
       (chk 9 3 3 3 5 19 0x044a7c99a96a194b1d2c49891d999339a91da1c3c4b51d5289d963492669d92b438a89da9e56aa6a952454d0c96a56622dc630835b8c66b22a94a76a888f9297e810a8ced2bc1951ad8389124193e669f2a2a1a560e9aa8c2fcaf29c9f54ce62548aafcb52be8610a4c9faa9912979cc8d8ee44a4e10c731dd272c4894beb657d0c8f55847aacb10daad156a5224938fe47a7c224a52a5fa4bca956a4a4fabc97a4a9f9124fc1d260ab8da54a752caf2368694d42a6ab14192f2b629ec6236871b0857e895a6e58d254352e361750d25487150c6a68fea7863a1a5e9da9617d0e49c1c4f8af20e7ea369256e5ea088798aa29aa242c53e63a96117498d9499389f235315488adc52a3f66aa551bec93812b154c44c92b2d7f95e3149522a9bded254a5274f9299aa8e361274f9529a9628699a13ec59694f1b127a1a4aad2dd57230b54392a588c52fcb12644f8bfa094e33ab48e866a7e764696244add2624aa0a3aad0ad66a7c2a2ad98afd43292a19352351d20c43a9e6213f311a512b7458b12dcc51f69dd143eca51acb13fa3e7fd445453e23456a549f2f84aab54a448892963a79013e313cab4b525535529314d57144a2ca6a86a8a52536624a8ff539122c4bf9a89daa48952ca5163352fe3b1b51c0c2b6862a299ab499958a6c94acc753109542933358d8a916b439269d943a093efd17e58a8224aa1c74b11fd0e50d264ed3ead053c3f4b4593b4fa8c1fd464c95a7e93129cde4fc6e060fda0a764f95198a530329a10e912669f7eaa31b2364c9464f86f27d5f2b8391b1314d6369fa5a459569113248926449464f9352453127d158d8cd91a142661e246932649f819128dab56eb3 (by decide +kernel))
       (chk 8 4 2 3 5 17 0x05247d8d9f656a82a3206c71354c881893a5a55fa11a7da4c7b20d2383846a54832eea925641a66fd0c6448a98f67f4ac6d46bb0a326576b524628e23666a589990c8d18d4b5195b29264a5ab617647cb6925f8bb2fe633506728d8a133b2ca4995fd0c4cd4b28d2b54a6a2fe51afe871d8d89f1294d4ea4cafc2365623489264a5999152948914c9951aedfaab1319494a8e93b4c66aa1894a864e9320f7294d48d45b3454516bf263210f62fe6246e4652a8e0628d2d13511b6f3588d53931ad8a38ea871b558ad0a991a062467ea36a724c8b66a344a444b351a98a4222507a0a649091681a9447d2181a971d0a6a36a541d0644a8d76b71f655a462dc124994191e3e8a54552abb8d86397efb2dc930509ed2aa89294b5525baee0eb1 (by decide +kernel))
      )
     )
     (br 142
      (br 127
       (chk 9 4 2 3 6 21 0x034c2969965916448b732d873d0d332e5ef711687091add0ebb2464285d91d32b1054c6c164a94d9ee5b4a72a546ad648a8cc53929c792648f14efd15248e36a36185466291a9c9f246a313114e4ccfdee9192351b0d965d85da3eb52a4930f652a2ca5a329ea3ea7236a1a8d6e30a479265d9369921c8328687a665f13661a5d7e237232954325d630314226628cfd0a54da7e38a65532f103a7ce543056533317b853cc54351c6d8613281adca32ac0da44a468525e8d9469950cfd61aa59640c2672b1b2b6975f8a90fd54a957625ea1a668da1563351513f6062a52355a862069994aa34fc27d02534a7519631b13fa5cbd436182366264a4655a8c157314fc9354bdcb165848cab22546a92c5772b09d4b4d32ee4627e7e1622534f618b15dcfd4729f3104c8f644b0cb19fcf45b8fa1574f5694ad308561ab698cd63629f7b4d4a7a969f9972317b5969e5fccc53eb652e6e2dd96d32972b9789894691a7ec32ec2ad32b505a93b7b57e620a9ad51669c6e7e2d49d91adc4d9035bab48da6e51856a2d764dd6a53c91cdd535ba96732114252a5e958a1256a92946187981a9dfa11a8b2c499a865f1394bd4a5191a58956a75689fac596c7035a64107317ea741e5322647946a9c08b4c9132f35aa58613238aa48f1ec1071b4caad7e2640f2ab8da35761522eaa64d49d26ed325e5e9931d4a5a88108d91669a6434d532f3583fb4d0e50d1f81a342ad2150e361072147da622d2181a956ed1 (by decide +kernel))
       (br 123
        (chk 8 3 3 2 5 16 0x09d91f2629321ca78195691ab48684ba7f0d2ce662acb38789395a06cb13312b49aa59626622d263dab4ab69cbc147b4c9e1a24ea8a769f2fd4f819339ac6c2735d27e4fd3153d3baeb4c81262a9282b4cd6062469b038a63234d956a922e1e4d44c5254dd530f4365e4cc4cd3197c342f94e0a59a93e54cee4b03135978aba732527e072351857e7e536770f25ea8a7225d314bd3999c3487a6a4c53f999632108e2db0f54acc15258d7cde232b513aa7125a592ea92c49b9fc0d96193312d6a3acc4bc9b2329490966295536d2629da72a3898aa4b186d44559534be620999e9350391898a4685598a92cd0352cd636c3 (by decide +kernel))
        (br 129
         (chk 9 4 4 2 5 18 0x0b30b34f8b38d8b56584050a9929c4da34a95b89932c49a86ad276b51362248d538ad49adc34e4a45aae8da862d51f22d6ea9a5a1c4ba464ed235653e9396e14b45add238fa8c1230fb5d24cb2ad9283e90a54a7c8d65892a469f252a8ced434d6362148d5bac42a6852b54327ccaa4c49a8e7624c20459598da855bafc2ec8f536be17652a329a8a554967252621ed46adbf67612ea3294a7146a5c96565ad514cd961a6bdcc5392c432aa7a59625fdac192448f653989622c521528a959cee3627c54a8c2772ecb10b1b9185aa6a992be4fb2c4bae6234b528497388a7aa28523c2dca93bad49d2725b91e57d354ccf64a3f48f1423d8b6852748d5384bada8cad4a765a1c09da5bf5191fd662649d2148d5396b1dc4094f1b529e4af93d9aa9622c9724c9f26dfa2cc3aa6c4da7e362149747857d323ad6c7f24c3a83690e654c8e29d5b8b723c995aafca988110249adc992144e90a4b9333513a3e9324baa64a1fc8125ca9538992464c9fc8f65ac67e10e2c69a4ea9c2a4e210f4b53bf4a7aa6458f64789894efd23cf22dc992a44ccd562035a2cda4bdad7e4d5512a44cb16b79ec9448cb4a82a8c954d58a42cb8784ae36a72cd3d17645ae627f679c9fa1674b48d4f4d6361fc5aa5c8f29c9f11e4593e2ca7596870b713ed34d6364799721054a471b5384c9fc8f65ac68ec3 (by decide +kernel))
         (chk 8 5 3 3 7 18 0x0b52a457d434d64a4fd6eb314a2b61aa18ab4d53326b234ed671b2469da6a4cc49a4655aa4ac9765e2470d0fab358b2c12ca523465cf6624f455a676b294134bb43c6e4654c8d10a4c8ac8fe5d9b489a98a146a1c496f652a2a4bac48da6613ba79b5154cf2a4bafc2471b32c89428afb2d232de4a15fbdda48dcc5333d9f8162cbafccc5b9972313210ea7a9c6c2dd0665cec9daa2544b6ae33d2fd598d8bf4e88ca14995894b35598a12a44ce4a4cd32266a74eca99f9669d2661fa9da377b1767e8d09ea9e5e92c8c9f8a991adc9ba95a21334d274b316a5385f2255254d664e8ab2d4b6a6ea95fc6ccb0995992eb129a9f858a9e3699cbc5b8852d49d2c6362cb3197c8e1a14e50d534f676b70a9cfeda9b94f54d4f1b054c8e7a15245cf53258b2e4257d4d10697bf58ec3 (by decide +kernel))
        )
       )
      )
      (br 127
       (br 88
        (chk 7 4 3 3 5 16 0x0c7464c3233031769a9871b1574d5961424d92b358d95a284bb2b56e26b1b94a860bb654a4ad8c93550e5b2309b07d5191e94aa49f256365b92d31cbb56a948c863a7f1997a5c4c827df71b4fd3312350d514cc934a865a655261cb65615a999329513a61a52a92de4263c1c2490a3e84aa6cb710aa990828df623587074bc8ca5ea1b2d8e2363715 (by decide +kernel))
        (br 100
         (chk 8 4 4 2 5 15 0x009521d165388b7d87ecf5871512a978a198a4fcf4ad7d89927c7d699871b13627b234c52f6591561c3c4c4429fa4daacc30f2cb1963fa8c1ac53a8cc3a685260e52a8c52b0e5230cab2965aa925a94a56369189e93d5355261cc61f2b2762b516117434f5079993f14969a7e4fc1df641d2f618ab4ed538fa5622a9cab61ec70a30a528d87492d543052db6d71f4ce52a0a1e09929cda50e9254d3451916ad0da56afc29d5a5fa5450eba9196f0f47e6303 (by decide +kernel))
         (br 82
          (chk 8 3 3 2 6 16 0x022da6b720683ad4bb206c713e548fd23680a2ad120e3f4995493e6b6195a21f23246ab0a4c6d156893ed35b8c35a84d404a763cbc1861b55b1941d1f639764a54150e067916d29298a5a99d3552a08209332d3f4ab899d26368f9069f9a8a6b0cb522c5258626d771b47d41187358193b2569d9f7491334b6931547d0163a8c24697a865349d9894d4d53296c6c8da06a36189aa56a35058a6389f206c756bdc5b854899506a640546c31a6b73153a1492eda662d752946cfa0fa2edd4990aaa0ca7586369fa47350d32e93341968629a6795b45d984992dc1f663b4d5324c9f48e0e979076296f4156c847e897a863dab6822a60e242ad4e50f7d8a350ca9818b6aa2a313383a36ad26499bf44844cb4d23839fb4108dcb5467ecd57695 (by decide +kernel))
          (chk 9 4 3 3 5 19 0x061cc42dda24aa07234b440d6f1f15b1522a3dcbb52c314bb98c6e56456420f74d455a240c9f28c9797e22aa31c4fa2369fbf52d095a8c8332e9a4553f7e9f4ea0b248d03659ac4b4fa2ca8d1aa90793694d3f4fa4b4519ee7d3a840a2a83a8d1aa11fa9f91a408fd4fc818da7291a0e40d469d15281a7eb50cac1ca36353a9e8eb2161897d2c872d46690e408a95ad1f0be815a91b4dcbf61a830309140e9a2ad6a40d1a13f1b40d9ad109ec8d41237074e99a3a95b215bca43ee3213e40b149511e99916bb29cd18d8fb16350d8f0f46d96033a671b5da34817e81ee3690a741b5524a53a4589d29c9e9eea92fe36519fa81123359ee34444aa47b2ec4a55231a9e361434d4e45d8ca358613f4ea2c2363287a862ec9f53d3c2746d3f4ea1faa1a729d9485493e45a8d2f46b0c8193f410449a6a92ac810d640cbc98afe3646e3e90844c6d9ad15bcd411abb0a9a6cac2252a2a48b468953352b3d97f358d9313441238daee6aa9878262951ecbf8da5e4f997355064211a95a0654a0214e7928cbf20ca97e8bf1472b26291c0d3f94a5a15253bdc50a8c2865f1ee62bf9ac6c4c52308b25e5e7b97f3568880c8c46e6af725cbf54c3c2a4a34e93641d393e8cb4be8217f1b1062ab1b5597e5192e9d9ac85861a24fc8d3f2520fe6b4bcc306da9a5297a3494b35a253d3d52d559098720cbf10a4c4a797a425f99ad19ac6c283076990191c7c9a898c8da248d1b90c3c152539473129a9eaaaa1ca5358d89aa833148e3e4d4cd2753b46c20d964da37231973190c0d6e99 (by decide +kernel))
         )
        )
       )
       (chk 9 5 3 3 5 16 0x09324ac33dcfb4a52d0b74b44b64a5ad7c19a7d93a667ba7c4f926af838b1c1d39126494ff4315aa92bf2715ab78785b94329f4d5064b0f9f84a962ad15ab78aacc4aa5234e4a27c59a652530e5a136b315e93a5a2a09b59897aad533129b2513f54b0e1f2b0994946194e598cb809b453a3406d54cf47f4c91a950b792a56cd87cd4948ad3354d9296e29a5ba77314e54129a5b953254f869c969e494cd24b35276a3dfc94a4a9acfca6a4a6690f4f8d819d6e6190f3113fb2820683634fd6e54c94b2a7f3587931515294d426a9b28d9aaec963f030fe9782ad52a6cbc2b4a393a7e3609ec9d967f9f8752ac932a55e0c3a4cfd3127c2b4f6438cd5653e5367f1b47e060975584a9ec1e52e48aad4e166a724e660fe9326c9761b2e1e1ecad27c535625695efb276629a6a6ccc23687a695e4fad4549464ba5a6993ec38391b4bc9728caf0793f95e518af43e5e1476383d7ca68b32bd3f9e92f40e8b270b3ac95f2d4c8a923466a3f0328c0ce57a359651956b509329c9b28c9f81a5e14e38a348926e1ec310f4be361970f9f95e2465a995b95911b4beb26692b8927e43e5e206a321c8d4f4b16592b6121eb4a8a4f51a589474d0cd28c7f8d8a9334959fa5a57a666b0d (by decide +kernel))
      )
     )
    )
   )
  )

private lemma closed_1_3 : ClosedState 218 (rootR 1 3, rootB 1 3) :=
  (br 86
   (chk 9 4 3 2 5 17 0x028ca91273ec4aaaa54cee1a9313b8689dc36068d91b7da7c28e1a5485158a93c34a9658a58d827aabcfe8b0d69cbc2d4a78690d2a93e0f63ad15a69e88b02ba5e53a2c9fa2c346d2958aab0599564fc4459cf59a314b396c8c519961673334d032425491381ced2640c9ec453e9583894e9ba769f8d93314586b4d1b4ae5e14a5acc52b9190d047cce2695a1ad355c742d8a33248b81821ac51fd434592ac9265961478ec0d2526c9fa1e4747f64b2d26244a323462a3a49952a1b265e2bcbf598a8a5e9ec74136a563c94c591892c8c316668e9324a8c528c4d9171129493136499664cc8e4a24d4f034f824485999264688fa4295ccd8acb04aa9c999ea5b23099cc5116282768b9ca6688b152786a3b13062ccd2b24d961469ea233b49e2691c9556f90cb40c9320665a6c5289998a2622c52cc49f90864a2c994f606d34ac1176502fcc49751ad592a91469193614a4dce606958ab6596a54c663a1267f15652c659a0d33790e4fa06c9069a7cab44e5aa5089a9d2355be58aff (by decide +kernel))
   (br 98
    (br 127
     (chk 7 4 2 2 5 13 0x01364d53d5152d55c8d333e53b4ac2634d9aa0a24698cd498a54a95590512b255472d6489b0c39083ed35414ae5a9aa8d4b1b14d1ed86558d35153d8f8146c74fd573d2952d89c4410e82a54f95388f2052d20ca35488912f9088954ad489a9c44d4ef9558894c48ca630308589be586cb (by decide +kernel))
     (br 124
      (chk 8 5 3 2 5 14 0x00a343aa4a72bc21d46a513b25654a8e1a91822c9b9994b2548e2213a4588f50c941774588f4d87d51cee4aa929e069f13a1b4f643491c9422c8748e4a7154891a772552840d434ce43250fa4957f0713d2757f130bf89a670d5188993b266a1a2c9b92a6a49e1aa929622c30a72a65e2ea4c47d2053590a1a1d48b52d1309e972848392aa586cb2564e92b266cb15226695a76a96589d51c961a2248d2664a9529d89b92c363e2573320cc38786193d32e5f3353c49c0d36153e1a9eccd5252c94929593348d226671f8890d098a42854e48f9e912cb04ce4e8986853c7e7b110bf2a6d688a824e94b2589818d3f1ec6691b1328e7a92c4646ab (by decide +kernel))
      (chk 9 3 3 3 6 18 0x04d489a8c4f8acd6d2b96c1c5494a14e57c3453aa65e81853ccc3d93597bec224a551c6c86a0f034f854cf51f1164b9521cc832fc9544c352d25a4fc978695313295560ab9ec8503918712244087b9ec0c3291a3dc348ca873509aa151b2250e1334ed2f44cdecb4b8891c4839126321a90a5a42a1d16a926a1a48986a422242463b20d0a6954a6c10f2f86a4648c3fa1d5241c5f9ec8720f2f4591aa30fe4390a13f18d0246d352e40ca3918813da9c5a9529d9024592224aa943881485354347da764ee4683912a92349fa36a7428710614d4ba892447d2352351a7c22d134283b9752e918f613d549165d1b49f8f70d44d122a47b2250210a2e4fb4ec9b4b92f3d9130d48d1346aac4865e3f87d2353e22492c0cf6a561c440e651b2e5e4f9a681853a8e461462964a46d2f4fe0e2749126c3d91246922a386a2c3d9725194e29c9729ea52fe4a9fc0d2302f8de4ba94f6224a112ea71f492a952351b449da4624a8390752cec8394b1b1074dd2552c8d469f618970235729530d2ecb08b4692b1112ea311b1b11b2da9fcb61a116a332e568923e2428f28c9d1e64a24a40525a693b218d986a509f294c751c8d5705 (by decide +kernel))
     )
    )
    (br 134
     (br 124
      (chk 7 3 3 3 5 13 0x013acf13a4ac1c8e92a5b495a3c94ab1329989b0af4c9c55629d3b09b9accc4da564996699c952a13299ac51a09792926cf0b199a7a0bc711dc98cad32ab54b2c58832d2a4eac65e28d114bd3e12565a549d55b4c15293ac5261334ab2c267459395246c45561526993aab92c4c19c7d9994e558f649e261fc9b22d135194712554cee0ec3 (by decide +kernel))
      (br 130
       (chk 8 4 3 3 5 17 0x013d4bd474464eb52bd3526a4c9224594ec901f4ff376793646ac4b90b55194e27e4b91a935889d08f9a89ea6b1b49546b52e4958ca41ac59e25d370308da6e9789521e92cd656b526d9e21c9594623c8328d6acf5889293b072352649d7253b2c15b46c4acacf62572549c9c4ad1b4952a498959ec934ecd428e4ab1678929ed4b067a8e4a83cac5396a68c6d3e29e68c6d36b3093936970a35a926cf9589397e4d91a8909aa148912aa323d6a28e4a4db3e3647c24d9654d478d98d3f53c257915a93253c9c9b59aac40d1b41d6210a65c9d722254527d3d2233f52c92cdc444a381a5e4fa0f3b2d622e769e852d53b4a936d5666a9793f1b5a91d26c41c9928d3e52c9359c9c49c93a7a4dc6d3b658b59a5324492227d469fa5f354eb0c2772529d621468b1624e96725558a31129d41d86d3 (by decide +kernel))
       (chk 9 4 3 4 5 17 0x009b428b14668f334d49aa6e999319d8aa91e5f4cca89f41be569ed669ab50cbaa4a326d3a40cab28ea32cd6a05f275534726e661c4adccd379ac6c275529a88cccd35659272f1354cd3b390abab6a7aac5f936a32ce361625a97f3524e0626a51a5f6995c944d49b67966989124e440a733d1d44e66719102819169b6589f51893a72979947d1c48927298a7e53e5f354c9314fc4d53144d3269946bf0a324d02589669b9291926d5951c535525654d9b8cf27e761ee7a4d831da5592d2719a93598c6caaab69ea9a51a7653d3d26d4d4c6361949b1164da25332f1463d9024fcbf26d3217d63255ab0c4c830e622d31b448ab9ccd53a27699b3cab07d49cab95a7b4d1865995629a4cda559938264ab95a7b695666b1b19613d9fa623db2d860f644a2c9f1dd4695cbd6ac90972ce6a0f68392eb122c9929c499164baa41fc9fa3acc4c94e4fc972ce6a116972cd52ab4a8a9236939669f13b348a9474e249d12ab1522991d22d4551cbd6a4cc26d3510a9a9dd625cbed03136b312d83a5e55a4e192ab136b12e42ac9726c7d54916cb999465983d8e2b31273fa6ab128c2fd4f22d3b92a6a9eaa60626ca3034cb53db296297aa5271565797e58cd6369513e4653581893a7a9713bcc865478ef336588ecd51912a4cc9d060b9254895490693a322327147ccd561533b09554a3211c6c17d52588459a65e652367b5191d09f9989f93c0d3711d54a323da4e9ac6d66b567881214711528ca6a204850da7132a5c1a46321cfa428a238a6c42a7c409363b91683a8c54a6a13d514d4e293a644d4e23eb068d1464c9524da249287d204992248d28e4e40c8ec6cbf9a9278c93b2fd3622c7d4649b979ed8711 (by decide +kernel))
      )
     )
     (br 102
      (chk 8 4 4 2 5 17 0x01354444a50547542bf2e59e6494a14a5cbfd4e4642e4814793248d6252c952613f2944c9429ac8e4a7cac5370319efb0ff8da4a1fe3fc959ac6d3e8881c64a98a2280c8d134658e445f2ab09b4063a49c9b03da864b3514e9a936ab112689369f48e0a475056484dc7c7b038c0d9f252e5198891b4ad4327296a52496570544495a94256854fbe44a92e1fd334fb2424b238d892906cf48cf6b183acc0b58faad66818aac752d4d444c991ed8eab225fe22259a6689aadf2cb (by decide +kernel))
      (br 90
       (br 142
        (chk 9 4 2 3 5 19 0x02773187b0c9fbfccf4ac8fa5630d5228ebe4dc0c3f93367a5643d56b314f2fe764da4649c9b9ea262ea2aacf9ea9e227759d932479754ec71b6aa66256c29587312029186930c42a94c998932a990864aac54b3c5894aa1081aa55127d9e11556b9028d52cf2adfe64cc6561433d2ac144819676f2a4bf44cc5379ac6c49ca9678ff648658ab9eaa5055c8226370f26c549372b15554c0e634d0cf548c359a562a69b190cb808a948c54cc6422aec347c2ae7b2346e6a4d63228c5cc8c9b416572f05458655cf62633c30e6691aa422e6691937032a61966655cd6331114d5944d92ecb1c4996191148c991119993682a2693df5662fc14a91d7eba164b12954f2054b8ca4e2948754b0c1befa28ccb4febe91a3227a5d25d4193b3e0648d3b2de28d7e9ea32a7a62a0c0c91a630f09946ca328250d3d3d8193d87a4640d238cb3c1663d9369db0ce3119a8b4a833548d054be5725 (by decide +kernel))
        (chk 9 5 2 4 5 16 0x131146a50cb99a8a2953305d4094a51d160719292a384799a5e346760a5b6aa6570715f4d7022ceda9894b0f11b41d8621438906995990740d354ad460a94cc3d568cc8c22d969da462c6695049f1ed275994f4ec5887ba6a7aa0d0c2867b2c68b190db278193d14d575165196665d0d27908ab2952726c9929a2e555b2aa455e9a0a99fa667d4f5378c86d1c64f0329a5353baba82b287b264a69c6861c64f216184f8abafd0f53d3761d34a59ac441f6424696211f274d48d4f901529721743f8e23d9f4a8a6a8d6889f19e528f6a326d1f11b26aa348d9f2508b67c460633c4d50f6798c0f7436793641d2b2113548497678f646d2792a6e8fc0d960691f67a7b4ac46e0295a7c9394927a9293a52d0d274d63650440d0d35296065052528a494e27b294507265094a9094792c9c3d850d64a525637359592b49646cf5992b46c19ca395cf5232248d93646c0413d319369565a4652c942e91ab95591b4bccf14f8da7f2541c50d494dd274d63620e7b91acc9a852aee9dc6d239288dc853f4ec8d83a7c37ada5b4852966a143354ed414fd3d93c0d8705 (by decide +kernel))
       )
       (br 130
        (chk 9 4 4 3 6 19 0x08d850cba7d48c815992522d5e07127d471b68b3c222a7a2c9f29d2307d9ea6566c92228d9164ca021271b5972b040ace6b1b48d42ab0fa919238894e24a3d8f949966539fc2567d20d9eaf65832e4a7d41d1e1274309192c9cd34283a9f5234cac41a475938d333c9748ca3a46b35894624a69cacb348d5623d3eb91a659893045a049f8da8ca094f4751649d3526c9393e9ac6d1d48e4ab312707126d0249a467d4d566af67826492a833526e36bf07159b2cd35585194e7f202d364869c944289316681b3c2432759a06cb34d23929f4428161a3ace568da072750d2316691cd64aa113e995884dacc1c566a127c388b1838a11c49b81881a868dafd1626b031272666b1b23b235989d97e7141d3f250ada4f3b48d43909431973526d670161893acc6f116929253884a9f46f93b3c2147120e8dc9d66c30715191e9f5ca746186991e5992b27d46b126c1b53650a2251aac5187d2156655b3c444599369922c8527cda475371394fda72352d437c81049f4dcec43d371b908851f2a1a432750a6ac3929234943f9360da691f50acf2464188328e4e077459229386d4b90f46c773fa649f9374bea23fa86908a223691a0c772ea1496a8e4ac30f959abda224b2128d071921669928d86097a6d8e90a4e9955c8c6185998743909571b80893c948b34cab12181966276958ff4596721698ab938ab4a91b1fd2548da2a3166156b393916236959fcd324e699f5a28ea1572a5044b2d2346c58c1d42055b2d5ea19e9410cb95b3ca712aa527cab5c93d61a0240c46d3214d96a52a583b0da28d (by decide +kernel))
        (chk 8 5 2 2 5 14 0x0056d37a0cd450487a0689a1586a98d91b2a4a3978c71324d5871b50cc454a2619114a651b09f20a8d869594f26c8f28d2b6784cb0c8f11ecf09b61c3d1350c944d44cd529d916996184cb0c30d53218d91b1361dca726e6a51b0e4b0109aa247b61889a464d88b26e064dcab9a9034fb0d46958ab5991e20691cd52b23d9f190ee8fa4a4fd038c8a7186a0c852b8d854a2c08b8dbfd52ab34d1e4bd1b2ad2b08b4666691a762a5314ed1981842aa52790b0d46b9 (by decide +kernel))
       )
      )
     )
    )
   )
  )

private lemma closed_1_4 : ClosedState 218 (rootR 1 4, rootB 1 4) :=
  (br 125
   (br 138
    (chk 8 5 3 2 5 15 0x13348c16251d257e91937250ba27cab45d234a8f250923254fa276a912954b0c4ed2954a7c4fabc4a9124693f48d8e254894b94657aad962545490a06221c85b0912a96189dabd3307f2ea8d3e2253555cf424251a7d5e5d9574d26695a4610e9592a6722ca35597628d5e3ea3622c50a990a6a13f4d830ec258a8c8f16147b1d3f2beda7d176a0cb64a42a949998e2bcc7518f24fd7e4a89994691b1495b0abf928934fc62ccd23658a31e5339385358a0d493a1d64236860f246d34ab6d0e24ac95921463e8ff4a67e96891d851b4314727091cfcfe5da6d62059a6a4f432349b488534e3430e2c514e4a8f29b17f270cb22c8da689526c45a4c8d49eda5510d468de4d8e2915588ba46bb26c8d49cc911724a94d0cf2c528696a248994662b454aad (by decide +kernel))
    (br 146
     (chk 9 4 4 2 6 15 0x0bf27e49a6a99b3c49ca35f9a6c90bf488fa49e5a26d5e41da6b111e5188f1ed5e55847ac51328d862c59e34cc3264699029a936a35fa744e843a8c932755228c9d45d4e57865a0f3f25c9b28c17f4d4f60e51a84549469d6186d1163ea141f4839da523ab2c3e90a9e87d45a8c41d175794e951812bc931b60ea115e9989b9035fa4e999a5469d4f886a7a8532c9ca66a31532724e8ba7556c515e4a90e22e91a676126cb0db52f161349369d51a2688a944b62289a7e24c9d8b850cfe4b92d39922bf939361524e91e2ea7b3b49cafa4e15e938ba7a91e5491897a1c45c5c21f068ba4d5245e8615e9326e4f311074f53665946095116552becb3b49943071a6a4ca38bdb5920c55792e9314b548fe274c92be4e3ca8c459264e95218b219ba7e24d3f93827527271ec9ca6e9fb162f03111a3a5e25ec951e4f3318b234f8bf27e99cbcc526c9da729f8499cca38b86f23cbf4fcc72462727558c728d2324c21e2e91aec27d233c90748d8e5da5e9b0859f8f2558ab63a5f272bc0ff134bcda1034dd43459375d06f318f61fd0e4ddb4ab3cb154aad (by decide +kernel))
     (br 98
      (chk 9 4 2 2 5 18 0x05051b1114626f61206223ca9429ca32bc24d52c319aab27d961f4ab27d5a196c312a9f1525d95f238384a91a438f6a706d3eab48524697a8c49abc34d3f4cca37f9372bd334fca7958552b47b2bc95196a728e4622cd32bca397a7c654cd48c81484c94a9125193f059668614395f2f07b53cac894695aab06248523b08549f5234fcbb4acab44b0e233d0794a93a24c7b12622d46892755e28c9b1ec9d2554e56424d47455481264121e73595688d2548b4bc53cde2729ecfe5e8512f2267a38893ab6999c4899cab49c857d147949e5e9990aa313d2b52e57851cf50f4ce5ecb558d3272a5a8ea329c4ea8e4295a146938394f270f6c19a612ad304a9068a43e0cb5a75472f0a7698d193a573313f2555e4ec8d3e152851ec9d12b44a464ea8ccb61c34898ab65891a7c8d8395b290c36581093a235a3270af93b02a2a664e90f2f0432ee7e27b3f57b2e1a878514af86cbd214f42af3d95db443a7a90a561c4b0cbd1acd16166a962335 (by decide +kernel))
      (chk 8 5 2 2 5 16 0x01d48797aeccb10f3984455643aed2644666cf09b1fc9351838aa49cc9c9b55b244890e4ba221763f90c9695246abcd36592d196548fe912351e3e89749cd342932b108b92699578499fe8ba54af29d92222954b49590a87a421334ace30d88cd448d13578218e29aa548551c9c5787125e5792e99a56229b1130594d65ebb4aa228d558851647d2aa4ca6d271613acd562cd28415e588e242828eea9cafcb14ac1c4d96242cbe1a2c4a70a393e61c9c2fcb129e4f2f86a8e6a9d11151926215624c8850ab1e4931bd2f64a553610791a76a3d964e25511968999472b48c0aac921523baa349184de5ab126eca4ad1348c4c537654a92daad44596622464f4aca74faa425523b2c9e1aad097a8c57c1e6248428e731796a6a20f274849b56a22a5 (by decide +kernel))
     )
    )
   )
   (br 146
    (br 129
     (br 103
      (chk 6 3 3 1 5 12 0x01354787b4fc715ba7427a995987d4f552265465b82053551acc87324a91460e23ed2d3f45afcb74e907194912a4830da9e8de49a6a1767ebf32c132439749354aed2afd (by decide +kernel))
      (br 145
       (chk 7 3 3 3 5 12 0x00b74ca1cb128c53eba4a8a33253a2ee7e1a35d2753d5bc142dca3528a726252add3f53d3a274a31469f2de7ac50179f4991bc4c9fd3f0fe9fa7ca9af87927d3d629394fd1d22e4995f4767f4b4f56ead (by decide +kernel))
       (br 91
        (chk 8 4 3 2 5 19 0x09f8a2c5cba9e9469aa0a8e9364ca84438ee408813d9361369fb0c4d9227182a749983f91d3c8bb11d635f1164ca620b59fe868b2a49b24e3b4b0fe4c85d99633afc4e7e282991a24c85bcde8b1fea74b2ba9ea72a090a55d4b54ec64ed7e3e5053950c162bbafcfc498459269fdb5934b8b8d1938b1a7e4f91e3f92145d7c52d17179b88ba4c56e7e4866ea18a5cfc9fcdd1daf83c932489fc32922938b84c994911dca98e74b8f83fa871727219c9d3993f1f4fc93b5a2d7ead23e1973f3f94626d053c8554c50a106bb214a38b87f11352e6237a2c9b23c2ed1e4d9e490a26855687723c4f13f61a0a3b877519ec8fa2644cbf28e2e82a2c6188f9a6be82a6d3ac511e4147928d364184dce45d27d075082ec143d9134151622d471d688bb176990bb89a449fa86b112150d764f9e450a155a2053aa5 (by decide +kernel))
        (chk 9 4 2 3 6 18 0x0b784855a2cede7f4ce9e53d3383b2434ca91f53d1be9ec709d41d92a323c4dcfc568a1ab4a952aec3255abf058a3c2958a23e4337b787922c49d5ab15f88291e9b05f4d54abb11ebf9fa4c54824e6f59a5493568934e8ad27487538c51263aab4912549d51856b14c70853092a1bd0724d8e3d9a24e899254932448b56acc5698e4198a6893aa318a53dfa8e8909bd3f56aed4a1763d92253ab4951f49d052cec9d498f651c9c82b4ca958c5c9ba822fcb328ca9316963d85897e5b9f9a616d5148351a0ac511128d8a1d4a0a4d1156afd1604991635a3e42c5252a30a53e92ab1242275468894a2c49506f83a6c7b2228b116a36489928d8ead0a53e92a1e55a51acc4d53a4d9165086d25c31d1ea909d458c23a92aa3628972cca32a49b94254a2c7956afe769f2c645d4ea582dcfc6f13e8b549461f5411c489a524c93ea5acc8f107a98b2ce63a94a6abf29ca32964794627e935fc5c49d7e4ba6e9f9a63f5373799224eb329ce227a3abf4a3508a34da6b054e8b5aec4bafc8391e934d45393e47a971705dbaa8c8513e45a521a74d1773d9084b937075f898bf49da533d89822cbb7521546a9045936bec1d524ac9b538a6a524d9a47d4d47929d463da758a1363b9164b8f27b26e40a428ba3c459361050a2748b25cf64f89b90422e2681274b147812e112ede52126c794c9f417d379f882a26fd379374851e4152141d3ea11054c91ed12962d92e9ba8d4ac3 (by decide +kernel))
       )
      )
     )
     (br 137
      (br 147
       (chk 8 3 2 2 5 14 0x025cbf2cc28cd352859cad92126a307b59ac57f170bf3d95b69cbc4353a52869a74a53d98a1ed5ab714a86a7a14750656bf23c478f75f4e83fd7cbf2f6a0a8e294a92febea9d2c2f686a3ebf2b9fb0c5096e2fc4aeae5fc346d4a8bf0dea5abea4a832b2158a2849552861d852b4bd41314a50af47dfa51a5e52b4437a3e58afd3a0957e93b410a139ac24acbe7a54c29d3347ce651d7cbf1435053d39cbc8f4fc5f96e9fa22912955aab (by decide +kernel))
       (br 91
        (chk 8 2 2 2 4 15 0x01dd1641b44ab15659a845fa5e2ce869c4a14bda61656997f0d2867e23d5e2c30d99a74b68bb7e8fd8395e8e8871469f91657c75a24ea9441d7651917579072bca352899cf53a5fb1419cafa5e6f13c8f05724c9d215395594b3f4583fd4c8f27e930fe45e7e0e2672a48f2847927e4791717af8cc29d224986b1fc714cc8c2462e548ce19c794c95f4bca94591e6f3061ac8f115320666d1e54aab5d89111e54d231c532bb24d5ead (by decide +kernel))
        (chk 9 5 4 3 7 17 0x021a4353d59a5465946146fd11f2b0a3439273d548a95fb1465abc3d9674cc8751a7428628f0f1f23cbf27452e8e99a4c459533f9d8b4c7531978a325d2f2bd3f9183aa8d3f8bab46288f8fe871ec91568498f67d3f4835793a22eaf1eda614322e83cedfa91952c7344af91d68a0e45e56d3598990a121c832551f8b926578959748797bf51d0a7439164994922e9dce43792e991d4a14bdfa0ce7962ab576a5091a5f3d698bb444d324e1a41c8528c8f528d328d3a176872cc45d773f2755ab1065a05424c84591769c34264713791f24d7659996fd4a87b1d49c9269528c5091e8889343546bf22e9f9394cca986cac8506d28ca9cfedaa2cf58a8e8c0a7a34a62c5324389a2a3264c095e20546bf4e8339769592a97bf51d2749cb14d15289c8ea4e9231f4bd3f0bb31d699fa5f232665d9224bc8549a7e2d2711e56d1d592123391d47952bf44b90a12f1be6271285161c4854e86492d233c87947823c826d1e54ac556aac27e811746f509921432ad163fcfd521473fa0e47b4c699328389752c5392e45b4e5654a473f10717925dfa5b4867e47a842cca38eb454a14e1fb473fb4c539564c845a46ab295a22a6a3bf5239e947958a5152fd83cfc51e7f330faa30e25096251a3d3a1fcaf91f3d2bf2b08f95c5c47c1c55a0e5488f1fc1f48e56888a114b90ad2a99ecfd8a0e28b25c52da6409264b946a108b204b0a96a92c4ab9f9471bc8f6983fd2c0eb471f6968b55c8151a757ec3 (by decide +kernel))
       )
      )
      (chk 9 5 3 2 6 18 0x0649522a5fa950c627dfa4c9524fd2f49ab4578a9324a34fb1457893569fa15251a7d8a14b3b15f1728a52ca0a9aa5c9e0acf51d66191a382d9fe2e2b65ea533d772b18a161a9a9a2bf635bcd1a0a929d09728d52c52964e51e7e295165d89fa7415bafb1ca325e0a54a94bb0a5214a99fa7a5db1417ea356d3a628588fd4b279db0c6185ee7694851a7d5acb30c52a7a61aed2f7e8a593249898d2d76ad28c56a949d5b805354a5e7e45a7cb716ebb12e9094a51b0c9fcad8a2fac34bd3b93ccc45d52599172152f43497a2e5fa756215e4396217576a7cbd271fa5098a2849507f955d9454bcaf51c5d4a2648b4bc8f24ca311749c93d4c93cbd4d4c61a50a74a55b8af2cc51d26b112651d3d50851c99b0936bf1bd3a42962c3322a28a154d471f5862969cdb5454a62e3f65ea595851b0c5d9332f2c427f5328d2f7ea5252ade66d30b769986196b12bc69aed2a17651a949d09d57a5e3132da7b4c285221464dcb49d52ade0a2ec64aa44bcb1294792653d5da66b756869a949d2ecad4f45195d2b54a2ed6e4fd2c979a6a7ccc6196e52d158b23 (by decide +kernel))
     )
    )
    (br 134
     (br 137
      (chk 9 4 3 4 6 21 0x04bcf75f19705196870a32b4b39d8ad29ca3274b349ccc11a4893aaf2a4952fd46598952cd5b1712a5493a18b333449d388c542899a3e7123e4ee669518a95a74859c93d272988aec5d2f479463da24cd0894ac8129d8a48a141b48b204899ea7229327b28ea42a7497821656cd23ebb1ec8f8b93d2254e47d7e95235fa21428a47ccd1253b14a88bf5468a9594514647cf52b9988953a54a2ab2bc9528d88842a1e8fa349fa542ce7aafa5e4bd5333658989d466c939da5e9fcccd129c9cc5c98916658d14cccb9da468b8a495d9ec3d154fd174ce5e88822c8a7108abea24859cb142975d9890a8e8aa4aa2a489a28d0c72454e2fd2f8ba7e24d392448d68c9d5aab1451d59a568569d44cd1f4f59a957e91a0ee5fa46955493a42a645d99642845d0a4e52f51957276687b21448c43878d39995ecb4a865a34b319454527a2a5417f61a2aa53228d3a2549cc9c4be2a8d56ac4a2837aab6521445a8cab0ab97c140e3398290a99669050a38bb251a14e5d94665234995884ca2a652155225f1d5ac21d164896651d773315622ccb21e665d62e469a2852b268a93152bd5a2348f08f0ce8d1e5764288547d16ab03c956894986f46abc3c90a2ec43a2e8b46a9c4e49e975a24cd164bcaf4451a4bd0aa36295b25e9caac4fe5e23e731726443d8a9c90f97a7e8b09f91b2f28d8b334eadca28458fa95cfd529882671751e7293a8c4fd4728e6299a4e88aa58a2fc8f0f645a66b70c59e8548e2c59885d9cbf53ac3 (by decide +kernel))
      (chk 9 4 2 4 6 14 0x0324c7a6a64bf47e95a54d4d2a7174996653845bf4b5a3a9acbc8ea62b799aec9792f27ea6aa293b58cf15a59a667623a9322c1634d95a768ed7c49a768ecbc4bd2acf999315bb2c23489538716895229cd15695b112932b4a92553213f53adca94cc95265762bf3f4f551474afcc4b0a573505692a54aacb12dec33315216e554ce6a3ea65972309e9629d9984ee4f3d4acbf7e996c30a4c9c7110f1fe96b71053ea6d9a2cb4956881324932652a1518ba5533958a9132689533308d2b495161a2a66a24ad2324d2f54ac48b94531666b75d8246754f8b127c57c9b58c8cb3b596e990879d93e91a5e0b34c52aa92c59e27691a5e43a7d8a5bccd960b34ce97172462766612a4e9ed2b4cc858bac4055a4c5d27297054e952b76984ae8aa915251a561270f27c9721cd328e4699a7432e569989f25cbb28e46c512b48e0a42ac58707 (by decide +kernel))
     )
     (br 131
      (br 130
       (chk 8 4 3 2 5 17 0x02266195d5ba742fe563f4b750d174b52127b2310727618c30a528d8697bf461c9cb78991a2dcc2bf555091cb62e4ca35761fa5ba34c365a8434c9190a24d5f632ce7aa08878b32be46cb22c1333d91b4e9e2fd3f12d5997ed3021cce6152962bb8ba5412689579414a44e62e90a5291b4c3d9514e62ebb52887a969fa4f1348d6e2dd3e12b48d27aca845ba74389129da4e7d1234fcbe4a53989a9586c508989a9a27cb32954d2365693a3e1275bc4cc334e52132a51a72b4ecc347e5a624990add44954ccb646d1 (by decide +kernel))
       (chk 9 5 2 4 5 19 0x00b74ca66a699e44d33177234ae2e1765fa645d96657c5d334acc47d13693a469992b4cd3e53c95a97171173348c586627952b144c8a31173fa4eb314659ca54a4fb44132852664cd954d32442a8b2123512196458fa852655a28c8d264af0b39991a9f3252a32c9310f10f3365ab424e82af28c1bc9d9984cc6f4490e4693a94c4d16b72663d92a4ed2b2832325e91ccd969f14390899c844fc8eb618c9d20421d42518fb3944451a145dcba0ba8b28c9342aa62622c4c6264fc9724d474cc8b90a46a94a596c362cf461a5e3fd55187531865b6a33b08b518ff09920d0f3b5d95e3fd8e5989d06f21d422668b4fd5242b1423cde509664ca95862a33f0994e461ab33d9f95f5350422cbba5ac657a7e65d1ca38bb51d3f4cccd6f310a334d455b94a18e37d754117b63576b5ade632f8985feac952bc52cc457c95d4e6297c4e4e2074704fb1495aacec99cbc9d96e0a141adc5dd1e060f6bb2ce5633cb709f9d96f3365cc63e0bb2dd8b6d4bc5d869d149f275a25698a4accc112c55254a14ba49876f5b68aa6cae2e076ad194831f42970a1a71732eea95081a955b650a12952b4523e5b98640c989a6a501c547778bb0c52902b7b6b1453e3e5ba8a61cf652fd14a4d8cfa1856a94ff5b92f14b177e9331ed3b09546c5cd122efd24c14b498b87166ace564cca2b441518bd254a5b9a2bb919330ad3a9625b9332cd2acd6584ad25a6345872d (by decide +kernel))
      )
      (br 137
       (br 138
        (chk 8 3 3 2 5 17 0x13d2acb14747d294d118a4689e90aa1142505129594ec5105629665fa55560faa74cc8fa5465c99a4f4944a56c552882a551d1d4916882ccba8ea8422e7a51a569392721d42c524e276a2a8f2b5058aa561bf4549665784ce76fd1fa4693344a56c55585593f5494645b158658b2c508828eea1469166888e90ad13f54a145a0bf46d0859e9377ea84a51128d62adc43d96399764bd47b195917659adc59a94154a53c91248aae825253d3fd4324c9ecbcacd0414733a4a8210f24ebb3b3fe865865ea50afccc7b24caa9972f438873194b94adc9491d0bb3b947334f52b7e94362887d0c475131f1133f5b875282b08e289979434bc9346aad162876523451857d4663b5a82c90f248a3aab0cb468fe6396eb11121e48b0f225a2556a553843b14b31ec93146b13e8512ccab1234ecb2aaca3a1a95a2ad (by decide +kernel))
        (br 130
         (chk 8 4 2 2 5 14 0x007ea456e1176b64848add869d196618c35b8fd49d4a50cb74a44e53245cf51a13d7e96ec34ea845147d658fd50825ed39e91a579facb2ed4ea08a52fcb13262e95256554a32969fa8e61cad277e8891f4b7c5d2329cc34ac668fa5294195987559c8c350c50ce65214e9fa4eab2b2b7065aacb753ce4a0cbc7d16e4aca17eb0e7ac51292ce45a35325093d6287f22d4a27b414289151ca2a7ea3cad3727695a7e93986a396f3d475fa27a91a54cd3143799ab092250a7a6288b42adc28eba94a3a42a965ed1 (by decide +kernel))
         (br 142
          (chk 8 4 4 3 5 16 0x02b427e5596f175693206494f4399a2e14eabccd175bab499b2986850c33baca9588ba345ae2e22cbb2ae86b716e51cbc558b72ad32538a91576f51f0a99bf51228cff2ac8d11b2f2dc59516a8ccc0f645596a2508c72ee864fcb797c5c54d211148544a9c598fd5da655aa514a294bf508b1206b72aca896655a6425f4750d374fd6e3a8710bb388e68b5594316e9d9568952d74ac893324ff5593b4bd591926594e4987732cea51aac997e887548cb4bc25aec43d2f32a4c22d0aab5bccd5b55042a656e05dd0d2f5bccc19622d56b74ec8d99a155a61cf40b731ca146bf68a0b33f98655a5ea3234284893f8872355328cd655859d2c6f47d374595e2f37597adc1f4995995631d1a51ab54ad1 (by decide +kernel))
          (br 126
           (chk 9 4 3 3 7 19 0x055c9d2b1564c96eb0d540fa89aa8558ffb6d8d3f9596d93a66c517e9394e6194a99d145950aa2844adca72a4978899994eb2aad8a4a9873d292018512a530efb4962845caa508da4c922ad0519765694252c5cab1562bc9d32452a22ab8bcee3e2b6a8a7f3b45e56c502ee2f491174490ec5529a24ca56da042b4da2ff16329262992586d76f8ba762c74956ea72b28f271569b9922ecbf325a699cbe8a1ff49344c51173d9321a24ca2eaf4fd5727b285b9572f2bc43953050912abb9cbf2ac525e4bea646a55659e93b4bc4bd5a4cc95a5e44ab58a31499509331152aab02155aab264a10894ccaf55946699439597adcc3aace4037b45325092654a368a116978ca99284a90ad2a6be4c943554293a224a12744493a50a1d8a1534ed16518a23c89994345915120971bf2abcada6d13329cd28fa2d3a5099554b141951166653d555a22d524e9424ca14215326882263e4b2fc992cc29e7e3c9466995ecb1535052f43df48a9525ea0832dff1f4a90a8d1a2a0871284892a49da2eba2a49115ab5a6439aae9fd055916b9dab333aa899bfc39cbc4fd2753a29d55603ba65feaf8b73142acd669af75d99d04156894ac1d6baad255324fe83530f6459a63165621d7747132539a643cbb4584cb4c9318aab1323b8b6bbb994151656112a72648b132a0aeca356cbcba98f4dc62a1cbb2cc6555a99ae82d9675da088b314b399ced4a28e9da844390a9d86321c931b4ea0754992e5590e41cfc4f61e9fa2d52c50a9a8e874ad3b2ad8a9d17b4e4a9958652cd2b1dd5350a958731 (by decide +kernel))
           (chk 8 4 3 2 6 17 0x11726294c9d3b51cc53fc176922ec4590aab08d55a66632f12f294b3085baa729797f172ac5d8e299988d12fc9994adc4c512314912655658b2d112ca51e72978266225195e4799664a54b12151a3f9650de4792645a149913328932286855164246a2442b456e25e93cc5110cb21d215693f88a72a712f56a733308d275339c84093f9c8d34fd2142a9d33658c908bb29e4a12628902d98a355a655650d2a723c40b34ad0615e5412c9128d88aac2b54e9ca869984bd96a9a7e5798c5d9468708d29d339c95a42aac9d10e4e92f55a2e6227256a34a11167fa765250422493459473388adc1165dd7e6294840e7e45cc454dd59651c51a1cab19691a8f314a67248c310a3a673b21d465b9568988b0d8b3d (by decide +kernel))
          )
         )
        )
       )
       (br 152
        (chk 9 5 3 2 5 19 0x0938ff99a9e56a773d13353e8e9199e9db345b98a26a62ab22668e9f19532ea69a95315a8b2ed32ac822c9d6297f6b94adc54976598a4cd57e1668b1eccb2eca74a8a7274b368b3dfa51c99316731f1030bf8192b68d44855666a206a1aa89190a53946ab0a7a2ca342932cb0cb116c92dc93428cb3ac0d5a099aabf42650ab74d45bb2d9a252b74ec5698651bfc2dcd3908ad518a1c84a334cc32de07392661065996e892860661bf42a6bb2a5325696ea189934537699472f52c7414f0314e45899a1d76fd5285d936a929caf678545fb430a522dfb335591d4ad332b4c90cd2fdfaab09aa149d3449d8ba4ca5606cf59845a86871e54d3353f11d3f50a176a59429bbf5439a8cd5294d62c0d6e0a995d05432844aeab3333cb715a7f853d8c12a219bebf3350d2155929485435bb14155a7c847556c7499132253633791a4ccb350d359d89991b5f5bb35964d4930c5a0a5218b2b9a8ad8eb2e5e14ead264d11654c91a97992950a70a1aa2469e54e99b2d56055d0cf24ea9d035bb142656e68a5e32c852754362cd42a2b75285d94268a942953253ab6860cdbad6d3d0a553aee5e2b5971d9183aa843c94243a1490a8620c9d9e82bf4d4ee42918a92ecf5961529dcf495afc877eb147ea429ca95870f013e5bc0d5a69a145ba669d8569070330cb7a193969a56a58ea8a62a5f17 (by decide +kernel))
        (br 139
         (chk 7 4 3 2 4 13 0x014b8aa7296a468eaed432821755109f5697f4918a2d64a9465db16db397e8a58ec0c18a99a8c33926998675198614e44b354b0cea352aedfa14b52986fd96a3a2bea18a752a6614b394a54d59850952c5214a529d86fd1491174d4cd7614b49292a6bf5115994929cbf4458715879a72b (by decide +kernel))
         (br 129
          (chk 8 4 2 3 5 17 0x062c8453a424f8a7919860ff51e7a64c848d48d8a66b2c5097620a9d2154e4c9529a8bb2549cb154a64bf413e46b352a4d4bf1215492a5197e9f196518e21c4cb44b0ca562c449e99a4e94a68c7488a8e948336229f9e89d8852fca74f94f27d4b553463a91ab453c9b9ea8223ab14699a26a53b3d472a41ed664f97e2fe0a9493295285fa2545fa867217efd0419aa3a46b34a909946a6629d3aa15b91d0bb2ddfa9cd254a1765994efd08d14166a7b4382a725563ab71294e56ea568995252aaaa6fd0a3a7ca529694a7e5fadeaa32c65a167b1d568b748c14a4ebf54327ad15ba4612aa74fca4a7a869994b2109b8293a53a669489f14e4d94242a66b765cd49eab20a7ae9a3294cd6e91ce58b1f (by decide +kernel))
          (chk 9 4 2 3 6 18 0x004ce6aab2c576950fd5dab45353d5d827d4e9bcf6669ab145294b4cd5a0bbaaab5359e8fd294ad68c741a26313545d0c9329dfa1269526a49b3429afd9dc153211637bf424e87155699e589112b4995283355a7eaaca533e6613d3eac455bf4cd0a1bf556588a78a932ad27a4995e1a46690a46a9d56c50f2255fa445594d59a67ccd96414254a57e838aa6a76693a4548b2655a274ad295a2ab1334a93acf5986895a1614bf2b413458b3d0accf54e68c54334d19e93b35919050a782a84a902fcaafd508fa5382eb2d52c50a1488790db055393d29b39176da9d222a561c3c2b62a5b89acf4c54752d033a2d112652a4452d28d9a2854a27a4dc44254874594a96bf4a911545add5a12b2dc8d9ec458b330b78ac8d7614356856d2e7b1d08b1574348d5b1507d8ab159626a1fa710a6adb5a86ab13d7eb3c4555a5299a62adc9e9fa63d5fa1a661a29994afd286ad5999f2b13d1bd2a0e6a76289ad0c8d215fa18a66cd6668e89915a6698b3350e762b4c518a56a3b6b056a155645ad7335b8a0a3b430959ebf59ecb27e26acd9e93aa4868b36728889e853cf687151159ec755a287150959ab3450e7b05658ad4e5110ab66b2c7d62c8e1f1f (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
  )

private lemma closed_1_5 : ClosedState 218 (rootR 1 5, rootB 1 5) :=
  (br 127
   (chk 9 4 3 2 5 19 0x011a94c6ca39a8466eaa92365a214a30cb28e52a906d4f91a2365b1788846cd48da1e13a9ecd642cb25a2369f31c4ac5d1aa3252ad11b4f92f46854cfd2b13e950974fcbb219e8c71592e52e5dcfca996c455629ab91290415957244cb64289c448d89222e90ae4952528bdde224ad210fa34ae4c7a68a79352311b2ed3480a3263a349d9aa8c44d8e3bab54a2ad074a52321e1464346e232b09f9fa463d94683a36a6c8592c50a129ac32565218e5dd2c96ac2a5a76988a0cb52922d8ea34cc2e85ccfd33a6a832104cd3721a6a154a13390b149fad5925845d215212d53d5893128c950549351a4a8959ecd42551ac51354291e297414a5310c55483fb153e9897245cd54618a4c66aa323d2a89a949e891d362ec91528b854c64b92554ab18d9352c5294840ce96b1d5624236cf54d23592c56588d5544848b3e93e31b3553521b6aaaa511a52a6e51e5a9d8955367e14aa32fc45d1bb397f619a9334ec584a59fa8299a774d90b149a93e21c34d3f1f53f2108da7cd248cd48d25ac762cf6224449ea273f10ea6946a5131699164cd3126294d0d139fa46c910eb12862358a1b4954c54a1a7316489558c5c8883aa9a99d54a2cf531649262e4698d34f8f69da7f115054a27e9ba829ea76d3465632108622c851fd3e46aa40f6a0d0d1b534a0c854ad156c5412a5ca0268d051a1331718a50a5e4f533219aa3208d63b14b918a9504ad952f9fa9a56cf431d2f4f67ea6c6622444448f288c6441c88a558a20e51a42c78ccb48d8c590a2228d1b8ccd54a08d96a431b0fe38c4490c659e27b11485921552965a8ca4228511264a39ab1d62cd (by decide +kernel))
   (br 103
    (br 148
     (chk 7 4 3 2 5 16 0x09722c3894b4651a11b0732e9a888a6a971717e95a7a222bf38d0c276b5a2e95a05474ceda17e9ea068b190fa50e7a0fa50d539e97565b684f9768a98932a90b1b694ba6887e04999e8bf98cd45890e4ca964ab505faa4ab2bd3a9a9351769fa6b314444d50324d768d2752a4bd1910e4ca0e4da554afd (by decide +kernel))
     (chk 9 4 3 4 6 18 0x03f515061a065525e9092b1b5a93a2549d7e8fd23c12681a3e4aa1274af6688f3349b90f46c8b5c95e0b9b399c7b1c52a2559a4ebf51b3512d12a42a7e2ef0b352bda22747d928a693ac32fc958681fe6b212623e838d0e9a09547afd2b9ac9449c359a12ba1c950d0caa18bf1dd0d618c0a9b2581907355aa64214992a51550e4a96857c05254649aad65e3f4f20b199d76fd4a9250af4a94e4cbf4854648f66a949a8578b52bcff2511297cd48d6680e2ab5fc95fa16a46c04958a8559cc8f1354c9524aa7e46a4c8386b241b47f2a47d156cd92a5a15325234a58a8bb2b23fc6d250858da0e9791ea90c38d9064ccd61a11e66c950d8cac425e5fc35524bc5d5c881ac422d72649762c4fe578e3350538866617e8b2ac932bcd21656244aa45d9623d90a9b1359e92f1ec9f113355cbf5154a85852b38936136a0c867a0719a9369586aac869164847ea4c834aabc214754592ab913586972b11034895e1dc8f58c659a24ac304ca7619b63256567192842a54899ed0c909335161a214955c85fc94b9172956692527c993367b3504bcc3219627d928afaa28b07545a7d352c2b128b2f0b99ab0e1a2cb25435359e912a912f4b88f548834f9625388b9524fd164a1f59b195a85490a4fc54b0bf44a9522e66a4dc943351f1952c4413eb2c454d4d67a16554a6b81589074c65e2d4a72ec9b1364a9720ee9ea349d254b96588d93e41a4a515332be5eb527533352429e84caa65e2153e2a49f4a93711132132af4cebe2acaf9ab24153631fd3a2b29e91b514d52a27cab29c8d25d0a1794ad65324dac61a529010b522532429630d13645c8946c86a6d324687f2360e9509a91a995d927036684394a559371b25c25c90962a916246a556a4fb2e2b23 (by decide +kernel))
    )
    (br 88
     (chk 8 4 3 2 5 14 0x09941c811eca323ca68da4e8a323c7f4095228c9923d0786ad52d1025491a204a9102a126eb952c5423572136acc34a8951535192361a8a9f56b11111295258a829551154af8892729caf8b91766c94fa2369541c8d4e48aa4a9aa8c4a8af9f454a2e5591a4da54cd9fa9b1119a4688724d3d494b0cd48d32911494fa26a499ed2b238686393e5290a4a8938934aa962e26e472524a9ea46908a58bc549391a8ba2a4ac355ac9 (by decide +kernel))
     (br 100
      (br 145
       (chk 9 3 2 3 7 16 0x1214d51515a3c8a2ab6a24d53b0310d29ca9b28cb61a2b270c34db1c81846d2a7f4cd3612a81912cb102995394a29c930fe9b5487f07b27a869fd2a54a6c935692717d5621a66c4492a2a53a1aad63cfc46d3628ccb10220695519967b13a46e1a52b0d351074db1cfe55d3c90a024fe7a49c32d07909544deb22d64f1b12a8da744e8ac9329fd9e37358694a1471114fa68b3cfe7a529592955b1b8a85f294868a54e8a559d5aa30c79f8fa4ea373d92a7c95a4a3b8a32958e2b7114d5010f30d10d2b5469fc944fd8a4955b15092a02c52b546a54f888d8c8dc9d2522e93d6ca55584f58a9aa2a92a7ca949892c350703aa6535294f64191ac766abc26ca90aca8d8aa693f1b18a5a848d9cad1d4994ec9c2453b3315633d153f23693a7e4c93f3b9075493f4fabe1a12786a559a07b21c9b2b29509aa927e36a289d998ab5784e99a4aa667f0d9a93f4d49f4ce4b2f (by decide +kernel))
       (br 139
        (chk 9 3 3 2 6 17 0x046a24619065393e43a944a5524e512538a79132f21d4a9a8b6ca5394d47ea428951b14952d4cd1450c59fce5297eab419636979473366a5f95a49d2f445450b523efaa2d6c4dca751d5b568ab2969b91aa3256ad628875ad349f91b22d3fa392a0a34e92a91516b666cd5130d08724e5665e8da9ab55145192f334a3ada8f3586cc44a8439dc9f5a90a282bf6693513494a5e4392b5a9f41dc3bcad46c52549088a4fa8221d2a3f4d397ab54b2509ca7f294bd8a0c6a390ea5a629da5ea313e15a9dd2d465792a9318a46c9328d525a94a63b0c5195e97b4e4a146ad2745f93e9524a9c95a12b3951b148d95eb586c1c29d86578e244841ce28708b4493e1fc8b29d1aa362814b8da8d5954912fd2350a149229529aa8c0a9225faa393a9a9ac053114680c954a5648b09f869124ad311c48946a8d6a20e92d36420711e48951b157e14649aa4b50ab2fe1b1b4448513f254a898a24a524e216da071a6d661a4a91b4ee62515312949592a7c295464992a4393145a355b15 (by decide +kernel))
        (chk 9 4 3 2 5 21 0x00fab51263f865cf56353845d3d3b4bd3e55b142ac9f1fca731e1a9529a0b29f23cd324c853e956ad13555b348da6a9588d2773d2fccda3a4a0a1ab58e61c961e26a69855c4c4bc6d3a9224c91a934d4d386a2c669370315a95b1c4bc3eb153d206498ff25568ad429031fd6a9f09b50d355a9265f90f46d0d20d1355889c944dc355a959f9ec4990a116144574fabc9091386a56ab6289d957210819f67efd1a621ca34be6e514e253c355a09924d5b86aaca72b52a4f4559863ec356a89028c9f9e8931233d27e1ac52355221a9298f3b24a9f28c49c852f5684fd8a46a5e9f5787d25e57c35255a92f66c1ca29355152f44d216292aaa840cf222869d4da91a697d8642ad014f1aad30b142b53662a54aeaa53592a949e9334958e554a6a8ca6afc12a9334e76245573d18ac39584f9524acf66a27a8928cad15a9e8ad296db3b30e4315 (by decide +kernel))
       )
      )
      (chk 9 4 2 3 6 20 0x004fa8e5a40b14fd4c4518a307b47947252756a8a89d7e89d0be9f244ab29d8a11e8707b6296a98a2aa329e688688cab9ac8a74fe5e45546fd46cd44d5421ec8a8f68127c5d838a1d524fc1c41d2691a8c8d11b3562814e813dbf50748d314e807f43a8c8f929f417e815d64a9d2356b2924a23cbf1a2a39a8bf29c548fa539422fe4b3f14192a1b077e903204174c62fd2b48d0738d3443a4e5197e26280cbcbf28c80902899ac356a990a77e9254c9254f84fa2a8524a8f2652d9087eaa4ab0d335a9c8f27e5e25a9793f4bc81a0bf44e96a8f8983f5526893a409fc15b96d2c89214be19c5f8d84dcbe3bcb49d689032f0772358a1a6932049d21414e4a7e9fcfa1e57226a8ab150144a7c1fc812362a065fa4ea3d46a50856393e9784bcfd528a8428714adfa10d3f47d428e28744cbf34843cfd3d454fd43c65a7a7ea5cbaa906b1fa86a1c715488990e9140845d0a6b21d1a3da9c1533f43d2e0be87a051aab06b214aa5f91a2242ec852f2fe3614e44a15a60408dacb18cfcd32152e9f12d25f231fd15549121f52d4f84865e338fe21e3644aa44548915c7f8da7cba46a8d8a4c8c521e2e8e2a90a99f8874d4bf40c340d28b9f50d5490d448cb2247d40a8c514551f5028f0a381844cf51327f2f46c33a8e1a8aa34a289792fa297f3586a643b906448e2495378689ba4b0d4c91a9b1034ae7e8da2a9f5a8909f49f5344d4d307f5493e9aa8c8d1e573152429783e92244aa453d2f9aa7c8d51b1418e9aa7d7227e47cb62614f1997bf54b11 (by decide +kernel))
     )
    )
   )
  )

private lemma closed_1_6 : ClosedState 218 (rootR 1 6, rootB 1 6) :=
  (br 103
   (br 129
    (chk 9 3 4 3 6 18 0x06892a99095a5a9414ab916e5ccf4bf9a9931f43d190b999a3e648c397f4914a5848953d16294bb28cb34a97f019a85d96695334ba8bb4a99aa505cd2e9eb08a19c57f350a94d57e3e9356694a4eb264a8cc5c49eaa4695549da29ca6a0a942d554529653d9b3b17228d1b3580854a64751464c8895653b350ca3a9124c8b930e6a85132cd9889d2a4a32fccd8c83b83ea2c8f27d7e175465b926a92e44656e4184996e26a8f2de968b16e59c6d7e3454664a74cd928a5845a8e6b0110e5485da96598f35d2a4a74482dcca875ccc43e91ea794666c94369121174591254adcc3a5851d524e8f34b51c654b1d0409929d2642657e719285fa74cd8c88fa8c12254975665398628cfa5dc653152852c1d3149454cf4970791bc992960e1bc999eacc175524fafd2b290b930cbf93a6614a5cb3633110a4846d3b4927d165294eaaae66a6885c9775308b29d729f9ea5233459d66539029d04facd9a29c9f204c94e9767d03e84b490ca684ee5d1a53a538288d29d1f53eb93441bca72053a5d89d27d355ca545253950cb31355cb0e9ea0a964b05 (by decide +kernel))
    (chk 8 4 4 2 6 17 0x0254a51294452a2994a5ba2c4151a4a4194e6994447b4a9172554a10a5c9364494c950b92564b35017f632c7251c4e69582b4426a732ca9ad0e4b1726aad92b0d5585f92a9912542b243356d92a628cca51103ea8268a44a9ae45ca556d92c14a0a944294a26c9d264bf3464b1d59c6c9489d264b91f4818d92f80a3227699b44b34a6624c5014654a4d61ac314196a4a5298627aa7c96a61469568846d045ca94254c951972528c92656628ca5acc255665d97f4113b5991ec992a86254a52e4bb99c6c5fa0ac38b8a513d4ee3699c947104ea04a58da54494bb30e371794c1c4aa228e91b82a0e86b2c2ec8b50ca329c9930e369d899aed1b8f8cb30e7e294b91471f4662e474950a94a89a94398a549d475571b04c91b1b456628cb0da2ff (by decide +kernel))
   )
   (br 100
    (chk 9 5 4 4 5 20 0x081a571f4fd0f2268dcb51502367f33504a554e264b656166a0c4eaa8ac4422653a56ff6395244d1ba4cbc47d4aa2a2b2915d09f22ace8a2246d529132cc83ab297a262a71328ccd2eea9913a2df52f9c8d34bca32ae524a682a5045a2a5e46a169228cb32ad418ac5c4ccc789a060b395c0d15ae821d5938a66a0c4d531d061a8c977f92d17596cad1512f95a2711548a318644c3c27e2b1f056d531b4a539519a707272524444af11f3f55946890daa484544a951654c4e2e4ac8f912a6a0f17049a8cbfa68a94e6271112e5287187a9229c45c5e3e83ca606c50cb236c37fa2a25a56c4c164ad89c4428d2d12f116290a8acad5215aff15a88a0b1330d8e2268aab5054a5664166b3d0a78198e10a40a4566214312cd4a52d3b1524ee063153b204ad8da8c8da569d98ec334c1c454a14814893215d9ca4ca0a64a32560b66990e39d2d1b28e069f56acc4e6fa3ba5694929568fa0f28b27c5f50a478ea43a5e89ab434d1324cf2228c27da48c340c7720d13067619664fa527d54a94147418d9a661a1f158b81135992f69a284587d2648728d664b8f303aeab4811034ba7445cb721c218baa0a1566a92065e49f54a963a1228293e4ba166b2525e2945faa4c79f852a4e9ab0c9dacc890854d5122269a51e764ed36b716e61afe0627ca0c9413a66a2d125490731546538a952c0c5290e51a5e5f9332369dc960ec30459323b9271d27c894289f2254a9aacc44a0ed317e528ee44aac2a68a52c4e2f0109cafd8aaaa6a66a8a1575b18a1135bb5a9c62a8a2c3459fccc46932c328ab3898890a491e53a2c34d16899fc4ca31a69cc1c87c54b3022ab56646a5e61d1525043a9c9d6191259cd62f0d (by decide +kernel))
    (br 97
     (br 136
      (chk 7 4 2 2 5 14 0x0a325c8b2aca91b427254cf67f13087d35352a6565d22a9fa5a2a4ab58d3b4567a27b3f89a3417ea942c6425e7a5197e5482aaa292eab9f966852a6270d12e12e9f1b48b21427d722fc7134a444fc8b4baa435a065628c972fe1a2aca912f49d2d4ad529789b141f50a9910327631cb36166a96a7e9cc1572978638fa54cb440ef254b16261feb92a2ab859ccd399f91f1307daea7e2271727d0254cbe32a5 (by decide +kernel))
      (br 130
       (chk 9 6 2 3 6 20 0x02ea5f1329c4b8ffa0cac21c9da06b35b8d24892f254d44ae7e25d07519562723fd03519572b12f2541cd2b902b88659b897136820d2221688b325d154966a5243911bada2b3554456c3948c951d3a8d14d5394c94ea104ba7f2b7f8ba5ba0e9a88acac4bb4443d2e2fa9c9f41d721335b40d0f24ca70db3f45422e7f1305917d8e3693e44d2b46c6f68c1d428d1139f8adae4a18386d045a847d9fc9492a5627f2b495354bae6060e38552491049e973d4ad074991b4acdeb9032cad7217238d24508b238cd64a049ee30f958a4a56a9c3d3f89ae67a12b87a3749839743ea65660711e4851f5664bc94ff12595a37074fa748985c9a53a559421547509fa968de2542a08479b4d251a447d68824e562fe37074f92702ea849f29cb79fc949f8489433da6cac29ca19fca606c515b958bb46c63967139696b8a92b40e521a4b326440cd2c8af21a6c26d52463c5d1dd16106478ba394a6920be459064bcfd0749ca72730f4bcad90344d074bea29927c8790327d672936a864a4aca10be479b5491dc8304d89bae9b47792a53031258192583a7d8a22e87a2b2b4744bd16518b33c93f2522645d0f9581f58e1f5671313f1b9683baaeb594422c9d0749f109e485928c50162b495c88d8b32149d8793ea4ae48794f2568da870f50c966aa5 (by decide +kernel))
       (chk 9 4 3 3 7 19 0x010754c5c46d3a42a729e8fa0d142a5b5543e9a12b42907968751542fc83839132fd668592b444e9670114543e1a2154280d362e990a9629312561f54929e3298cbc52656819021572b8da2aa3a695b4bc99abe4bc9369ae4830a343d2f5ccac9ca82a48a2a7e4e966a8cb573130c79792f879499cc041f50f97a8450e569392b518bb52d2b29e5f190fa50c81d2d0f2ac835490722651d2503258ba942626b9797e09f4c9a25ccc6362854a8a9034555b0a1456925ccaca5a369992b9797f0d4948797eb31724ae5ea58bcd44ae322623ea2a5f1ed424653a1532b17e51c0c3ca058a1f431ca98c8c598cbc31507a4a8ca5a56a15287f863a2aa3274a583d24a7a0e4094626b1b40d2f2ee97c1ca34e895d2c7d2854b250a16293a9f88d839660f64727c4ae1f2f23ca595695a8c8352c662f290e23e8408832b2a5514d4204993692e4d4a18f28144d664fd53251254095319043a666a54cc5425c87fa1f3140444ca98fe5193f81a1ed10faa9a5c948509292c378514d8b238a5d52368ada7e4c91e38a26970a1929064d91f311eda27511328e568c9a2344874ac81a662822ba2e37acca76893f2ac6f95c4c89cbca392a0281040d2ebf4bca39282a6b653a1e51b44a1989724c60243d67354e85167f1325e8994613a9fc4ca34bc653509ac0d2f010a7284a31c4b91425cc0c2849b3450f0f9acc42850f18f134ae6315468a315da8a56a0a5e51c59859d74812a6d24ecad418984ecac5cc0c9b51c944acbdaa4c789a6a87a060934be1e2ce275d4d54331165c287da69714a432986ba12f131e48f28c276264f91e519667d4082ca674fcca428fb130813e936a3548792cd4d21543192669da624f88123d3526d465cd2f31c97c64b389c054b1d (by decide +kernel))
      )
     )
     (br 127
      (br 82
       (chk 9 5 3 3 6 19 0x0a5c5c5ca92948b927e9e4c851a2b4b053e931582cee2e99882ae52f26c9f2866ad32931b14f4ce6a9ca3b030ba8959bd04334f643d172a76b08b1b4a95a9783ea2e9551d25761334a95a3d94ebb29aa2a930329a9b89740d1b22eab1e52aa3628a329c054d175d829ed2f49a368e946bb11f9aa3b034cd732b02dd5ad3096a374b4ed338b845cb656a8c5052a9325e56bba48d32ec22e8daee82954a58a21c1e62e8aa8d2f117969498da569cc1573070a6ae69e4a4932ac63a525b9024fa1c1728b4a4c722902a38b8b753c8b2e49d93b8b916a32ec22d5a5d91241b360623aa6d3c14244a2d9a45d46bb95895a8d2f2068b8d89490e4dc8b27c8966c0c13f2981c6d4f190a32e541819760b923a94d754121da68b40c9925ea7638bb40ca32655240cc729ca1081a8c87ba94eb946e6a34d3340c9f1a681a568dd044ad765ca37354acc42ee322ca4fe23195c94225ab9a48446babb526820aece6ee0db398e91b4756e4e5771931426575c1cc549263418185d946b906112672ad224888a594695c663a5dd3f96c5ca1a7e4455a40d0a44a9c53cc48b92f53d24558fe5392e439494b55a08b44d24a798d04226baa0a658e06f5d98f19232c5408c72a651a3e1573928c8ad058f492f61846f44a0ec525623e479472d8b96188a2ab903d90e435d89921c4caad8f314a843a2d3b08bd048ac518aab11d504a0cc44ad24cebb23aa4a7e58d3f4b682c711628a8b8ea82b72655313 (by decide +kernel))
       (chk 9 5 2 4 7 17 0x013ecd079224eaad2729b93f89a3e98a9c4c63a88ccc46d5a11a94ab6634111508d9688d9cc151d5c9136296123f2928294a351d5689fc749fc0d134ee331720627e2a11ab9286633517220ebb5684a55b450b92b63665a27151028910303458569966b10e8ac4ca353aa44c51789a3627f1347d3146d158e823576a127e0a34d150d346cc66a40d054db440bf4151d45947034ea2e4742ab4d42a3e8ecc411d4690a89a289ea260b132624386546a5e117a2a35768fc1da20dabb26ca322651a2e855093f1312263a889d44a60e819124dd155a9923a62a6a65a360246364ea26b73501ee92952e60b154e51d688555125249f3462b359985b9462933b4744a94650cd5a7158b90f45c62c448791d5d9169313d8dccc284c52fe3687a2217f1ba19462e4a95145c9526598e850e651a7468a66c544d3499a52a09973f18e5192a96a5e56515551264b9769f93225c97cfcada7e4fe574168862a5d8e8bc1446cde4683165f3f6389f972898b89fcf4c554c44173658ba829998b2d13f414ad11a75275a2aac744ec68cbc852353f82a668ec562618ea72a44291aa1a7644d299fc5c3ab46322571b18e4e952089a2c4d1b6889e868a56f24e90a9fc4c2565654c6d334118e12b2b539523a90f4c92b99ca463846ab62a548a942c74659a625e4a97687a3a43a349d68850d7f1b2ecd3a0cd662ab (by decide +kernel))
      )
      (chk 9 5 4 2 6 21 0x04f4bf46422ca7265358dacd1724e4fcb3294a6a773d13ea3236bf8cc0cbc95f4ee062c74518b418b93210a5148946ae45592622d1aad156438daa90ad2260655a648191f55b167e03c8c6c2ad23cb93145ca3289069a24858ca045155d8c95f23c8962c0c58572a0aa54a214ad07b26644cb541b08aecfe32a559c4c598b31692e5672513b92a824b5416884894a09dbc9ed7253c9f92a8c2765a9d93eb38b8d145c999fc1e3614a9792613a7b59ae446b45a631420ed32bd72296a362a7e8b25aa09418e81fd3b46cb48795f2f49e0e244a32162a2367ed1048a3ecd2054627e8ba3ab92053a19d1d27542275324fd174754152ace261413d9972747416644ae4999aa529ec7c4f9325087b4d93a5053b4fc991264090a4ca76a107b347124f89d28ae567252923163e92936a5818d108e976a6475412649d2546693a4a973535994b2514da989534450cc7a6a2e760e75b4fca550e360689425d48b34950f6b9274274a73d912a559caccb0bf24cde14a659bd4b2ed3b51c932fd3f928224dec532cbba08bb5393216762aed270ee448206936f4965e47a4e57a94294895c8699dcaf4a98a1123d9728b5fcfe2e4fc8125c992148d0812359a8ea2aa10ce349321165198469266720b64399c995093962a958e23ebb2e45ca348f8dec519a468cd234f611a628bc21ece6db2899204b7235133f13228e719f92a50493d6c8fa4f473989944a5c1a5122777750444cbd2b156891d21e93a3e91093688e28114240a14990572e9265c912a0902951328ba8244a3a9d27e3b912a559c4d5705 (by decide +kernel))
     )
    )
   )
  )

private lemma closed_1_7 : ClosedState 218 (rootR 1 7, rootB 1 7) :=
  (br 86
   (br 88
    (chk 7 3 2 2 5 12 0x022f1926c8bb4c4551a23b1725d1522aab22acb8c821cb3155189724246933132151910a1ad1a3da423ec55a6c715f286a548523a28da24642cf404fcfe8b5d3d8da4b94b198ec0c469214cd17699365da3695 (by decide +kernel))
    (br 82
     (chk 9 4 3 2 5 17 0x10711aa32864388d2ecab50cc9898c951a371d0bb8ca8699a3651b345246f26c4452faec7d3169a2625ed346cb717669c4c4cd772b8e8265571341d3766a3321083b16663148ac648ca5a46aae46445190a1a234162a3a46aae261123cb151d23455a2d461f447cda5262651897a268b1fca125c7d90c540eab99794622cc989897cc6431d6984ae3b211212ed238ad243ca9d36c72868882635d51927431214b898ce5434591e49b4c0874b2148d459764e63eb711b9885ba572153a6c9ca7e94a9a1168934eba2875d4fd3936c663a62c0c2468ad258a16e4dc760611126e2a8ec84456929ba8c4dd218e9e5a69f04851b2356e4b8df1d4591512e95cfc5062a8ec4c242b745c6c30a3556185371215cd34850fa4b90a49d049f04b9166b5ca6e18e99908972648b46cab89c75a646c5396f1d4db441468d2668b91a4992134493978752347b24e868db4c9b14e4daee2a95 (by decide +kernel))
     (chk 9 4 3 3 6 18 0x01195d9964f897b451727da681881d551702e5174326e0657d2145d035d997311a681a2f1f05f9eda6197298185dca6261a23991c663a093aaa328b27c9b40e22750d622a8ec4c935d9a64748ea2cd324e2e4a434cf64da371d68829d1f1e421663130d143cf4f624d131d81a343452145e264b5158c94d9589522e7127ccb988d111e44d1f45adc65a6c89a2e90b4c2e2b928b1368869d0e2f198e8c52d490a2e48c540b969c85178aa3a31d178984dc76568c9d48fa56aa93695888273134ad1b3dc751528c23e89c551d45cc29695d147154588a90b131e54ec711b47479518e64b91623e3cb1da69f043d051145e2a9513f23227f231ce26959d41c62691ad51b8eb451aab07d6987d32c8789a4613e4f4754bd0725f318aa3ad3263232628f99a34e7a45823e9aa934e3b1b13347d5669a2a4a98a25ca332d53139084ed3ec53354513f65a668d95612ea3a1c765650c5251683835a2e628eb4c4bd2e8e890c551d5194e4388eb4d571363846d4628da69f146cd022d1a8d92aa32dc9f6988dcc557150ab8d8a1c55a71d8b88b0a1ad6ba9084daa4a345c32d6e519376d22e28c6d25c9b5756b4334e631d31606c91212a4899765bb4434cca4d869a86755587132d1327c34e628fc0d6e0bb2acd398adda355226909964d850e628fa46b7818b74f898aec4c56ecb26d522257eb58e888aac40d173467e919234863e83add9a99 (by decide +kernel))
    )
   )
   (br 138
    (chk 9 4 3 3 5 19 0x023ea522655b15314f452c642eec60a599c05199691611d5ca9498b0d334f5a735091a7669d34fa4c63b210a79534d47e2e68a3228c9f4649f852a2c9b80ccd864c49fc753d31454a948d18a52a334d5d8215725093e9892d8c843a2cb0913172845d63ad1a192f2e49f28d21a6a95a61172f1614f48b4665ea0ad42856a0aea7f43bac754a42b452189adc4a56e4a896a8d4a16f6158814b4bd2124ae4f62e48d5b897a8222e9b4b26d4625f4d2350aa50c554b24215434a8b92554ab16982827d9085d6388d42a9454946c92c45b92990ad4d189852b449b26294b1d1708b9088b2362e31c9b214ad9764d96f212c54a3445dc5d8b3314a14694a958e4a5a2909215ac4d870716e52a7a08f2149b4392ab5558b713d5856aa0aaca7899a623a64a8313535865885867ab5294c08c52e54a9f02ea7f9527d4361c642348ea94c51569fa08a32fd873109f51827d1b4198a566a1865d96e51a94051926c2a596ae412b6196a52c5062aaca530cbb2a49da8e9a4a8c92fe668ec0427d8a0c5baab2a95253513546d8546159a0d846496752cb52a5fcc62e5b53516f052ac4d9564fad49ea542324658669cbe9a4aa26a527a4f9369894d4c51352a6b1d68c6c8d9a6458a711a235465852a4656223c8e9571308d64a6a94a542ad199eac54d9fad5522a4a74147d19245ad4b11922d67a3ea564212d538954d5630522d8ecb0a92c67e8b8a50bb21ca35498e4d92a4f96ec513f324b762cf666658cb5553d9d82e4c599aed4305866aa0aaaa55c8ab2951762b4e3e1336296a9f2963711 (by decide +kernel))
    (br 98
     (br 136
      (chk 8 3 2 2 5 15 0x014b6d2366698e9fd0428230eb6839f6db210a0d8d1b27e55d1cc795d343394a99ac281a3345052a8eda2959a2a30f0a32fe9a66c6d339590311ac30a5c3c6cd38c852927032ad1b4be7f3516a1ec812154e518a8cad3e214a312b46cba36a7f4d4a5521eca32574d09f4495281908506c690cac19c891ee574d063a9d3327cc395a4218e90a16262266d2cac354cfd5604b9f55244d1b4ac841f6662263632c9f13ea92ae7f2b648cb4fc9fa7689a67035bcf41971b4fc9795a0e0e241d9651b246993350d1b44ca3a432b51a94ab5484ac8bc1c959127b5da94cb0a795aac95c6d2a0871ee2e53a958f2d (by decide +kernel))
      (chk 9 5 2 4 6 19 0x00c74863e27e570509ab0d4a95a53190bb52993330a563c4c2349b36846a848926c9d689312253e29b3d40a5a256a1a273f25690cf48ccd416b3546cc45d85b5aa252d2a55613d5aaac9b14e3ea5aa964890a0a89a5ac320a969529b29cab5290522e8ca3e95a3423662952a44c5231fd2b4f952c312246853a7b314a817e632d54b244d5292e81dc76c320d3e24295cd45865a80a57171f52a091619123ecb552a551c6c1f46d6388bc8446ec2a693f2d518a344d5212a2350317133909054b52a54a8d762951b27e9f12e9f816936a554cb428d3f3d6189b30c9f12a25642a303f9124391aa330e5b1764c1c40894a556a1b49f07b469054651336b1c7353840ca4979473511b2d26a83c842364f47727ca3a6cae0683c158620e4f853cb6369fcac152495348996a7a0faa9698a951c849e9122574d54c3c94c0d92cb11b41d7661a321235d8fe8983db0e368d082d34828ba8d5da84177230bb41c6c9e8e31312335a663ba3e734687b2354244aac29a3546a6c3f9564da95a209d9aa8a91a7a94c7d3f13dba93f45e6b19048a74a728e534d25264cc426a94c6d452e9211864d94f19a6a96060832344f6427f619371b11f4c4bf9aa7a82c0c40d3b1ed3a47c8fa673516a2366a90cf636a34f8309071726620e36c326ccb96adc2ac43d5646586cb46ccd15618655c6d17274d18ca366a21e83aa53327d4146d9285 (by decide +kernel))
     )
     (br 102
      (chk 9 4 2 3 7 16 0x050cf49511b13047b463aa492a96895c5c5ab4496a551a2942e496a559e52cad239a935296331b0256872b11746c4d728cc4480a32116830839ac653347c736889cd0d338b88b2aa9ea0a6d041a2da2a51ce260998d926d191adc52a220c75891e38c1c4753d68a6458d7d11468d148c33cb1296362e6232b9a811e8b88a3a91aac88a94b18c822501529324151d5348d4662e8b08d24506082c4e7e1b45b91a9a8d2454e49882c4d074f5354cb456ebb0ab9ca42948526469bce5215151d80933090ade32a52ac50d1d808b75c9499a883c053d44d35296422d6331b4584b632b1132ab22ca5638132b7448b74ad07464b55cc6c7d4f8968ab20e8dca67a80a228d16f106ab99d767f1238da222ed4b354aa8c4151d469410a55a9625d97f2b9a858cd63208b99c749fca53505d94a6a4d6771914a4f5298fa7e4d63291c6c2354e4f8714e82968345aa2892ed4b4d5b8539464fae42c67e28d9f1928aa588c0c4c90e418264fe5390e6d8187f4f86d31c9f105234fa9aae5199182651ac74660e20283a7c0da9ac0c9f8ca02a704f69a91a53038ca02b526a995b81b54248c7b8cb1d564444d61e899ed2acb (by decide +kernel))
      (br 90
       (chk 9 4 3 4 7 20 0x022e81a728b4febaa6d0c2551b3548411a8b15695a188da366a90db4b1a7e8888d9468d41d234fe8646ca352e6a4bd3611b45ac64ed042376146c7c1651ab12642866a89b0c5892a8fa6c22e3e9fa46b7818c3254b94fcf428cb727cc313b1b9ca8a12a4fa7e9b90828d2a4f9872332e6a9ec0415652d0c9b9590a23442cf54d5ba0ed11768d880adc5b8619325fe1e6b1b989115b65613255a24a58981950aa0a9a257112167a890ab8d89eaad1e23c8d658ab12bb6a9546b911f5b8ea4399ea126622e4232c55916a592f2f9f82e90e4f4891c5564c9373f8dc041963a90e55c4e7e296b6b2c23c44ab95c655217f2b294b72871311b2dd3550c874089cc148725d626791b50d322a49ba691b222c347d3f0a95b91b1344cf446e6aa195226a512274326a22c835b8b74dafc42a9aa944cc42fc2ed0e5fcc4548f6c38da224d54626a1476d54c6c3fc454ab908b224a92845768654d2d235b94a444b78988d1f489ce54d139206863ea749748d4608b5bd2cbb26d2b5f82d90e4293b9758c660608b204b18ca6303263332ec2acbb448b694f4b2ec9fc4e3280add2b152176a798655c841066553d5250e6aa319e619465dafe620a321d53314ccc3afe031b8b828d564dc8c8c8a15bc0c61a7f2b1038cc442347f5c84ca52c3152468feb9988b6cc44dc853d4fe031b4f850d564f974bf0a0aaa9ec063641498a9b3311a50937235d8bf11a9ccc51f8193f224712365488350aec44a729ea4222636ab89adda31d (by decide +kernel))
       (br 130
        (chk 9 4 4 3 6 20 0x0067d3d622271b1dc8b6191f5b91f4e5074b62e4f823a6d9e9569ab2ca341d8ea11264292e20f494d48529c9745883ac48b29d8e2267b47d562dd0722c974fae44740f683a36b721516b98bc0420d374da865ba6a1358db0cc72ec96ade924d4b70fa22690cb52f08bc1d113ec7da64296e4863a47e6a44443a3e358f2b72150346a2c8f8d351845e92216b648e3ed383b1cb691a47d6e9f5c85b94f1b14d5da3a5351f4851d4d517170468db1b61a7c26d07136a391b1e02a51176784d41c7d55586589035b91f4d52b11f69a36818d39091f4ad1d1c521aaa2d722acc346c3256e08969add72535075f9374d5871780850d168916e9f96295a47392654d9e80fb23519551f5a64e53b486369ea7f0107d8bc1c4f5732b4fa7427d2f26e5a80a7a44c8d28ccb4458e202cf11a405321074051a7d26c9951a22a55d91b40ca134d7e22ed308bce576488e64d9f444d4e3ec443e94183a4653b2c3e9960fabb25d1a8f09eb2cfa0fb3d69a1444c6386d4b596a1a372311a958fe4dc1e7a995884d9a6bf32c8ba7a1091e42ac4a74e8a3046cc72b32eee9fa469e93b3508fc8c18f399693a9ec1c975888f12db0a727d52b4c22e699f5763c93e5592e0bb52a22819967b45a3572951232246d9e91348c89a56bb50c34c8b4fe2680b0d1a34d135286997e6790b3d2e49f2564f93547c5d8fe53b0d322e50a8d12f29b2b44d86a58d91d4a51f48c89889a657649913699172f13242a2694a3e9ac6c8d90a4cd342250305d46c4eba2968fa6e8b8e90a46e9aa55b850a344191b48d7248467c6c974ad86a527e0ed1 (by decide +kernel))
        (chk 9 5 3 3 6 16 0x025647d6f034bc9f256c7103ba8b126a54c6e569089098f1327c44521534ff2baaae45490a0ef21a68a945c214d3214d63601d90d3c519c88da874f9785d951a6c6e5623e52c7981add2f31c2ee3622c5d27d6e63a5f2108da2cbb4bc53b1d33350a0c6d65a6aa5124d49a9354bcd345c84c750cc4619a6256c397861c0cc78997629630e46b90abaec4c176459cc0ca1a5e9bcac257035c89d247372734761cd452d86418d34d5722e5565dc5d4608b206971723ca127c0b9699ee961734b459865d93614d21d2d4f031033a89f53c8c81a5255a2f135bc64909339a827e814d5214db1c639464589b5daa53230c9f17622e5e8bccd135b85d8ee67a64262a322d6529e458448fd876d5488b5bc849994f10ab790a97178dc04117334c52b4dc9761a264dd136988343c297134dd1f699fc1ac8f20da68f91f486268b044da74b47cf621c8920c994854d45c0c9b5b89ca6a5d0b716f4d54eda9a8549575b6987f22e0295c842a7215bc4e36d1 (by decide +kernel))
       )
      )
     )
    )
   )
  )

private lemma closed_1_8 : ClosedState 218 (rootR 1 8, rootB 1 8) :=
  (br 142
   (chk 8 4 3 4 6 17 0x061b44b334d174cc9e84c94a45b451782cfc4fd5747d6a31e0a61b2c5593f4ce1a2dcc36893315e5dcfe2e232a563cbc2668e9794a22451932d12942833b9facd6e0b32a6773f0b75a94b21283530225470d2ad6ea8cbcbf6496b1668a94b4754ca893252cbd871b0a32cc9f27e9b5a84c86551aa445d46b53349d92843ad5960f61dc9b2254d86a743d92122ca344936b55b8215124953586a757e042a9d731b28d2528428d066592ea58a32829ea64c99288d1169909ea9687a19167e2248d4f49923d6d52d3f27e48e8e9dadd430859e97eac8df278dad4484d14193b3469a23c51516a32eccd9294b1bc548895ba8693accbb28693a8e36a567893c9493cd447819e4ba2f333b1464796e4ec5d2349e4a2349917eb726c4f5415fa47278dad41a33b4c54f2469b49e361a29a93ac89023ca8ca792a958703 (by decide +kernel))
   (br 130
    (chk 9 5 2 3 5 17 0x0090d351545893a429d59adc68a7a619762acc316a52a6c3a9874f2ee4a24a9dc353d4bc5259a44a7a4c91ad122e6887928499ac94abb30c6694e529a292a7a0934da7586b35bc8c18a91136b511a99284a55b93d4bd494853b10d3453662d4c4fd394ed2f5b98b2324a909362dc8d689239ed0d5608926d4a469213dd34cf09ec8d1a52b4586565232ac3da94c91791dd369ea829930c4e53b668b94ea7a0912962e9db34b8a74994f68227a9d61add671b09d5b9866785a83dad48d264ef2322c91cecc38684c99a7b2744eadc4ca863f83ca729ac8d1b494a1c9d3ac3505662658ecb04fade429d8a1ce53b05fb34a5274f64fadc5269a8d8b893a7d1709b5367226e5a9ea4ecf1229f896d049945c9f52a7a14317265214eadd6622e8d26ca513290a2eb75d85b93b4f92a33d1b1709f2356ed124a6796e3464eb32b2a184cb456ebb4f45653693b1e4646d2722d4313e04cadcb991cb51a13e48d2516a8d0f0cf8da2c49a5d4ad113643e7645a36b306293a46c8cbf8dc5c4bc9f4db1d863244eadc2d54f91c84c7658b327425a99688494f6b32428b4eadc63b0da7070d3504a0cfd562829d28446e82a5132276bb3f5b82de470f4dd864ec9693217f5393a7eab11214ecd59adc9ec8c48ed69fcbc46c995a91624e5ba7566c3868a51434698a54e4f2f14a9927e46d66868913165a9e87125e45aac85116a3469232253227e5d2642e89fd065ab32142e90a46a8d4ab710716e699463f916a5a651a2dc5192d97a6e5d25a9952b0da2068a832f51996ab12d93b0d8e1669f8b730e473941c516c6638a2aad5b9385254586a82ab9fcbe2f13 (by decide +kernel))
    (chk 9 5 2 2 5 17 0x0a51f49544c5bb349913162898a4e9da3697d656a4a85a8fb5912f5a8b3b2cc52d4c853a1ec5a6c3483890d84b093289c356a2b3075948d42a9b3d0ae92fb2cc47d8696a9e8b516e4ee07415359a52c945a92a42a4aa694a8dc5497a96234a698e9dc1d1b040a75464848aa8e9a97c954a4ca1a2dc13aa32bec32bc57b4e0e1534d5764652883a4731294a09f56a29ca520691d059b2514d8d9a687c548d88dadc9924725619664fe270d64c5c8396e1771b46814ab746606cd9284f56a4a91a4ed4d49606c986a5a324a52562a2634d50c47946a6854682a6a8693a32cd52c9487c54994362ecf02877b45adca6a733b6189d4f4679862b2c997c340bb2f4856a0ef0d2a592344a5618264a12956acf5d966b79188121b2f48413a46aa4b335b25962965198acb14b98c94a509ec94a35ab3c1029d619922942756e5f845a9546c362c5e0735 (by decide +kernel))
   )
  )

private lemma closed_1_9 : ClosedState 218 (rootR 1 9, rootB 1 9) :=
  (br 103
   (br 130
    (chk 9 4 2 3 5 18 0x08b9ed2313ec306b588a51bca10d90d344f69181964a2fa749f245867f18c8b10d9a89d4ad865da8613ea0cfc409fc13b6b2964e0c6a12c4919aa2ea5b0c49d0a3f9420955c97f274ea4c8eaee4a8f0216db35668294b1a1951a79fc2ccfa4ac9e4a24a4594e9516f514c62ce4eb58683fac48b14f9aad67b1123e8b82dc7e4a0d15a94a92c6c79254bf9385f116a107d8da229194a953448e891d3d434ad273e8a54a8812951d2849568c94448f24590a24a3ec9c8b4d53a5147d4ac34fea314d4f542869721bca728c5da2cb94a816a7b30e575914595d1c91d3c2474f92d44a3a9e8e94f92d0cfe058cf4827d29c5989f1fcfa0ff0d26b252849aa258648c8153a7423c831ec7f2253a48c8f8dad64ecb10d494a346d663441469597485a68b6d0cfb254749c88f9fa8a1964adbd592b24ac6ca39ac356a22c2064aa30a359a459a166204914a5460dac3474c4a7c9347c944d4a31ed6623d6b0d1271595a94f3586b2d3a2048b2cc8da3a4fafc4d4bac316a30c9f95a3acb508868930a28b92a3ca1a6a4b93f1113950c8b0f6ae93f354eb2d727121a21a6892aa32c4b913d93a929aa7295b0cbb8d91b2549d16b508b52c52b3d1164f94b9192ab90224b14a9425393f619e84d52e4f92a8b5cc7c12a8b46c9aa756a5d87d4d5624e5730d65a3446aaa8e853acc2966a8b5c88d2745396a45a167a282b52351b68842a2c9e976a128c5196240b344297265922478b0a7a7b4588f499174fe820f6b332c935064e2fd3d5063a9d14168a964a2cc46a2c346363c916a30ee9e9462cc815385fc9e4a9f84d4e3494e49ea731d45a749fa4e91a4e1ab7 (by decide +kernel))
    (br 134
     (chk 9 5 2 3 6 16 0x010e51912b51f4a71321325cd953a4694e1f54511b3ed656a5642d49dacb2cac94f1b4aac4599264fd332629fa8b27658b2c9e362d53b46d6ec909eab33f28c1c6b29894e5ca745194eaca559614ea32b6265665cdacc32b33f8dcd416eb1b2858d654ea8ab1a6853ca6cd30cb12e52b9ac9442853a2d3f5a8589333d5654d27a8b28c485514f5314c8a321d4e9a8715a92b4653f4f4b1a6a75961253b4ad4f27e9da636d276b717e31a9d234b5acc9c27f23595475553b5109fab2b5c3a8f358d95124cb711b5f96251cd446e8e6493549cb74fc43b453dac8692657eb59c89da56bf28c5b89c9533b08f2b5f8a8e5d629d04ea57514ecd22ecb74c962cd92c749290a3aa6a28ca75889290e939fc4cd6e714c8a727c23b3549d322ec834789727cf65389acf4b16596f3f127334b12fd320f6b34f88953c6c2dd199e8a3c766a9ca76a30a757d6e4f4bf28e320e2cd2a439afca39aa2d6a132b114f5de7f251665c96a17e7f58c9c24c83669729e91b2648b5f963351168d996194a727a69b28086c2b325c4c91ebb58aa52b11 (by decide +kernel))
     (br 142
      (chk 9 4 3 2 5 18 0x13113a58c648ca9d4d09aae6631b4444593e3694e9928429d724642c4b932d75352ba714e9975089aa467f0bf5093a5194e02ea8516bf274ee714cc9468898d0d194d5161729cd3c4fe869ccf42267a9f9732b27e9c93fa1cc45d53d2366a28cb154c65962741151654cc4a10cb5494e2a48d15246a9d161c4a34ec645353945b456e0879aa8450932a929c9f0b19aa462e4a12667a1429910cb75fdf414695cd447aa4cd1b4e25c935508fa8b1620eb35478e24c838a2d6e23d469d16e51b464a099df69e95c943e9471927a29c9f0a93e8e37d9288f224458ccfe2251ca12965fae4a3cd451b44b99355f89919a61e7a5fcd67e2a4c948e9e2dd2368cc41169eadc992c4c95493d505554ae6a919a3258dad4234a94d44fe6a2e48f2655331345438d847a3695976b10fe93b34d1928b18c85b1233b9a244c6cada962269a8d96d9c898a9a9cd2e324e63e05caa67729d0e41d2e4a8b26220e322864abb5b85f0a3a2d6e46a0d1f0fa47d3541c649ca365b6568fb4454a6a589194ad2746cfa68c9546a5 (by decide +kernel))
      (chk 9 4 2 3 5 17 0x014a2c4994ecd40c390cd4a3408d23d8711ed3258d34c90a32c4fe4c96f4114d589927d0b1b6981a68518bf4e9c4652c499254d22666258e8a2c468a8d4a14658db4a5047a057e52a574305d47947193e8a48a140932a913fb5c64409424cadc57d53b6a77359eca49f94d4c4a54ad3d2e66a2c545534a58c850ac4a3275415bc8c9f94358d3b3e83694e95a2cbf28c50efa93ac67da689a96e8ce0458cbab927e57d3bc8ac3459ec448382fc77a1a4e49d622c4a7649275284c91e5d9a47b5bd3451a4e5bd04649321c4b92857e1464cd2e9f35928b12342e4a592cd63227b074ac5960ea088da8c994ae6a2e56f251624951b9ac664614d8ca4eb52545d8b55192b351753296a4a84688da6ad67b07256247073f89dc1d5d23d35296332511a24f3d83836a84a19f64a990ba4694ab794845cd4254719aa8a2dc9f294b316ebbb18b1a54b72949f16e9a93e930992c66a5296ebb9f81ece251a5653a54b11023b8da9927ca5a88264e2a8aca3dd0c3d973351433f973411325da765cadc9f45c9429b51254b93f9255bcf41ed3e27a9f46ca748848c9535588369f56a52c6622cd (by decide +kernel))
     )
    )
   )
   (br 97
    (br 130
     (br 82
      (chk 7 3 2 2 6 13 0x01378da46a34440f76d8896b8da3ab928446a3aa6b4423c8208f20d74da1064228d51a4823c8269047d3cda911e58a574d349d49214a4a4628c8f082a08cb5ba7a751d5c85ba648f13b4ae42a8d342a294a6d2736c7426d327d5093f4dd534ec5be765de8291a6e9faa34d246a09471d4a5a32524e958496935d5c9422726d139479472b62888d751205d59c94a34dda313 (by decide +kernel))
      (chk 9 3 3 2 6 19 0x0850d216f3f8e8775bc9b86886c7469429c53d24a4febe10a478f69b28c97939f44b90a9aae40ab25a69258e85d0ba4c8aa3d9b67a0712ecd5161b4faa112e50a7a37846e56bf45e6a2233d0f638c35364f44c9370d1b56e8924a4594e4f89f14e27c4f944a792a72898379b44f47f9fc3646b71ec45a8d221ec47a2237a5c9f28d6a08b5ba7c9b23690a46a309f2e6225ae3627d972b11651a3713448077b1d752289adccb24c15920a3c7b9f8934ba464497542c527a5b832add2b9f94212cc917489a2eb72266f448cb44c6f24d2e16a95a27274ed17142538d249c945391e5f87d2d48f27a93a9e4a44a649f81eca79fc9513938adad73f48ca72667a4e41d479474871ee7e9194f2524e714d912b70f692a5611f270f247cdeb627b0f2b33721f2791b2cda23c93a7ab723629cb90b73cb2e4a4fe572316e8ea4611e3cd6d3f48e568925d3e0de9a9728b9fc3793e91a2f270339fd259a83fd7d2393893c8d351753ecb092a7c9724c7b93a643f8e63790a3d9250992fe4b27388244f6378e642c95421cc16535329fc0ca3c8e25b92a4c43e4a899ec8522d721944cc4c6f44adc0e2510e3255ba6d669d05467e9bab7230773d9372707b2267e1ee4e9bce56e0ee4f9373f03eac6a34f06f2dc9fada764dc9c8b88853aa23b93f272473722d96225234ec2dc893454e4f8a74d84eaa64fb4d4bada9227cd11dc7b2ec9b91cfc27c8b3470f3713e47885264a323cfe1b491912518f75153d3e3622c1e48b3f94e2b63f9b49f28e46cb08b628d3589731129a9ecfc6995b4a535bbc6e561135b57d0f08f2c4a129d3d8d8a2c353d88cfe268d (by decide +kernel))
     )
     (br 134
      (chk 8 4 3 2 5 16 0x04d26ea3a1ecb13f072b6a3c6c274c528ed63ec9451d6a9289d58cfc87865c3d4f4ae9a28e4a196872fcb126a3e97f391355f963259f89f53c43cfd272c52304c9fd3d9fa4ebf8d85f14671136a713f95a7a4db2c3fab6214a326e46539312ab512a3350b1a8c8e7e5b442aab514d68e28cbf93c6c3891a2253227ecb28c8f23471265135a851d6e6b3914bad94f17f43ea625614ac4a5afd13afcfc5f9634d28cc0a9e51c8ea256d4f1523896f0f48ca398c953b1d1379589f9188d9f84fa9e42a76a990a2627d4f23d4d234b9c1c7b25d23519250548be8d91f4d9ba268925d7e13613719077352a50f3d11e9ba4e4bc844b91e4ca4f1308f9f83da6cfab129e4785b4dd16a306b28cb995a7c5196e479324ec9b2dd2b23e7e8dafd6b11 (by decide +kernel))
      (chk 9 6 4 3 5 18 0x04844ed4f5197e484bf46e63172325fa43110a91f58a0bf9fcd4b10b3909465f8a597f5b4a5434d0815b899147293894a49d722cd4d8ca7429293d054a236a34648f94883a15927d146479132ee51afe52294a313136afe6a17c9dc1c8b29592c58b8999f490a8a3693f28c8b3ed3428d219da2e9b85cc84a92054a04f9224d9170754a6abf2946d4869ac588c941f54d8c93b5c93227ea3cad210b51ed6b3597e1ed4611b4ad0a4baa44790aacad47b0f645a8cba28d1b4d12b9b94f9292b4dc7b53eb653ca7c960f3b0624feb2a7a7690947230d2549463686b28d1b2962cf42f85fc6d235087525d232357246c4fd6e46cf4b98985f16e938aba7287afd3d9a9622c53616e89c3cf73f09d0bf38a666a215525f536b309b9a88b548be93a5c9a96e51c8e4a27d1b0a92747126d1b6d27e8d84fd535fa96a79c5413264b359888d2da5f85fa6adccb13f2f9172fd0325087a7a1e0e2812353526e7f112c63246c8dc845ba2ea79369aa8c45d3b9f912378652261e5184ee966991f3f8dc4c5ca9e898b157ca311e44d163bd2d4d2a56f1929e9f8d128cb9a3cac2467b95815258cfe273b534a38c933110a12deba40a32277112744dadc40a6a8d93a8f58919256272818ccfca943e262a63b92e996891725c8c902549f457c664ba3c1dcfa9b12ed10ff2351c954b1d (by decide +kernel))
     )
    )
    (br 100
     (br 139
      (chk 8 3 2 3 6 19 0x0a1ab511028cfe38a5566539625b84fa4ca30a6d25a6549472314e52d3b0ee454983b9fca9518a31ad3e5f0a34fa2c1e52a4c92651893264a32280fa7f49cb69321d1b28d6227e85254498ff3b46c6b4facd5a12a9d13e8b0fa5b682a1a4e4facd6a236ad53c13e955255b5104f9fc9328d5b271624988524c8b4fb4ca95282dd3a27c671fc8556a4c5492a2b49d4f922a322c56a958b2518a3140c55b9474d4fc86620be52b145293238b364b350255674f264b5274a719a4aa8cbf9296e28ca562c140e34d53d1b1535b34d5a276a1a3651ab4a9528b72868dab56a46e6a15b9f8a3a1a76ad146b502fd1345aa4a327c4590a54a4d5a2baad5aacc9a95251a964b1d (by decide +kernel))
      (br 130
       (chk 8 3 3 2 6 13 0x05996acb46c5a97e2640fe45accf69513e26cf6b58889913e5fa5427e36b514d9ca75462d4a725c8713a9f65c345199623eada9e7b2956a5f83e90b111113f899499112653eb303da6d274fad41c53e4e94a4a926a312a4eafe7610b1123acb28c1367d4a94a47526b313e9f8f62966ab591c9413a93a9d96116cb2d53e4989327d4652b144c96a24a1ec8b38d949f13f92ac491a64890a79f8b223a9944a743ba7e4d912b58682749f459373f06d47d23232258ab7 (by decide +kernel))
       (br 142
        (chk 8 4 2 3 4 16 0x014f2152ccb3349350ca94ecbf09d97ea99fc4ca1c7c5b84994334c53eeaa929f2145ab50a2265193f8d8aecee86ad2a54a29aaea436d46c87a9e9fd0c2de8621f435b642895a91b132b52966b31276242bca9e14f29c999fc44ca49d4f47e72ada289ca766a04cb353645c449fb2c4fa3e91a8c2b53e53d6f9dc6c438994188b5693644add6b0d196136b514f270de41b34f615b9ca9a44e621149fae849acc9754ab410aad4b93613ead3d9469d0fe26e7e5194b26c7d2a4b124ea34fad676043a6c9f09a30a649da9a9490a54887a2d32935989b2149f24cf6ad0f69d04eab4f6b55b85baa2549513c89d15485545621e4a5c7d46ad0e25a5315055156b349f93a5bad6460ef2324c4527c7d132a94d54b25 (by decide +kernel))
        (chk 9 4 3 3 5 15 0x0c5554a797e90a6626ab329cb128caea665f9633b4984da369522c53b148d27e8da4eb54d427e959ab353e243332355d1168dad56f0d02998ead28d4a27e9b838cd4fcf6265374cd754fd962fd3f14f52a7e5fdbd330951ecb18693f34d5a27eb36694a93166518a96296a528952959a56a7e761222ac348526427d66458ab9973f4ec9f3dab49fa0eb507b56916c55bc948886594654a7e9914eb5a66a7a7e518b71d59b4514e5195a196518f28fd141276593cc49f4ca54484a32554ec509b4e8a4d1d112674d9f84d27d4627d3f8dad61a4844391295a9a4fd1f4ad3223ecb46d6a58666a7c366a2d4a50a3254a962a74a59524a962276b72c53a2556b0d23e949759f8339eca59264aa7c506970f47e62214871e43c90e4fd745392651a554aad10e163a6d2c3dac40e50e65aa6be031a7d62ad47da647d4f29ab1a898a7d09fd4cb12049d3fa3e1263e9e53f4f8a30339667f3d9624f8fa9b24ea212aa327c932666a1949907b599c44f932ad5bb364b23 (by decide +kernel))
       )
      )
     )
     (br 130
      (br 91
       (chk 9 4 4 3 6 19 0x087936b529cd11424d97f5053bb0a7a29da32508b4e90a5a845a748d2d438a6424d27b585ddae7aa78688d0a745a7c235169d62846aed4211f5967a94a344c9165ac75a223a498ae5dc946885f942b12af1d27e4b3b29d1f4d90d12544d1f62917125c0a2d395c9259ea74469620e25b23d3aa724a8f8ee4967a9f0c529d764fa845089d1dd16b510aa692547c8550b449b3dcfc29cb54fcf62773f8d82d6a726cd12667e4fc6c8793e4cc861a4d45b66b6b11b1726b3f27e4fda3414f63e4fd1f434505333d0b586ce63a2449d16f5a93b1da6a2454440dae7e4f58b56e1e334499366d1dc9f4c89d4fc895a828a8ea6e9b3f43da21ecb12e43989b9f9a69f0caad89d4d9724fda29ecec9caa25449c9369d2d67f1d9285aeb24fd844e99a9e9625ca3b258fc8c0baa327d121b4811751f14e9f488a7091484ca42ae46f26d6223e5f89f4764627a9396c7b2c33f9d93617e7f2053d26cdf2512147e1a929728b1720af9ec9f5ca83610a19d916bf92c5c448899ea4a40a9c22ce244a653ab3172234896293f46da22c51d5042e5128b29cb52648e91d3d91ad10f69b179ba89aa24d1b59331b8f8a0a3a4fa6c9daee2875f48d3b27f7766881a685ed2240b349ba084c90341545238eb464aa5 (by decide +kernel))
       (chk 8 5 2 3 5 15 0x053d134f49e9a685092d867e4b94259a648f1252156647a8c3d8b319632e4b270cb23d9a9b34cfa2fc5facd2a0fa7b0cba3acd424b87d2554a4fc9d27a3094f355ca7c4e92a27c9b5282dacc97294235135c88d86a7a29d2a7b12a52a3e221669513f3e942639664e52b254c892a95469307d24c99a291a5a82a34f4db34bb8d83ea64b527429cfa9f6589ea3e4fa4ecb46d42132bb29e0ae967459ed863e2a2699f61a4eb2c264fb1b4a84359a9927433b2ca311f43c9f474a34d8cd28d3d2953fa7d44c28cb5a926519225293a099369024293e49a859b3523a07d2752acb2969e9fb4e4a26b2529c92c3c65c7c53a4e9f5cc8c274a503ec44fe4cacc274cd3fa8cbb12a4eb4c2644ca756647afe4a244cd474295233fa8e3f17 (by decide +kernel))
      )
      (chk 9 5 3 2 6 18 0x0244754da768dac4494d29a8ea06f9294e651d5630d0ea9a8f6369c424676495358b8854589fc6d4eb91453293e48d075ca341bcea41e4a9aa642448f24c7b2142473f8c9d499a283f9269dac49f0734993e32cbb4ed624cc1c45d3e1bd229d8ca4289d9772144cea7b1264f94127d32b310f9e8cb17e7e4f89fac49f1d6ba2449f214752668a9d953239281e4df2529c3f88d937214f86f589253d9d4195624fa661a0aa8723c4991e851195166692a824fe267513651421e7e2fc96464584fd0f32a2c9359912998e91328a0559ed15132148b99c351aad15220e8b13fcba6c8f1027b8686d5342fc9b9fc743694e9193e3d947250919073f41d321ed36549464fc34e227cbf44c8f19aa093e4d9238ea648d568bf065c64859fc4c8e97f0d44ad44ee4aa29a62829988723c5da6c3da8299a2c621195890e4d9335d91c9413fae9172566892a733f23c9989a431d08f1fd9a9f56a6a22c116ad9294e8cc757244d12a513e5393652a4608b27e7e33a36912d44d6668b9d42669b48a048ba6683a341068b26e4aa5668a70a2d959aa589844a2c235169f5188b10d45a44ad09b86a257ec5 (by decide +kernel))
     )
    )
   )
  )

private lemma closed_1_10 : ClosedState 218 (rootR 1 10, rootB 1 10) :=
  (br 137
   (br 91
    (chk 9 3 2 4 6 18 0x04948d224445075da4ec529608f4e94f813367e07b27e51839129d11f3d95e8d0628ea957252c8fcfd254e423e9637c1d8a8b0914f4da96840a5aa293794a8291096a3a5d2054653a24929232265e4963aa2a52a0a659a2ac9924ca359c8785dcb44ccf493979468bc8c4bd3251a3687c1c8b1373f87f45a364bf033f4685d1c47327f1b22c11a7155a4aa72bc22d0246a8c41946a15a84fe7a49a34cd429492348552c55d128e8da4690ad311683abd271723591211636cb5a65191a15e48aac5ecf646a5ea315e97a1e8b17d8c14e8b1fc8569897a4a8bc748d51a1c2368920d473752b4496abe8f90f22d1b49cd39792f8b85a9229924ab38f644a74a72362fc912344890a4693a7b18a4ea25161a27127496a2e45a255eab17245897a2c7745c3bc953ad316a499624c94524512264b143a6ebb9f85165e892233d4942648758956495174e88ea648ba8c9d5a9dca89322bc5ad865ed191c3447ca724d12345270839d9134127e93a1e3f9ed221bc244cb0d588bf1a687d25411255c8812261a8b0f640a9c92ace22c9fc95298784ee1b0f4fd378d95f0ff3f2fe4ec300bd1639946652261a990fe08fae50dafd2d39475a60f644d2cab2be83a2e7e4fcbf93c5d3a04e9135d18ae4448ae22cf65040cb1f4fe83612649fa3e3ba465a368891469946ca0aa3258e90ad103d9346d3fa854ab3 (by decide +kernel))
    (br 104
     (chk 7 4 2 2 5 14 0x01f6ea48a4a50a8c18e8da654e499232a249aec8b49d1b1fd468d21e9f897b4d3249d370f48d428c749c225a693a365b47449cdc772147f49546a512a9788905d96a54cd939a61e48925d8a0ba95224690ee41b351d52858646a8923a285099b6193a361754b2f4684fcda91a8aa0c9c0aa3d968da9516629c8969a94246bb12ec797a3532ab (by decide +kernel))
     (br 139
      (chk 8 3 2 2 5 14 0x0292c318f91966af23cbf13ba283da3449d2aa5969514dcaf9a73f1925d9a612a59ac461962b5b093f5b53734d7f454e61a25b2313b5065a9ca953f62c445188f5599228c93a95865d8b36984c91ebb14a4e966c312a2cd491b495529119fb4c5a992324c32ad66254a32754b27b08a3292a3b4c2c68e9ca832723e5634c930e26293aab30cc916234d0a34cc72bcbb4cacca35fc9493851ae5251465d98ec518f5b49d4a284a531ca1aa262aac584bf88932bb0a72fd32d317f499fcbc928956283357651c954312da49468d10a25aa3a549d28e4a0753dcb572d35888d1a6b913b253158707 (by decide +kernel))
      (chk 9 4 2 3 5 18 0x09728d2734c659a693ac49795e4f63643e969f8a325c6f4ea5a09933a4b2f51c9d4b5a62752d1419e93a5396b4793aac11a99029e7a8d91b2ca312b4fd27270995792e51d3f2650ed35882648ab2d629511548e4ea111a50a95562844bc0b72d23692b9699424964ea5618691e48d2468acac52a2a4ba8d8ac712d49692255a648e4e34ca19a6519f43e81f64b1193a4c34e9287a569fc8c0d343d279ea55114ad3f91a3651a9c919236993a995885ca4a91cfc95a7e5fc9c525254fd2b4a93ad35585ca4a9d24a8894a4fe867f0afa8aa0ded4b46e569fc9d86b315b97a7e2c2a72d53d91923116a36289d29da634cc525e88ab621493a3f119189344a7ea707764972428a9a5e4ecfe4e4bd476297f2513d628ada7e51d4d234f52f93912b513a51c4be4b3f0ef23254892fe4e990f69f93a54d0f4fc3bc94bf93acd5613f92a4c24d96255323b87751c8c9f93f2bca351cbf5593d4fe5e28a9e8634cdac9ead647271764bc518af1dd0fa8a4ecb2ee462babb9f9265ca342152a9ca7e1969592b4d622225191147ac44452f46d627722c8915f9fa5e27e9bd452f45ad432d1a449a651a369d10f46c891c53a88824acbafa3637a764eb313a489264455651b15870d (by decide +kernel))
     )
    )
   )
   (br 131
    (br 97
     (chk 9 5 3 3 6 20 0x023526d12cc9b10a2dca126ca592a228aaa226e528b22e234a3265a2bb24a46d5c132d14f65286c3c92a5a34449a84b9468e2c718e127552d49712e9f162c78684b96ca368c9c4fa2e5a863a4d6218e8b913493454a31d460a15c94ac7345760d76310d87a2c9728c1432552b1c86aed3613f6126c5aab2b694a5ca2c24d6d295164dc3c4e9a2a311e4da1e52aed8a1965c8e2234715192554ce69f09ea74a5b192e39acc0f6b92951a38b1c25e7ea0b464f2b0b94f54621ab128d1a15d3ec945ec6f3e91ed107d478f24690ab918b06f2145d3f45a254a11c94c85174eb4c4f9664596e29eb713fa9c9cd34e887ab68b34454d7e9f6291a28c8b2cd8327d4a21a90a6c68c9d9e27e765653b09b2867eb7295771b1614a45d90a9925cb9276c503ea5c8569a7687a4e8da95a221b2716e9ca771b4f462cac9b4f8b12ec9b27c6893927d4f4ee4a214a327d72a5638679270f31c9746d67230c595841a947103d8b4fa4e849a74e25bae45bd72ad8e22fd0f49b16421c446a8499214b9126679460ee22c975cd845a0b623da64bd348d48d0aa5688566369da5296a7f4908593b4487a7e8d92eb959a7b43 (by decide +kernel))
     (br 105
      (chk 8 3 2 3 5 15 0x04094a4e9331707d21ca9c5d2ab307b2148791810e932bcbb4ad2b2f06f4ad669795e23e9563a1a052cb5674925b0da7c8e4a12b4acbe8210d48d2a4eacc2fcd69310d468a5204850be931666f4a8b34e9ec928b33253a46a8e2e25a07d49a47632cc879ea5532b1049902459470d8b9a225e91a3e94b45321724847192accafa469796b5dd170d04b5394fcf6b34bc38a5ea18a350e3e90a2d72053458a4a9f5f59d2d1b92c5d3a15b4965a4091b2b8448894fe832d4a4518c3253d8ada25259787b9192d4bd2947d2346b443d88920cde4287f0f72d235a22748d45c8bcbd394852545ae54ab7 (by decide +kernel))
      (br 101
       (chk 8 3 2 2 6 15 0x04343f9023dacc713e9169d2ec4f92ab915f13b4195a34918889032b48e4e116a31470d46ad4a789dad52586891a558e256cf27c1069f9d9471107f0aa9d9da4c9ec8cb59385aa4e4cc8c931bc544fa49a04378f64bd2346e421fd0e083929f53a2746f49a5492a364a9269f4d839d8c5a95f0d28c3db1c9346ac41fc4ad0d27cfa9d9294607d2253e9d5784b8e72b28c1ed2e4c90e246774d9470d5a925264b554566c924648c9191a4f926992d48b86845a364ca7566b7 (by decide +kernel))
       (chk 9 4 2 3 6 17 0x049c9b234b987fbe92552a8e2875791ad43492a3e917484d1388814d93ebf09f2564a27c955a89f2054321c638bb24b927694a829694d2851a2864f9a34748e42244a12d49d13a40d94409a25a94b4112d689168d29eada7e2e27c4fa642153ed10b28b2d48d86adc1029b45cb718e1a27d7246942b124a496360879ee4a43d325a93e49452d26a32324a91c6d3624649a2e95a192523e95a7a9f48e4e1eca58b5879a271095a08e292a6c0f6b92553d5a93d92887a7489294d110f3d94ab9a0c9c4e94a4a83b22e3e94a950f6b916a949a271a19255056d283434d8494b929672a0a975393c6c53d43514fe958a7a5a8dc95362d64f236794b0c7379ec12a7b5b62ea0a4b1b03b28e363dd0c92a7e0f6b90a39c8959ec965691c9ca0827cde8797f1b48e4a0df1b48d2a19e7d51a6c246c74aa65622945cc5c9925ad107f24cf64cc3d2703d96c9b27d1f48917588106899690a1fcf64fb44a10de45ae54a4954114ab905b0a12da4e9d94b253da826f07350d3f3da824fc5d3a4cc6d6eb31594a94a2bca3284932965691851c5d3d0b1a548e8796321ed1afcac4a92968a7b234351a0a192a8d364ec2d5179da4b230b92562e4cd0c21cb34864a5296a48cb0a4d2a9b095286b94362e0e691a556a07b45d2b61285328d588bba5aa093228d1ad11464fd071713251c34588b52661a28ca124c9914926906878ee8d68c8d6ebb (by decide +kernel))
      )
     )
    )
    (br 101
     (chk 8 4 3 3 5 16 0x01429dad4b71864eb149aae41069d6792697a4628258b3d2f1cc5593a5d9629304dcd45b25c93b19590a19f5629793243578b124d3b2395a542ae5614f2b67849cad2e535490b1ad559266a3351674a8770a7bcaa3672656a586bb3d0ab4acec4eeb65767b2b9184b8959ec979eae5870d04a9327b125b081fd27c0977614a93a4cac6461653d9628ed0c58a4692c9c5ca4aa196249cd4254b19583ea549331d059e2564ca84971fc9da462ab3549c24c79224fe91cf529958939fe4a9d61895434a13353b0b93365686a3a712772755823691ae64a29d251e48186886c7532265129d5bacc24e7614e49a34b5c9d259189912f5098b2b08d919330d0c591c9556c7 (by decide +kernel))
     (chk 9 5 2 3 5 21 0x024aa19fc07f95a5491334a7274f7351029b26ab105c9fd632316268a953b16a48c914ed2a52b241632b3252a19ab6c95424490620523325654749513a4a9126497f3538861254b529d361070d46aac4e8a14688d5293607b3fa743fa56a505a9a4c9294fe43a6d6614a86a35a2c3136255256494a1266746c635885a972712249509b4a9733d5589ecad862ad1a22c8d2551f033cb159836a6d572b12b31d37234a972469873d1665353d6184ad0d5158e47253dc444f50d4aa868e9171173dc34495436693b2323420e361a5439194a950cd31e4a4592a9e91aa12369194a895584aa6c1ed434a96a4ea2e14a7b474c7919772510d649762553b434bf5588eb24bb8ba471b5991b28693c8c08a551b67a9524693936a511b5da35a227a46a849f95d52a46d12749aa4e4d89b13a499c51626d276391d68c9491a4e4d84da2cb329e364d52797c358699046d0cb11362c3114691116d889f54d4f516495a28693ac39585968686a569daac9b4bc5d8fe9d892a953d68b0e368f0bb68868d053d0a54754f8bd0c8baee4a2661a4f52514f3f2648913244972772b292aec56e1a9786750d1d2664a11b1f49576d10bba489d2ee4a58c5e461692e62e689368b4f52313f6293226c9fa7a5cced170d6184993725434d122426d2253c6c2833b8d93227b4d49c5cc8c2b67b2462e4c87f6189930d4f1b8696330d3d4fc3b91d9fc5c2c47b9f8b9a7a3b2392a7491a3a163536deadc5c30da23fa863c9722153a4fe3b2392a9566b7 (by decide +kernel))
    )
   )
  )

private lemma closed_1_11 : ClosedState 218 (rootR 1 11, rootB 1 11) :=
  (br 103
   (chk 9 4 3 3 6 19 0x11728c8b12b51916bb14d2350a24a7d26d46c305ba4aa32ecc38bc6c5ba565794d5063661a624accb464710a15d8d1959974d46e522a44aae62248cbb32cb310f22aa395a6629b2b4c6365358646d4a2cc132b328cb10a5519667db6c6cc38b82ed0e5193f630a32ccbb21e9a9ed46462a32b4ed3388aa42948da46d1949628ba231901434d51c5e366594d4f49d91adc2bca395c9e4ab524a5a85998651c6c4be9a4accd621471b6492520c9ead49b1720eeb9428fa6064a1fc8d2ec9b14f4c8b38bd652a0fe4e91a7d27d6ab124a49ca94a93d5241f5965993f4d5ab264613223d62bb04f45aa24f91e1468b27c8f8c96f331324793f2725691abc2ecaf958a92ec2c56757918b525691a9eb2ace4e07d2d5624bd1651aa465c9e669588c3412ab5176999089d27c992665a932b1869335942ccbb589324ac364a0a2d464ab3958a1324811ecb72d4a524a95123a285092a459324fa6e4a99cac4ce869389b49d334ac86521324a9170d27a27c9b12abb86c8c25686495369996252849e4a5c8f299a7c1964ab1295672b88891d2c4594a948588f6a31fc8b295665dadc4c4b92de5a8d25295a47434662ecd (by decide +kernel))
   (br 97
    (chk 9 5 3 2 5 16 0x07d0bb2e48b4ec9ec4d521b4534e25caa6562de42257634fe4f11111899135d94691a5627c27e9a5faa6371713d4c513909270db2d0bfa6a7627e7a2fe5a9788796165a533d0e32d9faa4a6a6622442902a92e49994691a7e7a0622e4a92269a94a947196c86224fc9d5752b4ed1b48c2ec5dab7334ee5e4ce7e95a36113113257e47845a568d93d3f4fcb62ec524e4ed124ac8d5c92734ca91479087d518a32c676b95284ce7a85146978cb2e53f2b1924293d0a95fa1e9fd34874a51629ab6973334fc858a25ea7a8c8f32481234479469f28434c99c867e0bb69ae525978929068146d3e47a942e4b723446b153199a568dad62f1514d92854daca36296628d2746d6a4f89797eb55642fe369f92b6998ec90b38d9464785188148c8f3ed356ab18b865835cee5e9093f25c854397ea908522c5f4ee5e4797e46a8c45cbf1529725647a8e6693a769f12f544bf2649a22cb947a564cd234ac995d94f535451335f8a958aa33b4ae7e5352b15426673c1d453f93ad6230d (by decide +kernel))
    (chk 9 4 3 3 5 15 0x09fa6713099c95532655ad30bf99852926c520c8922d7656892a2da71704cc955a147255aaa42b4c590a7c294995684589f65cfd1766acc0873148d4596a2d64f3b0979529ecec9345ccd965184696a58ccd2f29f235d8a691e93ccda70d04ac35159d9271364ca54869c53e1bc99095c950d2a899953253eab424d3e549464ab142a66659a56b565854a5caf16e9da8c6696a57accc789849ab4c5435a626214944d66b50b5b291a959eb34659a65a9330af65a263dcf53190b141f55a529524a8571ec9f2956a12a5a95acb049abd0f4ed3654accd3958698fa4c92aad27c9363c945995212a9934eca16259d7cb715a4ab4e4a14d548f2409263092b256285ba629394657b2c5350e93acc9f5ac364621aa1d2c15a57aa4a327e4a57e1b2b0d5ab4cd4b6a2a1a1a2b4950ad3364b5124a96a2ab707114a48c950d4f92ac51524ad0d471b0af928c515a6693a4a92662c95471301cd632b46d310fe4e92a2551b519272556843926a320495628a9dbd3f4cc28d2a2b49d92a374b272a6a4b2b86b4e2ec9 (by decide +kernel))
   )
  )

private lemma closed_1_14 : ClosedState 218 (rootR 1 14, rootB 1 14) :=
  (br 137
   (br 142
    (chk 8 4 2 3 5 15 0x0b52e44c8459ec8911646932ab5685690aab2a4892fd6b3f26e4ed5ba283baee7e69c8c58845a655ab3146c1a2e22c8dd1d0f45d1a28c992fc919112db47564bf3f2b292c3d175495b564995765e17e51aa49fa672faf88106d22523328e2992345fa46a317e7b5b8b5d2d534ccb726255a773f4dc4aeb24fd2ba8d1c2dc5bab35f9f9468d86c51742cfda6266672f2be8ba462964b92ca8b2ca8a631b549a610a992c4b95bc9451c65cfeea8ba4a2cc811c4892d5255b9a7394eb0c3c932448928f6538da8b23c892bd5a247252253a56c3be6c3693b5923689147175a89727aacc3c45a8c4f49921ef71b1164b84b95e711b47d46d668b946ad13192a755228c5b90e132b5b2ca34ce5e4f48988854dee3622672b546895c944ee665588b25d3127739929458bab5a6c9 (by decide +kernel))
    (chk 9 4 3 2 6 19 0x095aca23e95b0a9c6255e87a3e21ea5a3f5fb09474f64eb530ca298e09551a64870c534d2a63aad4e152c5619452644edad6b2f12a56857ab56e15b3f6998b2525eac96a919665252731cd32bc49cb7a296ab30af5b9a73f13998a8a315459fcbcada8e2b5672564c5c3388daad6612d2be8aab2732fad85992a3dc967e0eeab2cd6a166ab8b8a3ab74591821d17b0acca311643a5c164db3d0ee9ec8c8b92697ab42acea9ead5520b52bd1744d6c2b495a2a7b2310e4991f55cfd8a0de8b916a91ec24a4591f4555858a5f453da2ead698871965192733145569469913b22e8a9cc5c26761a2a7251ad51a31499b365152757cce54ad42ee8a9da5f171624294e4c85494c4487b2fcea8b2149129c9b912990449651f4590a48aad5a2a4459ec85468a713d214f64497e8b6287f14e7b14e2353254a5e58aec15e45d4e3e42aad6b3f26e4bca318d531de8a968ab09ea34b11ed6a53aee7e45d256981935ba2c5c2ae8a65ad64f2304fcca8b46d22244935889113f45a36992248556acd6e17d3f93f4cc9fc6d1b5127e51a463dadc558aa1fe7e8dc9c9d93d224bf1128b559265154e25d2251849cfc55a5c8b21cbf2255154b158711 (by decide +kernel))
   )
   (chk 9 5 3 3 6 18 0x02fc999761331b59cd42567f2ad2a5391a565354c8bb5bac42cd6a428fa9293654d2f19643a7432d324e959a9a5e92a544290e4e92ab912b40b366a2a47f29c8d12a0fa8d2756a53936cb093aa295b2a9a9aa649f9665d936b71521f5372558c8c25eb6ad56e14e852d4bb1a29e936539772f262a8c9646132a933410a92a756e1e4b54c962b309796a9ea1552274992244e96244aa6b646aac4953a5391a4ca6e36485250fab1090ace762c44cabf3d91a66b565c7492a6a9995a16b7b4d566242b524c5aa6b336584dad493244a925e8dab43894e4484d8aa54cbd2a991352de36b30236be6b26c3e8feb15a8b559493264b58fa4cc9d2a2ac952449724d8a2c499254958b6a6932a5dae6a27a4a99c9309d2d65e4aa5c24cb79ea96b399b2c314992d4ada6848b2e6a52c992b49529a9aace9e4bd5d4d63a2dcc5254a932cb329f3598c96462ce958a925447b16b71b08b5bace2ec911b478b7548989664396e65131baa25322d5314940fe995f8a70d7334ae5f350f64bcb94967e47ac4439024fe6a92b253a29c2269a9c9554654d4e666b707123ca79a853cd42a65367a14895493662c9b5b9622fc9aaab3b54d671b242a892f9ea6a2aa9ea9b2f4e49b9989b2ce36cb06d5f9625999ea993617e992c52f26ccb23c59a62b799c944bc3dd353f25f335b92f16333659312fd2f9293d225315347b132b333c45854916654c902bf136b18dad63a52c9b07d27e9e8fa48d856290b2c162b3234a926d0a172b19ac6c3e912293330a72267f654ad532f25e5890259a572509acbd254cb440ff3f65a4a4944d92ecb21cb746d5246d66b5918b725e4e549545022dcab29ca964c5d8ac3 (by decide +kernel))
  )

private lemma closed_1_15 : ClosedState 218 (rootR 1 15, rootB 1 15) :=
  (br 97
   (chk 9 4 4 3 5 17 0x0275a24d98e54cbc2ea612a467a648f596365bc848b9175895231d352a536175a325121204a931d121168da7ea8a66b76889992c4c4d48b083b292f206671715d45b4441aa56e4ce231904caa5313264602390a7dc08975c92152aa44cd2e4d93252acc54c8e222754d162a087f23eca2dca994afc479522649d23d7e97cac58c8e2e04d96e872fe369d933311515064a44c8c22666262872c5131fe361128b25cb126d964c8a5226895bcfc8d8a598a2217250cf4bf92854a154b296325f5362fc4391b5fc95199aacc3267a9188b2dca907b458cb54a24b998c845ba9e2fe36999338c8b11519a902bf92c5e3ab504b916cf262509371d224b754854ade2e598cb1522a51a47ae41377b49cfa40c962208598913a1a9a8badc7d29a9a87fb69524bc909f64b1152c5426c9307d4ea5d964ed232571b0c9988a68fb2152a5658e472524a46c562e2fc54a434d0ab2e65629e5d2329591644a15533d23622c5 (by decide +kernel))
   (chk 9 5 3 2 5 23 0x024a23b3f8c915495210499ae7ecb568bb52aa42ae4a56a2b170912659624b235289ac645c8b9919372524aad11b56a959ab327a334a514324c854d8e245ab5562b4152ab53656c50adafa5e3ec959612b59cf44f556c58d84a9669b235272dc4acd429536a183e93d2c55a1ecab8311e4a53d92aad266be9b227430498fead2059ab7598b332c932aca554866a566a2642ac7d4bd3654ab58f25090cc49365889a4c1b50aab54b14535955667a0a7a1a9a9ed655a5298a12a5d1664aab64b15918cb2822b566468b354c4caea7626cb34ed5212655adc9b14e138cbaeacc6594e89926a9908ad2358e236b331e6b310ad65956528549c450d5d26446d4b43aa55a57d9a52c8c24c55a2c9956add662ba54ab51363a6b258e862ccd4314b250a998c74274cd2b64b23050eb6ab52c52cac5699a9ac6c1163cd055a58ade4a162ad2de2a14b252263ab38bb2429b21166bf2c6362a5312de5227a4aa4e5dcae229789920cb72744ecc4262a91fcd2b32ee460e2919772526a9493d8882be56999191a2461fc8d1ee568ba6576951252d656256448e33526c1c66a19d239293711429292948924a98913235bacd9a153254c4d115250a6a929a2b722e688a929cd155936132509a2b51218b9a2a55982967ea93466614a6d0b73515652936a917f1717ed192c6c9a8b323697cd66226c2af0a5a93a669854f5679aace4a2dc8726c972d49d68c8e3a157231eca51a28b859d0ca696b2591ade2a27a1633d9191a2872f15d4aac48d95a628c93348c9987349e2291aa44ad2327b114aacc93c864a17250cf40eb2f4591b192244caccbc943218ead596cf (by decide +kernel))
  )

private lemma closed_2_1 : ClosedState 218 (rootR 2 1, rootB 2 1) :=
  (br 98
   (br 127
    (chk 9 3 2 3 5 19 0x081a94548a944d1e4aa6c4669a232c39ba2e4cd4145e3e13f97b0c957d91995a0e9f0954fa6e83a4c525335e91f8b8912945f7d82966e8f17b0104e3b8befb11f1361a8c06936c55197da0e8726e519523ec455f73f4650e10efb26e4de6b1f0a39b9f64a8fb194f89f254878385184f8f73d4792b19818fb21c8f41c838fa1a49a8358df2d5494afb464ad4384392b0747d2c8fa8c4c4d62a51f138baec44d35464fb54a568190ecb23e48e564190720d5287a264ad2a27cfa4ac7b44c8f09f9fa5707618a5c1c4c5235dc4d2b8babc8ba869b92728df626b0f28e3245e26414a395a0e0d6811c4102388da8d43e2b532548c8fb9e90e2a54614a9f4acd48388d4b52a2f49551848cb53189c5d762744a90e4ea7cf712a2564e44def2b65a9c5292b4f9154c54645417d464a90649893225521971557c4c0fa912469524d5e27c7b5691354c1e824c52d2bc519771325a89c1e2e1270728c8750e6614a46cb454cd53d11396a7a456668725a95a4e3d899a4e49d5b15465174388ca1e46a66bb4aa7c53c5f96a962924aa95238c84394ad32e28ccb62a1224494a43cb626a37d896a3293a468112d4892abb1ee4b535464d64b46d245768d22a99923959f68311517d1a42a8c8aa1e4550f20d1936a4c4690a4a9ee7b0878df2f3592a2266b498f67ba954ec7 (by decide +kernel))
    (br 137
     (br 123
      (chk 7 2 2 2 5 12 0x04b53f4c457936559410fe42916a72ae7a5684f52a56abca72ae4af92824fe5aa9044be5231565694f3d9884ad5f0715a549573f0f240a9e8b94ea508ba2d492ad5e9fc8e5a10645ab4a928c4495250a0443a46ab25a45a725594e95a964ac728e96853cf4548a52acfe9e8a3a747d2955e53c95f204e53a7f44c942f95e538a5a7cb62e4b57ac3 (by decide +kernel))
      (br 139
       (chk 8 3 2 2 5 14 0x046952bb1464a51903691c1c52ab44be32a0bf4b1c942360e2056522d4a9192298cb576a707ca0f6d948b1a2c56a94878ca624dc52aae5e9f957594add1422cabb18b32aca19fce5fa282ad574246c656d15272c6a7ce453eba569573f92822d1e3fa945154b2ca28df74f23d2f52d6c28a4895a87be94f2ac5bee34952cfc2cb1923d4aa0c1c41e7f3129e8394952a632396b1c948a5db445b1d2395837a46489533152e0e48d2b5e852ca48348d5a56d3141d238c893ab4a3284952752b0c25693b079292f29e20d2b255f259a47397e8a7d6cb2a7f0b48c0da4698c1e5aaf (by decide +kernel))
       (br 99
        (chk 9 3 3 2 5 20 0x014f6f14a2bb3d516474f11e4894a1f3395164652cad296521faa2d3e3298cdc9c922529474542ccfb5528e5391a489425695d919573d296528c9411154f52345d76630f0894c682538ab2945594a79a791f2714665851a7a95887ca515569435d459564f47e91a87ac66727a8793d50d4f8aa8a8b116ab53822d0252522a74ac892b4a915a54a1caba0cbc4389ed1c931264f53137c1c659025291f2f25283a7243a5e95d3d165e5310deaa9572708d2b5972f1672b25ead895c9c912352707a087323446838a352a51a2c8353abc9eaba28b294c54a15d3ecf526286a0952ad07d40cf53929ea1a7248c819ea635d87915514a78afbdd74839f255cf4a9a8a55a8363978b32aca51e456a7a65a5655abe4f2524a7da9e918af246a5a869d9594ee9ea0d760e08f1fd1653a9453c8f45a57074c66e09eded432ac6d45d752550452d24a1a932397cb425a9ca629593d4ae4649abc9eaccad2ac96a8a8aa62a514a56a1c1bcab2964695a7643d3d1621d2317d2d25656e0e21d224994748d2b46abc2ce2a96ab49b90e59a4e41aa49595a44aae824f44e54a55c8c45850a050e1673b2b54b2d7d847a94832ac9524c870af2ccabbe94a919272d0af4089cdb52b52922499f41ca2a48895976d2a4a82ad16d4a9425695648cf64b3f (by decide +kernel))
        (chk 8 4 3 2 6 18 0x00b39f8f250a2ca588726c30ab4a930e7e46aec2b5314594130e7e3e49fb2cce186f9439479288d16687043d4c8d1414952a50cf4ad26df22748759b2e3e117472949327b4550452e8b310a12ec93a593b254bc18650a2d412544aacca9988b32549d2a56913a56d053d92cfc5061e27ec354e628c8debd25222ef6a0c8cac83ba084aacc8130a7a46cb60e0fab31522ad7a23247a748759b0e4eaf21e45a0e58c0deaf11a40a731b27aec9d2724151548e9e568690fe7d2149d21cc39e84593b3d98c3c919264f5375049d8295d55c9527663071862628b5da4a9bd1457c9df20a522d3907d2ed2b3d275f30f15e328955dc7c12b3d5149d49df30759a9c928a723c472ac6f2cc8d618a094b49c8d53916af0469bc8f57b0e0f2b (by decide +kernel))
       )
      )
     )
     (br 97
      (chk 8 5 3 2 5 18 0x02562ce2b0125680c650b13953d2b56c40c5531978652a4f9518a7a028146413546a4b4d52a7e46eb695a2a98cbc44824a345b17c8f1dd4aa34f853a953120cb314f9583d94b2b51943439670157c5c598f281a7e494cb08159a6e98a6a52a7c9a898cd50e52a9e321763fa3292a1d2f2948a96652a9df70f04091abb49d0f2753e508bd539662bca13c881a94bd065a2e664cd0f359011c5769f17a8c8f28babc13ebb8ba56a797827e5e9baa4495715167af90af40c5d0e1169d2845e91e4e8fa4891aaf21e509524891aa725a938a1aca7e0b0727e0f62b6a2a9caf7ca072543e0e80a362962ef7 (by decide +kernel))
      (br 77
       (chk 7 4 2 2 4 12 0x006f82c95525ec9cbb2cc4c576379669f12a4f9527c87c90ed32ee0e2544ad2f83b4c7f28e4ea70b3506ae9294e85a0a282bd1969f2550b3e4b3938952cc4a93e48cf9262cb37d04255a691a572522c6592aa783abc4f97a40a4681852c9495a9c871257ca57318391f48e0a2bc7c9529aa071f42d96f7 (by decide +kernel))
       (br 87
        (chk 9 3 3 3 6 18 0x01231436393e598a795a4b2780c541773b7c9462544ae8253a8d2f12f9ac96027b8439f27b9f465a4a7c9672782c7c92a7a9aa761525392a52c7da659c6c2ccbd3e5058f9ee45c2c3dc959884aa4b3104a9425495af927cb398a4ecb8fc3c2044e922531cd9605f8ac9c43cc53b4a5233d9762f4f92cc9f063a349f659265d9030f2527c8cb9593e3dc8c658f64393f1509fc052d34e964b51f2db316591fad82d9668f9274549e566fa096d53c97a5221cbd98a57150a3cf4a512ab5cc6530f1294aa02a28cb255417c898b1e57234582555398a4ec7037a566293be496a8a598f62545acb34a8f74591a2a93cac875381fe8f312549e95252d149d49c256962b49d978f64992f2cd3da284a952cb9388f0951f48ecb24e773f12a1035d4fd530f265cbe8a102cb9388b2ce76414f73d829b3fa5c9d2f13d3eced26c709f1ec934f4254914bd3d4093ecb12a49b4e8a1ef4d54c4f9ef415464f2b92c1c938f718ea324698a554e2734d4d45294f4549c8ab4c959594b2042b64a98aed661152965685a8d2f1290a68a4555b3e65ebb3de3e25aa1a574b143586962948169cbc496c3231a617695b4e5e96a473183c5c22a439664054e9ea6b4f8f898cd61e1ec2cd2a498f643a9e4e4d64a2b62564a53b1e0e16683a52bb4aca7ab62b6024b60f4b14b9594e69a8c27cd3a5c9d2f21e53a0e96cc62f19 (by decide +kernel))
        (chk 8 3 3 3 6 16 0x08faf4fb0fb41cf64982f52d828f64a9bcfb548f25095ac713e56b2c6988ab1df68fa8c13b0f4059624b07456568b892c1d1712651c550f63a9c167173ed769392f48d254d49512559c9c1b4879faa94794b0be252fd4ad3c93c95671921e928fe8c94621c951fcac912468feab27c8aa320bed34b69e4b53ea393bed8e08b27c35aa65e2772d12345c7dd665ab34ab1c1166b3f8be2353e45d250f946a7e62bb8392b52480cd4f90d38f98e96a325153352e0e41c5591abb87a54839f222f0769a1e8707dc5d024f92a25a83a552b639672753892a5b07256478918892a4912564a85a573183b1deea5 (by decide +kernel))
       )
      )
     )
    )
   )
   (br 125
    (br 86
     (chk 9 3 3 2 6 21 0x10f232a72cc23d2f83a6c1f244a5e91a2f2d22f251368f83b3447d3d7ca4696845d14296332d8bc4c28aa6a632d8c91526c9712d8bc657a22f3110e27e879888bb6cb445ca31954bfc8ba4a1576b4de5a614238feab9f93726254c3c98a4b270ab8a87f1f4899885750ea950e4a1169191cfc5667e91a6e3fa624488f1fc42eb244a833f43cb62629f2d24f250fe25aa6cc44a89f2593c5c5152d3f8ab28e4f1314d8085b53793a273f96a570b24e85c3d9a2de31957131cc874ec4fc47a8e620899f86d2551f2d89a1e44e2a21f3b12b314fe530b1614c4f996a9a24a4f9f21b55694cfc589f24fcb54525a3fa56db2712a8d52811731898a2a66919628b8aa56117130fe53c565b4310e21d2325453a7f1396aa422f2d4552e5391751c9dfe45c5154d96843a4f454c62e95bfc226891626db88612252a41d2b254f2a527a7d54632c712d48d2583a1e29e091b09bd3b504284912349537952a1cc52522d239f9312a51987b1d1f8989ea62aa8972aeda43b1e4e22a22a8b2a65a4389dcb63293b1dfe4fb2c494938394e8b898a4e31d414c4fa51c551b12e0fe3eced8f1925a9b87d1ec7f98c5dfe0ff5ea5ca727d3645c8f12a45d19455253f8954dd254b84a9bd462168ca551e24e9553b1c8ca4a9394e9ba7d4ad3 (by decide +kernel))
     (br 77
      (chk 7 3 3 2 5 13 0x05ea8d1341c9e819a347d5e9f246c9ebe52d89919237154b42fa5496a33357f8813e60ebb23e4f962d309d4392e4643fd171b25d7a58b3c152d310e54a327fa5ca361962a108721691a6296a4acd5d83f5359bc6d154651612a44891cb52566a32bb8388742e4eb3 (by decide +kernel))
      (br 89
       (chk 9 4 2 3 5 16 0x12d52d350fa50bf43f4fe89464a929e95a0e1f52d25b191769f21707a5a5427d1b2762ea310e4552512b0720e43c658e12b3126b19879473b0f2131524892552b858fefd535259f83f8d23c8be37a544a4fea12265b2709abf63685a5a928fe2033f4c498cb53524e989971fc8f44a564b4fd4d69f1763847d1b4a93b350978fa2e4d6364ecc498a8449d3d19e4792f639ac961e49c31d424c616142c723e4f2d24e52c960ecd052a7cfe47841a849923c7f63850a4b0f41c53e1e93c6467c6c7f9e8cf2170f2a492a0244a161e5424b49954b1c4f9fc14d428084fce3471fe7a8ba5d0e1426f1fd1733c0df312de9dc964f070fd1fe4e0ff3592c3d1b66b0c2536f4b5762ee3e3e61e27a872940fb3f9e94b232829ba473114f23e7aaaa4a4a8b1d1ca3a468aa82559fe7e5243fcfe5b270449424ccfe6213f50d865a0cb3f4aa530b1121bc8750852cb58592aa49692d1e48b1fa7d25a94a734f8b92987c658f13 (by decide +kernel))
       (chk 9 4 3 3 5 19 0x010f179cc852052f0f2428ee4050292a5e9720cf903f358ee0fa92b3c6b97a7c63c4cb68439472d7fa4a08996a8e267e88ca5d251ac4493e3d86b4959e4c65e136b2871194c52537c4c3fd2563a8d86a912d0873a90a46912c32544a8fea5093cb515a7891bf52d49491cf67e49d194961f1326225b4f8b92d48d314f62687b358e47aac4fd2d48c4f8fe25425a2b1345a94495273fa1e859facd08c86445a965a1f52d8abfd8e03cc647f45b1c1547f45a56ff24acd67ac425c8f44cf913d3ea7d8651952b513d43d8e18e14546cbdf24e50f46d198baed27528a9a564f977074dc49d8e4e89d7cc3c20f458ba3241e4e2631787cbc69a1e92a4e43d274f90f26283cbe2e13b0f45d1b7ca1c96a329b8428fac752c49e963e9fca2a3298cbe2ea36182963296aed2b08caed1b25d275e992232bd2458e5093b3d044d2e9a5e9315485ecd5178a81a47d46af48caa5764583e91b1511aa590a509531963a8c2329aa1e8b31d7a4e9924f52d26a97a629ea5b195da5413e89294951953d08cd2cfe98c5d76877f852b1c07b28e5b1963bfd6209d4b5471746cbd087c56a608d8ca94892f49cbf4b1c944c6332d8b9254f5f2bb26e7c9162a691cb496cdd273f92949d19879430bd45cc4297538c822ef753a1a472d7fb1e26a710e3e93544cf93242752f44e1e93b0d4e097a7d870f112234878993221e508ff270a12566296c4d2548d9ac75589f0be83a8489a542925f8abfc25b497fc65625a8952852512d2348963c4c25463cc65a29c694d49d8cbfc43d192273f97b0d52cb (by decide +kernel))
      )
     )
    )
    (br 89
     (br 131
      (br 77
       (chk 7 3 3 2 5 13 0x10b0fa4490e40a168ca5c6b27c0de5ba085b9296348c4aa03414944aa64918de8b57b3c4dc5b224fa1e5311b4cf2bc9f4c832cdd162643e926287214cabc9f918812b4711e48748c7d2252e1271327c975aaec0f29f6689727d191ad8703 (by decide +kernel))
       (br 97
        (chk 7 3 2 2 4 15 0x022c9715e9fd1408581a5acf19eaf121678d69d29c97658c92bea1a8aa6ded41040cf5374869a4bc0e5621e9f22a2064a52b3c979dc9c0baaad6429cc5424c512a918e45a1e9384090349cfa96a62a1116bd2069d9e805d65c3e634710f5ad17434b53749e431908620a872655e4e849cfa4490f3112757c052e478695153b4c422487286633f45889d5e330b (by decide +kernel))
        (chk 9 3 2 3 5 20 0x011e52d3f9391748e324fe16c704a927194951e232b52549953aec4a9429188b4fc8f498de5e93a7f098a6f0b0fa5ac64a926e3fa1ea75da1c94a5aa2a4a47d2545e622b423c5b5e902950f6a11264392a99274a2ad424cc756816d175daf4872052a508a15a93a7fa187d1414a53b48cf99ea652d24a4047d48c9765a74bd0876592e918de49ab45c5024b90e16a813fa8418c870ba7f6592e264c724cb6378a74c53d4954195a564e12e37926ad2044c4fa096498df4556a5a9927449e9249e421fe52968439fe62a112637823d74459bd324c69e31d4f8ba5616174871254090ea10459c4f64c92643ab4678cf42d2621d329554890cb43d8ba96a8412a6f2ed0e4f926ad05da554ebd07d90a749093a65ad45495a52d8f178cabc27f45908bb43c9521e8b4fc9d988f9286524550f40e760ef4f0eea74ee5a19e872c6a24a43f96548e9624aad2532d5d93b130bb29ca19092aa5cc42934b13f639296a4ea5b3b8c88909db3e5a955489dd2c52d315786f0de9925b17899139db1c9889a13157d2e265360212911319a2eba8bcb52a33d174fe6ebb859212547929c6b1fc2269a9dc954f05b1e4fa204871e47f96a424eb3e4ea516a9ea5a4f457a2cb59184fc0cc74fc4ba1c2049d2867e19e46af929452d2a5a634f21e2e2bd2d4fc1590e7f2621f32321d174f0909c52e2859eb511f2624b9fe8b17a19294145264294996b54b4485519ba7e13d90a7e4ed2ccb25d494ae9a1929527a64d25699dc964e0ada2ab33f49c9f8c78ba9e93cc450a4ea792a98a7f292268bcb616cd (by decide +kernel))
       )
      )
      (br 128
       (chk 9 4 2 3 6 19 0x09d184abcac4b8fe43a4aad4642657a528875689721d2abb13a4389721ca3ab64a12e3f91e8ca0450a1d6a0f63bc843ca0452e42874d53219c3da6a40a6412e963d8e28f1029f13e6f0fa379023ca5c908de9aa1c077bda5c8f9590f0b26a4f9fd864ac9c46d234aca09deae4d45ac2d1546d0e15e8e99a3ba824dd5c5191940d5328d1b5049b37a76878f91d27a51a32b52468b27e8fc9426ca38f917412772b23a928bd26495a091d95c6c45a8295b0e6e15f3548c7f46c8d95e52a8a4ac668e26c338de43abc4f52b668871fd5e46489c3ad45e88121c6f1ed4221c6b1e53252936478fe2f66ec30fa19b3d21d021bd364493d50d3250cf24ad0415e3fb0aa1408da4d8814c8815292b4f499908599a86f4ac964ecf0958d94616a4c94a1bd354e882b2d2e50946292379f5352950e4ac9d5e16a1f5324ad424a9214eabc90a9444c4e3ea726a8c90b4653114b9591255e46b1c7442d1947a83139b84495b1d1fb2b1330b21c2552643902474ad07d7ec8d32256991fe83139f8cf2d6464799294ba094e55256246991fca74aed61ad40a6b1d92a8223b2556d441e4875284ad4a5095b1d4d4959289925459a0cfc16cfa3790e3c9424ca4614681a09411fd25569054d5235047f42d2aaf93b1c23f1d4384bc75312553e0faa52b4990ada2a6295579214c422d3f4acbeb1912cd26e8708f95c9c529024c9394385b4a90648eb61fb3995abd8e11247a564c942c70fa4e44bcac9d668f2af05b4deb64b95e98a4e958a54ae369f618af18e579169f93a4ace456a4e8ca56255392652b2d55e3f54f451764652b63a8257c762717 (by decide +kernel))
       (chk 8 4 2 3 5 18 0x0a88a6abccf90c9c8e92763c0c13598c84ba4c47d4a87f3c8224fe3bcd42849d2566a4d497a3c9d9a15e47c9d471127f2a41e4fe9729d870f1274c61f1514e03fa048327c6f828f24ca849393a4f54254c940827d494a11bd028590b4ca541fb15b18714b89541a1c132971fd2727e424a893c2d0ead5789ea4e670ab5aa4a37a5c0ee1e3089e8fea1505494950212f0b2550eaf66c7c5095a0fe92a052a4381fd42988b12867efd0799fc2ca908fa79322bd4e92c9d8e50ca949c9d0a12545bafa4614e85932952a4de49d5a12afd43abe3e0fe77254285439ea6294877095a39fca990a9c2ae7a12a7d2bdfa54a4ac7057c94c3a3a832787c4c67a3e53913276a693a494b59ac3d5e20685b3d134dc9a8f22764289c3d8719 (by decide +kernel))
      )
     )
     (br 86
      (br 101
       (chk 9 4 3 2 5 21 0x03dc7fa7ea0a0e8d0ff4db4d43057a2a3dc4e870f14ea293398c64242af121979a6175234864f1d8089148d31544cd1253f891495214b8af53c9e0e34c8714f270990489f4fe35a628b6994e1327f29e4f077f9258795d525211ff314dc3fd16a7a4b3f0fe5891b232ac1fc73578af4b4892354e43c9e260fe37a1e97cc54720e8a90e5d92f6b25e4be0f33858a7494874ce32c713b4a662145334accc6429b2448706a4384b4333146abe0e0f69b50c49e628f8a7132af21ccd90c1dfe18e0d55e9985898c8433643258784d9214392e57d16329511f49d5e4d90e12e92c9c6f22c4ae9293a32af12129d163fa4e9b21c938388a9325049d8094e8fc9cd315f197f81272529d1f93c851987a7c2247b43d4e4192b4587b0ee27a321427b83a1e8b26483090c1d1945a344c60e41e26a6a3a2664af70838b68a4ca4a955787b4947f22d450eeff03b9bc8b83a16950f63a82cc1d4f130899ecde1fd2644dfef74d8f75152d4543de7e53c7c3dc7bcc46b4c89f9eeaf4592631d4f131ee49a4e4c93f87a2a24c9fd8c5b1de272548aa441e52928f74d93e23f2948493c9426d278384fc1d2563c8d9a1ee4fa7b3f4644492e296f743dac18e9126e4a93a7a8ca3f238e9ff030afcc4afa8e12f51cde9966cb4262538fb519ec8c4c84fe62a0a6ebf2183851d4d98ab3214ed4f47e162bc2a31f57cf61e1212552d3dd334dcc50392a2a04aabd3f3de62116c72aca7a184855ea73dd373d15e51ca3aa4ab7b8a963c9626f9 (by decide +kernel))
       (br 105
        (chk 8 3 2 2 5 16 0x01572b4dd2363a3e53c74116bd45d2e12b1f45d7622d3e63bfc25c1de6f217f823a6ea7c751f7ba6c50ca35e83c91f2b42c7b6391f45d4525d2aaf023cdaf74843591230a558e09990a9d7614e951f4bb12e4aaf536244c925e2457a9706f23ed69184952a95a428f52b1c4d98ea79384cc84c90a99092a8fa32bb035a2d7608d27aec8b4648326c915e952970bb1dc5f20e4317090a335b35858c55232672129f192332f45b1dfe2a5171451c53220e2e53893929252ec844c91e4890611e4cc85195e9e44857a0c6771bc9b4c85f31d4e14e4cd162e45cc792a555f07 (by decide +kernel))
        (br 99
         (chk 9 4 3 3 6 17 0x014e41c5c579ee4851e9b891a6418d16a51163caae2647445c4dfe1228b17d3f2650e22aff2965593d91a6e9792390c4ce34314e9f8f2264911c479959468991329d572715112b4dee31d5285354a3ca432b4f5fe23c872555e14928d153d89c64035908da4aa94af21c9bc9d1e4dc4de2eaed16270b2161747f43d3b1f4d62424a90f4ed257ba941fd4f938decd479274952312a448fea54f8790ee977f90b1c525244a181ac8cfe8ca165f1ee3fa3285a2e8f5794d4ad273fca2abd4e12c6f4ec6b12a18c921ec90a2e8aabc2bc4c91a2b3b22e4b53d91bfcff430be538184d7315286b1e453c85fe50ca54a89ec8d1514545692a5296ff89a343592a3f87f2ef2f66a762562945d90d744c51f172566f5792915d52ad7314dcae94537a9645d2fa492faa898d76b32d8983fc4d314be2b0b099c95154b496a1e5262b134c54511e98a55215281de46379fd0b29d5e4c4a786b50d4e3ea634b4edff19458464fa96c8c4845dac853e867f91a4acd08bcc5154952144cfe0f28b2243da56321e5212621fc4d1aa50309123ca947d8c952ff5d92345c8d11789a7622ca75788babcf62b9154aca0a929fae29da572d7fd0c1ec5b2555e9d9217faa40f653c8d5e12d2a8fa98d2d3b7fc650707 (by decide +kernel))
         (chk 8 5 3 2 6 18 0x11548421c9552891a2e271724a4757a438952471309e439254aa9c8f8babc5391e4a9374fc9714f215b4874d89514ebd29b178cbfc47a4a5782fa82af2168f4953223487a32af5384bd9a35a1e465fe97115136aca5f43aea3292a82af2461a84f38a9c7f99a4da3d1603ed2cfea1a5ea710e97143a592e48c7b3babc654b1a39fe8f12e478f22474357898c2e5a163454c63292a562e4c4914b5173fc4be2a9196b506421de2e9691f28f1726245cba49c8616af015cf28f25cfb190fa4588cc8d5e4ba6c0fa3ba347f4647b57936a75e890a2cb509750c6b23d16096cd11e4bcc5332d2464984bc8d2145cf4267234d94a43a9c4792153c4d257c83291a4a93243926af2469b0a74692d13353a7e8d9894d5c632ff5487d3360707 (by decide +kernel))
        )
       )
      )
      (br 101
       (br 140
        (chk 7 3 3 2 5 15 0x00e62545d9a48d539134daa49d095bfc8ac4eda41ccfa288198ea18eac483a1e15258c4d2112148d624b8de9527450a344693a874d54e12da3a76a6943214ac4ea1f3592abc9883cabc8b25c5392e9ba563c83fd35989c6429d4f88e92e98cd496a0e50c8422d5e87c4d522a606c3069c0a8aa692f44d212355208b49d9e83b0c9b1362748b43bfe064f55eb5 (by decide +kernel))
        (br 128
         (chk 8 3 3 3 5 14 0x095b3c4dc1c4d9054759e4c52b535ee83abc4c8711f49b5aaec83a7433d075a8af5093aa707d3f48d24e8fb3493a3e9d12741cfa1367d27a8d18692c1d4241d1f4953b210711dd3a50cd55e53810e713687d90a0e995da7c4888e9373f09fa1c7d8e93646a5c4b91e509123dc8b4ad86cf1862064f075a84cc75211dd570312712549e0e81454870ba42aac97509125d93548423c871ed5b4fd0b32c741e6ba8588740a427d26a53a26bb2ad32c7 (by decide +kernel))
         (br 146
          (chk 8 3 2 2 5 16 0x04fdef13156539871513150626a699a61c3d0323a28481839120811b5624493a55b34c381d449593b9092a1864a89f9f55e50be4a297698c860e8e848576a70f953c7caf8af2d5f295bde2641e2a20f7d3252381a6c4092e0ba8a92ea12664231298a74cd102649264f8ab2bd372b4a89faa30743d1520ea104f92281838a3cbe1eaf22450aac95638b513e4391e6783fa3c9925c9d5aa04c981c9c9784387d4c8959893aaf49e0e1074a93f272260a81863c0e3ad32262423b9373264f0744ca88ab059682050f7ba0a6d284afa68b69553119e5582e8eb4748c695791653a5482a2695a253a40ca8c1513098bdca76193626c9d82a26898eaa44d99a2d31d4495b4bd216191d244bb6792721d21638c312e57c742e93a914c47913e6392ecd0da4e8a93dca76199a89057a764e66a561f35 (by decide +kernel))
          (chk 9 4 3 3 5 18 0x013743a0e99061c4df29a98ea727431e26ab23ab516a214d343c7f03325c874cabd3e5483ecf4fd7c9271368585ac9d59a68cd27413f273fcfa2d48b66d36aa34c4e96a5949d91c9e7b211866687d3369a11669d349daa863a065a987279eca442d9a579225398631e4f2d12e13246abc9163917150c349c3d9691aaaaa60e1367f50d1524ea489921c9090eb12ac53e7e93d262a2bc9322e0e44b1c4e4c73e91f8a8af2ae7a24645a56af2adfaf922a29d3f08d49d5ec3969faaaa3aa989a8427a50b3d6224f0f08153a9e37c15230fa90a6af957812f3d87abd9a33c19c8781aecaf7f84b52250ac49482d705506571f48e7a27b4512b2664ea11458fd565a14e9d15d9ea834590abc2852d63a3e15e93a833d2849691aa990bfc4d8a7c9d0b57b360e1f4c726d2b09126c8796a433f049a848b589530712d50a7a25b4924f3d1aabc4851f524176999ea6c4cc2d5e54814f1f9ca82af7ebe6269503fcf9484fa9f0a74853f9e83b27e9e4ac9b25e167fa555e1329f21e951f57614f42d5e4da567fa548954843a4264885be5216689f19ac722d424e89d0996964291b4c96a532704eeb32d51d4f4cc2d2aaf11a538a71234fd334d8af69a16957c84ca9c2bd2ad34cd0b90aec4852796a5e30c91a68ff26d123fc63a4e1d53b48d2742d5f2d4aaa60e1f2a722c50838a4291a64911424dcf443d42fd7c88d1d47f5496d49c1764e8d21d0b136548ba9180f51b5f9ea167ebe52aaf0ee2bc44b0dee53aac2bc235f27ea9d2a574fabb090a4693a6441d1a3a90ea12555e1129929d561424695ea71fe9954b1e2731 (by decide +kernel))
         )
        )
       )
       (chk 9 5 3 3 5 19 0x00f752852bdca344cf611e4ea8d139592b4dc7f8db0c2950e476421ad4647626bb08cc748651626b5052a0e2965e870a57ea3a98c4c8988d5a87d52c85768b33c5094a4d48bcc4a541d3a237373f96a21c3ec74224da3e91f90a0e9912121cfaa55da7c2270711aff08d4d8da89b24a5052a34d3464fda2a4b1714a14a8d3f53d3fe63355da541f41f51e3887d7e8db2b44c8283ebf54340a6a908dabb0e2ab4c8ab9fa38835bf4fa57cac8b2ad42428499133dcda3d916908ab509131d0ce578f67b9167d142938bb2acaf22e26fd52836d0d3549d191311f62644d3157a4efd4ab1c33d2345ea27b93a0c349d4751046d35213f52751abd13274f79589590638b1c95a0e7bb0d133d9154c45263e5465698a429bb3e36454f741c97236242551f55e2431f4ac854dd464bb3d3613a7b92ec355815f1f9191547a0531036a6cfa1ecca991021fcfa9715e2429b8f835d3d377f91789a345248c93667b1824a349757c1d764851731c3586b4086b5d91b6789bb3d46ff1074788e468f745d074bd2b3e8a39891333ce2af0d61fe98c860e26f1b679ee9b45891a268d9c446e7a7ea6a411164648d7f8bb4da6a6911f31c2fa2ebb52d5e4e88d3f53545d1611acf8dcc43090a4c446c4d1b9ea4e8c9f52abd (by decide +kernel))
      )
     )
    )
   )
  )

private lemma closed_2_2 : ClosedState 218 (rootR 2 2, rootB 2 2) :=
  (br 89
   (br 105
    (chk 9 3 2 2 5 16 0x00ab5b84e93f05928fa5f933270a193baba1c52ade3a14a4394252d3d485331d4668e2824953252c764ecf0529134114241a529909d3db07256784c94244b3d562948908f25c89afc956f1f2ae9f8a0d5e8e2ae4e5051f4fd275bc8c59c948a18eace872dd2b08f8992a253674acb094245c4c7b99b1e7e1971d4c4a6d249510153d135f8b399d0167a644754d1ed1e4d5495f91d67cce4e4153b272938eecf25c4a90651d7e4b95e1dc3e92abf44cafaea64c72de3f0b02b64ea307f22676938de40a549fa8e93a531321c133393395abf8594e2062fa9292afd3e23d772d6a59421ed3b1917695957294a12763f0b67bec2434724292a66a4aed2b9489d12522d525095a4eca56e0ad255323fb2c8b1321f4b18f2486029908b4aa949d9588b1f4afc94448fa39a6576cf1369293a509ec4e9164b99222d5a52ade462553f29a93a1c8b1faaea652b10e7d88f33e6644d3115a64cfd332d127325f699850dc532544af5353f95ca61707 (by decide +kernel))
    (br 125
     (br 145
      (chk 5 3 2 2 5 10 0x040d3b19ac32271747c239fa465164d9473f89a88358a549f20e9b24c255fa4da6576cf29327 (by decide +kernel))
      (chk 9 4 3 3 6 18 0x00954ba763dcfc0f361569599c9022b5714d54d4ae32564a512b191598992a3d913adcb4ada7e9dcd427234cecc92ad2b318fb1ca4992569394c43da9aad6392d4fd4d526572726a4d58e2fb3f05fdb4cb4ecd465d36329391f2b2a597f3518e4ed766212aa6b1e570f2626394d4b64e41c1c26d760952648f9aa7298aec9d8f93112a459574ec661e0bbaba7f1f2630f95b3c4953e9da1646c2169746d474acfd13495030ad85a9213f9ddae324d636a394989c9c3f52d4f5479f8b142c9da489b92c1d7e051e06ad56d3155c7ca3cfc9aa4ea487b193b6ce67e2553f1be570b13b589422554a4cd930763824ca751e364952e5498f0744d8628e4f8a55d94d95c643fa670708fa7ea52647d5d89d95a730b67ca4568a521e5a3e8b1cfc52a92a3a9e3f9532d466ea92885204324ab238fe9524a4aab487a5a2ae563fa6240a859a1024287f23f253ca9483162a72a441a52a121e14f0f4acbb20c8e0c5521ecfe9505da3e929293f4a63e0f230a3ca141885a3e1e87a58408fa4594fad8c94aa4a41927539bc649064397ca0a4a1eeb698c7d4626b1901e93a55a38ff251333103ca367f42d294a8fd1f532c94b428f274664a0f6a89fd0b0793990f194aab42c52e5186315346c8e3f864c1cc6871e52a42c92a1c7d4caec51d1f43ce620483903414b9460fab1265769f5f83fa9c4c61e044cd54e40c3d3acd12587afca3a1e56e369f6186193f589fcaba9a46427557a595758e8ea8cd64a284a5266630f14a4c61f2b2529aa4a87a7c1352ea55620733f87341a544b4e679528fd1f5254c532bb678585192a55a4fca9649762b68325087b0a8258541254a963892a94bf5d94f2d28a516d696ca62717 (by decide +kernel))
     )
     (br 103
      (br 133
       (chk 9 3 2 4 6 15 0x02142062e49c813e90e12b8ba0d0a45a8c526669b09b0ae868384a57749404834391713481257010814cd2b8ba0d4625a3ea042065a3ed2562a5256938a507f20d4a57aec5d95f2b8ba722043f88657902832fc793e87f2fc834053948d2b4588fa03354653187a5408b514291748d3953d161843c96539b6896b350210a6720e8b8deaf0858ba8c7f22e8b418449025d29444a1602045808b141d748ca05293e92d1029694b1704f3f8f27d22d2aa1256057cad3930ccf572de7e2b6398f89c9f64e0a344ccd272be2e55cc322d330da465519aa631705f52e2eb71394fd35a7a57278e88b045abb434ae6a98c5cb787a7443a4e13f8ba4693c052b9a9871173f286524fc7d98843880c0c8342cfc4fd354cd4fb3a2ca326b1749e3a2571721d0710e95a0e8ba46bb22e43a8d2796810f3f7ed654b0f24a9f51d579614c47d20c812253a99 (by decide +kernel))
       (chk 9 4 2 3 5 18 0x00bb4dccc99a4f290b7879369993d5047f5164e2869b5d86191743203272de93232960a51ed2a44932bb177297e96f17129afa962bd459194d504aaa764f2b0874954244926134499f5321512d943251422c9026f112990f6919267d4e8329e4892048ba46951b423c81928ad9ed2b3791761a744f9354848111d1bc87a7a728b50912494cb4e48f4a53a558c88ca829cd5d2741c5187d5892a4e8ada3f8314352a1f4b9ac5c4f549b1a762c7174cc994ed769cca432912418791c8a1a3e41afc8724f01224a34c82fa767949ca34e83e90e5958c75fa27e28e4a07933b0c7d1bcabc953a1f4cb26b255888b2764ec95431d1255067f2941c4d52526a37c753a495354052a17c7d1bd29508675283e88f53d0752ced0610f528f73b5d97d51d074d54f4f8a1c85290f250913351bc44a9557171574ee7e13b8cdd53f2762ea3a0f2327e11db9a1ea393a5293e91c5eb65599617f3b32cab92c9cfe11e4490e0db1d0da6522516a5092a048f24c7b2d94123a23ec7255245f3784751748cb2690e62da0437a25169d051c963a4ea856f03 (by decide +kernel))
      )
      (chk 8 5 2 3 5 18 0x10f4ac1fd073e8899f52743cec12633c94f64da76b72be2de4eab1769988e2a3833f8a39382a9523fa86bb0a89acfe54ced0e21e47cec872256e29f1f49c7f2a4a510a44a8c878fa378fe3ca54f65bd334d52547c4ad047b29e999bd571723aa194993894a6a5fd6c8f252a5a669ad0e2e8fc2c3f8f6478872dc90a9492a26a923e1e11f2983b0c42c4153a4c952c318a548ad2a4de4c92aab09a93a9ca42512ad25919273160a27a9d619329f28e9aa1691a4e5350561ade1e438ab16e85c3d8e12e90a746195e9daa463a427f2432709fa4a4293adc46d254f892a7c979d93254834a74996184ea156f2909d22c54c861e1fa54b0c4a9bd2e0973ea7642b153e27cfd293134ecfe43c9714761c0d6e28a9e9f4a714f4f53e53a027f2430f938813f49549c9957c8c4b895a469746cde3f8c3578af4cc2e0ecb (by decide +kernel))
     )
    )
   )
   (br 139
    (br 103
     (chk 9 3 2 2 6 19 0x008f31a2c97097c766a852332112b405168d0857d93a51a8623a85c7c2987f66bed8eab09aa7c4f92e4ea0df608385a465f5584747d45c2d2320546b12567b830d072b10620d468e8f71f8595d2052d4860eaf051c0c7b4ee3e47a0e91902b713350d4f45a4e0dc952dc81404a5a671d5191d121a1a4a9a9358e83ea0d254a4990fe954891d1f54643d1d1f491509192b735204319c53e0479a63a2527148a756e8b12a41919244fd45851d3c29e9145a3c87a3b43122419464cc7e6a26aa0d3d3347cde11e8b0e237a74832856eab81885a07350814ca8c16432a6a2ac05163a890a4b0f4052d40853d5b2160699cd53ea1618732ac1cc8b81a8e3f92e9104bcd632a088b13a45932488feab928a1a2e630f10f5593f31903204958c887aadfa9f7dafc0e68358a4631c8f1fb070818798efb6196e2a661c3c8348d5651a9c4a88b039cd51f4dd331fa318e63fcb4ba7fa547d5884ac0c2ea76b14f8955184592a41aac7d28c9aa7d32bb (by decide +kernel))
     (br 93
      (chk 8 3 3 2 6 15 0x0478e29f2a48308d8ed3efb11a3891e449f62669a9ad3128c8922651bed5252a9c12b51bfc87418a914aa37d82448b3592d44d6d3f899212251322e0e47841cac8ea4a8fa4252c0c50d0e23d9a4b962495311bd464dd2d4954afb1fe2868f96e6b5283f90643bec8d9f91f130ff6691a4192d5890390a2707568870975acba988874c54afb23e7da62ff4a896a43072429ac7d3128c6691a618a9829065353151cac399229a9864a88d1bd464f94afb25a9ba5225a90c1ca37fc4d4ec708762a2627c27c7d3ca5c878194314e4fcfc5693e4594e98a4a96c1c2c68651a5a7fa5df6bf (by decide +kernel))
      (br 97
       (chk 8 5 2 2 7 15 0x04cc5752d7b8a513f90a528ea5af725aff50c4c5493e4b8c7294974c5432b035abc9725a95a62a17fc1c4b86b1fcf74f92b1123ea7d461564197cff18f2b087548f6528a920d314bc3c359ee9f50bec89a0e14b2965651a0699a85fe7d9568f12b1348f4fe9a31d9a908af31e2648c224972169b2b5189fd3d2b524cd4d4a34c63611d4d662a5bfd3f25e52a5a94d3c1ec7fa5a669fac292957137b89794a919072b044a34816388d5488d2248151b242049faa4a59292f8c84feba46a8ea998c3c26b3135854cc458d2f9f91b3528a9f8ff2324a8126a92902a57ba7df615196cac96c6d3125efb83a9c3ed4e28d0b22d33143433fc14e818792f28d3efb4b8559469d2841c53a508fa42a7c4589f8dbfc274999abee620ea8ed0c8f2047d1fe534f74fd1340a84fb3d845ccc98c6c81bee0ebf (by decide +kernel))
       (chk 9 4 3 2 4 16 0x0b74d43193e1a5294fd6ea7a5c2868f47e0623ef725a90a523dd0b47d5aa520e269894e13e40a624d4245923d96f312043ea5e1689bdc3198a1231d1f4ad7bc0d7e91a8c1b441d341b6531b98a0689818b4f295ee97a87131131f2fd3129d8e91aac4f87b21cff21627ce241d1a73162668fe478e6439fe635681ec6354d6273538568ad47cb5298982547f47ab4508a1cc43dca52d56bdc56a6a3dac439873225eea723229d1294c4d06142a908311c3ca5cde449316494d7f9294c444a832d2332552ab4448de40840cb52e112ad2148120cf6a7519350de468f7989034b9314486f5193149529a1ab4224bea10de4954111deea519f14a4b92244d8ce62c50693a9c96a4a53992a09292ef2d50d4b13559354c525244a389abf4e631ac4c911b3d9fe25c7b31919324631bce6ad1922b481244c921ce6a725e464f739a6a9f0752b52e83c0ca3c4c284e6a18252a0a548b246c6730c722c8f1fe1e93a374398aac7e98a4092e25c99255312053e3fc4f92a3f9ed5a132cd64a8d7efb (by decide +kernel))
      )
     )
    )
    (br 84
     (br 125
      (chk 8 3 3 2 5 16 0x09b2164393e27cad8ca524d54ec510b44d3549848c7b9fac494ab49fc3d4e4a43692a81ab5234b929479292b43aac4a34fb2c12ef727e6a91aac8191b42d0e12e3254e4d9432911348e7f2d49481a5a9f7b895a8d137f814f3f2265f3113f5392f1925f2b04e8db3f0daa8cc54e50c961ec30b14f91e8592d48c91c64146a78d90e9ecd451cadfe27e3e21d0b87aec4a93e588a5a1ca32c63210e56abb318789fcb6260439467334eb29fc7d27058a5c9fa6ca3b891e9d8ac986a1a933f4c50e55cb428c877e8a4a44bb9691b35021e7ebb96a1e10e5156963198589f89fab6a1a465a47d4356c2c4fd43295fa56c643dcb1859870720f3d44e5251d134f64ac7 (by decide +kernel))
      (br 97
       (chk 9 5 3 3 6 17 0x091bdc87a32ff1194851b12e837fcac1263abfd5e24651c84877bc4c87a462a32b9693798897216521ac21eba459dd3d90c1c23aff20e36858891bc8d20a85a0dee09d23662f748c475257bcfc4991646c861e1647b8188e8d6ff10b988f644a26f72420f644cc48ea4a44cfd21235ee81c3cfe20e7124683a043d86b83a2c8383a934ee992355e1c48384595f079588981c143fe4223489819ac1d4ee44a8d3e41492a1e20e424c63af728d2ecb1fe919124b9031212fa6e41506ff2428cc3e5615eff41490a1e3dd5f2308143e32898988d12b5862691cb44fd2baccc489a7a96a7e22ca44f53a1d4594a51b211292053a32c960ea111d81834cee27c149b9ac8e8511d52120d054fe564fe26c7036cac4f828449fb2b47546977f83d8da4720c89091a5f2b3249e3aa5c48e0a4b6429f21e0e4fc9d9464492e4844c67f0b27ea5bfe6e22492cfc9fc8e271d0ee4751b21efe988979b52383a7dee9b09fc749f2266691a3627e43c75298992b18a5091b211214d646274854cca6bdc42a8e6221489204970c69f9ed431d13553dee2346520489215469fc6c29a4bcad6551c641053da848d2667e44c4dfe1044d6466b12f2165699cc49789acc63689a46f7879334ac95b1489234a1256989216289f50ca489a4295cbc314a19692b2bd3390a3698bfc98a4a50a5e8792b27cbb90c8e0ea7 (by decide +kernel))
       (chk 9 4 3 2 6 21 0x024685a26c53fc4853d62c1c7fa7c28e063dc891cd0785846c2c85a4ca389956c72064b45594644a7a97a631d485ee8da468993e27a674fc95a6a9ea5ef78788789f56a360ecb0cb2248f639a68faec85a068992307521cde4dc1c9f62817d263dd742f894c84b14148d83a7c8f20a7b90f56a5d9641c7fa0e82856bfd2f89d755e5582266e46bfd071052546b44d0721dfed35d84a53b90922d312f46d217f92183891a3b3f23e2648c589ef351ff2187a0a27a3d9127bc3d074149fc4eba81b2d6e8b0979be0e4a48980a33f50cf6f722e0690ab5055b84bd3749d6e4fc0d1348c8ea5ea18b72ae0691c3d310914a4ad2256e2dd5e2246d4f9034ed293592198c1d964fc4dd2b3791e9da5e8f92f52c0c9f94b131138ea5e819424bd5b0f10334d2ba686d82895a26ad4f6529dc1d8e196224a563c0c4da522b51643c1d77250a37f823e2697a5282adc3190fa682fa9aa7cc4898d84d4c66b5352b4fcb191840a2546256630c73f8988da4f2323c8982bfc9084fc158a9892f121114e2c52dd3149652236c54c5277f91b25d054a45352962cae470765827c9b90c8c46cafc84d648c89829058994620c89254a311f829464a9133344d8eff21d7648c972245bc4c2bc56a4244cbc3165650c8d264c51b47d292465690694c856e26c8b48446aed0f0769a9c12247bdd963fd0b0e24c46b3a84591e4d1ecca4151acb2555e14e4d2748f58835cacff40c953dc38a1e7f9210e243cff42c7f9fa53317b88791d0b4aa264ec9f28a89a6e93a76ff35835a5c9f81b2d5a036dedfe8727c8590b47ab4a702ba3c48cd651a269fa9dfe3fd0b24e0e4fb2d7699 (by decide +kernel))
      )
     )
     (br 144
      (br 131
       (chk 9 4 4 4 5 18 0x015a5392540d3e0de4d90e9724cff5051a1622b4b19995f2f13e5689f57c8c95bfe4e27c9d21e4bd234a516a713e4d9294590e49ab58a29d1b25c27d3a58906568a0ab48394a2caa98b035bb2c5f85795558c9cb74cd96cf202252a14bd7e51ccb4ad2333d5e15e254972bc50a524ca2e5e930995f824ee2bf45bfc2652e5395f2356845ab54a4948094e528752947156a2ca15bb4c13e7d4d897a84a504d9174b7fab44bca11c52556adda65c4b8a6c45ca6262c44f98c4ac144cc62d4d3e5bca596c713e4d85790eb8a7d0f9e94e204458f627c7b22d294c5961c51350cbf3591e4dadc429064699e40a56a74e92b23699a7c8b1a634ca795cbc29d9e4fc8c27f1b48d3e9991626eafa1c146691a4e916c2ca542046abd16a127ca74c857d43469324296ea120267906206919f53e9b09f1e6bec52932952b0c26e89b4d1b4fd3d4ad414ca665380c3715694ad34592b4cd8e2351b2dd3e266d329c659364994acf030ab4b129516b71323e94ec39494334cb73160a13e7d13e49a6c262954db3c4db0c4a8fa568995794ed32064f962b711612aae8da995059e61d0c34d2e414a5458a54fb1646bb (by decide +kernel))
       (chk 9 4 3 4 6 25 0x0b58a597a2c7f95b9a857e629fa5ebf294a72ada62c4a55d86394f3967997332ae97ced2b09b29d865d96e1328b65c8c34d2b7fc9d431564a93e5897e5b8d32ddfe4acb734d9e1eec52dc539fed314e62aee7e3fc5f94ea7a56d393845b3c67b4cc32de8615e7ba7c952c4bb045b2ca74e9eeb709f61a845d8a730deec550e470505ba2d3a5295a14ecb34c6693a4fb0e4612faadc65631a96a2e771913f2de0a2c69cb1d330c72ed2a20a99506764066652b4dff1f26e0a79193698cdd3e6597e1164a9624c8b727643a7c952669ecb09b2659650862af7234d531264a54fb0c9d976619329aafdfe13232d769f2bcc3132439421ec774aafcb769c6c162930b12b516b712aab09d2653ba19434ed2acf0da24e6224e9f22cb7918b74645796246a559eff65871264ab17e7ba7c4e93b4fd234fb143fd7ea14ac2866ea523c91a62529ee67a9c4ed42c76197327b2b46cc30c35396e62c8d770f069936c724d5a13658bfd0f27d7624ed35042c57634c63465164d926ff5f87ba2d252856e2ec93adc99658b713a8eafccb4ad8609b4955a55b1c3b93627c8769aec92adc4dd1d4d91ec352820d9a8e94ab1232c32dc4f89f33532509620ab9c9bc38a6450b0c3dcfe389fe8c9a65ba2d3a29f2f4cd2725e4c942a7d0e3abf1272653a8e830d3335465275587f23b2746562468875d845a756ecb6784d942c332c49d414d456a6a9e956a09869765c3cf708b12961b159641942b716765b3e470318618d6e53976638c3314b731c5bceeb612d50bdd5b94821cab69a86c72ec2dcd35094ec38e832e3250852d84a169869aecb1294af4a98e62bfe7e032ecf3b5b94eff0b7314af2aca16194ef71a67ba564713 (by decide +kernel))
      )
      (br 74
       (br 99
        (chk 8 4 3 2 5 17 0x052a6cd31a72f266698a796a029aa061a753282a399f0321e5240e5e5587fab4b1252bb9dc7c0b16590651ced1625a10ab4a325a56ac5f65392547c9295aa1893a7efd4956552a6afb94a5f191438c9065d926818569633b658ab232cb97c3c819a64b496cec50a5e871f7197f92f14a57a4e5223e97a9557130ab939034d9a646c14294ab23e5a58a1e9a843ab49b2ec87aac176a5324813fd274d88f993312630749c9591e37a4f295685f5091f26b1923f2949d49589cc4389c9ec938f7291d55ad30aca773f56cab968569773f8ca531305da3662409122b4f652897224a555a8df622c66a5aa32ec3fd16438faa51294b5f64d97e89aac2cb27988872ae5a8c92b54c1690ea9cfc3c8c2a528b3194ab424c6f1cd2b25ccf96a1e3eac6670b (by decide +kernel))
        (chk 9 4 2 3 5 19 0x044c89b2e5681bdd0f098c2d1f7ba0e4f8f7819fe21687cc543083ca5ee4f89f879ff0365ab414f197f8ff8787fa7e460f64da7d2b83ac412795a328f27d96232939430342c31bdd560a1878a741e566345865c0c8b3f84e83a9352e1ac591f5172b4db3c48c4dcad3e47865c151923d2b7f89b41d2b8f84650696ac409996a52929a72383a02133392242665b2385a0a0b1b7a6e4bc8d197fa6d9e09f91a324eccf23cb3bfe56cb8790b46c85a464bc3c23efb264ff6793e81a6e6a132828ff83cacd353aec7b828e1612324e0ebb0a34cc2d3653b3c10646a470f4650b679232526793285cc60ecb12697852a661667b4e56af06997651bee321317dcbd3b87834c939fbecf73fe360d397a16ad4d450e5e9482ae9f23eb22e9febb1cc1cc67abaaca38f8ab4ec26501519570b93869a1cff49d298cb3c47d2767a764d6320fb191a71f4a61622dfe970a0ab4a19283f49b4f93b5dac43dcfb4990ead28420d5ac994c1e06bf (by decide +kernel))
       )
       (br 99
        (br 137
         (chk 8 3 4 2 7 16 0x031448a9c4788b4956e22d2f438792dd36ad09788ebde7e9b5b8b73251d122ff4bd5b5691f4bd465384dc75414bd56894a45b55a4ec872ad271424fd0faecbdfa27f0b0a4bf4ad7fcbe32a093f2b47da1c9f9491b6b256d5640c2d2f01e55d2048faccfd2f859ff3b9687f42cb7122d308b4cda623c45ced8649a849b8819d90e9b1a6a70244ba3c915424d94eab8e903169505ee16928d754155c764a12b47c9b4bd250c5c29048fc892f8ca5a6d1033eca753eee3ed2496a8652a503a8c52b74129e5f7128297b0e5a3fcb70a77fa44b1136a18288b5c4c31334695a5894b59858b8aba959872d9da4a25f4915e9319615b4151553295164d94992adca129c4bd3650b0e5307 (by decide +kernel))
         (br 133
          (chk 8 4 3 2 5 16 0x098ab4b123ca18ff50d5a5c543479310ad69cdd435f9373fcf74dc750714240d2f0a39ba1d5a3fc95a6e9f8ff4ac974fd3745ab4ab4d87b2ad3f1494653f49cf65590ead1352052ea11eeb15f84b91243936ad1ee43a5eab20647ac59617e5152f56949529432983ccc4b897409990d39fab71f0714de3e93a57311224792e266a1cfd0f290cbb8c655a21c21d5d4b66ead528159669c65665c3d29267270a121ce64494b1f5589705945a842e3291fe6e398f68cab49491ecb588a514a4bcdc0ba65a457e56c9c5d95b19046cd48157eb71f51bec5b894a8cb29e48923af7528cf224974dd3f29495a6e3891d80a6c52a868f14afb41d42c3 (by decide +kernel))
          (chk 9 4 4 3 6 18 0x02860227f014d8a59accc4c4cf415a72b0f73b097d0d365d92f25ebf69852c9752a6c146a54daecb12b65649c894acb165858ca395a864ec7b32ca569d3c0a28129c26c834fd9ea195b0e32ff20a9d86291abb1314ed5a579335094a3154119e9891a52ccd767d20aa77fc7c50d259485696e3d9774d14a698ff4bd5b2b0b728c874893e4ba5e58b2c10ead284813eafc14b4d978a5224a1204fa9b8e82fcb13ebfd054d529494b733cab8f825e44946a58ecad3761c0c27e45a6aa724e56314b12b424e7b2355a15b2b4f92624d6253bfd960f2bf23c7b4aca515a8ea6a9297ebb18a4bc8d568bca7d62cb1062669aa574d65aae06135416567ba9c8f61c3c938939369f24c35a62b79284f4faff33ca72dd29056cbd6f256993b33c52856a0c9b4ee56ff50d76142569962b53725056adc9316eb10daa52864b29818a112b192958fa44a6e5e4acd34a5432561c1c5f8aed64b19689da8ccd2fc4b52bb8946ad14a5393e56946b18c85f93e5895b1949e1e2fd3d2c41624d94b534b4cf83946439571f1421f4854d562518a32c48f2852529d4a56c6652fb (by decide +kernel))
         )
        )
        (br 129
         (br 103
          (chk 8 3 3 3 6 17 0x03ca749908c9f53a4ca04a1a2c9aa161fc731ec63232714e8f71f67b8499ee8b3b90642cde0df578fa752706f4d63a94a3e9391d495430db270da3bc7ce2995faac4f823b594fafd32bb11651832cb238865c75074651e44a2d1f156859166f4eadc4a5164748f96f294648141a925244ccd4b72064a49c48d2b9ec1449e472921e919439ac942749f2ca6b1d0833ec8f4e9464fa4f1965ac42ba80cbd253b9f62729da6655d399a87721e871d2031f1169993e948fb190fb2728650d39c4a764bd321163b92e5d1949d9ac94535358c91620b514653992a057e4189d1545d164ab28c4284f9dc963ea0e43a0d62204a32ad6ea125e7da0e12e835896ea5 (by decide +kernel))
          (chk 9 3 3 2 5 17 0x023f1d4a59297a5c325ee9f09b14f8ec2dee91a1e4bc97c3ca34753e116a35049f465fe23c9f23a8ca4eff07ede4fa7dc8c26d510b21fc8b7dca53f0758b2c1dc4391e92a242b63a9286f0f32f4f61e970fba6a7c59d2e62c8d96ab08eb2cfb4969a91a26508a38fb1b52ecb2861e09751a5e4f9432b4dc4cc4c494fb8da3a23a94a6e26f7050c4d1e285f70f09f4d913286530752b0c27d964153546d1d4649b1194747b4f91d36a3cad29426b1d4653765a1c977fa3e27cb12b432d3e5298a56c8d3b83aec1a71326ca1a6a9791e58b2e3a9b8a4a6e9eb2e4683827ecb97c4c08f9ccfca58990fa1c752723b23036c4da71fa082962623f138ea4659d1f50e5ed32469795f4bd365588b4e89725e8ba18b12749747b2e4a44c9f4bd4208d4652962891a04476ba712253acb0c59f862bdd2f4d9471309d3165292c1c4f84b1b49f4ea0e8f1354a58aa50a30674490a51a05298989ea52f783a8586b724a8f8c54d9251fc8724ccb11d416268da3294a4a38a2c6291ec34e90a2653b5d845a7c8321c45906c90c64c9ee4bd0e932829291e4a52243a3eb75689a9965ba8693cbcff4eca7a924ccc394c2c27deea190e50e161ef3b22d6e1029acf5437f85bb2e5e13b4be6a4da85871d24a938814a47dcd5425246d42cff56963191364bcb7699f71f4b8369165b96369c9422d5a3ec879d9334bd3b525254f87ddc5334954247d252856e0a18d8da629329f61ca60ebf (by decide +kernel))
         )
         (chk 8 5 3 3 5 16 0x017e48e3a8c88ea64c521f3b658bf8d93123a8dccd23465862c4569630f23a8caec31a9f1b2ce3dabd2728c335314161e3141ad4e991e5235d95e5354a31546106af2eca34bb0e56ff1230bf2aca726da71f8085fb0e3613b3166ec347e1e055c755a2464b913054d4a562b4d1b95bdc28d1f061926a7244e2a4cbd7e1765897e30e63357f8c32c4bb28c4b461cfd339781c4bb2d27e4092e9d5f9762fc99b3cbb58cd5278c88da3258cd429d860a521498a754ec313148a821b498a4e9d53afc999564b962cb3166b2f87bec98a464b8c525e8da6693ab4178cd4be8e82abc999674be4a91a1e93ac5967b9f6294af47c22caf92a6d2748d9e4f43f53333d9a912467ea641b465a249182b14a519e919fa47ac57707 (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

private lemma closed_2_3 : ClosedState 218 (rootR 2 3, rootB 2 3) :=
  (br 125
   (br 152
    (chk 8 4 3 2 5 18 0x021f7d4a58656c952d44d0b09c9b6b211ead528a69930b4f51315a89c9454a170f51e5228a569525764b0744d0b91b1c2470743c56a5b0b6396a5fcac11e42cd323436d962694a9a1164f90e5591e6d5288d34c834aab49694aa96399e5a8a915296d1ca50fe8791a214894f95296a9d86274ad54d4d3347d14389a4e15a95a2a9a968d328d3f47324519928da5ac35fc5c27b2927d86639176681258ba368908987cf53ec30235131761a7ac726c45d8ecd2d54e09ea8652c331d960774ec5d0b26c224858bb0c61b357f35 (by decide +kernel))
    (chk 9 5 3 3 5 20 0x01ec9b4f826cbe871369f54b1418b1748d379690b26c7f4de5223c9b0d64d91e1429b4f89b47d0ead92b1c9293626e3e87aac83b3d0125e5f94e2069f84faf68a9a94b2f17d5b66b170bd4ee7a8bc8d8a13b2769ea9e55cfd5220e4ba447b2057a27ebd4e6468db148da843169e53c5e5a11a9f4d4a3cb48da729a863aa53587cf4a59484b67ec52fc18ab2a7e07070a14f8915fa860fea927e8f1728ec70895297f390c78882058aa52d496a9c5253e40afe2f4543e4a46c5e84fcd5255289d5084093f354e5455f9254d54f1748e02c312526d358197a0cf4da872515b2d4d64612eab33c14e7126d8f2509b23cab0f637c8d8ead8886392d5fa84a70ee5391e2c7355faac29c9792a5a26aa8a73254b542c324a17e3fc9487a1ab62e15b2d85b3429a51856c954ac5202bd8ba0e0c54b91f2d858a289f89fa6b4c51aac81928d34fcab96a5266c5d0717a4d84b8de5195649a4451a6e5b0b5fa464fc2a5229c9430b0a3cfca3a86931715204492e9d2866a3ea7c5493f4fd1c2aca750e7f392c69c835a7d4e50a962f2526a2c7079e94b2912324aa528427d4aa7145adafe2f0161807f9f91e9196c2d0365c9c2a67e5293f12551d3d9faad8e2a69dcb54740c92b1d8618eab30d475e861956548c71439fce54e5758a0a72ad233f5f8ab156639a73f08f63a94a956c94b0863d86e2156c70ab2c522bf12740b0e732d8b85f58e20455942c72f4a915644a2e549265e8cb4399a4dab67e13956436d858ead0dec552cb61631c51d8e61c965213953cfc9b2f4949432a64a4fc6f2ae7a4fd4396b1e4713 (by decide +kernel))
   )
   (br 131
    (br 97
     (chk 8 4 2 2 6 18 0x01432d495110a2abc9b2268dadcceaa6624f52946c32a8e45cb54225c9929c9ea847d92be410ba3a847d418a11f61f21050ade4b03049d1ba6aa69da8ea288b2d4fb317c8a3aaaf99288789693a91458c6f9509311431b23698c853e0e25bc942369296f294fa86065eafc4b5315485390243a74a510e21c299ed2e42aa5924bd310a798be461e3645a5f2187832c7b37863979372d22d224c417e508faa2cee4af90a6d6c9baca632114b232769894d4c53d90c6d3e13744e228da7e9126c5164e9689b49e424163691a7ca2a5e91a9c5493e4b94e97c3d7a11a5ba7ca509da465f3d030af53e4cd2fa6a7b212ae4ed45409163e84fc45232581b140c540c965e1f46927d275140b781b2d4327cbca6c8ca79082049b90b148d94191a5ea75e891a9248a6d8f01 (by decide +kernel))
     (chk 9 4 2 3 7 17 0x09fa02a1abebf0bd48a0263add2321c24688ab53e5b92615aa2889ca59a90adc24b2916e93c4522931228085ba369292b2912b11406769b5f9111432767c0c24e765b8932de5e25f032a416e5895b2f08792c4606914ed2b9384cc8326d22b70ad1294c55b335bbe45692544426e8b295bc0c47d6f274ad9a2a73119e4398b3b0a9a2d6ec7484544a949d9f2b57854d7c27f5351e62a28919289eab41bec63e4a9a3c95274cc90cb62203794554eaa5945ab4a113348cc490c3cc794adc87abe21ec75b8af43a573b89b2c989124894210249922a1095ad5f26392b314d849d63330556bb2b33652334999692d48a8453d2b5786d5a96e5498f316582a72157a2c910fa48a92bd1169504869e99d566294a5a26c8751457a652a26caf54b2c22c3fa6536c7568ad2568b0fabf0a999b2d8b0b2464399e0dea9206bf10b5e8f65f96e92ab42a56e85926cb25e7ca9c9799e9b21692a8253cae4e1f298b2d29045a4b4994a62ad2be94a9c94a84285968705e9f499569624396e0aa88dacaaf3f526669196c2c9b0a72f4b7496bf238980d72737a5c9b29c4c56e49e06246a9a429589985cc58e12918662c74aab54ad3 (by decide +kernel))
    )
    (br 101
     (br 128
      (chk 8 3 2 2 5 18 0x12b50c4d9424c926a9a26999a66296ea1a6b310c3828ad4bd2b8ea5c26c98936b78e93534cb77fcfc2de76a18af95b3c4b9224c9369a91e26c8f3b840a6c4bc9d3561821ebe3790647a24975349126c23c714e95a4da2d6e23cb711d4ac912b52f4d127b9a573f978c309723c7d5a922519425bc759f03131486264c63e22695bfc245a64daac225422255ab78ea0a0ab8f91e27e98a25431d9a8205424c8b756a265ec7 (by decide +kernel))
      (br 137
       (chk 9 4 4 2 6 19 0x02b5214ac2ab295098a9599af90f6a3821d41b6956c94e4a9cac266da6696f477c8f9574ad4ae53312be1925593345057e5676a39327d2b5f2a097d2be9ca565695d2ba61d5d434e6a61793f92a4c9570f4ac4ab26820a9284996192b5f2b68e126619570f3252b51e76f99895f2ad4747c629525689cbfc4495ab712a6295a9f952ab8fbe6224ac5ad4729d265ad5609b3ea858614345ab56ef994cf40faadaa8a9a39632773916a579525bd1d2b0914f6be2568e2acaf2fe76ad7c826cfa558a9568b595245ab56ef994c9436a1642d52564c72a4486aaff04cb1ca999c2d5a2a4952b4896486d15a50bfd0b9c96d3150b959594ed39266aeaa6a1a730b0ab85cac4f6574198a532d20628f6d486ae47d52224a94854257d2116943ca730cf688aa67a0b23e9435f16e24d450daab9db1c47c9d4493d50aa64a4e55d05fab8ae9fd5a276559fd2b46d121fca12b64aa90ab548569b5a62856e2675d85b1e631d (by decide +kernel))
       (chk 8 5 3 2 5 18 0x020656c752d44490a0a9591d81a5c5050e4ca6a5a95a22281a66439125bcf49496ead66891284b52649a90e5b95a4ee233d7f853932ff96be4938207639eaaacd10331e7b1da991d446773f135a9a3a639a64ec8ecce1f3107d9ca3e66a8e1f290a6b3b51c548ab1f68e97b0c0ad489873f485532714756b3622272a3be636444274ad2ae22914e44e8fa8da72c313f224b7489114a55acd8189399b054be5611e3da3e99a241b55a2644da26ba5494247c5693a54a24a10a9226aa2a5428fd7d6e2d64396e591f440952a1618227334f33254abb3f29f4d97854c4447942b767c0ca685591243ab67ec7099aaa47d2d5257d4f23d2f47c21ebeb48a9679564ca86073509aa4e40a449b81cae3a988a1cc42859e98c74988da679311ed4361cfc2d6b74bd5f9f99a33686c7187214ae1f25 (by decide +kernel))
      )
     )
     (br 98
      (chk 9 5 3 2 6 19 0x00538f29b90a4a9589129d2b8bb4c93c0c4847b2f4ab40e9b1b13d23506529365391127f3b222ab27655a952f48d3145c25e66a0a4652a628bbfda60bf9996e8bbfe060a353a4af90ff51cc6371f07cdb6223e6420c790a9489568485493abe57a14e63883bcc86464ac17ea326df27d0c780ab541989394fd1b069bfc4d8fa9dd15f2a0c8457c999164dceca98ce57a72ab7ccc45194e55a562f4ab63c8e7a45d112ac45c6f3fd5a5494e0b7225170b2233b4d8a72229b22d573f24253a5614f392b52b8b856a56ada8cab26c7fa9d8ea51338590eafaa628699a2e76a095616517f53aea92abce52b8bcc44f5164fe7253a56123795253d0a7b5aaf2b6396f239686995695ced5f091af8ab2de77110f95195695d1c559461f5121133951da61027d102912ad7e31ca71ec872dc29c8323d4aa4aad5a17f415255d95c5c8b95295895c5c9b1369eaad8f2392c4c48ca526c5fa2e4214a81048cd52e4d662bf8b8bf8184da5c4dc8d7a4c45290e57a2ca72048d17e91c84a0814af91d5473b0897cd06721f255d3c4e942bfa392227448d1e221373991a1f25018c870d68b4e906b704eced3731916af0891e487648faa313aa72729b08920d16ab7c850df33149464c444c4d63fe1e5d48d521573951d3b81cf429e838899226c4694ac990851503574c62e52c819ccb488a0296af626c3 (by decide +kernel))
      (br 128
       (chk 9 4 2 3 6 17 0x09a9371f0ff4dc4c9ba865e93e2262e4d431e965e937432ae46294bd27e364c4121a1af6473d47626c32dc6491a4784c942c727d8622d6ed309d8b8999c4a329cb7296b5c5c5666aa18e8b5a971d29e98c5c4e6631f7f84ec9c950a727d324e89f22d431d1274f9471f4d8495574eccf4492e98c7449676508a6a633345c8414d9a8cf2cced4bb384d64b3b4cd3950818e6b3b98c5c49e3a87a2ebd6189d033ce249af53e1b4895594650c745196e4ee9a67850cd52e4d450adc978bb0c5b927112b78ea3ecd2762dc932051230cb54ba6e062065bc74a4a83173fc40c8e8aa3fa84a3938912aca15b9214ad36cf0276cf174843daf56e207554dd345b92a939362deab318d84db1c22d6e63c74ab45c34c9b8ecfc4ae7a8e8da63cc626bf12310648add5613290c753d12f48d3d2de3b0344c91bfd3651807b23e3a6d6388f47d7a4aa4411d4c516c709991af6268b9454ee3eff03dc751391812e3a6d27c7b23b1f7f81fc973e91f1d47d7a9b6992553440c9349cdb1d08981b34af098c5d1f18e4a97a9169bfd7ead (by decide +kernel))
       (chk 9 5 2 3 6 16 0x018666618b708f286e3498bcb4489214592b112d22f62250c744a9360fabd2863b3d27e9e899c2c4ee7e4ca827fb1c48847dc55ba4c5e5a4f456e7a1173d2856f0345e3a890a329cabb581bc93b6a8f295091226cad28c49942af96e5595b21186558a15bca52b14794c9e7af91275187d29c8b285430a129c9d3ebe5a605f6d33f50d3651abf3b49857e3a89051ce6861f6aaf92aa88c84a191717094ce44ca8b477ca3a2062ea1618a123b5f050c5cde49a22a3c9d560bccec48a835b8ea2422c8f2ad1247d5a50c5d210559429d4890622d5af95bc942d55926d5f324fa42d1d0f6498ff3b2dc99569425587fafaaf99215ecda39f4ab16e286912849baf8a5a574754d3234c9b9d845a755656cf4af95a9d81b5865bdb4ada3c95f22ad3b0d3584c93ed14a2aa695a76a38335241bebb1d51d459c83795ab792945a1a2e2e1566152d8bc9cff15a9492b96c2c1067d4ca56d313b57d26256997fa6d2a0fa429224aa641f6161b51d7fb4c0db5d85a4c3e46d7f86d49a6c15ab09b48985aad8f31 (by decide +kernel))
      )
     )
    )
   )
  )

private lemma closed_2_4 : ClosedState 218 (rootR 2 4, rootB 2 4) :=
  (br 146
   (br 103
    (chk 6 3 2 2 6 11 0x011b50a625995e18e5db0c4eabd334d93115eb36996e2076b1669f1425a90326cb5abd672b93c1c4444467a4ecdd0328a9693a5d97f071a71746d86fb (by decide +kernel))
    (br 125
     (chk 9 5 3 2 6 20 0x02cc07f3c94227d3f47d36ada5956c707f4fd8e28c9734c9150d7e0a126cc92457e52953038383145294ed38ba0e9f9f42be7b8397f3d117a5a7a8397e50cb68ac309da6d7e8bcc4295465384fd8cc94fe0e325150de9125a8aa7a2241be0e8aa7cb54ac29e0e8ab269ac320e20f3d2747d64ced3505391e9d648a348c5c5aa8a4885094eb09614fb0e2f4728e51ab57e14e5ad392b7474d57ec34ec538cbd1e964b850a457f1769861c1c52956c92769fab53945c11f172fe9630e7b4763c9c1a69b45e622fcab2b54793cbca3aae275a62a455a76bf8f89fa5ed32b49fa96a38fe1469d1d47f2b4bb6295d0a1a3a44bb69afe2e31457d658b9261464dac2c99784eb4c7f28d2f30693a3afc5053d1469e96a4e967475fb0e4e17e5291e7d2a40874893251d0d7e5391e54ab4528bf3e8a950d5a29d8650c999195d2fc0cb3fa1d8a4dab676294529224dab53d55cfc294a18b94e15aa0c5d524d8a527e9cdb5571f15a9f8fe4798655c9d8f13 (by decide +kernel))
     (chk 8 4 3 2 5 17 0x0049937435f855ab4528fb5562c4c13e7d47d3647d66137274bc4d92713628c526c8986495537275fd8c2dc95264bb5f80af34a753d5484bd1323cd29d13695538632554ac928a478c31bd4e28493a555e52cac368ea4a91252aec8ba56618992249127422e8ea1898a5a36912ee624be4ebf26250906b712d5d99209db6c4e561ec6f918a55ba4eb383b4c438569525dcbd8e3142ecf40afd4d0f6d2463e2465e45ab56e515862dcc4c8c2cd3e2850e91cec26cc915a64cbc914382be7b459192624426cf4c9024d0e7fb68afa9699d54a148ab56f130a9b250e4fa8e5485dc4d1b4ec9f4b547af92325e936985f95ea3cec9fb6826c91368ba892842462697ab56f3104f66f4fb183793e8b998b514245adc4fb14a714298aa67e0a74d9f6362a49b13b57e7aa1968968915ba847d57b0e0ecb (by decide +kernel))
    )
   )
   (br 86
    (chk 9 4 3 3 6 22 0x011148d164c820e5a98a7b3325a98c8d7707045aec9926e7aaac4ca9a622967d29d399e8c52d4998aa46264b529e86131a98a35255553931505332d8d8a93fcb70993bc2c06f54abd3b46dfe4ed0e4d96e4c52f1ff2d858504994fa3f3b3fcb70da318ee4ac2d07630554ff314a6369ba561fe76979219ed4c0fe87254999da1627d9ab311b7fa4caf84b6695f14e4c92295336620be2ed3612a3faedff5f0b74ac255374b1fd9b510fa4692a4c532af9ec8c42e5a1ec8710e5265298adc4ac2d9b3383891a7749265214bc919262baa7a2ca75b84996f31a58cd264871f4939094f9f831a6ca92e2992541fe969ca8eaba7f314ac3eaae2bb3147cb7a59578783fcc67f5f0af4ac44b1ca9a08a953b1448d8e1fe1e5397153e7f437f92f999573d89b2c5b98e90a5ea7a4e9d84c8df073fc4c9363e92743c4c8f91fa784d91b410915ba2c991f626484997fb2e7b03062cf5154b5764451547c44a631b5188795643cf44e66291a3ea68915362a1cc2cd0e5aff01fec30f48e86cd53885c1d0f4b8a32a53e2764fcf637c8c236c6ff4c50f08f66d341470b50ca57f84ec872f48da1bfcab9e8ac9fe28d5398c2e3e4c64607185a6e5194e47b34ff8bcb52902ad22554fe7a29b5128d3f98851c2c5391e51c5d3d96c9c0a73348d3f7fa4e2652750e5b1524e9494314398bfd2948d272daa19239f93f93aae7b1363812ba1aa30f46ce23f893126599c64f3107fa192f50e26315397f87f4889fa965d8c73fc4d0725e25f13256727fc9d519894728693c4e533d0a0c4c519269193a3695a53150b328e1616651c2e2e8893ba19268d8974c45192645a630b7f91522ea3947489ff3193cb57efb (by decide +kernel))
    (br 98
     (br 125
      (chk 8 4 2 2 6 17 0x02766a53a2a4fafc48d3ec70bd979512753304fb4e8a99a7e539965453f5dcbd2b9e89fcf426ed34f8d351936bd1969fa9c14e8748e7a3c92331d46bb1769d89f93afe2a5b4aca7f3d25e87a3628c95afa9abb10e4aa7a518a363a9c4aafc9d9abfc878a90fa9d2ed3e45d0e0309f67a973c850a729aa5d1b1fd2914e272694f6526066a9d5f8a717a3ea2295a6a4d53aff0a748d378aa524ec5d46c322a65861a4e459a73d23e9b5382ee5f3d10f4e9422eca1a2ca450c557e28d11088a3556949665488ac7d46872168aa7a55a467fa6c4da727d63c4c9489f25c4fa529594ed32521f53e87b1e2a5844dc7943d8e8d9a93aa5 (by decide +kernel))
      (chk 9 5 3 3 6 21 0x01318bcac0f6939f449d664a5318ba548128461a0a43a7616bf29c10ebb28caf2fc7d4f68214a519368719e661765495f458b89d28c8f2244cd214c59246e1e516566325628e6e0d29d24c95a147d53af42a49b1fe62752631761bfc2a4a24f8ea27b5b4444fa469312b4ea3d5e4843cd15334b88f27a8925c795d9318d89ea6e2f9fe4d92a9719245a3c0f2a7a0a8990e7d45d1a4ac9326c8f548958fb412424ae63174aabc23d1748c7f4f52a1769523d5e4dacc4f55e23c4bd0e829138babd929d05368a98b0d1795a8410f2f20b234d9311fe361315147d21586731454a4b298c8e5624231a2244e2e8da1d2330d76a7030912bb9888909b349023c912bba2aaaa569c1c2b73329d035d95e87852942469563ace449898a673b5549341835a95764d8bb24d4eff13649c1d0f14a7f96e499564dc0e26c718e3e95e09526d5e2549b3e96f4115ec37f827ea2abe566315e8710f1b53824d863e86353bfe1e16e46a2c4a90e46a9c7d06f1ec85538fe08d5da9ca1438468fe4290ea73ec4c4f52a4684692abb0f6750f72b20a9f4589b21c9f10e4fa16953e92353abc27c9321c4f9f6820af43c4d1b48d4eff12146d2911305548214ce44d058daa487538aca52411f531242438eb454b88b1a4811163a90e40a847d57b0e0ecb0a34cd0613e892a4a52349b29d76137133fd3581a162ba8d1fa29d4157cc50309e9049f22a4a9f51ba080fb3d90d7c8746d434dd2353bfd971f (by decide +kernel))
     )
     (br 74
      (chk 9 5 3 3 5 16 0x02eca4a623783caee1645d4195a7a21693ccd176684c902bb1f43ca7c6f4dacc57a9c51c959bc8ba825d2053d0df23578cf1ec874d857aec8f5292129225b1798abc8bbfd2719e7fa833d25e25e93d3e16485312edfe0f640ce52912b5ecc4bb8b898c5d4f135fb4c4c84dc879eafe060faa3282b1a46af2eca97fa66282a7cb53517667c454348d4e11649aec1221753efd42e9e2355223448cd3a2cf450a632d4cabc11a969314867aaf4c8af50818c7550532af54818d4195d8d3f24c4c5495dc8d4eff09898c6f43c9f5781368348c9eaf13e85ace9e27c2657687c8d1b21d4ecd216679261fa9f27694acd0b66cce0e07ebfe82bf136a19a67ea9c40cd324e7a7ea84a903ec8d4eb32ac13d5154e8d262997f837d3e162650e55abe26cb089db523a484ad395f9572733c2fdfe5296608b37afca566c5c83c8c4fd1724ecd2f57f1398a2208fa6e6254accff2845eb4c265fe29e926793e59b2c45c9b1172eda6ff1ff4342e9242c9346c8ba8e5da16ff0a0d2e0e52d3927e3ea7a769fa6d4398afc2570b27d4151cab1fea3c5c97a1655a528b869c5d0b2ce8f495fc9e5a085a757e47c0c63fd5e3e4be4e9dafd9a5290b27c53aeca57fd245d88787fc3edabf2cd3a0ab2657e46d7633d471fd0b4ed670f66cc66a21eb32ac55c4c9f0fe87a6a9f9164793e43bfc5da4e15693cd60613b2750c4ec7f50c32d5643cbd9a50dff354a61e0ff432ad1f1569da6d35136ff8892914e9b1394ea7e2454794c9e26bf0bf2ce6a17e599c47f88855afc38ace3e4691f2edfe548599767fc4536cf24e53b4e7afb (by decide +kernel))
      (br 80
       (br 125
        (chk 8 3 4 2 5 17 0x0a6a9648ca5db47f95b1169598d2951d7e17e634a5175192726cb597d36622cc18f2730eb27fa1c7fa8c123471fcac90e408ff6d939febf8a9f45594a4da3451e4e0a334dfe4dafcba9fec3146b398895afc910499c4355f95643cc66a9d09127c134eab6a2ea29224fbfd7e598a29567502d5f98e5d24448a743193aa3618a5b1d4a12ebf2ad4d48c24f875157eff2cc45d7e438bf168de6391ba5b0c1230bb691a9b27255934a598cb41236d0752457e5d28e8d98846acb478a93b1317e32cb312725d8663c8e0e244a3986a908d4faacb30fa24e711fc9b48afc296cf4dd872b8a827495a2d7eff32cb301749db694f2b13b299a9034dcab0ab4ea9e4e13b974fd2954b0e1e21ea70911439fc3d5224e8d50d56c70a787a4e4d9a6b32a6949fe30c8193a874ecab489274bd2987afe273d (by decide +kernel))
        (chk 9 3 3 3 6 18 0x04c44c53229e4393f1b48d4e50e7a5abfd0f1325ac0c2ba7d659a6918b748d4761a9a9394a2bc29dfebf2cca2a8e2dcd3aca46c349ca5968a29164d2bc7f26cd32947d11a1874d3e9324db2ca399687a1c4593b4f894d348bd1656a38fe2574d51d3b87afc6989151d2b43d972f98815ecb9098f0b50d292529d824e530b50d8698d7490b4c1d47d5fa5efd05fa3efd488af4c427d7ec34cca93a9672d296aa1862bc57c8461c3e5630c516c61233b4c61e53abe461fac399b2c4c61e4584c61ea96789190efd33d5e4dacc9194590c0c579867f8912ce46d310f3fd86698a494ecf34d67279ec1c40d8e2628ab4c9ca536d1fe3fc95b4c045b1f2a7d2465e8fd5672272c755d0f46c1f50e4ca56d398bf41d5a682a743e87b2dda610efd2453b43d2b7fcf57e4e53112653a2a9143c9ca536d12b22d239c8914ad0f4ec752ae62fd083a454e958fa459455750f4ad6d98a345b9fe998af1fe46a9cd32ad33958599f4a92dc40a8654b0caf17e3f91a8b2ae1e16e8f8ff5f16e61927290579ec93839a699cec45a3e63a069998687206ab48cf59713 (by decide +kernel))
       )
       (br 152
        (chk 9 4 4 3 6 18 0x0d345c2a31724f0f61a369799ecd19a979fe31c8b34e7b1311a30d3aa3066c3e7aa28aaa8e8ba468327d8e0c71734d3f0d39e93b1319a274c3c9c7f9ec3c939a64d8ff1b618ff5a9f46693a4f45d2942169aa4e87b1c835299e0b2c34eb34a37d90728d3d69849ad49927438a2e85a363f9365290f46c4db3cc766946fb1f6529924fb4cfa11f451fc9d1927d1a611e7d638c734e7afb89acc95a168d97630cbb31dfe12241a75a609ac6eab4d22e859ff2d09ba493524c655396651b345d09a935c2a9c6a9d041cc70f34ca34eab73d7d8cd0ff698ea668aa34cda992d4b68913247fa64874ee7a9d13aab8991b22c275fa859368dc4c43c9122e26c72568587f244fd29e36cf0e219ab30feb529c8b8785522d2f8b94b28c7fa5e9b8d853a7e9b1473fd2f9393fa1c3c6391659c4ca39e9514fcc958c38c2c2d67f13a2bec8ba361332b2f44f4ba53932918387f242979669da566453948906991329da2e43a7626d33eafc09f5d96a5996ecd03aa668b2f838a72a4b72d4b319b33063aed46559665496b0b8f8ff0fba69569a8babf28c1474b29dfe83a344e69b2f3f4cd8d8489327db34a6bfe1e1767728cc72a48396ecd0489753b23552668bb2ccd34c9573d06f5494e4690e55bf62610761926a71a68d89746c3f91b4893ebf34d4e12343e7a9128a7520e9f57a6441d1b43d5e8586320e8746d0f42d1ac91a689acc28e53c4dfe67834a0d2b8388da5307a6ad4facb (by decide +kernel))
        (chk 8 4 2 3 7 14 0x04acbf0c32ecbf96a5e2fe561336150e46ff054bfd230f14e2a4a75da5699a4613b4e89d29ca995c4443c9f5997653c8d87070cb3ed220673eafc554c84b5222aa06cb5493b1f1a613aa713a91a8e9c992b32aca943c4d53a69952917dc9c5b96612b282b32ecbf32df7358794748d7183b347e9f63e91a599560d32adb4851968d0bf3ecce7d4c99a0ff21c835fb4c3251f5f986fb4e8cb47ca70ba29d1b4513b444ab65a455313 (by decide +kernel))
       )
      )
     )
    )
   )
  )

private lemma closed_2_5 : ClosedState 218 (rootR 2 5, rootB 2 5) :=
  (br 103
   (br 127
    (chk 7 5 2 4 5 14 0x012e87a9c4dac4bb08b6688f131a1a328b34d7e116a14a829c8f96c65622c4995dc5c23288b354e20c83a2ca758976c708b25e3280895a1e955884fe329999c11acd2c49d21e3283143a5891c64954d49b21e7e24c9b21c4ae7a5fa623590e8b256958dc0410e8d4d6022368b4a8c0cd44acc6330f53af487976162959f8b14ac8911663a554e43d1f48d2b46c8725542a9 (by decide +kernel))
    (br 82
     (chk 8 4 2 2 5 15 0x04044b4913990b17444ab63b3466a54872c408796a0d0f3f67698805721d0687ac6333b133313e8832628c84ec7f92a63353f62e85b34669e512112839fc7915247da67eab267092a331720c7941cfe9f43c43d1b18c8b8c8797e9174650743cfe4d9394ad0f85b34439064c83f9075991a3287a523e841d647334a2f314a892a32cd4d485a4a3c82ea251b1e5197ea548780acc1067d4b58620225b3b94acd0e4d480c64123259a895a7296dc6331712b80c2d9a23285a2c4b90a3c87d4950f25d3e49606c397831898ca466c6507194feb34a8698d67d26c6987d3f9368343c1fd064db3562a1 (by decide +kernel))
     (br 77
      (chk 7 3 3 3 5 11 0x053835aa542d30f285a3291b1c54a5cbb4045f97a2864ae4b0723f0118e5e94e4ac66460e237a464a9071928a91a33018589120cbb256a2a73191764e90648c9622cd0bd31c8dcae0e07dacafd358a895a74a928632116b32a49592e6f09120d019fa6f35858972564bafc53af4bb9789c942c72f4b323e8dc0483a532b17b2f07f4aaee4731 (by decide +kernel))
      (chk 9 4 3 3 5 20 0x012f4fa744bd564392e4ead42068f8c88ba2a918088d93abd08ba053a43d019ac0c12e7d3894b40a36125818812161e8d9c66a9f5a880c0c890894fa7556bf13e3697a4d4872f53a63a9c06721cfb191fcab5a90b216bf1e53224696a6a95c6483a2e9487f8d8aba0f190713e91292cc61ebf4eacc40e8e46525878d621d4e49566a909d5f90a23cf226a8b9191f636671295fb4c9796a2d4fa974f87d0b53ec6448e329d12997a36064f49d1173398c3c90f1942d660f2466473d21d8e21f2927a8792298a4a4952d35cbc8ca4a818931bc7194a168754a841cd358b9034c8459c48ca6a12c9a9be2e4d53d4962285a543f52a85a655622c446064662e85a553a0ab1be4a08f394048d9769cc449ec8d3121dfa26a4b1bc21d769d89ad3e5687a7311157238c83da0e2233538c64438e216cc4818589aa4a8ca5683c441ce365dc5d233191925b110de7b0bb43d018ba1681273233fa54b11068b84ae4a8fa6f1112b92c5c33c6c88c3d319a9691cd3925b4f21e95c5c4f68e999168dc8e3213187a671985a7446cce12a0ca679dc64246958ca6b2588a4d665dc2631b47e0296a6a8caf44b52583a7e2873d2ce369aa33232c629b43988c748e4a96855c95454c66a4d54d12aa5a7f458cc5c2d54538831dfa9acf52a8cc454e20428f734ac918ba4725048a5717b1a762467296cd424455967018ba1e7f2344e4819ec9c9bc55a349712b0f8b84ae6a51535c48e64658907192b22652a0e4832672b04acee6b0f8c92b2b3314652318e9fa334580c2d42cd (by decide +kernel))
     )
    )
   )
   (br 127
    (br 101
     (chk 8 4 2 3 6 18 0x030c9922c9521c4c85d50946bf06d4650e12a874caecb10459ec3691641a644c5232465a8ca54458998aa9a27f1398a3e4fe3293a1c1071943a4e91a7d5a2624c5128727687a6289a2c11245b8ab54204d531a9d7e3ea1a7e9398d2344c96a2a91a6439a554e10b9fa464fd234a9432d07f22cbe21d5b1512a5393f19588a4a6a8ccc496a62468c52c69214ec52c66a0d24d4cc5426531464955d9622555b2351b1c4f53b97a2a1d4c327d3b8c8a7264c39688d264950c64c92aa7232988ad464dea31ec508e29f63826c546d2753f2542ee335f11e4f53f3b2666aa9 (by decide +kernel))
     (br 95
      (chk 9 4 3 2 6 18 0x12d1a68cc1c4aa6680a5c97c3c5163296825e329f2460e4b6634913156a4e9ea9a56d390a31ed074f962a1c9c5092b318c858c698f7495049983a8ea9c7c56946a1c64569424cc4e5a09b8f93daec1e22c727a3169a4c40b8aecc63dcce0e51c7caca824587127d325e89fa689b50e631b968bd15a508a12d4ad2753e23c792a6a19263c91cad5ed344f8a3a9c712b57b31256320bd999714ec4595abd96c1e232b2228c91949d1f5096229e5a274b6a8b1913badc452d49d1f12da6c6d3e4052d18b195e869a225da5d1b4a82761f4b54c8b55d4d16a0bebd4a9425dc66633529a14769c9c5464f5b22d072d6a38b52b576147699c54929c4fd6e4f4d8c85e95b195042f5758ca4f4d98a2213f1929669850d1ca751602a8d349529661a868dd6ca6ab64aaec51a9a2ee328dcc66a177195842b49d8ca9d490ad2c5764b84d244bb2b5a661c1c5d94715abb69a4f3196c5c698a1404ad1378709f5096256b4e664ee3210b4ed194589f69ab4a126662938a12baad2245da44a1a665a2449b4ec405a60e2ad29c9b27a48c06a6a4ccc8f89146c7d1e53e539632715356a332d101a98faa3a9287cc57a28c21e552467a96a84b1262488e29d8b5224da4c9192665a9f063204911e58a9885a90253947594c4459469180af66a12e5195a2b5a72717a5a8a329d8a50cd46295a5c5232d02b4e34345976518bb69cc62f15 (by decide +kernel))
      (br 97
       (chk 8 4 2 3 5 15 0x0122a30ea9e92241a1ea945c448fa1f57a3a887cbcd62330117d234dc9ac55461ac96912772147d25c5f1fe2e9f08524c8f2757a8b911455354648ccbd130ff2745c93a268ba56c7098a6b4d979325498e8bc3cd608d4ca32c718a23512a9093c64ce88a5a8d92d46e2abd23248d7a9d5184d51232c649923613a96a5c11e7a0809f4d28d2169b238ca6abd66a9c44d4e4052e04bc6446cb4996686751a26a76389692f2f1e5174f83aa5e9fa2e89cb42447bb892e95cf44ba7552a1 (by decide +kernel))
       (br 99
        (chk 9 4 3 2 6 18 0x05e93644a1c48d7669a54831ec18d3e5da568786b2ec7726c4d8ee44a32834389b17687a1d2a2aebb89aa49e91923289a692b49c2552b5ecb50127e4648cf65bc2357ad32243291a44cb62aa3051d2443a55139691747c87a8b2b4553f0bf2d12d51c8d3344d76a511a3ca2a2329e9e445c8aa328bcc4bfccd168704ba2ebacd3888b11545a3293a1c9f1e493a468ccf60222a8fa32bd1e42465a8ca2ab12a4a288aa2f2d47d8a988a2cb5318c92d4fe868707f4b932cd418809c438a029e9e4a1915446669f84fa4f154651f8091547d191e506874d931444bfa62515531517a65e2e3cc643cc8c30f314f5195ec05460874c6ae6b2642a62a44a468ca0c27f434565a2447721e6225b439186d8ca2c9f8a924443a649f916c90628ca362a13c8b1e6460f26d52a6c25a45a1c892362a52a464c52310f2d8ba8e260610e8e3314f5230e2a0a464e42653baccc6162962644e2f2d13f2965a0e3079ec4444a8a9e87166a631908fc4e5a93a328b845a63134cc54a86839fa1d2aad04597e865949f49e0e1bd2e18cf6083c6576a520c45af420ea1af4898ca349926691906939ed9a48c730733891f4ca6c7b12d91a6aa1a9612d7a8b4a82f499988458fe46122a098c9948e5b4311a5e932449376b899191234d6328b5889ca7b191398c99d1122e45e62244992069b2d0892448d2b65a3ec54919123d8a2a32ad31a2d46a70449194b51328c8b7156835a5c4392a8344c4689e95b154c50ea326d5212e4f90e9fa473d2941d43252cb483875a3a1e56c5562a1 (by decide +kernel))
        (chk 7 5 2 2 4 15 0x0122972ec08996a329eaee7e25a8ca2e97aee0e1372f8e28baeca38a8418ee48a2f474baa49a8a92ed371fcc38ff1b4bc5e92f9ac4420d529a94a97c650e2f52a244891f4a55187b17aa32562e9f11514588a5a989458c9372c62a970ea4d87d254914b83ca5e7d2553f3f5e85e94aa32c4954c42c6ea972ee2ead11728e8727d52a1 (by decide +kernel))
       )
      )
     )
    )
    (br 95
     (br 97
      (chk 9 4 3 4 6 20 0x066a02992751b1a68a8e6404854b91e3ea843e93a4ba7e89a8aa74b49125a488594e8913ea8c12523cda4bcd61e4c559263194950f1318ca5c043a9d3a4296b3156449a5cc587a33359792f29c25e1e92cd62243d1b49e0e46c5aa62839cc2632f53b4c8a9123ea8c28dfaad8da444fa4ea5e2e9f1564898a404102c99295b535019aa33172b71144840c3c4f94711102489464fc5c4e9b52e4a5112fe26cfd94a2ea183c0c12725819258785093224d3b0351d1b04989e714f99289c9c4392e26a36d1c4ba4ce289a4b0f9489a9924f90f13b27a39cc41d3e0d2a2a633580a5e2e49c10ccf0f52e164a4c9033d1d3b0f13593c041f5414053b1725cfeb30204fb194c546558e24e84093b4913a465364c926712368b92e9fa4ea79588c97c2158a20f294d632889194c62e71039c6d0aa74f9290934e894a2e854f9c44ba9c51c93253075fc7b3894f1909d41d1e3d90e4a52642d3f45cfb310b71387825b07369c511455134c5224ac244819ac9c4548195a8213ab325d8112e919a8a6cd6631709aaa755194da204994c4914bcbe02bd (by decide +kernel))
      (br 137
       (chk 9 3 3 2 5 16 0x011b4d9465da06ab059d4e330f28e81c9c9988950c91558a9ab613a3fb167eab8fc4446511a283f4a1439379513937a86ab3253b2f66215d256b288912ad2ec44932cd1565ea6c28436ce6b24d90288a465a0b1284997ea6288a76c71fabd4a44c58f2d8f8accb496accbd1595fc8f3f88f4e4284951748143b2cb32c6ab26d8e0ea8f5ecfe4f0b06d514459a73f54e62568444c92b50e49d5d271275064a809b6072f12fa28fd34c8b274978c75596645cfe7213fa2c9e321bc911ec5699248a8cbb2ac255225694334eba6694715a48a8653a2cbb34cda062d1d2256c439fd5a53a2c813dcfc4c9195041b4f64c9f44caba4a91687568a364ace4a23269c949d94851d659cb4c2aca36394159c9c93b248ca4e698cd2b456a568e15ad3b59295e90b2ecb349ca364d16620b1488913347b34d1156cfc31c8b43acc668ab2c5199f8abadaec246d65dcc65b17 (by decide +kernel))
       (br 77
        (chk 8 3 2 3 5 13 0x08cc7c1d4a78d92645c1c41d194f9273b2ac47d156294298a7a8c8c547d3d466772727e8392e1031907eaaa9ecfe37034d64e0ab34c8ca7c8b5392f2b41c8c92693839a4d358daf6632f03dcd4bd24e321769728c649469a894d94894e4c99fb1c4997a64c1c51cbe6226a40a8c509124c84b99e5664accbd27e2db2d958acbf49ccb6924d4c924e62950fd275666389fa5f355ec064f0b09aa5b2b4e6320e65acee4b11 (by decide +kernel))
        (chk 9 4 3 3 5 21 0x04d4c74fc9f8a12f53131d3f8a93d87d1ca4a7f3b40c568155499b67f034c4558eabd8d8989074d6069d87cbc558ad2f52b698149949eda63cb1c3daf48151851ded270b03c89552567b19c4e63fa062849d12d37a364f93ac513a1bd2b0b11298b24a7205460f224a98a8b919fd1ca294996c2ca495a13ea198ca5a71711b7ea329f92e49c3692e49c64a347d1b5ea0e1269da368fa2507819514e54d040dac10ea744b244c53f1ed4bcf9fd47a1831e8e3250f3f93a4bacc64902524813fa8e4f2514faba969d86313156ace4f2d04322cadbe898acca322cbb131b1a7e45a8747a6839a2c5693ab30f6a306f43aecbd969475249592c644892a326920939476b809766f25693d1e32fd0894a831aed5b5365a5243256629d76518f6892841ed125992e9f9567110f599472712255cee4a2aca31324aaec51966c99884aaec079276dab359d4f8784aacd76a18bb51d1d5b8ccd62e24ea9a5e9594f8bc04b5a5e0df1724e9a17ab32aca349c49cadfb3118e4c95651825726b34ae4e4097a8bcb44ae6335096843715093a0d26f4a822d67475e8c9ad6b31424aa66ab2ee6a1169693b172545e8f735296895192f49c661613559aad85067045aac7b958fe4990e24d762d2874ec7f1ec9387acc55c671c50e51a5d074a94e5a8bcaac9712a9a90e9eced3b1925e958cb11722e9f92747a2a72958c903232b39eab41ec913252f24d2a409560b32d4e3359dc9622cd (by decide +kernel))
       )
      )
     )
     (br 101
      (chk 8 5 4 2 6 21 0x043c8f2ac156a321cb12b616254a391b1c31d5691c0c12f194956604a91b1987aad8e4644392e14e43a55252b566ab8fa0e0ad494559625d95b199f947445392b42c6679c95b194063e93b1c29cdf07918568de98a1c2ae6b0f08fa4637ab45652a37cc65a27f2d48e2249c93cc60225ac1a848d23e9f888cfe5a91a54879425d9633528e32c785a5ecd0cd9195215a46a54a308729c891fe7e48aac9c9392ae7e938438569424ca1d661bd631fd5647cfe5a112ab2a41be5aad9893127647cb632292266628cd1c5667ead8ac2c47d0e4de2a57663290fe5193f28cde10b29c89b19bc771fd5645c8d8e31e1e97c4c25487629462672928d2355883a55629f13f1274ba7d6627a1ad529f8193f25c26b471bc7f0c1a23358ca4ecd4b94eb309eca4f2538949e43cab32f9aa7c2533d12754cbd3e0f32f4bc0e1ec3 (by decide +kernel))
      (br 97
       (br 99
        (chk 8 3 3 2 5 15 0x021c13f47c4cfa49443e26674488923d1314d449e602a503e9e4879292b45d238090b44a6487a328882f67e93c6426a992964a2460248d3526aa58c8892453596c5c558a58cc459a089abc5d2725a44a228f1475597a4952d24a8cb362e2734319d1991cfd0f8991911a96a3294a228f51a9c5994a224970f24890a46a949f829d1f478792e48cd459a5a816685499a4797c8151881294b34c52d898559594d4d73d13da39154648f1acde8722e478de8ca8c9cc4c495133c92246a965241d3713941e5a94875246628ca573f0cd52e629494b25e330f23e1611551ca4752ac4de8e8090720cde203754b6274f0672448366a273f27e46a1 (by decide +kernel))
        (chk 9 5 3 3 5 17 0x0815144090a3e93aa313a969a713080a764ecd096a6acd28d115e9024b6268f13934c235394b5025eaee26284c92f59b3f04e626a2a5664a028144939514853352e2033598842c4d2b5154b2f07f1dc85176529f496852c9d1b1da24428fa5f5186484d7266b17d4b4d06b939768dd6c928bf3f97840cd72f25d424191e4c49d13197a36875394f4ac8f59a7c1529ececbd4fe5e25f173f5154653d24a276672750ea950931404464a121e5298cf5251fa9aa229e8bd274a14d471226321fd1192b35662533d09793a7f2f26ea546c988fa3c892cbd4a4bd1221c794ba844a52646cfe16a7f23d0eb34f89391913aa998cbc11eb3a893a3d9192373d1922246d549191b57b2f17b1798901284a9aca1c49531047cd5274c68f198b895cc527233174d5115eb3449519232bd4e67e949671353c3c0752467e8ba1d5226d4a4f5254645e97614588a4b0349d2d979ac25c88a5e92aee7e8da1c35a7e96c5d3e2948c92e94892cbd4b0324a96837d1c632530345d0ea908921c799e923495194b65e8ba7d4224b0309d21e530f10b9f86693d06438a3ab329106873361e9707e9f53a4c97a09fa07119ed1d0e9f59892897cc61e69a4f2b28b170e22ed3e4bd122ed275e8e659a2e8724625e9190b195eb354f07 (by decide +kernel))
       )
       (br 99
        (br 137
         (chk 9 4 2 3 6 19 0x099cfc7e91f1f2a62735708cc948ccceaf4726645cec45d0c919faaca7a1e8f8a999d5b4c462a7b0f4652d50d2755ca44588b379364ed29143494789b1f4a51fe4e02e9bc8f05d4e6b24e5226d222891993692aa5568569bd8aa4cb428b6156a931503292ab32b443a6cab07f2ad5a53bf85872a9ca1c43cecbd47856a96873115a59936989454c68e23c9b9d9572ac529033b9cc667e15b3f069bf6b62ae7f390ab285fb314a413956d667e0a14389b2cf0655d66632d8fc2c3168a3f4539573f9c8b35164e2b6322ec699573951c4eede8f2b71f1665092a9c889142589f6ba2ba6f2ae8faca3fa1c9c94e559129112747c532acda4a95753a8647a955a0dead232b32ec25632ab66cfe4a232b3047a954356c96522953b2837f18d5dd3c2854a18a539bc8f5d8a2a945054a6756945b5d6c20d666294e23285accab52859a328729576112a72aca1488913344899b1106f22c872996d464a7ab91ea556cfe5a34cab50ccd1a655ce427e8f5994655c9c24eb366869a875d25448aa55a46ac20a95299b6f4fe325ed141fc6f20d5a59953b5a7611e8712a54a96ca296832d98c5c0a92568b754b48b8b84a519a28c52ae5b17096a7aa3b1c9c9ba78c52b49e9631fcb1a6d8aab1397ea52a494996c2e3e5149dc645158aa4a2a2f6c59285ce8aa4d1c9b4e6324649b80d5c15a8b26cc626caca7a564ff3955d0e7f23 (by decide +kernel))
         (br 102
          (chk 9 4 2 2 5 17 0x07f1bc2ad4224e9d9a52a29d6249d7a9a95b1900e76353c9b508694ad5cad8c8a3496031f20250e4a968959a82152aab22c6323422ec7238ca4e1bc7b5186323d0f448ab0fe93cb44ed2b9a84494687dcd2b93c9429512294955d91f959255353587c64515254aca2c652b011274651232a5a49d354652b31598438be7f53c8ca4aab232988a6a4b1955c044654a59c3c47d0f3991651cac915090f14fa1a767f0c292ab313e4a9c947270399fd2ab8cb4a6ae24aa46a2c655b17055a6c26d5643cf52a4943d90f4e4834391743d1f55a54b18c891aac1c4952349ca87458b89ed8c9b4ae47190378f6479c52a09b558f695a2c954e27b0f0f655a7e4393d496a27f091a7f1f5591f4dd0e9b2a29d89596a729e87b27eab21e8a0df454f6471956c444d47f4a8888de95a2843a5a958f637a54c99884aa57394654d8082ae569a92b8c99c93a2e98a568c91f49d57012564da444654a1e5664bc3d424fd2b12a9cd14918ac93331555433f9371661fa4655a563f2d2e2a6a46a2c644de5a95a4628a958cc455b0b (by decide +kernel))
          (chk 9 3 3 3 6 15 0x0569630b0891ee971722e4c4892b6168a93ea322e8591796a7eab27a25b4f27d47230ad59d564b453853a3e7e968b58f725285a6a192523d474b8b8c528450cb44aa8a8a946ad406160ad3c9bc42d194acfd2d27e4613e4890ea31fc35aad0f117628a38ca4a2545f4948f9599287acc13f3fa1cab4aa1e255224f91ea111147c8aa3e6d11796a2b5d9b88f08f59da6a1d764a18dc8ca485cb4186da1e65a47c6427e3245d1f698d3b3c952aad9d82930b3ea02b32b42768790eb32ac9f7e8439570b4ee5a9513e176b32b423d074586f21da69585d2c47d2785a32324bb8ba0222e954655aa398a948ca4a8a8ad4653947c494a583a3220e2a9f9d91945556017ec70798a4e9f8ad8c898c7d5616398a4e3cc1d014653e9508ca6a7ecc4798fa5aa39188b3249f07f3cab62228d37324ad28a3f8ad25a43d6496d2d358f847e5b598382b62a9cd6452cab59a66959fcc41472dac92d4e6929a8ad479353f84392b4b48d639fc9e169b (by decide +kernel))
         )
        )
        (chk 7 4 3 3 5 17 0x045c51ab42eea78baec2ee5e9b2f4193252f65e0f6c52c4ad28e5388706d1be9697a7c7b62a962e18a9785c9c262ad15a9501ec768917c830be7d518a99792ac52854b3b1770254fa4ec7d699ca6e93a528cacc978c73f12555c6f5dcc44fd772d0fa52ab62f13 (by decide +kernel))
       )
      )
     )
    )
   )
  )

private lemma closed_2_6 : ClosedState 218 (rootR 2 6, rootB 2 6) :=
  (br 101
   (chk 9 4 4 2 6 19 0x08cbfd0b087a9d4130d1d15e5b944a094f711424649b2855e4a9d53b7f95713232b10bf15357a7ccd09f50b0c2fccd2bc57d1d3e15e4ba849d314a961ca44ac2c2be6220aa75062629d9a2a5872309554882b0c8fa7c45a555e58cee0e2a67d4b55151d234c51f28c29d424e9765195e62c644f54d525411474562916149a2cb51d50913989495154d2c632a90935389f9fa8213982a32a75064614f4120aa0cb60e504539172d579134ee62957fcac13b1f53ea1226950a16199b2b15e9f8c32bee25d99230ccd95ca499a5612e1bd5e40a849d61c2c12aa8a9c8b5799a61c8e0e15f3b1869499a9887d2bccd91caccf87acc25650a3a53cfc4152b9ea3aa0a73231433122a8ea729884f647054c54f1f0b15092a988c52a4952c54f53c65fe10626d273b2dc47e7689a4e2773d47e56ff05391658a54a12a5194067a12a46875669435d4ae629684acc5012c683230419f53e4991f152a2834ec69598d764615d668a0a56632324e572983a16c7099c664685887cce224ce52a088f2dc8724648d667d938afccc99a824ec048b0b199953198e8918b148ca145d3d417f8b7116a0bfc5bacd07899234f491c3ccf09d3c9565992e549464399e5fc642848721eb35b97f131019e8b313d5ba46a3a84a994a830761c0c8199e30d0b87831d1b7fa9e3f35 (by decide +kernel))
   (br 98
    (chk 8 3 3 3 6 14 0x044c41ca4a731349d2952c5c4dc4394ac705facc919c94a57c5e260af226b32967294c5d318f857af4c7126a08952848b1294aa94bd9888b48caf29e272b09d0e289a455ec31674aa5e48a464bca529d8614e4e9222db6596d0414b7fa2c64af89c5e0e4bc639571318f1f81b4c254875d841912294fb13a092b48c83083a6a3e9192389a8e2e20c971f4a51463e94b2310a409265094b13538892274122683af50326e176832fe3e244af294bb838a2c655d2f34152627176990520aa292e9793f2b1221772f98af43e9224e91e5fc5c20c792057a8ba0623c9f29c832fca494e41a5e57191054ac855394611f0721e41a9d7a4b51948c57cae2e2951981c4d86ff (by decide +kernel))
    (chk 9 4 2 3 6 18 0x04c9872910303ea7c6f20e5296a4f494a8819f50f266bb13bb8c5d238c822692bb5540de9591c3e62cf08c8f2a52652a509195053d48e2614b0b48ca6a832b2de62d3103699fe21c9931c959e8b32247fc5497a6f1d5084cb1d2f51cb72f52b02252b54d2a508da996397aff988c740c7f867bfd1396a529392719ecd44c15589c158eff51e7a9508bcb52969a8422e9f7fa0694b0c69929285414fd2b598d327d7a11353942ff27d8f318381492ee271769c1c4990e989532ec9f09ca74fa449420f6cf4a93e255771769a3695bfc25dfe6389d22d9e19e9f08b9cbfd1302250739a5ab71d49cab12abb8b8b12752799c0c7f88b27c4bd7b3119f1d25cb312b4c5115ede4459667d4e88bdc5031293ed24b350b0e32bf14251956216894d87d25448d278ea269923a44cbf23e4f1722e21ea12648793b0d6604a90ec78996b2271757c2c4c51721d0b5793707043cc52b13748c745997a4a8ae92b1f9aabe16a09860a1a7922519670b1335093a489471312e9fa0e8dabc5b9329ab0e2ebf6990314643936206a326cac9c522bd2060cabd24546036d566a9ec0cd32253e4da6445837b362e4ca543368241caf26d3226257a6a2fe8a095acabeba998583e93f81a6452a87418e8791f4812245064e8da3a9d8a33e94141d2aa50cd4a93251abe2e06d3c97e9ea64a561acd9e2565e88cb4e2e97c1d4f01 (by decide +kernel))
   )
  )

private lemma closed_2_7 : ClosedState 218 (rootR 2 7, rootB 2 7) :=
  (br 98
   (br 101
    (chk 8 4 3 2 4 16 0x097c1d1f13f09ea46e32d4c58e57d4590c4c24d8e8795a4f93654d131ed5e51cac90a0298c8c1fe5a8ca8a1cd351a49131cd624ca9215464053e2ed1b1b47b43d2a242959274792687aa49f2562be46952345492a4e9a60a4850ea72428a83c937211ec7521d5a28c87579134154e0fe2b64242974909ac8d9a641a1d050908b28d3093a40922af0ad909229588aa34912252b08b238fa8c31a0a43a9d3e2570548409f8399d76429224e9ec6d4c52a7d14687a7e0f6839069d2455e0479069d1f69a2ec84751ac8a952a310795a47054fb0c13b194ad8703 (by decide +kernel))
    (br 97
     (chk 9 4 3 3 5 17 0x0a715228c9b8a8a397687c2d2e8d94e25c7991af417f4d5c6429a8835ea7c25ca50a525d763ca6e6e1372f92e9f5fc0c23e965d94e96c5c0975297e4ec0ca708d2bcd64297e1ad314e9469f262a91363b9063ca7e243454c52ebda6827cc24ed34bd9a85ed3445ca1a38a3a8a953196cac4d94e4b8b6c150b46c8da164b536bd9f8c917b3342c4793627e96ccd3e4f552bb27e9e8bf24c8d2154f1b908911dc9729c53c14a6a4e25b213a8bb2be0a9f0e25d8579524da63213aaf45fc6e562429991ebb20b2b2425397f1b8bc1c4cd375164229caf5f9334c498c6c3e91b4cca323669a34a1a685fa0f4d4ec8414b35d9c971d4a19097e46d464bd4146ca182919a2cac4e9224aca38bcd53e18497029e0f5926c9d409464cd1b4d17e43e563786da591b485373146428c9d9892e48d021b523350d634936409334897d8dc557b011073d8fe41843c7f31a375f0f695c14a353849906af106a902091b3f5da66126369590a4bd1b87a9c3c9223aa4695a8d7a0a5ae97a5094654a67454c429ca3294892a5494c5195dcb52b8b85b94254cfca54860713 (by decide +kernel))
     (chk 9 4 2 3 5 19 0x008744d46479363ba7ebd204a52ae9b93726cbd8c93114a98a7b218fa7c4f4a2d35372963282c0c4da0e90a7e13e56a6d0141c3d9364fc7ca56989d94b194be0610f5153f8cd35059586986f91a5644a8ca2a9626c717651890a36919238fa26a30794b91e48936ad5e83d88f21d370720d1354830afd372622952e2628f554a593a6f1f4f885afd1548ca550c9890e455313e8a127c874c498a2a7d41c7c25c8d2b4a512e615d81ecfaad29493285a707098a7e875d8a1295071f52614750d2f8a94ad31e498cb547132768990e3aa42226874f49548d219f8a694b213caa29b6384fe43074c51328d6f3327a839494f88a9f45692a2949b25577074044053b83a3f2304452f4b50ea520d765792611246a5f154c52d48d461d4a32b4871b4a52253713638d31a66f9a84bd7713044d6c9b12b4b8393f4c435b1d3d89b4d23548484a58395180a1e7d1bc1b4894d94b1395d04988839188a92e9094a98c7c4689f224a7070a925d065354652a0f2b1054b63f23088ab5224a94a2fd1151c4d7647d138182dcecbb1771904493e83a2a869889aced334dc9aa8b3145602bf026b11b6a933b8aa46988af52c98aaebf5dc7c206ae4dd2d2b4911ed1b578ad2452e25c4aa94ad2a5770724616f359074b4c53b5793b5f83dabca52a5771369c5ca7871485638f84aafc91062972360e17a82a1e52922732348328e5612b3dc141ec8396a8e4612a8125e83a34a517e4694a2d669294b620e8124ca5236429b02fc8d154690a49a8e26a7 (by decide +kernel))
    )
   )
   (br 101
    (br 129
     (chk 7 3 3 3 5 14 0x0589764f56a16a5dcf5525bb3cad0a94dcb74d5399e95b23047aecad28487a3850a266e9183691627502669468919b3f48c478909c53a4694650b3c4593a22d422855a875a823d16a31122fd1e35a7467916a10b74e8ea91a7c1aca350aa587190a1a267a28e30d6f3d8e843ad4a3b0e3313 (by decide +kernel))
     (br 74
      (chk 8 4 3 3 6 17 0x020e7623ebb91a2687cf53949c23f6d5150f46d2750e7a9ccaca4a7a2663e9595e44c246c72349d3b42c24663265418faaa1cc7b265432b838a10a7264835789b28e365ae4e5dc7d9e286508992454e4789dd55415790f139fcb40cd96d84b283a3e01ad2e569fc1c28c8b95b3e7b1115a36857ce22c8f3452821f6ce34c8d2a51666a4f490c64c906a793ea108b26487afa8293cf60e29c9ea653b416461775f42d27095a9cce5d9071f67c84176b5a832b91814e9bb7a832b27624c8b1dc734c922c71323aabc878993f18e43d742d8594153e360b5d7d4f130a2a5aaedf53234d0f07041569520835f539b483a4685b3d2790cc429c83264bb67a6291cd43499a46936838b16390750c6b284cf4c50e4852b43d711b4874d42be5687b3d4f19 (by decide +kernel))
      (br 84
       (chk 8 3 2 2 6 14 0x008f9f98e35c4c5a9459598f1f0b529e3e4ec8d4bcc74ac75516273115e1ccd69593d2360a51890a2a82abd1b21e579471361846d8707459074fd1343d315aa848e922afa9a14d3891a50c846b20e27aba358510fe1dd233f5bc4ca34591f2356a0a23588d51d7d4d5383f9c43fc7d611dc2447b1dd5e3fc4c1c55e6b4cab4262bb46d0f474229a56e1ad9e519624752b0731a642678739a9ac4091aa32c54e4c5451373f0ba98867e1e3a46cd4408d34d27a4695b215a84b67e751ac4c61e4fa560aaa6a05432123a2be5629d214ae1f1313e28f1b95a4e90a8d8719 (by decide +kernel))
       (chk 9 3 3 3 6 20 0x0439a4c90875a933010a298ca343ab467a8464936518a7262af8088756889abd2b4dd0730d428d09b5a89fc1c7b4e93f4f4aaa7a8ac4d012a689851afcc4aa9e55ab715a2b4871a56e0fb3b2656253d42d313b5a96e4d90f4e942274a153cd49891a20443d6e4c56a419c53a04695503450ce4fd07b8906cd4c54258844e0e36a46cd514b288a30cc55b1915abd86d15a9ecec1f69e4cc8da62350f474bf28ca730e4e2b57b4f5311863fc9e0e0995053d49d5a5089998b4c455a6a38f8186cd8385198c6d2319a47cee32534a351483cb5112228e962264b1284ad2beda9b0c3579268793151c9c53a46589765195e0634ea9c8b28caf61a77199593148d3b15e43a762748d1b44ad4e579c533012765790e58c64668ba46986a19aa7c428a749e028f8fa4745dc846d0a72288fa8e4690a7e2bc9a3889ea571342c871e4a3484bb29cfa29c8736c044f9311f5460f64390646a2b1f09f36a6b315da253248d0f4ed1f4ad2742c9b0aa4051547513488d698adc91a5693891add278389db4d278fa7c27e428aa7a98845a62a08ff3b898a78f3218fa3422d432fe26938de85a3e8701ec838fa26d34ac36c9d0b5f86f20d9a09b36cb4f20da0da63aeafc6f20d0e0433888780a2617cfe7d136468fe4f8f641a2a89c7c57d1f6997e4590b439064683f8e67d93cc642991362fd324f8de44d1aa75688b1173b13e7523a49e428aa169910b8aa1d625153f17190aa289cf490c5490cb53108328d13236424097c40a2434e26a18b2ab47f26d35918bf988d30993fab48d448ad8396f4f07318e4e2c4be44a6a46a9d4219b714849f23523284b10a326c35a62875683990e9891a40ced421c49f234b153d3e32c7 (by decide +kernel))
      )
     )
    )
    (br 86
     (br 95
      (chk 7 4 2 3 4 15 0x00a74c4833dcac870c62628789c2c45489cce16a349c25ca38cc0c48a2a45a8211647af51b999454c53322c254f622d32c717b4c8914b5168daf60e11e7d0671cc772dc9945c84489624c912c7898bb1ac98a8a5893125d7a639f6324cd2d2373109f2847b22497398792ec7b4892b0107b2bc892568a3ea3e8e943988955dc64a2899a2cbb4ee63138b8224fa8bc6606d3 (by decide +kernel))
      (chk 9 4 3 3 6 19 0x01cd4b99a468b24298a6412d2b1990691841c55193e94e4853313083b191716297c5511486662767113146a0d3d26511455218987d4f4256bf319193144caaa624c8fa9b8593b45d3142c97a8a98a7b238caec4d91e319263f88f4c483262a55b8ad8be89d04145a68ea9e9ad2f3313d8aa4698a322465f4c46b4ce42898ea8b2428ca5a5347545a62830d6898f28c9163da6d8e4ccc707723c835b9224da2d522ec3788ba29d5314652a0de9723c4d92223c2ea4688a4438a6eba8b1154451622c30a627d2452e2451e5bccd7a0a7a4779148e253c8b98af40bb38c853f98aa442d339089b2247b9e83dc8662c71365292d4f5415791e954c8b704868a4aa878f638399ad6e8b12d48516274952455f4b46c2bcd64b92a8faec5254a2dd471fcaf14abb2549750e8a52e9b19063dfd479097f51e27318bb4c0e2751e4b72941e4bda5a1c3ea644ca853647c8744d2b2463ca568f90f5f0bc9ee56146468f90e9ec644ce3e20e264dadd7623298a265f0793a90e4e6660a147e427921d329b2464493148d4d99a8e1608d1d5362ed1f212dc5092212f218fa26518369e5321f51f1ec908f23da6536c71161ed1b8f98e07f3c899638eb211b5369f05792e7d0b84b9f60e8fa2606b4da3f2144ce2266458a1c8d3189cf5170631dca6a347d224751e26f311168f47d1d11e45c4c24916479ad32bd262484e28c9191c49922491a2a55a701 (by decide +kernel))
     )
     (br 95
      (br 129
       (chk 7 3 2 3 5 14 0x0c734d1112e14d6188b11dada1689b0d6e890ce3b9f53a14695d348f24c7526caa91e4ad169708f4b88fa4f3d083b6cd452e6a9ca4f1d24f2b4e8a38db3d6a23d49588c747475135618ea8ba9a8113a9e8813e92b50d7f117178ea5c2769a9aa7a4d61e24e4bd35359585890e8b8eb3d4211651b3c67c5d2b19 (by decide +kernel))
       (br 137
        (chk 8 3 2 3 5 13 0x042d19202b713a2327d41d5e539074d818ca73ec5546bd2244062a969229c88b988141aaa55624b53a4cc1c4a8b72ed17312669893141d16a190b4c2872d4ad219e92f80897a6e2a26d0b34d1206d4c8851f57a4e51da190e9b08b454894b49551c2c4cc995191243b4e6226410e8b28e664cb4c0ea894090e9b10b99a4d422f44b62b4f4c632c716e57a964b44cd17314eda613345a76d313345add4634c8f28d7717 (by decide +kernel))
        (chk 9 4 3 2 5 19 0x04cc8949b1c26e369996e46c508a12433193cad3e217215e898ade2ec30908da2467ab14a9124854212d4ad1d4b4c62ed304ad333363a4285898a6695699318baec54c4c57b7347d6e959152754d0d64d8974dc4eadd0745c8498a2a9a92e26d0745af43992e4d51651a63170af478c69885794e50d347b33e1e8e85e93e4ea3c791ed6b41ca2a6b319392704bccf0e93c75372b1175093daaa62242989656e13f2108baaaf5371b619334c45666698af416e4faf49d254a199c849895b55c458f64d9429f4d6671d11daea824749d20e9caf6671f1161155e93a579ac5e93b1f29a48a86971709acc5458ba3e17a36a3e2b3b12a9e898dac52c9b98a72c322a83ccd7a273672854f13e42cc4958bc6da64c42631d2571f455329b33c12a6d4fb4cb55d850d3cb525c509264b90acd1b41a662ada0e28d869d149988999327128e4295857b0c4c6428b2d5339a8cf25e3abd09d4ce6a95099519424744da8e66c785c04116a38d8a1095478d6a1a6238af49f474a6a7aa284b9163ba8c9fa988adc45097b4d909f5a69591f23f3b6383e98eb128d7646d4e17a5ae5a1ad3a9a8b5d1e9a4f85b69a67a8413a5093f47a69f49512f1f9da624e686050a2d9f4b25d318e896a5576d38b82de36a32ec51c5d6a14d4f4d27d2045b94667a742060233a363ea1ea11078d833946892629795a6a9f25607d19d4645a0447a759e3c87d8a841926af29c9f83809a7543c8329d3d348f24f9f52ebd05093acf20c9fa588f102a127ca711eaf14ea395c5d8719 (by decide +kernel))
       )
      )
      (chk 8 5 2 2 6 19 0x01ac9719a91a94892449911f0e67d1b5363d8733fa329528c28ca124e32204a1a54c912a448da99295371301928da6cad232754615f4589866a269aa42a511741656a1242996386b28d230511b6a2a18775785f1b6622ed3349e0e176af8aa341774b1b53349e462fa2a839469911a40897a32478c28d1fcfaa1a5c1777950c974c6a29b1231b4d283887a6a99a4f2341c9b38a757a43d1927a639232260a224a166897d2d373fd4426639c3e563f8b69d4f895b34a1244991fca18cd838fe989468aaf417b05ce8fe51a4298c5e36c3256a19438b92b90890af52a53c9b18e2047d18c912355e4b88d26d2151cac234815ec6d86cf (by decide +kernel))
     )
    )
   )
  )

private lemma closed_2_8 : ClosedState 218 (rootR 2 8, rootB 2 8) :=
  (br 105
   (chk 9 5 3 4 5 18 0x02329ea848f264a59162662e284bba7afccb0870e2565424c93abf17e9eab63a9112347c4f926bf8ea6c1375b13ecf1355096f175fb0c31e3a9ec4c29e988a7a6f6b45a849914247a757e6584ca0abf17e47932bd12aad1462629d116a15f831e62a2ab2bf28d5b1d488509324aa0a7d1431d2acbd2aea2ab48e88e942b32750ebf16614956b1c8115abd48ade2610e56af52b33c5697e0f6bf5e9420733e91f2b4c5214d49d242ad2624ad219d92b5092156d75660de98a6ab34aa643da62a6a562f49525d5a0569fc8148932509ec975f89d87d9ca6440a844b839d153251ab49aa4e898e69d28a9aa556717578bd23a45d2725d3a988da11e97091678914ba8d7abf61c2c242b754e4ea283155ebd26ca712b4cb1d8611650d7ccf13246a9eaf15f9083dacd8e2b57a2f7212829557cf4a5c942bca14c4a790a7ac3026d5b4f2bccf29cc39ec9c264be9166f30c90966b79ec4e4602551e7d234b7a2c4c2b57aa28ad07733c952368aa11215469a5ecc532af0bd9097ec3858a6a74ad2848d28ebf254378f64398a488a5a56c5468a59ec8d5696f4515e5397ec3063a8414f31629768d2dc5796e12aa09bd22ada2c4e2f07 (by decide +kernel))
   (br 103
    (chk 9 4 3 3 6 19 0x025f272ec126559468db34bd938a292295b0e6a8f851b356e4d5452848c96ecd1565197b278b86d2f42a2a18ba562af594888b4ed0f350c321d425ec645a94613e91225564951750c9c5195650a3eb78ec0c22d0366a3a102a32ac103174dd074592ec3206875080cb1766a2c6d2052226b1d2053219a9aa628e922a3051a3ac32466a995e845b352b0b051af46d2049585a6c938b526c952b2a0a8b27958495376304aa6c2f6cb5d2d4b79ea4b315048cb0c52cb75467a95cec50c1cf0f495067b279187b2648f2548d9fd192de2e1463692b90a4b1d1f4951452de4a5164e2de822dc92c65274ae4616e95a9459224791c493a4aaea863acd286b39165ba762ba8dd0e8e9394b8fa1c48d3d2f6768e8aba371d0792867b232964e1c4a1116b50e240af4a59a8448faa52f4fec38182327d4090e44a8c4c539214216b321379455b555134aa89a9dc850216ac357646214aba3642ad4898e9214c461a3644c74ba1bc8fa935948c6690e26d4693a32813ea8461881174611e44d2259a14636a43178e94d474faa50c3a68a3214872bcaaab252ad47326a8927e51a6e93c8e3a4e48128d313ea64428fa21c8117e2bc5f909c47d4c8814daf420455c3ecad5e9fd768a9aa5616b3176938a12628b90891a8499598415215aa844863a3ea64a38589aa8a5352749440cf49ecd65e16a9ad649ec9c9191b0c4b88b25d4249d474c88b13d215664bd16a104b1bcaa458ee99438a317ea14896f1d81b2c49493abe0a19ab7255191492167b27918246af46a4f2b121579228ba331b15136a6d8611aa14bc45c8d96a7 (by decide +kernel))
    (chk 9 5 3 3 5 17 0x021d1e4a922ad2669b8b7a0acca328299aac2555aa69265ba432f42c83cf456c4dcbe4a9aa7b2712b90a8a9387f23c992ac972862e9eb0c9c891b1a8297a7b130bb959564194329a5e8db2f4da2627d455049b42d472de3e42c4092685d3485936975f88f2fc4f6be5597f512b71f121529424192e4c9462fe8fa1a264d63e2657f1759c74a089b1ee9e9e8504db5d2f52f4f63a4f443d1f5049bb1b34669469ac756662859cf457d671d93c8c4bd6e26657cbd3d61a8a98a262d77d30c53d332ed9a61d34af98a57c1499918c3335451365d95f2f18a4c6972315e3cc9c93a8a2b266a4e5dcccaf978a10f2c3264979873149e47214f827c972be572709f95b14b70c34ed6e3fa264f4995793d52632292a0cf64f2328a15749d424eabd860ad90abd3299c2d6626449e66143135b9272f0535214fa6c9e922b74659a8984ca933d93c8c489361b43c8b5d155b214cc2d8e13f9ac9c90a4ecd27a4fcb36693e9090b3244d64a9713f3f2ad7e048cd52726d3e85cfc13a50922879f93e59ade3e2dcb325cab0b32b4b7a89572763c7445840c754f4954342d3543c486b2a2942488fa368bf2de3a97a692526a2449b50cab12255a5d6f1d1415b8db13282b5a4a4f9414956f279fcbc9e840d364a1032528b216195f898b2a832515a5b96b3d93c1c5d966879332c7255058e27a5f26d6e2a32f047d224eb34be4da42b78e84869e9741cb7475862a3334fd410b34f9565b98f3d16b3593c8e06cb (by decide +kernel))
   )
  )

private lemma closed_2_9 : ClosedState 218 (rootR 2 9, rootB 2 9) :=
  (br 98
   (chk 7 3 2 3 5 13 0x012f4ee4a94c1ca30cb53cbf464fa13f1120f2f17eb71bcab92a6d170a15f8a12fe0e4152312f27244485114bc9193add19102274b33592311b2990879484a997c1d96c309b23d864a494ced8e27c9523c059c5d25909474d9db1e32a509ea6e0a94c7c2ed8630d7e5585267e13a4f889665589d2ce5282add964f4052d8e53535b8a597a7725125414f27d1761135b51a724185ba956655c5d8f13 (by decide +kernel))
   (br 137
    (chk 8 4 2 3 5 13 0x02528b4bc94a5f250773f9119fa5e47a455ab70795d9364ed1759b1c4f6eac30ba8fe49a1eb341e76146559e5278b8a1a4e5e252bb4fd2f09d438b3949428fc5c50845a251708f37a4a8eab51f28522b71428eb0da6bf0a12748b5b89995661c751918655c4493899d7d4716aa9a4b1f8e8bb4cca91338e9331fc8792ab42ec8747cf4a197ade7e4a4a3a4a99a7a59826d5a2393a54d544eacc92a66a194adc2ec91284ad4398e09bb288756c9447252a15bcbe0ecb (by decide +kernel))
    (br 131
     (chk 9 5 3 3 6 18 0x032c556d65ba6626526ad284568a92547d284ad65c94126ad92c4444525658c75b97b09f3fa669eb2cd397a760909f4b556d251919653cb72d6c73d516469b0b7254912655a0c99487d27a92a432356a3288a7cb74d8b712a50c5d662849f4ac4faec51e32284952de5227e2e10f4312aa2c662221eaac65272de4ab36789124a08d57542994cd19496521222b6a624a9bbc91a7d2ce229f0496c69b0219e48b1fd36ad2ecb30589665dd8e4a99c6456967274fc8c4e9234cd3d2d6528889f2349d8c9122cc075672b4b28fcbc47ec723060549b19655b2992add96cd1272dc93b3cd39289098e7f26cb734d42494aad152734c91a1ec78c8b71ac7724e2a27b3f96eb326c97b4d5aa505a9532f1ad12253558c8fa2a42956e06b9e93a7121d524dc941c4cb4e94a5e8a3cf45e94a54ca61f195984d96e59c9427a92ced45224cb4fc657e33c4f92e5bb2ca697e69cbc2dc8d34eb29384e94b2734cb72a6aa4868a30e1c4cb48d3e4893b272a48d34c4693eb79eca45b893932cb34d7d978b72744fb34a594c9432d3e27a4396ecb2fe531945d42c3 (by decide +kernel))
     (chk 9 5 3 4 6 18 0x013a5d9176d1355a96250c948b85508eda5eb1ca794327e2e93b4c2f29aa4b1d43d2b1f53a1169d24d1224c871bca790e7722d171172fa7d421114d67f2522d4f2232721f171bd2a55c33aac4ee4a9313e499468963b34204fa23b25699165aa6c2049ba2e975097a24aa2c452949c9aa731712795c3ca6a7217ee21c57a09f8bd6d2b9ac759ec309b94a0a16e9eacc4f653232259a2fc5fad448b3c3096ab719a4d90e12244b356ead4bc4d6c6668b596ab72a67e26a4527c911f59e29f515ad414e6473d8e92711d4464e4d9a68925c4751193a3ec711247d8e4745092a9fb361eab21e8f91211229666d4e7e185662055f9ec7c668cdaf9430f8e859ab45f8a8a259a21cb51855f9ec74509370593adc1f489285358e90f16e4f45b99254d45131d13e3f84ea063acda6812e9b34d7e5a53d285514a56e54850a7b6950e6b1d0a8c74ad27cff279fcbc34d35284a36396e47c9d142c728d360a12ac811ed3623f1d3f966c713a4f93626f1f2cc9d44add9b2309d88a9a9e96e9a8a11f454c9c54527888a15b89f28c4cacc48a866a878eb3c43ccf4bd1d4e8cf16433c7f8ea6e8f2cca19a95146c13e9d2c91eab1924bad4489324f9f44f89d2659eb325e33c8e3d92ea1938369f44ba52a14d93310f40b3c4f4ba9f1112752f93a7e4b9270d69f25e1e8954905474918df6723a3a93e8f13ab324e25e93a7f338ea856ec3928a12b433e7f332742acad1b45f9567e11e892853ab513a8b09ea3b5137858ade7e4e84ac446f24e9bd4c44adc4a94323928b75a916cd24647cde08ec7d27485232c4dab75a9169b19a908a2d1d271524ec759e0d73d038add66cd19ea925d21878abc74ab92f0f17f4499e94a232711e50a53375fb0e32cb (by decide +kernel))
    )
   )
  )

private lemma closed_2_10 : ClosedState 218 (rootR 2 10, rootB 2 10) :=
  (chk 9 6 4 3 5 17 0x051acc8912513e8ba85864a97609f53ca61299b8e25313749668fe10b5798e3fa0c9fa2a8426c7f66a57250a995a16950a74ce4226caf9e83e9424acad1b92c9d662262572744e7a9518e0c748a564f250871f5690fa1a65a9193b254f4b78992593acda707090a269b09f26cc725caf95933506432734c54861c9c93a7c14d86a924f4533656890af2dd136388d186b7908c723656257215442059a4ad3b55055619033d9380bb7b95a1ec308561c9d554949b54a8496a7a08d49cd395893a4d8e7d21e2654495a4ecf21d3b0832ce769192393a7d5e958384cc959595263c1d1d12b25cb38398e4e5334ad2616cb09ca7f2747c24666c7091a4c5e262cd2121691a452b21653829cdf2b9185d8f657d062f130915789127420925488ea9754836a454ec312f1270f2de26a992507b5386f1ed4157c4c4f94f2721e9791625c8b4f88b57b0e562b34d13e458539f51a50952c390b2e0ec5 (by decide +kernel))

private lemma closed_2_11 : ClosedState 218 (rootR 2 11, rootB 2 11) :=
  (br 103
   (chk 9 4 3 2 6 19 0x048c9d170878a4a747d94c65115e843d16a146e42495312671927e2ec308b999221864da2d2795c2c096c652199a7d9abb1116192d254d3242af8591950d331338cb0c52e62d3a389909991c84534a3c5e3245d494664a22e308fa9512b2198a94226329893322c28b338ca63174947f1165e903234a88948c71204a49f458a53254db344b5194a852c65313e8409272392888a54a9496421f4a903f9947d1e4835291949502958b84ac8532af5d82476396a5448d211e5174188b20d0b45d414a9211068ba829598abc2bc57cc616cd0cd4a889989312ca6caaa6290a7a1526720d8e216a157a36c31a64d9235159b251065495d5052a045a55373d96a2a9894592cee5616499aa3115064e12a44b3466c8c51e46af12a5794a51e4698c6c2b252c6e9290a668893d4b64695c9c9187d1c4995da4e1f49557a6c22e5ad449b5da4e49523485178d9fd3e464954953114b2b49c2a65644893cae4a8cc44909435445bb3438b0d279ea4b2387acc24e54a332342d5e4549549448e7aa492396a2a4f56d92d148792f57a36c31292fe5e2a296a16af4acc44d92698a7b27958aca850f04ac2d5f4521e95c9c46487c9e462ec9585cc642cb (by decide +kernel))
   (br 101
    (br 97
     (chk 7 3 3 3 5 14 0x119314b708350abc99088b347946a4e6293346c3c94323066cf5551f499c9d424eca42853349471939369990a7c4f93a10687a4e4996ea12329d4ae52284c528b494ac335214fc6646247214ad3206f3267e97232236835093a4cabe16b3092a8a9ea5b3f1ae5e18a50c8d1114246c2c990855091b2990846c3c35adc175224e91a4cabe26a9 (by decide +kernel))
     (br 67
      (chk 6 4 2 2 5 12 0x057d335693ab727c4f899ab56f290464e6cd34e669895f2f12e57c2c24e9fced2144c6f5789712e4f9746f668a15b89f083579194959b3b8885092aaf227330ad57926b50ad57a6616b3 (by decide +kernel))
      (chk 9 4 3 3 7 18 0x02464e2a4c7898c799966b708ba9a6657a7c5387f22c0de8b9991a3fa328d87fa3b3423692d4e56af267274f86688b494a14cd0f89b1c13a50c4d5e66c84b35bca46491612b51495192a50619a4da5ac79987d23293b34995992b24e96a26c725cb349843d3d2c4cd45b1c56acd6e25424e629f5334fa2649acc4492e4aa66498af2549345b1c939532cd273353f2b88cec1fc9da2e2611345ab4712855e998494fe3b9134cd169107f47d2250abc9b639454c64225c25aa4c9d222fd132ed36c7024b5f87a9cc789cac95a4f214992524e931164664293ccd2b07d63a56af4fcbc0bb4f92ea6c648dadd276693b34c94a9b1949d5e59d134b4698a7cf6522629b49ebe59d614cd3d30b31a68cd49c94a9a98a4f4f13124a7d4f8df5f252a094eaf09f2c54f1fa491f27c6252fa2a5a98abc3d89f2bd1a11fafa44b35bb342df1249c4ebb6319a89c3d8e4a4994f51908b2649fbf8af916994a84ec653d2347d2555f3118e5b898a529eb4cb74655e57e1f130932c69f2dcb54d84cdacb557a822c4a72dcb515a27cfa5396aafa687d2cd29a2c9c12e3fab4bb2d536599312b45ad334fcf54593845966715b85153cb54ce32cd9084fa8290a52952d44a8b14869a2bb4994a7a4b5294f54d9884b67a58a9298d4676af10fa590f2ee7a24d3d63a8a968a2b4d2d4f55f13012b2d495769b4f850a3e53a62948bb46a7ea2cd95c8c1424e92aaf5992d484142cd4b85754296c4d264db1ca913f66ace6626c15a6f968a190abc1bc47c6f56dac81aa8af2423686f5f87b4aab456a4439aee6249b1c263230deaf4aaa44552d2552157acd3207b2649d57acd6b0b (by decide +kernel))
     )
    )
    (br 97
     (chk 7 4 2 2 5 14 0x013647a9429c5f2534346d0b2250e25ea71ec8b1d62629c64a04711d48b9083793d97a9c1bd0248abe56a91264e8219d5224dc5f4b848abd1ebd2168da5614d2e25689a428ca054e25ca13b9171713a3e932244a14ac2168a818b838a74992457abf (by decide +kernel))
     (br 139
      (chk 8 5 3 2 5 16 0x03786f5386f5ba3e2b58f210639ac955697658e865051595cbc294438f252aed2a3151a177254c8832dd4204aab4a19297522255490ee4698b2d29f2917e62cdc35cbe1604b8c98abb15a62942a59ecb7a184a9666294ebb918b5a4650d24c50831f54a5f9632595842c95568ad50cb748d7664c8485cbcb58bd2654da387ba1afd1b25a5fa9a97cae62af0a75d932488b32657a508bb46850d4f48e523ea674914952c64538992fca73788b5fd8f31568a70c537abcbf9587f2bd19149579492bd6631c2deca91282af98ab41237f4ae62a4afc17f491333156a56a112b4589132445aed2b538915f84392a8d4ad5ec5968a72bc7b2fcb716e5f8b797ebfd15495053f4583165b6f2fe96ad088a62ada282ccc53dd069747324132b32a47729c4cafd0e5baec5ae8aa5a8217f45a3cae4b13 (by decide +kernel))
      (chk 9 5 2 3 6 17 0x03226294e98abc8b444244f65da4216725484bda3892d2c49523539395e1132a4c7489bd21226a529c486268b0915eafc13145a36ad52ace52b702be34a458f4b0af2a55ab721cd6264ad13354a1d362872109590cc57608aa36c62dc87a5a9516116c78984890e6b0b7488fa8b16549a6c57a26bb5e85d07d9293273044a9e2aa6cc6572f04a932c756976599295b8b743852cac4feb221cbfa4cb51128aa3c8410ebf2eca5af96e5ecc415548b1e8a0a547d14bf95a6f290ad6397e5b97a5c4bd2222557b453e859a3d4a2fc45942b343ccc1f56611e5fcc55a21d429989856a3ca525cbf2448704aab52b5292243cce4e1cd2d4855d25a4b6a33105992a4b2057ea15791315e14a8b2555b210574fabb439320af3e94abb2de8a484b1a6acc1669795a7d579224596ebda7c2c5b8de29ac53249949cb329c2655a2ed2a508509ec6f59abc0ca8b2bd5ab79093144d5324e89a5e8f90b1bc955794e4dab44d91f1fd6653b258e2bd1351c57aec8b017cfb4104acc4714b4d699578242774cabcb789916ad0264ee498fe8f92e6f1f48b569769b099254a48cc4c92b675796eb35e896af4994f52918e31c95568a7598949666f4d8a0a652925f4d57cc415a59abca737c4ca6a5258a7a89c965723 (by decide +kernel))
     )
    )
   )
  )

private lemma closed_2_13 : ClosedState 218 (rootR 2 13, rootB 2 13) :=
  (chk 9 5 3 3 7 17 0x13f1214fd4b0b351cdd2b57c5d2f2565492a5988ccfd318b81bd1f2f51cb32733f22a21d474e66e9f88ca3d1597ccc9fa5e4493f96c5d8f130a19fa96274712866e2cd2f14625e5e25ca33dc5d5e214711164ba7425e2ea11068961899a3c45a228ea5a5b850a3cb79f85253f25d65472de62263478acdc909619fa560faad2f62a96c9c17b2d9fa6295843d745baf62b2f09cab64294ad25b9219f841af4a12b4b72466213a5995a5096f3f09d34933319685ae96b34c63b1789afc1313e9219aa5a97abe2e4851d1134892e4a8a2abc8ed2c44c953dcc5469796f171669886f4b6c297912995fc7c4ca5a2aca323c9891245437d553156a658e15a99089968f6955f81bd8e915b86385095a37acca92049557854ab522a7a663e4749d8cb2c4b93a1663ea74275464ba248b92e43a6ea1668989133547422e2eb308945902972564c61e3aa3aa122eab102a361827e8b28e3a5daccbd205360871ee6a1bd374bd0f9989dd2d4f1be2ecd4a83ed152d15298c7490a6661887b0c2e8d6af475524ac6596cf (by decide +kernel))

private lemma closed_3_1 : ClosedState 218 (rootR 3 1, rootB 3 1) :=
  (br 142
   (chk 9 4 2 2 5 17 0x0bd24e9ec152112128ccf23d7b3705191ebd6388f2859e534fd23d2557cac3d8249d69a7ea4a4943dd375ea2d0a9b1151f5234ad7aba84ba9e25eaa857b91a28229e4da473f4ad0abd4960b1f2561174598eb922e8d7e90545d3aa70ea5d98e47c57a2a7fb1d324f827d2e53bdc5166e8a94f215b91522b2145c9b9fe8ba8d1f16542bdd7aad09381a027c8276a597c0d01639014c5fe42c2448356b1ca54bc52d165d88f52e02ff9b9394d5274f453e0a56a6e9090f014d94b48452a8cc73e4978b83c93646ab481a950553852a9c2455a98a6a4fc818dab94953724e9ba2e98a9d4a4de46c79584d49f4e5454b95b9ba7a099559524fa5e0aff1254885cc8d314693e4ea9c2e60a40c1b5224b9730528d7a40d5ab720a5b946173054dca3479364154ea58fb443fcc70a781cbc1d64a53a62405323e8992347b4ad524fd312358ef72bc9f09f9942be4f1580c8453a5e2458e4f9fe8aa42b15687f93a9bd2c4de3240d158fac5fa2b6a18af9598f011232dd3b251fe958a78fb460acb (by decide +kernel))
   (br 130
    (br 101
     (chk 7 3 2 1 5 12 0x009d8fa9c973448f27c1239c9327d4a98a504a72644ccd5218f893b144849f4d64e9d80864c9f29d3a41d2b2792abc12a499f54f83a3e2544abdc752148d55883a064590322e3e8d4949d5bae493935346464ed492754749e4209b54895506431548c91b463e50454a64255624cb1c10f455bb460eff (by decide +kernel))
     (br 104
      (chk 8 4 2 3 5 16 0x0a1c8449d4f2346ca7836d0e4f2508f0a590c9d7a5384ba6c4793692a94a75c8a6a5aa5097a4e8f52c852363cac36a9e4fd2f29c52d66425ac5391ea592842c8354a9490a16c308d4b616b70a55190b5b92ebd938a32545b88f28643cfd2f529594a89723ca35ec85255cc1c26a62c8d214d852c7b5248b255525e8aacbd290ba47ccd4752c860eff25a25c9f0614d92eff04dc86b612e1fd3e47c85fe42e4ea55e8908ba3891e52af55625d075d88388d3fd36971ec03ed84d21f51e3daf48d1764292a944853d1c5414baad72202bd054d14914ed1a27b7fa0bfc5057a112a092eab46ae42345d2f97244a5a92a956e4f42dd4f49d1a52ae54f1f (by decide +kernel))
      (chk 9 4 3 3 5 20 0x016f2706f27d3ac324292850e468daf491c8536638971264db3c0fb414964eaf1332474f22d7a61b1e562ac8524255d4742d35a0af49d13a22d335ea42b74963e11aa931d4e1528f2664e545526bab694e22b4913f1ed8642d164994f212c327638bb525527d25e67a7e8f93647dfe21c8f49d1f4bc27ebb1ec8bb6a932114a6194e45cad525b4a2a9e256a7db64e9794953e467d22a888a0a676d9394ea7a3d8e8d09352c3e8a2ccd2f53eb77d3d94f29f272932f2831f85817e8a85a5c93a4c8f2be5630c712dc472569f9217fa4697923a79f43fd2e51c7c97a4288a3e95a3d161ee8fd8445a34a1a3e47a4424586458c2499c4854daf4504fa9791e29e97a57151469595f2349c4b95e47c7c268f61c48b4690a9b5ecf47f93d485414ac49e2290b0c90a2d7a54a7453e8a49d1f4ae8250e4223d67515412672353c5ec9c57533a2cae7211fa0d84ba136bd11649ac487429614e82748faca82bd21c4da3442a462163eb19ea545352b5489b2c4a54a8a514ac7a7c960eb924e09f50eae93bfd36959ee455236394e272c7246bd2164d9466388f4ae664e511a08a9a5ea5928f911ea553c9c1174f92838cfcaf29d5209188a3d7ac3047af67e14b335058eff8392d4f44da7c4d5fe9da4e1119a936ff49d2b4fccc2e4de5e88ac9cff4fd0452a0e8b1562772f1fc9f5454a0a53ea5aa957a0f250714950393a9e3ec5 (by decide +kernel))
     )
    )
    (br 94
     (br 104
      (chk 8 3 2 4 5 13 0x02565afb26ac326a1748541a951f25e4a92f12e46e63598f8a5c644dc8ca51372549f52a3c13b014bd2a979a8247352553e3692f199e845d2e4c89722d3352bec27d194b91a4bd531329f98c7e42ff10b1ee32052bfe6a96c653626b272e49b95809b23e32a57fcd52d8fbdc1a63229690a7a47c666e26aff03f4d68551a429eae63e4dd2d11e96c7d4ab71634652e91a168fa9e23d6e5652f52c95a5cb793890a3d8707 (by decide +kernel))
      (br 98
       (chk 9 3 3 2 5 18 0x04d91a3b8f31546c950958aa7e91c047da5e9ec651111593a461333ec9ca7a672f8c92d09f4a84aa964f15444b2a8f197db1c0955794a499364cd494d45d94a954fc552f7d8a7a6c31e6a4a9278abee3214a96a7ac39b8fb88a46ff1fe1159aa6e29ea4a965aa309f2bca59aa6e1faa54de5a9509ad2d2752c65f614b4f1fc42d0691a2a7cabc5788352a6e389f2918f9565234aa7e5649c4a8f67cabe5f170fa24e9b9073326c49e2a9bbed3e42c1f54685a5e9ed0412b455044ac9e2a49c7b52a5efb578ff26a1dc83acabc7b14a106a54d51557a46a34be2f1f040b1ca9abcc38c87fa8e2250485234294ba931fc8b0b949d8e4da5661a3c30d1e468308fe40974714a93695abe2a2b52f0c34c4a549e564de2ea3034a95460ef171bd2b0e2fb5055e5047b1bd1e23d164da565b0709a91ea548e32088d064f3f23296a2ea58f9272832d30e0ef7 (by decide +kernel))
       (br 92
        (chk 9 5 3 3 5 15 0x0214950a3255338ca7e98a46187374fd339093148c45a6695267218f8a7a568327f1f8bcd4908af28c51c5e56243610a33e9531ed2a56d6451d063e1877715a42c9d371512e12a22c9b256a7194459e4658e4be2e1374eb0c9b47ca312f8ca224852f29b197fa5d2745c10b3da2c852228ca3d4a3fd3749d4f51b1c20d274e9361e51a4891e15d2ea5e9d2352e5191b42d194aabe6a4cd2b1624d52ac711628e66468312cb3b4652eff0c73fcad24d2a5354f4ad622771951d1c26aa0c84a3276b14bc7c12e9b9face0fa9728d4f2c48d2558e24c5f0faa325c7b234b11e49557c9c25c2b47295a8d8e498b153ca32555f178abec528a53c9622c5364a9215b93d17ba2ab230e7b2f0cf1f69bbd9873149c8ea0838a82ad04b9b5314bd5a790af1168f1bc72238ad97a8caca8a90a4e49ac40b247d1666a0a4e978531849398a56ca11f45a5e08b61d250b47a8c8d18e42d5e9515e4aa7e9b1464dac69f07 (by decide +kernel))
        (chk 8 4 2 3 6 14 0x041a5c9515b4f92a4992e4789da7f6b09f3cd34469c4fb1512f96851b1d1f1072745e2a47c5ac3acb642834bd2e564858de9724d2aaf12d9092a25c71255fe5166e9b07b4a90a9111f49c41c5d5e2328aa16954dd8e20c4aa4e4d9853ea51212552f7d9498b932a0955525192c463945a49554666f2f1629115e47922957f9494ae4e13648a9aa0d14a09224c9162346f1ed3695988912648b061254992de622664f0b0a6aaaff49e928ca2f2f5288f234832c44991a3ea9e478751c5594a8954cabc11c82468fa9392f235274788d4bc991f55e5052f1c6629b24ea784ac2d2f9887929b0ba4a32a58ac1c4c44c8afa08c71751f48cb52a42824d3e4792efb09facc7c9088b1b49728d1f4f91a7d1273d93e47d1a11a611c48f51847d3e46984714aabc235fe3fe0e29ea0cfd2b54e4e4fa6e2b01 (by decide +kernel))
       )
      )
     )
     (br 98
      (br 143
       (chk 7 3 2 2 5 14 0x00f746a3d294451708928e2e92a22af11a88a9c53a7a20640ca998a9d367f95ec922e2464a55e93a2a3ea045587dcd55e22a97abe2e8d29d2a1fe919228d5184d6028d7b84f52557c549148cf788a7c4a94625692a8e0e0952a4a39aa22ff4953e12b4fd2a4fbec19d460cf634d441c2d2b1726a88c955e20440d2d256fd9892593a551153907464a7a4f254ec2c2c6a766a9fc45eea5 (by decide +kernel))
       (br 131
        (chk 8 3 2 2 5 18 0x04a5110a74fd47224a128c8b7cbdd2f262498b94a5113e4c31317ca56a3478979b4ad0f97ba3d4e29cbb24697aa69b28cfe2f6f959d174fd532e50e2ba4393af90fa47aa55e14e7d4a897aa42a4a74ebe47cb449593a94978a5a5ef945d0398823ca797946a99382764ea74ab243264a94838a1e222628f2bc8b5758e14657bfc52dfe2555e9294ea54bc102a79794645b0e2e565174fc29e5223d4ac318692c9da208f29c959395ea515ec395cb44391e23c478a63dabc8b52986102519264aabc15aa530e9ea78b82548123d5e53a94c39594f2348922c5d11a2ea4a9512a92a8d8f151317c88109d92942f9235873d (by decide +kernel))
        (chk 9 4 3 3 7 19 0x029a525f29593f4ae5a2347d24ca50897ca6a3b90643a7ca9254ad8abec4566a56a57014451914a15b3b1f21455192aa596c9df6095938af22c4a94f272b54afb4c62a91a068089289acde168189892a40cbd2340d4e9394d7da96321f6874dc21e4b2788b1c494f953853a7c1062fa8c872553e1e49f2b54ea593811c5b14d0e5194a2fbec8322a7c87da349f52a9d8628c3ed4a88a9d724450b4c428e2a4ac04f94bc409262ec7b20c932943d94a7cd650e22a2324497c7f4954a9f0a52764af951843a4a9f2065e0fd448bf4524c26b4f4e42dcad25a2a32a54abec4550e989464a9f2a757c5c4f829d4b254b62e08f27d2b938c39a93526b2b85a96321721534d93a2f1988bdc4fd5b51e6a96852c6c9ec9c192712150e9aaa4469525692a255292b54ac78a8a4d34a48a4ac29f14da4a966a2baa6947499495b150bb254a34f844a8c955295b2d8b9375642966e63a8c4fcf6224bd231869b8226cefb4dc4bd37a6a2ac39aa2e3ea0405da693b356198e175a28b8a69464acd446d3b5190f2d49c9acbdf6a5051a7b357d89ad35378bc463248c4fdf71711e4dc5449c7dc5d2326e6a969a28d12a8b91a96b2602ff (by decide +kernel))
       )
      )
      (br 138
       (chk 9 4 3 3 5 24 0x045d3b4c51f101202a14692a58a9c2551f5791f7fb2c2c5352352f6392ab908b2ee0e22d1f505967d845c1c6b3ed8e52cfb47e2e3ed3e2a4cb45c5491e8f8a72a5924ec3ed07a2a35250fb41f16754bd1f2cb311597d95247a6283975321328f29c7520d2632d1f1063fab24fd2f1fd1f49d96949753f2113120c8d27d8ea30469323fc852f659e4468929c43c91a41c8f2e8eb414c926955788f87f29e23214bcc70cbb09fe24e7fc853e113211e4ffa0a64fa14183a327dc8483c5c9f11f466427d588ff107649564694e57894a34b195a541ed2e4794e1ec8f4caa42c64e53a5e9f4d80d641d051ab70b2979f620e9729c759093f3fd2f6389747d2ab15cab4928fd2652523d2a4389721449e4a4b9494952742b1d6220c7b08563a2e33e429726c8f1251e6429f6184c8ba972bc9f4957611707262254ce42c5c4a93f27090cc5771f2c54e1214be0e53aec29c8f8388d14efb5da5422d6251893c948b50e42127478d661264894a88b4854e07ba18992c64b211b49da4e4ccff3d91a1fe7f589129529df6c71213093242d16b70611ec894a94e9f568c746d2b1e4b109591256a54b11128763cfc28d8e163614453b9092a2555aff09515947a1ca32b2ad63c9c25e6a16246a5d9f1f29e4694f2f921255317fa3f170b16390ea723e51a5652e4a9895d9781edf650a35250734b946539f4268c28ca8e2231f5396ead0fa8f9088f29c9325c49e9a3da4249ac42b27d99a6295a5ea30a4a5f4f49e9a929b58e26c8f24c479ccac994890fa4491146a1c44a9eaca8d520693087a498c753d1756d65254ac1d72a5 (by decide +kernel))
       (chk 8 5 2 3 5 16 0x051405544a541134583c855e49d3640c28a9583abe529909927e425191f9d8af27f1f09990a7d0793c442a49512f81a4331838fb24f072632f20e1f71145d2f24f0790aa55ec90a7648b73ed1f4893eb111e558b724e4da9e24cfa29f418fc1c25d2a9dbed62b922e5788ba4e7b2c58e4dd174c5274f90314d9094657937531035d98e9095e64cbc28c8a9787b4be4294a934508f29c6b63a074f2a66495e5ca5453d113ea3e4aac4525214bd8e4ac9e0e5348f24f0710ab92dc9f68a94579862bd5a29d3d5c89f0af28537988b988a4a8cb1c528c728cc95685254aa14fd8614fa5949acb1caf5cc5df62173f09f5794e98c7c4e92a29f038fa82ff6584aca78b96ec323e45d1f4f4875398e4aae425cb78fbfda2fd (by decide +kernel))
      )
     )
    )
   )
  )

private lemma closed_3_2 : ClosedState 218 (rootR 3 2, rootB 3 2) :=
  (br 103
   (br 76
    (chk 8 4 4 4 5 15 0x01b4a183a3aa5274b71febf04bc764a3a8aec74e223a4757f25404ab2dc45a425faec83508908509b54ac32dcbf53c0c1211f54ec32ec4eafe068a8a185a7c4fe4a06d4e8f2438a11e43694292a169a2ba9da4f253ec7521819f68a92113a834949e94524b4195a421a53b238389aa8cbf272f72064d50a3e8699593a834050785acc11aa14ae0e818b37e809ba0aed4a6491b074bc81bf5159190740dfe0a98df2b96accbf4bc20c8f22d4559c1c83bf61695 (by decide +kernel))
    (chk 9 4 3 2 6 18 0x0a104592b6ba192f9592b8ec145ad3526a7524d3a50836a6a459834ed669793555c749f12197b0d4b0315f4bd565dc7c61becc914e1162570d4292a92a6c1ed2ab310d23d1a59a9e0a07b2544ce730d5c90d2454f054a43da46b34e92b25a952744185d5792a13681c84955da3525508275170542c0632b63906c340c4390b4ad274a48741acc92a1643a44538ea4d9064552540d724144893b23256a4c2d66852ed4a11aaf26686834a56952964a1254acf52d9483c8fe398494b533293513da5491216164f646b3246a764c1c63a1a23440cfb9790ea52749553853a671f3ec139acc7d1949606a5045c7c97a9e071d5c842d4a4ea332914f85c8c81a4613933a56171f0a0c8d434b5335293a095309023c922a527653070a1a1d4b1d5989d5fbf40fa2964b054356661882a757e1868d494419229498608394a05669d24210e8b12a92a469499c12d163ea0d66a513d4352d1ec958f72912b92c8d66c98381bd2a4b55d204951022f98e7d524246999bc8b968833ec1cfd5294202950a7d7ba3f3912a1bd07074eacc949279aa3a43542bf8581169dce53abf31dfea306b48516928ab1171f81847a748331d0383847a0e9d20e1a20e8fa42116919186d8288312347e728b858692067ba2c4ee07254863aa50d21a4b220685a0f051a48148a7566038c2c69282a7a427fa6e86a867ea5f1d45847c8f1c4ae9a6071d4164a9d5f823c8381a0ea550848a2d0d1420db0521d4a47d1a22c874ec0d4eb7 (by decide +kernel))
   )
   (br 97
    (br 131
     (chk 8 3 3 3 5 17 0x02529d294b912f15f134853223441a26a12bcaa90645a76522532127294c4d4ad102fd07295368e53576a90752531352b1c2ce4b6268da7e428bb20c858aa6299688418ead15284fd0610e8d5db4652252af14657932a995889a949b889a86572963a1b0b0a362834c045d20d2b4e93223cb75288d4a44fc8697a5625697abcfa992e485029aa48c51b479bc4ba1656a56894950cbb4fca4a8a5d8992ee669fc85294f5252152f12f11ce24c94e2648d57cad5211b5c95e45ce52f1463a91a4e92f5495e53cac15f7f389724293653c8c95a6691936bb8689ea7249a272b4944da349589726cfa1ad1aa911e9f90aa6853c8672a563c14125a4a953624d2b21423a6c25e993ea9d23548a3256979130515e11a43aa4812254e4dc8e1a1029ccbe06c9 (by decide +kernel))
     (chk 9 5 3 3 7 16 0x044c324764590e358c989c2c284b94965689a6e11ea508d2951e05bbf67f1d4bd2989a8423b3f89a565185192b479d65eb985844d4aa12e494a8df6c701e5a24593f3747a2644d3631d21089a3a8ca6c2427552ae58f3923c9f5184be731311d48e8609b2ac998ea5e26d10474eaa52e4a189b1c9f7e844cee992cea7a7e50cfb284ee27f1381a3ca928c28e79484a37da7e36484a50459dc834c90a20d4a0ce41506a528c9727572031ca9b89d67f1d4a44ba650350c4c5d8d60fe5dc0e261ae864fa3d6eff1392929ba732f9492910198a2b1b4e427c6d68a069acbd320a38ca5c36a8e0ea6d3f5429c8754c53b2907b27e368aa269089ba429744e06997f81dd531b4e4566364ba7240c344fcdb350754c9424e89f215319a8a5cbd1b90bfc14f3f12f312e65f038e93f0389b53f0b17b22c9b4bbfe0abf14ea19f6097b5c75134a444cfb1f58ea548cd108b4d9f72f14a44a469f5192d284205424cc752312d50ca44a5ff431318ea260388e68b2052f394eafd2f11335a9d6e27f334bc5393f2318e14e3b9524f8a12a5315fa660616927c7726d33039ac764af7 (by decide +kernel))
    )
    (br 91
     (br 127
      (chk 9 4 3 2 8 17 0x020aa09120b3019085d4153e9d08a48a429aa3a82abaa903ace4854e836a163a4d51d5051f2826b20d1a14d8e9d4484da7ea0d4ab904b9d48d1ac44d2935a958e052ce52fb8c74c911f4fd2f89d06064a51f1728d13b2ae8294a9642ad04c606909029741d3a4850756afc469069a8388ee5dcc438c8c8920e061129d90815e5d98a253e2442bce213154d2e3a2be8247d294754b21023ccb98d75ee295319091d4bd2989c0d5a07527d2e83a7425cdaad5f81b4e7212265fc0d4299026f4d2ea2641a86520ee8727a28912989749b90643a26fd1b53225e9927e0a26b1d40491082d357680a3aa9087244ee04f3990ebb19c774051221c21d434c60e42a6a459ad1d41843aed0120d1e9927c17c839b9378fa0e0879fc7626a14688999c0da8fa691a9123690a26830b944cd69b855916b92451b42d1e11b1341c744866e41a7d4ad1 (by decide +kernel))
      (br 100
       (chk 6 4 2 2 6 12 0x03791d54c948b1964391f4bcca44a645490e4fa1a2266d48c892828fc0d0753a3481a1a42cd65382cd3f2348ba09524cc2c39c0e2653d23264a717deead (by decide +kernel))
       (br 133
        (chk 9 3 2 2 6 18 0x03ac353f414a927c4344bd392fa066a083a5f5b4dcba41a8652d111d47d5247c8f04fa028f224831ae9a8eaa41471f2f90621e0e89a85a28d023c8b34acd038e8a6b44af46d044b63e988d60be914dc8d4751f4785193f8290f0744d0621d5d4b482a2643d1d1f030a14da4592346d2747d13a3a4449e9e8384667f1341d1f96ce452516fd14f7b8d193a3e4e6271d068c9e0a7ba7d6623d2d0b344d394dda245a069a88b8fa0c89a6e8fc757241d3720c35c7d1d2531350a942691d205665c84e60a8ea0f0d5042e44b2052e83afc0ab2063e2b526724060eb345a742a6ba11e612246b53d4a4fe521969b9ad1f40c1ad4a9491a14a94a4f55378ab49d2959c4cbfa0ab47ba5e44cf79f97e0d698922509074d0891de625086b9792f244fd28d1d8f8bb1fd1d47d2f47a34359228e91e0ba47c1d1347506a56883bb446d22439a0c8aa3c3dce6a14f8344a97ba5f3125f370974eafc978a0a757f1f818912846d4048fbf5131431d0ce418899152247a940bf369dc654893e9d5986d2946f1ee57aa49f0972cd1d47d7e7bc0d5a99 (by decide +kernel))
        (chk 8 4 2 3 5 14 0x11d0974757f3b31c90a1a50d66535254f8a927c4864a9d04eace3a99819035384fa7450ca781a9f1d52c9c216062450347572151a6c749f6591d40d4e2773f5fcbc13eb37ba5e4bd25265961ee86a7c8c45a4646a7e27a11682aed1e062769f09f5053b01474a593d4fe465dc0e4a40c81c8d3b97c7c0f6b3266b651d96274b35f8bf51e86978d14bd258fc6c56c4e91b4729e4e12e4e9ecbb2ba8d94f478f91f1519dcfe5f13123a692f54a1a07523e914cb449091f1ad32a9272c74351a202a92442e90a4c90252522b308b9cc353a1728f4e46b11e47c7f5994e8da448d27e2832d1b445a368e8352848e9a2528fa46d122d3252a357707 (by decide +kernel))
       )
      )
     )
     (br 85
      (chk 8 4 2 3 7 15 0x097ab44bd5b1d46c97a47050792155a82b1c898b30a781a1a89ab44ca26a58e94d23e25e8f24b1f5ca8ca726429d254b9124c966cb82bdc0957bae6560754cabcf7658c71a291b2c9997a3e3463614aad131224decb10d95a4f2f0a0a2d334bd5ac72bd930b0952e4a590898a5e93a3ec92ee060d697ab491254cb6388fa7c4bd5ac79991547431c9750d4144d1a285138ebf436847ae51acb1969d172a568812a775795a7bb2c44d1ebb285321fc892ecc914211aad3f572206891fd927705054a81a86ad3f57264a3d16ff (by decide +kernel))
      (br 100
       (chk 9 4 3 3 6 18 0x0264fd4f897c758e4990f030a36296604fcbc934ee060a7a2e9b2f2733b86ab4b38ea2603dc7c9381ab51391bdcaf09fa1aa90fa5794ec712637a565e0cc7b10e29e929369729cfe25e3e15a49a5ca721e5f030fe57cac21d4d538f699c36470715d4b5964581dd0d1fc959c92b4365e9712e8f568812141f47f3db2c3dab44fd3547a65664ccfb26451c34bb09fcbe6625e7d17d5a25f333ec9947aa4123411cc898a35f27296c1448a260e66f4aca51e1053e8e66f4b827f674aa3d32b38384a4a29d9162fab423c5f56cbd3e254812248514a4aa5242c1c51a26fd1462669722e7e4a51d4ac434de3aa7f391ec4e6830716d37a729547941276fb3f845a8d132563e09549df7394f849c7d83a3e1ac8f89a6f4103e9be273397ab58e094ace8254a1a0f6cb47d297dc4c48902468ea47c8109f4695b297da8c27e95bed5247d3e63cbc8693f050ea515355993e9957c2c4f90e18b0708ea5cfa4fab6661d441cd76b0929da3cf71ee9f25c9521d320d69793e1dd1ead459130d689a3c62a1c9f7d8a30faa93f425e93a666f1f49b839154e5312e32f4ed298f9154e5274a5f614153ceb2d287294ed3913383a9e9dcbc22e5a97cfe2628d2f44e3aad6394f097c7c5265e29341949398ec4d2e09dc4e82974d88f996a7cbd3ead132828cb4dd0e4baee06ff (by decide +kernel))
       (chk 8 6 2 2 6 19 0x09127c831f4c74741f4c52848f839065193e4a9faaf1338ea724a82764219e5b398391d23e242759cb1c83236a925546206479068b7eae425e821b5214a449d154869228d214ccbf0703aa2c12d358fa6345d06e25265222e77131215c92150d3b4a626fb10a369133e8908da7b984f69b638639f48b8192131d3e0de45a5c9b24d0307b1acea4c51f3ee52c74aab4990fb5693223e4d90f07458899364a8d68b3f47ea1e0610f075493ebb (by decide +kernel))
      )
     )
    )
   )
  )

private lemma closed_3_3 : ClosedState 218 (rootR 3 3, rootB 3 3) :=
  (br 86
   (chk 9 4 3 3 5 20 0x016e4fb44fb938fb9da32253332643fb44fb1f6270b085bec49ced722425c9235511e3f932a514a99add232ae2693c4449d4f8ca568f8b3324a512a166519fc972e54b3989c5ca1a4642d4a8097eff07b2964e48e2644d27888acc4c8cc452f47e2e48ca723c4ce268fa2e53a949f6494d4ccab27d11227177f84688ccbd112adfebd1137fb267ac512e59a5e5596e4a848ce448acca2d96264bd1f4ad1325572245074bc5550aa2ae4116972ac6d16e7524d734d16e4a8b725424cb7a28fea7c1d7289af616090d55335ec2c1453dc5d555e8bd2356e5582fa76bd2dc52e2655c5ca793a445554541c938459d68b3329d175b92f23cfb27e8f8fe975557a1173345ca755ae425f2799a269b8884bc2d930d1327f9925385faca852262c4bd8c8adc2cc98693e979c813733869d42156b489960bf999369b94f0d17b1f27d2f45888971fecb978b710b29e9e4dc3480cf42174f9fa4e97a2e53c644352e4fa03374ae9a2670b266ff1f49786d8894e2230d4b83aa330ba6a56b127c2271145a6697af43eb26aa089c2d6e32d9285988a7406461eca2aaa1ec4291786ce57a216222f5329127c9b5993148411e3ea3e8baec44a752c740fc8b45e1a4c88f49c83a472f2471d2768b8ea49ac57240c6391690cfd2312351e2693a43075293f25 (by decide +kernel))
   (br 142
    (chk 8 4 3 3 6 16 0x0256f933d4633d1e5894d4c4f922e3aa456ebf0de30c92ab64db3ca723e2229698a672524a2152f1329d1f5b946b90a31ed624f95645d014944466a4cd1192a456eb310e53a4a64a16cb0a75b8b728d722dcb926cab59842acc5596691c952b8087d25d1f4acb916eb36582e51f65c3465c051b052269a9171956e26c899367d24535889393fcc326ca290b1122e89aba1468f92f5b2cd554de227d26e89a6a4d442aa6a58f6c38896f0d5f886afc8693d89a3e4351323eb348d47390a0a2c7d30c5550a9748c45ace2633c55a97331d61a25cb348e3f110a34b96f2f5c899afe02bd1464d9712ccbd8c8a30ff4598653a6c4cd9d479669baab19889190835b94654b0c8f92a56a5 (by decide +kernel))
    (br 82
     (chk 8 4 2 2 5 14 0x012b859f69b82549f2de4f0b47d1945e5a89b4427f194780ca8b5b9ac4da3d0719e72216a395ae44bc93a2e9ccb5f642cff8c89cc5e3e42e2609fb695733107170ada6f619dbec61c64a72668b91e4651728cc72828f8994e2f5f72d8886392233c2d2b1338590e9794ec930e0e28c9b20ca741c4e4833ea56147134e93ef992b1426c995e8a0937610838ba831129c2653b2e52d29e5ed18f8a326d2b2cca70bd535454b52295b44555a2c312141a4612a48eba2875b4bd275ed867252d415b4d129c858de53c9e56b9838d128e55a5eb94ac4ad2f8394727d2d4ada32709b23d1f68cee4b05 (by decide +kernel))
     (br 146
      (chk 8 3 2 3 6 14 0x016633d7e4984d52b44d46bf2acb12cd3a1175fa456ef927644d272cc2fd16c3187634885fc9d3f1109d5f89b16648a759e20ebf32d622cd56086a0e8f94cf655accbf5b90d2828ba06b710a5196eb14bc67a2e434b12cd6f4f0a0a256f3b48c1751f4b9660d28f67899a4e49c1d6291a557214699afc9f1175f93691c0497a470761c148684fa5e690ea44ae5231310de8f4449d48d36f9558a7a4e4fa5f0d45d2310d1f4859c93e4ebe4b5a4614da39d5f30728e53829cda10ea91dc9b28e1a69489562a4a73e52345cbf1f699a46a34fc4586c5 (by decide +kernel))
      (br 98
       (chk 9 3 3 3 5 18 0x0618c34ee1a8fa269796b23d5b4dd194ad1348c0d52b4b91f2f85af422e91c4c89a3f0d4898611f0d4ad1f97b24918fa48d7248d86558b926cc386853a570d97a3f0504d49d5f94ec32ae1a958c34da5ef93fc23c8b488ff44c244f645c7c4bbed464e84ba3e2fd3d8988723e4e915984cd133da44ff4d89b0f6465134348541aa41725d4491a232bf45cfb44d22a311748d2f21d0aa76184793653c3413f4d907372fe1a225f642d3b0fa44a2efb51b0d1f1468ba3eff4f91f27b133ec3fe3e1233d8987727df6a9226b324e47a9d92027d8647c354f5b1923f87f5994e1d51e4fc8f4dc4c5cc7d5711089a46164ed4d415fe4394e27af913989a0a9b112b9202ff55b2c204b385a464bd3626d2325a4ae4ea7c2d721fc9ca570b89828e5abd25e08abf29c874bd231109eafca79cbe40389bceb2748ca748c14a1a470161911096aa52f0b2cca748c4b94691a7b131133d8fb4390a244fb53b0d9307 (by decide +kernel))
       (chk 9 4 3 3 5 17 0x015548a0e4d9fe7514549d1388a2e7d2cc33e321230b3e60e44c85a4648e270759a541b4ea4a84aa46267d9398f94553ca0986a7ce60e093a560f0b45e56b900a325a464e9585a3e8ca2e12a9189b444a845adcbf535ff0104cd2e8bce6021ff1f23d0b4dd2b26da27d82571780ce56688cd426aaac44f95b8bf0fb85b2d620facb6487cafca70b13e57eb71427c99253c1c26a9f162835fc458641d2f18655967114d8f916e55842d5587110999d596c9898f945cb31a28badc2ccb785c1c4fcbc5fa6a2fe2f1107d889a297a6c45d461279ba6b0b45c4dd0a3dc4485923074057ec31f210b175982ce72915b81f75548cfc42cb748ace23135e94d25685089becb74cceb1145c4bd4628b074988b5b8b3272b78b82ccfb4bd2285266750b39cc5e22bd5c8b1166bd2acf926c1622c29cccd930b65c4c17b4544cab4bd231716b595175eae52b0d17a5391e5b93620c9529c9b5f84ee72bd2ac489062ad664499f110bf29cb39c906b71172cd7a58926a6cad7228cb72220894fadc7c9124fa8d3abf618cf2744355b48c8f5e98955ae40fabd93acca702e52e9d5fa3e9194e49d66b7808b72f4952c4991f25bacc5ba9c9194e9b10b53d5259845a34954d89509321d16a308d4590a9b2a6bea469792fa0c9c67d3ca084cd227d93a9f0b5e94153c9d2468fa9e93a15621bc47e9e41a2c2028d45a9d6eb921a26c4fe16a1a464dce5722fca780b0e0e136bd27c994ac505727fa5e4f90113f1f46adc28c972cd2b5e822d2714f48c2d46bd5c8919bd3f4bc37a4697af4a761c1da22da99a4ea7966404b12756e4cd56b90fa2acc98fbfd9705 (by decide +kernel))
      )
     )
    )
   )
  )

private lemma closed_3_4 : ClosedState 218 (rootR 3 4, rootB 3 4) :=
  (br 82
   (chk 9 4 3 3 6 17 0x00ba53c9b224bb20d3728311147317ea2eff01d51281a9efd9cb1c47a9c63c948ba5e8185bcbd1b455390a150c83156a5906ff2cd6f1d22aa38982dcc7539064d91e59c753749c9d92b442ed5e4788f1f4a9a461bd2a3ebf66216e9988ba9cb74ce264795e4ccfa2bd2afd49e4a0c3134a4af21d4206f4796691093c6d17a5a0cae97aa791a10bb6cae4e1553790a47af48d49e5230c52cc7a0aa299969272ce4b056884a4bb1349c8992a93ce4a726659cc353c89db6729788994e679889c99c7594bf5111138b9261b48b618a91e4bb18456d2f24cfaaf31cf62549b224691852f1473a9f5462572f222c347a4e224a945d3b2562c1c24e8d31d4627507161a2a0e22f07ae89f4ea8e4a11a4dd354ae22c528485264027e2361a2c5cc713e18aa38bd74fa96c94d18a841d333109983a5e4fb451118a44da21f48388c557afb (by decide +kernel))
   (br 142
    (chk 5 4 2 2 5 15 0x030c5549d5090512f5b92f22a55937434c47d7f946bd2849d68c4c16e619a2bf4ec950d (by decide +kernel))
    (br 127
     (chk 8 4 2 2 5 17 0x0089a2eb14c49f4a8a1247134c5961319190ab70952755613128673454556f1327da2fd11744d3d454aa84fa631b45eea4ca2afb4a9230959193b312865b85bd166242c4c428ab2de271568af428c5dccc1375ad469f5553f90937979773d1214bd3f35889294cd358d81533b09dabe23374be424be522354f1f6369f658c9141649865e850aee62fd1214c592cb2ae2ae2b1b25e998a2cfc97a66bd266ab11e51b0e7b118985ecc49184da5c3ea3d5213b214c55e17a94bec89a46c35dcf60ec5 (by decide +kernel))
     (br 98
      (chk 9 3 4 3 6 16 0x01a297c3420b3944547131354493a1f6768589f4965efb061cdd27518256a39bb0e1a12b1d49d2f41a5123ea7e4ea37d895b0cfb8182747d5190e88c2c88a061ee4ec389afc12757a7df6156338fb3920e26c72561295493a3fa8df653886a8e988751129f7da8c7b5f886cad2f1924be56a309bc4421653d165e88c35392d6b28f294c9546fb5780df39326170d18e5595e81bf511206649572589c5c1d4fa25c0ce7d9c50e22f2b1d4de952a493a748f2561f637a548da2a6247a4c7d578bb1772324d361471752c97cf43fa5f2510392a7a91a6c29e5e4e5414c53d2974d5793192c9c4be0a908fd4c6821599ecbe66098cf4fd97a1d4e2bd2f929254c62f136488ba0aaf10247a849b214bd142458791f444abc6f5190a28c8517e4146f57a242bcbf40a84bd33cac9ca0a548a128a448faaf15ea3a9eaeaa64a51456d5e2146f51a4b39869d4579034b93644831abc9b4e946224814790ac9089a52712f840a5c8724d5e539360ea949264da84a747aed8707 (by decide +kernel))
      (chk 9 4 2 3 6 18 0x0098c4d6e4d8fa5993e99059522a29024cadc7d8993e29c9f61a84166a124626b1059aa6a0a5f253460e0cb49d630757891a073d45c4f60ec92ae262fcaf19258beccb0b31d4e24d927588599234be629b64c1c58957138684965f1327c2cd5e81c5c91a164ca2e15ecb0f72f42d1789c1ccf7ea5420ac78982c68a98bf421aaf58c160e098943454150d89adc9f68883aecb132df68d12a14792cc430d2f2de4a4ac4d7e050a9e9891e53e8f252160e9ab0c9f68829c8b8ea4fa8df628d3d83b0cb124a4d89f68a26b30a16193e898929279ab0c1d5869f51afc27d7e89ade1a12548c1c24b274360eb7011f6b95a5e5bc964e08f37a8e5bc9495898b70b793c1e1abf82a742fd551954da28a3c2d3d12d3e936898de2566f919234f42e9f4419bd5e2566f42d131ed318b815f47246ca9cd049ca5296a63175fc1d2a09f44e2e9122eaf1234d81ec95a2c5d5f0712726e9e9072b46d8624e9114647b0c93444b785afe1a15f17085a555e9385652aaf2152786c1d1112715f752652a52513089976ea95869478a8898eb5588afdf645d2f23cbf4c44e52f5792f5fa4f2b40c2565a17e49c9e2a515274365efb12a939f68d898bf43acbd1b5fc4c25682afc8da62a2a3d235184e6b2a3c5d234a49923c3891e9493a751778ba4648dfa29f2d25b23a2a52952464c895c5d234a68b055784893b0d126506569cc2c9ccbc82a8a4bc8e4e48d2f0a32ed2a42cc499a5612eb323495166af216530589c1c8382ee0e97d1448a661663fa4448c9c8594a5f0525f3d4351589852d1311eaac160e9157adda2bd (by decide +kernel))
     )
    )
   )
  )

private lemma closed_3_5 : ClosedState 218 (rootR 3 5, rootB 3 5) :=
  (br 127
   (br 98
    (chk 8 4 2 2 5 13 0x04b53d94c1c24469175531128c0a99bc448d51a7c97a7a27d2e1c53720e2a10e9f0874f9724192b158d9194a5210612469b110a24389f888f24692b1551890a7c9092f25f3f96a5c858834f87d519363c8a950d2e1aca325c7946c555a0af2148e910a92550ebb11a24cfa48936ad83af4488832446d4852f44e2209d4492a911478ba0c3f819e6f1146cbe2251946c571fd060bb1b4aa7d4626e449072144c791111fc8d5058e2466e4193f2d56a9412f4397b119f91146d0710e89254a34ec3ed36421769f102af09ec453e4d92aa91492a49551a9454827b3b90c451b4fab62ac9 (by decide +kernel))
    (chk 9 4 3 3 6 19 0x034430c8fa397664c1c2a507a3a8c58555a39771113e478752641d4f6952351323c8da7d36112992344ee7a3aaa44f6228da7d315787f2be2e222479932117289b1c90b443da8247992a1a369527d4a5552d49d3b325294653d0998389b9d49f88a529dc8488a36a1921b0c5d62ad1532c63294945464971463c89741a94932fd532264aa7a39a34b18a84a87547932af12abf26c1f67ea395599a6e988831f43e92f372b96246ab49ba664855956ae412d2222e9f8e3475c9764c823d73195149f85cd9642556530b08b98a343e922b156cb45ad4351d5908da7c555b3d8382bd5a5ca9251cbb8bc1c5c9328bb3c9f11e569364393ea513e404ac8fa4aa7ca3c5d315f896a62465713e9364aa7c5949f234a2af14d4fa948f56857d4cb127d0e09b80906850ea8f095a3898c062ea32b573158d83e875b892212f212349b245531cc9fa290b27d4a4dd2d2a69f89f25e4258d5427c73ad93b57d3f5c5539bcf49b89f25cf29693213e4b9e4994b6c2a58aab41d6f654d4a2fc8f25c90a5a478aae62226e1174b4dd4583ab453e0f4954c9f1725293756d34194aaa7a4fa551356cfe5e14b8cd1c9f264d104851e42a95a22949108f3a90623c9120d47475cc6c14647d1c23d55b884ba3c9b28d237b5cc466abd (by decide +kernel))
   )
   (br 103
    (chk 8 4 3 2 6 16 0x04c54efd1fa9d01be9e8ca55fa254994c60ebd0970fa38a7d7a5889d53942c30e2454456c6fd2352f9885fa5ebd27632929429b17a0bf3d91e97af5157e8a721a257154b57b0715eb094e44857a329125c9351d2f5e93545453e6a48a1562fd4962eb9058a0c912cc9b5c8b30850854bd1d0615e4d89b428e7451d4aea8a97cd5224d656b95e8b31353992b4852f12195cdd17869352c52f7eae53a13628b61a3af52b8a8b92fc8792c444a8954c91e42845e2a94cc423f3b16394cc52a8cbf445d2a3ec6d1112a09f8ba55fa58c956614d978f3171fa20c42d7a7588a3c20d2b8aa72978834bdfa92a1572465251728ca16954c51210e852548f10b0725258c9542a5 (by decide +kernel))
    (br 136
     (chk 9 3 3 3 7 19 0x03142c4a63394697a3ead12b4658a1e51956af45552113eabc955a4dd8ac710b8fa6e12551b1448452a8d3e5484fc953759ab50d8ba7a152a597828d8b212b425692a9aa32b53e49451c7d671743445525295374f55ac79d8830ad3c9462fd192b6171f022b214fa6b3b8f92643cdc8fc1c8688d2867b25c50d4d41eda28d079bb150da2a568c97f1715b4b92d52a7a23e83cdd3da2cbd7a32d252949b58abc294194fead28d1963a5e5790726ea3a3e90a7e23d0747d7f0b27e21d5e908a3cb53547d7f1710d0f647c2d2b4dd8e2df4d1358ccfca54562e27f174563f3b27e434512be8a52a6b2f5eae44de1a21a92b1d2f18a0b32968a58a5ead92a1b176485555a25e8f3f2171f29425a86c2e7ec725e8c8bf96a1b175ec4cb09128ca5692a6e899594bd210be448ee38a8d3e4d52511328d8a4ea5c0858ca049f7ea94894554e5c85e95e4389325c875d922c511ea52571509fcf4869532f2732128d8a4788f5ed160e0839f89b23d7a52ae4894958e0ce20e8148b1448a7497a8e19d3b4d656bd4543f4bd4568e53862a24bd97a7d7ec3 (by decide +kernel))
     (br 100
      (chk 8 4 2 2 6 16 0x1291fb350cb1669fa6297ab61b274542555a15ead295fac72922b297abe1a15f159892961c1c8a8af13b44c7d52c95fa2561a30c0b33f8bf3b49c87161348fe44a0d46a504e5134d4fe5e89814d063268fc945f10e8344a7c3f487449dc21d25488fd4350b44d12b351abc92c1d8a10d519fa9ab147d12b46966449334522b272753125462c4c44c997ea954e24293c949522a93a62141534a72149e4a1123cc952a9f1218aa5e4952f93a9c4ecb6a03154c427cf249c35469088aa832128c93024a9a5294d463ca7e4a434529532529e5eaf08953814e95a0a5f2552844c352557c4d5b17 (by decide +kernel))
      (br 97
       (chk 8 4 2 2 5 15 0x01e4812157a970934d5475e962fd1fa9aa643149ca5ca54554727095a84b97eb1c28da20e32d629fa1dc96a2a9094a8f12b57b144c656a3afc8328e9590690ae57a2c4a3564914e58e0b19fa6e53d315165e95af55986c1c28d314fe6a28415ea314f2f44d428d0995f90653a74494934d54253ac4031a1506c758926b97e84d502bf22aa713e4bd5940bf446a8c5b53753d2594c1d8a0c54d69a8aa7eaf28e80832a5e56bf048cd52d5fae462862abd765ca56a38a2d1d31126a3cad7f070931273ad1d7f1b21a515519a9772f10638898a6a419b63697a7d7a24c5f0488eaa3628c58a8995090608644d42817ea4aaf1725092244b1c25e677e83cc9532a707ecbd0a4e48d9fa8ca72c51fd2508a9f47f62a4a8951a7d4b17 (by decide +kernel))
       (chk 9 4 4 4 6 19 0x032e6a555351b5192cd1524e57c1d2b0d09a8958ad3d7218f554554189bf47ea944b572a0a5222693b1c8ba4e59a0ebf09122d2f2f08b49d734d8687eb1c3f52e4a926b98a9271614a58efd5293ead2265885690e47a9456a565290eb923f13639130478f6a7ae49f9ac7d7e254ad14f4b8ad9390eb928f13009ab53521cbb9fa5626a4cc9d374fabe5e29a4ac3529059a053124483438912b52b2a69599386a974505f9faa73149abc0fa851ed2e1ed7e5784acac3acb51e49d3114da2a62a0cad2643ae4a9a569784b21e62a7d1c2f92a4c47b17c9fa572722b4f24c59a1d1e2e4ad2548f63849ddc874bd2b57a960e25a56c6d2f0b39589f454a092697cac244955991a5f840acc9325d2f95d15fa1c4a3256519bc2b30d95a4c2fcc60e1fa3aa6a913d931083d152f24da3371764993e954c84a9224686b4ba5e6f0de8da5e9f1764aa4c1beda7b5684ac6cfd4d602af2b22fe8e45428eb2a0d16564d51923ebf18e4897f470959aa77012cea59621bd4b9acadfa1fa47c6f83a5c37a8c25c912545d49cf637afc4b9224aabc5f8ab9fabf3d885485154ba4d5a4d5154b54f4c4af8d849a62a2afc5361a3f5319acac8797ae41bc5f4bc875c849a329502ea4c839590ea3048cada2991ec379063dab55e0df2b244172fd3795ead21d8e0832564f1b08ca8e959073b62bf49d92a20c953cab53ea50a094a2ff3f2555a4b9772d465fa42cbb97c4e2ebd (by decide +kernel))
      )
     )
    )
   )
  )

private lemma closed_3_6 : ClosedState 218 (rootR 3 6, rootB 3 6) :=
  (br 127
   (br 101
    (chk 6 4 3 2 4 10 0x02b4951634f50531262ab0a127a16e2b1f2530715aae92b19588952b556c716e4ecd44695a82848d318ec4d1f4544ecd40c74fa771f4ac1556d1 (by decide +kernel))
    (br 104
     (chk 8 4 4 2 5 15 0x045c970ea4fb1cb91729eadc9bafc9d04d92e954be465e49d46c8dcd66217e978a9d26e3452e5318aaf423c974a84aa7d8e2258a488972457209f23e8a5cc54915e9152e53d2656f0516e5f95682823667054dd8591a2a1729bcbcbf98c7416e5125491842c8e8a3a92a979c8c5214b7989314f49d214951761f68a5847d256728da084f45f5da8eab2de0a24447d6e99099559065c843aad368d1f42de8ab6ab4a109956cc49d8ec4caaa2a2bc9914521c9591a5e47a3eaace49c95a8fa46aaa3646cbba6cc57a091cc456c55554cadc9d25682504af48e0b0710e5b891d9626272a3cdd7e155b2e042bcb7a9a44b9978aacbd5a25d2347d3e1732f48d394a8910d2859887511e9ba8a9faaa98af4a29454fd553aab63b19 (by decide +kernel))
     (chk 9 4 3 2 5 18 0x014743a99294dc958184acbcb163a2c4ba06c310a2c55a25d7a4ac5c2c52a4c54a2728ca3a97292a5a789f94b2f1dd316184da1c972724b8ef490979f9bc418428f246ab44291a832456e2450e07742c519ca46ad16b9b93a85a0d2e8b0ee4893f116832452ec35e843a7e2347d2548913f35a96ba8b11a475365094ac36384dd7b654b425eca12f392ed3f969130517a41a949692d82acb49444918969ad4a5092b1914b1d8b91909599c55310bb2f52e475412ee6303131ae93212f5d58b1c5dc5d7f130244bb47af481afc9f20d869b93f2fe2e4fd3113f2ed2ec313d1233161a6f035044ecab9f86b324ad506465fc5c14925c9ba0a94bd56906c78984f937136972fea73331c20e765d8f622aa49dd3b50d2955c5e3ec520a588a9ac506262a50eab12264b68291b240fea52c5164dca445a623d9064d92a52a655a5f889d058a1377b23f390ad2e6f66f0ea5ca72989315bd4c5c95a2e5314d96f3f0912c52a1c46f12a9125a28e528c91e28e62a55693948c15eba9691c2174fa4a731f21629f2f4cd0ba4a3c48d39accc5728b12312d45a728da0c2167296a62915c83acfc9b2ed8ac312f4cd1b2452d252a292a85cc4a556a657a0955e88b949771911a528572352d4e57a52d925c4a19265bca4122572c6cabd8cab428e52e730545a2a03dcb60a8aac433af52a0b745a0d4a2c52d0f6a556915286bd8d8972fc8712d4ce0a9ba5576b91415d95a9491b4a4bb5e9862a6bd64b162f07 (by decide +kernel))
    )
   )
   (br 131
    (br 152
     (chk 7 3 2 1 4 12 0x06896741166a513252b0c99a9e9784e90aa36195e4c94a51ca5404c52cd2b2a6b3a7e4a94b4f14a619a25995357c8e82bd028a915698aa55e987291725284ac0c52966bd4342e5015ea1b4d1012ed674191852a5452566bb51e52cf (by decide +kernel))
     (br 137
      (chk 8 6 2 2 6 16 0x016e4e65eb93145b986d131c46d3348acc2e8c752cac9681ed4a95929024e5472ed6e628438a399c645b94b9c858c644ad654956cb499d042be5a99aec5acadb1a722dd772f4ad7a0b197942bb51ca0a5e5fa8f2b61c5c2052b578b70264ad5dd96df3912a56cb49c95b415e81fe5a57c5c48916bd30cb73145da56d10952ccc2966b4cad6297987250c395cf60b23099689724798a50868a6448ae4ad2856e1670112f4ae829c8999692ad115e5191ec513948ab45268e5854996a72b9059d7672202af4b683235e88b89ca82a35e8faad12b4792a3eae4a11395eb154a0b730d592f4a596a2ab9285630b25e0379d499a09715997aad17ac585a46818ad25e25c9121ca35395ec525e62c962ec9 (by decide +kernel))
      (chk 9 4 3 3 6 17 0x14915943a5e46962bb51c5b4d2978454996246a932b10d47c995e9630b091b457a5894b050992947b59b3c25ea3a5632af42f61a94d657e42d0520a23d3985a8c29e5691a364788f1f62a92a648ba4692a75a24bc45d293aa4a91045d7e3791e915e992a311b23d7a42d2b57a749b03a95e71495230522e48a0aa7629292c54240d2529c8152b0c31e5e95859a0c8b93991a5ecf30eb24ad252ec2cd5981a1a116a724a9d29452aec2cd37a2a2a958bb3c2156d4aa5a1674de2f4553e1a21a852969a2b3334bcad8a90d95c2d62514a2ce50d4b42deb2a7a02a382dd225295b45a5829a973918a9119c0de38d961a8fa8ea7ab45369f0145949534c38da571727291814eca49a44ad4ac244b3bba2e47d23a790e8b1235194ac3a2c2d7a524a7cb53d0d10b18ba9e95b08c3a48a4d3e8e9ea443449522ea548e8a9eaec5158e24685d84a7a874928abb8bce40b333a8f614cd2a175392c3235e8978de52a7e8b59c8f61cac9fa92619a2a394a9cc960ab9 (by decide +kernel))
     )
    )
    (chk 9 4 3 3 6 19 0x02960a08ea9487b4a62c32f453c35721570568819d4e569a250c4d6f2f0ab11348c68c7556a7053a1453a349d2257252adc9f82c7c8982b458b2cc59fc4e824c843adda2529721431311d8991eb9618b329e4aa6453cb1579f4c517aa7a942f5055b94ab909b91d828774dd3189af55e11aa344c4b52257c156ed18f8c704cd1661c356e63ae42dc5ea0aaf8f835942b731e26d197c2c2de5e4f84bcbc9f8886893a86c4cad26668ae42147524e020be3e4b859cdd0e5684cc454722c569a286adc5992a878992f11d9b92a43b4497a2a95d3c9f9498aa63130f668c7d7212b010b32449524d151d4879ba3ed157af41f51525699ae4a18992f29a43d3d151599f90e97a2b132be1ab18591d2564ba63134342446d5261a2c4d12653122a98af6270b61afc21e0247cbd202b72c5725282957262a9c53ac425ec553b24bd092cfca58f829e3a588f652cfd372971f59942b78988ca3ebd1629aae445977135f892a332325ca51429f94a4fd8b132264bafd864aca147cb111f828a364acc2f4bf2c61a80d142bc9a92a8a8ada2afc80accb3a5e59cac97c7d7a3460a29e2153b53e6b4d10a63acd1558ae495a6a8a8ad14b28e6eb32844e94259859cd57abf4ae031d17e10a1469724d7abf86851afe02c3142409325592a58992868c313244adc2de3e3e92a58afc5b9623e992ad17a8284bd14d18eae468962a19f85cac448af48e945474994057a4e94556adcaf3256628e59af4c33258b131392b56e8e894acc2b57a57c4d8aa585c5c4a88d052d4f4f8ea1d3d1358e972bf256022e40b18faed732386851c5c53eb22757eaa88d1c48f44576b91724e562c309530d4f5c84fa44c3254b95fc0616cf (by decide +kernel))
   )
  )

private lemma closed_3_7 : ClosedState 218 (rootR 3 7, rootB 3 7) :=
  (br 101
   (chk 8 3 3 3 5 18 0x01a2908a1d742ad8e2656f3f898b124c9f12f5bb463227a235a3452663e988ab27d1f11f54825f1f9d8da508a321589924fa2c4c49b3686b26c41d42c727c2b345aea831f4c64205152f474d698c856e7326d521567327caf4aa64909f4216734c93e3c8a09218e95e992156ed18aab44490e4c8215724c9dc8b27d6e116aaa4f214e8fa1724fadcb10372ed235891264a549d8f846b1c255a323276260b9a7ac499116b70959c96ec7087a2a5ed183c14a08ee9e89da0a9f21c20a7a534fb4190a0648d354f51f4c556c5 (by decide +kernel))
   (br 98
    (chk 9 4 3 3 5 17 0x09b13e5f936c30ab1f51e4dc7c48993130c39488727cc310ad15e853e868f5293f3454110e998a089f96d5e9e9b098c557aa0afe024b53d55c775045e89093b475290ad11534d447a953e5fcce3e22aa0a3ca327a30e06429a2670549748528ca53ea1e268bc6c3452946a2e1a28d24cab0eb331151371f68a662672d4a446c55312ac9b89cbc4f9a247e6689c6c8dc5d7a50c4551b90c7c5ea431340c8dc5d92242d11368da8663c7c344c797a371345c4cd4131d468c8c74fd2189a2f2d52ab41ed7e4dd4628c5eafe2e1fd5b0a99e89751d86a0cfc23c919ec0c99b1c4fcab96c5e265153d2fc27b3b8a94b2109fb697e9ecd442cde4f40f75bb695a9ea7e434126a9eb1c09aa96765da0cbf8ac5e3f11176244bb9f8549224791b0568857aeca32162e10a4718e43c8c85aaa5f26c9b8a999a6246a0a26ea5c853f4ce5b0111b51936555614466651d3f6191b8b9d44cd1ebb07512e47d3cfa23da211b2d8b9334dab57a23d2926e4acb4948c72565a9126c47c812bc878baec4b9464d8f60d64dc4e5a184915e89724da2ad528095379ac96c2c9b4b90a26c7d4f51e27a7d4393d21c4b6db4108796ccc4bb0e42a91219e93f968971dc19a6c9792a46d1143d4c569467599af4579865d92a4bc5d9307 (by decide +kernel))
    (br 130
     (chk 9 4 2 3 6 17 0x04d40459248ba15622bcb15ed260e41c894c93e95045d0c7d9e91b116b711b25d394194b495e861c6c224a545ade064ec91ce49c8ee41add116382f6469fcb44bd049509994ab74b673498b822d8e8d12d44516bd30f170f645a542f54f4b67ea085e9f5658b8bd90890d6d17ae88525441ace8d83559d627d25a8dd0c90a3e9252c30e46a5a6697a4e4ce36bd9ece44e9499089527451c856248411b21b0a5425d06a952847c6c8b94b45a0d2f22e8fa66915ed1c5288bd853d4a8a58f8c347aee0eb922e18667a428bc6c2677b2a71b56e722565a46d279ec1d7a24497051a9a5bcce428ba83074e8bd30d1711a8b93322c99a2e855e88f61c1c08f9ca5a9ec1d1b5ea8c484bd45e36ab09aa43392153a1d42ea9a47a35526384fd0b1d2268f9434e51647a357ab75cc045fa86292bd2873f484895351e4291d0f64ba3535214bf5b8c712ebd29414aa94797e2471d23a48a34a5a1adc0e2bd2de2a2f54b1b8f89eaf4a50998e89f92f1d2448346841c754a1acbb97adc2648d5b94b1b8988323c0d6b780a8e20d764790ea910143aaa27f214a52f2455ebd06690a52950bd93a66949294891aa3a960ed1 (by decide +kernel))
     (br 131
      (chk 9 5 3 2 6 15 0x01f5172544a95275262bb2228fa522dc93528b7284992fcb91f5622422432989a945190699b24999552852145906242753eac426d33908ba5f9629963849c848f2662be8b2ab2924d3390ac44da66c90c752962994a88fc842632139a64a084c6427326c7b4cb247d5488d4449918e2e4c74aa948db242945bdacbb46e92b18bab41f438945a4b0e3280849a868b21694a5f332bcb14a8516324aa2d1b8b8952ca12b5d45d333ad1caca624ac062a25e4be661d52fa7d543e9312474999d14a796e9125e14faac8531a2a642450b18c9345891abaaf4ca542ab2f2dcc24bd4999891a2c7d26e9e0a5314ca9418536988572c48d1c48886b47c1ccc4c247a95160c2388f2468988bb454be677b11a234de58d3cfa11e9b4048d1c4af1f5331514b253492cb31a292a8d94a2949724d1b2ec8d254b18ac5d5a17145c05194cd170b11a51f23d168d83ad96668ba16950a6a228f3a89b19c34a0d1b42e720a6d25172f46d0b56a942a4a3458a7a8c85165296929f95e8f47cea27aa7a672f0fa49ac48d46d0b11345a6d5a2bc23cc3a7a8c4a91a9b1164692aad22eaca7aa6a668580c5572bd0a29a69a94a5e98838a547d2655e042ce655a0a9a97a641ac254eb0b1e49957850d13458d72f4baf55a29aa0d848517aa997347252556824b92646555505379792a255722e54189ab54ad1 (by decide +kernel))
      (br 128
       (chk 8 4 3 2 5 12 0x008fafd239a88aaa690cccc345c2559e42a662652759e2a09b158bafc2649f2562ad18d851a2d0b22f131168ba6b1f13a48a3c23d0e90a3e2371589b442e49133d179a89da673547517a6a3627d17264689328bc6e2abf5baf42869545932998bf05bd3d335e94d505a28bc6c12e9b2a5168b87b31c954c85b957174688b9a3651f49922e4f54d4c91e3ea357b438a9314845fa428bc6d1f089946752658e13f45d6f1328d521d448d1589adda22dd53266456ba8bc4c8b8fa4591ea35ed0e3aad (by decide +kernel))
       (chk 9 5 3 2 5 18 0x14931d1704a9562eccd4f45d5a25e85a2d175bcfc9c92256cc41d67216e85a2d1756c8c0ea8b5b9035585450a5b95b5516542cc4518a7cfd314cd0a9710b235e9112b44b516b722225d5a5bc0c9cc849684921662a90ea4c55a445212b536c752808b41d0ca19ca942ad7a4e54b318bc7414b3f8e84c6ba51e676527f1d56a82047ccd4126d5b3f978a514799986bd8dc548b9175885191f1d46ca2a064dc97ae8679d65a1474f9a8ad4aa2c9aa5e25e221d636c32629494b8e8852566b175e8b90479d68e56d4f3e92b1b13eb708f5e921574535535765e24e86bd4a516ad8a96545c9909958842a2c7d2657a20690a2ebd98c741324a8e6439372f187495ea431589afc478a1cdd392fd6e27a4dcb99097eb72524e85f4fe6790c6e3e48c9b44c93a6e47a942fcea9a84b9acbf8f8ab2662628603ab1eb6989ac994de3f2f0ea469174fd421948ba35064cc4c5ca632152adc2434b5bc6e3a2049527c262bf4fa145fa86b71371c4954ca36a1a3b1f052d1f8eadd3242c4c46e3e8e84cc7626a58a898aaa8989bc7d13b8cbd1b2868da424dc7d26f4346c1556e4d8fa52c4d334125e4c43dd0d1b89ca42866b1e572a292152a534d28614a638f29b97a7a22a5ccf491a628acbd39179aea2aa2aaa9ba963e0e64b95e4de14a116e1c6ba908a1a6f394652191891a6e8cd0e7f454c48dc54bf96e5c91a18e8f916a0d8e869784c5224b917392f846d2c972bd064c5374d9212be36a589c755ad1 (by decide +kernel))
      )
     )
    )
   )
  )

private lemma closed_3_8 : ClosedState 218 (rootR 3 8, rootB 3 8) :=
  (br 131
   (chk 9 4 3 3 6 18 0x04c58b2d0ad98c9416b96a7a0f6a188da4cb5398993d4e64ebd91890a3485275414fca389d14f56d225cd7e5a2f67253d3991c4ca085057b1b13a48a876b9fa4327093a46d15e91aaf12d47da29095f455b83d8d2a926cc729c3593ab70974cda2146b95e93a4d87b14d8a344c75c54f4f0b94ad7a6888d5398e8f1322a5414e58a6391a314831c48f5eabc4cda290a7244d3a4cd2754d2b24444ed6a9a2d7abf121a791e9595f4561c1449d664b49188f95a42b92bc255215ca34505392169ebd08f2a5729194ec382b3c8da5626e2548598a56bd5ca8a61890cfd410cbdbd334ae725b993130a1ae5135bd149ca8689a9e4ae8a99b0e0a3244ccc5452b64b172262555e61852d5e89a54b768845a6299a554d5c848d1622d3299c4d275989c93925c871c52328e2650662bd2da9892ac95358a2732b13f265494e5032d29f2327e48a461669196adcc9016e91b5d867e1220ba91b592657af40a6912be7eb7a0a4253ccf2de73271470bb2722e8290a9e4cd4f9c899d052d4e56e4e52b4b59e2de9ab90a92769e96895c9d592dd4fa08bfa486911ebd31e72c382853552b92549930cc5a284a891a44af23c7d89a4ebd514992dd5b0b (by decide +kernel))
   (chk 8 4 3 3 6 15 0x00a7c6d7e89a145fcd408eab64ac74ed3643a2e5bb2447b0c17e45d671d09dc757e59adc955eb3c2832747c8bc349188f4ad67355e8ada9e9748ca6a271705993ace0a256af186bf2859e45ccf14b45d7a6490567acc26451c9343c745494649ae44383fc5cf698abd7a2751d4c4c561afc29ecf8283ec9c4ed4f82d1d315e8bd4c9931f8d91f172aa9660b38bd366a64859ce40752061a975f8914fd671747e0a9d1398f8cf5351f08b428ea5493ab9082a1a914c673275f84757e8511752522439329cc156617e5cc149dc353189af56e226c72272724f1f4345f9372fe5a8fc6d1d05ea15452657e57a26b73255a2bc27c9d82890c755ab70992b48ea0a86a6b2757b25970b (by decide +kernel))
  )

private lemma closed_3_9 : ClosedState 218 (rootR 3 9, rootB 3 9) :=
  (chk 9 4 3 3 7 19 0x031465c74648b3314cb215569191b5cc14196950f6c509793532a517244d96b182992090c951ea512f8e83ea632f4ca6e46b450d618b95eb1c14f2fa191e474538a79cae45cb2e1a11d23d3d2a5a24494eb98f847c974bc8989ae482a7697a3e1cd1317244cbc87458de2468ecbc4893f05087b0b254e4747561c353a024b3f89cbd2765c448e88b29e22b95688e94308d92eb317d231f20e0ad112f5c847d22b320d2f68c4d7a25f1d414b9c7c42d1f8e897c748e90b4bc8d4794e44c7c53927599131324a8382b454ab70b325c429664992e952e60a1671b086a4d5a9a9330b2824cc457a276a6c94a71254c972ad282bd21a1731f8ec2c10e996897244d4353489a17271231f4ec156e4bc27d2e24e89112489059ccfc9fc756e13e8925d3747c35312268ca1a0fa4da148f88af423c8988a0ac561afc82897a3b052f56e0a70c329e2642e3eb78ea94952742be97c4d1f8ea6ebd6893b2548f85bc4c49a3f198e8b79aaf57e0b95fc645b8989fd7e64c4c64c955a13f1114aad62c5c3a8759a92a09cc6d4f22d319290653a74b30754e92a12a4797523a785f92682a4e2c63f1d445234bd2b01a5392ea3cb182a564a26a8890695a754eb9093a748d4782e49f47a757e11e9d53b0e1a52b3c17ab92a44dafc5ad1a48a9d8615290a5e9ec449793191a2e53b2447aaa5296624d3107b4dc8cb764ab64a67856656b91264397a18aa79389761b24ad24a5e99e29c92adccf2f64e25e90b1426d2223e56bf61c461b07 (by decide +kernel))

private lemma closed_3_10 : ClosedState 218 (rootR 3 10, rootB 3 10) :=
  (br 131
   (br 97
    (chk 8 3 2 2 5 19 0x0ad90d95912a9058936852750648a92bd2462f49d1f6cea190b8b86f25cbf8691e9284dcfc53b1c4d9268b23c34a2e97a4689a7447a2e4852745e66525174be2659e3685a46bd07d23d0b9088f6395b46c8f20d7aa59c845aa49706f45a8c42afe9b21a549363894e8d2ce3a91621abd22eb64e65e9d2861f50a53a943097a8f9588b23ca729576b906f2bece47a8622e1a9283686d1f5334fd0644a96aa24c28cbe38a5c8306508e30946359bd252152f5291a4ca3cbf07323c6f20d4aaf24aa79596114f2f23cbd5db4464a56488ea1bc45cfa3b94c649223aa6cf60da0ee6f959223aaa49d22ce224e959279792bb69c52527a4689eaa4a31ecbd37c4d5e08b225464993b2b0752f48b45ce22729ea7e8b899274e46d92a457e21c791f48d2564e91a9c9c54e2bc2bca548976bd0958eaa517a91274de8b12b37b451ec5 (by decide +kernel))
    (br 137
     (chk 8 4 3 2 5 14 0x029406f25acca58581be56cb918352fe2e9512d8ba7a10a7d6384ba549d59ae485a2e21691d256659c43837cbd2345a4445a0c4588b4186f95c5d7228c43a1691a2e916288b4a45797e59916a3a448592e57a832b688af2cc59a3c9934576bd0b348d2f4a8a7cfd8a92858a4a9527292b162ec90b348848a748d4494742c1fd1625e8ba1c5cc7077a187b22d0b47899d1c8d42d1741af448acd7250cb342c504af94a4697a4b4711a92aeda2b7 (by decide +kernel))
     (chk 9 4 3 3 5 18 0x025a9ed2d33167250cab1349ad96ea5a5b232876b42c46d5b48c8da46add365a9e8489415b9631b9297b9792f85892c84d12f66747166539364588b505255ba5e2cc2756e5ec861652d25297171495997b1b16e5e99e3ac2d4a25a616371704356f8590c2d3d9fce4588b6a1a7d4b5234ac750599ee2e91a42959749ea5a8687d24d0d42ac5721224a86f24c8523d522448520c8f5389121a851ec8f255361162c8936392a7b14e49a1562b946932688715041a5414aacc99083a590d24e562ec7b24646d114b96a7a99845c5d2f12fb0a3f0b0a324d8e5792e59c8d4748891e5c8f4850b5054f123179c92343445aea42aa417d2e45d475f891d8e5e3fa8c4bacc4aa3c24c8d28e2e47a72a0abe5612a255226f4dae57a0e24cb448910a99a7227a869667b1468b21b0b48845c7d2334485a4699a7b4708f97a4291ce51ab95b84897ad12c21d61699a462c47f152a4a14448e68f95845cd2a0a5ebd42c5e91b499c976b952d14324a9a6cb12445f992598ee2fd225bccc648914a91aa78694a2cc506cebd33cb723685a5e2165bc36664fe822cca553ce5720a79f67e23ece9110b4bcf64385ecbd0b23e664fd4ec96289503e973534a89b99c341669b2e667211622a4cb31d932f166ada5e5494ab792829616aaa1a9112fb096d948b3db6822829791d0d0a585aa683aaaf5a20a5a0ae49993f68af4c92644d93d4e54d5c93d5994a1459cae6822445494ab953856e9a32673535053d92b3e5727 (by decide +kernel))
    )
   )
   (chk 8 4 2 2 6 14 0x017abf1a205793f398b839ce64f1b22e45e7207f8ba453ab7a785e9724ac9c244835ca3a8516b27ed24d4976199ea323a9797208b49cea4b912b94eadd7e31cbf2bc2c49f8bacccf17f2f95c34a5a6a52cbf9d8b9a28af0af14ab768c9ca79064b68e5dae6371f21a166af2fe2e22431cbd9f93f2ce2eb9044c5e1abf5b86345d2b14a629a2c712e379155e8f6bf1399f91708b9cc34bd5c8bb68ade5e4cc4c0d15797f2b0629d58e689932f898bf2dc5bb44af869412dcd12663ecb (by decide +kernel))
  )

private lemma closed_3_11 : ClosedState 218 (rootR 3 11, rootB 3 11) :=
  (br 134
   (chk 9 3 2 2 5 20 0x004a45d0a3ad144296f4f5682b485a2c5d2ab92bc1d47d999a2599555b849916bf23c56cbc8711f392dc98a5a9cb444b8b7254a356a734f5c881048adc8aa4e4e98b455e2b2bb126a6cacb70684bbb1d95261272b4e4bb255494deb2344b3536461a3395bd144bd5952e9a14599b169197d4f5651b29e98a5e4bd2352e9a4b5234dd31acd8d5a514959c85ad7e58d152f2de5fa3e59a635995ae62e4daf42148baaa2e5ca4a46c979065c97f2b07120d5ebb0becbd2121d5e1c424c875792e42cbca291ea3629064ac47a4d7259d3f29b310216e29351d157e12ec5256b991c2d7ac3186aaa2e92a460bb2152b5ca4f5948d2a4ac9d24c8f20c2a68a274955c50a47a72b912a45d2357acc9b5eb3c29d8a5691a3e92a5e99e4955e9984990e5ba9c7d9389995b27858a9a8d0b2572f8b85395e7128c51c5c51c2c8f61b241e5252971722eaf5b8b314b47d2fb1a72b90be23e72b197197ccd7a4bd3667859c9b4e68abd18ac917259adc4eb3c196915b99ea7122638ad5b99f25939454ac9d49495a72324919f97621c85244ada572f256a35388b90f4317aa690f0b24f2b5792b21c5190e92a44c92ec8b47b14bd8a2cde16286bdaa865314b949d2595afd8711 (by decide +kernel))
   (br 146
    (chk 7 4 3 2 6 14 0x047952908a9579660a52a6bf21264c745c52ace262cd2f2a55b2664ead14157829d46126a51ed2aad4be462dd2325658a5e5dc5e26096a42c52b65ea92ce4ec911e9485292f215925fc5c2bc94a9b3f45cbf33a97cad531162b0c88a5693972cf (by decide +kernel))
    (br 98
     (chk 8 4 3 2 5 15 0x00ad47a940baa791aad2fa56af14a45a1cb9444579731711f2bc719889723c4b91ea51a245c8e264aca6a73415c8b3b452b9385d8f74b42d2b0914ad164b9374ad5e38cc44893f9c96621ce2518a395ae49194b42c8c9d6725d941958979bc519ec1ed2e57a355b138b8adada0fe9796da2dbd418ba671349e232d08f88a2e23ca545c94a85119591359c4bd76a0c8437cfc29a8f5297a4dc715fcac51555978919f9712a4bd95c4428c9720672a39772e4715d9160755ec2d7e8d87195c5e5ac30b954e5ea088b1233f0af5dc843288b2e57a4bd3f235518994f2b61cf427aa094f134ae5e07f9884995a3d9f67a97c852b91898a666f1392525edb6269892f4c6672d859112149094695cb51561853ab48d21442b0c950a3484953f8a32448112a972bc51cbe2661cb62ec9 (by decide +kernel))
     (br 158
      (chk 5 3 2 1 3 10 0x024e98b3d665697226745506220b988a47456182b68a95ae62abd (by decide +kernel))
      (br 138
       (chk 8 3 3 3 6 17 0x04c4478fe678fa959761d4954acbb5c88f4bd1328c36a8eb768c2c12a2ecfa42b3e622dc7529a42a36cf30ca69472b2ed7230da3171272fd2a2bcc30c3959312052b2655e2bd6e15e42a0d2b2568f52b44265413e8ae9f4955295eb329e23d162148d5b8471165f96f673aa56b9858832ec988a7a6249b457695abc2bca368b0c4b69e26761a2a6295ae62ebd12a51828f435052f45cc4a5d3d1b4ad7252c98c6d2b578c7152638f299234ac835d549963896c4da24c62e214791fd66a52e42e868cc5451312e9f497a42898e29957826e39988858992a612648f52824ca52566222d1ea2d954d1f411e795bd3d72bd1591bc996394f5047d18f27528595cac616ad054966262bd31c754cab428259897369bc6392a9956a961612e2554e5192f57ab62e4d986c9044a656e282c92dcbd9382f6c34514b2b2ec5bab57311 (by decide +kernel))
       (chk 9 5 2 3 6 19 0x005992a529761ed5b4b8ca9291a5717265410aaab65e27f190b2d54918cccd412aa5155599a929ca82ad07d38a66160912eca52bc7d59c643e94a16e1b4e692ad8b8295430764b8deb3569374991c4ca7856d06928cc9c2731b4ad5e5296e24d4523695a944ad41378a2abf655bc4d5a2571346d7e2544e56615e93accc94a9455553351c8b132a556d9457863ab54b4d12a07c6d568b312a52916adb2d06160af4aa641fd2a1d1c4b722651845ecb135268a244af4a936ad91cc40fa758cb0c51565534a6cac484fa1173fb29219183f9f4b7c8e562567252d0423e8a52b0e1623e5994d5ae8e29b6b5055952d23262a0ab31356d1428d1f2ccf64c51f56a540f6839c8ce2dc9320d5aa514b1b0a0c4e8a0fea32cd4b2b8b8aeac31349c51e7eb68b6ac27d2ce2f4588ae444c592555aa385ba94952824aa8a6ba58af25576618a52fcc38d9412bcbf24cc3959312ce2ca91d066215f395945fd9d2393a5448927569060af0ba4e83002ad5b91e8fa9616d1 (by decide +kernel))
      )
     )
    )
   )
  )

private lemma closed_3_13 : ClosedState 218 (rootR 3 13, rootB 3 13) :=
  (br 101
   (chk 6 4 2 2 5 13 0x0226689560993447789add5e3e88fadca3063c7eaa8cac4bf484d127e3aad0ab9fa5e4f92a4389f274955f848b1d6e689930d096c7e82c5 (by decide +kernel))
   (br 98
    (chk 8 3 3 3 5 16 0x061cad3746d2f2b456c7c49c7d3263e61845cd19cc345ec652f1299c898ce62f131399aa5a388f68b9063e859a6297c5c8946d931f51897c5c7d10d4867223e5ebd047c9e5e4349691e8acbd7b1356854a1a8fc9e22af04dd17194793911e8b445178f88aa5a9ca46ad12d45c4626c723e23f359ca5e1676b1f62249c7d0f6938834ae2e3ea2aa321aad4455e51c870bcd065b118981f4771e52e8aaf45ea531b28a9fa5e8989bd353f29a9f90e8986c4586bf (by decide +kernel))
    (br 104
     (chk 8 3 2 2 5 16 0x09dcdcbf1318ba369c827e62bf97cd4baa6a97cac255399393b49c5d676938b990ce4486624f97f2f9ac7c4bd5e3d8ad24e8fadc47d5b2f52c4c28d4a5f811f3751931262af0599733f2356ec78988ba8c1af0a465172e546b727c8f8fa94bf08fa8cbf8ccd6728dc749b856adcbf0af2e57e56cac282b7568be5fc4e5e14f9ba62bf2b4a58dc542354623a93acd311662cc7b5fc6c2e4915191e29a9cc9d3e28d5e89adc1728517f354751359a471f12b5c85ca43159d89bafe629393989cbd7a2aa7522a1069357a2648af55b0d (by decide +kernel))
     (chk 9 4 3 3 6 16 0x00ea48adc9f25e5962e0f607e9c9d56e88a2e6a16b2b48f90ab723e8b3926711273358e821e8b1d57825e6b2f4451b61af45c84193e7d4c6365b8a6d3cb12bd5b1519e27e2e1173522ebd1372dc8fc9d625eab495488bd32446d7a6495b174455e2bc45c8babd7aa32665792655ab41628dab5398b91e214911398baf56697847ce49cc5e3eb7257115c897a365baf4b10b75eab40eb4d4555a9a91707556a2d6e25d3112e98cbd15262516724cd2f49ab44d62ea7c6c9c90a53c418d37724516b75eae433e3627225d0f1722d4d22e1dc971b516b95b88529717175123452156f3908a498fb1b5e84dd0ab114d5883dadcb124cea98ae55b1d0bd2dc13b3743c749b9374ed459f94d5954567ae667110933e95a9aa2258abd7e13e4091e27c4ba631d5b94623c5191e2dc8f4b9133710a5493f2726b2f88afc454754799e27c8f454831319ba4e14595cbc4bce66a0eab9498754882ccdd02a31274bd0a51a8a10aa291f374fd2f4bc457ebd61c3445d2331d2aaa9234fd559795588821d2ab34fcaaadc2de7f2f0972ceab114c57e22eaaab4951394c42dc81b2afe5e59af42b55e5bb242144fd5b4599811ebd2de7ebf61c461a166b71175b90d21ab75f898adc8f5caf44fe3216745868c94ce62ad099598bf1375548d9f9564cab58e21b5d8fc463a28c2bab48f91eb713f8ca4231e231d528ad4352b15a263475e98621aad5bafe2b13 (by decide +kernel))
    )
   )
  )

private lemma closed_all (l r : Nat) (hl0 : 0 < l) (hr0 : 0 < r) (hl3 : l ≤ 3) (hr15 : r ≤ 15)
    (hallow : let u := min l r; let v := max l r;
      (v ≤ 11 ∧ (u ≤ 7 ∨ v ≤ 9)) ∨ (v = 13 ∧ 2 ≤ u ∧ u ≤ 5) ∨ (14 ≤ v ∧ u = 1)) :
    ClosedState 218 (rootR l r, rootB l r) := by
  rcases (by omega : l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 14 ∨ r = 15 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact closed_1_1
    · exact closed_1_2
    · exact closed_1_3
    · exact closed_1_4
    · exact closed_1_5
    · exact closed_1_6
    · exact closed_1_7
    · exact closed_1_8
    · exact closed_1_9
    · exact closed_1_10
    · exact closed_1_11
    · exact closed_1_14
    · exact closed_1_15
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 13 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact closed_2_1
    · exact closed_2_2
    · exact closed_2_3
    · exact closed_2_4
    · exact closed_2_5
    · exact closed_2_6
    · exact closed_2_7
    · exact closed_2_8
    · exact closed_2_9
    · exact closed_2_10
    · exact closed_2_11
    · exact closed_2_13
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 13 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact closed_3_1
    · exact closed_3_2
    · exact closed_3_3
    · exact closed_3_4
    · exact closed_3_5
    · exact closed_3_6
    · exact closed_3_7
    · exact closed_3_8
    · exact closed_3_9
    · exact closed_3_10
    · exact closed_3_11
    · exact closed_3_13

theorem solution_aux : OMA.R_Green14_W_3_15_R1_H2_R1_H1_R2.H1 := by
  intro l r hl0 hr0 hl3
  dsimp only
  intro hallow
  have hr15 : r.val ≤ 15 := by omega
  exact closed_to_case l.val r.val hl0 hr0 hl3 hr15 (closed_all l.val r.val hl0 hr0 hl3 hr15 hallow)

end OMA.W315R1H2R1H1R2H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H1_R2.H1 :=
  OMA.W315R1H2R1H1R2H1.solution_aux
