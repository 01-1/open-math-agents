import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H3.R1.H4`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` red, the next red cell at `p` and all cells strictly between blue,
has two red cells `217 - 2d`, `217 - d`.  We add a red cell `217` and refute the resulting
colouring of `{0, ..., 217}` by a branching certificate.

The checker (lane-parallel unit propagation on `Nat` bitmasks, `step` / `advance` /
`splitLanes` / `reject3`, with its soundness proof) is copied from the merged proof of the
sibling step `Green14.W_3_15.R1.H1.R1.H1.R1.H1` by Michael Siebert; the bridge lemma is
generalized to an arbitrary first red cell `p`, and the certificates below are new.
-/

namespace OMA.W315FirstRed

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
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
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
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
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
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
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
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
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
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
lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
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
lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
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
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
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
lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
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
def force15 (M d b : Nat) : Nat :=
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
lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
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
def two15At (M u b d : Nat) : Nat :=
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
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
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
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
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
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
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
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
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
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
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
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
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
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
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
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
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
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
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
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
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
lemma tiles_one_shl218_lt (n : Nat) :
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
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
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
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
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
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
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
lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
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
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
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
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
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
lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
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
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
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
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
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
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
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

lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | h217 | hxm
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 4 3 3 6 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR115 : Nat := 0x2000000000000000000000000081000000000000000000000000000
def rootB115 : Nat := 0x7e800820000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 108 ∨ x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 < x.val ∧ x.val < 115) ∨ x.val ∈ ([89, 107, 95] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 119
(br 93
(br 102
(br 121
(k 9 15 0x2c71514ae91f252b1445df27e8790e2af8aa542f4a57482be83253f4f922ae94a85053f153e47ca958a812128a88112587a0690a2a997489323433e4a74a0499132265d2af4a98a16e2ba447c92555612b156883a9f151258494b53e2b0b10967a0e41e2b21032b3c3ba0e7b929fac950ca4504848a58ad864a0eea527e62103413f452c267a2244aabc236621448d8aa7c26b153f6c298a941f6811c6c227e62f96287ea2b491626494b251fa234b12962b611493a61240e4a5263a525417e88d0da9924a2bd63a4a062a8914a2c51d11b3524aa4a96121635b295fa77508a09431d2dccf06da08f645a64a508b8aac48f891a4be55a4fc4ccc492b3c92a42a514a2af49679632835798bf4ad95b5292f678b5125194ce27b6156cde899fc2428335979310892b4a1a096b49ab898cd51d42e7f152921942b93e9598be5371b14f8a84ccc43dd3e120cb211320a699849fb3152889099989fa7ca958a0894cc743a66a0cacf2964b09127848898dbf458a3aa088d29490a651222c1c4ae33a4e9f155088a922f911d4badc1f2c58e894a5a93d262a4548b1ee4a9910950a948a87f22e4ab156b1c1f6819a93343d078e9292c44991a40c7498897408b6a5c7b46850a34509d28167cd61209ac252e67a048ba128e8af286524d6628d2c5fab9)
(br 129
(k 9 17 0x50932e914f22e3a4cab4468a12b63a254a1768a75e9254353271142c924a4a5d21d4c92644a55a5b932b186858ab49ea1a9926ae9495e26d26a8ca4a2f61a2850d16e49532f18e853a4a4cc35928910b31c3f4e9a0c6e4a08d98f494ca863a3a450d431d46c50c96123f49aa82e98c91b1438dba64215b1d4847e853cd5d319286485414cc95e2a50b9768fda091b3f63a23a7689b3ac6c2e53e86bf45c94ae9b8852a6c1731d1db1b4689b5894afd14ae914e3b4b112564a24449d2a54dade761fa8d14e43536b72c45bb265214aa3163308f23c51b38912a70ce4bc677494623b6324b3f24b095b8428b5389b42dcc63794133a26369b5e91b31cf116512b3d8d9650f74f638c52845097e1a4111d638c92d31d86892d051d78a243f52523a92a258e47487bf5257892523a368bf2f86886cfcaaa835708931d4e369b4ccc426e5214f63a532b2527fccdfa18eed1033513626cad5b89b4cca5d2264a0ab44850d4ca844a499509295697c2827d7fa9c74838c258e948bd2529986a6e5e1fe4dd4ca0871a2d7c2aab09bc994d85f3fc5ea6a8ea6ce33f0d62f93d7f856c74a0a6492c2c76a6a8e9c537570de2f9310fa49d044d926790e25b9415693d4ca2eae2569f0a0a265e9b33d8e371505867b1b242b092978c95324649f7e88aa3286cfc93c6d4617c8ea52475132527e13540c9612a321248531585da4d51d3b5464a51d225331b508fd5c820d633509950c74212a3589332956b3c484b924af113626d7a64c365e4250d1931910dac91b7690d3c593259d8a1044a6c84a86929083b93ea129caba769b98c6c488a75e889244a1648a1408429373111684c85330d11a5aa124c5dab98e884c841da849fd42194955390d4db265307)
(br 153
(br 86
(k 7 12 0x1fe911fe112631b6829333c454b7a0893789d4848de12b0b9483692b154a48fc75fe24b090f641917156392d16b1d495e2990ca639fe20d4231c7ea128abfe8224a28d8e8fc75e2a524a24c83a2d1b7e8970da9320c3edfe8b8a86392e67cd612b111b3fd2631cff4c849c54e223f1511d7f9631946f8dd5522454b0cd53d22a455fe94a37555888b46d3d06f8da2f2d071aac75e2f9)
(k 9 16 0x1074244c9075ec54fd0916497a529291c53278c94649353251a1c4855e94b1913b8f87c9fb3b989464ecc626438af4a5324e61fb4120f217f8f923492b24a5265e2890449223fca33b529293fc52bc5324a51b3fcf15eba4424f94f91542427dda8a87fbc5154267b1b2162630b4a62a32529849e3254c91919e8a9f21f2539cc77b19ff1b12933e164a613255191922a928c9948ed3263361253210c992bc445d5914e4fcee362f492932a512d4ca4ac978a5331838f114a8b0a55388ca629f46c6c528bd234a55392e2053f090f938abdfa2bccf12b41e522bdda99077102975191b20ef13fd4e41d5ebd1fe3fd1b4883ccd450e13414850249485cd5e2a574a54678cf1ce12236ed0898dc544a4ed85a13254c894c548abb44266a76b3c464519d91b67a949490b929251ff4f4ae3a46cc74a62a997484d6128d9bc631168487b2648e9c637311328d87fa3699b1857a348cac49938c55fa454859ff3f0f62651267c6c7f91b8b892d3e521ec8ea253246c37906c767c25464951542445e2a1de36789feb13245887fc55254c955495023f5932922e9d9fe22e67c5467c968a24ac994bb60ea125211b295b85ba0f2923f1b31c5863683bfd3242c94c1de22bcb71026389ec75fe9904cc2d02505218d935475fe495e2a574840c744584fa863699236506c6a57e8a0a6290a7c204f14f94afd0afa294a237314853f0714e20489318af94adc5ba0e4a5023f5077f8894558e5544fc7cc758636997cb144a53133dd22bc93212b11da58cc4cf7e88d10ab10b14b93eed8383ba242d65a84a5c989fe849fa83a7c2161283ac546b9))
(br 141
(br 81
(k 8 13 0x14efd13e44c2456be42f54e7b1fa4f489848a7839ac5e97250891569bc4897a1f4894c97229426662f92964a687071da4d4ed3e56acf4a91541d427323a4d4ed3e51d678954c899162ad2e467a848a3e43b4f67c9dc8e932292f9569726f38c9c26aa094d3e41d7214a6f568891bd422528d12a992f54eff1122f4990fa1f4714d4ed31a354e0ed3196a434a2f916aa53b88c92a50a3452932893389121a81294426529aaae4267ecf12f4fe1af937a6c538b94f82352a9f1323e57aa7398ad25476a6a4f438933314a9428d17250a048a8ed679f44c5f2264b58e931454f9a08cf57d173ecb59aa24ce41c7d849996125aa948689326a634a89356be4ee1024ca8458ab45e90d4ca6ca50912155af90852455a4db3cdf63)
(br 73
(k 8 15 0x3fca0bf4fb4242b66b191358cc543b5fa849f6425373115b44909162fd989093ee2a10d3ec7495b099a8a1c263a891d23b4e256c544345ad0cfb56be6e2631f65c935504e94a82d66286adc86a147d96a8e9317693129682e94d8f15055a750ad8a9f23264a285da2e4ad286132918a508a1388952250a454a5292f956c5c6389eabd2a508af27a4349ca1a6d3e6aa6f568abc5443531a9be43e8da38cfc7d97c509f66722a435f21132f27a98a1b572173f369bd36991f23f54a4c8fd5c852ba42fa14994d8e91330d425421f29121286a855acf)
(k 9 15 0x14a4c93b468ee2f44cabcb7aaf3b3da9c4493b749314845a91a814a90d3f48b932f96287ed65353b5729f0af3d8912643b60e4ca348920e235f2579ed4e21433d075087ccd450a6290bb47cb252a48512491fa9a8fd11a4ac1ddab94f821af93252232512468f91ff1522532a71922644cc2417a89a09dafd9888926b0d132ff8a9353b4c967a7c436621fa2de1abd17b3521a7eb25124344366afb1faed0f215d0b0967840bb49917a768ad9aa83631da2f4812c66a718a88f9f6ad16e568b7429330d7ca6ea66308d1f2b50cf9a90b76ae48499e425218393529485bb442932c998885265f29514a10b98bb60ea14f84ca844a52a2561276c1d5e2f4c91123da644c9da2d49ea5593071922149990a94295121ed2a3b532f95389abf49ec2485a1a7e8bd2645b94ec94484dc2d4b310e2748858e29b5b8a108950abc38a9c1f495a08e285a6d33150f1193314a85287176ba47696f84a1498884a1ac93b53e994db3c1330d4483890a4cc35360a798a652a62be6a615e8d18a5289ea6a98a352a32536325422f457a34e2fd0a18e8839d5da27d9e2257a14f3b2f44db3d4ae90a5508f92f4a521276b3d363a47d0ed679f295314324ed988ed83a853e0a2f90a2a5262bd53a143b5418c89dbb5410f92f612891925e9f6622f452c645297a89539413e58ab701446d76cc4fa1219ebb5d23a45062a7d5390d0de5bcc486d248ecf486cbc98d0431a9d1241c98a943b6629ca5ea0c554214f1d1498ad0453be58a14390ac32d22b410a77690d64cc425f0d425924c5da456833d4aa66c673)))
(k 9 14 0xe904a4998ab156e454f156be447521978a5142ed038cfc4cdad064b490cbd271d74bfc8a91945eae454476ae9345894c64a18a0b1527171e23e6530f1268b84ca06a694c555e52541141172ed988ed52c643e68a5c9e31722e768a7142ed2f517a2c56c6fd22a5163a8b9157687f9e2a71e3250e9102a13fec6ed419173b476ae52922e94bc6870718e8690909393a430d978b10a533e5f0907fd8d6292c547fa2e86849c365e24f0da1be55a26b1547c4350657841d0613272132f1435786314a73b1c5dfa1fea526238af4484974c8815e9253fd4b09019d4a19d42819ac55d21fe63a9496a7ebd17a2b5f30d18e58dfe1fc6793c54a08749d4bd1fe99938bd1f2992e42b5f2ff97c24968869f28ace48a94afdb1c5d46fb1418aa1233c4a94315948c528449a6d8e2bc98cb5158683eaf4f122aed22b19115a9c3454e6217b538ac94949251130d4cb156e22ab1264cf19f251298690d2526d8a92992a4c4a4a58488ea64a578d0d5a4344b932f1099789da21ac921b1d3b6c67312a4a5e28a9152428aa5b0d4ca4a76a0e0e0814c94a7f17a4ca5c84a7c4254a678949329b8a91d2630916e529314c99f2119e4cc56c6243631e452932af42686731225687fc24ed242788b7409d54a1254266a8128a78a959e3c4425029b5e898d1c84cec84d0c7f9e28691d4a5033f4ca0c8a9414c5324565293749314e51513141c4c99ee99084099d354c62b630758ea524c9da2952933c5550299748a10de3f8ce9b0ce76c1c948fb53d02e98acfc768a52f4ed928811db075c8a5569194343b57b3141c4cc95372d15a26aff7492992c25470b)))))
(br 92
(br 118
(k 9 14 0x4ac5285b4ad0c4ac2c3a94a13f426ab2719f4f4ac0c294f21614ee5b0b4a8a111ab5098a356a792c4e3070714c51a1428d97935588734f48ca62b1528970c731263070cacf25a2aca18da127b4abf4469115052625c516228d33ca53c8ab1434654b412120f63ad564f114a897c348ba228ca9449859a292a86c1d62ad1458888d2967a25ca11428d0e6a597b0441cea30556445095284a9371b67826d9f1b1824454a679cea6216750ab2a8ca2ac85a6a9f3aa446792d4a60e294754a4cf15eab299114350941cc695a1831a5e6626c9712eab16a4c4ea9f2121d622a5818b511b1ed2a475114250b3acc446d563aa94959418d8a10caad282953192f47457e3699d152d3a8751149594c1c9989687d294a241cca5f212889d44368aa18db3d26e908ba4e97558774995f12611bb8c1cc6948c1099c252658c1e2f453e84367288a041431749c1d6a4cc971174fc1d2a24e772c6858ee4fc1c4fb04ea23693aac28698d8e667d84acc52d85c5c1be661dc60a232d12b31859d54aa3)
(br 126
(k 8 12 0xc52141758a429173ec2d9565d4ac44848e98386b3a59e1ac41e3ae9628cf16c4b8fb2dc444b9821959f354aa045086334c4d662f353822cd4a13585799e789831726218cf345d83090ce29a0e6794260ca479a62609171e70987c452a8d19e33d1a15548b3c424d319d2e2ac9b0a64dced9e8d9a87d1b4698799761245cce972530708d8d829a36c645da6cf4a834cf34ce129712e46b3ca2933426cb0742ac44d63e25ef34ac67cce3a88839ccc9e982f334e2e4f5111e6518cf74c740e717426864ce3e7d8ab74cd488858a366a404f18ede48a1cc80a627f1e28894298a4c8b8ab889090f129c5e6a95232445199ea620fe5133d179aac41951f1431b9a8a74cd098eba4b3a8ec6a5)
(k 9 14 0x12f56c04e90ab12a93568838ea9312eab748839d5471104bd1a0909dc958ba3583358092927aa5748f314e34e2f2f1f7210eaa7a2e3a56a29ec17dcb48184f95679ad4be1cd4f87cf622c5101222cf0ea9aa4e5e1f5431d4ab51907282752ac42622cf749070f34f94f1107d4989714e79c1d3ee96284984492f3d5589367c4423493978931d44f926cf90c1c4690133c9397ab44fd1f46d0f88840c065e2869ea5c9eb3c0be9f05f2ea4e870790bcc558ab27c426ce50a052e45c753cc3a9e69f83a8d6a41c80bcc87c442b42b4f21b4a92ebce02212cf88cbc143ac975e6079afaaa84bcd0a55467957431ec42686f388c8484a225582b6870b8b8a1a0f1b1098da0e88c841fe86988ee4dc2cea243092124f56b1179a8c85a7619e971e667a4e661d4cf10fa7bccfa20e734cc83b4c99a3687bcd4e26679a849f13342cea26e76559e68184ba54b1d0ad28d6a10983a4e5233c2364bc756aa30a35a90931653073a50227b1d09ad0c4d559809e32f3c8f14aab44c4f221642426530746895204678fb45d1a4916a5f2068b8ad28df62b4e920ea35a9d62241ce910945d2e425178389520669a5c9b67ab5630d)))
(br 77
(br 116
(k 9 14 0x41ccf9da12b10ff4c89490725e824549733e6ab14abf41e6b78e909213070f38ea12b710988b3cea26a4d61b095891b4a4cf20e67c7442d038399f0d085bc4c746e3b154cab44b53e3fcf35b854dff2d434ea0a9c45ff2d4353222a7d13584c3562b5040dfe0ea9f2c44ee0636a6636b59884c65f031330b4ac9c8a12d68a4c55f4f95f589314cc6e2a096a633b4c941142a0d8d26265471b2564ee370b13b8d91b84c0e0e4ac9ea764455a4d5454ed431b67bb4929128390b41e8a2bd3f1f72d27f0320e44c6dfe58c78c2d1b10b8dbce3a26a85cfc8f9033ce5e972370716242d02cf8490f12d27f197d9e681844beced21e4c9f676944449bc92ad636711013ed03639e22d41450a4496b350b59d8b53abb637632369290916b1b9a91b76c2e62bd1da929197e91f217254be123cc95b4c4bdf6474fd2f656475e623f0941e760cf9dc749dbb4bd859ce8a17a76c2c569354bdfa4c49ea432f768815ec242f64a2d498a4273768504a2509cdfb3b2821dd42889494949fcc6160e67790c76362768ec841f62a504bd33c67cec998ec2de240d1b2063f51d8dde4849da444a38ec2c95a364ac9ec6d3b76c85fea5)
(br 81
(k 9 13 0xbd3f426623093fcb198c969313e501848b52f41bd325ec367f2f1154765e8fa52f3101494a18ea6214a5ac7483c3486c54f24348ea4aa54c5071125a8bd2661b15848ad474bd2524c97b0d9fc0ca591521a969db0723a4c65a9292d86a64f30678a879a7292cc65a84af68e16b2d25288929264bd7f8529649531c3398ebd98c5431d4a5e96b1d0fb9499e3ecb55e87f1bd330d9fc2c162ad2f42f67ab58a837d2d537e89cc648ca94f927b077683a9622a4954c89946bf4a503ac35624b47d52863468889f32d0df0d4cad45a9625299e18e0e1f2630e65aa5532ed1fa8692f16a957c83b5253f8ef4b8585a92cff0fe5a8a2ed0a25aadc679f26f38af66217a67ab62f42d57b490cf9ea66a71f0674695a4d5255e81ce973176d7c17a7d989418c8999e87c94afda48bd102cf2661b2f0529f4ad0ce8d2f56a3e53586cfe122242de7a929f4528635a97b3119e4c9313e57b0d0b55b91a4ca863b1b)
(br 88
(k 8 11 0x1423eadc7f91a2dcf33ea4ab516a34e4a3fc8dc953279af48d9090c7310b598cec40e76ff5b9090955a8cb31131908978958dcc62aff4cbb4514aac25314689299d4a41d1529446e629922a83898cecf35299cfa27c7f9e34f1fe98a652a4247da128146c9e869a7e6240c4acee32ff38bf47891b8488dbb44ae328fa36fd05eb4d033ee7285c55fead23e9d9090dad3979098d89325e8db4c929115a9da4a53b84c0e0e09383c2c989271b11b9891b8a90927e0f034c885c548ab4d0309733e5e83849be4cf8dc255a131369271b0a987d9dad66223697c550784c0d6f0d)
(br 74
(k 8 13 0x29cb520669c950964c344993181bb469af47c92664a1a0ff4c6369f24ccf768d3089848349f2b513ec998c6d7a851265291b404a9a06699c48da5e675ebf4848a524c41af5fe24c3fe2297bee9e1117f9e28d5a8418eabd2b2a2a128d2129386ab4809da47dfa1db0b41d0392a1a4043f63614a7cbf62240c1c6231b8acf41f35396a4281c35fe223254344bd1146e7a809014464aa525e43636f909ea43558d90386c1e120ed9dc0ca98cf0b115958ed4361618eed4360711103425da18f038a8318fe2b8bf0386cbc769fe217157896352d3f40e1b0715358e5622d63818ff69bf44b56a5299225f4b0a71a8833b7689f14a3f1925714e6498ea615c5a8ed43592638189f19da63b50d2d5271b98a648fa163e4a59d90229efd9487ccec92a7b091fa194c95ecc636f3)
(k 9 16 0x15788cac84cbc4257a4644286d4ccc5da0faa17e8b5324bd0fa96a62998687fa1a84af40a29986a12b51fe84a2226592a59ec6c528ed324b513d83af4e23244f5219da9480a7abd4284f531abc6d3f052a2b0997d4c4063a4264a2d4aa9f501869072967a90ced330317a528b52f4e232467a941f65ebd4292b21298c6c8fa36103094c65f534cb4c202735296a5ea522d4bd2b6fd16b2117a5a92127f1152cf636f31079282634b41d3e8510d4290b2a71b40e4ab712b4bc97a37318a85f92a65421f43fe0e1f4a18dc74ed23685841e4aed9d8ed49606b723a1e34f23a92b1cfa474ed50a642227d39892c748ecf636f35290b2dc29602f307d79c1c8ea124864a5083e63a76a14474ed3e47cd4ce649a06b71429998c6c88a0e25b5340d6e475322dc96a66021a70727631a06b72667aff083a7d0a0eb030ed326073b5b898d4c9320e41d1b4bc318beb798c0d330d5a915494819e67da963cc52a0e8ac0e5f4f0992ddfeb5081bb4755b883c0c8da5ed34688322b034cc355a79)))))
(br 82
(br 98
(k 9 15 0x143569e7012032d0993ce0278c947f8bd20e993991b41da6205e7151e641c839ff1ba08f398982504c97e8839e67ecc47e8fdb0a04c17c8ff0997f9148db26233d1e6515021e52d6389992669a65fe169a7c05112231b07c9fe3663c9c80a3b3b1015e9153e51d44532ff228ff4c4f126b010bd264f38aa3af91fa4c62a45c998887f8f33e4a9a2c05318e976c61494f5fb1b1117e90144532ff2224edfaf164cbc3cd3520f257c91f30525125799824ccb60212f46e4e3e49ed05fe991fe8bb0427af9938ab31d0b98bce2a0f33ed1449686608c74c84caade72d28a7fcf6224b47fcf497933a0a2e506364f52d88de4399415082f941299cc7755833c7d07637ea541e67fc9d338e8ab8a91b4ec4f622ff1fe446371d2291b1e63ccfb9ac5411735569419ec4441c3bc0511a29337f879c45418dc76c607d98c54a2a36559315ec943ba2a7f879cce8a266778dc7616e928a78a2a444b70fb55b051a2dc3e5567fb049aba6ba45c286c12ddf274a22ab2771b07ca660e26622505d2ff9e89916ef11f645e0e53ca7a644cbedff1196907063d3cea2dd571112f46d1163a648590b559337f855d04998dba63b21)
(br 86
(k 9 14 0x2131f125476073b08ec0cf2222f396879cbc5e9e63f947274ee12c725e1fda68191f13228c835ec5474c766647c76a5b199dbfc47c99a5ec746e12284f921296b1c41946ab939194451b2648fa36ab0853392d3f906bd7f8993cc78a36a30bd999e221343525418dba63a4ec5d0ba449248ca028483bc9d464749dc6dd2ab133459119684a96251c9d3b8d89528cb184b1c41cf94b67628c99a36e98ebc42371976844c6c4d5131f257197e869a54a3968a30bd99ba63affbc914609192328dba61245d1f147198091b12260c248c92f8fc043b94641d06f19691b24f1124e8dc65da4b53d1d288d94789ff4f11a5591f418675188dd048dcd5d2897e91f49c4cd2f14335848a324e4f1b3c44bca645a368188f94cb128ca0cf66646df6ff8a863c04639e47898e31de65543f8ef438da8c49c9e9415a4da5eccdfe1dc3ba84a1c45418d91f78ba63b6326a50e5a50cf39283fe0335141446aa7dc5488bb44ed8e55c952a0eeab222a1a4ac70f15e85350d8f1d1561fc675ebfd4645d1513b63c9562237093b49ac543b9fe50d498d8771b4bd78c75d30b)
(br 80
(k 9 12 0x57431de693895d64788a7bcd8f5d3e91925eb741c31e6241d0a176c2f30ff9087fc849e1ff21359173cd2ac146c544c89942556525311ff2b8d9311274cd244258f4379839a14f3838852dc2145d63bcca4881a134f638937f867c85e2999789990b92a24859e7192024cdff2b0997fc9c42de2425078db3c7884259e931ce3642d1b558a4c6de67774c74a48a4c1e2a5263a3050720e256370b98839cbe323ed0740c41ce62652a58c2e4a0ef031cc50d0334e4a4c5618da64849f6858418e743558958ef258d94953d2b7fb0442d035588d1de3620dfeb79094549c93a5f154948da0e49dff1d1fe0ff33d56762131b3fcaba0c648a93b8c8559de3a2ad3b92c2c819033ed562561ccef458d9273edff2174bb44a8a0a65fe6382ea555608fbe6624c433c6483a08338bb019aa542dc67a0a62b10eda2847c7795d263a24f1d20f1946e8214e45a248ea3e8d9dc659aba6c646cc7232ff0c7929741e6c792ac592fd)
(br 74
(k 9 15 0x1093cc326624be3280b041e31f808a1c6d1984ba48490110b84d85462c309405e63e48587f83bc43f94641c05323fd3d3e47f92f40c643fc05832d1f281a024b5198492d28ae90ca41a6b09858c11093f8e71b31d932510388909405031e2849337fc1c409e214d3d2ec6c3e9f69ec444ce124ce4e9094f85c9546445271114be5b01156425118d8f9237411f681c45ff3d2422969fc6c52d9f0715663c4617314c93d17a93c641f6cf11a9ec5c85a32bd39d148cac613e39cc6171b12d4c9014657aff60898a9caf1094467b1b04c97c892967398a4e24b09405314469ec72321f2c14451a20f314657a20260d6420666f915f119ed15e628a789f5d3152767f8c710ba194f81aae2211b84c644c435bfe37612631106531cab85a4f2551911032d867b21242838738d8a755888a9e79242859958f314c89d99d2524b410f2594cb1b12142e62ab11b2bb278c8a7a575d90bfdd2ed162a09453fe2242463957278093d5147dd06324bc4c9574112b47d573574839c5d1b22e63956466370918e2446155c9c9ea32ff19e3062e799fe6391f15f2b558bef214c931fc4ee328b84ede2538f94146656730ee13b516331733c39a36f329a34a194124e8bc0428e83197d8a71dc809fe3e5048da3e84cd5d229d4123ec7989942f87d9d2af25698a9c8aa328da3e5f398e928ceeab0a9a8afb9a9111f7159e9d298839b04a319e3228a7f28a7ca76678fa0ec6fd)
(k 8 12 0x1153b5011123e99325081444fa808ff0993ec6d92514ab222ff1418c844c6cff888a2c74ff809147f9118db24f33d13107d474fd39c068a1f49da3a98a26362dc98a65e22244c9315e9f4475320e7335ec05ff2f1565b9e616e4cbc479d1481a66ff8a8f12861331b98a242ad6e4c9e7018e8992371976c844cdfe1ff333ce3a05e9da8197c243c66641e371d1538d91d99bfc233034064a4251b8eceef24cd03236ed13b8cbf44bd35348da0fa4d5119ebcce71509ebfe660e7457988b1dc2ad1641e76738dc76c62ad152664ec99112ab8d8ab46de71d1564ec39aac998d9037fbb642e9)))))
(br 87
(br 74
(k 9 14 0x4341132d2133d86c6c46d0d4262a43527425f325222a0a6a16253162b499d2e2d6b1c9c9a9294d68b2b28a949ff332822c68a156b12667b1b8a90f45c2067b332aa628a2c5ccf2b0559c4a192a1b1b7cbf444429d0d2e18c837c86334c8da2d3234d4325c835e9151e2891fe78a36f949ab429f298690d4c89911b436b284af512252b1286ab11999a5685af52e444ed256b128a435632921276aac88a5284a662ae91f62048091746df21f6228d6284247d4192b45e8a811614651a20d63293fc1f51b1b7e8fd455191f685c243ee2a3f4f98ba1224ae985d1499a167d90b74885c26872922a1ce32ff0fe27cc6565194f496a4ae939c6d7ac1078af65a46cf19285e91a40964b17e92586825a9939c6d0b7688aa7b33252ed16249933417f9330ad94a4c4ce764362e88a528d14f948938b91786ac41c4e999933318971c5a620506bda287697b3307ca5246bf6663e529699267148613070735e8f94545f1116294e4e2b4456831927e224ad7cc947e8c184a233d8d9112349331460a4e4953d466763e4c1a7bf65212e7c88d60bf42228d6088d2228bcf5f22528d83b144b88dc243ece71960893a2f3d0e7257caf68af3)
(k 8 12 0x831253a53243485c9492c1c7ea0e41e4ab124a107255b8650cb2560c84928632645bca62ae950bb41c44064a991014c912c13ce7a225d2bd0975e8999a679c551a3ed0d1e3254c8bd17b350c641d1b1eda646de71517a22c7b4cc943e5114d4c62f5a70da589a8f18ac444a522ed1dab712ebd0f61431d4450d3c486ca62a9974ab4809074065a3e64a2048da0e26b4579a3479a0e92af62a2f5072de1a1174451d5583e4fd7fccd3e8911a5ea1a41ca2bcdf23fd0f46c5ea7694c1de2799e87d23455a241d4fa46d2b50c718e89314e8ba368b070fa8e91d5594220c7d0a73346adc3e87d46b06421fe9115a448fa5b8891f53e0ba8955c445b93d0f33ecb6223fd2d2466a22a4bcac3cd164892e6541c558ab79a263a8104cd031d4baf5d2c5))
(br 127
(br 98
(k 8 13 0xb799c548ac1c1fc9929e2b1b01f6368d5391107d4491b1b4f8a09fb1b207114c8bd264f110d3e5324cd4f073ccf48a899c550d7e80fb3f81cf62216b2d13196a24969fb2b1fa2644c97e233d8d8a0a7d2b2369334d3383a542a464a8446ce64c435c560623af94443ec55a6993f86b16e5311d80911819a67d4b85a9f7110fb38ca4436524550d7c9414f49588949574798ea65262541ee0631a6431a44475154460623499319f45e9154cca4aa71b4c9cd4f2f11d4c92b3ecd388a36126b529c53c88d2d41b692b46e3a998388d1332d6083a96f073044bc85a67072de2a9929e132b7aa9411a74b1834fb689f2de7b113ec84969fa9a8a71fa999491b5e84fe0627c5aa4c998dcf4264594fa75958977dcb62224c1124badd336342c13e7d49c6c4c926112995b94e2f4914bcce3ae9)
(br 86
(k 8 15 0x58c645a9114a8419264758d540c14057a9718c7b99897a5da6418f942c609f33351c7c304f996919769111271b2964ce7288a8e2afb126465112671d20276a3b0b9f858a2355146255274583885a5d82e922a22c7b202630992f65a264bd8094c939781fcc641af52a0fb29a5c498f95e9bc31a9d460de3f94c29a2c769fa42e2a08b34e725186a0c7e9553ee2a86a4d624a5114d446d564cc744b9394a60e4a582ed74a448886312eb724c3c52ebda296a0c69912ebd8a863045c54c68d0c6990c1a28c13c62abd3c8630c676a22304434ea7142e528d20e3c62a0c71560af54612950495c460e753b44a5da4a4476174128b113aadc9910b7892d60af5d211976a1b07146c11161fd7a0da8322c36a4ce24cc9fa9e99a972985c55627d)
(k 9 16 0xa3214609924c9f42461a748c92644c9d2c13ebb455a3627673838630f2449cd6e18d463b5d2b504292ea38c90726b2f23a9aa8e02232aaa14b51194291b44cd5d21f28aa6446df2a3304e911b74a24e641c07310ce3313c67b1b10142831c55322331560cbc99880a331597a368388cc5582a30a341d1b183194296ae93eaf4146f9869071332f28e3a1aca306f29d469108da8ce939a141498da8ce98e8a39488cc5494c1d622c5927d7e860a8c28b318dc844296d5855532a568a9494ad822349924e632f3a4979097493351c1c2a493979464d52974a446092f8a90d145749fa425823f62b494c4ca2ab294748d982305d32195842c6c58bf4e98c88da569320d33266a3839f5daa122255846cc53d4c8a323614e0e889310e7557c9071f31b444be991114cba65a22a7ca8c7cc6c46ca39687d14e7340453c662ac111b0a70b5189ea63330a641c2e2b070a78c91984909809194c4c141e5ae95e881a644bdf61f48b0fb3f81c4440e7ee912913f3ec852d85c1e1a2f47ca628aa6414142c56329e87b0da324f627c932fa143d8be9585f9ea66631b0a352c8ccb61627a9327a98a8e3608d8acc6670710d4ac51c667e0d24cc8519989094b60ee9768a726676a82551162f54f45050bb4a78d9a62f4a799cc42668da85f283829a7ca760c241418dc55078c8ab1a65b1124b8534f94e71988465633114707749a42f53e558ab54a445053e4a5112232b464a0c1cea4a446a22285db311828aa0f414c9f5fa95)))
(br 132
(br 57
(k 8 13 0x10aed0c93e8e23b4f92ac444ed839f29f4287da668d9e73d3e4809253ea1b0740851a0512b51153e4c14284bd1b9ec54e9182654c8f32dc4296ae944af4194ee839353582dcd6f9429073e49a8657ca3546748265f30d236485f24ee0f1d5a94310d4665e4bd3374c544c5614365e1464cd84429de36f90ee46d0b4852f3a4cac1276564e928e670776a847e91b42dda4d4ed11b53b257a2649aaf512236ed10b92a362ce5379af44c8f32657a898a84ccb42aa3bcc636ed0ca204a1a2e79974eefd122494fd3b4c998af4979fa4c41c4ee57266370d7c88dbe5294344a54111b3b8dbb42764cc35f2889dab500d6aa9ec6dda86b260e14e9904c94ea68da7c18cee11b59233353253e464b19948da4ac953af58295)
(k 9 13 0x26582ed11a648b710725cbaf328d02146813261ab524aa2864c96520852665e929d303868225d3414c48ab044c982c98daf42063aa0a5264840c550d0b729e83a8d031d5a88cc6c8d9fa515d2505295160e81099978852663649c67cbd3b749314a53b83c35daa1079d3d3b949294ee361dca714f3b868bd0fd50ca4538ed508ed2f53f1b25e94a770d31cf63b445d294ee1ac91294360e7988174af52e53c46c6c3a4baa7a0464a361933d49428ecb1940af582951622c8c14957a16446932455634918244af63625d254548aba44697aa303fc544cc959eb163897bb451ca44c9255ec0422e5e1fc97a527783883206a367ac61aad10d3a5da0c1292f9328f986837995468d32483877464429826510b0d978cf24cab5190d74bb54216c3a51940ac44baac7c825a7707589930d1d2519294ee0e2acf6ed2828c93e24ac75183cd124ed273da7c79a5d56bd4a925254b1174979624ad3c4a893bb5d250c8ad25252ec6c83a2a1e4952c5f30d146588ba2c47c92e9333e9e24c379453f976363e451a3424a77839f24ed2eb112e9986994699e6a18799113e686974a9461fd624752d07f8dcd5d2ab095858ed29e86cd4589434357a954b81ed2abd44858cd451963257c91b07b20e7745162979d33514725679274cd2f0ab235464a9c50b8ab1d5a91))
(k 9 15 0xa33a44c5254650d979191dd4627ccf74bb4232f37d88d957257c8ab8082ad7b2d1431b17a20d624fb05fa10334c8328d7a64c95170bd2c5fa51bee1a2832543486c651125a28636fd12e67a8c4353b5899ee976a54aa911a19f6748f30f9589d2938d8a1be43a5271b12ed3868a322a67ba4434f951a343c91574a648a93f454f986ac4ca18c4c94c299fc4a8f2749ec33e4a495497ca8c58d62265d283639253b44b94c4b9069528c2f8cf4187997c833fac556ad04c97aad3c864a22609029f4a888a7c4b6229974b1421aed648c919229cba8d0fd2dc8594a362dc8586bb54229c3890d4c9e58a1075a6070d21a639014345f789755a083a36360ab3cc0d0b20e3bc6ddaa110d46df21bc774988aa34bd789251f23d9068d1f292af58e25d56ad518075216370742c8dc3542ed08b5591b31c55a9cd246c8698eb720ecf216ab76842e8ea48933ce9f154cab427d022de5214e9927e3643c4ad330163b15d31d))))))))
(br 105
(br 77
(br 90
(br 138
(k 8 15 0x1da7fa235312c6a8ceb12948d95a338e947a4c889d26a8b13a6369f15a23e226a91d1e65e20e7fa3ad5908d5898524fa86b556223c3ea1ab129486a02d551846e6b09749d48d876a6ae928e1a21a284ce4fce488c05fe1b49f47851284a927c7fc05aa872128e9094751313e25e6d84d4d1e27a56c251d8d88ec1d016a93112aad23e91c044e521338aea17fa644390d10138bfe0e1ff31405322030d26280bfd4646d2f08549499146621ff3138a024bda36b10e519313465f5347889c947f93f0d21a27dff31147016aaf426ae9356269592b21c346224464a791aa92c4c9a90f88ba51e44cff4ac988591c6127fa7c849fead47636ab07d91a5628c95a7e8fc046aa863a28a8dcbe12f3)
(k 9 16 0x10d1e70144480bfc2150335c74888889931b43e1a27a9aa1612405114344461aff9fa245e91d32442bb636226216370d405aa3b5d224c27cd146aac8189f8da1e878888d272ed202d5086a3d11354a243b2487a0264a366aaf45e9da994484cc945e9da3b50a4cc6c5590143d0e40533112229a9dae911d86a02d536cc49091b3560640dd24c51d09f8ebce221732d494485e71d35602474872f46495a9da625655b8ec6c4051d3a97aa386c8c242a18d9036a83cdaa1e67d2433d2764b0374889cb468c742e4d18ebcc359256a9324f4ed7493147c0e22264e91d27326247622509a28524a8ec0e12a52220993cce6819533d90891c044c4e93988754c465a4c5090fa4c4db11929233544c646c9043cc5924b5453ac461a3cc990d579932247035e9ac98a232f09ec0ca96a8a14cc843a933130de529324057aa38ec1c514e61cca98d807564c96967923687a1c548879cc4d1e21b13202ff17b1d26276a3a86aa54620e888958dcc414711989ff0109f98bb49093950c748e895484e7254c81a3095ec9452e36ed26227d4280c742ab1d27e3687c350af9))
(br 94
(k 9 15 0x1db552b4f13444555b411aa494d53ed3c6a8f183c8c2166a46e2a1f51f4c4879928f929aa8910a92891a44f1569556ac343c632474f321292b26623cda21e7095c8b920e7ccac7ca4b1d1236aa4b0110992a0e49636c922a4dd1b84bce7a22aed0fa8514a4e92242c943ea123249d92c1c64a648a9e2d5899ac40d0f21e84a0299928929e28f24b550a94c876ce49f42cc421eed42c363614a42973411018aa65094960e4643890f44cc50d2e4a5a7691c05fa434f124b016aa1c0ad97c24fd4b8fd4250d428991e6af8a8671bcaf1aa7d0e627d0b31a387ebb52542478a123c4d18aa0250501929f4355e22e60e184789aa9f4ccc448a62809da41e130d3f9131f50d08d9ce4a768309fc734ccc59e21ad541c7c925839fb2b3246aa0f0111b4566246e12f33590d4048d9e71515998841cc5da0d54fcc532fd132928a5cc5fa45442b2637092366a9faf18fa54424f189852e132f14b92c1c7ea131f06ac75e22b52584c4c7ca963b55278c6c6222aa0a4b072971f1fe1db31345f31b1027f9a20eb077892525ea3b45f3139c92f08525d2280c241fc8730a6a4048fce51537c942465e4e5318dbb61a25e6abc47e9f22e43ab56021ab013e4fb41096be4fd9891d3e602991319c9317ca1a4c5faed1157cb4486a2a43626184858e89badf1b98c9646a315a8c9f2494f9768b9465250974acc5fa344839f44e5464c9aa1aa7f47c3c4fe7d56c4c569a248d2f0af28e3268ce4faff0ff3e8f33553f318a8929f51f24a35a634f23e9f84892c1c496aa494ed9ca8c33cde1bd223c4fe2528fa5f094bab492b561ab1)
(k 9 15 0x3c60ed51e66a95b150d58c923294950974a93b454fad598bf46a9154e48aa72ad89c348688dba4fd52894d3c8da7c9491b9ac355b091da29622294a1255fa44c954c8fd2744ebb5d211d81bb480a65aa3a49527476a640eb153e9da40474c5532d557911046d467d146d152c750d354688d58c9113561a2771d74bb5521d27d2069dbb447c574b91d22c74b444a94674bb6464243dc3476a12e92562a8d086c7d2a899093b5d2ab1fe29ee98a81ee4a792543c5158eba6469923a9292a51a2625e8999c5fa79114ec1ed11338ae9991a9428c4c9dae98e8444eb258989aa231384b3d5ac71da23c46bf44ca4a7ebb483a4641c3ec050d3c8f141e26d5578973b43e4fa1d4e2fd107928ae9f622485037688192f197e88dc8c9711b98c1e1ad55891114a3abc44b8a967c348f90110792bc6922024fc7e6a11da0bf5090d59e90940e4b1111d6aa4af12c8d52470124a1d68b110ea92bc4cf869e486a128091f4950d78a5420ef1929da14a2475d3abfdfa41c9733e1246c972130733e1ab156b244be3e2231f8994611aa7425d246c51c240e66b28da31110743d4e46d3b84ba54a10a8d07946962ad1d283833e6ab156c261a19f4510b1d4d4a7a04b128a12ead9a88713b8eba50a8d078ba63a879e656a9433d0a2556226a359357492a732769719e83a151a21f351e687c451d52c25fa4043a60e236020879dc6e1a162f323e91df56710f3b7ea9daab9)))
(br 85
(br 92
(k 8 14 0x1d29ebf50d1fa80a8c3149ab5602515faf309da97013f6de15a53dab0d276fd6794c7492112ee952867ba61a43d1d26a98bcd7a26a4766e9ec6c2c4e929cec56850bce363cd018ba3f4b7ec24749113cc428fe3c8e6e9529112228dcd61a2c69d90f351d24d562ad2528ea221cc879a8cf4089dac48736a147490ea57e842c44e914afd1fac114a60bcd8a08d90c042766d87889a26370d0852446d5891746d0efd6aa9c44d2e23cf312e479471152823b0947c6c25e6a80bcd7ad114a3a6120c1749e73522e4f61e90b5602101112c54691356cd443dab3d0a38084394ca309e8f3a836a3d5b2d888e92b424f019ab5444eb66788940e0244c36cfccf56c461a444ad3cc9319e5291189a3c47a8e3ab5)
(k 9 15 0x953048d9d21033d798c13a5a246cf34aad43f4f34aaf4315fa4ec80d2d8218b1d27e36344a5a26c5115589111418fc5458a230d406964351516b2d89ab4d2ff08f68862c451b4f911808a11e695142285dac122243e363458243dd21278acf423e96adcb5e6b510f68af612284d13141dac11dae921a76b567629e9f0f89a1c4a95a067c7444c35aaa10e97690d21aed6aa543f85356cf64259e1da5f4bab58e1425395afd10974874ca4196ab094c429ef989c954224b13688ff42494a6a92c4d5aed0ed3f542d5608d546c424f64bc7c8b91b76a135f3c417d2e3f889bb51ead0c11d4ada2860a3cad9a92a40498c24f992b457a9122a07494d0e4bd6c13d4ae2a7cbcd6a932563547e9ab2b809ad2a42499355423b47488ec548ebe51eb508ac6d1ebd68853115a092b3cdf244e228923a7c8499c4f97988929c5c88a2a4451d7c9d2405113e5e6b5236889d2d162abc7e9da1d56a354f30b279ba46a89ec3cf374b054e264a33a45ebcc7491521eed60a9c206e99b8f343d0e8f688f33548f8873ce62fd11e9292523e87cc5fa424d179af52a3f4d51fa8ebcc3ce2a212912430f0fe47cadda4ace97eb05424444d5254f6227c9fb2b095c8481c4e227e9d31d2364ec8b21ca621d1f0f23a474b193543cc62a4c5fa45df228a4563ae913f52e6293a1e22f36291f07b84cec4989d94d1e458a31094751568ba4ff630c73d884c4ce93f914146751b51e28c8a9a2e93fcdd5aa5))
(br 69
(k 9 16 0x879e2ad0a974b146283560ea7878a764853b1486ad429d824544350241c9656a9d6ad515a304d523d4ec915a43460a0ed553ac4435622c486b255ac73e841d8a60a9c78b1d231312a10aa7285da254ed1424ac3562162c712560b2491568d123c8aa073723a64c3468942284d19b90786a1c27e9629c79b3e76735ac2421a89a349907597a26c95690d1196ab1c464d564a84d121a1fa86c8d153eab5620916a8914aa8c226c91fa8aac4faad608ad22a4564621e2621c7d99a8d6aff0957e895285aa142d508f284b1848ff44e2247489c45e2ad6488cbf41e7197ea84d1222879fe24b3b4cc99a5d15848849e2c989ab58e27709354509a24c6067f8e928489a2ead84bb4398d5988d528a7d8c9452768f7487fc8d1743c7988745e83194a8c7232ff5691728a9b98f250c2439931950bf4818cf958d531de61e72f2c643cccb5cde1218f2121e2627c23c9f9bab5ff1560818247a0e445e74592879c55aa3551243c4793a6abcdd2a7109928959e76d8a92b768d541cf30d590b3e3aa11372769d929454dcff8a8a38e896c2451c75e6d15a883a1e870f195c5c7e8c78886a98e878abcc749321d26ac55338b91522b3d21e8aba5e71d0e9878e98189ec5dfb3b0c141ce94468a2b5e24448aa07452428ab54749aa56bc54e63c4d8aa5)
(br 61
(br 92
(k 8 14 0x294d50a380af4808cf498cf12780af4809e6492027eced2e51828e02bd0ad4f602d504b946d580c742852e51bf4c333097c357a2470d27719277216a8cf1ab3b107899d25e9aaaf24c44eb6a38e880af480939465fad50e928dfa1aaa31aae980c76661d4c529410f0728e02bd23a21e2210eaf28e02d5a09f42043a55e8d7e8499d48e8c19aa228d568f327a7494690c754a13b56a5c83abc248eaa35ec2412e51bcd4a3cc8ec1c8da0eaf21248d1d80a8d7ad1)
(k 9 17 0x6aa1a3fdda9523a76b443fd26434a520e88a02ff27241d931322674c752e0ff8aa1a88a1c8eba53ec50ff7e8ff345da44c3e89ca027d24542ff6a8107091f50e4c89ec25e66a879de49ea1dfa951fa768fd3b53ea114f1039d9e73d4fb1427cf38887d4b62a242ff76b454ac1132629821d4849db3b648748ed50546c7146ff099628ff3c488a730d648ff51c4cfa33c35676c512e51b1d22304c70c1286121e51388875265e2c952ab415b275291320e799fa23b073f58a3048ec1cf368a9421b4f8494b938a521b099d8434faf189ab52e23668a1c80a1aa588f46cf15290d23eadc6e12954f8868a5c96032729e31e4f090f9434f148c4c31d0d46e1221b259390d89ab43e63a46e124241f63af989b4546bd1aa1feed24aa56890d28c4c9aae9568ed20e8ca1ad51da435076ac84769ab1311e42492a134b8691142492bc4426b70d89ab5924248f1db0d28c78925424ed86c4c23e4a226f942636495152729488fa3a47454760ed15e91520ef90ff8aa3b0121a5690d47542435113a51341d2241d4a0f14fa2452cf1919393c54b83a443ce963c5218da76a529c947e87e93b8dcf5fe3a602496224f4909d31d2964397a79d160e504ff3a44b515a0a4af10ea92c4483a4a1e33d88be6267d0f98d9d244e224a51d096bc626bd83b458aaf))
(br 53
(br 87
(k 8 11 0x404ff03fd7b018ac1c4ca726491d1f293ce4c931c4c17267265fa49c3f6a9113f45ece5464cc4bcb4f116a62ce60f2321a88891a232d838d520e86af4868f9898d17f911314bd839d6724442662a91a0ed524a48daa3fe0ebd80891b546a890cf5252232d62c1d934b1a22f50d3090d93852b14bd435e23b4d5141839f2b51f26ab14839f223d12bd9c824cb2c50b94997a529333d18a5a8a323d7a3a54a4cb463a41cf929452c644f4db0d1da6aa84449134760e1e29d224a59eb15931b132265d248c509325ec55aa0c96a97a6314a24cb56a81c5a2f15ed142d4a18ac760e24cbd0936296a18d7a8f17a997c88b9e3452521724aac62f3d0fa1f5624c91d52ba5fb2b)
(k 9 14 0xa10fd95a3a64909345e6a52128a8f3345f21a2f352884a3aa15a87e8fd79a946a856e131d528d54456acf5ca4c52d23324344ed3a93267cac4a9a2f31e64adfa257154644f593096088ebf58a30507212f368af54a3b4d51fa76a9433992959e6294ff6aa5476b456217a6ace4212cf2f54a50c745e9ab0117a68a0253c50c5dfb2b11d4257a6a9194742c68aa5c5c52e5f097ebcd72970f933cd11da899017fb04205e6898d18ead431c81798ff8090909620de2f968af4fa0957f8d1768fd445016ab043b90143525a78f18c8ff839251e244d3af968af52207ec25e629e93bcd7a950bd8e884af45ac75e6d152849b54475e6a50454b94abd08124daaa110d4057a21ad5449824754a755ca8c2068da450e46cf135521958d50fa236877e846d0efd6ab040db1b43b15e61f288b14d5648e90d58b932275e6a51e64854268ad63a3cc768929f4a57eb2452c64c6dfa325dac12024bc92d2c9ec6de61314953d39c6c8689592d2d92b5848d520c3549d5286aa956b1d103355824358a911e25a8f941cb5479322743ebb582434f16ab26264052b0f34ad1d4996224c67a15aa23a21dfaf3529246a8d5868d529452a1dfa234a58ea8572a7))
(br 45
(k 9 16 0x1da68aa489972ad043cff47af5a20d54484cca6fd3cdf2bd2d411ebd84b052a1d2913fd8a56a7c3cd0615a255aa7e94c80bce4643447933250c52991efd13276ba484bcd121f48f21a2558afd13d4957a62bcdf2af19e6097233e1a4a474c343a4fd46ae4868877eb54a63f44a8ed74c25030b97e9aa608c174c3c354c99899e325f23b58313478b917284ab45cc7489847ad460a5612c997a9c464d12b55e474d1162748e99dab54e33d1d19ead5189315558ab2126b92bdd36f0b9588a724e422bdd35f1d8a7086ac440ba6764fd3d0b991ba6aa4dd330875390d21b094fceeb36f22e3e5522e49f21caf18affa484f94e9114eb92123f50d5ca1c8a9f2afac8579fc57ccc9da9ccfaadaca60f99ad2429e5f6b15e434f92b36f53cec19ead51876c3d1d18267ab43c512c953d7e26113569262d4ad0ea0b58eb45f3135194e7d0b14f82f5a2f95194e9116a27d2a2a4b5628f943c6096a64c254e8721216a84b3d26435460fd3550f0f53ae42f81f4c5435273f3684997c1f5a2758a8992129f21c43e12933cd1231462a245196289b45f2afadc6c3c55a0cf57c997cc6cf13554e1d258a7c354c589a9d220b567a4c3f51a6a962a75c8445e662a4c254c579c8c889d27ea246895a3cd2a2649524cfa2d489af51e2349326446cd5515e6b5748d52f50f62c546885ebccfd4a88a97a954784697a49a3c4552af362be55f2b)
(br 37
(br 157
(k 8 13 0x13184af45c962fd162528fd202869847d14d72d50d53f5623e476c24fd52b04808b984a1a17309436c629592ad1d24050d6aa3a0c14aaf4b52b6122128db04d5212e90e947d825095a21ce962bf54a9f1094a9426284ac34a109529b15fa2370d12386a555a27e0a69591c050d6a8831faa574abc7c8f96284a922c52e5fa21a5cad5d22255a27e989b45ca25aa21c911fa81354b960862b04ad0b9869fad54b90d3a458bf452b04809fad51fa162fd6abcd063a4c53044256acf1fa3b582c90f38089899f1b868877eb5423ae9878f3304798c176a3ae984862a54e921cc97ea94e6a7)
(k 9 14 0x254a10e944942730ad488ad5094b4547c8e68ad152a7f0cf93a3a142731d86295b5726284d2d1f4cccf29a7c1fe260ed84b0445612b5439723a49516aa2a1d5e44c435aa354c992d2c7e98a5691d6a9846a95af14889f23a79860d7d4b90a945ca6284a1c42531439094ab24e6a71123e84a91a44a273347c4ab3cce23e67a54528cf84a26ad0c148a9cb93784757b130bd4a93744d5aa52969c9173cca5a6f094762a5eabc3aae4fe0eab91aa4f4d53f5e6a743a8c869fa5790d54a2a3e50d9389eae46295a68abe3a49c5a95b15848a33a4315f28a9faf31aa38b2420e52ae5d31d14658941525d2adc586394e5085d6295aa51123a47162844ba55aaf14a4760e2b59e98ae476930f13554e2b456ac47495a58a4c2557a58a7c31487b5626a74888b97a7305ec1cf341a5c3cdaa78860c5c2e92af339a9c29e367898e3a8c52b45aba62e2b5076787314f1b14e5ab54c779a4d4a2840e658bf542a70e94458a4447999f016a878cbc7984bc05ab211073eba63a184799f458a9dfa935c8d51a25cac4838bd7c9fa9511d7995a475aa1c5faa120e3f479be67a356422f48093d7cbcc80b54fd4ab143557205352c958a688731fc8aa0e935aba55f2b))
(k 9 13 0xb929c5897a5a85a942569e5fe9f15a2b53a2727d285321a2f94f87cb248aba51eaf142628a13c8c1315d241ca557862a642748ea7b2179a94748b584a7c4c440cf4ba294c53cb254e7309e9d2629cc9e8b574c9d4a075679cc86a7a74c9d72484b17f879b14ab8c57ca7f21172b1109528f32b62a4760ee957a4c5a8889d4bd24c88b3d5a23cad5283aa2f0d425723e51147488ab441ceab98985a94a478bd0c1a48c1aa9d4fa50ab44b483c74eab97f8a141c4f9e68903ec75a256a940c649c749f68be55ea31924b8315d29718a315d29f07eced824ec3cbcd8aa7162748589d2fd9d8fd454a2a4258a9de6830a1398be4bc5098b213a63a484e993a4d4a14a3f57a234d52f47eac4c6970d53f676294e6a710127b113a58a44474a43016a92f1016ac8483ba63a0a5284e98b9cd4f7ea4d721cd3b050c84e939bcc4c96a284c50f94551e2b4c54bc4cba234991aaa1314f216a8d265d22e47ea8562630b5479073cd8a20ed52648e972f3908d12e56221f1546c8abcd0774a4d5f2b))))))))
(br 85
(br 137
(br 141
(k 9 13 0xd54544456a62cb49d09b2256a26da2bd2224d4990feb58fc346aa2a3553a495155ea5a2e5da222a52aeafbb49695f76bfc3b526f92ccac96878c9488bedaa1124ac94578fed15e8a293c8b2ae7f14e509720e2bdb2d55da112b912a4d8d544b1c3e53644af61a91042983355e8d5495e227ac17686aa6b31868ed26a2d6730d7cc3c14b56e6abd848d10a54e8ada24d196a7ac5888449355153ac52f5f2304d526a4f682c526abd8abcc3e47cddcaadbe864e468dbd0fad853a849b33c5a94ebd0cf5aae4295419585b2bca0a2d12c50a5314ba146a51d2bd315122dca35ab46be21a63a844854ac51da5a8a31fd4ab921a1fd6a9b146458a72927f5c9315057a16aaf16a7f14a8b629255058e8914a5262a282a4a7aa514a5ec541fd4a4555ec5448a35ab46af1d0ee5185f458789f2869da5f08233d629b3f863be4cf19e9121a608ed4250d67ae4b614e4d9225b086b3d36c70eea322c3e5111dac12f52229d7233d367f388c124a3e5a249dda1828b53a449b4e884cd5413b5111113c4ba31ca31fd12a5052a8c7f5e91f0538fd058f1521a7687da83154949aa230d638f14445a91642a4a24ca58ad058af9045c554e3e64a22a8984892a2af95a9251162dcd45776b050ead)
(br 129
(k 8 14 0xc523a21ca331e4a3b642a523a769478692b43ca188f28eaf1d5acc46a90d2b49ac7622cf256748910b52451e5b6ac5445486cc4ea1aa5e8b9769d65614b251415ea1a76ba452b561e2d431d1250a9433e226aae63a1ab151aacf56dd41d2a522a8ead5a24951d1d26a96f2162a2c92a3a9a89167a745e9da5299e8a874af5063b4bd488a545488b3d5b09029e22c59a9aa4f44ae229d087688a553af4ad928a50d55098a8d112505a2bd25223cc53a66aad8a84f5254a54f0f2b44ac83689150f72149542568ad4b9465aa9498a524c62a14eb7ba66a19e16d4f4f2828992a442aa752b64e27aaacac36cc62294ae5dac1)
(br 165
(k 9 14 0xe94442dd5e284c560be4769e228325354e98a9152f4ed84931262d586831582f9958c13545ac549d2f49296a7498a5ccb4629724e9163e55f0d9c9d4748f1455aa09b7cc9509146d15e82bc8b5b857946a122583150e97fcb44c5d20755c94f50b06ab09768b91364ab1c6a9724953644af61a91129869da2f45e916314bd3b55f152964a2530d1a2ed7487ccd5251422f5a3151424d572ed6085398a50913152944595f0d6ac3c4e8cf2745ab05f226a50dda86be61e29447e1a2964af97887f28ce9354316724894a8b1599c9394894a859fec18a8283397fc543fe2a52bc485ab667c448ba223c46397a918ac365a21a3b23c4b53544a1a4445ab06aa970e95e9354b5470a3cd56b556099ea324e94a1a9aa4b0f84ab490a5a182b50638fe45a965ac58883065ab51a260885ab4d13a65a9289aa2662bd848bd07f5295ec57c822d42c108b06545b0542d50af4a912bd074a2d8e5e8a13a582ad0fe638ad4587f2168b528a13054157b162af3)
(k 9 13 0x17a9694c3153268c7496a12ad0f9929a284bcc1a25c98b11354ea344b9488488cf88cb448a744ebe47ca2233e4b095690945462be5e7271aa22ad124a74a6d5a25a50e12ad14ed523a9690998ba42be2a4d6121fda2f35e9393cc96a62e93557229c4d55ad12e4af62811247c265abd1357cb14d515a79c5421686929d2ed60c3c294b5688a12d4d5122ed60888c35153e48abcd8a11d6295a14aada394c42456c568ef314a436122965a29452b14749e6950a0a9616ad8ad5d8e15a912943a56ad10f930715a79152968e3cca149b1c4b8d529ef38a9f23a4d53cd0e3e492bc54ac51f2928e9969aa3a5da2b54f4ae2ac187a2c92a724764215ac12be2a19e52d3cf31f6ad0a556b465a2b448479cb539609f21aaa12548eb462aaf1a25793a84856b1cd11a2bd15a6ab062a15ac72f4ada16c196a440a0c2e4abd4a825a6b63c748ea2a836892d56a944750d90894bb6122b438d6c14d5b0b96ae6ae2f468a94608c15792a212bd3b50d30572750ed496127c8b986a443456a6a9093e57af31f2679111a248c54a533e5a3e4cf4e89296af9608a1a4b491823f99e8384ab64ea3))))
(br 121
(br 142
(k 8 13 0x1a25ca132713b0322214ad184c6c27eb5688a52b4d15e90943c80a7e98c0d722bcf9629e413295a958e25c1cc4fe1653a2c975b8a4a865d63a95a235573210c75683e57a9113f85a061ac738d84ec948fbe64ea5688fd424b516a2dd4ad15ca8c4d840af4c5578b92f4c59880ff1b4d95ebd315120d187885cfe12bd0b987b552e25656b1ca7a564062ec58a8af099424d185cfc1a3116297b1b29e3544bb467e1ce864452112ed19ec3d4ae9)
(k 9 15 0x216e95ea6c4954a3e442e4b155ea5438911456163e4a5a569ec562e27b15282fd12af90959ec4636c5074c3d0312a5892574c6d7a1aa7e8fd509a2c106b7e84b533150d6fd4a9a2c7043c561642c889fc27ad1889ce360e6950e73d1fa7ca22873a61e035d2e5b113f443c558e0c18a9d3351fa9ec4606c523228c958a88dcde6a46c9e9d30f8b91526ae985af54b3122a11f153e57a3554224af9405111177c8872562a25a9588d642045e9ab418a8306d640c5df33d6287ca2aad1a24555ac122e3e64a5646180a3245cacbed5a24af968af5221aca12b47e95ac1083519174aaf425a8f5a84ec94f95eb441e4fe444d64544458e57a54888ad8aa1eb2204af304fd0a59fe2ef99eb154b271278085a95e0e6a72d67b116293127e57a061cc8fad49ec5e4f016a9030733cc3c4d4e71b1468ca22515294d636fb0af4b9354f54a14b4b8e6439474560c5dfab90f921ca56383693aa53e41cd2724e9768cb56a07f528749422ccfd2743ab44a83eca13a67ea7a1d5ac78a844ab41aeb295043a957214b4b5088756b05fa5051949d3115a2566315093a8da228d5a14b35a631724e87d1ca394b0b4acb48dab2282b90a38ba4f01039a5e2e8da4ed11a22561f31a58a1a630f9ecd49fa6243cacc9e8e52e17250739b81ce96972be2e504d13044d8e6758d857c5c39c3e5a2248087f1cda2a592ba57b09))
(br 129
(br 92
(k 8 15 0x1212227e8bd3f4ed74cc488a42cf24e8c8ed94a3a405114646ac849ea431d528ed4445e9dae923a5e9f676bf6624351d11d5a9db111dafd12b889f6445dad5679e4538ee3550e1da7dbf43b62286a3aad1f6d53a4fe4750d2528ebb4629f66888776c447d9dafd129475dad50ed94ba4f61db0d09125ddae95b876ca519052965a31d51cfc3467a7e8fb86886a2421eaa6d768a38e84456ac51f668af45a9a31d1fa8ebb662222ad2629ea431d528ad21a7ebecd11113561a2773d8ead4989294c52a9ebb59f1b0ad8d9d246ce98692719e36c6dda46cb744452a8d218ec2480a22539119e9014f5aa26aa53edfa4c49ea4f0924e10e6d98c445190e4ad0f2b66a3a4a33a895a450f6aca5dac1)
(k 9 14 0x88a55da2750d285aa434ed494d15e8d16089733c47ab56231cad17a63b463a9117a1a2b531cf223a2231d5bad47e88da65dac70ed7e93f7496e2c4e909192d642c4daed2de36bd98a6c8a921455da2b51d5a91534412b1b98bb58e23a346322de1a74cfc29dfa465d23b637310a39f9fa4c637155e88dc5495a3a27d1d8dcc49aa3a264d19489d27e958892926311749a58a3a44d5294dd5b150c52b49153bf4908d12b4aa237439892945522ed60bfc4451d5a89d3b44de2aad638b52b59e26a94a4aad13545443d554246ca3c85d22364a6868756bb5822b42253e8e95b1b0a1ab66a2b62a2b67ac1023ca3a5cd55980a3b2513d4493556820e621cd83358c8893053f92ba57b0927a4c5fa3f509938a0cac29e92ad1da56c26364ad2727a25463a24c57e8e925695106d176cc62246c7d94ee91f6d50bd31df6fd8c8e915b1b1d28dcdd2b12bac8892547690f9eb44c5888a1254c518a897e83a8e6ed116539a2c11114d51668b15d23452b8dcc62a53d1917a5654176b44518a1ba4b728ce6832329391184ab4505119e92a74caca19414450e2f6160d14f50ec118a9d93c3c9a97a274c14fe763049d4f64e1fd0b17a85d6452d7b3584c064a43d0126c959825b946d118315354458e94454e688d5306ba4e874cd5119eb14286c1508c198898adcc17484a9a2c72625085974adc14e7350b065687bb6422dc8d9019295abd3448da22c511b24b2768a8c236c74481cd8eb7508a3286b76885391688adc88a3699132d562c863aa5))
(br 141
(br 81
(k 8 11 0xff16a8697a305dab903fdf2bd4a8bd2bda2434bd182ed5ca7c6087b22c8caf52a3f4d51092bd82ed508d52f444982ed5c89288f7caf449df2ed68a4431d4221a8916ea55c87caf457a122bdf2b511e2c89eaab271374f51f158485985a95a31d05ea1c19f35b198467a1423c7fb186397b4943c561218ea522278ae63a3f4a09152b258d6e6b0905323d2252be452bc44788f529731d938871dc529f2bd109a4b05fead)
(br 73
(k 7 10 0x2e474abcf90e96286d76bfc7f8ff9587fb1cc521a76ae5d2751523998e4d8b55ca130f1725884262a44b1c3f59eb974a44678b5688b5294d55c8ff628892844c56a52b446aae49894a214997cb164226c4da2411a3abb59e1fd4ab90af44a2a2a47fb454ac574c7421d163fcb919ee92c4fead)
(k 9 17 0x2446090a6883050f354454e1836f76ae44a87691d90a248795a95528ad3a47fa552221a91314425274890aad43b1c0a5629ec8f2b8912545e98a89132314bd3f4ed448ed48b048ea94d6af27a17a5a9294d51d629fdd2254a7182749627f1a22c4849fee956b1d222b53d1fa769aab12127f8ff436724750a78ba46098a6ac85721427b0bd3b6127eb055e2154b4544a963270e963a6c58ae4345450d1aac262a3a474c258208f68ac4868d147a55f2afa998c52a1a2d4a5688ed474c1508d55c8a56291d1a2ed3550d21a8eb14455a21da5eb44b9988ed355424ad8a314b986d2c2961e434c58e860a9cd11aab94fcf4f21aa52ae45a8d5a09f6c50ed3f5723b54229c7ed058ac1438bd1f25e99e8518a991725299ed54a8b93144266a76af462c54475724c4769fb2b212539a31d5e8a0cac68c758aa511d7e9174254a3edaa1231d76b3c1fec5212fd9a848bf54a5e9dac174852ae452b143f5725098ac121a26d3e2961e3f4f91fb31959e4354da8a8bd315f25299e951f24545cb3c3150ec14f8d1304bd1aab917260a1c33daa9548d642131533c84b053e87cf48a90f528d53b59e494ed3ec4f922fd17a769230960ba6a62d422453cad3d6aae421c4fcf4e95c874a254e1dca714e7b4aaf429d72475fec51093f51d3a4955e8425fa76a7b0f27a29dd31d5c9113f50f1d31d6284748d90adc9917a768c58eba5a2a50d110a955e88ea94ff62be43551d1116ac343eca748bf4868917e91d74bb572cf1725098a2e4a148876a847eae4c51a27c92b76852a84c522e76ae5fa79a59091a2ed908fd4267a3b4fb3fc5e9db090bd2bcc54f93529522fd74b068673)))
(br 125
(k 8 12 0x121a194c8b08a98afd11918b1196a428aba496a2a3b51590b06c6af1262bc162c1419fec6354c11ec86a1218b0d17a60c267a90d0ce72715310d3b6226a867a6247ce6957e90974d8ca63d874cb52708376c840af88bf5094a9d22950d3b64273a1b1c42e5a90a2a424849099b8849de8f0b163849ff1f638c722ad10836890b5692222ad12f50f0915a3a57a60bfc5e876b054268abc2b4923fcfe1ec3b0ad1d616534385ace55eb99f86a9fa568af284d135b1c294af929a256af46aae4769a25c88356b064ea3)
(k 9 15 0x3049123a475dab91723a4ad528e95e890ae5aa2e61a0ad445727fad65a2e45e87962972e98e8569d2bd84a5c11d344ef6352a122b4b1255fe344ed3fc56c250ec705ec94c1848c72131121ed5304a643d6e2bc84a4a8ac3dd21db2b0956397221c96a558a609aa7494c4465a143151a250bb450b548aa5a8eb164224298bb426e631d26295c55d2b7b1896ae50918a31496a42d1528469db2160abc4a91d11d90b143fe1a4065a954c9217692d09952c7429642ed6889584b1c969724b525848d5494748e93cc7488cb43a57b0998c3e867318a6084891552ba56e1d20bd39d0e62a51a2628bd315d31d098a4ae95e98309878d507b9fba4889aa11d68cfd1574b146a94a2358a1a276a12a5455d2b71aa345213a58a5e8d124ae976b055e830c54b96e18ae935452a2a8f1a25c91562889455d2b7578b91213a66250ce98eb161e254c510d3b51da1a6429b5457936b763a4c494ed2f52a4548aa0da22548a9946a8d56097b19578d12f4c70bd5692d454444e93b8831dd6f3f0446872d39b1da2a51422f4b54541e3433591e45506a568abe3a21a8a9daad2f44555ac17f846c551d11f28582ed23a92880c952abd0a54465a101a5c957a18e3096339a963a474bd8ab4448925528cf42850d1196a3a534b89bba5258aab6120e984af4849aa2023a95b115acb46a96b0d14a5a8e9848b5295a31d2622d49524488a628c9d51d96bb572a3))))))
(br 81
(br 103
(br 137
(k 8 13 0x12712a5689d688ed1da8117a40dda9d355827b0a19c8e9224d120e9c9ac689827b4891119af9454668d15a97b09798ed125438eb111253e915183252d51ef913a2c492af51f090c14399a4e9aa7b56d2c424509a3391154b52a45509509a2f3212ada58e91822f5d33926a8488f31cd58aab51d99c2c84892a732d4257a1a32d4255a21b2d22297c258e9b16214e50bb5823e57a354494a129d62cd07c86fa9c953668af41073ea84d17cad67219b5b57c5aa7a449a34b7985393668af43e5113e9422be7d68ad63a15958c348cbb4768a12c476a6ccd8686724c2c5435984cd4928a1849db291a31d125a18cd456924351d2a7259c884ac45aa72c11629b14e769a29116acd9abe45a91d7cc455b1b)
(k 9 16 0xed4455a24a86ab57b091195e95acd19a1da5ad544957b012224464a49652ad84d2c66880a1b093351d5a9828b0bd35892d2cd149c63a2d4a14b5b8e8b10c73dab429c8f459454dcd6b507d3d897a4ed135af6122b408f5aa2e2b0317a5ac1c253152d54256c259a13f48e2acd1fa8a92966c248a91d07d6ac567e115b1cbe12bd4dbcc1fac126eb1af52a27cf368886ac424afd0def9489e6bd4d895344929a2f30fda4ab43b6062c4952b5fa125a4ab45eb45f291938285dac12f49a9624d57a22ab526abd68a7c305fa3456a29cd126d7af313d2969eca41948f48cd44d50a4dd3d4bd358ad8c960b12f6b24888acd54b499390d45486bb4f90bb290a10ca50d65821e50d58cd44d6ab114389ac3536ad848d126c508d1528929ed224e536ad14e4955a123254d832a4af968af45254249da227a236aad1398491e28aa228b4954ab58e9333b441ce23cd027889ebc54e4649f3cd2a1e725037cc51948bb5094daf483a322324664a9124a84bcd361498abcd42b108f234e224d1226b0d41cf93cd2a212f347542b5122435420de8514993a3c7e9f24d64a3f491a6b0d3e54e4a53584a1c92a129b58ab59b1b0d15884fd4f79a54d1355824556a2372512a454f168cd57a1aa86ac44c9a21e71b92af5363442232d68ad423c889662a295114a48da66a5cd64aad11b6895a3ce5a26d299290123692b4445d574dd4b47ab4479064050e39936e99aaf61226c52936ad15a68878a6e8b22292a244dd4325a3d4ab513624468a6e6a2b44191ed124a8da5a9b52af63a1d241c6598a3225b4553d6378af498a1a78ad43551d5a8f324a2062a6aa0d62a1099495095e931273191e69cc949cc35629b14a285aa1648dc350958ab59b0b))
(br 99
(br 133
(k 9 14 0x1112bcc1212928eebd0ea495195ea444c9aa3fd09213255ec04449478c9aa24b094657a4951566bcc4543eb04ff232af475aa23b1921c990898abcd9aa110979a1a212750eb1d1128ebcd9a2028ccccfb2c3095e89113947512b09d5dab922233498bb56e23b11529253b476abc76aa5aa4050e27292b348690d286728eb5652354669527b16e890674963a80a95324747db544050d4c90d4c5db3913123a80a94ca22a47647411328ecc484c04a3255ea6c1364fde6a58e84ca445295e4c5394dc75da454948ed495154ca442249b285331d11d9fbcd9ad107fc35156a9da42515a092d88888a829b14e3a1da25c671ee229b22ab123a4362ad5b88af1f61f699c56267f8d18ea128d0c111715899feb19484792caf22b137987fa129aa23153b486a4a4352e6083eca3394347f9662ab108cbfccd9f89ca227f9648b8ab54768d1222a09662a56541444d1968d12cf493ce4a11e5d2266aa54387d0c13c84b3e8c13aa3c2aa92c54c10fa3ca96ea6712e404f1529dc0f2534252e4954a0bb093b5828709b3aa4a1f5258e847849ed7aad)
(br 125
(k 9 15 0x26a870cd8da262b6522b4b92266a630b926acd8da26f319a508872bd5a3f47ea9496a367eaf5732311a1227720d623f4398def35280ce519185131a6d7a11548d7a9b4cd1c24eacc04f952889a12750f35c9195688cbce024647b1732374cd44a90956c957a2f4569254d5e70912d56be59a19b19405aa10626b393a5254892756c65da3b479a54304fa15f391326a962f366a842c59a52b4448c37a966e19ab12f4e226a91ba49fabeaac6d250a0c26ce9f9294d69ef315f3943ab62b3310d3188aa234f434f61a27b418d509d3044e9831331ac672115496824ce6abd808d51aa66ac44652a5c8b99aaf488a95e66b202568265123b1329b1dc5c89952896a6cb94057a608991fabdb19ce4615a5b27e4fe2a83202968cd8aa222b64a3b4cd27672515fb23438bd19a5c89b5e8ff5694489172c117224abd808671dc328ce8756a94662e41fb234d8975caf42367221e4644525163397c92e44ab4c6354f906a9fb314d9d43fdaa68b044daf44057ab92123e64e0838a9d4f97fab4f71f)
(k 9 16 0x7cab46aa3a3e50d1f28e9f5093a835583393449ca3b5b948952e57a6b04762aa16a895868243292654268c5489294f9669154cc8d2943e6668756a2c1e27d23a996a8bd3548b2662a15a455168d2462dca39d4878ab544564abd11d51e4644a661a515210a3af64b151a22659a4e90d4949d5ece5f24349728ecd1352f4a556c56129b03aae4bd35817b156086a97a76b06722f6026ba5891912b72f4a51095e9ad37032262320f933666ad8a91d3351584d6cf6444fd08599c750911d91c5491a6684b341f2cd4552713459154742862b090d12e4cda5c0c30511a5c9c426b6a5c4cd6f30cd3545ca62ed0cd50c55fe1a2ed2f4455a2cd7c81ff156aa1aa110d76ae43350d4c8bd9290d47d3176a6cea19a68c5492bb48aa4c17a9b2862a3a5310d71976bfc76a2b090514957a508cd68be47ca120eab917a9b2bdda4cc35220aaab6753d8889d54ab90ea4c899ac8a1a4c336127fccebe0eab915ea1ada2498a6e868fd42450c36b69b13a1424491b0916e4cbe59a455032654ad18e89519a7eae44a51d505faa114a7c852c9466c24d62862a5044c59b09ad909999947e97a92a6617b1584c6466a262af138a84c5fa9919b09ad80ed9b0999866ae4a5ab71335a2426b093e59ad1799274744551d68c4c6691976bf4a288d8ec348e850d666a2c54126c714dc235125093586a1c3a8de1d4aca6aa1438be2a26b5511e43c54aaa959b091da525558a91d0c63d915162cda4bfc476af137c82ea34891ec28512871f252b3613330a53e4608b11d5f21d54a8f2585e9093b51b150913356226d1af9319411f32519a8ac248a982505557cbb50e49d091f2ff3dc7d5b1b)))
(br 91
(br 121
(k 7 10 0x4545cbf44d839c2e6e26d7242c399ae360971ce5b090fa4d89b9b95b294f98dc756ad123642c84c6da242c8aa128125a92a7496a3a42e13371413ea3268957196631b4d89721299a942963a475199188598bf572bd0c635a3e28a81994515f2145131b9888ad15039285e92552d1481ca5d22671d2368ebf4a088594a3b095c90324b0b226253458dbe48d885cdd338e88594c25a2cd)
(br 133
(k 8 14 0x3b43c49d458ed4748a2cc650d13f8ea82e9092c8eaa4fe022c66223b394b486903151d33f1624551d5acc6e2d51254850122a869daff07d434ed4dcc4434ed7fa26434ed98dc44c53fa79374fd371d6aa840df1d669336a8a4931869dc99a5aa976ae421a9121ab11d28110d554ea4263ab924a2363a2462ad16684c64a5922a8b091379133e86f1f63aa1266b96aca41032512949502e923b0d6692d474ed125475da1068ea95e207d1ae8294a0420cd6738ab35a2990ed9c8ed476366a89cbb4336726a9f632244408cb410a26a8cb319293f27e92a5a4fe6347102788b51f4ed26663394744c92d929da9186884cc5294951d4e5d20cb2d49492ba6024b442c748692d809f4968a58ec241ec83907989d522ed5c8f1424ed0ed98a123290940c944253120506272814a51b3ec548a84e51b3ec54f61948352c75a2bd)
(k 9 14 0x11d0b93a8d129d7a0bd78b4453c36b67b1aa434f9669a28b22a53866a2b0da391522294cb6b69b076a3a6a98c47454bb572754a44a4f168972bd3d894b34d525278b4517331e288a2a4a61a1da86ae486931848bd434d58aa6e8e24b0919a5ec54d505ea5e3f2d1a2282cd3b5293554e8b0d58a8d592a1a19b151fe1d572ed4344b61ad5b88b90ee355369d9483b61ab93457a7b48d2c172750a789af4899fe53d2cf612713252a74586a9e49d2628ac2413a9fa444cc759a2748ea033f5ea9d3703050d05fa504d12862a17b1917ad1a2876ae48ab465a1f2cd354bd076932fd0caf9669454557a2f5aa9b988d5266bd182ed077769aaa11da5e90722af966b440fa68b05da435aa2530721a68c54869a2f966a9c48d31435aa246fd41c68be47cc359a4344321b1f5ea6eaa2bc455f2cd4243a94a262ed6a9415eae53e09b2bda2b51722e5a2ed1722629b224b92848cd7dfe86b5444d192270d21a7c96a929db314d87cabd1368883bb50d5caf44548aaf4ed4a60e8688914f0d129a291f8ab45f2cd9c889099868b526512cd21a1ec4b3eaf4524652d5128681d49944cc46a8ea4cc359a0b516af93ecc4b78f9adc357a9b1094a50a1bcea4a475294a09da434f2896a933504a0c257ab913f1dc9b3d84dd7ca0a927544a8413132a459a224b8be56a2344891acd9485562acd2953241c26d1a22a6b3ebe5095eb463b1b)))
(br 102
(k 9 14 0x204ffb5c542b697231392b62a15a8b0eda5a6e0e1366895b397c98c45a4c17275a389b4ce3a1a25c943291a24da644c94e5c9a2bd9c878a2a86b555a7b0f64d4ed44a2a8686b1d60e2aad17c915294455f27d112b90b6224d6954f846a9c1654e890653da0e44ae43a51a4c86b40a6c3d89b22453c1d1a4ca84a2881266aa515552c88f555f22f42256a9306547a9612d18e87507149be429d0d3db54144d149a955b1b0f61a2e9529f2232bd3f6465041d5273526a7b075204d1a08759a8938bc54589332321a45da2f99c8d10c268a955afb0898e8894f95a1ec992e4d11328920e4497246525455a29f29e506b64c8895c9431d35845562529dad10d5569d46a92a6895b2914a24b231e30745474a4aa568af50614274a348ea044550d588ed4550d6a9d499139494204fad58a86b1fc678391d25b471da68ce4f6bd4dc2c27e8192894c952a3555a0f685c6c20617293554226d2714199a46fb1f717044a04a1a48ad254a1226831b7e84a90750ca42562a4d53dad8ad2544aa867f1b11d44a0eb98484d85b7da54ad7c91b42c2b71b9a91b8ea2490a9446d294693252865143354744dca5026ac548e88194c1dd2f3)
(k 9 15 0x10120e46e2a41c3ec553f1107d8aac4516222b45692d3ea7e362b626f923696a02a51f2858f93c447c2c44e2a839177cc6d261258d92585c5d4b1d09f88883ad63a45c3dbed0776880bcd0b09b4089b3dc8daab92163ed0b236f34a83ed0647cb4809f5a21f43454a46c88bee7a1e69546c543cc469029f10b3ee12994a9a2445732d5a82168f46d4b251f61f622e529511b42d1f351f647be51a282fb10e3fc6c7dbfc8f52c555a1e61e656d162a053569fc4f9326b93c6c234a53988b9e6a58a82b54b414a64efb7e8454752b4c68b0ff569ec102e92e4d14893e1f21fe6a630fea51f28728674a7d5b1b139358ad3445c9a281918ad198ad3d8b94fbec5097227d5a68c2dda445154648c9fb1b23649e3249e02f31da2e69e0f3a2a2a7d8cc2daac10ad8a9f230468c552323aa598cd641cf9038ab4319d697154d896bb5150eaf11724968f0924e7884dc962b0d08a9f4d178a1af93d88f14e5c9ec3f5151aa7d91a6de629c84b44424fd56b048a8ad344fe35a944a876c1d7226c8f569173b61a7524e8a915538fd436aa153a2c1e727992341ca53463b250769f5365552a14e8f0fe4553953d555a23a8f2968aa3b556889114ead13653c8ced86be6360f6ad2e422b3579883918ad2e4f7330839191524b2380846da25cc8d3e09d406469b3d9ac3d9234a480c9582267257c8f310e3dab5018aa9df64e41e5e2ad1239aa5b012324cd2d4e626464f1a286895ac184883c04f10f652b463a1367b2124b602c11e2a5be9246092341d72424f123d5a0b53b6728dc8c5a9db07232569393ecb53b61b154d9d451489ce426c6b76d2e0e1a280ccc8ec6c4052a5688f68c254a51480a8f096089b08fa3c2455d36688812b5aa51d1f138ac9616bd)))))
(br 77
(br 99
(br 137
(k 9 16 0x752128d5c8fb54897a36a94c91111b1d252f924ac91d56f0d16e23c9dadc3ca663aa508d324a54951e19e8121257a35d248cf928ea0a73150498a3154363674aa53222a3a448c35153a8e94551b2924a748d1468eb1d21286b243467294be422d129287568a948ea2a3e9156891592891c9515748c94747786a656ecd024637153e91542c64c35164552d46c4b51d7491b86a65524341d54228f0d4cc555ed524a7da1a4241fd1257c951e11557c9464c6d3225a86a6509081cc4da429030a315335223e50930c956e25b3125a9110d57c54f16a96150496cc496bc487c25d2bd10e21221e2b2f495427d8872f4cf10f1574888cb446c4bcb62223f254b5e2a52228da12cf26a92be43466a4bc46cd4e22832585892d05352832f43c54621171d4b4cf26a3c64af907ca64bd3887523452e5a45a661628453df668cd4509a2ff43c567221e21e2b4f0b3ab7398ea4a42e2a444e996adc5062b2f9186492f46a2cfb424879254452f96c8c4247da13294687521daa3c57a4bd39253474cc543c5159288fa8e8f2de724565e4d52f11b3b8dbe44be121595563f3b8db3e1aad)
(k 9 15 0xed4954a295aa7904cbb6222bdaa950ed57876cc468c542f4998a94b255b925262ed6ab3426454b552a4950d46cb71dad5266422628687d34652b7354929420da44ade6286a659a932222f4ed8d95a26242bb476c45251322b5da92b54f226311494868bd21aa998c6d2a1a2b7262869dad513251d4b3d88121a992f56f2521b1b66c8c44480bf5724e55a0f966ab6362226a9fa9503391f154257a0cf156a857c55097eb342f63ee91da6a833a544c63ecd7e91f74d8ce61d247d9aa908fc26c6ad11522a225aaa9438cd212e95e99c7b418ed0d55654f66c5490a5a3c95e7b12a3b6427488a9639bb3d9b1b91bec5ba120e9769fa86a3a3a474a36990e94cb559aa91fa7692f86a3a07d3ecf6c92659aad21a7e9a212b112729aa92e9768fb1dae95eae47ea1a6aa4a748993452566ade462369908da5532fd0e93f464c6d32cd19a28efd424d14686d12b1113b334cefd236e90ea9376ae44c9253a5da2128d324424e644bb486891d5565434ea42e4a9966adc7496e07d9db637eb34e9338e984874d94ed1da66c2e36bd988cd1326a8e9768ed0a299282d566aa466ab466a82808b798af4235222457a2f4ff474265223463acd5491d3355b1b13751d9a51d7a3a43fcbd5b098a8ed3f480af476898c8dfa4264a4065e0fead8da1c7e8485f63f66265234ce2b6122f4ad32636951da7e84cc7422662ed4956e49421d3c3f88723569e4689154c885266366a8225da255333128f197e93b2648da62bd929192de8ad04f13450956b354b03))
(br 87
(br 121
(k 8 14 0x2c4e9242b516a6a88d8e6b512efd354f23f4d558b248a8f911b7c9cc9aa46971593e637154a91911b95a471511b8ac956244d0943c9a9259fc6dd2bd09e9f525949231357dcfe3642c8dd6c4a68f07172285259487d9424f5255a9b4898dcfe12204b135424a9ed0636949aa7d23c9fa36fb085a665244d5b8d9256aa862a09d3893240a54a0ab5f211b84d6c4a61e85cfc51e4307050c6e6a949324d52940892a9f0b6ac55d2cd)
(k 9 16 0xe925ad516a5c992484b5265253b59b070b5688b7354a390d3456e4e53776a659a1253450d5b9aacd5ec543a476ac5aa2c5924fd0711b2916e6a90d3b60e7566892a0e6ab34345099fba57a8310d46c8ab559a3443ea1a74b3652344c91a2929d286b353293056c3521649154356216a5cc8488ac5aa0c93eb5652434ed3545a9ab1d4c9071aab15e84cd848d9db552366ac642827d5e87d284ed4cc942d60e2d5aa25b0746d3292c359b230b15a9da494868ff76c6cfd64858bf44aa471b27e8dba57a0e985cfcf90ad9b93595c544346497b197ec8c325fa9a8a0a4e2a132937c8bd2b4a0ab29991c6d9afb03a96a6ace63a848e9444505d288a265a064a22b54bcb509b48ed096bc5aa4b5dac91026492d76b347492d494c98492d78af60e2d485a2c42d5a5ab448ea5285b3423e4a5b95a232929f50d6aaf62a1a32923af11922d56f0d08aaf45691e3e942cd949722d51578c1c8aa52868cd325e32512d47529ad91d25a94bb60e475298aba61e16a76adc1db07252e92827c9da94adc86a4a94a661e43476c1cea3e47ca529956b34788f15b83ac860e284912b42855acd8ab5492925748f9272929d30f2c868c5496c1c5bc944362ad53a90711e54cfb28c948ab55222aa7da1a7b24a7d20e953a55abd1f22247b3e61a3b456cb60e25a5ac36224450d25b076a887c34f11da5ec1c769e25ebe64ac9a58669da4d539869d466a644d61abd16a4a51d3b59a18c7f1d26b5e92d49492c24968b59e8cd92bb59307092bb50d649254357a2b49ac359af91428682b4eab5689570b72829356a3b5f6687f8c6715ec563713))
(br 103
(k 8 13 0x749ab0b0990a6d566c8c66a2a143156abcc9791125ebd39884ab47b1d2335aa5e9015c9231aa88d8d5a539f8cd44417a539fa12e90539fb56164444251ee9898d51156a8335ab155e972fb34444c25e6971fa6a899668469fa84c543264a50b35e61e4950953a5e61533155484ba50d89af47e92d554fd435aa21a8ea4e12475a276ae42f4d52b46ace50d89854bf42f6622f6131579ac4fe4f49ebcc3cc42b26629511d3a9574f90979ba44f931848b7b25f64549dabf25425e6cd19a68876a446a8e9769d446522cd7d8bd3547da12fd0aacd612cd79ae4e71b)
(br 129
(k 9 17 0x1da6a99c5a8ed28f0d64a2c24e4a1458ec0483913253e892bb662424ed11d4ed2316d3b252468387514e5d4873b26662b58691516791c740eb15888733fc8f8ead42b48f1ce2aed6884753b5a9db471da4545b5aa4c4356a76a4b0b6a9e47e9da2d50725e1a07d5a95b151398abb5a2445150fb412d49dc9431a76ed05744d170d6aac42d4ad8a842d1e294e731242ff7690b24ab51e280a757a4944ebb490a269dad444c589194850152cecae4ee168b6aba41325e9aa6d3e8b52532586894941495aa79275d223684a14869414a4eda2a4a7916f21b0942848a64bd929b492a36b59884685ec6cfab50ca47929868e9408ed2d5aa798a876c851d262a09a3151da6891522b31324a510792a2a52a654e4552649494a4ae9434769e692cc616792de478a09a24654934523153e8d5474c98694b54d6304ca44c9538f323a769d43aa6491325275713e0fc572aa37489936f98c6c858fa494bd2954e76a742528ea4a814860e17a4ca7c752aea3bcc86a4ac99895751d2f4de2b093995915d86b5421ad54552248d157991943486a25920fb31464d11926ac368e46c45519496829490d8ecfc9f892a46633b24a989258aa1a505d323b795c649da8e858992639484c51943498c94a2c90fa86ac474a3439a9676a723292919494fa4ec8ccfdd2253154fe1a4fc993cc325329d8c9a5c94e998c2d161a2a5119918913454727e9bc2e2a7d09968a125845ec24d10fa998a8890e255d45429331b768448fb41236ed7e93f4ec224bd64d4e4b311e24967e172ed1e2992f4a5989291dad58a8a2b452591ba4cecd)
(k 9 13 0x4751978b347499ad510d2c5aa252d57490d21a5552950632a2ba59b2311d3f4d685a2a74895d150928a359d3071318a94574c2d9af31da5a886ac45aa52e912991d2daa20c4190d3a4e6750813e91684ca59a43484cfce95e8e91930d3b42b517151930903aca4ed668e95e9093b488ad5932d899292129d2e4848a096ae942616cd79a5c929153b562474ed12e76a4abd749313b494c5494c941ccea2654a769298a8bd13b2992ba59a4a4b91fa8aac45eba484a4a5c885a76732765b1a35b94b35e6324ed192cd0f966a74b916a92bc42752d218a0ba466a5a4ece63e9710d64a2e270f10d4591535468bb464c34e6474d54346a9da9daae7324e42495154344ca4d621a2b53f498a2a9fc24296127ea2a790d15ac84b1798d528ab54e46a87cc951d5abc42b47ca3ab568c545296a4c498c54f122b0d6a8ed43476be5928b8990d068cc4ce931191da9dcc6c64949ca8aa0c650d0ed83cc6a673129475090faf923b0daf853c365e1aa64a3b0dab909272a2be4cf1312508b568bd44d05fa4c49fc561256d452b42d5558ea8ad17cbcd9b1b)))))
(br 121
(br 87
(br 69
(k 9 14 0x11b264ad040a373d2854a4a45151a234a59ec6d2a26a4f6228d294899d32956c5421d5a5091b236734abf4294f93e8888c3255685289756cf450ac5fac904b234a18a849a2a957e8992951d296a788d4a87142ca7a1e2674c555ac70fa5688c983135088ca54a17e88ea849d95a50a1c465212334560a560215b1574b5448d254b60215a83a362a21ef90f9a2c567a404fd0a5329014443ec569e2a41954a46c555a45488cb60e454f94467b454390114afd1aa3e5014451a42d4b454a84d5298aa234516e4091a548a2c05115290b065a294580a232b8a88d282d55160f1d748c10a9ab90742e9630637110892b636f91f214f4ae3a9ea4d023054a4e48d98f353e4ae8712842ba16c1a7ca51a0f24e54f46a444e54946b049ca8452e0f416ac5626c51f21f64c9ab153e6821f3411ab214a8194f6478e24a6c281504474a540bf48a88f112456c25d0f2fd4088d38be58a27f0914b4fcaccad8e52e5241dab15094c55326aa554214f2947f24e6b1518e4fca58dc242968a14315948652b5ab0b23a475216a8409423091b3394c1dd2cd)
(br 61
(k 9 14 0x80a23252827ca02888fbaca1cae889be64e18f0111e4ebe6961f6ad26687a3656cf5fa10e28643016ab24285fa46cc75687ea85aac124a23c63a36fb569091026aa371510b4889a94b158d9416aab626bd0877e9135e8fd6aae449dfa496023e42448da2d2e2a20ef9404508a5297277cc5492a9e93c450e1034b49cad94e7dc6c9294124aad282898dbe43e45297b25408539f68d948a5a85aa3ed418dc5626c5115568a560880ab487a0e80850a827d29e3ab96a8a7404a29ab2d20229613351129a8a74090152c75255e899a0e49d3380c748588d2966611b354a5f71524ea093f7d8a73ec93111118a91549c7952c958ae91f6848fb3f58a3ed09748b91f23e5f6c522a7c8f9849c6c243d0922a7488dbe4d53a4a2ad0818a91b7c87d858814fb1484ae682426421aa4cc75252528dbf44d47dd247dce5418d90753c99948a49f5410c3330e23fc95ab15252475294d6b623d293fc2542cd)
(k 9 14 0x56b24c72e43e5154467ac518a5aba47c8e93162acd0d57495a5c87cc4ce96291507162be59a3b0c744862c467e31c3eb344464a4a59ac58a856b341f68a94b15f25b18a3f426b5b849d2cd1134f622c54486499b0927b115284952ac72521333da095a74b344f68288b162a19aad0e2a0a220449465741668abd0626c57cc6c5683ea3ad55c91544c928399f63a2227d8aba58a2e4ad2821f55a5058b1514a252952b62ae966c2c49d135688bbf50144446e26f92261f22fd3e52234951942e8e27305f2ea068b1562850636fd26a11b44a568309062a068a0c525503350894a85156d063715040c558a5055af966bec5ac7c8d580986660e96ac3d4e15ac915ac71d2bd1d25092acd849013e48098412a60c65fa809f27d0cd1f231d82bd4a93f3e4c156c24b61cd1729c2c4953a68a3a63a41d9b330f94999a334a739852ba4b12845e98af920ecd998ec058a9e9363c544798af9938c52227d9f862be6665b958c502362b456297a2b494c9423652e96684ce0e9fba4335423a58b156a9843168a6a91d515d228aad27ec5888c529ecd19a5acb7450cd46b562a7d11324ae95e92515b2966c261619a62a4c6497a42d8b3f31c1fac930474af6322323e64abd27e529f2cd849292042946527a81a2b14a2af40e281a2b3457c96c78accdf683)))
(br 99
(k 9 14 0x68a22cf0c596a3a5c868c751566aa44e8e98e88eb3d7210b48cec2e9122462a87848c9244d166ab44ee5a84868a350e4451b15b096490119ad14ea94668cd4a9a24051920333424d15284254b1d13b84bf484b3572282999d27dc9d3b474ada869dc241c4fb5062a84b355a9717a589d22de3a4ac6b07ca2aad3e96c3ebee262c44ed2abd0e91eca2a4a7d24a879d8874cdf6ad8487e92b3ee2aa922a68ac47e9f214196bee2a19f3b26afb84ab484a56b766a0c22b136283e532c53459a4b462a447e896a3a9962889c75a2a51327e88dc554229ea0a648dbf48dbe58a4551d749a2cd548a11f4d5212fd11b7e91b07f92cad4f8a8a53e5a2cd5881a29097490c2450d1368c454b1d23a1d4a793b3584b348e91b84bf572931fa0e623cc62a2271526a98bf5426891110e4ad4f89c558a027626f9628f968b3435a2666842e2b131157cb358aa55b8234a7a854b152322866284bf44ae2a68b356214987ba5150f987a5a16246c2c4690b589f44d696a7a1e2b1324a475253e92e2270b11a44d4f589f497a7e4bc9acce9e878ac242bb0944e4a7e9138e88eccd0b4b88ca27252271d428a4a5a9ac4c97a1e2aa51fa26a1ee4b3f3e44752d68a9612264b116e7125e7da1c506270b8ab355a8b)
(k 9 14 0x848e7271822d86097a6b53c0c3ed0b2b43ed4afd355821199dbf4d5212cd5890b1099d9098593f7dd149d3557a970970977e9aaa76084ed22849aaad2120e7093366a9f064c6ce6a75e83f502d54743f5098da0735093a36511e4957ec443c91b5e9aaa71095e91d4d47dc448ca133b7e8fd26b096687ecccfb6aa5d727b2128990966824f014454a66cacfb14244ccd7c8a10e627b271ce3ad18491323ad12128ecf6231b5a83ec39c6e6b0910349e02d507db56328885f252cd8dbf49989f8f24e99b0395889a7ab513d5ab443a94266c26371d5ca4c46dfa29d1b1458ca364abf48081cc652a50b554a11e6ac5425632fd11b7ec24cd5892d2026886ac85431d23a102589933b0e2909633392a3640d154754209dc0d1b53c9423e0639c75a3091f212b41dab1550b356a8b25215a5ec243468aa522a8592984b36660e92db346289766c2e1e2942f617091099d90945616cd818568738dc251311d62ae423a8ac0e564744bc25158585051298bf4505324a54156c545058a68be636cd498449458ab1429d6a1f24bcb44bc75a20f9649f55b0911b4558a18b0f1827ca2b1b3ec4c9e8657e9132226b11e56c942071b516428994574c75a245511101456b24ddf2792224c4a2c050f8e9458aba51362a9499a062127ca2b291fa8ad148a847d063a20f3b94c0d5a14b1d41d0315a4c885d654b151322375952bf414f40cce2a50452d1636f96282b6530b40c5891b1558dc754b092128da26f968b3516b7)))
(br 125
(br 99
(k 8 12 0xb10993e9224cc792670943884ac442515a0a659aad0ff20699c246791542666cd569ec162ed7487e9a2b110e22a87ac91574ab61217b190b1304fa48ab626232869f2264bd8aaa484ac442519434425633567889ce5f2ad66a3c438c14551e3d8753f8ad1da5eb045eba666af0c590915246fd4a8a3c5626254c51da48d138a9faa51323f592cd578951921fa465aac9509a31b0ed232cd9991589a3d6212a74891a962aaf25a8a8ed45636ff0872c4e920e2b0911914a6a91f1513584a2a2b296a6b557cc6e6653c749fa466727b0af1b91b34334a3a9f153391e8dc4d5a8b)
(br 87
(k 9 15 0x10b0a5749926299a08aba54a58b041d62acd232c94783f44a96315a0a52c1314848ad769fac90ad326829ab363733115609fa3355a3244f521a2b144355a7eb34f618ac92424ab04648a53267aad0c18a8c17695aff1921a2a52655acd8dc8c3b4c5488a59ec8f46d5a4e51b64c4c4255a4350915a9f94b3d2c5fa21c869159e87ccce26ad0a54467afd09ac551a3f51124e1ce2b3552ba58a10ea521242592ad1924366a14ac98490d23d62fd26a26b19424484732066a849444650999a168752ba59a26693c2445458be5019990956c94849014a99a58bf42333324a8ca6b2724f095284093b3342494c2e7ee95e8ed1da7e8e6938730f6812268f8aa944567a456264652574af48587556941325114a5fa103331d33742cc95ec24454fd4a8ed3f499a4e9cc551eb160a0c8891122a7cab42c5118aba56a3b4fd0f91f359938a5236f989ab59227b1b44c99a4e444f98d9153e53313588a2a7cc6e26ad252a0a221931b115326c32919252c5c2b63711acbf445d294452e4952149c43a2f1b5291124e2b63735122468d156ca62ae96289abf443ba44d43a932f98d88cd05fa22f3574cac4084cc55a21d499a09f218a811023ab466a58ce40e31726636c926a7c88dc2515146824251512d4d636f968ab59a93)
(k 8 12 0x15a5e8d55299a3a4fd1da3f61250cfd52b0447ac6669711535453bb456c24354cea560919425131facd5e86693c9f23d63032061114ec0e2640c33c6d9a15a8aa13330908ad88a76262b59a19256cbe13030e62b4671fe2632443ab6120a7649cc5095a6766c6d6a12f3f4d58ca1333089bb652465fa465aa13b391da1a29d4265f4512943cfe2303111868912b5fa3f5116a93315a4d65e74d1456c4dda19c810ad9ab548cbb59b1b5ca4c1a31b8a8d580a22237153f446d153f662d5589232173340c91c6c8c9fa81ced8222a74a947eac44cd0392a22344c98dad61214e64c6c50b542768f232d553ac59a8b)))
(br 129
(br 69
(k 9 14 0x60a742b6524e9ab3318a1924f1dd5a93222608ed434c164a9c7699268853bb4c92b456b44fb091d21d2ed6885549dc3592a715576b44d20ed21ab564a9c97a2624daa8892345562ad0758e858c555a2c444e2aad76b44faff1153555a4554e1a2ed354769aaad132c53c8ad588769aaff748d11829d2b4d51e28ea224a4d58a8ad2261ac589a447f89bcf6763f4ed538ff24a8ccec8991940676ad6a8752033b216ad26e10711848889f68a0baad7fa271502ea23213a9331d0ff3a5124c49dba4e6ed6884ddfa8ea26992021e64a90921202798eced8aa512b9984493a528894cc744cca58a23a23c8394915768ed74aa44188f1d292a0e7642c3b9dae93aa94448ee0ef1d3a88f1dd224951542d0699688f124a4952386b242774986a2a2673b8cb5411f09689455553d78c743e9d23a50b528e9918653548f8ad048599236a1a1ff0b8a899a760e216ff91ca55a1fac913d90a56ed47414484a4359529252628cbf50d588569a3094363a24292a0c91769194950d4c5933b16f9da422453a1952564ca54ecd1294ec9ec6dda159489924fc6c80a32d55286488f8091540490bb4354b2356431d5091d68a948e9a224ac111d9dc1c64c6d4e2947347c2413ea741d0a285324d4ed4751e20e9f6ab356a3f4454fd8dcc43462a86c244651e4951b41c95a32d550b3562cf)
(k 9 14 0x4249d3ac4c3987698a1edaa7903b27a76263143eb54888758e97744e52ed5c93113d3c9633f7f862c751928a5ca53310ad6aa3a29cad344b194c559b2b0689ce12354ed5c92b2524ccf5212c5fe2525f3fc3a88917d3294cc44a657156684ca145093264a448e9da9d1da284c58a99e271b18a5c9d245531668ad3347fa122b59a7d15a4fc56c559ad19484758aff15a4c439c55a21cd12cd4cc2c5ca1218a2259a992e4869fa2659a344998daa47e99a76ac662236a112b668870ed95b3636a921219b2b8dac62a2148f1ff1b0ed346227ea3675236872654ac704ec4c4d61acd568fd226ed3542fa4e354ed89c45722b423af13554ab50d55a95acd0b58895a66888ad5aa0a16ac7422675aac45dab9958d1013d3b0d3b62666ab41d864a54d13984462666ab4b6b519a1ab0d08578c748693d8e95b115a8ad688cd2929ec761222294d5494a735f41caf91314298b36ab1d76ae636cf))
(k 9 14 0x18aff42439ae445c4c8e9da4761ee908b9f868c6ca9988a911d45ab62a4bb342c4e956913266b96a84b9f4d122d8a12eb912e4fd16ad22a9f9158db459b291a244d8a22c974fc45c545862ac50ed45636d166a643a55a41c4ba1c99ca57264874c548a9133a8755cbb423cad438e98bad5a241c889aa0713ecb50d16b1d83c84529154948b6a9214b52588a1c3a69e44d1623b1568ca44b5154351d839135684551b1d74c5d8a3b4c523a8ab44455a32924a475252ab1568a6452972d510e4c915a08a52361f4c594c55a21a32d4752922f0d78ab44748bcd529ad88ea8212a44bc66b175289926ac52524cd85212729a89994b462ae966abc18aaf2e642444d58987698a2731d455a2b73559a1da42c6c5c8a547c44549624054ad54390d2229291d2dcaf68b1422ad15bb342859a8995ed5948529422958b2125476a1ab10c58e8d58aa1b131522dc2256f156286750898bb492a371568b3532c7)))))))))
(br 104
(br 97
(br 118
(br 149
(br 91
(k 8 11 0x8f26c4e6068da1f070855888550be474846673654291b4854aff0a18a8b122aa96690d2a49b11b83945435377c931485fea14298c489451613a4c150c54fa10653aa4a1428734355518281a0f4546ca4529424551e22b4724d360e95091d60d155523a90a95fe23c931cc8b22a86a5e0e7523e359035388fd8c4594e46cff370a7399fe63c854a1fe8f89747ccc88c9c4d94e22d1f1bad87fa0c2e4fe435a6a79f8c75851b2432f08d8e67d50953291625494b118a94126653c3c54a2c24e7e3fcb999a5e0f05)
(k 9 17 0xa90a94997c07f82b3d523353952a6c416b2679f24d5597590533d2224c669ec5ea0a7f20a732ca9c428b929ca5978ff3e5034552a0717ca2a75a9c5ea942e87122e72ab6687fa1aeb26f1525a8a8ab9abe56228a8506744d6c78b3ca2c560a4345299f0543c8a89d6792775c0e4a8f24a4a94e2544bc15721f3430fe63c154a334951363354e43d0705548a513641506a913f46cd382a9d0a4a452b3c66845b354a4aaac588266731fcaa33d8cd323293cdd4b0547c441cceb588514150f19a4abad4e20aa5085af88f82ac443d2e4a5d6a7469050cecf20a67a2c6692a25496875a2c14e2970829cceb428cd255053da9d5307049d1e73119083b19159bc9d1e4d99c678ff4d89fbfe328b043479034da5c26c8f8191d7f8ff4dc9bc6e0a7f0fe4d91e23e0ad352931455070ce40d16639153f90d4bd7c4baf426ca126e47a2e2a8388b11e399fd4a0cf631c52f0558883bfc4fd153f98f5f09b8a863c55f64760e475fe26e1a7511b34d264590d0e2ff4b8831ccfe0ea9b20d8f0508b868fb63b3d5224498a344163e7fa543fd1f4da5c5291529536419fc7f9a6294cd8da063ed0334e2a8f2362c6c712b1b7db3d56e92265089bc14a4a424859e1072182a3423dfe3a5f626e8f20e0a7f0f9af8819ad7a82b4d4a0fe6b18e4b8fefb11563863b3c7f87a0c40dd20e32720669d3caca260a8f559051feeb23675a1f3520a7f22611eab81893242a582b4d4ec1))
(br 135
(k 7 12 0x2072510348e4a9b08575882d64b786842bae4a2dc86a4a7b99ec74d8f906392a1aeb47d0c1ed43286c17596308510a549ec2160a7f9fd663614a4ab1c18f598da14b74d855ccd1b3ad1f1f14e18c7b22c4bd2942a4a9b5b87d08d55a8455a0c55a3618c85a1a9d8313111496b25ee26819231073344d161124aabc4e54339a9c99a72a9a3c89a2e364a453ce453c648d8cd94a5ea911e53d0dd707)
(br 142
(k 8 11 0x50d471b24b1324612553a8ccd8d911304b713a296228aa8e3e28c50b04b7454f10a53f95e2859f1b89be445446ca48d975899d56e4bc1de668a89a9de3713608af29c32a84a911b46aac28489b055622d1b48d3f549d499a362668d9dc8dc9cea08b46ccd1b55a95d2ff1254d8a7aaccf0de4953667a8c97abeb722a53d4ac189c0c518af4fcf64593f4bc3aa2e060af11aa723d9a749645193f5b8a32b6e9549be362a42069d236521c48d274c6a314e5547554b35d707)
(br 72
(k 9 15 0x11927f0d2dc8f8a386866aac759127ca8df71b23214551c6ceb40e530721a26f1b8285ba9c2de6e9b81897a7eeb20633636b783c94819f6081ca4e2a38393741c93bec46d33aca871f82b0423e6e46dfe0ab53cde0640c4166e29ce31b8384a4e31b23693a7f1926f157dba40f94d63f1b3a5fe818f717aa191f8d82f5f35948c53bae4aa323655ba61a1568d87ca1b1b0e94959ef74d98c789ee4d892be47cc3636771828b074d165286a2b038992911e112515f2a33882ba8d0b1b089a8e5296a2ac1156296324de2ae97d93340c99a0689a2c51a06fb086a5b45748519dc8f29d9a09538ca525ac915496271b11a4a552eb83d1c82a1a47d6e10b3710586a3c18e1aa710a4794e63c7c8f95e428414ba950da7147bee3622a11f1b82bed8246c53a1a8cbfc8f88f8dc15030cf26a9b9fc9ac7e0a4fc9fa5ca58c91f4dd3f40e2afb7493f40c5391e81c6c4667e81bec5565286a2a0e24298e32eb0e24cccf41a2e0f6323e14e5bc6446e32e97f925818389731b0a5419731909fba507157d88f09b7badce91362e5f63e4eb8f91b3ad4ea386841ccc20c7711e3a5068b15e6b99d6c57a06fb0a2aaa71496b21c4a7748a928ca766c6c928b997871495462a4a766bae0f39)
(k 9 12 0x3fd030ff8d93781a6c998234d62a51733ad8af11a8f11ecd14ae9145494e2a38d846a8c1f4858cac4a575c1c235465588cabcab4e88ccd43ec5421cbe85548237212069fc56be31d3f8c97d4a28d0718e4dc444e9ee29547195cbec8687ca1b1b40d1e1ff1b40d3640c5095e7b2ac4b91640c81b05567721a5b82a4eef722b0374a6e264d50d19a8f11394a2ac115625e32284954dc9ba94b1a7e26e369baa62ae97d881a3c5491e7d9d697047b35133d9d6af129435522551e8b83874bfc2add3032063fd378da6c2a4b986874aac9723675a3c2e6369b7fc7c3351e4558228a8ca2aa9232a574bec99a067d8a97585ba9494a2aa9669191168daa5d3079c9d486a227b9fe15e67c447fba64603fd2e52c9e324fcb591f278aba427e7f13acf639ee4fc54abccf91c45f64cc4db4c8b8984655f3f0850b2af3d85b91eaf1c49d33d173312d4a6863fe662be8e2a5199fbae0e83)))))
(br 102
(br 121
(k 9 15 0x9a8a57bc4c2dcbd2964b0308b28e3b0726e9589b878bd2dca5898bd1172983bc4478899b8bd4a535898bd0975ecd5f62de0e2149bba40fefbb0cb426e5e11f3741c9ba6eb32520f1d05d21626554a19291b11e2ac493fcddd33552c2428afb9391f4d8910e29528a23f2d4a91d62a0426c714e91343c89a1e714acd5562052d07f89d156245d3d07dc5cfe4dcb447c87c4cfe47d361958b1d22735529131134cb14a551441d4b2d03cb15322371347d2b52c756ef907f49c9b928eb24a9b4e8b2c9c06b99a04e33512e9b0794fcd68d4a845a342ea642648d3fcfc3f9164a87f4ebe58a10647e8a1b53f41e4a28af941d8a995b88d20e8f875c7d0732d1426cda83c956241c83b143dc74759f63f8eb8fd143488346cd5524dca196f250fe4dd1e8fd143a64e2269ba567f2568f9a93f136f72742750643d365192da447d5647a362dc47b166e44cb887fb2cde3a4cd3f1fc8f47e8a0fe9526c9fa3e7720cb193a46e6e8f9aa34638c53ee7e87863c4d2b3ecfe53d6f18b0747cb54b111e22dc51a3e364ad1347d2e1569b2221ad6f2b1571f044a8e3628c971fd561fd8efb9f89fc7cab2c45891b11f2b47d32b77c94315b4794356cff3711e31d1badcac43c96bc51b31cb61fe6f13063cb51bad888cb527484fefb1273dc90a931b3ba5646c3faae7f1f5283ed4678cfc3d94617d2f23d173343e0f05)
(br 131
(k 9 15 0xf9435058d9d68f1f675a5c2791ea30f625e560cb0d4747fc1636475d6a707586832c357a88a3a264b182abc3c511528a529d11a288ba9451a0675a9e3a21eb111ea528c5192b87a36a782a3428caf1fea3a2c4293b1b1feeb949255162214a918287b2068b3ae3b1911b3ac82a2d1e1dc8f4b8398731ed2f2b105264e71b048a663aeb538f9294358864a4b32b43c4e9121ad0252c748e94a4a9d55ec5020cf6750de7fc565225b2b25b0f0fb8a8ff2bcfb22ceba2a0e2220c539471b256a48af25cc589906ad899539ec3787521a2c518ada2cee4b89953bae3a09fbfd114b87b57cac47e7efb2668b06f518714589153c6e0aa9099c144fd462955f5b3d90320a2c692ca50523d223fc82abd073345823ca7879cc20e7e41666972661ae7e8b2c63e5114a458c1666264d6af9584490a5194a29d224cbe48aa43291525194e4cc7427e913b8af478a2caca353c1636b7)
(br 116
(k 8 13 0x1224cc745392e91af40773dc4c31e268da6e8e0a59aa525ec4e72f722644d194a44655212f1355cd50d3a9231359cc4d063dd1b434ab14f294892126b190a59ac444d64f0d9592b42435c9c29c8f5788f45ccc4794f1b0a931e562bd1b53cfc4194f238ebfc2a4a50feab89894c4d3622a89ca52222a5f0be294fe9b0b74462a8f95c0c958af23627f1b3d84267e754b89ccfd1b8aaae6a46d350ab1d68a0eb1b3de6b190aa9d66b0911b4fd562862f155290920c4655f2b5e89fa649fa94ab0fe4b94a4553f5591557cae22fb)
(br 136
(k 8 12 0x15e3147f7b87d7fc4c2355644c47cdc3b91f17528af3155221463a7e9b31532fb0977d8af3589720ac71fd3625c9d2148193f82a354e455254148ba0aa511a52a751e0af2ace2fb1562655e6b18e8d9f2829234fd4f81a6c819f28295e2355649442cdd4a8f33cac4689d1f2819fe5187fcdd1ea51138192b44c75a3dfe8d5587fa068f26d331d0eb8f852a16564951f07f82cad3641455a0b1f20b2b1d62764a1d75d8f88d26af926aff416565953c3c559ee7f892bde4610f7b9ff43758f71fc3d9f282abc22e667bbfe2627e4b53d87a6423e1eab12a9a98a4f53527a995293543d277c90d9f89aca49975bfc99ab62bc99d6d4a8a8ff2530d9fc165611eb12a4eb3dc2a41fe57434c8eb55cfc95abdf683)
(k 9 15 0x4748ec4c4794e899ff151221f7553c4eb0d0c74550f899f656c53cfc94c5657050fb868fb58e0a4250323e4b51589c163a3ac4545393538bae3e47caf89be426e9f99e2afb9ca8c1331d14a14a8f23aa726d330f788af51d0f1d70d7b8a717a9b0a54dc3c488ce4551f2b0a54d94e26ca75191f1d818a728c2ae3a4994695cfc97a865192b9092b9ba960b25020a6f48a8c20a754cabdf61529323eab25e7c85e9f282a45f614b058fa8cee4c53f1471f1053ecbe454f7414f98f8f910552bde1ec71f6829f23ecae8f9bd361fe73112469331d0e64d8469ec3898a7326d0b0f1f22349b8288fbe48a9f305518632567f8f94163e731f282a1a774ca454e40c4d4a595bc509434fb20a988a3abe82cacfb8a91f3edd615e9518aa77c8bc5e892c254a435d62151f26afb435f29d2128290d758538a355d0c8ea0a415623c87fd55572b25a2ae6a4d60b1f25a4ae0a2ae6afb7c9c44d509455f6119a0c56062564ace6a52c24cc560a4748ea0a2ae6a710f255a6c5395e2bc6755b15f33747c6c23e362453643d1d899290a726c53a665315958a54a50d7b83ac3489a3f410b118a9926e75869138aca43a94a155154cc75fe40c52846d32a726e4b0f11b4cc349487506b91a62992963b1378842ac446c8a90b2b588a711f9cc54854898c328fa20d0a21a8548ca426c8b8990f12743ea70d9590f0d70d44c3ca1a4b50d87cae86226670795391e918da65f20d71f21f2540c99a2a52d33a1a4a87c4c8f89b23ca79b91fb184491f5b08f0dea7adc343150dadc4e3a47d1387c6c7fad23fe7e1fd0f7c93f16126653159793f2964a13252a3c49a3e9b0f9454e6a78dcae0ab7)))))
(br 94
(br 121
(k 9 14 0x11314e52c64809f23e451ba4849177c9968a12f1911e45a1f0928ea091655c0441da62664ef94a8e96287dc2445c0478889bc6b32f45c87a361fe2ef952cb42649b9454a1560ff4323d3b09a386540c8f90349e5e23c49cf7529fe2f011d2a194326cb3a073747c26b2207073ace9a0851cdc9d14e5d1bc539272b71b4788f5582e92250d373485b12c51aaebe7f52c5c47a3641c3fc266e24f1314e4d91f094ed1df32509b51844a9c3287992a8cc65143a513251f23a512c55584953a4698aa70f90e265a284d91e9d92a8cde28ce921274d143ad56538a74e9073ad47253150225c8993c1170120289cb6dea290144de26b07f3b883ce5250ff374791347d36a320ee952c744b89b26e93a3d4612e89256855384ba444b8fe47a25560b98f9dc7ca3c5c93746eb2a707f448911a652d2740cfe89acaacba12747d374fed61ac7724e8f26eb2a307bcded626cc5aca9cde112e908ba784ad1f4dc96f9399136b11e20c8f26e4fe3f5127e95d0cfe53c893dd3623e9f85d9b9fc1fe6e8b62890cac99c1cb189790c7da75917247cfbb190f46c78a37133ecb61f71b12eb9256f190851916cf14633d168f20645a567f9bd7c33c7f458a78d87729ca79ee9b788a325d723ed2b103519173747cbd4b050cf47882b4c974d92b44c419a6971164e9194150a274b94b90f78a6c4de128089bc25d249d0f1163fcde0a8f528cf2028da6c9f87ba735b0eeeb80c7c3f92e9888d9dd822369b67c4c23d4a4bbed4612751c7c1dc74a25398fa5c959058f91b49d0f899fc1e3634dd4a43e6258489266e94e52e8f55921117a5a8c4252f330e622e7f1ce131b078c149bc26b61ed1b60bdc55a3678c3c08d909ef1f80bad4f35)
(br 116
(k 7 12 0x4dc0c8dc1c3dd034d90d4b89b40c32a1222c90a6dfe7dcd54a1f73543556751fe22e0e0a59cabe2649c93abdf6830fe40d074588288386d8d2e20a7fa067f08fc150d3fec690a5d56494494ce19d163152e4dcff0552841c144650d47906ff19efb41d5f2b0979f99e91855a248d9bc99a4e788898da960a11ec1256898ea9712ea724e3f92b26d2e25689a6d16a52ce45abdfe2bca314645c6e0f1d)
(br 131
(k 8 11 0x14eeb1221d70d9c9454b50578abc78a1a829398ea8c78a3a12e43d0aa712e43d0ab1116a3868a382a34998f14e5462bc92a8d033d847abca38d8af28c9740df611e9122a9511e46c8ea508f489033c48f80a8c4ba2a81a72b145c644589923d2e13aeb079959d697539454b443ce41ad22f112e488be2729d3589d539ec8a91595a368f57b144392b46d1e3ac4e9328b21a4ca5d6220a5c92a4850541a5c4ae5e4ae0a8f5288f20b1b10e41bac3e9122f90646d1e7b08f8a92b7885298553122eb4ae726b5788f27e8f9160cf394748aa730135d6c47cee47c6c59e8e8fa3659d3f436b624486c7cee4fd5335bad46d3)
(br 96
(k 8 13 0xaf20aab1462ac82a02287357fabe266b1163e505032cd63f01518f93fd011f28288d80c7d567712721e8acac55c4df20caaf27495a261fcafa1aae0222643e86ab82a0c23315819032371f0f249452c552b2b7c91903fa46373723628cd38ea1f1f24e0e3331ae6a7f93749489235564943fcdd4b2b82828e3f332ce8bd0d030552bd2a1feaf10f3f87393a960b2b80a3c4be022bc8f8a82463224e9138abc244838ca960afb11b828424fe8ebe4274759fe4b011124292b2e92b529ff05a182151f23622557138790f95c1412e69424ca5287fc14a5a56759952a21f554ec066a22b0f21e8ec0cf709795c144ec0632a7)
(k 9 14 0x1274ccd312b939a6f912b93a1f05136404338feab26e6e2949d95c0c12a7f20a8694a774d8730f19aa4a0e7432b31f828c51127f07bbacde3da349b86c3d4e1e3354345794f150f91c5563e537538cf3e53a7914a3ee2a45434d23257ca5440cfb4de2a24e4dc9426e8f37145869c5f2b11724a823a95a9eb2f914ecf3881fd4a671f292c745594a919bc151f1b1159589b89852c14fb339154150d4891d0c54ba4e57d6ca1a4e4d82fa5d8b233ac29d8a4dc560224469a1b03113a38af918629a71740cf744d4af9095cdd4b0518a4d875bdc819d69d5394323d5f019287f15582a4a4155586a9c7ca3c4dcf13e5051377cac51e2c5367d99c47936918da6426e067c851d2a3ee6b094548f91f3eeab050f140ece44d170d14aa88717c82bb3d36425054344363ef93b8cf10d38be51f1b1138a889a5d153ac8fa26f986ce48f84350975c7cee051ce31b939a6f940d1e41437be5034dc9522415030f99b8f9478f95390343486be6271b26a26c8ac4e06295f33904e994797c8a58289b81c963a1367dd6c7d87f26eb6a525a4a89b528f15866b2314b5391e4db3c4d63eeb14e4793623d171507cc7d13528cf23eeb11e4da966a244699f62b392062474b26eeb53837a1a67c8c8aa469bc0d3612338ccc3187b8f4eeeb063478ee75c9c8a84a9ddd6d38fc9602a3)))))
(br 98
(br 91
(k 8 15 0x929d34112550be41018a90346e0e818e8f709cc4d0f20687cae7a86a3aa17c98c40d010977fba63a750811d48d242a1898d641c81a35d3291114751a224f94d8f947542404f925a45c4474c754af314e22686bdcd61d28fa5c6b959031fe86bdd36474899ef114347bbe63620283cb48d2028393f226f941de71d2027bc35169911624e560ea974d88f9ee974692b2568f20c9750835d2d2b11e2dc6c47e56970aa41eb207723cbaf9455078ea2d322274b2271b4ac4793695a5c8d88923e56af10744de24cc479fe6e8b5284dcfc972668dc1c3d92e83a34748a72d8788e725116acba66ea512e1ce2a83a652305)
(br 87
(k 8 12 0x14a4493a29480a74d614a1ef5b3e53b3541c4c20d014ea9c9f8f995bec1d61a10e7dcb6227c85d1e46b8e88b23a892543292d78a460a1218e9d48989d244d729222871222465a8687fcad1b8ec14f7070a580849d4b95c5df28288bc04ff1fe156957c89ba960b2b8890d256ff095958959bbe4454719587ca2b2b4766f058d894a232f10e432664752d95a370583a3c41e523ed2b8887f8837dcf54a1121073d52cac23e5a52a460a29444847aad4aff2568dc1e3ae9)
(br 83
(k 8 14 0xf91d315125799d30510a445053fcf74191b131296568d9d68f25655a369987888a0a23df27f0eb7ca1482895215f24154a6d79cf43cce9949033dcf327e11e7f216630f888f72027bc44e91ee1fd4a75bce6a0f33a54a7f20e912564890787a5e0a8d1e69a9073aca5928eb2b27ba95358093d28a52c95f23e4a520643c79bdc79c0ca3251ee819f22cf773e5e73d88a74828f73e5058d890caceb3e50583883406224142a93a3adef011113adee831d682a45330d11a5493a25c4e92227497469c60e2372f20e929e424637054793141c2073d4ebe43cbade623c730ba7f1368d9e49992f81891c95076992575c048325e8990746e0a912628387927a9d7c9d6f34c93320e246977fcfc82a0ed3052c14ff3f95248c6dd31d)
(k 9 14 0x43409b9fa36ff74c74474ba25c8b23a96a4ce21c45d798499b51d11b8e9d42371d499165d74c1424c4ea1cba26c829e68b0fb39a1a8734c44454eb7d911434ff4d9153ad060f388a032d0ff74c747bc347fa1a83c14ee10680a7441c350e4749d0f74165a4161a3a63a650e97f905869d4748e99192b25a4e9eefb8882573f74c749fc15fe7d4ba648e921222ff46e0a25c7fc7411b3ba4eff8e9d43f92f1708d488ff117374f65622cff09b3fc6e3b0574840937789fc40cd67ba741766e20e89a747bcdcde223370be4e8419766f133fa2de64148dc749120e8b2821ce0a136398f67a52cf347c416367fa6e3a1ee811f626c7382c6e5a20d3a7f25a08388bdc8eba68a2570521f3d2968fc75fe4ea5d323ac82a328ed4479a0f2d0f34165683b4c25b014452a4451520f1d74834d2b2b82d8c8d9d626c4460682c6c4052aeb3f8445e69511179ba4222f31e71d99c15173712d495114065e9d47a941d652c0440d2789be452c14fe4749e8892960a7f21e4166e8b4787d97c82a6c829dc4a90f26f1d82a3e361371353c8187f7dcfc44c80a6cfe4bbfc80c7c25e024187dd849b33a6426ea58291625a954ba3e2220a27f0569c7c4e844d3af940880cd5052e93f43e22871f282a3a2073745a3c8892ba580f31d4e94af94467a4c478a945293222487ce53af9898469325d3e4b685dac85d8ea249a89289b2d1b6b28e8a4c7493cd49ba7f592ea960a7f7988b2a4419e699082bcc833f8f345a949f8977d844bce0b2d0ff9489722e223ecff9a8fb9693f25ca582a3499a369f89fa2a5d08f8da2aa582847ccd1b7fc75d2ab))))
(br 130
(br 82
(br 155
(k 9 12 0xfb16e1dc8ca0d554688d91f1f02e9fd82fb96a4444cfb9e84d917131326093588bee5b0122260888ccc8da0e8896f153e91549499a2ae911ac1ae8938da8310647a2c55927479fc889565c91b40d274799c8aa36739e89b0feb70fe60bec5babe46e6a93a3e5b2b07f26e121fc3f9ccf79083fc848d91646ce67bd155d3e8a2c44748fb608c156cf797d74789ee3dedb354683ba8c3b889174feab2668d92b93a068f156459358d9f6959ce7a1fc5b9161fd32889f42acef1f146638774acc73fbec9587f4587d9cd8e8f96bcc5ba0e14eb716d4f6568f8d879c24f107723d5695c9c23c7fa09271ceb31b9281ce373d0f3639161fca98d9dc47c7f3b8674da8c798f395a37274c83791b22ceab711e41c9c8d2baa094349eb25d28650c8d55916284a723e5629c8f8d9cd821dc3f952ab06f57cac1cd1a1dd5229c9f9dcff1b2668d9522de2a7888fa5a2dd31d)
(k 9 15 0x4cd270b71828d99a4e23e89a4e7729e26e5ec796c0428c69a067b26c9997a0e4cdd31d11334e5a7b88fae469aae663ee4e8192d49c93bed8ef314f31e668183fcf463a4e8d6085496f331064751f27578f341cafa3e83a3d0327a8e93d20e749f68b15106254b947c9da641c939a68f1a6ab07f88ae453de6c796cac8da5646c524918dc7cee25b330af4988d678473a4ff2b4190f46c3fcac46d013ccfe37c7d360a337c7c95a5a3cc378ef1b9ab3c489277992d80927419fdf608d4b667070ef1f0d31fc799de3eab1019787bbce3e9b15e4b8972bce63fc7fc1c7fc447fba50631d3643d034548fab628a7d8ad74839d31d036ba5421756e87cf483cb51f2b03fc56562e53d9391747d2796bec5f630f397a864948eba487874c263a8dd0d4e3ccc11336084693260cbe3a25b4b49de66b063c050f4ca222650f8d92d799f47f8fe57a3629e1f4324e4ce3ae9898ff2ac54c5c9567731e5b010a1a9d564dc3c264c134cb931e5e928999a6ab74c741ef5b26d72266939dd56f3136488a4a7e7779c6e3e2367fa4418f2d8892d60c048d92763bcdf65b23e7d8f13fe563ec79a2b2b1f64565634c931557fcce0f6d3e8f347c4bd2779bec446ee60cac40497a7ef37d93f20279cce0e20f3395db51a47c3c60e7d8ab8fbcc8387b8f92f7dc049989b1fc839e6972de3f2b9681756e4c836a9d832b2568dc1e3b21))
(br 70
(k 9 15 0x3cc78cac2a31b49d567f23a46e56798f32de22256d374aa423e3a11f1d5096ea32028792f4d90f1568f26e862dd1143c2dd0fa19d2f3898e94349b1725ba3ca79585894e9922695adc11f3349c4796f2d959334b49b23ca78eba423e662642f91f3380c4489a5644e5e8f9eef3ada5c3dce92c646e3a87c35361035ba3646dd31d2370f5384dc442ae3ae910d4249b87c6c26d720bf1117556f38f87f1d279a0c37874a231f4ba6c284a9418c71ad1f4dadc564a18d85f43e221fc86b4d6ea7959111d29123e445272b222f37dcfc8ea02474a312b4f4ba1d48b43e1a858d8a928ca71521c4850e45d5ccd5e625646e3aab08dc752bac9bcac82ea852284cd414e9107729d598dc75529374b3c9691616e53cac54972fb28c8b9f82e48b1ae272d1e33f25a47c8fa290d3c67f2b6988ca427b4ac1fe735892f2025f33cff54a2c4ad621d28b5488b4ad6f2d999334fc29c53aa6b32b22e1e0be5396e45aa44dd165196e53a4423ca7acc3c2a2749bd531d8dc1c47cee418ff256733591e18f5b20d132373750863c7d0718e50bec80a3d460eecf1fd0f0ee3fa3e47ea31d16d9590f9690143e7a4ad1347e3a47cfb3a42863e87d0c975904bcac808975cc7c87c4e662671744d2743d07350fb47de649c47cce022567db1c8b41a1f1128ab290f94880cce6a55480d148fd4565236a1acb298ebfd56c1)
(k 8 12 0x4ad2512757b048aa1248ba41a65647c55d0e1e80c444dd4e5488fcfd56f31338385d4890787945485e61362c51f1b1a64cccf54c1c4fe42f30a9458fe4b95f119590f26626e1e44c9fcad07110b122aaf95ba44467e4651167bceba7d12b889823fc958ab8fc44c10cf4d93f53c6c46e3e454f9304609f27195a3e1e22a9908f93c9467a2b11172c180895a36a71628f162b91f21a71f21e7e4baade73d2363a5f6838ab1a423d46559763e12747c4507304579a654a4ee90e93486391eaf19e47aacba919581fd3260cad132365cc1c83c7c5592b41d628f878991823ecc74c91eaf23e182c7899f6a31451accf88aac51883a8cbab9808fb47c1f6cf8891b31cba4caa44788f9993f358a327ed3112aca5e3eab19e4bac5e72d)))
(br 134
(k 8 12 0x4fccf1f65153589be44fd2333e3a13f3aca452d4f1d4ccbc1f2b1418879d67bd0d4e4748ec7c7c8f140c8ba06eb8ea9c7c9629b518cf3acf92c51f251133dca30f13dd4e8111eb11362c51e759a824af140d46a723e3a3dc5153547ac42ae6a26aa78ea8df31b0b14784d94e89a4b033e63a1d74511f759ee81a4f2512e7c8ab21dd73580831cf73ae8a92d0c3acf7a1a142be46899477b9ec7da4e49dd68f41c4434caf3584a50a8d0af949d45794e99908911f73943d0e1a6f90a781c754643c2bd0f34c94a8aeb32894bacd342a0c3aeaa7c846cfd0f34c8cbad03b29d56307)
(br 138
(k 8 12 0x89d05252567dc44e912b3fd0f979d2889073fc898c12de56f90fb4ad37b488dcaccfaac46da7d1137c9f608f508d38b86755be65608f8b956f93fc49d3f74a22fb418ab23c47956f9226ff8784dc44c12235522260bec7da56464a31165d9ba3e033d08f0fa2acd64dd1f2b24e5b9371f7c849cd72b25e31d471f1274c96e60c4e0244469c5e0e46d0718e54a6b1124ef97dcb45b83fa9c808b7116d39ba3c8387f26cb7809ae5e3052b1ff0790867a069b1f280c7c23dd68dc1d46136a32beb725e8d99e1ac33a6d469916e284459467d69b06260a2cad1b69c1dd31d)
(k 9 16 0xeb49917070ee3d9033ccfea72362072b258d341c3f9a6f33d8f141c78cdd1608b808f11da74809e33775a3ca187994f011e711958aa8eba1c2495a3629dd633d165d83c842adf24cceb49e02256939fc8b7992b81880a22997f911156c1264958eb8fa4e81bcd3a31c809fc26d8e29cfe41d5e451e68194e3acc78f96c60a0e2027fa068f41cea8b93208d2067f2ec0492c25e69d97860d0c1e299306023ccff88cac4693a7fc1e426b2ce45982107414c8c1264cf818c719f1b798a5abc4c982c718f210c75b94b25d833320e60c0e023ccd311679adc4b8673cd6e6991b9ba85f22968d91b54936770639dd32b706b1fd8e1173187bcde31320222ef924b0912779c066e46cf320292c0d361dc3bc2479a2ef9092aac75bccee8b82acd73363c063e33d1f0d64dc0ca59e2818b73b9370109b78be62633c79a135b2023b93a9b9174dd1eeb46e0ea32669f93723e4e26c9ba3ca78d94324e39cde121523cda7451a619e6f54c6e0e4ad1b2369b095a269b338a9234b28b14b4cc89c6cee46d2b939d41168d9dd5247d4b5b91f93854c6d369913f958772366644ca78daadfee9))))))))
(br 105
(br 131
(br 94
(k 9 14 0x4347f9d65cac484a2612a7b5c88fa2af1435d6434eb22dfead05f23c831d64be26919ade248df22e63a12c3fcd7538a94f82a945c8a2c4d2244d2e06b3ec4caa8831f62a2460aff4c83fd161fd07211162e5071317245907050ff30aa66b52adc4b91e23e3617dd612caaa1a47c2ceb4184c9227d22443522b90f14891d4353a5f21a831055ca3cf60979c98ca4a832b4fc13b2525eacc3672254b3a568f8a89d3fd2e45495d15e36908ed55599f90ba78910e29d256964b0ad4b896bc5224ad2a6124a41897c550d569154344ba2a1c5e3459584b91eff12e48c35259cd4cd6af2364790d4751511e918488e9f43c69e6b2168323d4a27e86a9685d3c9f9064b5c898c2d0e078d3cd66f262164ad26ea3abe4b42cfa7f89828b23789ac2b50121a47c74d74b11d3588e98d1f1b22620c8f8ec2d5e1734b28ea0c04ac86b1723e9fd2a1f46b47d4af113945c745c91f429374fc5cc7e03250813c4fa1e2a52028135857cdd07151021259cca51dacc35d6a3)
(k 9 14 0x7f9d63a46ab44b47fab62a44ce9242485fe264f34e9ac4c8931d2738b874a75e6a706f0df1b274fa13a6f4191ea38e8ff11f1d82a948894a5888d146a58e8949d4ad14e8d146214a325d5ab1868959632d25625e5a2569723e3aa510d474be3d84ae8b0d43d4e8d82ae48b9e689847c157211f1d11ef3529014388aa1a8e9bc4754a8f759154145c91175c3452dd608f8288f95ae4a5bad2622c458d6f320a8f52c754e25435a74a313a23e5a23e3aa511e568ad8a856c5d29968f915a95ca61a4ae0a4ad1711f058ea4d5eb50488e71d3ad323ac3ae1a3ae3a8d1157f9d699568f122256c5489c14ad89d89c754a1393a51a4cc7422d5a0f34e9ac79a2c829ce3aa521a11b130879cd33218ebad4e1d64b3e40eb4ba2c450520a4ac9688c744b50e126ad8b91d82a955ec523625aa29f626475fe05f498e72b1530b0ba7b5c92d08b99933908b99591a256b92171396c1420c6b90845cddd2444a34c890d2d1b0e68d9732b27e23d730b8288b27e6b1d337146b979c754a2264cdff0520a1ce125790511ef352cb424d051d55f0d25e8994623c97a42933a839c843ea8de60ff459267d2568f82c756a14a1e4b15c95e89c944a452cd69910649916b17f8754a4444d6995788b10b418d6459d4359169952c544ace9948b93fd630d0d61acfa97931216a18992b28a8acdc57ca50d74c755ab7))
(br 137
(br 91
(k 8 14 0x3a50d14e5492b4b88e9ad82b91464b9f27d15e12e8aaa44ad1da28838a860d14eaa10d63fd06993e8496627c9824b10f3b9ec60a2c53aad22ed21a2c4a5c4498bb50a222b4c353148e8a48e4a2168316276a5c8b06b3e95e998aab48aa8a15a3fd069920241a8cfa1fca320a975c89910622a3ace4d69757892aac42a0a2e64a831467748af44750522c7ca3aa123a43602a33e95eb517a8e90b568890e947cfead5591f1e29ba2d4e454bd10a22e16ad2be7f847d4f46aad05639171d0ab7c8b92ad0b82cacd647457cdc8190b82ae4f13fd06a5)
(k 9 18 0xb529422a4b9590f3baf43e58a52962a716a29c974157225d622d4c75284bae44050eb503b9371d25a99a3f015a88097c9b62aac3e58a2cec552abcf71107d8289b09135abd7a11154a6c2347f4daac5593a97a3688a9d8a99098af64a08f9de4abd4887cc34b5042c35e21070d7caf672274a52e426d4a26c53a34ab7cad4528a54560a106af1367f1ddf2bd8e87cad43e61a15f2315e8fbae6a21a7d8aaf42bd6b1180a8c475fe21a8e9e3233ac75a9c975c8919d6a725288a5d8a4443c5114dc8c86a5d8e0eb3a8ba7fc744b93575a34ed1361fe5f4692e2d5d71155897495151fe8089788b1532246272ff4b9d70d3b515588759227f07791a2a0f748c9447e7292a5e7f75a8c8fa1e7fa4a8d87f94531486cbde32311715379010ab255d68acb48abc4fe9b1362569b8a8b3c25013c44e5230d75abc975e87f31ca31e2af29c4e4feab1ee29cab136c78186b1fca724af77896c31d364590614197a73154243a9034c90355c44ff370bd3f86b558ab28d8e31d5f0b52ab42ac1f56255c560a4555a07bb1cf126536ad10546a9caf0a782895c15e2a5052a3452c760aab6289b2744349d4d95eb113aa520a52aad6ae91153e5055287697aad2424e9fe418ff3dc7b9f2455ff3935a952e17263880a645e9ecef1f20a8aa724163a1eebd5691f809fd4620a8ea343b50587a02415228909cbe58a4543fcff1d5287f76a848091d3b5157fab41ed4a24a82c0d222035f3fa3e47501063a963a8ace5fe6b24a404f93fd7a7688f9d28d82874c3c82c7c8ea0aff5a9dd5610576a4476bac2256a4e95a245daab082dbcfe4e4872e61e1fd0fab86b26e40d3a8b978416567f8da954ec1))
(br 143
(br 77
(k 8 13 0x455da991fe8889546d1182a9476a0a889053b5d2ab1d2889da254e9558ed25e74c751a44474c7525455323fc92bdd4aad0854691d4c9053a49ea5a8e91582a65523a43ca3480a2a99568f3255051e682ba556222f33fc52cf388bdc1fdd2799fe3a63b0552b141ee7523af38881f623158291d1e674c14348eb1155909203351e71d41475a628e8eb476ba84c451a3cd623dcff222f30da96a3a46cb0bcc3e91ae9a488553a4b0552ad45a9115688890f79c7497a361e6230d4683ae1aad58884c9451c754a2d4b11e688a344965a8e91d4fde6a582ae426b01435ee13575c054621a82cae5e43428dd70912a3ad237b8474ef23246eb51c049fc164a42413e9576a2aff27e27d4a8ac1636242929252425449bc96b33575a3b011634854a46cab2e4908e2f19fc15e6bd)
(br 83
(k 7 10 0x4050520ac53045696a23ab523a48b060b091117985b445ee848ab1cc13e8f16e8d9ce762448d23e3a5b82a945288d2d4a58e85b9573f48e1a1e69fa3410a5b879e68ea960ab9182479015184ed1ea50c580a664a23c4ca8e2221b098d8b5202c522251c75e6eb)
(br 71
(k 8 12 0x16eed23692af44957b0520b1d17a76cc424b0b7689aaf51d808bd2ac5ec760ac104f8e6b511ac182882a4446cc14f9cd7b091114f87b5695620b1b20b112ad6a4bd1b5e8978a2d6deeed1230525e4049f82c556e17b1525f1d3b446d3e55c1582ff1118697a11a5eaae0a11b0d20284a1abd223054b8b510b78af6622d45596b1d11b0560ae41279292b8ec45e60f7117b88eba496a3af112a12792b05d2ed85a122e52f222f7255fe1e66b15b4f9ec58eb68aaac54e360e9a4c567631c7f92d3d91d9da7eb64ed4527749182950fa96a3a9eae6565b24e23b0912b2774935526364ed1d277090adb1ebb2792c2e0aa50ab8891d528a3768a51570d5c821b258e8f34aaad8a1f4436520a35cc066a494a38e94b172a388aac43446c066a3cd258e90121a3e8bf5b2b7251ee7588a7c8ea2a13f2588a956aeb)
(k 9 15 0x7392a22425d30b3cc8485ec145ecc5ff1b2127f9ec1edfe20aff8db04848ad305fe5ca5c3fc56d1260c163611d7fad4ed416160ed48ba454c14f6b711182882b04b71253daf5221253daf572a3182262416b711182adc6dfe15a9716e569827984bbcc99a3679b060a8d24a202bd2b70579a5572ab2222f5e623a88ad47ba4a48478a12958d8f179af53e1e6bd132c50b588a36799e4769093b63631480af5e695558ed2e44050227e22b52120fa48c349ac06720b99ac05e6202b917286a1276a464abd51bac52dfe528475fe829e6a560962404608ff56cbcf35e884a1b2f20ac120a4156252c448e8a556e0af35c90118225d255ea443c4c756909416922b482bcd2a49cc792a9420a80cfd231019c9e6975e90509782bcd4ab914a768a55a97246c858b986ce4f327e9cc044052a428b927523255ebad4611b56876c8480c1582ff0859feed569d23cd7a2f47fbb50560a444761682a127f92e304a31fead63a9446c952449756846c1582223015188ec05111824bc15e6b9559011da2843ea663a20a9980838a5d5aff0c18294647442af427ef346c152eb922218e78c76164760a3b505475fe4750923aff1e644c16922148992879c744b93f79a3b055ca956e6b))))
(br 149
(br 77
(k 8 14 0x27d6a794143ad8a5a9722549f5ea0b1b1f216a5ca4e060ea4451ab507cad4ed92881ad622ab3c9111f2494718ec6e0a2e4a52f5ee8f0a5829da474f940413f1b8ec15116290f23b050cf1506b13ec53991f25098ac5f282c6d7a990ea768715e843d153cc46024c4afc744c51549cbc88898c45564c9e48a93176a541fc6f86ac6061319d93194894a34b12f65f0d7bab414b1d14b0f8287f1118a9db318190f435eee90aca964a0b57c9ae3a0d71d8084f962b5314909d29fc762217a2956b1d12f4fd2e1eea547ae60af3)
(k 9 15 0x1ee1ee82a95828887ba0aa5748a54147c8b980a0abd79a5c3e4f7415824454511d415828121688a74f1799013c50d304f375a7c47485a1eed74886c9e0a1ef0d2f5055c83cce982d14589033cdd33707d27ea79ae0ab952adc789055b88a98a514f152c15d2af0b72ae0a314c20f776adcab2967baf45496e1f28da4abd10b5eb05570593893c0c818be456772f10b769f240c60be62a9524e8792545493982ed24e78c76164951581ba492a1e8cbdc39a76255251ae4e18f5f2674f0fe7bcec889d2418e94a89eda64b272d91543c78c742d48eb04b77496992c9e1705528475e71116a3063a5ec047892e2dc932f4b517af1989ef0d1112d4bd559114b84751aab60816f77999ee3dd1b43d27ad96c4b64b0b52c157240416c9391d74c2d4a0eb1b42e2b052222ac8ecbc950932d855af4e3058dbe55e04aa7d6af924a6081d53eb588c042d622f321e86bddd68f062c0e5e829110f37ccf4446071520660bb443d0376a2a4552182cec4bdf227a992ac97bce06314b73060b1d528ad2655e1e2a52961e6a581a031d1114288f5a8f72dc3caac4a606789ee8d206b156c348688ea4d8221e8f1e697469112773d18247c754b055c9151630d14a23b014cc94948ed45df226602c11f28691f110afac5f31b16a62862c760288bcdd6a7))
(br 155
(k 9 18 0x10321af711d2f61a26a3a63aa584a0609539ad4bd17a91146a512a518bd86abdf31b24a3063a27d1d2b4bd8a9110c52d4a53b64b594384c97a768f318eed52c952a2953514aed2230d13e0692d8e69f52c95ee45480a3ac1182bd1e6a55187698a5acc457c542764a8a93b49dda1e63aa7e3aa514a76a3ac174c2c858b52dc4faf6123dd030f792876c9515475d30b52897addfe8b09ac9d1d609da0a55192af98d8a5212f97985c94a9521e0623a3161a4567b117f88eb051514af31254554b0374aac1e6f95a88ead51a4654a42c31c6d5e4e4474a53b6172511d9ec6c5a8aca328ec058af355bac0ad4ede72581892ab4ed8884593b3fc0e2a57888ab48088d2c55b0d5c81b5e6a51621fd4aad20256c544f95b0d8492f28ce9074ced17230a37cc6c6096a62888ba54af38e880ce48b9ef2511d848ad484a32c61b1b202f375a9c808a52de067b9e616f037487c9eea32dcf32628aba49614a294529fd6f033fd162f4c10ed9290f591156082e64af352a8c496623b54a14a295dab78aac4629253b582f703b51d4554a9f6084cbb449e4a4ee2a13e17e7ef38ea956e3b55ee98584350b5ea8c80b0411ea52f54657c945688b9fd7a62bcdd68310d7b9463fc2c4bd4552356c365e4345297a58946455332317a48ced294529272f568f93b4a547c0e4a2b47ba02ff2123b4c57bc8c3c90e4c84c9e4b1568a52d45c96a871725a95a7947c0e2209f5ec242b64b030b9314b58e8474be8d5683baf5462b5630d8d840d6a23d7b09207111035e91162c645a97a62c05e69b)
(k 9 14 0x1030ed7bc3c7b84e5fe7b9033dd235cab61b2f21e1f35917a58bb4568f747a944765e9381886c045890d5eab481a02639e29991c944148698ef787a461db311da5a9632581ba425e9dc94978d71d818f105a9be3b0317309918ab16b292e45cbde1ef315e43d058e92f43c57c6e1243d0998884bdc88a132305ac760b1b1058e8b121c4f50ea5849113b5d70f92852a4a8ec3c4554a2963b0918a76bdc25ef37ba37058c8ad1e297c8c2c55a748b95bc3c27d36758b92bcc64749b162eb5591d82c6e1a41456cbc15a6b868b9494c18085b182839dc5c3a44154a8b1d2ab479052ac295d33b5bc3c7495a5ba127c84cc96032323a1da4c96252ab64a23a9d2e4989578e8ed92aad822b476a0a917488e841a964b3b478c124a86a448bab65f032323e41733d438b94ea964a14b2513340d4b198286296a5cc8c6293ac116af90d682839c3dd2a58ebce9ea7))))))
(br 85
(br 137
(br 87
(k 9 14 0xf94e94acd12b404d61d536b506b226b603d99a0d4a0892cccdf2c5047542a56390f0678aa847ca6d9a990a52d4cd9c8f13e4829f31d16a5e94a0f999ad4952944ea1b2788c04d641475c3499c744a94a23aa566c443acf95e9351654b3941a8c1d59a5a9394458a202bd078c7512b50e2444f144b14edad882a84405126b2c284a0d4a475394043c5015e9db0d14aa124a9cb162a475250bca254a2256a6b0895e96b0d272a111d8891d92889113371c672c57cadc21c8326a91475422dd1242c7d9db274547dce41fc8b20e3a20ca5c754f76a854a20a8ea026b07582a3a895a850e4e7da4493a72a5101359f6895e893c14829397ccf420d4b2d0d620d4a415123e5431d62b0452892a74cd10d7f9665631c9b18a5e8cf4e87fa254a598e8c50593fbc4226b6414ed8a99e9b8789d29522274cd10952909608a54162b570c122cc267c3c769354254a18582294cd28eed8a8ed67ccd06e9)
(br 103
(k 8 12 0x2741fe364d48dc55d6ad09b7492a4e88ea6a8321e9ca2aa58f9436369b5688ea8c17480ce4fead52b1c4a849606ed1da26c9ca368d869fc434ed38a5d5ab912a4b9011131d7594606988a549305f9a94346e3a8d12a1fd26203354751ab956ad42f8d64187543d724e8123397ccd4123397cc9515569351454d53a469125522a53df25449b9068d8292581a4482ae5da2228924c8d07f499054b887c151ab95a882a0c9aa3a4760b190a341c2c8e9da21e772068382a342846b93943a58879dd6a9c9fd4ac1)
(br 135
(k 9 16 0x3143d9164353526ac54395114286cd4c53f8a53b48e941529daf19283c58a7f8dab49aa6231e3e3b505449153b5055088d9fc7ca0a8762b041da8ea0a8d14ac51fe769c52e20ac51da82a350e2d4a924a76a0a52d4433a36c53fba44d58a4b91656d4763bcc8198a799d240d8222d6e09d7491526af956882a35828713a454c13e55a9122a4e499a6b437cb358e26a4364a1f2b19cab4b70f99cb0484ba4f33fa0c5285f22a5299d8e2b4f325298ba52e15a799d2971323e55a22aad8690574b1eb63a49d2dc13b39569e674a5c568a54556e455d2c72b8569e625b5374a5c8a94a5b91522af95690574b1e3e11b9592581ab43fd05958a54c51581ba4f33fa6c334a56384ec7476a548ea5aa51f2b50b57c8b575cd43e56a19af99a91d4b54b3913521aed7588b1fd4b250f99c8f95a93586c6d5a24a26d6b3116af91da9293190a956e2d44e54b1d13a5a9015ecd49ac949aa4aed142264a18d8a52347f17252a5e8705608a514b1d0eb1fe6a7c8a578af41fe6a14b1d789357cb34a18fe2e63f057982257a28f656696b3120ac11da3063a82a95d27711b6288698a8b2748e94a789da47d0d315d72509abacf909e870ed4d5d67c96cf20ba8696b358493b431d67c8ed4d61b1b569052d462a0a9724a8ea943163b311da45c55d21e48309abad7a770e95a8f93ad8a8b798334b9244f2244a58da127f1223a54a8b5b89a9daad1d64149ccd50ebd23a8a88b5b88ea2b393fa9482a3a404828f98ed0cfe5b91f12e459666ab508b7584950536a2c831019c9fd4a1e68b43b1582a7)
(br 127
(k 8 12 0x88875749153b51d315832113a4d58216e9898b110ed4151d5b8b72fba6564d4b707dc5672c120a66c44889da9aa0a24460965358eba5173320a3163a90822e3aa53149cb356e2731d0f99a89d8eccc42d17155684a98a6695a4ea5c897484854b1d11b0515b1560b1c8c91d4c4670b58ea768605d338e31d14b4cd4a8a9294761b395b895c150d21a62cc42dcb53163af988886cac4ae0aa54c5d225295c149cc54414d68c8935b8a511a829aca7a18931aca762c75830320a3066a8a82f9fca287f548ed4996417cba5a99e562947cb3466c56721db3513560913054552218e888f95aa7335273155685396c359363b99c4549cbe42d6af3181893112a9959fc3a45296b313b82d6bea89654e8b05f1dc6695a52ce6b6ab8c544b1e3b1b)
(br 143
(k 8 13 0xad304b73cc4745698288c043353a60ce6661f3430f94ea13113a47ca86c12de969715a8096e475394052e2947cab5013b81ddf31d0b74d5f3390b9294ef0199844603530cd7c982529de4ea309107cc355b533f87cce486866cd50d7cab4528f966bccef1b20a4559a4561a31466c54f118a4554a4d59af99c86694af11824cd6e3343ba9546f98e82672d52adc5298b1118ac180880ce50d202a54c44b602c126b1522a9aa4a060a950e48c94a0923354567222b4b26b1b86be55ac711d0fead28c4b55a5193560ce44e8ad60c44f3b38ad1824b862aa36b3394739222f38b8a33cc2361aad07cce44bc355a404f979af45687f49c8d4d57a76b048e844c7488c054647501235821f3352169a91b1156ad4eeeb)
(k 9 15 0x1278688b62886ab445b162252c3e5052ca9686cad6e14ac560816f2b4760b3374a5c7c88295a6294b3333820e0a474cd7cccd6e0f135d2c35c9de6c703db16224442cc94a14348ea4a88b155a20a928cea5455d2495051154152252c642863a82a3463b1583031f2809da40cf18e901969052071d2b64a2947590998a3acd0a581a4e96b141de4e3ee5aad8889719b15206a57489bbac1ad4ac7798c128c910c5889d22a30560c7488c045e9254d452cb58af3448e93043c4f992a223e5831d12788c043c5094568e9a90140e3a1b497212c188925475357cab42966b29e2ef35a850d9a62c44336224a62afb14a96bc44d57a2228725aa562c043054a31ca1a4f254555a21c9b5a851a957a3cca36685394b35a949b1e68707179b358af99c9091e22b5f2446034b0f99284355af921b0188c9c4768a84a5a3e501425821f6ed4347d8ad86b3622eb2121f3295689d334ad21a75294b51f22c936c588852bb50d253157488a9f32b09b7cc764b0322a76891869154348a9da86be6562d49a8912c936f914a2c937038e9151828a9f2b51e27ca2a29dd70d56c6c5281de5a29c7790a942f8eecda58bd17a26a92be51162a942953584a222d5f2cd938c52d4969515263a5aa96362f4cd11d4d5f2c575bcebe7f))))))
(br 125
(br 121
(k 8 11 0x24f0909fc2e122964e24f0123693c266abd13d7cb1499a364dc4453f3346c3092f3f848c12f46085f3e57a912e44789731cbe4852d4f4fea593c142173f9a823c7f93cb5f22172d27e93a37358487723c47a2c8fa5c9ba9ec726a26d1f1b11f9093153c7b1635aa9ee99a862a1c9b9fc31e166297e5a12a4d89738ad4458fec59ecfe224dd2723c93d3c5254a505f31f06d338b91c52e1ec6d0da870e2972791f14a36c8441c9cfe47d1b0ba4cc844b58b112fcfe0acd)
(br 116
(k 8 13 0x254b508da069563bb481af4455461db194450518b159989ac563623c7f81a948b862cb632294ed908b526ac529448bb62a33d3f20a5292b5ec644e9db114568aaf17a7690527a82c46664d45a94a4697b051125290560bb636ff04bcd57a4b4a4891999068d23641af60a2d4a51379aab62b09236818ed4458e53c4d485bb6424d420e6aed8c92b2b451a546395e8388cfcf617a4cddb194244fe57114b857cad0315f1b2068d88357c649f8af1fe5627eaf41c844cc57c6e6b095291b4fcaf2364cd1b95ac606750abcc59ca0458c4a91f4f9591f23cb19fd5b1110620c41a649107ba7aaa17e8e9563bb62acd)
(br 136
(k 9 15 0xad10622aff11b094a93a13aaf7690922aff5684abb480933052b4a352b1c568af3adda2948d82b0433c54a943f92e60a360a1473f15e47d473328b1b263032c638baddab904c65ab99582e6bb0510347c34ea115848735c9ff1b2bca1a3eeb0ff2bc9abad2a09b2d5cccc579d643572a34f93313328e5ab93fc8fbae023fc81a6c59d46b91361465cd9e6aeb56ad44e8b1c849eccc4fe7b1b7fb14989333d898c0d1e1fc98a2ac723d061265f18a47947370c57c9d618a998a9c446ae41374dd16820a745468a1c6c5ccccf623eeb46caf479d428e7e2bcc79b88f31c2a62aaf99a0e7250c57a7e6288ab1d2a6711563a0c818593887fa7ec74a881cfd724553f3fc99abd067b0970e29babe66172672be3653e068f958c523262a1c4b838a1d471f10325d368f08328e7e2c72b819fc18a9731e662548b23c38a4e36ff0e24cd17479337f9173f8a38fbad5acd)
(k 9 15 0x27a81c5c266973ae6a3ad2776c644d5293e65a3e53566c24424cd6393f518588cd7c9fc9728e4e33ced2629f99f298183fc9dd70d05e9f3099692176857c84579ff33173030d6486c22947f2cc9c4b54a1b44fccc93a068346857a0d7b0982b041177c9da3ae1b594385cc3515589350834de829ac544d64e8b8871fc834dc7f9c62af96683aca576c858204fbacaf5ac3431d3d2b54b151556091f7595e47c5695ec75288c9c4a55cbb4418a2cdc717c8a58c8205d7353e61a47cc70d6389073f0a129506af8ab3547390eb66a0a20a3ad9ab9256c6414a0a9315115588a0a6b153e59a2e4cd2be0b610f966ce66e3b440e0ab522a81af4818af4993524dd62bc914e5f2cd388255da49e0ac71057f9d6c51f23e5418a89b47e0a2aa26e9ba0c550d28223c5fa3c14ea48b35323b5211fe4dd4a0e29ba7d5e11a5f24f3711a714897305608ed22a7cb34578bd0e2b517a95758ed5ca7c17a829da7ca553e41435c9c5e9c55e07193af475b351e915181fd36116bd12aed7594b3d0ed436aa9a8eb26e2ab10a59390d21a9abb43fc55d6a31fe14b354791f3fc8f7cb355b1b))))
(br 149
(br 121
(k 8 12 0x1d31d135405253e52abd083608a75b8b75e8832544191ebd93c14628b5054cfe0b1b05aa17059fc0e3a9b21645df24b62218e954841fd0646d1f0593880a224467f2107f8d92731e9e24e2e9fc3f92e9b9f93f49e3f052663c4979f88f8dba63aa515a4057a29480a224d8e2b512e5e96a790973056a52c863a2953f23e0e31f9fa5c5292720d1ac182ae431de2252f127e52c760647c8fa9417d4f0db27419032167f25d373f82893c9463cb49756c53e069393d08d4f91f358d841a949596cc431c62c9d0640c5a9fc974dcfe220833f87147c744c93f3888f8d91b49cb09c63f0513346d2747c5c62a3a9692711f1b9ac45f2cd)
(br 129
(k 9 14 0x2c444543668b958ab462915668445fe6752ba45288e9da19e0ac15cb3c7f91566b1c20ab918a82bfc829d2a51163e4fecd2c8ff3358eb716e3043fa1ec52dd4a1113c962ad3049fadd7210f62a641fe86ad0be87add9a1f231622cd18a4fd6e9319a31532314b54149fb356e2ca2967a294f9669627f56848c1583437fa9c314b5274d62d4f220aff4a887b1c9f9fd9a10d24a88c74cd3fb143c83fe62ed4a843e631166b1d321e4953350f035d0d2e4f4ceff038d0dfe11b8ebfd113b4f258852d0c5ac459a7f568111669db316397c928a54559a334bd3b6627f0fe4b8a397b053b4ceff74853c3c3b505444f274bfd6e9b0c5989f260860bb474ab446d251fe93b060abd48816a798ebe5150eda4cc5362225aa366096c62a5422e4a8882dad63624b372b2b560c1427b05496d298a2ae95290d24b051117683ca22b586cc45a8b52963a869da46e0acf0b58e9da3b49ea360ac15c92544486a36465d251d0f21b4f88cc4a795f4989ea9f1154c542b63a3fd272d636564ed4553d88be59a8f)
(k 9 13 0x9fa2a398ed3c5150a55ba23214148fa7ecd638671051dacd5b9154c622455d27387a6c8a8af0af60c164e4161e10593a94b93fc529fe8b20a24f0560a2aaf99a3c7f99a5b867a94cd222ff999052c4cd0ff5b982739390526c74a0a78a94829dab91daff15a889d21366722a529cd6ecd879054445299a82adc49c2965a8e96193b14a1af60ac10f13fd7a3c5158e8a54559ae957a0c9a8a72628f668ed1d335049ad66214e939f99f1d868b73048697aaf0cf17a9129449abd1f270c111acf5c8cf52893b05155794e09949cfccf4dc74998a74989b0e6a723d4a23e9b29c24d5e8f8ab360a25493c1449e0aa518a4a96227f058ea6c8e93321a4163a9347abc47c8fc3c19e3e39a7c4dd26af4d84fa2c2661e73539371267117c4dc7133a6c38c9c566661c55549abd1ecd7c8909627499b55078a3e6667074c750547aa47c8e94f474c74ed4153616a52a0a5b26216df2951f27147935414829fc8299a989f2609cd4f4307f2f85b1f29513d7699a82ae47699a71478cd1da669827353a4dff1b)))
(br 143
(br 121
(k 9 15 0xf185936bd0e98790f4db140d6bd828b527ac5135809f2bd065314c112e60af4ee25cbd1ae7f0552c9c9f8a35690b24e28e7f015e8b52929fa94ad84f5e254a4e6725e7e2bb3360a34ad8979faf60ab92228785e96a973e423572c1035a5d7216a974dcfc3b8969827787a4e152771fc979fa960a4cc315364fd4b0f7488f07123d6ab927e49d1e49ceea551c7412b3126a8ea95e23149723aa5136475359885ac7438cd52e0ef1d52bc61e46c56eba4d6c6998794d64e57d5b8dcc4256c65053626e365186b26cfe1ac1b4715aa6d2f3f889331492668dc9499a375b3ba944394626cfe2369b1fcda1365f0d6b91c52f3f8293d16a52cb44a65a18a774e45a98b491c63a9ac3c316b29ea6b1129226b1b49ec24a5414c9515653538c15f2cd0c59497a19b29928c52f43b91ecd9a838b363a314669215ecd41dd9b1d858204a566c7429d8a4a99b352a22733d62c5df226ab501dd3b35acb144b44bcd52a51af4294ef1d8091d27ea2aba9389b28e3ab50b5a2a4a2343ca3c9e11f45329454d5250791d51eb9a0b3622eb)
(k 9 15 0x47482c24cd19a424c17fb1c93925444e9988e967876b1d82731722e5122b44b53f4463a92c054a424cd202334b9295e215d8ec14cd84ceca59cc5286794b013b64a2950188c9cd63051d424829e23c63aa51053b58252c9d1ea3091424ff14a075206823fe6a9f7cb34ce19a9b19a76bfd8e20aff172cf1364889f13e670e2c766be41fe1a84866c54cf82882a443391ecd7cd4cc633425a9aa3cc766be46397223d9b050918a88f3e59b09063478b94f8f93b8cd1dd8eff998630cd3a4b74d866a454f531fe7c8f942531879dc768ed6786b1da5e99a9b8a8997c8b942476bfd829f398950952355aa511e5284a9dc38a3df2cd1e23060ab90b94f8ed3352763885bb43057a66c14f947a45471b031a3c335f28094c2f602c10c515a47cd60325242848b111ecd7cc6c6694e19b1d40412e4acd56aad29858ad4cd16a56d9a4319a101a0cd56a5347c46661114d488c355a974fc4c95a9f2221322d582734fa9c5696a6689a9f288ad4869dab1119475117fa1a7cb34c68f0ad66852c949e99b1107cb35fead5a94b21d216082e488a834b569e44c935568b588a54869112b5fe2d4992b5f2cd3187c92180b04e677a182e5db0b24a4aa6e38be448911568b58ec24102b92956b0116a5e840ad4a5125254ad5cbb61624abd10b5a97a52c76122234311d88c9d357c85cab413b3547502b524a3063aa523a4e66a2064abd809dd46eb))
(br 83
(k 9 13 0x314434cf29ab47cb04305f284a3c33460c8419b35569831909d3066a888ed475e22f4ad4745696b1184c96870f2324f4cd11d4d59b19a198216a8699b4388bfc4752e75856c39d0d3152c749898a14ae98ec64528ad2f443b166217a78a234375c961ef31363e505116ff232eb998315d28b116ad20a66a4526213254c44250f92bade62b2ad4745899af91598e99a399270522226b25476120f94f9ce0af39b8911f2cd105609055c9fe7f0669dca6eb22e679fe3fd220cd86a647f98a67a62e9878cf3ac3a5fe3160ac112a66be53e73a1c6c79921749113cc74c853149536223214c51d08b2754a44452c759b25628a523a588c524ca592ab458c443151556922e92225ea3a4749182b048ea6260bce32222c5122e9304439d62f925444fead15b1b19a3a6121226697e7e14a6695b117fadc31519369193c8a53fceb3f88299ab7465221fe023e44951166c544451649612a53ac62b05068f0c509e75a3c4a612315d67f9287c9830982bce6e0f290c74529fe242a566887c85da4a60ae91fe7588314aad5159a3144ea94276222955acd8e874a44528a55ea3ac182c643fd0f1ff3f5b9d23150119a4ea0e223b498c441d69fa6d4b3c93166c747f8b59f99f2956c3448929568489c4eb8e8304e33b21215b0960a1ceb478c13341c5831d23a1e623310ad3b5363b4cd8e838ad622eb878b530475a759e23a474f34254a20b097c9d76f151988ed4751175c3c4051d2b6223a4529da88ab50e47466c45d73f3fc968703)
(br 77
(k 9 15 0x1430cd8e8b13363288881294ed19b1192c3c0e731a3ab62628eba4398f1335d725a1bcc67a2a19b113a53e33480c44e99f9013a4889d292d4cf30b1484cd8c84f8cf3bc75d20e98ea129898498b343b9ce4b43879152b5112dc4058a1fec5868a51ff317688756892bb59b43639253cc47466c655a2d4cd88827ce67915e1cd3e953364b4375c2c5e921255da3c509668cd8283c8f95888f668cd829c46696e2c4cd4151e1fd5ab98688798e4fbb48ea1ef112a58be44fe3a475e266c164a13e89294cf13e5289f4499e95112679c5d24248a92a4556224d9af909f4fccfa18cd2451d49c144167e3e53ef39bc6c9f93211d4c5293aae55a48602484669db31748ad4755f0a51e5053363a88cfe4a23288a1b3119a86c745050b4466223aa515aed445d7258791d4148e84e9d4b70fe4bab6530d26294ba5fe10f98ae5194043e6be0f2eb87c951e24a31622951e5050cecd18a6686297b2541482a2252b35e61da7924ab11112964acd569fc1fd5a5b8ceff2363ac2c4cdacc6c809e43350536ab2afc264a8f9b8a0a73190f266c744c63af313f8c833c2e63111113b62a17d3922276c3e42e9067858c7216672f8879e46747c969f03)
(br 71
(k 9 15 0x51a94859fe798c181af4819114ab147f8a58587fa169528c5692ab175bb452821bfdd62e4a53ae06cd266938911829f8d89733c41972c181c1433e0607f3ab34c575857c6d0319a19b1128d6a62bace20759a9da33e0b1b0439d4568ea88ad6622b59f03075669115a9114d50b56bad730d21221ec12960a295f24350918267c145ebe4e245c4899a388cd43c3de60793361b271113b4c54391d444ed38c3dd64ec52c9c4a99aeb10533d6a182bd4899a2228ead4ed1dacd759c45a982306321dac138a1e0643c4254b0321228e36244a523a56c26073b14a849314261e4243b61ec181a1c2b31776abc0f3968a38ec456a62881c455a869daeb85c9429448be64e28c4b54a415830f182af85819c43b054a2961325122212a352c760611d60ab449e5a42c7149e4a8ead48e90e4ab15d7011fe9386092552c9c8a9273a54a24e8d2f51d60c15463a4809da24f25828ed475d2a511d2f6027488bc760a76b0476a0a74c555e2170914a7c9173314a445097cc9de63a48699a0a574c5d0d8e8cf2250d488c133d3f05146414a3489390a551c7449c355e24d9af90cd9888b11d74c5d4a315277cbce36304b13fc62a2ef916a15985c955b0923a2c4a39c828e3ab5314cd9292550c9cc5c3e5471b42cff56c3428e3a435159c8c111da591d436b30b92c0484a02f37591906d3a4cd3b6a28d91184c9433511253099281e5725899b257688728cb106d1d622cd86cc4236a517b0992be4b1a367f91149488d8d1b66919122528832b59ab784c5408752ab4849091d54abd92862a949eaf62a2328d2f60a21c92a2a7fba5dac121a314ad3341fcc59e95a66a943c982ed92bae0737)
(k 8 13 0x33d470d0fe67c0492c5c668cd9cbfc16e41582739387f96e8b99852b3428493b160ac15782c67219f5933686ad305d614a5ea1b0118292c154642484cfc4755e7fccdd30b22274925446aa1db0b9c8c715a19ac58893d4845cc15827499cb72f90d21b3919b1119a3355a1e505091264a5aab356e2f4cd2954725076c559a22a9297b0952ba4fe0cda1c342b61a62c448290d66adc449051db2119b1152ba5ff0319a9398e3350581866b14e9206314e98597e7e0e70920628cb5c164ea513f9382236552c9606cd21280bacfe20a6097b092e44ce227cb353ef3))))))))
(br 91
(br 121
(br 102
(k 8 11 0x21288cc4f946c8891146df32b44c85a0e46e262663e6364450b9fc7c9fc1cd6a32363e50513739a9f1195921095c451f3707fa29e24751e7126e949e21c49dc0d1f2583a268b13f838f789884a073710f63c4c9f91d81c1e760ff0326623a719dc1d134593349d034fd1308ea0aa39fc1e164a51d1038ea26f929ea0a7a2964a18ac74f44f94b259f852cdcc796c4440d1651447c9cc7969ee2e42fb1e7f0595a0c4ad0b23e9728e7e27e4fe232b44c19ca54fe0a0cf057cc7e363c4f942c92c24898b3a7f458fc4446e564fc92840d665b5b2569f94b458fc15ee27c3ba949723f3f27e5317242c4951d9fc7de21b4a53e4b64bd6e1e27f3717247cae069b)
(k 9 15 0x10f1117b8f30323246e22a508b7c9e313089c268a22c25e0e13e6b3987347c249b5a848933131e288887a2e269b62883a8cf744c28c8f8090744de36522644e135923e83be444cd64d91e62c454b2d0f94d853883ced1e8b11e78a6d4a1ee89a6c22e7a4465aa562889be45888549ae40db29444f97b8789b4f945a6c3dd0a3c4fe4d90b18f3744d16a5568f928c9ba9c20d469108f3fa063a4e642c74cdd134591326e8351a9446cd674873212812128f7b840a94f951a6c87a0623242bdd3641c42a9546b95ec9443e261fcc725dd22267f25d2644c74a26914583a4ea7ca2c974d8859e44b9ac39ba423c7d3c8d674a268b0d625dd29b107a2a4aa35e8919f2a7297070a3838a343d1b899f478a361cd033c91b8991f51a6d6a10b74a44899d29b62899a4e8f24e7312eb946c35831cd7119588b83c8443d17130e68c8ca2668b9b88b27e44d170b78ba424e9f2aa74cfe1642c7f8986b4dcb983885cfd364fc2e4f1859dc9b8fa8d4b1d04fb066e26ebd5386391b499073e54643d17133e88b49c838831cc41b1d831d226539461ee60cac839830b4188329d0721f1345a3444d274191f51af52225cc141c60a0c47d0751af57227e4de073b24e81a7e485ef2b1ee4de4e4de070b13f858639ae2627f0b1ae0e21649e36778fa8c29c8da3e6e29c8f31c7b98e9fcee56495194760e89a2d4a0851ef034097216b1d78cfc878e64250a44de281be423d37459463dd0f3982432ba2bdd0f0fb1b42887a7f1d1472d789370f79fcae06a52263de56172f71733f8fa5d3705))
(br 129
(br 77
(k 8 13 0x12566a3a4745ec9453c36630f23280a4a475017c83c99ab92172598a3c8290b1c47ba9e1a4a5d2ff27e15a80c567615ab110d519633f21b2f988ad0b15295b15434bd27f0584807528c355a5aac4868678a9e5fe46d114bc8321a27e6d92a449791e434dead66cdc4fcf7a298e17b0d3b47b8f75290d9fc15724a4a705aac6525ec545a8f258c3421af71727997bb66257d2f16b3f2be46d0d2e67e24ca7979e63a3e51118b1d08b5a9d225f1d444f210a5754b5aca5ef0d0e91e4b2a82f7988f77cbb4499694fdef057f8498b933cbc16c794988ccc4f97ba3c9490d53c3d9b2b11b15ca70f23397e5e29c2b48eb14ce9312b76bddfe31d292630d29e1f13)
(k 9 15 0x3e55b0910b46d5acd0ff7499a49d0982a0c23a8dbfd4e23aff236cd3e42e60ac147d0c1d2ad848b92431d8dc1c1d5059791d7f882a1a8a9159ca3b2f2722635757e3aff8dc4c214b53065e29c195da2360a5f48894c351d13f328a93abb49fc1572264ad07f9fa0c21af72fa7ea72524c8ea2aaa4d7c731e62a49df28f668f91117cb3418a53cfe5219a53cfe230d19a29d8a44ca75ac74aa90d28b29428a0a7f45554eaed18219b11122a79fc15ff2b04165e7b8986693714a5ec1cff3b27f0b418b92442263a48b354ea316274a76454bd414ad8489da44ad668ad7f852ab491539093340c1296328ad5c66880dbd4b25479151554054b253fcec888aab34ed414a574bfd06294cd242868ed295057490514b0b88bfc8291d080c566f3b52898a2b3b668a50e2295067d21a82a62a97fa3c97a0a4ed4a4ed3f4bd9a4744c50aaa94aed0d2669230d0a52c923057fa9e561e4a310d2768f2455a20c915ec24589d2454ed1153fcee6e2f51d90a940e61fe7737132714788f051c36767f419292f49f91d97ced4ecd8392943452c3c7ca2a2773752bfc76a1a82876a44cd388b523a769f4cd11d7fa9642770a55690548a1e334a514a592b4917fa9e268b))
(br 133
(k 9 15 0xf798a2b1120e898c5748af4ad1366c7449ccdaa8cd15f138abb43a43ec4dfe23d5e2bd8a0fe44d16ff11574abc2273186a4af756895cfd1566ca457a3a2be4a3a457c4e2a2268687331e3aff62874c9d13089c56a6ff226af768af4fc2fcc51566a644fd5e334b918258abe562bc23582b947831582af8991b44cb90755c8916291d5aabe0f0523e4f8bd0faa50fa38b34b99f8a7c75010ed29505638cd2e482a953f1f14a668cd4351b8e8f180c1cd62f50523a7691d3b57a49d1d82a94769728e93f1cd9b07082a964e2249120aa58fc4cee26476a520aacfe0f154cb34769373c532a514f14aaf45915267074f80cb1d52ba486973079fc1410940a2d5e294c107d52ae53ebd41a8c889138088d2f49f93228d7aa57892144c57ba490c0444ce9568a1d559a44d6a44ce918e51a643a51651af54af18e857bfc7499a5a93111d57cfd7af112b0de2fca67e4a451ceb1198bde1a17aa316a4a418e42d2e631156886a22996693b2654a48d7af7928e90ad4356217b5314ac789bfe2a1135e90a66c942264cbdd0a31d1b13ef792cc4a9a56256f74291345895bdccd63946a512b879375784cb358e518af89c55da256f743c8d92b7b98e3a52518f2b87a9415f1d23a5c9848505ec755ef10ce5192b4655ecda1cfc4ad2974c560a9b)
(k 9 14 0x20a84c7cff1fe12b829051e266c75f32f20a4e5f31f1da82a2a8e9159cbfccf1b0f98d93920a85455fe3b5055c91f789094b421a78ba63e634ad2e56ce90f14561aa70ed8685ecc5151fe78a954f2145c3c5a98a76a0a43d3916a62c046691d5a97af1ad85a98b010ea6688e9d56a6286b5ebc6463c4316730f1399786118acda386324e6f1b7c8431fe436028b1170f0ffad881a38912b5274b122568f995aa71b8aabc2c4f987a021ff113e58a0eaaf2527cc3d9a21e7f95f233e4975e842a4b0f7690f129869daff25248d7a435257cabe562bc4861aff45bdc3a897889f21e2758e8f992828be478a6e752662a43c88bdc8abe59a2224cc048a9218ebfc88bdc9488519c794cbe58a3351d19a9922a8eced4a4b46692f46be42658b1526ea582b1c19a2bd7af94166e424f92870d0a1a1b0566a454e19af91f249e0a17a9da0aa5112cd2e4d69f052c9e0a3b4cd538bd3b4f921266c1536918f8b9424cd0bd2d55e4154a4959a6b0ed0decd53a443fa7e0e66b4f9250e35b57c760e19a5297aaf046e1a8abe59a1f32545478c357a46c789258dbe4f726223685495f28ac35da1dc8b19ac70f98dc360a91098c35e27b8b54344354523f154cb3448af5f33919a5e88926caf5a8b946e0e33499a6eb54a48d99a3c54a992661e48b2bde21375f22a7d8daf5f23050726ee92b757182c7112529f2f104d98c9ba2eae63c549b8af7cccc5465e0fef91f30dafc6e0b1d1369d8639e2998e8a55a845cdcb93c496a4f0d0fac7829154dc7b92247d4a57bc482ae4919f209b96d5e2b0d5ec0626a3))))
(br 99
(br 125
(br 81
(k 7 13 0x93be4b10b9889f20d6f90971ee6a8890944c577ca345ca2ab156c3410b35b053e10648b051b05115415824d89f20c9d2b495578ad0ad9a92a82a7d72ed08376a0a889320657ca2b390f9aaa6a22c8321e2aad0f982bcd62cd12210f1156909445e6222277139ccb4152679cb348c8874d91344616ad8a8a915e4d2e49122e9f22242e2a21d174ee32ad76893a7d1121653cd61f4939ad3e46d2747bce0aa5)
(k 9 15 0x4ec89c54ed26e89a370509925442c9ba033352a3e22334c5748ed314cd8dabc3351e3b5d24e4850fb1533636b1084c54cd5790b7f8ff334c62028ace51115e7fc6e461325295e7f94d1b89ab476a0a6694a3b482a94b94289b92aed33466a1a2960a335daa94c89d254768952727566a6482a2618b134392d3b52a0ea9966aa43a88d828a512a829ec989d5da1ec8f66ae62219a9925b053b467a26af748f933c86a64a50a533e36ed11f888cd3a62aa18e933636631ee4559a3dc4cb3622748f716e863dccf8dc8c869da8a88da2aa53fc0c22b353a8ff33d1a19e7fc34339d28dc55322128dcd43f99f2d25a8dc554b1356a6c4d4678f72916266a26f986917172b10f626b0d4659ef7768992c4cd8a90911366be4234cf899ee1ee8d9a89a9fe971355cb3d624d52d1624399a62c9df30d1f21ef193d84adef0d1ef1967bb6862428abb505609133fc7f91584ac44b58a4b4ed4a87b4eabc478f61828d829050cf3da544fe0a7b9d5dab90ff8a899a1eb22e56233d090ea28aed4b59eb9024675a2d0d9eaf7b92d103a1c34cf89ab42b47ca2a8f588274754b8f6a925aa2a2aad4cb3622454445154cb343692d3e91b0511125b15669feed20a415da4149dbb59eaf1091f48d82905454ff76ac48899a4443d99f1976929163351365799b1115e93bb62aad74a0c2232d5289ac2458be40879fcb4fe29452d153547c459a12ecd08d848f925d9ab109f25d1a66ae48ca3690a1646c4ed1b214b4cd45a960af3))
(br 77
(k 9 13 0x21af708ab3d5af919e8ec143b4829dacd4c882a947bbb572132ed1da4cc8c9490d4ca0a938d867a749512a66a644392a1da9966aa4869da66ae622202a510152c7c66abc8eb3d46222444ed98a642150e66a94cf1093fd0e45446e62ed4a884c95ee444a52659b2308747d4a67a8d5b0b11b8a91d3b428a75888e94364646e2acd4c9053351d1da8ea0a4c8cd88cad01528cd12aed1da82866cc6228d146087a1cf747947257692582a95723fc98c448691146d0b98bb451c7424af724b0b8895142dda3fd4f9187bc95f246e2a991da4ac84cde2a28e3a0f7a7941a1a1c43a84439ee5192a955b0310d88a0a435055c882b3c4151d33ceaa97488d51891a2ac520acd01d5e323454f966abd3211d4563e67a8c1f60a4159a43d019687f1f63a995283de224d5157c9d486878c341d5e31d9188ebc43161a8ebfd2e18b0d129488f746dff357c8f967a347f9033de220c596c04f712aa2a4af1919257c83de8b0d2227cc959e19f233fe2a992067892e404f73c4a25087f9d88b1ee47515509fd3267840e823c4a221543250979039c99d431543a955b13)
(k 9 14 0x2a4a54c862a0aaf60c4c47449d1d76c95011374058242495c9e4b05528438f73abb4234a560c15724ad01424256c182c755e8f0a560886a0a3063b1b3b8668cd5897260cad06202a520c66892bb572203254754b4315222a8ea0b1b19b114948a9da82a3ac152876a0ac112a4754a3b53acf5ccad1f03086a0a4556252852c94ed43433d4b1da1cec424f9928f933e1a40c5299a57be42948ab353e2363b059bc6c67a1a8a9150cf80c754a2945291ac1828ed304cf10e277257691733e3aa5a1c2d1e0ed11aad48899528ad66be43b47d2354a3e51566927358a948c145894a1da82b048ea0acf11733e3a45d3b76a0aa5478b92c4c133c23aed9d99e3060aa535c2e3e15e67a0c678af7c94a15ef966ce43060a0fb0552c042659a4688d20a67c2c42e0a7752c747c9064548fbe5622350b1dd4a2344688d529ad9ead89a8c494cd84a0a458a92e4f93146791d7cab4446627cb348e89292e364761616d1b025d6e3b0b5191d414cd23b0b31462c6516a50cf43887294f60ba7b05d3da963a111474f6a5628a566d0d1e23a2360ab920a4c622cd23a8591d80846a5acd88845cdc46eb67b96c8ea4f0b82a948ea0a27cb14743051b055c8096a99fc14af9274cd3e48e9e17c99a7e7f1166a0e5643ccf182628b1668959053e6372f20a7f5288d86b82a959e9311a3fa161ac8ea860a43d8a3e442a94294fecd588c52c496a347891a3fa163c4a79ad8aa556a2c528829f31b1192354a6b978ad1070567a8e26f3)))
(br 103
(br 77
(k 9 15 0x142f7899e67f28c4794644c9728c26a7f8dbad5b151d67494646c8dbec419463a48dcae26f713951622212711d66a8abad5b0d0e93ed1b26e3a51af384887a36e928e27050ed758a510d7bbb45291b050399ee8d4360a858d846c9fbacf73ac3446e27050515d6757d8eb47bb6220a542a3a12b7ba1487a5d1b0579821622eb08588bdc25de71d11b7d8a192e79444b17592924a3ac45ef0d2722be3644c8da469f165496332b7bbb55ab910d91886c3e2643cf71ef132028588586bae4a1721fe1b1310d87889a5f2d297097da5c7d8b943626af0fb9185cc949cc354389bdc23f2512d35cd602849353b442c943f8433dd0a3dd2f4386bad5a02161b4380c8c86a123c53f80c7c26e8b9c88e922435068b92c2c3e6721f28d10d80cb5d67bc4d4621af713509941946a58ebc47ba12fb13a2525461b058784acaf2925a9d095cd51a4d65b0d7bc4dd227c7dbac589ee414fe57d0c2449f43e3e26a9f0853b8852c8ea4f9468624482a8e2166a9f7d9cc8695a4350a475d2454857dc8c1fc2cabdd23dc434deaf21a7f5689aa350542c4c7ca0a7883e64b372129fc7ca9c4d223dc92a2af956a8e36096a7626f743c9aa4a0ff35899138ec6cf927e28c42a4ab9759137bc042c256cb54a2b4e9a28ad1028dba66a22ca31ce4a10140a349ba26510a32542c248591f11f909ee74c2c7b91f75c066a4fd0b28c52a1ee98ebc4879ee4790f3984850af75c84dc51aca163614b1d78c15e6bd)
(br 117
(br 94
(k 8 12 0x13541d0e1aad1018f8b927626f321a789352367990143686730c139812b3578c05e66b8f8215153189a9dce71b7da7c4d6ce274be7d84bc344d60284ae4c141abc80901798af0f187a0680a1a8323a928ed81a1a809ce8621286a2645c6c4066af346a9c0e2f98d8f325f014093912e46ab61a096ab6869cc36ce11a45484456367889f86a027121a2556778c2e3e51c81d0c45d137c885c961222a7d80845c8b42ce493a172586cdd064043c61a80886ca525476074320246d3986a354ea3)
(k 9 15 0xfb88a3ca307ccdd46ad08f28eaa87d95a0e2251d594d455d2b4b91e53c444294e1a52f43135479064562607988a1d4ea356c343f841a7c23e5689a4e2244cb14944ad264f9621eca2a3ceb110a7898899ec7ba26938883ac4442a6b4358ab61a2ab1912aa92321d61a928fb4ad4388a3c0f3119592513b1189854c444fd1b4e66b197d88c91388a4deead76ae407351a03374194e20680a8d1e4248fa135913a27c935cc448da2244d1b9a847a4e4ef92264e885a067911a40d4aa347c755a12651c4c23ca7958a38f89aa749aabca70ad9aa8e26f907b5383da9e5629ca389c0c2949f46a86fb76b04101445e66b3ed3e0eb1122a455f623b0143485c46869f478f322286a3b432a54e23679a9c8d9e6222a947cac435158d8632a622fb4588d3cc27d2d2750d40856c351b350978f91e234795389789c749592f2563e2b5f6898a746be44e89f1d61a23e3a4ad1f12a5cbed130f7478f395a3e2e5f625e26719a9013ed1d2267bc35523dd1f44e17113d8435f24b50d88c4c56886ae65630435a1aad3ce2611f112b5f7351f680a1289853c0c97c05138e8f7214ad86a348688dc4e3a47443c3622a9498f32a6b3a1b0111246c7418e229a8f946878c744fc34e2445294348ebc6171f2224448186842c7192a5b1111a52c760215af94750d0f92964a8a8a58ec066e23b014444051d3199458e6b158fa3c88a1a4066a8e90d475522b43ccd31d46a9d46b5))
(br 81
(k 9 15 0x49c7894a84882ca50d3c64f0b20a42d055e892c2d05528ad84c6c609095e8a54140e6a58ea2a234a582b044747995792c26ce49d1d425d242454e4b2782af6168320a47493c251f5a92724f1d41427e4f095e852a3b3b8189f24e11ac11e64fad43c91a4f9e6bd39cdc20a84c7c4250593cdd7a9124a425058f90924e4963b059ba963620abd17b1d0b15688a90e39cdd6a102244739acdd7b092228aa0a44515415821e72525b015a91549424e817894b49e03354157a0699b9828312d4255749e6f018ea96168f0f3358a9c5616495153b636216f12332523685c54ed9d8ad27440d1ebd1378589d818234fa47b04b58da963a2070d1e6b511da593b05eced070d81a3428b035ec66123b4ad474414eda285a9c63b4320a9da131924a868838a90d20e3b0b57c1c4645a9195ebcc48c6e12414748bd2b61b354655ea72363e4869daf722a1fd7d2348493b195e8ed4951560c0c41d053e57a08d13b199daf6067b1024e90d455055890520a92c9d7b0b419192a5170a9466062069da596c2755e406067b46d4e2b4569da5ea4452d271c50b56abc12742cfb015a9033dcf325a7bc057a811395e91d5a87bd0c5ac9d0b56880ad4ad57c342f4b58e9e62147f14a8d13b3e51a5b11a428922be1a7156c6cd713)
(k 9 15 0xa91831953876a3aad23a82a94a183fa3e564760e236853044e90ead89ad41c4a94651386911769138292f49492d0c445253dc4c286b58e9db07a5905474a70a52d4798ec1c829da54492d7e3b138d84ec445a89d2d6230d11e44c46d2d5a3054a0d6ad3048f5ac740be35d2e3a2565255622ed0a714f1b42821636a9478ed235830595ae5270303b54ac107f88982b97b9092947694ac12f426b0da19820fb053b622b94b8998e30708cbb572ad0a1a94bd829dac114a22a99a960a769194b49ac85095eba55e46c9da3d051058390b88ad4bd23285b0482874a7d6211e838738da7d6a08f8da7d7b092728082d4e29f404e60bd38c64a9298608e30741abd1611a8ca948291376abc4de2257860ce5010f94395ead8982b66e89a027f11b39a268d84ad4267351332eaa6222b48dcd43a87b9d55a429355ac461a2a438a327d10b0d0ea17d8283a360a44d0d26a7bc64c126681c1c398fe8c895133a29d55311046bdd05a293589c6ddab949bec4985d44d524b846cd642dd273087a4e85ba50653a7424d1ab9608458fb398732328ea2e6e226938da942061221493a3c9ba2d4ab112e4748525c93528539ec0c1afa6a9f3a8fb1f6c11f68da14be9346ae60a2067bae44f881a75264b903226975cc755a07d4bc4c4f91e53c248283ec151d4f89da266b0fa46c152eb90a78e90725a4bbec4051aa784a2c44449d1b055c91b11aa741c0e7054691b9abee121fd010b93385d3fcac81a36a741e3a49c35bdc1f6571b89a4d6a44cb91729f0975ca9c3f849e6f0b3ece653889a4eb91fd2e8311e073419194d51e9f08127632a78491911e415070b52a2d7af3))))
(br 125
(br 73
(k 9 12 0x1073ae22569d44b60f0507583a22446aa0eb51994759c91720e4bca426b19759d55aed2321f61645c2eca4479d55a23c3fa7a49d2b4065a9582905172419153e95a7f76b042b6525ca1a435154151e1d48a92d60ca474c148e0eac110580a8c7498295182b922e41c93be51595a3c349153a834c9df2ad3f856ca422647c3622569d474c1536b508a8757c84dbe5154cc6c46d4a7c8999fa2b1111952a2ae99588726b1726443a0c4553242cb923d3522a9fa6e22759c884a32a50ea4c85acf4da1d4a2a6a714b8969fd4a2a48f3fc38c6e2b1126a939364553538be55acd27a66a52434cd3a9151ff3f828516227ca0a7183894c5495c44439158ba9449dfe8da0e8ac15d211b8ba533d09194cb44dd3d2372d939217fc1582236237418a8ff80a9428a89d2c4eccece459453a87522a6925a4b4a27166c444365e1447589889ccd3949c9cc550e4351545d1b66be55ac5)
(k 9 15 0x7b97d1318a4c8c55e94c5e8a51392b54acd0e2bd8c8ad5485ec6d8a11562b044aab5010c56090b31485a55015691c54856b346095abd8c8a523683af58a539190d33462a444c8a52f583012364bc4c97b6726b3729ab6268b0b12f466a667e2f5d61ee0e25ccbc8da1695172f75eab466a66463a480a6422d7aad89a6c6698a4ed4a4dc953a84160e609d2c54f85a98b1180866a642d53e4ad33113a536731194342965a9ac257a9c8ad13a266ff3db144cdfe5688f08f3aab59aa512b66ac6221d4ed414266718c91585af4968d6294fe4e5210bdb1cb61646458aa48297a7199b360e314a198b050b93abb496847cf44ece72144e2a49c9da2f0b7690b49c6f4260aa50ed21305a1884c1616bd608889153fd2782b14b1121769194453526b156291546448519425fe4851942676511199fa4e87669154cc9e9db2782a944642249f29687273590926b27859350b22966a551c49a90552b1666bd74a0c121465d2cd5291530490a4ee95e88a9154cb34b519a3362e24e8ca16cd41a967221642ddaa50c293a2a4151924f0d1278dc56aabd4888bc54cd095296127c9197681854b099a9454d61a13545c6e2abd5688287d2756aa51234d67e8b89a98447c9e5ebd80842e5a8112d4092d4a8810d240a0e0aa52b4ed1d241e1a24e7d0d695145456469a9c6364eaf443511414529f32726e86c2cfa3e505445350c182a22814aad488888ad61a435355e895233357691141cc182ae53ea3))
(br 117
(k 9 15 0x2f66a49c6c3fe7288a37190938da2e87c9492a028685ec241ed4b1918256a3a4c9214951d5ec042b4a35ec354e07523292bb572ad0b586ac49911d569462b4a386828d7286c05093b64abd4dd0c5e85ec245ec05823048b9331b498f9425194045a87f5ec35462c46308bc2d4aa310d9c8c58e88aa328ebfd1b31897a4b1d1f22d61b398ba4d1e2c4918c64e49cc3440c9546bd21a994d8a5080a1286a2e85c957aa314a4950d5eab4294bd84a02c141cdc3dcb14783dd7aa73d83fcf75eab4994d84ecf6a526450cc53d90d1ec3dd5b234daf4a61624c9153c44aab57a9b319151fe7c9eead1f2808ea455114dad48895a0754795a9b5ac3480847c5df2c54987ba947c94a3c48ea1a9cbfd7aad202c1445072b06b2167d4356a23a80ad43e63a20c7c9e2919c8f14548a94a9ace602bd5189b08aa6d235328d323b41d53685ad41f288a6a755ac34274f17cb1452de2a52644d60284826df2c58d81e66b0926b015c93926d0b23b4310b10b35a965ac5788789253cd1c28af1a1c8c92bb42465a3ccd61abd5688ea9442d26b52161ae6a7ca02bd0bd9a8b985bb4272937cb15831310b52a2224c23d262048f51a963a8a83ac44b18688328cb112a495453aa4c3092585b05da4351d11749856c5488c3451a271d35c2d6a47428e1a6121a76ce486bc48e91d4a61a711133588aa3aa524aed518ed15596bc440c5451e430d41c2d7a1138e94c8a9137895a40486d0c809e3133daf48a915436522424b8ea4d8b07)
(br 133
(k 9 16 0x959d48aca59aad12966ba4769055cb043b5d24c8992b44c91d8ba0ae952882a52e98a823ac5829da811da8abfc829dab960c4c3b58245476b06a62028ea948ec54569da414e98eb062e3c4b13a4f722a0db2d475830595a3c3b50d4860a2b50d3b5fe4548296a62cb4ed898a5a2b1348462ba45a84b62973058ec1c8e894ad4a517a9117a52ab5168b882a7c5e8f152ab50116a5ea0256c4c4fcf6569252553ecd093948b586a371d8388a88160af44e9e2a519a829625e874af58221d172f460c145e8bd82ba54b3720a41562528a51da870655894b0566852a4b392aa86c549dbc4b0a7227494a7281aab357b074185897b151da569174dd7ac11258b85ea0a8b1598ec5e6ea50435259c9e28a8d6813b48aac48aaa68ba967620ab52944e5154094abd8ec1d1ea30ea4953223ae95e866ab449962669331120a5eba482a8e7e0f14359aad2c49294f44cf718a4abc55abd24a4352566a66463a525132568bd51cdd2b10d9284c9035774c4e2a9b)
(k 8 15 0x304a50bd8a8bd608b5334b10c6bd7c8f73e50545d4b37109436469f9052244357af99ba6c4c9053e57a4887121a435f2bd56a9c86a0a7695a2963a1e266a1a8e91d3360a71a189dbb47489f66af44899b058cc1c8ca3619af90f13e57a9113a5a93220a915e94b1d0f93894a1f2789c57aad0b5829323c54a14a7ca0f1709591a6a4e51541d026322d7b01358839f2bd2443e4e221a38a2c74a557aad0b58689a9fc83a2a811324e93541d15409ec8b5ec054e12737af45e87f52cec3c54a194f12057a8b167389ed061d4828789d4ed56c542d4c556be49c9d2b12729290d4062a4943ece5f24bc7f943435722548ea86869d4c578c8ca090d315e2f91fe7898a86c555a1f4812747fa25d2bd10d919f225448be5e246d0d8a8f14340c7430ce56c95e3234549ca364e4a2c6cfa1d61af966a653713))))))))))
(br 98
(br 125
(br 87
(br 121
(k 9 14 0x8dbf4254cd7e8e9156cd96c443a4cd408953a4cd55c5488899d3e2a526528dc14889014454a9182ae66cd133a7a2e2a12da7c4466c55019f919254516668dc448dba42c32746e7f05102558ad49e37154fcd41832729f335ca3649d452369342dd20b6cfe5249e370511b8294ae90a58aa0a4fc712e622cd54883ccc08f0b52d148a91522a9360ca44462a4454a24d831b4acac334a59288194891cd6020cd2f94f3d152419d2898499774f4a99b2d888255274f48c4ab044492a66c4491912c904ad14cd888cd29c44aac4194e81aca95fa0954997c45a9c2352b2911614546a54a2b35261174553906812ce514cd49cbe2548b1165f20e9eab8ac5c4d52d515025064a49d252272d8091946c8ca02a0a55fa49d1b41c20e168dcfe0a1ec711741c52a7313fa095f4fd1345c6c448f24a822d13412e8e2ab8aaf4488cd52853e670511ae914acd2f840511414c33f10546b044166685a94388be254e9a2a2623423cce9f15042eb2a13f5054454acd45888ba49507f82c9ca7c4c8293f88893a66654ad4f8ab355605d3355641511469fc0cd9aa34bd8a8e914f46b3622232a7c548c871a7b060b3341b1c28b2583846cf4cd88824cbf250fe24b4b49c4d059382aaad8999b352b289c9489925939491c59b058d84ad1b5f19b3f12b2912b8d9334a69e4ae4e7309511713414fa25493c15134688d4467a24c9b20d1119c419125d11a7166a0495a7e4469e204a5444f660844d3da2a34bd38899a57111c59aab20a106ad4388d66b1e2af9)
(br 96
(k 8 12 0x27a8a9d2244b98294e9314a444e9414ce414fda1a0c20526838a2a4e3641488aac82a228d1053aa02418ab5da96428b13d958818b85da97113a880c5c5c85c9d45da5cae0a177151265d8959d697111762569320cbb5cc151a20abb053205113a93746c49bfe0b2b12641c5d4a951219d89320e2e13b7ea42733fe824f4f74849087fcb4ea075a2a4e2f4b888ff12a15681359cc2991b939417fa4c3dd0237a0c1fa96ae52641c5c7f829906a513b29a0e50ebab946826ae483bfe5b2182a7c445054693b415135283dc144562282a3506284a511544505399068d55b1c22c830733aa4cfa4a5390bb20a9f254a71546889a4c89c555a13b83a0a73117416d697a0e811114e54a46aae7af9)
(br 86
(k 8 13 0x17a7ca2c888d62f537370c92f51614a8b27cbd358bd4dc945ea9c97c044bc5294f1b458bd4dc4c434f910e8ba948d91386b25163fd3e1154399a89a958e45443523251f21d75186a2a7112f46ce9458f74dc4c3ae86639357fc057a531f23dc87548873dc8891174bfc649f29d4f8a1c34869fa405d2655e8f7266f922a456227ca348aa2674af58e831d6839118d88999b113261a22f113a53e10e669350cd28c6d152e91313f32b34eb1110ec95490d11522b117f92f8687fa27111c6368721a28315496371711338ca5f293)
(br 116
(k 9 14 0x4fc95987071231523290a2a1ee5a20c8a9229330cda1771566cd448a424867a0734e5068118e918a9012024650661cfc4f961348812c32b668c74884fd3334aae03159aa344b5158b9156388a9b4cd9a8c325220e2f2d2429593d4b5158b9f44b9569d04ba2aab95b35024f53526abb08aa4c8aaad9b2b2e92b31d172564fcf49f8b94b99b3509520d9b1546c4439906455566192611580a544552627244c5506818b89124c4550749a0441d1549d765d548ff2acbb22a839cc93a0c9391b8a91b83a4d3e4cc27d014a9224cd1b1563c146191514199c6506119445073d222cd24e14e369f9a88da4c831073b28280a22ab1262992741937404835492b05958bbb344fa3683cf44193f2ec41a869f4385955c442ec8c9069f9e89f468832ed9b359085594c8da4c4a86b40b0c156a9204ce29a0e2ea5127858a524e42e7e3da06324fe424847323249e16834f86b3dd33121529cc35b0c9993349d3f85a0e560ff9088317d03191fe93a7f0b1124854b1b12161c1d76173351273fd073f1274866a92a9602bd)
(k 9 17 0x226c920a27a4ce0aff9a86d1727d1339fa469d90a7c53e0a7ba7a193331129f4e99a4549699a9ec8e4241443a0b2d1063254f3d3367e2e4539742acff4194e5cb3656a925eb1a9608b89a5ef746eb69192324221e4621ec666a0c3a95982a4c335564ac9132552c39fc34418cd3a94f4f48943866cad1b11a9e88366ccd56f905294e86224912949d234cd998cd9184e91a66ccd06c70cd888b98297a4a5110a75497b059592914e9289f5cc44bd0ff4fc16420c953cf505087274bda2c95f20eb948933a97b2b17a24e0a9f2222e2aca4e0a91236a5b261a2f499a2c5e9113fd3ebb11143443be576434f94153e649cc1ad2221c8d10e815d97a64840aec235772188a0a27aa2aeca2c6c4b8a143ce5f2c3121948bb27ea9bacc98691710d2e4ff5dcfc9ea5690ccc06b7fcb4a2c34ea8bd2e223fc8693a46d15f222c8da7c998a9759bc7589112d8885390a7dff4b82a4ce30712f41c53e2e45e0ebb4ad0224cc315653246075a7c8d2f4b9130d2c214cc324e9f174ac55b1e2210717095619272b05594e7e46e2a83a7c41b1e0a3dc4f89340c5c458da489130d1eea9648acaa28917680a532310629c55075e8529924459a82a0c97a0a66a4c94a2282b0c3354a33622186499bc9b25449a7e0b2b095139404c993a365f1768d94d26222aca04c9222aca9437c15060fe5f20c20e9e58cbe83a0587171338a89b8d8838b8c39789b13637a0cc32ee0abd115398bd41b1cce3dc40a36445730504194f113250e6689312253b0c8593683828f71115cc1488b3656a910248d2f0a94399b3f888359ef3b1d42a4b28764c341c53e13382d547bd8d224bcf76484894b053de564352f3de02bd0a539a4641b1cf6fd)))))
(br 99
(k 9 15 0x414831e623715436b227c41a660a0f382a7c4cab5d2bb14f828fd2b44a90ed510f1b202aca0af35d915405210734c85f1fd821fde705558ab26c40e4aad03ece4958a9394b50382b04d511520b1939a06fd1193060a4643060b1545bce76a50915697a0f3a7a94798fead45829ab4455aa569e74f1aa79856c6e3e3fa955622ad53a44c9562b54a7f0ad15a6a9d2678a8912b44c93956be6371f4dc4c7ea328891b4cc4e98327828e913a415fa14dd244505798a7c443f4a70560a7d060fd445057990574a7c21de6a55d810f2325b3f3dc448284a9ef235e911222829ed4afd1054467e2348faf646e94dae482818e7e9b889761118a9f21223a97c7f91a6c8a897889157cab48a8978290d3e55abb4c844cfe8b1611ee2219dfa22a889fd5a9b24a9c81ce2a890fe531fa256221cc671e64a9b4c843c955a14f9ac54a4c14f924aa7c45e6bb528bb22ae92222232d8abcc889277c88b8a9113e43395a79c56de7f0a0cb51b8a91127256c6df31f1362ecbe216222e95d97ca61fc829057e9d25f0fe4ccbf11419271f28285da674f8a89ba5a92d854f8897de73f55b348092d8698244d2b4fd150ce20aab4e95a66ccc8999a1529b12a898ad66aac3a8be66aed3244d8229627eab66d0d333dcb6224b51520a415138890544e2a9b29625c96c560abb6a9210ab3c92133cd499c1489855977119f98291cb5d220a5310e46496a253e6305f2e4c61d2bb919472b6269b20a454f9668ad4b44c92acd298449f2ad89aae36ff)
(br 97
(br 63
(k 9 14 0x53bcd011017b92b8d8cd5d93f79c448a94e454cd52ba41e4c95394152bf44d94e46c7ba7e7b8893f4a4c97e90129c8da5abb06b5dad40b56a26d4ec94c8236ab88a14809563dceb46d4e993bc349f8a70e6a597852aacce48c90a963614afd20a4054ae926e9ea5e5667f113692f2468ac6c8aa0229c8aa7eab9a88d94ba41e65264bf4a3a7a9b92397853a447499abb156679fc45030303aa6d72090c359280a642657680ba481844a6576515931127e8abcd6a257050f2812343ad7679a643ce2ac953880a4246e2e4fd1b82ba4a08c98892d809152233d11b3fd772d3364299236f352a54256ff829230bb4ae433f8689ed04485930d12b8f937058d89fc15157990126b15115338ab2e4ff9695150637057491708143ca41373f439eec941420253a04ab2762e4ad3f8dd05fa2563fe5abb40c26d152068ba56a5ac881174a544c6c4d63ef71367982eaae7a20c913cdfa2461a0c99ea1c52a549e89d649e65d3a68a0a54a8c92ecf496ba5fe2448319cf366cfe22a910d9f9014e93f0cebb13a33c0e2226d2b1929d17644d0a44e230d8d93f12a445364393b1b1524054a4ec9de6f9)
(br 75
(k 9 14 0x2f447d520bb90bfd7b0525a7b9224b5763de030d1f29687fcb6964645f1225dc344c91f438baa91225da54f911f27506488a93389921a559c576cd9f93f13b2f819170b9419233f17248935436032f12280c7def1105398ef650529414671d44459a47e0a91b188f9ff631299ea0a86cfc8b8cd2f4959fc552d5d890c150d75894cfc4a89d86cbe07070e24e84ed2ca0a5224541828a29ee832446699e233f548404834e8ce4e5eea924ea58873367e5055923e97c05ee818b89d25e4ac919f92f7bc461a20b3f2223c8a2c45014ecbe062ec4a6971f0954165648cfc959225d92d276032f0918c8a9a1b2f80bdd7afd0ea2a4ab408a94c97a11940cd44cca45da7a1225da04ab66c445c9ff0523290af67e08d1d42ee6aa590a5482a530311f20ebb90af4f21fe9faa44667e938bb90af45465e2ee7f0333828b354097b194844d52d48c44968ab14abd9ac05eee9)
(k 9 13 0x1f277079be55620e7cc7d0e1f31f12264bfd4e2ac8705a9fecd7c8a505f66cfcff54a4ccf1b0749bcce4fd5609fbf4cd5499c4f0fd4a505549bd2641c5e8913260e4f09d6484f48cfd4f0308297a0f6a964bf42ae6a5eba45a95219d5653c467e10eb507343aa445e2264864c44fd40532a7202bd919033a41ccee9919d4af70913250e3349153897a367fc150d0ce7fa3eab0f9325015a8c94bd52871228f90d8da9d3227f0d1530509132552870bd868718290548a9e0eeb07cc6c7e9e63e636ab8f8e926e5e23686a2255a14828ab88bcc52956e99f82f50554890cfd4ae93ccde0e99fa36a91f29f8fd44507112839f31b549c4435523c85f8d8b917286aa4ab9fa144be1a0819fb35f210638944979114567e4be1a07186cfe365f54a650e4bd073ac4545ebf63f630e927aa2c1e4241e2a79256335f22965e066be656737fc6c8888123487868871ac43c6c2895646c450a4f4cd0a99ec44485ff050878d8632527f9ae0f15097a1cca3890735c353233452932145030313282aa48da42bd74cfd4e1424c903043aa67a66c6cbf3f14a3a4fd549362a50f2f27e26e5e6f3fccebb)))
(br 93
(br 127
(k 8 13 0x60cad3e5ec148aa1a4ae0b6b04fd072b968c14fe4225a4a9f29727a4b4c190a0a9f29866cd53f2572d2a658e7a4f6569fc8496a0b3333c44908992f65a4b45297b2129888ccc4fe232d18220e7f2133ba41d67c983533985ecb4759f260c847ca4288cccc64644852d4cc364625aa91524f5f3110999f9f260c849685f9fc35272f24227ca79589f2427322a13d539054f53f119589f30466d455590829e233d7c98e660a51f67a60a5b219192d2531541412b2d88cacf925b0d07d3884c8f24b5834b4fc5454fb6aab334a92d435732149c1c306a62aacd4f67e12705107304c6a79593d3a5151270509931a9c908a5456a69fa1d521cc4498c1d26da88e6a75e89ecd410f3f9ec445e93588ba4918992ae822966a3062321060d4ce64544ca2507304c61832b4d52149c153e15b350c6264ad43b35f31b)
(k 9 16 0x23443436c95aa20d7aad0d5828d57493f43aa47e982748e913220583058da1a0c986a54e9202224c19290d2fc15aa9f1177e95a1f2811f3017993f7490b27b216087cab48fbf48293d90b042f9153e4fef35585f10374a0a2b5f27f22e7ca1ca08a1798a09f2954158274a7e364550120621d3f256aa94b18972950e354e98192f0a543c5dfa8684990f071d219d0ea554890c1cc112b8ba94529569723245c86cfe0e874a8d530433a324fd0d83a1c60c847e91141e5ae94f874a946a8c182882a85fa1057e97e063561a8111f8ca56950869fc876a8e93f54aa91fa52daa3cc14d22a0b547ea5ac18290574a7e4e40481c442550327daa4fe2274cd445c9f8884fc45d32d043aa5aa25b17529114fbf424e0e27e8727e2213f27a1c9f6ac369eb922a7e91b2ae2213246d4ae90a5409720672fcfd5629637110a7a04ab888ab74891c45059793f8d9114160e8b908872e479aac4e452d6455d05e614b417e8a5524b92660a22a4baac79a9622818b840c55210ab74cd44cc1453c9e20f633f8a52649faacbf118184b84390b3f55c450525e2c6818385f0ff0705f45a5e2299869071171103c89517d6b454ca042569ecfc58ccf1f8893f45c8ac9c4450e3bc7de6ab071569330d0ad132a7278ab29453a64bf1b7cb3486855c14908de4392b53c367e3e63e0cd4b64294c165e2f48fbe40ab21e86f924abd9fc355a505292430504398c82a4e7f0d8385ec7c1229520e879fc34afa5e184379269110d4655253a067f056a82e64224e2e4bca71be0705052c5e7a234ab82be582eb))
(k 9 15 0x8b999ee8d83fc6c2371511b3693a56be4ff034dc4c354f393880b54e94460640c8b25e7e07e9827c9de4e7312739a5e3e24303083548c12b5f28189ebe50579c9c22e364853581c4cfea50e64fcce0ce7b9115acfc234ce20a81096cae0a8d39b053e06d818fd54a9458d0649826dfa6ac14e981cfc20b274fb04fe4448185f9fa3e672063f9031aa7497e7e8fc042868d82840c15fa74882c651f21a74cd5aa4644b66681d3e229f4bae4749e610646d268199c266f945bcc889432369340cce21cfd3a4a7c44ea3a4a790f1141843c4488be55a21c24d337ca2de64f9f829636672567ba2a730f3077799ce36f91d27e8f74ce22978f88315a7ec9c82a1a4fe22f72221fb0d49495c467e1d28899cad8a9f303105153153e64ef33fb34608a3c15aa20ac122c335034999e72809471168195226450b561a4353d335f33926a335f2ad2790d11b3b91346d3640d1527a66be4cf3913660915435aa83183011038a8d5869274552546df2ad3f8ad40466a2660901226ad928cd2b636f98fbac49e1a7c90d7598226a416561729f909f24acad66cce220cd9592b405525eccdd22f43e4cd538f93f8a519af933cac335f2ad1f23f949304f939a7e36ff)))))
(br 131
(br 97
(br 94
(k 8 12 0x11e3388742b4c9f8678192121da697069a1f2b28278c6d1e21c3da5c674da741bdd65d8699dc2e4ee7b3ad2e4bc74a5e1c5226f0655d97d1613237c144b8dee91a680a1e5da1d36a909d699760f2f110f2b8d66f458bb3ac4597c7583cbc5767711f3d92174a6d2e40c9d34c48a020df538a9191960678a2c4aec64ea5d1ea507890f86a143d8ff35a75d626d2b10f959d6790964d9d63e4f69d4b848471869e2434f123ae94089920471215ff3f07b4c90a3291a43c6c909239490f8d8717881c4d73f7f9e576a708d2669d3d8f345879a2c975d84692e489ec4883dcad2ebb29838bac9721c11abb9f879496567b538951e29d0f6274f138a44d645495a0248d84404a9a46664e51513d38bc6564312b78bcd1eaf)
(br 124
(k 9 15 0x9c99b3310a9c8af78b4c48c3f53d336b733579332463f53d99d6da627f1d819ec3354e3349d47827a1e9312987a9c4ea3e0609d264859f88587a9c81a7287a3da612b3f05bcf65286c3c8299a8092a7710f89a024aa3c3c90a43c4ea3c964a4f623b2133532274d34fe0aa74b82561a78a4c3885d1e279335053da9c3f4cd99a1e8f07eb34f111e49ce6ae12acd3c67e3f4cd999ad5f2b07e9e4952269599e1e1e433552678190f264819e24153a4ba942751d81ad49f92919cde7f88519e1ea969a6c14a593ccee20279ccc2c9e73f2f91340c9e9fa66ccc338a93a93d475e73f37895c0c2dea5799fa668f34053b334784acf5050a92967a8ec4e1e1fa66ccc388ea6b23c99bcd5e8b21a0a92be1ac9438959929d0ff3b89d2648553c7642274af031a151e578af45c76264a5414e55909d5395b50aa31d8288710e13133a651eb511ea51364cadc43ce6a70a72cac2af66c6c29f4526c3ca16420e24b942951e3057e88514287a369527ea1c161a284509c486a5443a9c9192390a1a21de294892bc50d2064096f299f97d1f0873892a1e48753c3c28495a2a1a1ad332532b3cd024ade2af1424c94e4852a254a79fa4612e53a6666ff9e89b136528810ce8b4c97c4c9c44ca9c388f210f455aa559abb)
(br 134
(k 9 15 0x10f09516e4c89538cb50f48646bb1fe3355e698cd19a4b976ff9fa1f2b13651d59958b1d1d3f5dc0c389425d8469434fd7759438bb43c23577594a85da849923475908b52dcbb1d42dca74885f1ad763aa659aeb0972bc43b4c29d9b034892d0cd8b90ef12521aca7a7e5f4cc0d771105093a854084ea9e060ea959165d8bb13aa735c0e5e0e22e90a1ad6a810b929c9e2dc4ea9cd68d0713b91a9b89326d72750bb53a664215e288bb5088f25d6a8115e1c552750bb29e061441dea2b5285d69966c7469854a5caf132a70ea7b22e4caec5d9a6132a7819ae5e49481adc8197629d2e99908a1aec17717acc6d0e29c4bb4c266620e329266b3031fe25a9fa376126e62acaed2ac904aabcd3029d2e5dbfec222c3daeeb33f43e5608b23ea31d08f47caf4883dcfd77598d82e52653d4c3c4879c6573d045ce51e5449cd4d5f372c23fcb343242246b24e4a9244bba88ff0a938a4cb72c85396e910eebbb095114e2a5264596411751389d44a55123a95d64e29137cfdd705)
(br 129
(k 8 13 0x33a651709d92a2af30954ea2a495397eb244e99a14e5919cf30e2bb0e25b97610a592ed4e8d9e84d94e4ccf5d22d45b91e242b74cb3425c8f5a8811b45f5b84849f3953a362a2ec95ab29d2565dd8c339225da642555275325fb291a62553a29ca929434d4e3a49547a362a26cb514e22d1f1513622c9b12a8f7989122c950ee4da05774566819e7e47cac254a7959370f116334951ad3634c9d53bcc58c538b52fd150226c66a9ca97889726d72bb9ec4414ecd09d52a2cb244d011de4212f4fcbeb70bb2fa5c27eb72f8b737a6c8d8b9b18b538a3c274d63cd299794f8990f53e42a74083ad2e57c5ccbcee176995397453b35531d)
(k 9 16 0x46dfb4122a46dfac927a3362a22d1b7eca422c3fcf12e67abb99822dd32d116cd79c44758eb6685cbcc98a831b74c747993645843ae4ff5d9393fc4dc76364641c4de1c4ee53c75d7050296825dcb6020af79cf50f13279cb6222643aca5fa3244795f110cd46ca62a50499a3687cf427b1f99a1e7e887ae65a9711e9bc542be3625d727faee0a454264e996887a65fb4125a8a9fac921e8a875142cd7eca499a1e3362a96c44a8a8a46e261fe972bca7668b922cbb34caf46dd31d12e2bc1c5e243d726f4988f9bd361fe3fe665da3f6313f8ea4cee09338932734e45667243e825d53c15532b10514f2b10e53c55a621c9489d82a9dd61a69b2523a8ff82cac94a0aeb4b8808eb053a55e5047fc4495a2a4b4cd74ca44cc15764ccd314e47449c148eba43b87d53a652e578ff17253cfc3350553abcf72b099a0a5264a3a29c9382c6c8d8e94b92344c8eba40ef2d474c233a65a69b024d0ac99e8991729d12e53b360a25c931374052677132a78ebac828f10ba52d045c90f789ff111e3299e89520a8726c829de5a3fc53a1433a6e3abb54941078aed0e2ed331115e2d4ce879764c86728a66964bb46874cb4eb29057cdc5bca51b749371334580c74498d61e24ea4cbb95a3613a669be670545c844086311f53b4c12c95478a2ac28135abe5629c9314a8f095478c947526af8d8a925ca72bc3267a6692a8f12d33541408f3529254b592f10a94991f05758415528712a13c953ba5c4a88aa7a4bdfa8e93d02a70871ad02af5d854c443cceea508d1e2b52b6a91e2a53b93c9992680a3a7991d267015491d404f35297c809e61027135abc1d491474f340888a3a815a8f352a3d1717)))))
(br 105
(br 83
(k 9 15 0x10ebb1226b6ac5c3cd4a3cd294843593d5dc5daa950876aaa4809764f5e6f921a819212948d21a875d890a7a45dfa86a042e9aaa9a2ae42a5aa2561b4635dc351a1e6f91e63263610f175d83e67a7e9ce56950bb52d0e223031ab173e5e68b5290d0f94351a64ca4469927ca56f32427c8d586a1c354734a93d54a653731206235f24acf925880a0b2b1aa3248d789054f5031740c2753d64be4d635454a65034d921078ab62ea51018ba4215af19e9298a9173e60a8d45c4c468595289cd2c57a2b2b0be24ce957c6d022e42951659129978b9164bb26e7a22c9b18e26818188d8d6202a8a7b4b259764da0426d1a52a2e4224c4687124527058684e98c8b11b0e2bb4686b2ec8f3cd02af1262ed329b132515e6a57c81760abb3cc8d9764db241bd36990732be562be364da4d531d09eca5191271d8282367b2940494c551d0f19e9530595812e564050fb6c144c92645c764249411b4b4f5e65654b8e95b1509d3563a27a819cc162e23452d2149c749494b8bb541e254a4c54922d59f8812448d9cc161aeb)
(br 87
(k 8 12 0x1c464a3c8287527abb6a90516a2d60a8d20aa517644e8292b565624b051d6d586a543264242cb39d27d1012e4f626ceb42cdf3f0df2ba087b14c3d8d529c84324c649cae66a91213d890a1f3d3f6820bb43a0a79cf4fd998a2c3447c756a2741d45d4a96a8ea4c79a964af91d6172812551b3ad26122c90953acfe8d0953faeca61424e8a8a8ad5488714052681074cad4a4f4eb203456aa54d7171213d8d623c4b91e5d10178ab4358972ea46d50f64d895b54d66fa084e9227b0f68f05c8bb6ad9e422ec5c9ee7e23e565312e13ac94ac9112e4e9230137905404f9309ae6628a7590135976950d69d21a406961ae725da444aca68f0fa48d21324ea3d86a93a6b484de9b9287f15753e82516b21ab4158492a1b593094128b619e93927345a99ae2ebd)
(k 9 15 0x85a567485f1228f8981f4ee7b7f882cac3b8e26a933210be29c5d0d75aa41e3170c978af626264bd48878c5c17de280af50d75ab44749cc157a42c8b2f9030ff122f11657a6b13a7890b47a2e263248b0ff8288f5eccc9088f5e878c4e574145d2aa51033d92b23b211d6bda086a92b82aa4758f6bd9989329e2fc2c49bae2eb91214587c97a8792917354256734c8d53c62e7f13f45cd6874a8bd284a924a22cbea58e88e91aa11d243aa420a7d909258189729a95722d43f9332650ebd10e10e82a54a93e8955a85290e954cc8443c344f44a90e9ebf53221d6af97faec256427c9211139091598a257a4751112a73548bd484f91018ec0c1ff0154d7a0eea9908bb7c89544c89c7606990bd5683f17c875da2e9e22a3ce5a4552a4b51d7492d2744ec760a2029525a8eba4379270595aa44a83eb251d3a444cded51d299548d55cc8443e7a7ebe44295a6a844cff670cf0f3e5321e32320447a9430902974589521d1d3ac7c8ad3565713272485aab937af682484354c9568d55cc345293243be443882a94d55ca542ed2a82a42648c9478919921854a6b0615c9921854a953f923294c9438611727f19291274debd92890c3486953114744351d54c144163af91314451d81890c750510f118692a2630d5151d7ca34908378ef1d7c8ad47552202ff4aa644c61a21a8754896c050d4ab256a9b)))
(br 93
(br 129
(k 8 12 0xd54347891b0d6d52c8f10d68eb55e6a50fa5a8fd2863cc7488a3ab5b184b1ec9f1213e96a93a78d50f35293e7d10d94a3a4fad4be0f28d2954eb90f3528a522d6e1e2a510286a64fe2949da3446d0d4aa654e132f9484565330d0a1928a1144be811217c846cf52588bc43d8ce19cf38eae53ecd12f16a933b91522e4c9e52e27f251e3173f90f25219b0d8ecfd4eeb13e979d2668c93c89f22294a3a930beb72648eb256a4bd231721e45cb363a450f24ab244351d354ea5e93321a7879484a8a424ed2a4750d3cb264a9b)
(br 121
(k 7 11 0x21c954d95f2d2526a9731d1d23acaf23a8aa4a9b6a92d1371578af411a28a059a3357280857a9c438cd4f9ac6695f291163c8d62350e4c67ad58a89514a87145505d698c54a595b250254fea57595f2d1024452a2965a92b35e31723a2649566846abccda2887a9d252949ea4aaf2665a8718bb35e2f9)
(br 153
(k 9 13 0x454438d574cb4978b93fe233d1d26aa3f052c2495d6455fe0ca585aaaf1e2eb13eff29af43987729c9f5c92920a9f669d6444bd1726ac1466ca55e27ca0bf5014a41d4994a8999ec4452d3d88955949632a4adac695a0c15ff2b1d60eeeb2e65e0c69721e3e3c4d50fd43a0ab92365c9e2cd4f8469454098c32902584eb22280d15aa6b0a92f4ca12a9320a9f5c882a7daa5357c5c565e26a9054b49fa5af112a53b55d625282a348288daaaf4808754a852d84a7839a7d336d88cb42f8bd539412a24c8c7114acf5fe183052233d00f29329a555e17c4b94d4a5481d4a711355054fcb57201844f9cd2b2d7f83093f2d78c440be9996ca42e4ff4f92529d6e4cc159b2120a3f49dc95e22768bcf497bf4bd09e87a29291259e850cf5fa5ed155e132438bd21c994a84f94c7315e3c98d4f3d7f88b21c9928a9ea7c132ff9ea5482843bc67a29438a349909f298e685a2a9d9af9)
(br 145
(k 8 14 0xfd47496c041aaf19e8d52665a7ea54b919a3fe5a8ead47885ecbc95335faa713b1aa31abd2a5ec946694f14f78a54669fea72e67a173412525e895405334f968182511e5d2a70bda7c063b211512b64acb53e3341c55e4399b5b15e9545826e42ff334b95a8264879553e45d3c5ca3a0872653f1b22c79988bda2de54e3c64b0d1e27e8f12525ec84fda78a513d9086b7ebfc43a024aa6c45b353251480c74cd5a8ff09b98c34529fe2948798bf42157a1e532529217f838af55f4511b3fe431d28aa7b354e2369b236a52b280abe4af90870d5319fc609aa9f5c8539fc9f6687f21c6a91a631925e95a4f438a43456a9ad5f17)
(k 9 16 0x1295044cc7496a72a0c143b8a0abd164c5411055aa832d4fc2c25a9f5a932265058dc344c898ad5414a84a94a4cb354ef913e8087fcf5451fe66a7d2a474b91219e84fa665a7ea568207fa5532255927f2dc25a994152a20b115ca7d6a253211217fa647ca1a790c6294ff4ca545b94a25532cd53cac27c9da544ed3eb99594f20a9f9090d13f2110575cfc2bcf643e772b5390d17a5490b528816685ec2d3641490c35d73f20229486b34eb4a88fa1f3b1d67b53cac6aa1a434d51931b4d91b4359a9f4c826475c152b2b19b2119a2ddd70d19af921a4359a415729f5a89711f9d8967f11b3554a4351b669729f2be2e1324456ae90a09157305082a7d6a4154ea912d8792d2842665ac9a09114156a9514a439324f45a9332d4152a44480c742e4d58ec153f211524f8eb21c66a7d2a13264a5488a7d6a4ac82a7d4f0d132236fd52a3a1454aad43ca36a766be4e64451d0cd8dbe44159a58caf46e3b211aa2bd2a2bd1d5392d27d723f5f22e4eb90d04408a727d9a2348720a88a7d723244754e8127d5f1731d0c8284f682ff283050be5cc764224b1d868fd2647fad48ec95f20713f93f1d1414a51d414fe4fae441572af8b92d4750520a27caf3fe5a17d0116ab98ec8410ab95a8ff4ca4b0d11d2e53e57c5e16236868e71d1172d4eeb911d5a87ea1a954c92520ab54fa6c5c9294164a1c486c74b98babc8292a255324144c86782a5443475414a6b95abfe5610592c8420b254acac82817e7f055a92b4fd330d17220ab95781c5e21c61a7f3bc5dd693)))))
(br 87
(k 9 14 0x25282cac182754b51d458754a882a7c8b2fc84829055aa4b0d0654584850d22a81acc7545469053a57254cd612ab547c5c4a61a5e8d59083aa2c82a7c6a89f5aa4b0d13e4a9052564a1aa95b1cace612b2109590ca42a63b054990545482a2af107b649261e2d54a9252363250fa5d057b2b2821d28d1e254b54c9948d53a925354c95ec84495e220a66ce4ad8791d142309e3258dbe6269b066c451d24abd3d82a5aa7894d162232d4a51d495361d3451d2d511d2f68a496526ac54a5846926955a8959294553bc44a51625315a2cce561e34547422ae9254bf0b14e4453d1d266a2a8d9491e28aa7c55aa08d89cb44a94e0a746c4446b54bd38a174578a2e2e2725499a9b0e654a2c668bd11192cf4cda2ccc2da66ca60a0f64d9f449a2ca2a9e7a5143e8f649d2e4af17cbcc4653d8286a927058e915474504a749c141e28b798c61e32924b0549a565625229e0a9306ac4ca74ccf629d26a92826aa5282a3a10ed5475292c92d474ea8b908f123a569e65d1e63c54e29a343c5e6a50e25491e1928ea3c649c5023245055a5151b154b5e21531d1e21949714e47a350254ce60a938b835cac95a2a80ccc4ad224ec94a70d548835a44d58a91380837c4de235495bc5e68b09c9ab0515b52e56a1915a99ae825052106a992818ad4cf392a6d7a13b6a97a82a2e630a7829291e30592848c14469221c5031d8ba4e1aeb)
(k 8 13 0x5cc153e9722c2f4909f3134b8a99f24a4f190a2e1e10f89a2e369b0294829d29b9fa2d7a43c9ea3a8999a8b7cbcc11d53ae44e84ba056a539331349899296a70f13a51e0f33b53a943f899cdc9dc951e4a446ced4ecd28e1f36b99894c3d4f134588e9e427d32cd22c74a26116798e853a2d9ab5087a9cf243c79a2c43132a766c95370320a5294e35529267052c87333439a26a52a69b3a894cf420676336532512935453936813c848ca4d545c549093d05aa6525a2c05031d818cd16a4ec94272a8a056a53853c0d171d12153b54495313b91d908399dc81a2d9a990879cd6a4fc3ba64a723ab522d27058684b922a52069d29c3593f21905488a74e92e9b056bc480cbe662a72f242456a70f89a061399fc14f179a2d7aeb)))))
(br 137
(br 99
(br 77
(k 9 14 0x414f91f282adc5b8b75ea1423caf5e9013dd055bba47c816f5396a2b013e57a22a2f65b013e4f152ab42dca5809e282880a0ab78ab54404f94167210ef10a9cb57b0156825d6f1d25abd0b78ac15d229457c55ab4f046c55aa3a4d55e9150c2bd111789f28d1f24452f7887980a955a0d67ba168f1124062a2b5f2af0bd809f2829ef0f5ba2c8a94a3542dd1135512ab246bd295ee1d5110fa56b5495a1e0f28756a95e20f2458fab7828bd23c47caf41a3a5eadc819e214a8aa1d42ad7cc94819ee47d6e40e222228ebdc6aa230d7f85b9e42a65ae923a92a22f70c288c06461ff0d445124b4f740c43e824750fa8a221527519e73050f740e3a2a65b01528a799c7f27253d39a0c144c54197856d0636ff056a2cd330c062a0ff8da224461a4699aab1a68d90d33622a9081a4a794183cc748d334ceb72ba66a1a46e2a928cd88ab5f299)
(k 9 14 0x21e7bab456c543dd5af91222e5424cadc234872dabc454cd2756e143153048aadc2562a7caf47c982217192fa355e3dc78a228921e578f743cbf2330466be42457a4c94f46c555a1150b43c4edef4f0653f89d90c8c92dee85a3c3c4aec565e11556a1c808f17c86adc4f14062a6fa79ad4a8b1fe3051557860ae479a946f14aff22a6a90141582af35844abca50a53e697170c152c2c35616669723cd4a6f18208d79a0315304f95781d55ef1404c1529f4668f95487526288a02a952a651e930ad2f456a94d641452ab43c54ad55787c8752460aa510e52984216d55495a13a2dc954a6f08115a6f0f9609aa4ee4a3c55aa52d8af2a45eab4c67d07685880ab47ca224455aa52da651e17a809e23c501234faad047a1ec17c82750b47b060a11e85ab5e2a545b4c3ce2e7f8951f28ea247cc5c4a91261578891f244a6413136912d51f27fab4c199a1c8889922e2a1114cd3c44532ad7cb34749e61d26accc8b8a899a24f37c81763aa111d999168d60abd0629e2355a673cc1aa95998529e4a9439010f2ad4b94c474cd23632334af304529828725e9e304d54748323af344897569843f87ca0c445f2ad6684b55a7f1d288a0dfe9910679947878f3a7a2cbeab))
(br 97
(br 124
(k 9 13 0x9e9034da567f09d81878a74c945833992a114a64bc5a6504f157a3c4ac9b92892944959368194881ce44e53b2b8287b9ac9b4c9330af35d2c5784ec3caf9ccac9ca1e819257ba6cc62744eca49921ea78af9bc1457a9e479372545adc3085598c8b478991ec429327f1325586729e6e29d513c4a138892a1af10a2a14e9928f9588b19c27298c361e7f84a97b2b3fa1433a644585e9fc8b3a88b6486d14acd33a3d371b04ad3a7b5384f5fe8fa756e0f647d2c78cad5e1930d29c3267a3261aa90c99eabd0e256a715e2be5645a3e2e3dc26def0d13a459a647c9b7ba0c22e7a27aff4293d474cd4d99d32116578cd0b33d33ce52b047c9e1b010f61529d224852884291e6511eb5408674cc755711156276561168f1164d9372751504292d3653d7e567f8d8ab46c475352b93da393d3fa2e1e1574f4f48d9366309e9fd571714f4dcde4dcfe26ab5294be8b7b87b22eab22c273258b93545a2452cf6559173d057cf71b53cad5ef3)
(k 9 15 0x96abc2bd4a4ba3b01222749e60fe579aeb63cd56f725e34e222dc4bc46022dc6992e2455f1178864adc2ac9b0ab2996e3dd6e22977bc3412e57c85d225a972be2215629d93117b88d9d22bc9788cae0a1ee578969ef0d4bc444162e4d89734caf95ba60222aaf0ab7bc5de6950974560a456021e2e914a8f11f010af888ab74bdcf38b8748af88bdc1571d74c06421e27bc9423d925595f11136445e223e0b1b20246d0f829117bade1a8b20243482a663613653864a1cbef704bc35ee25dfe4352b80a64558872ae0221cab7b841a029d3360a908ad98c7bd9c8b8688dbfc53abe567b8889a92b88cb44b91617da657c7446cab9a852936ab2e51b8ebdc4ae5a204752ae6a3dd1b4852b8ebfc1a6f108b959f6ba0ff2b968ff2e51b8ec15d208dcd5ee87cc44ac95a6cfe3c55ea5236458459fcaf95c55e6a9091528f70a5a0923054053243c4c9fc95a9c2951514a91829154348acade28f8d890a5caf12e3c54b05095cb52e4cd164d52d57c0452a8e505238e845d3c9b80bddd2091829278090578a953121e8d91b4585d57c55e6bd08b17c9b5b89cc15d24d4a795195c344c9571d88882adc9920ae920a11654aae3a47433cad9b1127211140480c84f620290a6ccee99a93513b054464b775284bd168d96e444e95597c558548f2c93da36a7192193114290f3fc889fd324448b5b92f3fdd29b26a94848c6c48b4e222370d465114a9354343a93271458e926f1b5ea3e621929b253250f61e53626d16b70234ce80aae6a14e811228d94a0ae91361229b3f81fd363dcbcff5389147c6e2b03))
(br 105
(k 9 15 0x54c14f908fa64529328f54c4445c953e447a2d4ac11724852b45c4cc0c4153a78a2d4ae913222e819f59240d4a192f10a51f5e32f5eab44752b17aad528819f2997f90f494234ce8ea031711743ad48e94f80a1e8b0a545ab4be3e44ad525753d475f23e49592984818eb295f29921a7c90f43888c352b40d72b51f24de6a15d92a7288cd4752b54a8b47aac354889d26a95a3a4d537cd55211e56ad61a1f480939435e2ad0f615a8d8a9d6d55e8951e26aaf43c57a748eb6aa0c2046314a8aaacc211578a02bd3e8ab5aa3e561495053911af16abae2e24a86a7a8908d2ae564ad3d2d62292a3df2af1055486ac157a86925445f23a47bb541d50554878ab4d55e9f4294d54a8d523d7b250f955ad42367f5e86a9bd5299958991d211ed57baa44c9aabd1013c57a3261aad4585e94aad0529bdaa74d3c378ad2aeba990e93784ccc5014451eb50da29499324bd988a53262a2648f7cc96069b0d580880a64c13560a354f108d475d21564d50e46a2dab019090511178a02c9075c16569954892b549a9aa56860a063ae94446a8d560c04608d575c162e1ee4ade255c443c5928f0913ad1a64ab4879ee9188b8a89ca973545c9cc15d6d58691d13264cbc2b4e90db114693264cc4205322ac994dc544cb0420532116338291b05b60c144d95ae99d90f2b556a58191b2ac8894a4055646c222929f4c72b22d928f087428de4da643e887a1d561570f20c22e5e46e1e5952b05f2a7)
(br 85
(br 69
(k 8 13 0x4d60a80892b049ca4aad445f33319b030f73cd4a1826acd4404f99bbcdd615b030f956c6cf32f9013cc2c90679cf52b0f97b9d61d652c0c9cbe6dead539fc10d8d9e68c9a54e11b9a9e7472f8eb1f2c10d5a0a52829f2798d53cc7cab66a5f4389aa0630443ab5f2356425f07cd5c7cc6d824056e0b3216a91d505353e55a3e5e6a752c3c868ad7c86aa3b0327a949ab0d15af9428f97988c8714de7a43c5d1d4f3449a66a4742066a672330111236ab4f31397c8752b69640d1b1d288bde6a2a5393dde7372964cceb3de6a79c2d4a4141d70d8e9259a9174d622f70a52df11989358a9d703256568ad4dc719ca22f91d6444f97bbcd9a8f1e288a027c8c14466a404f92c8e916e52b55113e4809d2609333dc75c2d1f354191529f351d7174ac2269655cf7958f7a7be5e6af)
(br 129
(k 8 13 0x15a7f09b17d2e2b45e95a3e54246cf74dc94fe47479304335f288a3a8514a354e93c9ee23a8115a6d60cd43c9353e5ee15b3d4747bcd583171f21fe363c8f97b8810b66d60c951e611263f8d60893a95a5f1521fc973a95a8fa58eb106cd428549fd36991264d89b4b85699a5f0da9b3f90115a3fc6c20256c4662474cd7cbdc47572c147ad442a023e4c1444294da5b56888c75012222e94aad3f874c5456be4748a556a5c40972c1a78c1127112231d28683286789821b622ad7f8eb2143185b569d226d1526aa53ae4a791d69d0f9414da18c5f40b061ea7)
(br 139
(k 8 12 0x105183012226095af905bd4b3d7cbcc15b338f880ba4c1127223337cab4be183054047cb346090b9ca951e9710619a27b4b20ca752bccfe444890f340a22f9102c11114492e60ae43a5114b9117cb34475012b6961fde64186d20279932812da951ef711e7888eba4d58092d3dc299e23c4478a71196a25e616a8f20c4451d47bdcf36091123ac111e8e927928f79ebcdf2af1f208147d2e4a6a8671fc7c9aaaf0c107560dbe0a548c17ca3e723c41fc369828f9c88f92be55a11f2d02bd13398ea4a11ef7297399ebe5e6eb)
(k 9 15 0x4051eb515e75c844164a3dd4ebd0669fc4ea9e1e14f11225ee5782b51eb50af4d95b2575c343dc80a5caf749aa888d54444b91e3a501579ee5acd552080d2e224564aaf15a6ac3c929aa52c9ca5a972973188bdc8e95a4c9aa51d0f2a31d2b64aeb86875a2a52abc7b8f35787495a972be66610568a5749e6792761e10f82a02e94b8a57b8789eead75a9d7a3ac7b8891855f3910f4769ec10f70c2af9c88fbacaf8ec944b88ea4b4b0898eccd5e10626cc654c75017bc44494cd7b91f1124f7584dca424e972557bcc44666182799ff2913a60c7535878306731d49535759357bab5f36721e4c5ee808a7758e920a80a3c995483f95e8945429e229721e56880a3d6a23d3226a94c3d4eeb8684561e41636295ee1e2ad75a9d7a1ee19dd626cfe30444ad55f391d7011219c83acaba72a553cf58226e370f1d610a4393c7f8d93246d1524e7ba1e23dd68dcd56a052a9cff1b3ae4aad7cd4c828cd13766ad5f20cd7cad5fe294f919c5e8cd295f25b14b7c88f19dd2ff7b824e3622a7ca144caa4c14796c2955246df267879113dc808e97bd2c3c59a5cccc2e429d02a59c852c15d30f2961728f998a552e22ff4b8798cd5aa4a8f1253cdf2f7054a6d3253c3c24af92a5321eea908f66936f95a8929e6bd53d2c5285ebe536152a51529b4c8b91153e4ff54a6d6a22a52af44d94af953c6cfe254891f22a460a22f99aa3c88982831150f329a952a185155e95923a86a4df32511e25c79c552a0b2b7304929e688a6c4451a475828f7cad55f2b))))
(br 91
(k 9 15 0xaf15e4ba6c43d3605982a4d6a4154e1229b4cbac09182cac53c658214e7b14f1b8a82fad4a7368414da8f29c4f4ad97882ad4994794e9375806387a5f253cbac97078a23055a92f43cf7929b53703132274c115b1b3e8b529c8da659a21e46d5e9379886ad4a727a28436a74a795ca4608e240429d032b4ec142d53a2b51e630599588952c3e9660a19d324ade615aaf1535ac3c2c90b2f31a4dd62149d3dc971053cd113e8611f49d92abc4bd1b4295a40e222be4a50d3946d25948878678dcac9ca4b03828f73ad1b799b413b2f1b89d1e61e242b524285275ee2743e90440d254e9e44eb34ce4e47b9454ead52e2b43c9113ead4508c2275e3255798d36f912f12ea52744e8beaf29dd624418e1eeb1ee1539c9d32d10f405d29d1d2f7a0a5c3e46b3dc46cad3a4c27da086d246415d68aa448d9726192abd36bd0918a90f78a027b92329478a3715798799230507f9bc04649e64bd5a2730f538af4bd0f4dbc5d6354eb15e87bc423ae935537019092941446de24560223c4babdee12f0187a6c2bb3751d5e356be23c1e57a82a9e1eeb86864abc18d5f1b15e47bdc809e2214f18d88290486bde730f2be25282964c92b65e19256abc15cf1978413de730f4d88da730f5384cab4c947bac46cf1237373f8eb3dd1e4a4f123d5e4c498bc52987bcdf22950f21e9b0fa3f8c1136f9294eb87a9c4beba1d699388911e2f91324ccc6eb4ea3e068b)
(br 77
(k 8 12 0x3cc82903151e656bac4444ba423c62ae94a8ad45a341168f07578ab61a202ad26af354b245487b25445c85e212250a430d242f175880c34a987b53916a98ab543a89d234c61f4b52228d3251e1f4cd2369ca7478a7288a34514fa4693ac9798a92341e2754589ca3741494c6c956be48a9f23e64a3c5391f28ac95e6454f91fe2361b0103aa2c3d8c67d91937378a29d4969f592f15689cc049ebc412339828378919cc15e2eb0414df534893d0911f916538df534091b156a8f10819abdc7fa25d2bd)
(k 9 15 0x8f3543aa02183051d656951d2a922c23c47c05831705aa4c8b82889505f20819c9e317434788f149992f99284d51b0d0f145d92a913a45d25868a18d85065f1511e4994b2578be47ca1a80897a2d17246a778af55a2964754b11e11e9320d03398bc144991a5754b0a54788d40ce67a2969aa3d5af96089128445d2245d4339484456820a7409272b2a6abc5e7221a93a58246731743453a7212739a0cacdf05252a0a0a0a3abf3d45c3e420de8b20aa75e90510b4097b398bbc5aaeb22a758f10a740b04eb8b8475d6a754878a534b0ad949e245c8a911496827d22a78ad51e3c478ca6565b125568a09f42dad4a795c6c469254d55a22e8d0f246a9e5623c9d0fa53a0495bc67aeb7c8bd3e4529822aef17c8f13dcb72b0a530515958c18bc2c4957a1e3477c8f92f45e9397cd0525958f18bbad062574122a354c995a9c3c6562748fa089d2464a4548a95178cad4ebd28a4e9e227a44a04f10c69d2f86111a4e4adae9f49590231ad51e22a2349da285ad1d5722b5f8d879105e32b53be4f61ab1d334455926aab4529923ae5218252a2a64a9e362a5156a8a5c544794ea528eafbade32b12d788d54044ae0a9ea5af175848a02d5256f18aaf4889aa14f4b78911609d71713d538c94788d94864a9c89115a0a4aad8d815cfa5311a5e99b2b2242e97a468c93ecf42e94a46a4a334a59f67aad78be516f3)))))))
(br 143
(br 97
(br 124
(k 9 16 0xf7079202f73bbac4367ebb1d68f22e4384ed0d560f44b93655a0c8ea1a50d9abb4c90d11d99aac4a90e9d13a86956f73d93309799a751f1108319a82a9e5614e41a141072743ce64b9c556285762ecf72653612e7ba6c21a9b3f8955d8649e52f2b29820d3a4acf2970a52aaec418ab3ba46f73d89d49c4453b0f13a1e44aa74ab4bccd1efd1eea58f74d84cb34929e5055d88e9fa790fe4b831a6576cd13a336ea275fb0595adc12b3faae4e13d27a7eab8784ce7a79266939114167e771fa66ca5762748aa542554e528795093b3d22a3b854502ab2949d47b35d61dc42a6c4193f4da7420511438fe1324f1634c9fc2d6adac77d88a14eeab7bbcc648c9a98414cd4c93a58c3893d2a7320a7f95864d4c4352a49c718289d66cad1e3dc4fcbe21a8543aec324f3ac87921c95a985aa56567f4d8cd4142861a829fa75073334f77e8a93360af30b78282150f59335058689520aa17eaecef1b)
(k 9 15 0x2ec3cd56f70ab7b88f11d55ba52e3cd77010999a69795823e7297041a95e6f755897334875dbf434e5e888878089709b5da3687142cd7e8eb7b82ee37053dc969a67ba5c4891b4c96e7b84c83ddf52311325fb3f48c16af746d32eb3bc3480a0a2ee22405d23fc26577058d8fd404294d379aac48dfa1fa7779aeceb8b8fd0a72523a9329b2edfb2313f82c6ceb868e92371112d74c0429c8f8d90f889d30511b399a64b5d6f312e3a8975562225c5251139a960afd95a548683ac9b7bc76024560a14b058d8998998da545d256cd1764352a4350f01087cace2809214342e50d5dcfd2b3dc145589fa653623b3f20a55a3735434f6f788855c749a895cf5358892d3de3aff135968ab45d2b8ec042ad2e1733f5d8bb1fc96a5e562ada64fc914ae3705748bb25c88a3a7b88355cfc1ec949329b9fa2f2312e4165a223054ecac20aa7958829fe7f1b7e875a1c4467e1d2d33dcde4acfe9b23a7ea2a75a9c3de3a668f73ae023dd3f7e8a523617572444a4975573f829dde6a908ac15763dceb0aa96aee0213a156d347c0424e8f6997705928ff17647c163612f2b2631d24296a36bb177050959724cd572d4b92d5d9ef017485d87f34cbb26a96bad2a2edd20ab3bbadef011761dd2b52a2a2ac5da6e7f05798274e669a9487a9c4ea5c4792b53c6c23d4a13a97202f7539ec4a93a34d1e1d52b4052eab14a2a9a62a4a53b8952c6438e3512571b53aec07b3f90a4ec8da6295764ba0a2c68daedd248d0e0428fef38ecfd237ba6dfabd))
(br 105
(k 9 16 0x859fe5c97621ad5758939fe9110d6abacb93da5c435117b9d21aa4ca4b3f3060a21a7b12b6ac146a976e98e87ec2cad92a4ca0a7b20b1b7fa7c7ea363cc1254d5e73f4c52a4b9848d92ab55c82f64a255e7011014d64b0d75aac20a25a965685886b55d60bd52a647d3d87ea0a20b0b1fe7e8e93060b3b3d9114ac49eb30b24b3b79a953e152889faff2e44c8ff4148bbf676414e937a946aa1a3c54a1aa74aa5727f9ed76830996386a9923dd3331549315e8445ee46cc18296a9f43455af5fe1ec8d2f4c721a4356aab5c89589955aa47e956bd0f641474d04de4acfa414bd92a7c29e957e87b7b90b24a5b1228e9ee0ac752880880cccb59aaa49a8815ac35d68f21a3dce95492b4145dba53e1e682cad1b2ec29ed546e1a8d0c140aad722ec5dbcc8292b7ea547e83063616d1f3b828bb79a7d4a404468ab6ac35d6a71252d51e4753222b1d2e5aa17ab91fa970fd24ab93dcfc4f87d5e9331514e4c8c792a94824352f20a86b542658e4057afd2971113b48d3e264ab276a548d8e14b5b48ceb5ec948e94a49452a62a72d66a23a9ac051106f9fc15520f19fc141be7e75c04788eb0df3f809057af37b82ac82a964a24652bf532c73c8a52d4830a236c047ba0282cd452c84475117b88ea660209d9fced1d82aa4809014c882a02995492555972c77490106764a0b2f1054cc6c3ea1a3fe0a49602d51ee24ad50b546cd6020f152a2b3b82ba429daa26482cad4a4c480a63255ebf43b93e43c989d67727e6a2647f27c2757a355526f9f90114afd1931595bcd2a9b)
(br 93
(br 83
(k 8 14 0x484cd07b2b50e66866c34f945dfa87c8c569aaeb0b766a62355d64461a0eba1a1c9517a8eba6023ac2ae225bb35f282cfc98a7e2227ea5452b36c645cbd45420e2e32474d8c875ea942f51d80866a1e0b3f9990d17a86a3b010bd979d2ff12a19b5186a2efd9185eab4d575954869f219a9ebe55a0e7150992f62b2320a808ff7ccce5e21b014149993f4cd2175be64a1febd749e4465057e8fd3ac20afd95bfd2a1438ec14ff10595bf53e2ad1d13d55bac8e9faff7cb044ad0d7e852c84cd8284fa62a508d31899398992b50ecd7c8609f32b1214d67a95ccc2f4f91f2633fd4dff1b12a58cc9529d62f4455318d89ea0ab9475829f9a81fec6a52e488972873ae2e11b98a951d22a4cd154a8b19e4879ebadf2f3)
(br 77
(k 8 15 0x3ad0b2166721e9fa16b723a88a164acc70c7668a54aa0a222c78091b7c9cc809d6634c882c544c96ef95ad8c5b8fd3a61e404968a5828a5809f29920a7cad6c6494788997e9253f65b311aa74cfe16264455fe3544494a99829f3411fa829f3258dd4c1320c6b78ec167e4152525663a654a16e4ad32cd7c88098dd7431fa569aa2d5d218e7e9f286a1d3218ead28292af43790e63a665e434f9099639414957ae91e2265f2cd5bc8c4a9d219d9a2d44a9114552d1731d74a0b3f54885a02e92557a12b0f16a15b3f92bc413eb566c6df2f3)
(k 9 13 0x334959013f45ac2e626091b7c9cc80925828f924b055288090585a963a18d722dc4bc44a511752bf427ca55bc142dd6af966d0c3ea4a8ba3a1d2f122efd5cc8c9891166829a9474982b925e74c76024748ec5c52a3abd7e8608bd12a90aaca6a515a5b8399fb1b2dca094d56cd7c9113a4fd1565cb042998e5cc74cd82ccc5e897af5e21f253558f96090b6abac43a0a1e325749111259fc159a3a505080d050e6f20a7d549051054066692a9480bad7a2928092a92a9480bac37b35f212a3c50ea50a5445e2294c17eae42aca5888ab3c5f2cd0ab7cbae2ef30bd5294220ad51fe80a0ae95488d2f460a563a57aa50fd3a4ad43aa4fa234bd20a0cee92dd7aa50fd444ad43aa45e94219c7b1aa87548cd19ac71d67f99c3d8f933a1d5628482a44cd5b9841fa74a957a20afd20ad506752ba5526f998cd3acad081669d65b992a120a1fa812ad7a2acf17ca964a1aa7eae44395a2acb9608fd6aa947cbae2e08eb1dd24ac63c9e0a911525e85665a957e8ab828fd2adf2a510586911257056391126620656b72525599c95d0df2cd1113a43f511529f363958e93f6464147cbf48ea0ae915144882b1cf92ac4666ff095808cd7cbad3283)))
(br 85
(k 9 15 0xa533445d4a204a0a2f5b1c49566a5c7f89724aa566b1c152a54ca0c255014853224a7ec9c5ac3c4b6022a6797ea4ac798982731fe29420a675abe59a1f2ff14e5aae4989058a84793253d05f2cd3189b0ee4f94c25695528cd7c89527cf94da648289aa7d2b7f8ff0993bb35f2b51f21fe59958ff45488cc42659af94fa9ce61526394c959cc25b41445ee7ea0ab91117b895c45fa27c478e72b8288715a95a3c770ee478fd584ad4394c27cee2649529e56737cb343066a7c8f9aa8f95687c99c3e59a530f9388f94a9cca08f933a3c39a9e56ff99c6c2f4f91f2c13542f6021ec8f8688f7cc950624b0119a45dee6081dd5b019287b99aad8dbe6663fc29c8f3566b0f243012baac8429dca63544d4ff3bab54e23cad5a9330d0992d487a024195aa79f91d15a6096b3523b01135569330d26a8ebfceef9a1bac1e47309f448814045ac45f2f71f2548f22a5d24a87c97a54a54e987888a7c14e7724aa0a7c9542be4a97bcc53607f53af424f050733b8c213c959cd4ef78ebe44a8f747849cf795a3c475d27ba0a774caa41dc54a3c8321def17528c12d4829fa5396b1b1525ec3c4145a9531d958a75e84792c889fa878bbdd721595060a2d62208d30933119885acd62a9f20a20a88a654a222b5136998aaa444416ceea57bc5c23c54a0dee3982986147bde2e504a523a8a92982a7aa0a041ef3d46a83114c94f0b7272228726a88a6d6af96685acd43de024054ebd095a2a5a66a2b170779aa2a45c8a9158b9e67a4d48bcf52a2832513d5454a405031d0a09de03357b9410539ec5c206831566be5d6f3)
(k 6 10 0x9f17b0f1055ea5c4055a0cd7e9cc808797ec8d320bd7ec8e4ac724e8d941475057b9053a47489d7ba6d7a1eecd10f6689f18d1d10547541adb35ee9b7cbcceb)))))
(br 83
(br 134
(br 117
(k 8 13 0x11d40d1711a4c97b2b21e7f91d5583fcef1d4c97b430f913f819870595846923050a195be44fcff94887b35214c93f23a95bfd0f829dc4e91d3c91d909034ae0a7ba043ca42bda1adc08ec156f3f13f4cc8c47505a196f0f4d8991eef91ee3dd033caf55a07ca3e2e2be0a930cd9493f43e0ab71051e56ebd1ee485013c9214060a1545da547750a6657250ee4d92234d5a21e56c948e90548b0e8615b35474669318789356be48ea1f05ad8bd19af91a62dd8643caf23d270595c6c4aa420918d891486569308ed452187a374321e24e56d38284ae2e83242928ff95d0c8b88791e8195b4deed5)
(k 9 15 0x26a88a7c2166b0f0f77cc743c4f798ae44fe2282895d4d4321e937cb3452d5e2bc6aae4cd8792144490b54fd7f90519af915e15e66be4e72b20a98843932cd7cd0e363545ca630f16e2e5ab2111b4d8ad5788da659af90bd5696ef11325155e5c8f92659afd0d52ddfa0f93ca7e99262bd97bfe46bb1e22ed0f4c84caed6e129879934b087d0ea257aedfa13afd0ff888c97ecfc7f84a89966bf6c69faec8885ea543c5f2cd7eabc4c4ff414f94c8c93e5fa19af95bc3e5645c649fa7bcc42150e668c97e91d82cfc4fc43b26c243c7f4dbe47b9f23dd054889b64cdc829ee3dd054884392a7f3dd9210e66be43dc15775b1e2829057ccae36c315a64a3a136d5326764546a8f97ecee2e3f42e48798a2ad51fa204c96ad6e1e187151aa12ad5325fa829f30f0ad355360814bb5572f7958ad12ad512f618c3648956abf646193311aafd41420ac326eb630d2f41656f98db4c29f2f918bb4b90144497a229725e2dc4065e993cc8c234bd428694bc4bd1a649e444556f75688e992795b864a5417cee794ccc53626c1e536bb1290bd3c9ef315bd0c5444a8f3315e992fd1ee9882576b34aacbb9fc45fe2f49d92625d565ea14234ab2f6628f1fea79051e67e20488a35055d9ec2acee50e322226d1ee5620a794dadd7216e13a2149d13a36ab4d33f55c442456f050772b5561439894479415365da659a16e9b1931b09fa5ebb359374f06b4c96e222ab11e5bca505368994d4acaf4565324796f298a8c92ec7f923979fc648555dcfcf625e47aa3114bcad8703))
(br 116
(k 9 15 0x3f4f72b43f6869f2620e6a5a1c3c0c19aa7e86ff078a957a4754f7f87fcfd3509a97a637fd4c829fb438d817ad58ec04fd11d5493d476422dd1b5ebfe46bb2424847729f3f8ea2e22f0117b1d7b8475fe80a5c548ff5eaec8b9015ebde462f44daa43f5058ba445e905a1aee36c3043e3af704cc8e3b012370554848e3b019088ebf44bc6a9e25c95653a584554a8b172539dd3e2ed313114b1d8793341413f318dc448d91646d3f159a822d4a53da7311354f54a2bd4f8ab0c4054a2ac87a2d824062b1d8bbcc558cd30e364ecff172669fe9f13b91bce7a13f3b334c33fe3246c9aaac9acec44556cd3fd5a4d51111b9a96ebd0f15d87f05f9a9e5562ace6495362b498a433d21f199da949d9112949aa522d48d88cc4ee4fc5291a5ecc536b90bb26e2226a8d156999888c9e290cd455c454acd22214a6092eab8cbfe8649455c545c8c32e67a3c43ccee484c12067b19528c317234c8b4fc841e48b5598666937150793355645c651b35061917358b8b940531928a530c9b0f198a46bb9085da945dbfc5db0e32bd136809e63c4b9265760cd92cfc2b4cd22e6b311864d88b66c5557110ab22cb930e2e13aa53064a244c18c8c38ac169f03)
(br 128
(k 9 15 0x8ca46c31175791945deef30fd04db56431d9187f27d3f18291abe2e1373187aec5d9562ad5a466760793de4b314d860cd5112f5724845d9372f8ec0c476460ad5ec9426e4b05879194851d81bac1f2f77991711ef711d7cbcda617a7e95aab15b3b0fd2f556b9222569fa4be2a1327e8ab5697b3125e7bcee4a9b08f55936c38191d20a8eb04b709a9f2ab26456af6072523af375cdc22297bfc4545cc94fd43878c94d53f52a978d52f42f65f1d90c8d761ee771323f57b231fa3f57717618356427cc3c90890b54a7231825c82e506bb22c6bab8c10818ebf4578879da46d529c5da61ef1d4542be2a4cd1591cd415f2f8a91d7bbe4a5843a7c5c9bd760868722d5e2ac8b7bc5de611a569fa992f4f10ad2f64a88aac3cd112231517a4ec9556a50f39aa224957ab905e93a999289d889174647c89d7bc9497c55e645c9517626d2f2f7eb0c2648baba864788122de63048a9f3459785cb06421e7452e4ab7bc76074f0fd619351e71d8188b97a48d15578a92f61ec31327c8af30e2e354f13fc7f9757abb145529698e9724548e93a9913abd61c0e5e11af90eb5baf4649f25ec94ae97ad503ca46ff5d9033ad6e4dc75a74ab3fcb9608bb34dab1d908d50af3ade61ff0f6ad743ce2a30ceb92af418655a968228b196aa22fd4a8698af799d7350d52f57275c94465e669bf417252aae067584cc94fd13ed5698c113a609d613b697cd14578afa5b547c9d73779c75ee1aa355a679cec529f22de2a444b787b0c27ed5444c15dbfc5ba4a609153fcd36a87c95f33455e71d10f4783fce6bd5b839aba9d4758211d1e315afa3c5c9e2af79bae0b2b)
(k 9 14 0x1310d598aec5eb0c23ca1b566aeb22a27b153ae6a8b82bca7aee2f3d88bcc3ce6a30c69a3679cd461898bcd571788bdc61897c8c6acad76177352f427cc39ad0c66cae362571b12ad575bfc8d8f31e72f3dd7a15661c4479a94a1af43fd76699e6d50d54a852992af1aad3798c32e57b2f0c32ae222ad4acd054c75e65ebde560f75288b57bcc2bc52b3646252529aa8760aec9198253d1d27b3b52b4c2052e52b0e2efd060a2b2b79860a36bb22ed326a45452a2ad395bce76354c1256f73ce3a1864ad771b7f92111e1e75d4755e9f9ff2b27213d40ce4275031d6092b2ec4ccd340c75ab1775c14889117e8a510f27e629b09755bfceb23a1e2ad3cd7a1e6bb2ae234f186296767f9d7379e8c916ebd90879cd4a7a4a15aab29ef39ec451d7b8ad4a42ad4b1d16e27a5b91e8d9888d27cb79192927eab3d82b66a1ecb2ab52c459a294eb27e4ad117f8f325711a79ec95895a767e4fe764e5d64fd3750dfeb70b64ecff8a8a8bcdd68f026ea1ad29f9e9faa59d8912edfe3fc914f479a75d627453cff3ad3a818eb060b03))))
(br 77
(br 116
(br 149
(k 9 15 0x30c4fc818ec145a915485870311dab87ecc4af2471d9fc2c8a929668bd4a6630f152528c714abb4c8bb61bfc2ecb7818b727c9fabe162533187885ad73f216819ee9f1114a6630f082c3d7681bfd324142ec5b9e6af9fc2c2be16f70b72adeeff14a6692917a52bc6620897ea6505176a57fc3e824fcff61a0c1a6f18a8bb5e8f1505fa40d0f42c88cb481af45297afd9884c94abb2ad9a1fa25d6aab14a295325aaedfe22282a2485a5c88a0b155786f0fd8d9fc46d113f92eff61a548291d8592d4161e4a49ea5b114156a4144857617a672427f8dbfc7ea4688a430361ae487a16889e243ca09e30516f0323b119f90b43c87d4481c44f19183cd9b113562a10f13f1b7e8d37bd0521207111fa6693af152c94223255c9fe43c96c4662444f607fcb57a82c3c96c44c34b84b90539c3cf340cab1255e9fabb30d4a17b251254c57afd17a88cb6461aa88cc479abc378fe47b0e2a294970a5549152953f4522a34deed509991b1c5d9867bbfe3b01)
(k 8 13 0x46d0b2a678c3d2131c4f887aacaf21e41aed7a3f47ec8d8e14a5ecc607251218788793e27d9b258180becd92c0d6e246a92168790143e46bd0d59192328a7c98c0d763f4ff1fb2311192c0d8e99034c45058d95213f0b90892cfc1d49992cc606b50bb17af791823b059f9fc8e97aff8db0c24263c3da6415151254c57b0f79880916c308ec8602d31fe80a6a1fe78c3c3fe1f015e85bbfc5ec0642bb0fd11d4cbfc2dd7a2225f4cc0576c7918335e2bb2bc3ce3a476462be6aa92524c5018e95b405319288b11d9f916bb91af44f8879ee264bd5d91d5bcc515398af4990125c8b19a22d7a5baee4721859212434913b17a2ad9b358c9352f42ad9b1198a54918c390ae42f5359184697b3590846cd4d54462b012226a8995a861c4505355722755634c6aaec9d52891c052115663976858a3315ec96074f))
(br 128
(br 149
(k 8 13 0x132c95ec8cc33cc5ebac354bd324995d85e99c9d61c0c758bb978c72eceb5b8699bc9f2bcff6ac843b8ab0ee991d68f92863c75fa40cff6a8f91f28e8f992adc579fed590822a997cadcc31154747cc3532bb0995d91d4956e2dcfd265870322a57bce5e7921a3ae4a1ed2d888d31d6af79843d4b41445fa34c7faec2174f4babdaa950993544461ec37f90f10f529394badc9fb56160d53c55f3f0d58ab4de61fe69a64479254e55ef3286499e6b775c1424a4c9163e4c6434ff5eaddd607b3f91f2524a4cb1c294f99289da7f258eade061f252c744793eb72323563aaf7985597a4cc9412f1d5ebf427c5e9374f9463af30da4bb55a6f7)
(k 9 15 0x355533e447616c70af10e18e869857abb91890b1caf43e164bc5d95695262529f27913b5bbde060bd87aac648ad5eabc7c9054bcf75eaddd7251ee12a4951d21e7fc8cf290c2d8e05f9fc2c596630f10d4852f11163c3e628ec8d760793de4b3112f4fca53e4f31d8190548454d0243e1abb103409053dd7a21b05206869e4eeb775a641dc87a7d3f858b70b7266628eaee4616f0d246f9758648ab275f32504c9dcf31d81ad4919ee87b0c2bc4969682b1e167984fbdcad2761ad7ad526423a9f7bbcc4c8996abfda62230d4543dd15486635d0b734e762545b9e4558ad4c97ad313223d56f798c96063cd2534c1eebd56abc5e9259084cbfd0b82addd608ec8d32f712f4c96e1e51f0361cdc2433b1fb0f6985da2b353e5e630c07b4aaf5fa255216a9e6d3034ab499438d50be994a886bf52d1535e8bd2661a8b31e5e2dc2dd162dd7a4cb5642bb919574fc9283dabe474b4145d89f2f48b5b8af12357a2dab2185891b548a8ce63837a2c37933515dcbc475fa6a85f1bc8a9f28f92837b56423f49931c569e64caee5e79156495e6444bd7e87ecc47b295322e5aa95232294f9928ab30e223ccab24b3b2224c98f2f8ebde074f))
(br 134
(k 9 15 0x7ba5e8d1a6c93f4918af85a062bdd6d5048c1506335053ac82c0e6eb70b73544392afd9191115efd15ed51053dd06b7858f73f47bb55a615a6aaee074f246479234453e1ef437f8792228aa474f81882a2c7fb1ca1bdc0f331a18793366f0302fa14334ee2fa468627ecd22c7fdae6eeb5b8ff3dd1b07fcc6864c66e27f11a7c0c85a064161e7f89fc0cf746cff9bbad560f266a0c7593e952464fa7e40e5e4c43cc761e43d2f2f90fb5d0c4c6163349591897c8df242c97c8dfe4bc9581d3d76991fe81891a06cd12f818eb40e865f2065792f69cdd5a4c4f14741d5d7051375589f69be4c926278a3a56d377ca142acd39bab449849be45f5da66361ee3e63626f3107b5c92b4f81aac27e5640e9e7faec21c5688f4fbde6ed38891b2530324646d0f40c50a7c819d677a1d2417c9f1de8646d0f3fc66bc6475b15e416363350575888b3607375bad4948f91f21f31d82a4c4767e989317cd0e36262bd3245ba5ef90c95bbc6462ecc72bd0514398bde161599bbe5050c97e9e32343c95bdda612688aacbb0f27b93766adc264b73c92a2229966c8d15129444c92f41e56e8883caed9299a1875222ab1565da64c90a264af69f31818b72ec4754740d565d891a065f5bcfc5e8b72b66e3e52941482af656af1568ea524c97a264a1ade0b0f75c947f8990ff5da1eb71a6879762ee86fd91897bf45dbfc3f9314c91e4156f0f958bd1ee263373fa646992e0889ad724a9fe567b12e87a564566e8f19a222cd9bade0643c8f27e414953b9fc4787e9f282a54ff2b0be474f91d4bd3f85f20a489927f4c96e3350547cde36c3)
(k 9 14 0x206b70f769a464153781bf46995e7b9d63dd313ae6ef318e20a7bc2c7b9fed320aeb3ce6e0cd8d8b73567e2dcd575c147f8ff8299a2f45e94b37156837b8ab262bd0bba2a62d50675d83099da6a54abf6574103dd7afd698fd455e609591bf44aa46ff0f7889056a8d55d827d5f053dd6f0b090bfdaa20ac77eb4c34c5bbde56f31fa6a8fd0f152bccd5698cd2226aa5577033e835646fd05ebddfad309bc156e4844555f056ac2c7e9aa35577031fa818958a8b72ee6206f819eed31aa7892abb52bcd174f2464ade6859ee8186392f5ebf49fc14335e291a2a9fc0e760bd7bb4c2958e5ec8c7bc2c414f79590f3dd7af32425c90566c0e9e1235e99afd41414b2b798bd91bdc16f3f82888a959a4adef038e8af484335055bc0dd72511e2a497af495c6dfa2f4d346de60cd95bf4f38790f256bb34c5e92b1b7f823735889fa79aa47e8a579af5ee254cd10a3356e414cd47cdc414f6415fa20a7b99de6204bd47d3e06c3))))
(br 149
(br 71
(br 97
(k 8 13 0x12e58d4afd1fa14afd4a852bf57b2f0a5818a54ab3475915142eb2949d45875a744b94afd4a824b3356d4a915ec14458da4084ec95f22071d23a51475a7517352066d11d8190f2be2a75a044593a2bcd6bd9791523a4753af913a26693bcd2552af60a082bae328abcc579f28a93521f0575c9452a2a4bc442968215ea588bf52b010eb4191134d922b69d11b8e992a122aaf1a6819ae5e46c6d4542f5fa970af34e4e87a36f92528dbad2a3f4f122b0316eeb1e24dd6af96683c6367f34c5b9272234bada5c8dbe45a94224d5e24e3652d6eeb82c345e845a06ab988bd17a8e9fa82c5d034b8ab102af16a4448155c0c1e7114155e958a8bd206670fd4552a5eabcd31418ba0a7f911456062f51d80d8c2bdfe24f1d8085eabc78a2e0a44606223038acdd4ae9)
(k 9 16 0x43c6096a3fd32414f723282a76a5276cd45c0c2785e9f3273f8f97b86d27cbd3e4e63343f9017ba9516f3202475057c84e9bc49a644989339ad481a2e1aeb1258b892a2a8ec5dd2182b58287b0f6532027ca1a434b7325166312521ad54a886b560a45cc1355257ba0c4aa2e202953e84092b015aa4dd624c5ea2e309051ecf14445492b013ea94418e9335522027d5e9112345166649a952b1528af909580bac82a2280901648f78594f203451931b22280d2e2a7c8529930175a2de6af15e30460ae4af8284154a7d266063f44459a4748d20274af57331022e9f1166854912931ec5b8f66108d498cd3d9f45ea2d5f1525e4cd4f22e0a28aa7a2dee1ac9523b050829ee5b929ec39a2e02a579b1c2a4c14c8a925c3060a40cf37b8f325479bde02610f77c8f712ee94092a282fd47482a5a7bc0552992c641481ba43c50156bde9e09eba66b039da2d4a43c4488ba0582f725c79a62414d54b8971ee80aa54a27c415fa8ec0d8261046ba480a071198882a3b0360ad572294f9127273fc459294745cc456a4c8991199da9e8b52892cec74a234f8a9f30322af36685e9f325117319063fc5492b05404f999984998c1295068b0818692a7cad422c61528bd254335524a984a7a2cb58a91d7cbcd5eab1055e85ea7e624b98240cf3276fd1fa79cbc2f63a93bdc929159d87d2bb2593c1446854c74e643c47525aba1f0b3dc45952ab9d90b105494de3ea7e4ee952889093c1526c11e63f4f3978f37ba0aa514a294bd85a5c52982304a530888cc4c15aaad722f4a51015eb2423aab8a905529f2611054b8953a449c154a20a932a42949382a5425602bd8a892a55057c9f44750d7cad55e14b050f34a9ee2649382c0449c35d6d3))
(br 65
(br 116
(k 8 13 0xcd8ac0c474cd63bcc0cd4c93752bcd6e49ccd2e42e64ea55d89da95573f0bb2de0a13b789aabb2ad4a34c20b274ed4abb2ad722ac55b1d9b0f26e6a9e64ed0545c531154967693bcda61111ef1d79b1cab5c87b91163bcc8aaad9a9f206638398f76694a99558a50a92acb72948f3306f2dc67398c72de46475054b512995dbfc82a2e454469848b55837cec2dcab458a29e2a55ec2c4aa66ff5d93b0a59dc2c2961e2964b0511d4ee2b176986094552c748ec14585013c54a4151d60893c151d9fc2c99a5a8e8a593c4435493c464a8b945336671579abc3f4458ff059f8828f188a2af35789720a8899a295055497aaf15e2247b19d525eaedfec3)
(k 9 14 0xd53cc5e8bb6a8ab2ed4a7f85db5451666f35789761bf442d033fdab2105d95661c74a0a95fa40cbb095234c240d16ab055aa5fa0f6a97fb0e22cd04f91d3255ef32adfaf7176559862e46aaecc30b952adcde1764fd86fd176d5186b77f9032ac29f336094af334d3e3f45e8de63adc99a7e8a9d6d5040d763a5d95d75b0447527609278a89d75bcd5f0513e172d3638c71ccb922a15a9f454f945827cf70322ac74cb35563ac82a44445fa6aae422d5625c879fec74cb35761d6ad23aa79d6d51927b95a3dceb6ac5c3dc82badaa2ec7bbacf7255784fb34af082aed5e40d9a8b1ee1ad051e4f77f83ca143fd761e4f781b1d9a995b82edfe3350557c4457850be493a7e57c452a2aca91f288abd9afd15e9089966a0ab761c34609e630cde2e53e26a4cc52c9e4a2f62af3578eb15e61c445d98e57b042ecd35c9fe21abb57b542adaa5298628ad557bf44f88cd151557bcece176a50bd579723e5864b51d17b2552adc7c8b9132c750e3ac109f5c9fe494ff51486ae43cc755ed59085da94eb0ff5d987111762bd5663b042ed727f90b12abb17669a5cc14555ed506f578a52bcff5d986b70b9638c79f91d49ceb30cfe18eb94f8c70f9294eb928a5a79aa60a555ef382813eb979adc6084d68aa7c643e68b1718f1d79abc182b90a58ba3aaf79aadef01))
(br 97
(k 8 13 0x10520682ba42ad322656e2dc2d52a9949c3482903748a55b89fa2de66f0a57ea0a0fd4754ae92dc5594af3808255f31b2de1a223033f45ba2252c144c9fa255058d8715bc367e7f1fa0f145bf5054367e3f57609552bf47ea0b0d8d84fd2680a844a499324fe918b91c4c99faa44c9d22029986a5c909058891d80a9606079933458ec05d72f0ce2a4a57e8b5405320eaa906781a36a574921404648ce3e45ab34f71119286bf410cf6e94b90119c33bf419e064bba42e4ce449f23fc6d5640c80a1aeb1d6529fd6eff)
(k 9 16 0x19a29f0152a2c3a9328281be3b01798e93cc42dfe6690552a65523a4c142c1830523a7e8a5232c182d3cdef35ca4c93a7e878ff6383990593c94b51fe9914a4bd3f66a2e063a4b93348b7988e97a2f443ce6999090f3fe0b010829fd42379164a5055a9031cc934cc35d6b70c15c8ad3ac37ae52e080b54c18ebdc929828ec14e94fb4c819e69384851d9292545de7013f89525a3566b0149e1e24f0f27c3dce99894a6092e4f827deec125c8b17206798a545cfe18252c144094a5bd0460cd61e1d26aa5c8e9352060ac14f9841ee226089a92da7a35d2b55c89324a74a2293c0c85a22f31e67f0da2642d60711988734b9f29f20a88839d0d2e4954a7cc3d9a1052e52ee92061d2973e59a20b034054a3e4529f29511d52c04e69909fc0e2280860ca49897296a6b111730574ad5feab1fa74a0a16ec7356022027ea543f4eae9092a7daa3d89f60880a7d6f0593831d2afd12593c14475fa8292a11b82c9e4ae91179792d3f45598e40dab1da792f43ce61563dd2d213a45598f0593c054a1115ac34f112a4d511475822ac9f6ac044a48bb552a08ea4e2ea597bf42369f6a8736090d3f44953ed53064f050c1498975591d3f487a3b055292d21e4b51d43e0341157252d424aa53064f054fba57229f1112588c0c889252554afd11b4f96f050fd4089f13f81ad6221165aade0a0ad4993f170814aad5f30d14a858a57e888a7ca581ba59a16e6ac145ea0b0109392c3424d82415aa4156f0f4bdd6bb))))
(br 71
(k 9 14 0x236992024cb1c5790163c2c0fabd45d5e0c23e93b42cf75ccc43dcf6a56388babc35a1625f1d42cf6c780bcc808b58683ec15013e4122809dd3218d03216735ac356eeb17a15ef38b9051e717079a94eb9e85cb060a4c4eb66c0cc245c5c94a22eb94b95f0b1730311d7c89581bae021e28291d4c62e4156a335f31b02fb35324c43ab356b0315a298a9254793353221f5b15b0b5abae1aab20221ef346c54e4e87a2f015e9f23c5051263fbe49693a4151d8d91d4153587bae1ac310d12a3056b17579014158e42d1b19ab526442d1174882c967658c52ced9a8b2325c99ac781846d4a8b19a22d4b033e424c66a2e627c8650fb1923a4bd053de328b52b1de63e408d2950649ce60b171398b9252b56a45c34117058c9f22028e95ab50809dce69922e1ab775860a0c86a2eaf0f999c6c86863272833e62eeb0eb8bbcc4658219ae98b852b349a8ad529d6c192c0c3e5030f780aa54a3cc52a2a7cc0d9a19a3c9530d75a642031757857be6364144c5271d2b4a1c05d6798869d640582b90ea455d2cd81ad499a3646cf779888a6ae92333b81822ae920a7bc65070b5782942fc4662222ad8a9f3036690519b032061eead41c34829ef0175a2d5613b52b1c859ee818f7639f440cf7529d68b0ff304eb8c89ac947cc451dac93526a5ec95111ff154769615b11156c13e4eb7bc04459113dd1b638b9116a581ba43255e5693e1d71d2b556458ff2e47cabc56bad6b0d6988b23675c1452a2a4555f01127798a58d9fe11799a951580af41de4e75be44e48bc95d632466be48e8eb48c16370d0a545522295e63e5158088aa950d405161d3392628cbcc92a2274c05561e63b8d8f32730d2330175c0d8737)
(k 8 13 0x6a98240d0b74a943dc92a2ee952bcc474b9699171058ccec66a2de6c721a66927455d24fcc1829053a62e22f3b11774c2da621af722e80b0445e0a45e1ad575abc4fcf931de62663a5830b2761fc9f66a2e06b711627dee45c609d24356e8b578e92dc3a62e1d256cd64a7f0672dcc130ae44c88b8c9214cdd292b34444e94cbfe063dd4311680b0445e1ad520641482c04f740e7e464c157c95d613227e5f1fd16a51ee1826181ae481b344747f80bade6ab03f94a8b2acaf8888b5b857af47ba2c7b9feab748f90ff17799d6c3)))))))))
(br 116
(br 77
(br 99
(br 125
(k 9 15 0x1fe88cac3362246c369131f50cc6444ff13e222671727bb1c7d0612e335131f3fd462362e5054d63efd11f9a93508f97d569549622cd125415358f9febd61cfc0b946cd5fa173350952f8b946945495331166892c7c7ea5a92d1c27d7644d09a382ecce80c851b8fcd446cbb2885dc6e6aff5e889d1c8489f47e373502ee36bd8c8bb84bfc1ee915584fceb2d5490144c7ba0d5b116a83de5719444254b97fc6c46d9a46d7a20d5a4d5731f76cc43b63210661cb62210196a128f2424065a8490141509b19cc848f68319a5e9da25b4f82b0e3e0bb5e95a8484897656cd45d95b116690517a66cd4ed09ab3623435c98c7e9116697a0e24aaa4afae5dac38d8a3af494a8e2a622d514b96a730511a6a851e367b906812344b572549d59a1ef015e83ac050946c4690ef756cd626cf1761da889324fc76a6a8899ca3c6d22ab2bd9a3f433d762bd1acd19ad5508fd354678fe204759a91f1072b88b3451e3625acd95a76ed5488fa0c96a6b012520a1a7a1e6b1356c547e9da286996684459e47ccf1fd32cd2224e91f1fccf66b547fa9225b1f33cff4abb5524d48d03ac459ecd12d51622ed5c9011724a9fe8d0d5456024aa644fe861852a5c8d580a7c5d8b98db3d5a4fc8d9ee50d1b425769f2128dbfc9a9015865a254b925a9ac05fa92c7c3de320ef478db3d7b23)
(br 137
(k 8 14 0x11a3a932cd16e54b548ea6a475fe26a6180af41d461a128d8699a0b70b961cd65b0111696bc49ac257a2129d10f5e9164e45c97b2d61a135b82a5c4c8c342461a128d20624d112ddee996689c9eead1eea96a89aa4b0308b9ac05090894c9350758ecb586ff5ecc41d56e469322128d1527892d3c50986a655a30c5ba048d21e7ba659a19a78a647baa49c99a78a12b76a90f30c1869721e4347c3b9727f96c0447d0f218a1cb5513fbc496a6b091254d63e4d501475fe87bdd7b230992360a0812dd5e7d0fe4055e9921aa96a8d54d59a26491a6a8756c5488888a3a9956925474a5a86a3c4461cd59a24294c3440a472d4951d0c3424ea56cd57a2848e9f44868e4c5218ea65096a8475154cab44553284b548e820499b2c8e5a1123a9032d3dd099aaf6021532d21e2f6732525a2e51a46d7ac325a9ac260acf)
(br 149
(k 9 14 0x13f233f46a91d5ec048e97a6abfc33e02405aa82b4c829055ec0c2ddfa0eafd8e9034051d6a9035e89782d04102fd668ff1fe53dfa47603235e87ba35a68b067c34fd5c93a40d9a47481b35aa2032340d7b250fd335263f5fe2471d12566c3c6a8569ab238ec050522a9888e98646fd06aa2526226a63f646ff5d88ac14fd08ec064622b0188ab5a629e2de4acd4548a88dd05fb3181a6433d2648d0f4149884ccbe46ff5d82666233deead2a5a62eca911aff135288ce4f97ab945427d565b84ca54835684ac6d7a5ccc606ed13223572236889732d2370d22a25ccf5ca360a1d4992048ea344ca0aa911a2360ab97e8ab414cf22a4551d7e9fe829d4988759191b67ae5da11b5491f5591f48d32fd156132408ea5f1fd525bc0d9a4bc4fd318fa46fd27e389e30505ccd65a47e47010ed2333598a470308ca37312245965f233891b90bfd7ac3)
(k 9 16 0x5c8ad6785c902fd414ed87b4c222cd26a92af490bb66213276cecd31254fa5f098ac0c34eb640c86ac687d6c8626476ae423ab9405fec32b84b5da619325f10e618877f8d53b4bd4f99c43cbc204992b90ea3017dfa9966901569014957ab75d91d17abb4245d8bb2b65e2552551bf4569aa4952d2128ebf5355ec059f2312524a9923a2664b0f26224abd242998ec044cbf4ed0bd3b61f091fe848a911ab97e83dceaff1fcbb33c67aa5da176993dc5dbf509668ff28e8ec348ec243dcb651a97010f186a0284aed7ac3918ed19f0d43ca4a6a14166a04669769924640af64a1768eb3d8627d0f1314f93167cd5dafd0afcc5232bc91c3d3f66c248491d23abd6184aa25310b93a8b92a4bf3576bfe3608d265fa234a2a4a996693516f255e9114847fc6ddb3181d0c7f9fa35602406822f64a24b0d25aff2624563b0112d338be5464afd4c91d12a990a34cb548092a2568a92af6121aabb3b43f577252e47fa129f8ed67d0c2ed12414ed4262a3b45dc259ea38d8408a93a93246bf41d48d265facd12a424ea54bb4474bb7ea122a72525b3580af43fe7241433d72ed48886c15771b61884bb46aa849d1aa82923415daa91018e9aa4553248d1505f255fb317683aa5c80c5612ad21211afd11b0561ae5a71f))))
(br 94
(br 103
(k 9 15 0x994050520a43505789db0f25a76c1c4aa0e21a8b7e91d8090d1ab0192886c1dda53d3f24a4d4d580cbd0784c8c9293541438c1dda1cd234961213fa193f8fbf5050ada9c1c8e95a54d3f5dc25471b2025d878d5e0e286bb0832ee1afd07ea2d2d5dc1c22d4614af15dc044b9465dc24f79187e94722e0e849d411707909e31d11f7ea123c60a4a4871de0ebb8db0c2ee7e579ee55c47501519012969fbc48ea02fd91d3d1628b214a420241bc63aa51169fc8d3222c45aec2c481ababd1b43c27e8648e56f79293140490a4a8148c91a033584c2c9a81f49978a963a46c9abde4a4b45d9454755f218393511657c84475e32d11d47c475174f78cfcf7808575e31d2628ec961e23b2d23a92cfd0f038cad8692c6e0a25c9a931495358589aaee474f24648e430784bcc1ab097992109acbe03090838c90b3cd019086ac04f30f32b68a4066b2384cfd2e117454a49fc84264cd409ab2d1254050248d01495ab095d9194952d24b0913f4193579c855e135a3bcc9f13e4fde68b24210f314a8378cb3138aec9a8e64bc9fcd5e6af8d892c2c92c241c68b19247017bbec485054065a2b501848829532e6032d15a80c252e404ad5783b60e56d4c79a7286905959fc51de695abe364051d25a57c3509237252520e29d46e7292a1305252a8a42ed8794323a9ad2c47d1c3f9254767243cad9491d287239687f162971da8caa66a77232475454b5325452d4664a4b51976cadef13)
(br 93
(br 131
(k 8 14 0x829fa848811aa40bce5b1f1fe425ab1d2172921e28a8111661bc4d523aff968d53fe13231163b91d35485c8d3f1b10525b197d91f1ab1d798870c38e9c6364a505476173f2526a9e23b47d20494a5a951ab012526a9e2831da63a189ebc43f86551652789fefd1e26a9ff2d918f11e25f3fd872b12311657a36711db0b408ed3fc96a7e8db0c5254591c25620a34c96b3b30c4596a61c8de30d05054f515faf13549ea8b0d426464244a8e29f8d8186c63b50e389025f1da7f94c0c94833c8d1b247290514595e81a292328b4124729246ff9682fb0c85a5253e46cd12d91bfc91c261a5055521a408a78d8c37f91b20682851fe8da9485a46a1884a0499236a5a4a02658e92316a48cd24092c2831d07f40c2646425e6772067994f91cf5ab21)
(br 145
(k 9 14 0x10346c7ebc45151b7e84ca574553e063c6022064bdfa4fd2f78d6420c997e92f78d161ac3119496167d89f24ab73ec6a92f28e1b4f8188784fd4e36611c43f9161be36817e838c3414f2f86b0c85a1f4112a1bcfa1bc5f40d3de2cd29e8fa068780f465145fb0b43ce61f67ecbd0f8d9454b41a49952830933414abf42a417cc295338e33578817e9e7da4b0b405ab3108146dfa29e46e1a87d6c1c61aa7788d50a9329212d33f6a92129f3f52bc6031d0a7524a212aa4a4afb23a929213fa7e87d0e362c480a24243434194e2dc9acbc4d50b43809461a1947729c9712e4b52512f451fc7c5396e2dcef0f1257ea3253e6a6f0a38f8774fe867f408810ca5ac0458865409354b51d34a5c419215054e4753580945ab092a28793584a36202b72ca33b0ca88ceed9587ed452d28aa4c263e26a610a4a4280a2cde5450915b2d4bcbc908fd4849fab9019f8958199c4767e84a5a4252d3e9010b51f9c5162923f17d02b7206a3a792d48484cfc339359fc6df6ff)
(k 9 13 0x3f5093cd0f3fc66a3a54d35848c37fc6c87903978f123ad521e85a04ff9583fea661caeb6971e6618f342cfb23292c0d9a23678c1479c04419e70b8e861cad4f186fb7f8f12560b59ac85f6ff2068691d7892b29e95c2dfe611fe848a79f6ff25a8fc252ab118647de642606095a7c65217d88b3eca7c2616814b884bed0308ec06568590981c34288a7378951c4ca29d031b119496068e8814049aa5a92bee12d511d95841c25f6ff44cfc29e362067dc6c7da3695bfc4acfb7fcfe42243354760247d0321613d81bfe1e8b24aadc2423e9285390bec92c0ea6474959f7217fcfc4fd4e3292137c6d0223e4ee32fd10b95a3f0512b29e53c0d0b8c8a73fe362d63f350859de7e1de571d78a948482fd3d1f8590b43c238ca5ac0e521353ce3f0143c7e8a7cd632097a2e9f3590c0c1331d52879d3c8fad66b0b78879c7d0911f84bec3c5098f87d96b352de7f0b6a903081ad4fe2d53f3513eed1f640d0e6f0a727e6a1c4de89028c25033ee4247e16a58d876cac8ca3e23e9f99e160897d9c439a9e37532367da8c23b3f958a711d449c636c31869a92146dda26b2106728e6b19a7c0dff31)))
(br 87
(k 7 12 0x2570b26a19b2b4690fa9941308436566180c4c4648ea4b1b95bcc56d0f4ade62ae87cae162046327445c2c86a5e948f79a83094e5a9521e79a02b589a5c415095192b28e1646d19494a726a4d5470b7d89294390c247dc6d0f2428ec2de73f23a28ca77d887ca41fe1e80cb44e8e31d10f94d4d2b28f2189895cb5194743fa8f2179880a831d236a9a7f291fb2b0259528b3563a2047da2c861707)
(br 97
(k 8 14 0x11f80cb447e030911d8489acc52380c8415b83cb41d5ff211215289cbfe634b89840613318f94b1fc80c7cabbfe46a310d47dfa475fe12f1f8481fce24187133bfc8385cc1c5cbfe429795820f63a394f194850923e7fa8df64845cc7478c145ca0f0979cfc41d1e1d5fe4e482bce3e1dc8fa0e6f10737c748fbce7e16f839d4f34587e9f6839bc7d87183a3c548855c86d2242bc1ce2ff338b548c3fe42a50a58e93179a2c3fd051fe829e31da18f38fcfc2b33f2960a7e8529d5ff2b3fc6c4bd070ff131197d88f8388f25c7f89d1cea2429724a24692a15726722692972153512631b247632c9252e4ce7f95882a4b2b79898cd4a38ff2b0b93c66283cbc848fe22c673f486d469f2380c0c7f87f3fe3622e1a4b47fcd4adcbd1f4b919404f14848da5f03529394747fc048b40e464e51d3ce7ef7)
(k 9 15 0x10b0947479bdc4263a7f0f3213032d8fb2d4ce21295a4b03212f33fcfc1fe6a57dda7f8899e64b0b589bfe1e51c4f8b52f8ff3516a84bfc5a90a338833fbb607310ff33895c4cfe23616e26799dc4956a2052176cae1e4ad1327ef37b85b19c2d90f39a9c8f0a790a4a2d656899fe06a52563fc87a7f09a1858cc73f7d82d63f3f4ade6424f70ed4e88f14dee84d2e2614f1948569053bfe533f13f7d96a44e1276cc60697078a03231fe54e3e17283bfc5f9fa5c4b87fa2d060f180a2c45c7525918ed49445d247ea4b5309d5c99a3b5fe98cace70f2564852913f25a191d13f2591bdc16a76ce425e7f1d27f017fa8e160a57fd5c42447cff3ac86969712b18d3a2747129d170f1464b8a53b496a1ab59592345bde2625683a1641d1f5188ec1d0b415094bcfc44e5a12f45242809e2a58e8a523eb7c8d3f92bdc5589d25d7227e4b94b1d13f8fc15e30f7989d27e9895c87901173412d67e4fdff0b2024bd3f92bdc484978bf25529094967e514ed1465ac96634324a22e631313a84946458ed22c2f8e280ad48653c1e06b7)))))
(br 129
(br 97
(k 9 14 0x13110147a1b152321e7354464b3f202438ff4cc8caf9394568e4a54f91847c443ac6c23cb9769fb31176809332397892ad45dc1413323488679cbf49a92226492a0576cd9fbec23e5e88a521452f91f1104097d772966897c449fca61a2b32f08097d3323085254e21765f23ec7297e88f48c4b8b917d760eab933cbddb0701c51e1fd5645503354a59a4a61a4845acc529769294149aa624a531a3bb497a4a88a529ab352222ab54148ac367225f0d80c4c1daa92d4de4793f14a6b458252717e843868d376d1d2e2361ff3d82a9454972246b946882d3d6352bf42ac90bfd4a1b48b58882bfd521b4a95cbb45bb34ce3b451294589da52a5c828a553dfa4144cd654f4fe1a2dd9a2b30d204b910d3ad3dda5f29e1da715a94a6f1fa1625494a5c99ddaff5d84d64a2b3259ead43ec1458932829354a4ea2d49fc152b0d1724152a4154afd1294165e4bd470b9a8d9dfe4952112a4862715afbb45a94a55b34ff2b)
(br 93
(k 9 15 0x16a92925768a717d190b90f2d54fc967648478903256689f1aa92cbe12a51256690511166cd44094b2584cfc368b524a991e2a5668b123653a94997e85acbc9f76cc47e9da789aa14ab53b572236b50b12369929682fd04acbe3627d72ed988768fe93111869e240a643ba949f90d87adc2dd0278876a54afa7f256a8ed5ca7d9a2b4a3acefd12a7ea0a4154a435216ad7486ad49192198bb5ff2b1fa48dda2da9aad4ad25efd043ae65eed988a541492b5448daaad8482f902a505f9f9029925e2be811d49924a8aa22879fb559afb13f4559a13e86ad4ad13e40b3622434b51fe5c92386a2aad5884951166bc488c34ff4c8873c51522a10e85cede25c9197fbf413e37c96a64851922290c95e2cd52891a2acd42491c345292598a46b92425450d2a32142646ff7688c93b42e4a90a944ee3226a9da228792cfc92a024b897b34be4bc90b34de4ed3f1513e378cd19e76798859bd33236ad3c9494a4a55a4261a236991f7292469da82a57e8408813c50d4cc448d9e23c622a56693d10d5aae44bd5a2432f86c2488a424450e338b52f92f3ec90c24fe4853ecd6a86519c6aa5c444409ab154365e5f21248c1d529266465712c95a5297a4ec6276b10a12d4ae9910997a4ce246d3b48c8aa1a84cbd0e7f1730f0b995a3691a7ddb07)
(k 8 14 0x12576a94959f684a4b3f256408b59aa2216a8d26412233d3cbe0ea5ad0c445732b4fbb6622569f1fe2a24b0f2a54acd2424864a25f1509f8686f27dab23849351629ac948aa42ed9892511e4bc8f27ddb31958869ab09838ed0da4044bac88d2b66aa38752b50f76c543aa1ea51ab078984953148e9e4360f090fd4150a528b1235352955aa706d88a0a445054683fc8c9ec1daa0f3929b54ab55cb4c7f884c967e22cb5494ed2e442d165a9daff958b5252ed243098386722c92bde2621f2513f312524a64b3f052a8b414c8f7274859ee99354a5928794fcf75a89793f310ce6a8d54fc55da3dd172b25e87c4c45886356125bd0f769113b52953c1d9ab7)))
(br 134
(br 97
(k 8 14 0x117150fd8f9fe0ee753fc8c96a121172991888a0b2d22e56970977f87ea044ba3e67c1ec62c48aa4296a044a96276a1c6692a76962cf0ff4266a8e87ed3cff94909769d41fd9a5483fcb5094a92f45a6646bb0ea2c72948a3a1252d532f15d8b5254204e22d57243054bfe5e8396e8b04ca525f838957fa0abb95cfc4167e23e560fd9ac7c874a48ea5651b3e462032d2033520b394bc47a5f2b898589293aaed1d12a8e905a2a7f2b83b4c9f875979350ff1d4872ae6a94a5ca3a86cf89bdc3f85895219acf7b9e33519e3fa7f0516a4e57254bb4ea20a83c7c9fa9c9a89ac7dda4fe0a6f23c7692a7f4888b09c9d57254bb47bb363a02fc56572f07f51e563b4954151d0853bd1e0ecf0cf9aa2220e9582c7c679322b28782cfd771b)
(k 9 17 0x20eaf08b22aaf1173f116f7858abc5480a96af3de26b71aa42d320af4cc74f71259488b2d4ea3ddaa2bcf711651cfd330b5b91508189a5d56cd12585a264750b44d3242c95c4daa2570b42428ea1a367721e96cadef135888529d09152ed095d0def0b20a545da10b253b6361dd2b42495bb5ef135cb3c43cf7898ad3561219e9d3546a8b1918b1404f167a544e497829674fd0a4853919f3b2773f6a882b555244d2346c42a0a6ac1ceea723a48e6a24683d4c776ac25721da88c4d092227b90f47e0b3f1aa76c544f88d276d580c8ca2a13075ab4c8f90623a9941686415a6222754148791d8d884ad4cd9fa648d8ff9fb551216e3fd632b27f0b4b92b13295a3f1b27e16eaf24ca3a7c2e2a13287cac9f92bab92522299a19470b10592a1250ddb1b6787fb542c4d57fad4589aa668f18ec948899e222b55b8255e2cd4084a96aff58890bfdaa3f4116ad78c746abfd334f16213f3b264cf6ac2427e3aa792f28ca8c3dfe46c679332f50e12ed918b11c4889626aa54334389d4b13549591a2c13b28c6c5cc85aaa71237f890b563a18c0f36b18e8651906812dc85c444593f2366a644c8ea19a991fe5c9d62227cff82888a46cd0889e53eb96aad4256461213ab363a4bd1b2873b0fe3b93e9d9321163fa5ab167c8dab091238794584867cec5cce467a3b2b8dbb60ebb))
(br 84
(br 97
(k 8 14 0x111475151fe439011eefd67c8c3fccf969a61daff7bc4c968f325b05699ef1f0b596a3a20458a541de868fa95fa2947ba059a3fc7fc8c8fc547d9137bb3ddb1b080c8d0744d1b236ff11ba1a26f18e84ccb56a41cf32ac7da0f1b66889c6c5d956fb11391bfddb210a5809fa829217f8ed3f476a0a7eae48e9fa5abc4ff5d883a0acf105474fd20eadbb5fe6725a8e84acb51d829fa4151520acf769fe3610752c5483c742f91d53cde8f8a567c14ed69cac2366d7da0e1728dc1c4ae42ff8e883c556a3c4ff27a8ec6e0a46c3a933233dc82a549587523731504f18e923b1a95fa4448ea23071f67baac839073ecf35184c94afd3ed0733c6d9b3f)
(k 9 13 0x2c63f0502655ad58391180cc447895bb55641d056ac4c7d9da226a73b55e14b1d1ee23b2183b542963a4ec15a6b91119f9da14a76c2c485e715033c6df67b92b0ff3f79c456a42d1326a8abcc88a2a4d51579bec55bb4839114862a991e642cf383b555ecd26a4753244dda42c90bcdaa0f1a4a267d09d89c143693ad51f691a6afd58882b540eb2d889fa2569fcb5aa13a7ec6e0afb1058d91b43cf795bb572cf1623fe222c48d94546c88bc4faa5132ad8a84ade27fa64859fe809161953241d1b132ff3c47f93f78c04faa58e846c8d9f54b3b0a54fe361f53d0cf2d95bfca08f195c760a47c5888b52c8c23f317dc6c828ff589314748ea0aff4c87d9336310f85a2d1b52cadfa1237fa6433d7246662fb0fb8a82e56b072a691bfc4fe6248dfefb969b4839311d4f18c88705a9f7459f9d62210e3ed0b4c8fb3acc62aad256829162430728ccf4c8ff2430753c75aa20a7dc6c7dc547e9197fc8c0cf237f819d1b91bfdf7211026aa3a1262d53f0723a88a0aa520acf5c91b19c8ec1d237fcaddabb))
(br 79
(k 9 17 0x39c6c22b1f50e361e6a1c2d5ecd1ee3b4fb47c7f0957e95ab18d8ad0ad7dc6d5ecf2360691b6131b20a406631f5ab4c3ec8e99af313f4091d5cd0e1607eae6c6fb50cd30f15296a6a84fde31166bce3e3fc508a2fd40484d0c254ff3c484ae6e23f5091faff9d99c5a99a425aaf39191d3b4cd262848ed829fb430da19f097e898d7c91bfddafb098ad4da24a7da95fa222f33f59b1f8daec5b876bf50f3dc42deeb7092a04ab22a998591527e8dc45e6af6686aa2c4951d3b5ee3b4feb912a569aa47483b5479c459aaf678d5414356022960ab56987ec8ca50af265fa3b5f647c9582a0315202294828eaeda492b0720a295fa3f59a3b48e9da7ea9483b368a81088ad4fd3b6622963a3f59b1b082c2c9dbf492c754a22b0b4f56a41d1126b0b66bc44456a54e0a255fa0e31b43ddaff23a8284acb476c6df610a368fa5119a505018e914969da8e9c60e4fc2f92a264e31b7fb543f54a0951b5f72d6a99a2164752d839d44b60e87b3c19d4b05768cd2232d3b5055aae5772b03ebc4789fe41d1b3fe921f6023cd4f1d1453ee2a678812127dc6d4a17c959f643a95feed0de3693b3ce3a768438a2799f4ed3c847d9f093fca19e691c1d32d55d8bb03d1fe839b576d55c8295e27f972444fa3fcb99687f9b41467a7d6a8d511b98a46ff76aec799da4d5113b5564048fc25aad35a84463f1b48c91c242e63a4b51d3550991c1c3c56e2051b3c57641d5e3b4af5585a95e8d5cc2c43d565b90f28288c7c8e9ab075d8b527f0b2232b16a8e9ab0757bcd9b21)
(k 9 16 0x9721e3b4b54bb349284d4e24d5e24b479c56228d20483a2a4550788a659aaf202234b18a8714048aac60a415da0fd52c94b55cb4c3c66a6a9324950226622414ad21634e2a879ef5d1458287da5dab2d588af46cf719b2512e7bbb572cf06a8ff3f5da3b62a3b60f291313f9fe7541526415152b44ee0e7f93b3fe0b2d22a5060e9192efd2767fbb5623f48dbb4949e2cd1fa4c5daff22a3565a569fa4548aa0f1166abd3219a505fa769d47f87fc45e29913b3fdfa3fddb05528f135505105262fb6acb4455f6ad216838d546df6cd21e8dbb59ebb0fd7f8889625a9732d3f52e334ed1ff2d0fe4bbf576414409571512926646fd698ed3f467a2c76a0a3baec79915828afc54ff14a8ac15da7e9fe36c3135469076a9074c87f8f189a742be1679b356e1ee8085f839e667867c1e3620257e271d335e24ac4cc4c95bb5fea561836b5426afb41d022570b3ec3a9ab074cb34789aa3e880bc491bfc7fa032b0ef078e8f316f97a36fb1ab076684f4beff25e7fbeddaa55d8ff14a7d14ad3236445351f48d789fec30b7958fb253075d9113ed1309fa66530779b345d90b43cff95a26ed12b4047f95f135b91341da619b231ff2b19b075db556a156c307faed864552d4c894b4d1546ad46991a3fd074265a3cd0b3fc972167f9b484cb576d50ff1ff2b61898bec29647091329192b52bfd76ed13f33c958b579a5c265113b4975ac3d56236fb41c55a36f36189fa570b067c4656fb11a6a9330728a9fa52a0a6a28689cd51a33d074c9076abcd5e10252932204af265db0b13f85a1227f0b2369fc463ef313252833ea6af409728dbec1332d8894f4b5ab075db352b21)))))))
(br 83
(br 129
(k 9 15 0x14a7fc660a9d2b45a90f27cff4284fa267fa14ad9abb41a47f9dc8152bf426f3d3cc9e9faab528849fe89a749e93b8ca960a2430920f3b3fc87c4ddab7079cec20c9f2b5079dc2456bfc56c4d1630456a0227ce7090c1b788dcd4a246d194a686ff10a216620fe7ea152eb911256844d13255b901236ad7e8f31e2ad11639a0e32a555af4a1a763d8a51298a94a911079da7cad459254641da88d0d3e22343878952d446846d0cf29f244ad2fcc51517a4885b9dd198795aa555b3421cf3458f320e872d636244f32b4955593d1e643cf360d3c2da2aad23226b1960a0e763b4ad1163b67655a9427b1552a0a27c55d3ddac115a4f879a2d3b14aaba7a0eb58484690e5594ab520a1dddac1898a513f48cee4a52356a0f0d24a948a7a34ad9a8ad52bf5055cb4c28e26358334b7138d895558296368ca0efd27e449154a60eed12576a224fe6acd7d853d1afd16e45dfaa524a1f6890aa60d3e6abd8082ada74f115a7c148c91b53e6a92af5e6c3028aad9a4ec3baadda2257a26486af43fcb943646ed4555248c86c55fa0ab8a8b93c64aa521a55bb5a619b1119a7e8faa50851c445954a99e8ff51af6323f47e8fd2dd9a990b728b1966c449ea36669faa5232232cd30e1a7eaf42e50d978b921aa93f6462a4fd8d8b930e52ed8382e53f4719a21cc376a0a3b5052e552056a7a512a63687112c39a8a5186bd0ab5eb36333f0cd2e5094387691b7ea04b961cbdf64148da42ed121869024647f43af44093f3060a16a92a7ddab913e2e50e12b3f5592920f114c91b088c955694cfd077691909555cc478a53072257acd10e828224fe8792844cec9a8ab849fe4206b17cf69d9fe364d49dc3c7ed3c9f8ca9686bb)
(br 94
(br 93
(k 9 13 0x11d808c34760a2de1220b534a4d523af187816e8b8ed3d1f7fccc4d5e28fa0a848d587bcc3f4619352267a8cbfce223261c14fd131224c131bfd0e414fd1fb09135a9bfe3e0a53053f90c2442512529534fd830513efda1c6c30e1a47478b0e0246c66c35fa1fb4f464486871b28650d4f9a94f7e9458ca043c9434095a50cfd4d5128cc341ce869a8895ba32d5848b71da868ed0895ba37719ed4446d1256cd45161afd0f146e6a4fd1b9e94f4fd47197fc8c41482bf63e8e8ff23aa921343918a93f63620a9490527ad58cccc3c876c6461c74e31b9f82128791986810c391bc61a4a523237450c33350991c34204e25487fadd4b1d2660d28b3348cc26462bde6d590c1c8d9fa465075788fa0e8cbf4466a61123792c49512639fc6d861560e651294898d91b0e33f6ac659a4149ac6c9ac849ea6218e7e1c66a4d643197f87fa5e8da243060a1466a24a9aa24816ac64409568dbf612fb)
(k 9 14 0x20e3fd079cccc7fa0e789ef1d18267a0f011fe849e27bab419f053fe7a3360e12ac121a7ea12cf56c6c47c4495a1fa878786322dff5b9984fc7ce63fc60a1c7f1fe22f318793e73a19012032120a809fe1fe8d4bccc459fe1fcff56c6c86a6a304a58e852cd602f715a54d128c92124a82d4d821ff1d98c3e26ab04bb3cffaa8a39f84d4a599c6483c855e13d464e71b3dd3e1fe57c641866b0915efd5689ac24fd226266495239fcd4fd84a2ca3226f708328e2e89abe02fb1162dc112cf9a89ab3e325b9ce1226b1721e7325c3c66a23a2c44e6a1ef358b9fc43d5643d2145add4a1530f3dc90a6a55a5ca35c8cf41c485257da0c90a1e237054752520f2111b89cd4c67b24a8e9258b82a5ab07908236fb679c66a8b57bcc469122148d3594b4cd3f226f73d87fccc7fa2e89bdd56214891fa78b3636267094fcaf089306264fe46f711221483a348966c6c963ec66ccc83a267dabd061fa7baac7ba3e415352962e41425cee1565b44cd6261fc3da5c0aa774aa8e474b12e5784491b357bbee0241c852948ea3e99a37052323dd1b3fc948ba262268bd2d463c55e426664dcf10feab7b9133ecac952771f7178dcd5e6c3))
(br 134
(k 8 13 0x2127badc6a932cd33c67c6c5c95b50d9a1354bb348db3e26ab1468a8af21ca3ad8475328290943cfe863b5054760e12a8110eed08b05144922b72045aa329f9db543b4d57f8952b4d5848b73f4d50f1a19fa9566a6646bb1358a92e2543da255e2549aa25ee023495849e25b48a034b1da2065225532bb91842aa442a842bd428d33448cee14632254cd448cd83a4420aa9285da6690541d2abb8db0c91a0e156ad41d7622f3b20f1b57848d76ed122ad27621e85354ad67ac45892341daa10f2376ad61243d170d540c8c4b887c6d9e3c6473d27e8fa362ee46771624b99e23646ad1aa82905126d58e8875dc1d72091588b92850254a14246772ae968da348da0e8091b48d075da558612e67c5c8b12a5a99f61080d2d0f9190f46d9e7708b5b9015aa245c956589234556e67ab626d3)
(br 139
(k 8 14 0x304cf19e668c18e8cf56c6c47582f315e079a55623f54a3b4fd40abd825c83dc57c6d26ad66bec0858db3c975c846d1382a744d60ab52b4ada867da26ed1e68c9fa3cc8ec6439bf502a56089e95b1b66aac44e0a26b097e88109aa55fa1568da15da2560b0920b130819d88aa0e7ecdc839fa44e0a9d4593d23afd41e36414fd3cc29a0556a56089da7caf09f41e364555641cad27dab09203135a9070534691d52bf48394a46c1411b019a9078e94f4ee7ad5083c6daa82aa572d311b1e67da373515e4d5e695468f3698f734c7b9a6ab20f1b8e88aa560a1eefb040a56523ee6a9ca442acfb468fb52c04559078dc75fa20f1511b7d9ef354759ac3)
(k 9 15 0x1e61cc67ae43fe863b56a50d5ac10e6a1b35571b1e63f452bec1a4cd3b56a3b52a225aa631f6829fb433ce363b45299a7e9da870a17ecec8ebce46bb07eced4a0a6408f36ac26464143066efd47410e4f4e6c19bc2636d31156691b08dab5e6af6788088d82ae5a6115789728da348dbf47e9ee3ddf611267a4636ed1fe3b48d8db35862d4ed20a76b0c4cc99c75191128cc6dfed55d8fb07fa663a27a4760e8cbfe0a46cb93fdda4150720ab920eaf0ad0c621e373d8893348e3a1f6878cbfdaabb10541daa20ed55d8d541c83c6d5e3544ee3e41e37055cb4c475fe11d839197fc6dda48c5cbed1b7e8f13fc9c9768ec6e0ac39faa42e5763ec79aecd35287da22a58a85b8b75d94f44c7999f0769841de6bb34d3ea58e88da7e30cbb91bfc8e98616eb53c52947577071522aca526576fb6685290f89b4cc323a87943236d34f828a81a1c8c5292b1b5dc2427d8261854c8d76ff13e46c54bfc4fdff195dbedda48d1533d1b17216e8b89aac20ea95cbcc20e8b52909404f32a484a7d6a41d72d319a8e852cf531475e64f51d80816ea52d686772474f466124f445a474f465fe16e69a94b926691bfc4c89954c745293e4c92acd83aedab21)))))
(br 71
(br 97
(br 94
(k 9 15 0x4ac4ad4796bec404579ee262c486a035114aaf1fec195846a5c84a94a3a0295b05f7270a34acab3190920f01256424ff55b051b3320e4e5012332b60c0c25d561570179909434fd3ce362bc8b232475fb1b838cf41d0311d7891d60bfc58895608f13054afd0a59391d7e8a52e66b010af2c48eb05fe82a0612ac10ce578fea57e8731fc46a5cc72be022f9588dcd4959294b5358b851b1e3efd041b1e3f192b62e48bc04832b84056b2d4f505203358fc9df763081aae722ac93bee028711b10181b054657846d46cf11d51b0482a3a23aa32be021e680a8d9e41495a033523695c758255938609cc8b182af0f346d9e4e51d60a8c4490360aac46d82424c146d464595e4ad3346d0333a96322c45599c1cd9e60b1c4249ac6d9e26b0147582a30fb46d3360a0eaf468ab1128b117a5a4ef31e230482a964f2b09abce12162cf3060b1b08998c0cff37127809e641c8d916cf3056230507578466668b3ec236728ec6c45889c65078db3c8fa0e49c45ce6268191d8d903405f6c15188d8ed113353f4278cf1981cc4406967e9393f501256ff998fb4ae364ad0112b51e326781b055671)
(br 134
(k 7 11 0x2ad15116404cf15e8915e7b938c70ab22ce297456962aca12d5a71325e11655cde2a4a60f031da4759e414918f9353b463b3e261fcc74e51922444c747691291ad8ed4151d83c6c25d56204995784aa5d7222cd325c6796ec70814a91aaf5092752c78d8c22c95b1c548192e2555f0733d621e28d3b43eac44c8d32bd1b012064b9a63b535459d56b2b)
(k 9 15 0x2bd1a182af8c9a64de4f050af7da0215f3782c5412f3549d62445052641c60a58a22f35acb42be4e22aaf15f1b7d8a57fa0ecd1053fe4e454cf14a731fe3669bb4415828aa361624d54b2722cd322a4d5414154a7f10560a0e4d62aafb18af1824bac4e2fd0b11d66a0eb35668668cd9acdc8491d99c654a7e9351625ca147e92e3f59e41c839f679c555ecd115579199988ec0466bee4e2bdfa46d190afa5a37359ba95024b47da6a296a7bcd0146c5448a0e14f8a92e53d4b3579b3441e364d5f649c244b99aa4f2d9589ac547dc9e03052b68d867cd5f626afb80857a4c4b8b960cd423735b1a9656fd4ac5c9592b7e9137683f99c7dc24d313d4d50593a576326a3689ac450926b1966909445db37528559321233752b3414b2b8dbf48d8ab246260db1b7d9110594d495559c656ed989012c4750a536c14a389529656fd036bec498db2b8d9294c5352534716a9294f82cae26ed608a12942dd9a52a04808c195a54a7929af9114d6024a9470a58092a7f7dd8c469f68726a3e82e99d011a67d5299a4ad357687d2346096252bb45bb350216ea116e9a9a6a536851a34529fcd34652b378a85b9a6a51374096d4aa345b846c454acd08ad7e563a88b0b32b5bbb4273177d9478d8a3bb5410e32995bf60f030b912795ac65a12b8e99ea11393ea124b884cd59eb105ccd6568e8b947672c14691b15e305425c8a3a6a7558bec2355e4744751ac1455422633512e851356092e9558cadfa292fb2bc7dae48d860c165625c92a2a82b05f6b17692b1111f6a18aabd9ac7)))
(br 105
(k 9 16 0x4145c8f352ad48488b529da3b437a963e21715304609cc42d058fa956a9f07ba2d4a15f153b5051078ea0a57b54222f38ea0a41491445daa5548829da911fa8289dbf43790b76917054fa958222aaf20a8891544449c93c9583054fa956a24ad502762692ccd2743eba25ccf3065b05097304a582bf41f54a42d07445aa09d4b99e5054a6f19e3c54a7d8296aa95ccac44480b55053e8af44d15768ed276d58484e617054244151d809e22764a35612cf213075c86a9092bddb15213075ac349591541e123b4d509d2b516274f67d8992722d071253b64f2b1053d95645c4d4a0f73d9f41cc4fa1e2a83c248389f5090f27e6213f3744e22a55a884a350511b13f15848b72ae26ed2329593721cab988ed41e1209f92bb505938ed89a95823548894a6a8a5829f498ad57303172355e68184c9358ebf4514915695eed8d83b55210193a76d5569ec46c8e9aa76ced5b090fa212cf56ae63e2dc236624158224b0d06f4ec159eb90611f443cb72d926998aabe5633c67a740b68d33d52608c10facf4ec14849151d56e1f509468cf0b7154cab45484cab66210157a84a92124c8faad8a8a967b5626c7)
(br 85
(k 9 15 0xaf3dc89c3444d4b031177d885a5438aa65642c9f11d7baa6620f788aa492c0d4ab90f743e562d453e22a98187ea6a3ee2f1b43c11a3acd56b032f92b11195a2efb12a5487f2345aaa4b6257113b45acd4e3134b8fd22e2be56f32224455e4acaf54a2efb15244d161c42352a54c456b038a823a8aa0476c45532b0a93f8f34096b1715222a8ccdc8ca232b458a95ac0d4acd15a2b626082cce269722e3ed520ed86c4cff1b10b95886c2c76aa626f75cb3c4696a7b8a38da560ea57bb40eaed859faa511b9a851ae5da9f2265c82173982a6a8d053d465385c754a295fa3ec5241954a5cce6768494f8ec2d1376a062e29427c8182a34ad1fe295167dbf49894f5c91b456127f9f63fc528ea5aae6562042cadc2d57248cd626ed81b042a50e22c84ad55e45c2568a8e99a5ccac19b1f45df62be164d52d4ac80ccc3f9524696c4d51d7ba130b89d6d2e2168b3ec51885ad606871f610b4a90b42a5ca6b908b3c8821178197ce2cd989093f451c2c84c4c7ea12fb24b0310951a1e272a321e33aa6363cd131fe899133ccfe7bcdc46e0a272838c8fba0c2d1681099c151d898972bc54a168b2d656f102de129743c3f656af2988907f44cd481c956a26b174951d44d17011131163ce130ba58fd23b0b10b8ba8c9b86985a2e664ae1e19ca322c7f2d48b96a7daa6364244cc7f9ba168b152b581cc54a28c7f95f2b1fa84cdc998a5106afa989ba02ff2bc809394762e8fa95470b0fd5295efb0f70752d672a3438f72dc99939519354951d7bc2c0cb394596a7f5289ca8cfb26a4260a4056a8d57c4c9aa4a898ed7f8ad4ac95adcfd1171952c0d82bd)
(br 99
(k 9 15 0x2828ba6a8ebf44759e60c14309053e8cd76856c56131f2022e47d82a12355121356ac041f5622767d54c162a1eebd17a46c15821aa912327d11d27522464fb050fb0117a56c259f131fa5495a4484d57a82c258225c8da131522a8297ac18985c952cd19a84c547e849d3b2b76b052703212212bd12784b544d6121525ba6622cd98846d730520aae8ad9ac259e212cf0cf4d59a931062134f25c84b3d464b22a6784325c892123eb3d4615258c5454a24cf4996c5b85bd75359293b24f4917a56cd6128b9ac5897a5ba2e2623a5c99a97099669aa334e33112680854b3622152912360fa9d93ae60acf1621f55256824c7b3ea349395246b54ad578496962dca92369f1166c5656f322a0a94d59b1115315466662b4bd2229ab345c8a966d1e3613584cc45495b1593856a2b3b1cc4d55b1307ea655acd0b18aabd160b97699a5ecd48aaa48bbf52703064f0515f155893119b15549945893120ac120acf5c846c555e15f151531166cac1473ec4c9a8952447da3c256211a6a97b1317acd548c157c646a91949caea6b1f3d8bd17b1317b274b9111454d622cd1374666b090cd9ac4d9e1625ebf4ed609132444c9aacd2bc48952444da878aab50611a7e9dab12a44d62657ab46a8f249d4f47e1297066cd51a76846cd489aa5aa890ad589054684968e49e77092bd7a07d4097b2776b0546fb)
(k 9 14 0x23b0b1e70714a838a58991521c52915445332b040a9546455392b527177d88a93549e2222a52c45532b0a9223151e2a54988aa0e990fea545c5de6cd11a4154a15a7eca47dc15261f47ea0a9520e0834690752a04958589522e26a309c9ee8328d023dc40a8c7ea2d4a25a8aa0a9549bee2ec122e0d28b2028ec5e1689845c2c9ca3a0635a9173580845cd4ed56c4d8246c768768fb39a9876ce51d8b832a046945c2e0e23289ab4608c180a8c45d2b85880c5d2b938ad4648ccac8cc1e66837d84063a85cac11d80a172b3dd6c8c90514545c66c28088ea0a85cade2a525a1ec8b8ea3285c1de6bd20a548f7869150a59991593c44879075784bc9caf9588ec1c999ef2b45af5e611595b3430616839051074e95b4b8980faed60bfc0b2ed60ae45a932768798ab36569324a8c852c951923288b366223256c2410e76cd8a88ccec5297a76a0b093fd8226697c249da66cd838a28b16acec1fcf79db343e91152a6260bfe564cc8a9fc5e899669c424aed415829d89a2e06b70498fd8ba9427dee42516b11177b84a93e415531b22ef749ae42668dcc501424cd45af5f622c46d3e4b854c14cd085a4f0599a5cf795ae4939ee44cfb1f689a4f2b4b89a9cc84b348ca36a545af5e620f174342462e548a54590920a9aa953f0b3cc8687d54c4c2b445a96162128e9154d5054754b0b12b138bb0482a0e49e122930924a8b93545e13372123b51766c1e36424848fa4762e4650753d16a5858f71bc66c243a95aed0a4c6cc62025b42ea67d23a1ee7d9c8939f6031789af546cf)))))
(br 92
(br 131
(k 9 16 0x1da82c6df69304a5da84b56064745ec15e6b722e20a8ecac4ce5647616830d5415524851d5e9ede61fa2f68a45cbd82a0c45dfa45e0a937dabc4f92a3ec7dbf44ec3b68acd41c2d7a2067b0cd90a1a4cced5ec2d6ea30f39f91f2dcada3ea916a7117b21047e5aa98297a2dc82aa5da7ecce562a4fd7d8fb5185f13f21b5f769fa21a93222869fa972fcac888937ebee0620aa921a829da910819dc9546903255fa0cf052061be56ed47552931fa2448690d829da7547552a38db0c16a9310a829aa973b8972bd0209782cb482bf4a2c352a0814aabc2560a12b0599905354a58b8954148ea0aa561a5c9e93d8290545e5a7ea1a2a63a931d84352a829aa39abc435624fd4aa30d521494a0a9595929505171531d1d90d0ea878ec6aa0a8e9872b3ba4e3613954c14a08d52962f1d11d8bbf441672414d58b96b0d858d523e8d93396c14a09871d1523ce3a14196a7a8eaa5ab211aa8296a46d8684c347e9ab033db4c6a9da0a521e6661cf44e53d8dbb44f90f2b31f43cb60a3b4c38e8ed1a72d25a286525160afd1f65a9da2d4e285882bb5fa9f1aa0fa0fe9342cf47d96a24d2b2d82a3a1453a9424456a9320a5aa7c8ea5a82a0ddaa9958754a51d11d4fb349685ad0d3e2d552d59089490910f115699a1f44f952b59eb5412f4ad43b190e7f2a6221aa7f94bb448d4a262a2c8dda30ced94bf606217111a6b11a6752068592169b541e52d34c9dd45ab092524b5114a5054ab0c4f8939484bcee9321c9da229f82825e94d3cee93286a8a7daab5083918b5958871095096a71a1911247515493985bb61abb)
(br 125
(br 86
(k 8 11 0x10331c1fca95d8a967b54818ab31c99a4ea32bd7a40c53e06bb33c4b88d9e59ecd888bb27cc715e48d46559274191abd84cd433e2233e2e11167b553e4d58e17624d9f11548af13346aac48cf64ba8d7b2d12e678975e88d6391b2550331c3d99ea988bb431d6245c8198f3176848d4655cc57a0c1106cf7b8bb91a565240cbd146c70f246a7c9c917a7a461b53e5321631c63b3e2e4e49f8f88fb1c5d98ecf91a0e6afd)
(br 149
(k 9 13 0x9331cc314a4b882cb482bb4fd4faec5d8ff2f52e334a53f91b2ec60c0d3eab0cd49abc2f55e08d2560ac10cd8d9177b8cd578af3dc669db1b54b3d261fa76aa50320a4857a19dda7ea5d860b1488b14a94a7f0c697206398ed3f46a9fa76d0cc69f1213390515230531afbb4cd262fd8da4d760a9969fabb0bd578952f4673cd2f330ed3f48d4f88d262fd4a8cd3b4fd54c6ca39764852e2222ccfcff035597c3dc66c6d266391b1da82893c5dfa97618a916267a544152aa519e294cf54a4c85a5c828d54165a24f05769fa9f5d860aec1d4817699a7b8a927d76cf11133c5ebfe667b9211da7ec2e7e975581272d4a91b0520afd0cf88b34bd5794c54a067ba5a25c4953ec72bd7a17b211565799f116689f8cf9993181c45da152bb152c72873f23e2bcc77fccd0305f2852e1dabb52863bb583278284fd5f0b24f1718e5dc7dfa83)
(k 9 15 0x4992ecf25e12e5f1fac32ee7e5784694afd354ed67aa42360a13f96c45176a91b45dda26a8d295fa9f15e51890bcc4fe6a96c052e1f48d4faf482851952757699a0ea9f25d7ac72a65e8af8b860a8c976389098ec118f23176cf12584a222f6433fb39032f49899ec71565192a818a32bd7a19e8725caf1faa363dfc28cf32ed2a2aca35e8a363c7cd63b4bd0a93faac54aec2f546c711b559265db3c4d52567982af238d53b433e6a52bf49185f4b9830319a4b4cf6a88d91b67a34a57eaa455841b3d5e2bca5518af33c33e6a84a0af309399caf9a8ff22693cd52396c052ebd202202979a8bd28b116685ec9c5792e8d82846c45da33c41a344ebb467c144d602bd7eb1ec2650a327c93b68a919f352f45ec86aa2bc3b58e3b53e5e9c43cd7b0b2065e842a8d8efd358c7206ab24281aec10a4e54afd4bb0c4fa42818f38ba4cbe2ac930d6a304bb0cab2bca38ba5467905578cf2acc32ecbea9097618975588b86b9fc0546bd1761271748c90aacbb2fc0c5092e5d8f62f488bb4fd51b1cca1eeab28c6687ec04f38ba5449d86679764455e908bb414999865199e57977119f9051eeab12ecf19e82abe2ea9099aad2e26a8d3cd5e2468ba7f0151af46789ac5d2149d5e5da7c93896a0aa95e99a445da48d177eb1ca74f)))
(br 137
(k 9 14 0x76c5c33e0279af45e99ac71e633c829e6958b84baac5283eadd2ea35e8334ed989fe060d382a5cc10cd49b3d8e651aa25ccf8682dd4a4ba8d7a33c972bc4ba8c679354bb4e2e34c978185ea8cd311ac112669b3d8f4f14a4e95e095868b782b4d2e33c2bd823359ec749876a5c5297a7f17a60abc1daf74ab3d572b067aac2bdaa33e1ad34a83f87f2dd2eab12ea35e8a363ab4266bd31dfe254bd31d9e2a45794669c5c30d2e5783dc9d46bd26a4959a82b1c55c0c5784b99f019692d6a89733d9a18267b1d038290376d84ca40c6198eff0a5699570f24e878f37b905698d33cd8ecf04a99aab09582b4cf367982af9583b59e435a6950d55b9a6a907f5195ebd1e6304cf9d8f395b1d5a83023a9ab359e9363854882bb582935b8d5122ad1829d067a561a13acf82a5da6021c9eed609053b59ea117a91882c6c76a4d9ea909e2a4ce3f96ea505eb3de6414952d4a13d8c134c86d445a9c433e1b2195a5d861a6972948ea0a76b0425a84a5c54a94c16196c9696e69891af50d8f886d2c41583037f9ec5e91d529053b51d60c6c8697a528ad2470d69c2d4617aa334cff43c7fa1e2f4ed17a851da9525a76ad662972668d9ee4c52e4748ebb5fe2a61e2d4819257ba36c33fa9476811a499d4ad9aa1eed81b04699da6689734c929daf74a82963af711b8ea5b053b552424ed3dc4e5354690f4ab4c42986849db1b86b3d5677)
(br 143
(k 9 15 0x1e6bd2462d50579a7c10d4152a9769882a5c9f5d8a52dd862f4235e69f1870d19e34d2e9555cac30cbb5094628d4a25c4ba8d7a30ca363848daa5296abb216a30de8b96af34f9045184bb4cc33cc84aec5d89755cad2a07f528f34baac55946c35e89a89d82b4c30546c3639941eef3558b5266c75d89f2f48db1d46424fd19e4bc345bb1da6ad12e51869c5d2a157171fac3548ab30d7a2ed8e28c970d330cab8ba544d5fa4b5aaa91463cd335589761af43f5055db1ec234cc30bd79aac20aa554aee7a20ab71623cd4a354a55bb4cab1aa5292a1fed5334fd0fd4ac1666bb0bd7f84baf6020e2972ddfa18e4bd8d3f34e1a12f2d18e12a5e9752f3309ed8d4a678a2a5a9560c9c4a9111435986cfe0ac395827d46ab0bd99a2ef3212518b75488ea12b763b4c5498ebb56a0c8792e5b91b27e52c2d463f486a1486a542a5e7051093d9e6d5082a470d3d89758a8c1ecc14e90d92a0a48ca96aadda620a9731c5285a94a82d0c215052963a436027b4b8529ac3b505489052f6027b51d2c548f34c43aa94c151c6c8294a3f42ec150117a7e93f2860a7992c5a905434fd509ed2f2b61861ccc5a9871b0d38bb04878ed212769ccc38d861a3461a55a6cf052c2d4612e61798612d5a60a58ec148ebf482bcd873f0a38b8cd12ebd12ed5216699fa9aa54c21468dc2dda4d4a942cd35a8fd1da7ea548daf587315588e9e70f12166a6a14aa98e92192c2d09054c754a23a9f6ac0424a61b1e528e9331bc4ab0e6a1873552bf416a292fd61cad4a27c61aa4c7678c727c378fa618952956aa99fc142d4c3558a4ab288b0e0a12b254247eb0cb535646354a120a6aa5c34e9e415869567c357677)
(br 149
(k 9 15 0x25c82b1c819821da79b058e18e8dc159e9320a354a920a9d21aad6785f1b482b056e4348bbf44fd4f4696267c14a090b33e2ed54bb4c3050a2f52e33d2a33cc19289535443ca69721e3fa9482b0423a66bc6363550569b3e2e43cf712f3f093548fe398c12a5ff1b27e9898303769030ed819033dcc497206a50ed81b056aab0752c61a47616444ad2d48ea9433e1669b5602334d519a27daa7d09327e2225daa4f54ab58185593f1d246b1295fa4c50f13fa2a62050a4cea559c69e1d44963688d7e4f030f2097254a6ab9fc2dda46d2f33c85cfc2a5aa52c742850f4b84aa7d822169f21e60a4d4b2782aec52854a0a8d2956e222b51da3fe0ac11763fcfd8d87541606a503b48d54c6e0acf498206677f86734e7e236a5304fe237051a70d67a34528bb9f99e95559011a7114349698269c148ba3afd2225ea3a254b58690d45c8bd9ca182d8c8290a4150d5a9c42027fa963a2d61b214bb0c60882b055e3043b6623b582c781881af44953ecd12e60c146689f14556add118e93f82b1c49d8e41666cf0bd3563a3352517a6ac76163362217a92c9c2f63b3382abde643caf304cf15e879ee306072518267c5c3061e42ca54c4c181bb55621a8bb3c2c4a59f99e9706d25d5a2a4976a94ab724a6a87d45d2e09d6392b051053c62f0d67abda6354152a53ec1420aaf33e16354fd27b05878a50aa859fa5497dff33126508c14fcaf21a82a16cf4a94b25093c0c55a0b0b9f99e1525093f4b52b3b14a6099f278793148c97152a57fbb5763f44ccd382a1b3f0639a71782a1acf12e4143dd8d8e3b50527f0d5dbfd8683)
(k 7 10 0xf731cd322ef31824144f89aab58f0924b03799a73b0f7798ad21276a9476b0606ab1ee5b99e45d5e33da617a2f5fb330cf5ec24ed26b17b082de7ea914657af44263a1db554d64e9f266849db031a657c5d5b0b))))))
(br 86
(br 125
(k 9 15 0x10313525622cd11f44d2e08799a5dfe25cff52af45288aa94ed8b84aa648d9454d52aa56688c92d4d62679a2c8394a1fe8d60a8c4d45d32a0d7aaf0975299a549094f86aa5d7a1524aa4c4d52a5ea0d5ecf10b49d4a2ac6792d88b559a19a7f7f849a655e1daff22248b555246c3faac2542550143cd61207f88a559ad5818c13f5010a555a6a0899aa1dab092bc9a8874a858c65094192d80bfd7abb1016a84aa8c8ca2a83768a08b12f646fd45491a3249e5a49d198ab542767f6a8836783f9ec93a0640576891234ce7ea7a5c59e7e9b88da7c5423506cf43cd61219e8719f350da4d5124d59ed51464592248d294388b11aa799e879ac5626305012464ba628090143cd4445193d9114652e44498a7e872465a11aa3083afa769113388841d6e1249e02879ab542448da54838cbb5fe11a93b0501203351069abf42554611267c6506ed0839aa2228c9da0ddb155791511355848cd506cf1237e854d151588a649a92d2a425d0e3d88367cd6222548333c26a8367aac284286b6899aa1e3246441aa421d1220d2221d43358ab559ac7)
(br 137
(k 8 14 0x8a9129308ba1b0b4c91752a2ca912ac1116418809e3071da20e6ac151af420d5e498a9086a6b093b4939ef1735876c353341af546cf0ff8e92d889aa4561a45484a2ad5099444a54566e4e8776aa2e0615e52a2d7ab718266a1a304cd4592a25c1ef354b6021ff2d4d4ed98845cd4ed60a1c4b8ff458fe1fc1e4fe8b8e9daa55eaac6099e33c9d4b9562355e27457b548a87776c0c20d523b8b1245170d5bb4c33cd6958af2d88325c234998a99eaf6991f3fc3553584b3c770cf3fd625e837a447f9f51a6b5183fd625ec648d0bd355158c87ba2a8d9a9454556ef3162455232ddaa234b12644dcc2d521a6abc522d3458445358483fb551507f9ab04cf4189a9036ac5c454fe990fe8b2fa448a92e67b349a88b4251a4d48b3fa1d56c7)
(br 131
(k 8 13 0x60abc3546aa94889336ab351703081916cd5b87b1aa8b1e2bd1e25e878af5aa8357bcc6684ac6c3b4c278c2d7a4551b2370d1098daf59ea316e355030cf58c361222c8aa554a57b4c3f59a2655e3b5fe1e26ab34af1457ebfe161234cc74ed3c4888998e92b76bfc3b9064388357b55523fcaf20c6a9ff6325a76a1c8ec2c3c45bc268a6a86aa5c950ca6aa655e48d1b3c54a3f4ed4250f4911d579331da99a0dff2b5e8438fe2fc6c2642568b1166bc48c9154644ac459a22b2f84b5606334af21c8192621cbd4592324d034c96a3fdda5f1da7f899668b184a548e8ff768514fa4890f2384a0e1abb)
(br 65
(k 9 13 0x9f6099f179db4c156c717aa58e8cd88893af467a7643a4e0eb1d3542acfe67cd59ac784bcc09a9aa8ac253ec726252a2ab79d8bd17a5288bcd58213ec12de2b0922acd3fd570309f608ff1fe3fa957a6987fa2c5289f2833f6689db561222d09355ff0321a9f93ed35b88aa7ecd3044d582bd5788ba7c4254657af59f0b06790949d7aa3858b7334bd79845676c710d5b8356133b63a441099db553ea56987fb543c54a849231234b6a7337faf417a6ac8e130d1fe10f0125aff998ff10f2384b1d771f10d23e7bb556e4357609980aec5bb4c4467e67bcd8e21ab7132bb0993b57679b1e4e0fd47576f11035b90b40d76d503fb0487aed16216bb40d0f1fd7aab5290309f88bcc4560613e67c45e6c721e2561629463a65fa1f48b18e9981aed9a40cc70a55e98eab23a8885e9531d446665048b16e4c9db2323a2de224751193848bb6333f2328892a5ea948a202bd1524d545267755e96754d173128ab1c8caa85497ab73084cd56233f85aedfe14a42c4a952ff6a90d354f13fd7abb0d54356e6798e8bb4c8a93a2f5e219b0b455aa1ab1d45467a2b1163bcd5f2b)
(k 8 11 0x991aaf345b1c475a66aadc40d016a9dabb0d55b878af4769fa8eb05561db0b3f478956769ab031aa8ec0576a51e619f370d24b94a67a547984ccc6065f5590b3f4889aa52c0d76cd0444d545c0d6e30423b335ea944b94acd55bfc5188690b6ac045187b3556e9169863982ff12e67b343b410b395192e535ea955631c7e89186a134916a84a548e97a21b096a94b015d85e92a3fd8ea30a5334ff51863c246097a424ed63bfe36335e6ab0ff1fa80a9480a1d7a203330bd80c258e294869facd132ff14a48e1a4cd8f09086c24c679a1d2abb055a2ea54a9013b50963b4cd71f)))))
(br 80
(br 125
(k 9 15 0x41448bb41fd16a504f92b054688d1e70b3f47994541a54234fd39a7d4a27ddaaf1354ac294812ae6a2ae568324a8a95b2944fd4f8aaae6af357b3422cab52835516a5589053b44d5e6cd57b3c1ee8728c972bca57e89ccd42be6af36690514b351fb0122af309ab35e7210fd4b86b33d5f2b4a80ed4d68e1edee719f9dc1d4877e875768873b652829bc3b4fd4b8932acce3f6025f81845479c848aa428166cd428e364fc51c6e3e20f1b49855abc2aeb20f637a355f1b67c1446433c568e25c6799e56ed54b0c566162373d9a9353fcc324a1fe9f9aa956a1867f90352cf424f032a6c649d09859f60a2bc17e0625c9aabd2ac3424515414a88da7e6a13e3fd8e06a57e92113e20a9f5789f46d4b2727e8da421c4389bc53dfa5f8182be8a812ac838be254ef1b54b0c95a6a94935257278c8369f45f0993ec8c27e8ac1216a590bfdda0ce67a9433d56ed22a9907f5289529e53d2a819a8ab3fd1b236465fe8b76c8418d022053255c0d9abb033d52454cf576327d0c322caf4256d8a848ca448ce58225646d099aa72c367a344b98244d0967a760a1122447d8a99f133fdaa224c1147151053e85d92b2920a949f69e0eb290eb3523e5dc168ac3095a08c1828972366b097e85dc9495976fd1562ae562accf41909256a7c55e62ac84b3d7628c46506af08367aad1b3522a28e17ccf1fe6b1555b559ac7)
(br 131
(k 8 14 0xf3045d1b292428ab5494885a2dab1d79b34518a3588812548a8d547642f357b3c81876c0daab715286915898fd4361221254ade3ad315e869054752143476a83033d824c9eb7126d31fa23aa5698b713f82886cfddaa93da5c7e9055490d3f52aaf95876876a460a8eaa42bd22951265797c19c5aa264aa8cf6778d87e92b76ccc37848c6dfe930a98d9a6cf23a162930a98db3cce7997c66905474fd40c8ec84ce23476a3aa5489ac2b905334829fefd152ed9993334d9e8345b0c30cff768529fe54c1452894a0a9561894a55fefd07ea6652cd0cf8a8c3949feed1523f502949fe8dc76563f4cd11b8a82fb0e52ed81846cef1d07f4ca3acd90846d2aacb0d090af4a99a5a96320c712068aa7e90a5587291331d16a61c1428654a325f2061fe1283b1854647092128db0ce285bb61abb)
(br 137
(k 9 13 0xaf08aaac455568323aada2af357b342955e09ac151a07790c754a43d2b76a2d56c1095419e64158234cab45c51c3562cf1da6a8af1aa5a9da3bb4e1a0d32fc540fa7776b043b556a581adc7890108d2fc0e2a117373c47d11b549154582f9fec1456068d82857a36a915e3c52145a963a242ff23a22cab8bbdc33a2b0366846e3af71561eeab418cf3fe3b210cf8d93346dff2b1562acee1297f9dd2217c9abfc25c672fc5657037689590eada5c849095191647da7232068d9354588097da620d0157c5420d5e8d8769d4837b8ed69b3e1ac3067a349921e41ac4678758e8cf58a761a061927193e822cbe654651b150b74e91742422a919aa2c4aeba4de3a1234f9aa72c346b0407d469ad464ad1b23628cd68d61848a1261a3484a329d55b3e0a2dcab1172310f4061a22d2234cb73e893a3255c143ec0445906f357c545186b5788ca0c82a029155b3daa234d522a3cd9eaf2324266a474339073567aad9ac7)
(k 9 15 0xf319ed3052adde623a84b1da620a79b1d866b1e631cc1698ff19f233cd868b20a7b9fe7983b612c133606ab08ba1a44abd9e294818af54b556e14a8b11a7691952a7c57a55830b0d53b469c756e3b5762acb710b7688146e0a27e929e30b4063abb528c72adfe13542d9e3f5035290b27f0376aed9a0798cf0352881c14fd609031295dbf6474f11b7ea1a91cbc4659a7682adda94a3a717e9293b61a22c2de06638a98dccc4aaee0b3f14a255da24e0a31c973a8cd3b463c75050ed81cdc30526713390d80bfc0f131de73323a2ed4576c6e0acf6185b97705176ed17616ed563c74698ab6089f5b833e8a811da8eaac879fa8ebc576a518223a7ea95761ab0122efd69831e4f0522ad513a529ab1d79abc1324abf48e9faa505bcfcfa4854aed5dbfc5587b22c22a92a04a535616f35790b47467cd47ea067f8ff3f58e990f1819fea5216819feed5db348e9177e82955f1727e2359ec78293f33caf86854894d8d2afd27eed046cd4752155258c4cb358f1d27f050bb9fc35fec341cac474cd4b96e152b731d4610d6a9dab71625b96a2d4b776c246096e256b74fa95a62dc468d376b044750545612c73355642482899932fd7f90584a54b526a829fa14cf13cc73202829fe799fa909ad3ea51e6559356789531c84a17410f18698f1d4c9092569919e79a7d4acd5d8f734cbb13f9199e8ba8c43a54518cd43b1c7b8a94344aa1b2b4b87ea1b2b698a912b0d5d8ab2ec8687126a5bd8dfa49d3f2de0b2b63a0c4044064248e1a7ba58c7063cfe0a4fcd3868d31c5fa979587692279982a38d8c108dc158ecf1a6638ed51cfd561299194afd13f5498e46e1b055d9dd871f))))
(br 131
(k 9 14 0x14a2944193e79b357aa30b111a829faa56096ad320a484bd1825e99a48c6c4fa02454cd133a2af5070b518fd33491085af53ea3256930fd28b05608975e9214459a837d88aa0ac135485a324868a20c8b96af4999f628b11549290fba2c8616cd7988a92b82a1ab569abc2a4ea438878184ae0a6f10554b3c435525aa1da619a469fa2f50537a94b790e434699fb2b37ac42f90d3b4934cceea92327e91569a36454fd435624153346c4697d52cf458f30918dc7c48a02ff33c7d90d48a02505054a5e66f518a52d469aa44a4ff99a2c2d6527fa06fb252334bd3f68a10554cfc20b4558b4e1a0b1389527eccdff2b4b817a7ec066679a2c489e6fb46c454acaa65a544d320aa98692925b1166882a53453fdfb2b57b0c516121872d389458587112920d5e5d27dfa4147f88310eaf6acb4ed1314a6164146acb4294a32393f458caf67e3f4ed10ba28d34ee5a515faaf082c6e5a76929514972bdfac30829da578d53b506a99685893e4b985faff115444e251515859297eb36564541fe2227e328ab3446e128aa52ed11b8a9da30e8294bf6060c33fd332d15257a12d5084abd1996af43ee169685ac2e520995ad1450cff2d88820d5f2d6ab36423b42d4fa969faff146459322164b545a1c44bd5ab349592b8d9a647c76aa48d87196a7eb13b891a234553c8dd0c5a9a72f1da88cfd0e246acb4d2e2528892d5160b2b57b0c2c6462c65e354b19dc261abb)
(br 125
(br 93
(k 9 15 0x4b4fd42493a530b26a2a65b111292ae6a3f52763c545e9da2ad9a3b43b52e67b34e23b553212ce19c9721c7f8f8529fc938f39fabccf238bd4b5211825e99b0906790152cd57a6685f295db0b19a42ddb151094a457d4d7a8198efda79945893f3060a4b5aa415da3b48dbf47ea0a6a8fd4163727528bd40c4fddb1123f0517a33cafcc5da2adfb1b618fd2f43f49f5eb045e840af5faa584888d3c6d08190881133a7a3eab88a5c88b3c88a42a5669dc6a83fd5305212d5968d53fc27e12263357f98c579fe3fe62715e8a517a63c25fa26490a94389fabd3559a891626a8ed1568dbf45e9aa8dc9d4a12d82882a95fa18241c2d7b455791541455945152c782cb482af4948a963bb4294aa609054a55efd12623f0514afd0ca9888eed3f88fc14bd3b452956fd3bc6d8641482af45ea0b2d0fa52a0a0bf3129636ed7f83551b2f9fe678fea52428da2a33e22af19e24a96c4433e228acd4e247dfa22a9f99c57a7f4385aad9b2b0ff27e31c9fbfeba7d8284fdff2d6a812e67a46c32be52b10af3064e84c14a2a82a57e8c74fc2c54b311aa63c9c13f3f2f92d4b92152bfdda30433d064b94617c974fd56c311218d2e60bfc7e8aa13f1b0be6793f453fd82a5102588e2283453fc4ad53399068160abd7a0715eabc1da6ad3e6228ca18d527e96a66ed38d3d2e0e2ed4441d69f3567aac48a959b19)
(br 97
(k 9 12 0x202970bd80bdc15717809e6af1da828cd96860abe4e222ed19f0554857c05fac72128a829bf488b352224a2be6abd0fe579358fbf6021fcaf24ec779863c547699a2a4af7ea4420ac7968c78abcc31e5a2bd0512e98cb57a2bc57b1dfb01a799481a362f61227e4264f55419051fab11faa51fa768cf82aa5224b53518e294c193c14424f74b946bd18e55bf60246c67b1c47d355192ebd11b90a1233d3f88b35e67722a27e93abc76a0aa94182be5b053344b552ed4884d4af46c543fe4f054b46392e57af602057c456b2d15ebd0af8d9411414855f3563b35e68920627e973dcaf0cfa1b1d062ac4bac4a52be3dd06a922eaf488af31c33d8e57af5e719236818294eb1b3f822b1f3d88f9cca92f8ed236cd67b1d563048fcb46683acb5da7e9c4669db214b90524b1509305354b3e0b2d0d667af4b1a368abf48c9419093f33e228ab355f2b)
(k 9 14 0x11247d2f09266448a1ccd2eff1337fa0617cfd4ba947f94a2f890a22b54bb34399e6418ab3f4a60a7013cc830fd809e689a37590477989acdc9abfe030944841cacf31191e70bbbc844d525859fb01529212f5190a526a88c549aa22535591549852aac85af5072b22a426822173f456424ae22f366858a53150a512641ac62efd216498a528a831fe3f68a9395c14515e62534f465461948c9ac514cb0b41af582af0f75895620a7eb04bd5299a1cc334a6ab09ab365680a4c25711668669195ed151b45bcc8999a2f515222cd95879d16328357b3c4ad19236465e68b588835488d2644659a4baf44151a2471f20aff2327d5eb0546115a797ccf04e92f192253f0912e25e6a8288da329176bfc7f829c7c29bfd2e2227fa3f2b111419221ce8f19050e6731888918c9113ce2b4f2f88b8838cbb495a333528e50c8395a331167b355605358a0c7990620cf32fc54469620833fa360a4648b232835eb04222cd79853558cd1453368679c6506cf08166880aacf320d7a28c3499a832329176a255ec7)))
(br 137
(k 9 15 0xa551b0420a86ac5a6498419e680af546cf115305263dd0543c976988799a9354867af45eb0546c719e1052d5821132116a469152dcad9af34984158231e2af3458c71a72b0c122ecf519a7013591514635495a95e6cd2f43593345e16cf0c782863bcd7ac141abc8795e0916aa242a65a4e92d22d0986a5c86c558e21c38abc57899a5a8d2fa5c4661e3b5ff311014b93557a957a17c57c541ee8357a9484916768959c56a9766882b1c49517829daaf04d4ee41b1deecd67aac25303669da2a61a156638af86c1499bfd060f766a1aa925c182ff3d8c18da8c25c86aa4eeab0b18683da8dda91054bdd5683a3899222ab4548b92d63c141fccf31ca59dd460636099e6b22d5e22caf55825ceea31feaf2624baae5a18f2718f2d82af44b4992362249e0a4151122b59246995a94b49d2325a9733d7b0d8088b88d9aad50507baae2e22d1b2be42cd1357b8cf22e6e2bd5622c7f3de36bd12f4b98267857a249715ec1236cf5e844abcab2a59ac77983b50d416367f152c7123305030c79bc55621dc7f22e4ca0a5f5487f46c3fbfd4a8b152415822c50d69896c14ed2d486a5ab138876aa47fa9642970534b8c725dfe34d1b67aac26693aae83829050c1828cf5ecb49a88b82c550d8091b2ac8b2428379abe56c3)
(br 143
(k 9 15 0x1e642d06668a56089163a8c5884bac44fad61209da569f7eb054ad308925d7a638c77f9013c4975294316a9728c294cf3bc6c8596af366aac3f5624045e92b34cfb05256fd529112f4993cc132ab8dbf59a2667ea327d1054364e195fa91a65fe27c4498252d0c4492152a8c5e98f331fa2c49986c8cd3848b12022567d8290124f055e9354adfaa525a295234c8bd3f666ff19e26a7eb3d562569952b34294ff2a69fc2c3f4ca8cc8d7a17a58c8e1a0bd8cc8d8f094190d4143eb545e8fd414faa521a2d616103352f4a57e92124b0b0793c66b1179b341fb235e93310ec110b5ecfe0b093baec18d1731d4631d562c4ada8cab7983999ac79582f4cd999fa51b1c4367e6390d3f4cd959fc224cf306a63ce7e63a1d760fd3b458c350528d222d4a521a7b0ea52a0a5ea8e034b06094aa34889fc15e71b0a5b1a66698ea18e86aa4b1258529d4f72b1fa829a67b90d5192b4b8f72669734e022f4cd79aac21a969339aaf60221a91ca48d8cf3065b357e8a2d8d1b0ab31e66a2b3c9697ab68a5a495936cfc5894ac182aecee0c7549ec3cda61a7053b5524856334d4b2b14382860d0dfa10d9fc155226afd41482bfd4abb01ee66b1cad8e2022f60b3320b43256fd5daad06c3)
(k 9 16 0x9f1177ea941e70b5283c527232cd85a8d7a58b3c28e06060c15625ec2454b35e6c708bb3cc117a67983190a36697a8985abc2bd1242d0352857a959a638af67aac52901579e63dcff48cf3458ff3cd56c304fac5a62c4d5097305624fc14ed5d8ab17a2ad057e90b2372776aed4a07686999cc4a55eaadfe31c819e60dc81a165f988f1222f34b829a054a67aac878ab4fc9abc6160ed98aac55a1e8da95fa0beab29606bb668a929418f1b34d527512f46cf358903334fd5287ea1a7527f053cc46e0a86b3d528b105435213f87b3ce6618f054359e970d379a0640d05088cce0af39f89722d017f99eab19a4a61a4bc9f9ed1b76a0253d2f7e857d9e9fc6e0abb61813f8698eed58aec558c12f59e33d0f40d0520abd3f4559aaed5da946384c9aa1f49176aa429898a465f33ac47e9daa55dbfc1e6a96390343c87a223da2a67b1d5643cff216cf216819fa7fa9576cd17a0fc6766858cec1627d82a1a7e867d157a66c2c2f5122f4fd4154aff5d84560ac7202163255160acf69893c15150cf82a2ac73040be45a4b4585af4242d585a22cd79abc8693345486c9e0a48dfa0af66c44a2a4f05798938979f9771943466c4433666b1d0c3f576531635492e2a5767b7fb0d072b)))))))))))
(br 92
(br 125
(br 99
(br 126
(k 9 15 0x92c2c98c448894a871822f5358093517e229517a23622cd13e4fe1626a9fc6d9f050955891a25505528448be67a5453de63ccbea54394310593c252e1627112b8299c5292a534faec4a84052aa91e680a74a1438cf4fc809774f2025d9177997d2e2943cd018ba3f4f4644e94a29562294c182cad1ec3080af67e57882a54a4a94bd4f9012b49f09f40b041e57a4ed3e971da8913e0dead3cc449498ca7e76a53583caf4890ed4f902c124a2b4a4c667624b015ea951ea312a21443a55862143da559e4a47bb3c67a54cd4089593f3f33e0a48c9f11b48d5acf76833c7caf15acf19a48dda2565282cac47cce569ed1a23f352071123e47cf7232128ccec32b3c4fd3747d2b888a30cea1a4c154a33c66c8c678f728ccd91d4491a0446d1fac92a5197166cc4263599195952e6b015ea6cb399a4c450a54cd468cf12a8d9484ea8c4690af711f23f234fd0e28a989141772da784ed16325d16722a6e8167a549fa622548167b362211a67982515257bc5c928814c52b190ad10e2759e65a293f262aab3d2b1176833cf34a90b4f09aa7cda25a954d52e26296a553567ab4428cf3cd2b191234c66a4651179cad6226b010ca4c498a4b014ad6423f094b91f91a8c4c61a4d6123b632cd0ad2632b869354962e0daad8484b99e9549632b15e91f1274e9278487f2569f9fa5c4466e11e33d8e3e4654f8bb3c28b192052a46b060a83)
(br 118
(k 8 12 0x29531262cd09cb3e0ac309d67893c15860c6f733498c0d37251474fd1f3d9125289a9945253f4bc1426cf6449d44d8bb15240a76678ca96724649b23247d367b11faf8acc9d3e8909f85a324da964aa31230f667ca43c9ef318682a4f74f49cf78c8cf14a2c66b190eb0d9c88714a4c59e9b0f6434eaa38d85790ea326c51a2449d035e9ec81976504bd51a948189b7bb3e4aad10e2367ba9448deecf4d8972b20ea43d0deecf418f718c6794a5340c58899c659e8319ec347881a6c9fa1c4fd863a93f4389b266a967a5505123a7a7e26d9ecd3d84fd3c9299a3a92b310a94492e0ea82a7cf73f136548a94f91ea551c4449446c44c37b88d30e0a11792a0b271054fc2d46c1)
(k 9 15 0xa58f7819031ecbb2967ba267567c441e7092ecda10ebb67ac45d91926b0b518acc04af99f114da949990b0979aa464d93541c4e5a294b3a2735848a32b6365d4ad2320af93a0e261951990848e82ad1951951c05e624f3511e23c63518734dd1c8c9279abcc48506618912748313f239ec49c8ea55192126b09565370192af42f64a494a1ab44495af39a845e6a970953d93f27e9b9a9232ec266f357a327b11e51cf69ba2a34329454b42b65b350f658c6506254975d841cd5252429a88f1ee5a754db3e22cd09121335468571ac75184918574ba8c9a9fe2b99e835e89a9b4318fe9713581b3c4b59ebb12ea35889a89f99f3558ab6720cf56ac4569465652d0752751e514daf64a0cf91af4589471ad7a2357626c8d2c59f358d8a310e519ee1474b3dceaad22e217233aa5423c42c650624614e7e833684aca5174bac434a2e4fd0e10f3f4eb0c26c835691e1cd0320cf60fe7b23d868d12e4d895a0c4eb0d1e066cacea9b081d0c9e19b6340e5683568ad08330e7e81a369516340d06cd3db3e230d12e4644da7442e932d5282763261936cf13a4b49d4d90b13e4051f1910147a6d46a5928a312b12b9aa328f618a9234bd33443552854db3c4e4854d9192729b51a96361867b0f628d337f93e3dd334784b8fe3db0ca39fa94a3a8a1ee7e2a49b9694a0f68325648906c34e8bb0f69b66b3e224cd0b09d3364e49c85cae7e97256a78972f82573f859ed3e46d2724e13a7b99c644ea372b47a944949bc84caa794f30c83958a2ccc848834ed1c2f49d13a7b99d3e32cf798a509da6693a7e3214b195189f418479071961a7461888cac276231941a358305)))
(br 94
(br 87
(k 8 13 0x4944064a09f8c9c49b3d89b75a8c4d890c145d242a29333360a714950626d1909f0b51c1c1866a45d1b41c9a93548c644dc95da4d54549449e4a2467b28e375186842eca1369591a5f2d25a9fa66a58a33087b28e5f351372580ab42c44ce7e4da44a61629f399273344893f2341d4628d051058ca4a91a6acd20a4163233656811275190d45eb24cd0b41ccf82a444a9198292b92ac506067a567697893a56472d49425c734a9473580bf4174ad12a51c066a137099291916245eb32523685a1280cd5fa24a95a9e1ec2fc86173f23256643071338c94b4fe4a25ea5a7f09515599093f14f41ccd019ab3e0af3)
(k 9 13 0x3f52547a249289f8d89f7e86a95a912167f03092bdcda1e6cd09f929fb03988a95299c3f4acb553e529cc3b67e09a35c648190d93ab53e2367ba068f52a8c56841ab47ba1282b553eeb1199fa5a4d61227f75868b110b2ea4453e5a9385f9fc342349ba3c241473f9ac05aa4fc938298bf219fc15097990b24e98a7c7b93599c7c2f89994d0e3cca385cfdfa9721a8c9094351914a7591e75a392d1d7350eb9aa420cb3581dd60209b3aa8c8729c146759894a8f8d8a7236406068f23226c9fc668e3ad1926e02a392842a5c0ea92cfd22a314e4b90d41552eb04bd1e1a495db038389392e9fc248d90951c948d88fa5e7f057988723c4391e53c6c8094e4c50747c0cf70f68393f11ea57992329602a3047d1e0645c95a031fa58b3d1c41c7c41a9c339e65f9f91925b017ba5dfac30fd41d0620ad57584edfa8393c73083568831cdaaeb538a91e64889d3384e99e068f1d6a7618913cc415229f10d4255a2a48525305425aaeb06a95a47a4495a02852d88f27ce6f74d884a6c22735969033dceb86d0c4d6124241076126e7f2182bcc7591942d0621af712f3188325f233ce7f094db544ec19e468720a51e122c505336333323303418834045320265106819ef19618f70f38f88096e473f4dbf52ecf))
(br 79
(br 93
(k 9 13 0x4d40ea92c84a7a0ea396c4420f112d5470d24205daf93f41e232127e84a4f35468a514b1914a8925a86c1d4624e85a547f9074a9194ccd6444a3c6517143578ff99a0f2129a35830524a4396222ea553c7594b1941d462574b1472512742d0242cea46c1582ed24a33d07828894151a19cb114e30657050fa44a8d4a44505434a294b53e5b171233511141cc182cad2afd12b889014466a4465a44535287173ce4a22f4324a96c1e1a50c4dc6c8ba1b071faf311b7ea0246e1a4350388d650e50d1b14c8bbcc2990f071fa3ce024ae221e51b41e1b59041ea32d868409832d8c860cb5fa48c91cd613674a83f62e531119691742535869fa890ea3e96321ecf195183cd750919e95a2e59e132d117888ab25b1726a878cbb49591b4d8ba984791b632464388a72d83c349aa2e4d93195830a54989b63283bf56224a969fa4b5255064e8923e9b11a7ea1b1905f4b85f26d9e3f48d608444c74375caca2a66928a1a1c318e76396c1e0ad5)
(k 9 15 0x22f2d5ac444abf44090b3f52a0f395a0c444be464a68b8418a6752caaf84f5b6b25f90a4d1b0505320e0a92bb45a9fa20445d1122319ae92d4e519408a196d29d65113fe428d8291712b2b64af710b3a93946c15da20719149545ee1fd630d0fd405ef1750423e5d8287b8f2b11370586d64465fa2328d1760a1cd03232a323693a3258c161b470a7ccd3f8ca3e4c4eb1fa86a8e364648ccfcebb3898c6c1e64e28e7f0107f939511475b29e370daccd440d358d8f78b90326a58c9c7587328e631b2724c68ef7868b1162a38cbb44b903608f725c998fe7bc0c43875a7a8e7e4cc39c6c3aa8c549fa4dbde621d43392220cfe5192e13641bdca354a07631c5d7116aaac266839ec9aa9675cae222c5351d67ba9650d4b818f73ad035ac464a2b454525464819d68dc8d591d650e068dcd55ab10f7478f61d6b13dd5a1cd0325d2a5ac461a45d0313a4a94ab112346d17233034a881a9d4b1109b2b6962048d4a84b8fead58cd5fa2669709788bac46dfa88a1b591358489ac6d177e8eb1cc3ca4d0388d2c7e90346d073f92d42496c6495c344cca6fd4bac445dfa84841cac41c5e1a1071743486a6e22f76a86aa22eb21a8ba235920e8da2e45c49cac3cc0e234b11b86a32355253f475c662e4b4b54649b88bddda11b2145c9ac6c339174850b608a96a9e72b09d8191b8f89d13b1b9a91b79c641ce363cd5f070d53f9ee2355e9b266608a94cdaa7e90708d90b04fd256f35783dc65211aa16a4e9c42faa6232b81d3c889e64660646c4ec44f324afd9ac243984ea33179293345d2b2324d96a51dda2a4a3cd49ac653a7b8884191b2b12b4ec65824b49b2671925a86a324b6232b6abae0acf))
(br 84
(br 106
(k 8 13 0x47c339ee51cfc99a062662fa44f39f87328cf38fa5c819d645c48c347e89786cadee8f1fa8285d20d1219b3f4d9fc25cf644c98bf41d72b8dc144ae3675a0621d4f3ae7f1915a3dc54636eb95c349c9454b4a2c0c38cd55a12ecd95a0f1149911464464cf391fa5260a4b4aaa5a8988a44335053392e435ef2b558319e73f21a4167eeb19a3993f3fc6c9f90d95bdd36cf0fd4450d299110be67c35265392d19c262932361a889fd2a4b475bb41fecefd0513f8df0d5189fc0d1b25e8b85f9fcb48ba0e4bd174fe2229f3f8cbb496a36fd0cf4c427c1e5a222a8cfd2f8dc350e21aff0b1cb4fe25a86cfd0f073ac17d222569fa6c8788b3e0abb)
(br 130
(k 8 13 0x4fd07090a373f49bcc85a66578a33f9113cd2e27f1146dd6ab0a12461a46d011fe4b54a245db3951895bad3f1d683889110a7a767223e88cfe5697295fa2948fa5c8fcfde658c53a8c5189333c6c4b86f49841cfd4eeb83b0c3fd46799fa4fd1b1fe87146799fa6f05d1ff395184ddb52b3fe22799117e99d4a27ea37584fd0e1273f3fa8c436364367e852c611fb1d162e2da879f88d57d599099e0ebb0a1958cd4882345d95a852112b90c350a2569d13695c34758eb95a7e57e060916693b199993f19b2b579ec8ba06266cd95a3e2209b3f8cf1b12b49abc86aee0e08926e22bb1032f91127f1966a45fa2333319b1b09b66c840f7333355e336372b1762564852b66a9e931ed5e15ecd4dcfde6cf)
(k 9 14 0xf78089723c83ab59e1fca3107279074c5fe875dc443da8a9a935798514ea4d52d5693579cfd264c451cfc40e621ecf39f9d74511b988534667e465d7355584989b464f73f1264895b0327ef311e15aaf4982be569f9d5372d024d5aaf15b3396849ab56a24c4d933579d6333567b342ec4be02af56856a36360eb3919ead12a11a4990ebb5ac1e5210b51e324fd360ff3f95aac5591a538ad578ad12a5ac1d0ebb087428874a8bb5ab0c24d5a6687b15a694a90a215355a82ee9a94d5e93057b36569b3ab3e230d0bb10ecf3dd0a4a833e0246e62224ad438678ce57c052a1571b2bd9a8d9a8851129512a5f296a7a469f93f3dd062549fbdcda3dc952fb0c2150e7b8ab19432a325d4ab3c4fd2612b314fd5628a6567b3622404f30fe9528c8bbdc798f780b3c564cebb52bf408ca4ccf2b2459e2447594abb10d465225dc6c6687b3ac893a90d5a91752ce54617687186a31772d091a896a21ca3a2c360e10da2c1ceb09ac6e267b843aec8d91b89a4e5246ceb237133de32cf5688d3345c6324a51950a5425aa33de723de32a57e84ad199f9d6ab0eb2954625ea7c0c8ccfd0ebb25e4bd0781a562544aca4ab21e7ec312b968669d72b4fe3227e81a1c95aa8bb126ad19b2b5ab3e22ed)))
(br 74
(br 93
(k 9 14 0x4860ec30b10f28d3183f2d8cd4344d9d6839830590cbc4459a26c636a89b829177ec7c6188d82956234d50d5436a266c446191b0731bfc609e6354f34d8c1318c17e97c8b90d416364150d8390141420f2d5891b0d6a89ac5c46ca429693057e86aa6c608a57ecac3065243511304eaad2d90d3f41aa355ff07869d460a0f0515a609aa838c141dfb1785882ac486a0a20b074994aa310746b06427f1298291b2b43f8bed58690323643535919358b9fc8b99dfa162d519b111d6ad20286a35191aa8da6ca785f19ec6fd2284189fa6c8b9cdaa60cb420e2efd8584149b8dc3466bcc14ca146b0642cf26a2ae56174cd3f5e624c50ece8ba568d1264ad1afd60841c44769113aa4c3ce021d6228d56abc414cd20e5295f41d4f81bf4ce3348da0f0d162fd19e46d3f83c150a4251b0c641cfc4b9123cc8352c5c53d4a53c890bf1926e7e6792583c0daa20eff13c6315e7e8b13f4b1c465a11e371726a76a224fcfe26e5e19d1b67c0d5a87)
(k 9 15 0x3b5111357ea228d1117e81be56fd82879bf43cc799bd063cd172ba515e617c75a5cad270546b04494ad3f66a4948ca62fd7687ba063da3c5f1033395f3f2664ce6215a9594ca33ce7e973ae2240c4cd0321679cfcbe28c9fbce3e971461e70b4b9d68f6aaac8092d40cf388842c6c23c7f95a03250f73ad071112ef31467592f07041c9c4bc653a25d1ac18290111f2510548a571b10a58a0b0709fa6cf74b92b26cfe46d0723283bad1f1186903256246071112b758938ff2b8d8445d72b41e068f0fe818f712f3f40d22a37688cc9c58a450141c479358088ca5de717107479110fe47cd6030308f3989d3f82c62e949e682a752f2b7eb0c80905335e6334f71aaeb0f74fe226a8af3ddfa83a0c3dc045784f7b8445264f8d84de868d93c889edd6ad868d53b4398d5a4c1455bf4355ee52cf72bdfb011351fab14b841bdc88bad1b55857c6c88bad26ad8b83355626c829da42b0cff1b23255876ab536f721a13b1919a8d24a8d841a76227f498852b4d54dbac20c9b82841c158256879c459aaf0545d6b1869da6090141426dee75c35190f741c2daa24305799334846acb496a66435d7510eb86b3622979589589d3dc448f10d4465680b542c61a554792d6222d47935602ad2a2434ed8d8b11ec8f888896aa0e24d5a7f058c360e609aa4055a8d1264392e2b56213b110b14eab466b566b19089465562ac82a74b1418ab808b1aac43a9e9356bf606cf))
(br 64
(br 134
(k 8 14 0x679773520f051455d8af3d8898f2eb0f3030753fc6c95bdcaf47883aec7584dd160e7551bb4518ea33c1bd763aa4a56c2acfceb9ca8c2accf2abf66a126af08f25ca6ab20ea30cf2a8a33aa6e2226caf0976795e8f085a0d5e5dc1c57a0ea382b3425d7641cf6126cf24a3ae22ab0fe4bb0d1e2250726b0111283aed46b50da4b9d612e83a4495ad58612e4dc0424e06758a3bae3626c937bcad9e12984a5c88bac4d91b95b3c6d2ca1e622424b59491b1273f82c1d76850fe5388ca56834b87f256eb256f7256974d86690621d052fa5c4b859cfeff44a8c97a9e42483a472d7f837c167e4fc9fcad9e9b12f848879fa9d76d5)
(k 9 13 0x4d45da564acbb96c4441853946eb1472d40576d50eb33e6a2ee4acd060aacaf28e5a20e9305f49906af08360aad1a08db3e56ab28d9a35441d466acb4609428d09783b357705222609aa29c930c141882a4ac149abc7b882a4af760aac2451e3f90b3355ea39c8f72367b9d6931ee24af760aae565144b94ed520ac1135758eb8c875a8a7f8386fa7a8d76ed20a2c5ee498a14d4509ee3dd2e850fe4b9eea5619013cc11e91404ff2719b1b0838f8fe4ed9e58d1ef75587ba6a19e8382a344993579b355e1aac12468394b391aa52bcd0151830546d50fe51582578d52946a94aa396d9c4d50a232224c125e9ea36ad44a2a0a2966aa119e33d0a28c8752c949c935a4a4acd5dbf441525769fa444eb66848e6a0fe2fcfd2341d0a4054afd20e107a2ca5fa20f450cf558884da0f390ff2b92bb586414ed33426d0e26c8753cbc6aa0a26d9a09738a1c9b3350576843cbdfa5f04dc459a26dda19a892469b6a9237e8cd28a9484dd164aed24afd839fd764453502fb051b051193e9094650546b544d4d517725828ab88b348d8c141e522daaa9fe221427f929253566aed04190ebb528cd558734048353bf59f03))
(k 8 12 0x21c21dfa56a9c6a97c959fa5689b24a86a2284bac5687bc951b4dcfdaa7f0ed8990d3b5ee16a468eb11136ed222eb66a3c46a5e1632f4b890a34a525656a0e4dac4fe53c4d8d53c856cc6372f19a24b116a8b110b1113548b561a41ddb3f43aec4d9014782366a8f1630716b118690730486a4a8983c8cf254da6a8f768971fc8f1354691752cbc53e6a4fd4f88833995da8710ab17eb0c888b18c844e2258ab423ca788b3448866aae222ae02d59a84295ab10ad4792e4d53b110f7232b14bb561a554a1c44889ab0d1565d8a1a8c94958a1929ab357693504bd3d872f12576a226a94a871115393555b345694e1ab1953d0741ac5facf)))))))
(br 131
(br 134
(br 93
(k 9 16 0x66a148b94384a4a214a361a5466a4a21ce242d5134d0a1fd46b5125287094a83ba8d2121d6a21d86751092b52a214ad10e715aa3427d9a0ee9327c1dc9f3ca34428cd38946815ac74818758b94e24c879283aa4a9f6690b19f032172545c46b0d2a28c870f29685f0f675a2d0c336c6a2c2cd30a31c5d645c874689326c9f28ceb515ac4456850a8c418f2ad9284b8fe30cbe8112945d2e3c92b34d4230d1a774289499e8b90ed30838ba12ad4aac43c94624d5a1e51a246871372f13ea33a87515a9b13f0b9284da3438a7c930ee569294bd2338a1c1d4ee212774093ea35a8a5a1375297114944b8fe4953ea3109418f2163754689321d6aad4abb44a94e1529f09f4fe1693223435a92b46d1913e5650f4309f4ae7292c2dda088d16c646eb623e8dacaa5862d5a642cb10ee7524acd10224ceeb51869512a929da12529c2d6a9f518514acd0e427916a8b9175892545d2656d5961cfcb5a7229e32236b31b28ad342c1444469c860612a49c2c9b34e4a50d2334c5495e2c52e58d3e53088c144aac65a2a2b17ea0e2e2bc4ed214b506970af3a99e25caf3190e9b262948b19684b4ea9b908b2a4694965544c7215786118d2e43a5424c975892f4a48733c454d9dca1a06063a8a6e469f8488d1364f53e7908db1a169512f81a1c24749257513c8952a26d8cac5da21c4144a4be8754a4c4145f4087b23482a4cee97149445314868617c919c6a29f05f1dc6d438909e4874fa6d6a484cd1a70527669a1d4ed5)
(k 9 15 0x499db1b33c3096a7688741526af07976929848ed29d36243111da84cbc8ec6c2d4ed3fcad9f030a79d9365951d0a75bc1484a4a7689b5baf63620a92a7c92a2e76af48297a0a6bd9288dbc5dab785a8c3d8a950c92c2d0650c41c2d461366324229d094b92154a0c25b4b484ea828a994a4daa10a51af44994705126414e6d520a0af82a4c7340c4db35aa122a3a8d7b2514625a94ac5216ac2482892a454652cb16abb56eeb17a5a8bd4a4fd4a82ea8485152712de0a0274735492b05accae1e4451d2132f1319fa8a2deb210a3aac44b91e95a8cac4a9469b8191d23a254b1768952bea9ab2a9829cc5e9da828bd24aed037ce6b3054886f1368f8ea8e360ea8884e6521de8e75768915ea8c2f50ab110a1526f518914ad0f4b88d47a542526f9fa5a50d1b0489bd464988553cfe7214e8d10ab715f5667ea9958972549f95353aa61f0575b0c30d09474ad43e4644482a1292a44919aa88ab490a4a5a92f84c76962bd0f45c566730512633d4e82c76363c52120b390bd9cc948295a28e3ab5105565062730525ad54b882a3a81565462c51d25a53e730549c5e1621f230d52c437a4abd56a7287d4c9c8bd4455a8e91d8dcfc8493982a224163a4763617a58ab51d43e467723a5897a2f497b551d8490f2c495618d54456a10a8753c0d3622ea5cb48bcfc8b9114156a25d17137255ece46a97a88851af4b124e2ead1259f89c8b194a433f82c3dd63ac931595eabc499625ea6c2f49510b053552e0b1acc2c41b3c56a4d5f1722240885469626a9211025b926eb093429213ad6f4582a9c4d91d444d52230549ad48897a2f4b59085095978a15624a4bd23d2a4fc47d4c9e89d126a925cb72167f591e2ac8a923c854996f4582b0e56d3))
(br 94
(br 105
(k 8 13 0x1ec4e8a289182aa4a5274f62a4a541adc49483758913d8eb216255d6831227b3eabc23f333182fc7c9659d1f61898a3f170b7829f61615a47dab2d0fb057591f2dc9690930dfa4851f23e899660b673da5c3c4fa30e3e1f51f9f91fa593147e361fa82a4a611133d9f48b9053e8af92a0c3f5fe5385861a2ef12c6ada970928290a2f0520a54e032575a8c809e23c50f37a66928809e29d618af28c4e946c38d895c14a324a9594e16186fd097244fa25cde61c1461bc492a3a61c0cf68f1aa47de235444c7e0a4acf147451891c7d2afd08f678a92163f0561941475234847e8976a8d590d9c0b1becc5297ed4d03849054752b10e1fc4e964df01123405465888f82ce4849674fd539884a9dc414e33f20b5328282c863e6120282a564067e8511e162613fc0e4a9b)
(k 9 14 0x97099c14f19593385abc08d84d152514e48495a42a9464a3c2cfa4cd2b47c155e7b053c150b3e8d50fa53c1482bb68641492a2e90c2c96a520fa53c14d590d0d064144b9225316157cfa27280abecf13202849da2764b032022449f1f4a78284bcb6122749176d0d6eeb20a494ed66889a06ed4252e3b51b67909226ed1d7251aa4e52182945254d5336121d66327c568cd416735376d0c0c71376a3d5e9b11b2368f8c9fa0ed3f94f1b14e8491b4b52976bae8620a54e4a28a829f51725aeda1a0c76a3e162131d040e83098e9097ea149993f808eb84881c263a7e898a7c8dce5daa525a2628fa0ca77e8eb40e122448da527d2373147ddb4509995e3fce499a7e8646e3e4cd43236759f6421333b61675d0c859e71f9fc143da1613f0b3ce969f91f4c636244f34049fce49fa7dd61fe07255ba8c082ce4f14ea3e361e242a3d0f4d8a929c46e324adfa8f26e0647487c14a90671e48a4ebf43191a5488d02ecae0aa9879ec798954161e4c458a3e069b4b91f4fc4e51e7e8772328f3ac6c9fa3647cde54d1b40d1e9b518a71054b90553d0c25c43e86a782aa5d6c3))
(br 129
(br 118
(k 8 14 0x25227ca93ad1427d46a5051b04712769236c94476564bd133a8a99480e73d95c4450ca45093f25758911e4974db542dca98e84093d3692a8f8d84aa5c4b8751435f499dc94a9caf8da4085ac4c5a9e4b2495624aa3e564a436c95d617d0f14a5a90236a3d36c324a848a988854c4454c76962a2a5c741425da8c4e562272922654c76364949ea271b0598e9532b61b3c529aa24697964589b5fa54888a13450fd2f89f4dcf488a3a4ee4a5487d7ede48a126a929c354fe4d9e46aac44f45acc53e0fe9b6ab349ea2250ca19484f99efd98a56c60794688a2c93e23494a12a1409534511a0f28d27d36b50fa162930fe9b11d9ea7e86d50651e53613efd26d4325388a2ca5252525484eec260ca53920dfa7d2124be222a4409949512a4d952d51099ead6534325e14a591b495a88529646d256860595292b237ecc50ebb)
(k 9 14 0x5bca48499e5388d5d8cf4a829c9b46aed6b1109b908eb26c539193e81ecf3435aaee234516a3ac1e519a1aecfa2b4699215d9f60225ebb2dc4054a2ec8f4d93e4aa341a65dac6922c84be86bb4aab6120eb5b9a613ecd286eb23246d3d767d1a61f576b516e16b2b26da645cb512a53e424850e7d5dc067ad514a8882ec9b36c45a62dc5d9a6a509b69976b113626da634cbb26cda4ac455a14629d365dac43cd6f11668930949f4ad49936b70ad1b56e2b536d30cd4d8a5141a7a4c9f0a543b4cfabb6ac9435526679a634cf629490b55760a1a967952bcccf5398624cc3286bb2be4f8da54a6c2052653a6226d1ed35a9511aad30a92d58614a5aaa57634cbb3cd8c33cbb2e89b2d4d53c91461a7433d0a2dd82174c15a850b4c9b6ac86020cf9088f6998651c6c69986678a15382854a5acbccd4793b418d5a19ec4bccda48a111a1fd4b43908509dca71427f409434faec3f8d54f91e51853add9a9b84c74266539873191a2e23e4a45c3692b310f32503ecee324ee4b655882559ebb02c6c643d157717136285764a850aed032514226d2a17695a1447a5562163451769546b0e5245c4690267a9cc3066a348133d4e2062e61a1436903251865d8d330ccf3c946a58e80b18cd3d767d094d0c835dc5daafd))
(br 84
(k 9 17 0x12b26d8628c8f26da62568bcc577111d6cd1769685dc5c34d6a2ee2f3d75b5479a569089fad41756b2180c7451850c5d7621495618c311751a163a0534762ebb19e8bb0d4a096d853d8baedaafd1464645b947297584e51d51c6c51bad8624c9490b96a542d6864651d50a8c20ca2d0e5a875d888bac43e264a5114ab0c285261433d27667cb52abb9584752d5a8931068713ea3a284a90f436aaee2eed0a385894a3aaf7993d1da14e662352651addd627a0f68d27c87214fb3329c2671fb183f8ef498591f1e67d43ad43e9423ae8628546ed5d885cb427b113d87b28cbb5296e7d05b9ee9e16e7b2f8a54dc7da610687ccc88a3af326c47ec647d0ebb0875da72504a18ec6c50ca19489ca8632eb6187d176854e466a8aa0c6434c9f11abb3ceea1e675b36721a65dcb4cd21669c75ab491e6698d34d8c38d861cfc9fc6d4b13f1e65d5a9874308d176b3335d829d8743334a4a827d75db64226c28acd57bcc9e933669da57bac5293d3f44f9f666121a1b554e1fc9f0254ba5f0bab194e86999ec4f52d2c942935a88d911b1a167b76aec12149ad6da9e837a5cb70e6a716a9b8f8eb43ca52549d27a1d73d37ccc8e91a4ea9c49ad51e2228f176cf29439adcfad32da4467a3b4fd4b443cce5b53d9f89329e361cd3a59a18832669710a1ee1e34d6ea73e91d3b48ebf446cba0f69d16e8d9c9fa42cf54220c9b0babb0ba9713346d2dac95305d4bd8e8a738fb0e5630c47c7d85b4c9c8d34ac9fa289f4aeda2728327e7aeb14230c3ea1c529fc3ea7d460a720e3e8127b116a91d111a2a8246e436d10f3d42aee2f05)
(br 79
(k 9 15 0x1210cd5788e9db170ed2d49557c152609696a92c459a2c292b360b2151c2c2223360a415e2af9591d0cd579470b1aa669ec66885b355e9b90bcc829da45c4bc85aa19b1112531bb44ccc63b5263347d1c4a4a74e70524a18daa4cd2529c4cd9a7d82c856eeb1114756a4f52d405aa16a92c459a474d57e9250f246b543f511b1a544759a7533dda23e9b16a7688b431639ea8a9c876d0d1f2c6a1a4bf45aa66768ed14d830b828fd222cd0a3528a1a676d4ae8a4aca192bb451ad458d8250d47052863f64623b0979b5421dda49499cf5aa2359a3060aa701f6b2a57e850a94a3255da223454959a1c43f5623f51966d8daa256a5a8699bf47ea3363146306c6234e70b8294e2e45c9b42446936f324a8882f936f38ead4136b527a45e8a8d88b3425a71a18b54d92d4f51a4b4cd2347d8cb54538952da7d23ab522e99a4acd8586aad5368c8a7287172db3346c1642bb)
(br 74
(k 9 13 0x1771104db3c3cd1abb88b34126eb19a9b578af0e69b20297698234d34667a7d4944cd230ead30c74396c2576d51e66789b0b5495371f216515d65192e7d6989b46c4992eeb6194334c6196a8d266585253e93330e3e30e872d5dc1475936354a1c14fd49876a6d9e27ad53c494bf44b9360e6af25cfa4cc9b8f857c2c9d2d51f0569866842eda7d82894c15fb3319e578d33e8fd50c94678a1a349382ad49e9367e88d9237e9fc4db3ec685bb57612125b113052e4d87d09bacc7c25d3a8f69c144b976ed0972ee5225c8f92ebb82bf5872b105216f30976a90549bad5e518245fb1b3ad864948f856c2d2b94bf4216959ccfa5090b3ad2ed5097959d64044b9272b3e8a314aaccae3f05698cd354ed1da82d0c305265190b20a7ed8cfe1fb6324d9e7d18624aa5398ad319471f20a415fa76a84519421fa699132f53d2e3f59e4b4ed41450bf4416872108d4b60a287297e9db0b3f83f8e6b10fe1f4a139a347ea4d5e530d38f9094852523f2d2033d6a83fa7e579a67d2348fcb60a2173f2632d425da162cf162af0d557964163296788ca7ad54a50557d0c57a8453d3b58d6207e73529862950f1f7ea0d7717)
(k 8 12 0x1057696a67a4c5a99aa308ec6dfac30499471d5a885a5daa4f447d2e1c5272d46c47c6a9f52e2c29c9f5470b8290b14a538a385c7c5292b82885a5daa7d14a4f5aaa17eb4c769aa6184f54e4f52d4bb5425c41abca33ec15a6eb0a33f85aa5ca528cee1aaaf4193d3345ac74294a329e8aed0b14699a5291d4f5aafd0769fa83a287f20ca72be3a1fc51b353b2cc16862943f4eea325c92a9ccf1aa0c643b554eaf3e839a9461a8c175aa304a31a621dfa6752a0c4853d6aa0a2949eb55057ea9e3e10a5ac74cd00e7433f94ca742c143f81476184d14e292bb46685329d0a2163a7694a46caf928b0a936382bf542bb)))))))
(br 137
(br 99
(k 9 15 0x33c43cf75b91b1d0ad49612bd23a8885ecd612cd1824259f0522e67885c95e63cc35adc56d1e2930979a948d849d3b25425e6cf11d5291a4eb060a2dc8933e1a08d9aa3af325c8da2224f254450979b3d9a9321a05352c158233c17a8089ac5e1b3914a67c452f35a5d5a2765e89782a0c25d5a528971e2a55e81f53a970379652ea5829ad6e33c8d0ad4459f0d2160eaf18ea948091d434fa8490992af45b82c32537a229d6798224b2b53c95a9e496726b52c151ed311225d5a4749723a88adc4b5094bac59a212cd03b8e247c64b74eb060a0b6272d310ab73583c6731f3fe16975e8d342c2750980842de2ad0b7378fb0196a4abd040ce4ca2de9e4063242cb729e8fc94ee49cd30ef0b1e680c651f0527685842bc505698890c23e90137d3d6e236a92dd0b3b83e8f746cdea920ad306094c6f8bc2d1f1d52a8c4ad827888f8b9012028f6788da3de628c4451223e569d8687996e388834ecac5ba362d88c89569a8cb73582de5b2b256d325a8dcdc4d65656e329d47a942349d25c837986992720699a324b4ecac69a331b47b3c2551d5288f1ac9aa32a146823c968326a4d4ca3fc8324e9aa3c7f9588f26693d6e326b4eb060a3cc26b0567889236cf4e8699ad1b52a3c1a66b11f1b52a8d7ac32224459e5e94a81856a95e22f419c7f43e72532364b51ecf8286790f52c14202a525d465baf44168e2de1ecd19e4d51a33c975e8929854aad8490133c4a4ea2dd1b0d087a5b4f09dadce54a46c4e50d8da3d9f05082c951e0819ca5c80878a3ceaa551af5869b)
(br 94
(br 117
(k 8 15 0x4241de6af319ed324a0eead356121230502361b355689728a85798856ac24ed67a6c9783c67317425253b90522ef10ea2ba6156c25013f9054250137a8c20261146569476ac2456bb41a64366a85849db0f3b882c9420d4646d255689b122616ac244251b4955aed3faac4192e109a18565553bc6e6a85878425019aa4aad354fe21280ab484b549aa024ad2582bcd9ea71061372548a02136919c9092570513650e0b257990b3c449523090a19ae6b0108d46e6a8b8f176a4b0d568f32728321e4ac9b92a44246c22455a4dc2492a2e26e130d6aabc5692b53878a74970d5849da4e52b0c34728e9c90530d9e4a9b5783f8a326d23050754d95b094065e085869dc2b5224e87f1e48d21492a754e7b14e3790d3ba6e1eb7)
(k 9 19 0x5b3dca921679a5c8d9093c4a1c055a7f11b1daff3b91b203093b51e3b4fea30ee4151b4784d91f01519e6c30ad23de223e36d3095c0682858f18e8699e3391a72b40e0a2127ba074125af1768909fc8fa8e4ab723a80882cb482a02d323af79c8848f79caacd356899bc5013b4b38d395c156e43c2163af726b0979849492adcf357a6c2dd0f404ed9689710f6a9fe1216e1da9116d1e434ff2511e404fed57b8ed24ab73cd5e1fd090b657bb476c3636ab084a0a7f8d9e6c31fe848831364951e26daa2a4ab5ba460a26aad08f1fd564db5602d34483b52e9b11e14f0f21254a3cb64e4b7212f34b8ad21278a9cfeab11b479e6c31ee504ad3ce122dc8ea734182856cb505475e224e9cb0c4d52d93d4d1780a8c16f6706b5b94147cae0a4152b78b4d4b5b1094d88f212770f14050aa705b2dd4e2ddfe10aa747c0c80a12768295e2a74261e1db5116e56c260629d0915aed8d9fc426864256e425e6975584dc0c1fd3643d4e1e29b9fd1f1b12ef3619093b480a1276c7c809da8f1daff13610af311d4294b39a89013cd0d11d8d8ff96ce4ea3ce4ac308578a028194a272a510d84a152eb75190311d10a45d4b39519175696ef1047aac9b28dab0169cc414e7b578f724a799354955550c969e30d56866c25aaaf4d98609b78ce525127809e28489b7badc20317359364249b1e2a73dabd4612eaf20284a4a9b2120af9ac067292a8c494d6b715e15e37a2f011dd46405094db55a723048a02d55791e13ad314e1a7050ff0347c6d861aaaf1db0f0d582b4c1fd1d43c2153992a460b1b095c951e3b55a11f096abdd3616723d36f71ee829052033584a5c425362572741abde6cf))
(br 129
(br 103
(k 9 16 0xad69a5c16a9724495889826a8972555aab0569da674aa4c568ad445a612f110ed4bb05862a49d0b52348c91a5aa760a2763a2128ea340b22ad553b3576b04152b58889d8e888a74468ca7176ab43e848d0c94aa53576a121fc90aa56ad54990514b1d12a30c3aad50b11069c756a4748ea360a1264bcd48d76b045a9357685ac349aa86ed38ab44a51a42632235a64ad0116a76a13552370d22e76a866a13c7fa1b5556771821f4ed8882235f76cac19daa4453a2555a7b4988491933b545687f26a676a98411471338feed55a0c5a93a157432a4d31221ac7b24e3b1b42852c7441a3a4ec149abb5824343adda3ae234324a8ec642025b5587b235d7350f6097889c5566d25e8db4c19b11222ed3daa55aa705ac44ed3d91b05aaa4b62b4fe7b24a274fa2756a59c9a91154d3ca48a9a8d7ddb2b08d96d52a7498a91aa53875355da5a9c45694a123096a94e0c182cac912b5da405110c18095b3520256c9d6a5b55852c749a92b050ff0d1562463620a5a9c656ed2563d83fcad2a9d61856c449294a4456b1d075494ad9a8b588c349288d4749d6089d88c14849010eb115ab55a68f)
(k 9 14 0x4e4b72b42dc9b8e85b82a36237059c87f2dc3b6a28f928ad1531d16e1259ed04f147c15a64942c55b090fe5bc05aa4141fe4aed0b782b4c1fd56d5bba94174ed4442d62250dda7b47925878ed152519372f43d6e1394d8fe5b9dca908dc766ab5236889354456b0d0ff4bc955192b23692cd426e4b514783f9d46d5bbb58616e5391ea50ab26ca78888d2951eb50a79aa22588b12964a25ca723cb7234a58eab5a7310a515711568ab1865b88f69a943b91e0e28f5588f69ad63a146b7080a3a6d0da8ead51eab6a89334c878b58e9092d51aab11e2351d3bb0c16e1e2d63a4ea9e0a41450c3ac14ee53cd453935164ef0f11d5a91a2b64e23436a24878ea56ad66a8f06d12b2cc9c1566da79125acd51e15648a57270a7a84ea284499d56b353bb0c4790611d8da4c4e8ce7b28c87aaceeb776b048895a425aa0ed3bb543b54ec187876c95110797692584b546a93d5a95a10f9aa24b576b051e1096a929768a32127f829372f09326e4a1052ae4a15192a765277768ed4a43b8f70553c3c6a8cd8284ea4cfa53824c7b2ccbc86c3ca90911d4f64d9b49595a6376a3d6eeb))
(br 84
(k 8 14 0x3fc069a3e56cf88c045396e4059e202a3444f334ccf5a8b74ad1716f011eef31a63cd8633e422668db3cd395c454b1d0b579b342b60243cf79488b9867512f698f733e36b58e855c5c46a9c9199e49ca346cf74ab0c759013dd8628c80a1ca723da611ef767ad6230d0b725aa321b1b61823e5686c6c86adc95a1b11698b71112de5a3ccb74eb0c5ba22d34b92d3cc4b8feb71e31b09d4b96e20cff1108f9c8b723e827892b88b4d4a256b72225196e4791186b4dd6122cd16aa121a8513a6691b95bcc4e8619f6568b9011d61a4359b1167c1433c55cad0d8d8529d72b5b89b5683f99e47cac7b99f0d88bb47b82ac69936a745e622d5177585a91eab24c9b67bde1a1472d46cd31564d89121b1169b3c1432b43e7a669491a657ce51186bae0a14657c2c4a6564444ad0f94baccf86bdddad5)
(br 74
(k 8 14 0x22233de6cd0ab43c5755e55bae121d6af79860abccf80b548883cd6a11ab51ae0a93608c115d82badaa0ed889e63cd5eeb2023acaf22260a760a76a4c829ee3ddda9b67882b544159f251318891167ad41aaf76792eed558ed23660c1482905609e6976185799ed5052c951e15ecf6a88f60c15a72b0ed2bdd651875c246aa22f7558d53c5a61aa55bdcf105aa3dd630586558d5126c1579a70595867c44519a6c114628c67aada6d5808f730c75abde71712b26dd643c7f8d587cc488a5c3ba1e5793d216ad47bad5609587b4ad3b274b9ef1146c2249712e9b4891180a8d8620b1b163250eb25d62ad13626cf626c3fa8d121bc519fc84a3caf75b55a6256c32ad0f050d36ed568ab26e222ac9b6abdc88a0a2bddb1b2364048dcac95a3c5a9ee222ac76a6caf6a911222ed56bac568af6ab4d9f0d)
(k 9 16 0xf71d64947b88f95b05561830b51bb423d8208f9985aa3d5ec155847556c1518c12bc6788f608d52355f3975852a8c8fb043ad4e51b55a705067b4dab0111d5a9aa2ad9af308896ea7699514951128dda29c256d353a1446d564add646c976183ac45a68f1fe202893ada6a35a8889d6ab0eb4783da57254db3c8290575add9a1175189b69c8c3b4f74d880a9c9b69b3c20ca3448cf4e536136cf2dc69a9ca59359cabe56eb6a84243dc9d1b6aa8c13b0587bac8083564e8d9fcf73fd0f988ad14e5ac452e1392b5ab1f20a49d434d5ab0f75aac4b52e1013d9feb55181d546ed4163628deec31da6a830cff058d84e9d4b523688a1424a88a375142d56444ed4ad36ad10b55936d57b92b10a76850a160b1b10a5a87b4ec44545da50d4788ab450d564254e21536d575b3c3ad6a5b9014a433dee78c7467ac55a1e31d19eb11e3059287599f058d8518b73e8cf2dd4e9d1e247ccf538ab12ecf8bab4568ff98a4623dd623d9eb588891284758613f90a2033511f115aaac48a121b5391d63da156a9b14f8788567a363ad6ea714b20a80d6d12919392b5d6a36ab4cef0d))))))
(br 134
(br 83
(br 117
(k 9 13 0x3b443e4295c148290f4ad7a8520284962769352157aad1da5e88528694a3230cf734e57055b88baf434d633526a5abb55b390b13c66a4d48b89ac3e124d5e2855e878cd4b57684298643da651ce44893f434dc4dc30ddb5f9c834e735f5b89cd7c61926f142cae0b1b0a33ddda2041a6a1c3d6e7710a9b0815bcae0a2b4429fc51a6c48d3e20b43878731e656b75ec944d5e227e0a2ecad8b84eb3d0515682c945d8ab41ca45693f1b040a159f23a18214ee8327c558f651a6ca290b190b19a6ab3b93ead8f858ab4cd1e23cc9466a2e3c59e8519e3c99ab50be2355233cd340869a049f4781069d81b3cc31524fb34f61a75f5bc165711129878a38b89cc14d328e3620a3363290c3c56a7e33d0f3b848a6d194fc6c4861323a18408ab36a6c770a35e8f73bab491a2e839b827e86732127ba0c46502a313b7bb4e3e27290cecbd106498afa4e3620c935789f9dc5e67290a05a70509da0506498829cd6e4ed172430569bde56d5)
(k 9 15 0x448fe414ed1fe864985e9ab0f1aa9f10acf3989b224912b5471b0f61e28d568b1a35fa33505262b18ab27d9afd1439fc85aa54c3c51a8ea226a88776885242d582d0ca38d8fd0f18892f1e31b10ea95693b17442a1dfa8d0a1c851a4251b484d6668486768151b5646bb0bd518a343c21d1abb2f5fa4fc9fbf4bb17a58a0b0f9593527428caa92bb428e4abd087204b14452b7e8f73c57a85095aa4fe519764751267c1636c322247446c4448d62ad78894a3a2065e8523ab549456c45ee1748511742a52246a5a1433d0b1b9aa3446c8bcac8b90f2333d0ab11352450112f8fa2e9d87195a5c4d917958b11ac8736c8ccf42a05fa53c90cec4ae229703c656858db3e0a47c909472313b48e432b2360838ccfc20e32cf9d89b53d3d4664609758cee564ac98c6c51c8ceefd21e4b99f0525e26d124bcda11a4b23eb720676224b5952475029712e2c4b72ad3b9f8b7989b656f76ab4c8285ebf6562f65e15a5bca52522282c6c82a223dca34463a3f4d323a829519aa229b92d3c4d92910f055d89aa52889ecb726a3fe3a26e5288a144066a49622222a89e4cd8e9112c652ad55d0c4ec2f6a31d19b114a64a25288ab56a2dcb11263d987292b21b65246cb78e85bbfccd88aac2c4f14055661af50a33456622852de0b2b9f8ed1fa668d312f469555b350b16683cc44ed2c55b250d2222872ad29468439862b5566d58a1456911097cd55a15a5f88b4d1a235dab525e9a8ad2247992895b0ca7883aca0225c89a1aad0abd9891b1ac4295a518bd5ba6c4d97611a58bf6765ed3c4f97a9788d30cbd3d82c4b6d35bcae462ac56cec2d48519a58ab5574310525d1e234a920ad34286997d3b4bc88b34b156cad9f03))
(br 77
(br 97
(k 8 11 0x25eff1fa8898e4467f1f04b98e255059fbfe2209782b1d6e2748d2f42ae229497a951a65d92eb17ecac9f87bcc65e263114966e2624ba14255fa7b0b198a3cb795c0c0513a90abd2de5e25240d7aa392880a1ccf888469ec4b9764e8874292b2933c3c65e4284ba54f625c789bc4963f0151af5fb230c74785d97e7e1eec78787731cbb678215ee2f4cf82c741fd2a589ee82a466e20b3f10a5db3e3e3f41b66267ac42b2852de7e23c1a6b28567c16571b)
(k 9 15 0x2160a58b343dd013c63a2ecd333d62ad07bb4d033ac4a963235690348ceb51af44ada62f4f73c417e7e4759f058d8f731c4f98e7bcc4416364adeecf8590f0d35ebf4f19187bb3c87882b3e56cd15e204ad3547b1ab370af1fd072b67a545b87f20a856790557af5d6530a32bc354e6cf859052f48fa56d5758ad3557619f052c467962ad1629507a5d9014ad2ad5051c06463dcb1484478eb51c063e3dd0595af5a66f048da6fd4a99a2072f0bb91bf45da0675c6d1a19ebb254cd1435688fa4687b4dfa8d12550e06759d65216e850cf42a348d943819d63a28cb7494919a64abf48183bb4ca1c0ceb9aab5620a31b12392a360c2ad10b0f0a391c05fad324a05180c969e2dc61a1c0c918ad2156e2163643d4792bad7a276ff0de67c7ca18678df531dda72323e4f9771b057d1e4610648a166e4a63eeb12f50dfe4dd4f4f93f3ac75cdc4fd3c6f036ac2446d0511b40ceb3ac455615a4f9d456a357612546d571d1038da35051523fd2b47cef116991b23eeb11b256a79ed019fc0c75abc48e027593f13f2b1234fd3e0627dfebb10e1ec6f176875492b1058d8f73f0f72315a95baceed36aad43a94f8183ac6d9e18e67c6c414f795bad034783dd0563c2c1d43cc96630309cc1522eb5b8989d4bb262919d6bd519030f7858a7c952f07f1e58e2a2951e4f72fd0e0657e3731078a543c4c23aa8d8e2c57723256246f15ebac3adeecf568a32c4a18a1c8c94c7dd70911f4add6f714627d1f558eb578a9679771b2461772b75c0daaed))
(br 71
(k 9 14 0x3b636ab0ed6383c5dac785a8c416362454663b0c88855b5522444f156925808d51ab2542455ad482b0e3e414829aa5ec94889aa7ba0ab530e56d30ab51895aae0616f052164ae02d5425a64154312a828a59a71113a6985897a9d4abf6b72b61a5c7ba063b50b6393b1db1b42d4649cf70a68b9358496a76c6c4456b035584a9aa5e829aacbd56c945e8ab6ac24888ab6aad46a9113556b2b699030713f8914766f1b0bd4296a21562162558b15ebf52b2b61cc412523ab5152ed95895a86ed20ab53fc6d562751b1da42d6aab1ee274fa4447946c6abdc4e95f53c829aa88c9cb6935a84b18f4f092bc51182c9c5a92a49e0a165eeab76cae061624eb1c446a2545114ec0c414b150c8292a3c5632b3f8b12858f1b6182029518ef79296b0b0c38e95b1b1e280a0b1f04aaac37a764a27b2712b03223051aaf75a878cbc81a544453b0561cada6cf25276a0a186911daad8d848a02772b64a2bca334c83036aad12910ed8c83bc2d0392a2ead6a84ba0c6a89cb55daab076a45aaa32369283aad6222d5096ab4c9a9da4d4ed92a3652e22c38f8d520a2bdaa7d16e42d56530f75b90f47d57090569ed9e4a50513e568eb11222d555ad47b90f5790b5588dc147913a9f67bb45a876a8c938918dc14ee4a888c653ac3a1893252828f776adc2aeed818d5494ed418d54443f89d9ac944460a7bbb4445e31749b3c6aa0a24a94a224460a935ab4c82894a0b25034a5d3b114a84ea369558b0e56eb)
(br 143
(k 9 15 0x7b5aa120d5829e2b595884c6ce60f146962ad354a78d584bf646bb16aa79da3b493a5ca7a4e89ad8b5424ed20a0f6911d5db3f8d86a8f6bb91a8c3d87b51836bf5761ec5592d4fd2efd2de563b5052227694982cfc41576cf8db0c52d5b558ac986ab8d891c950920ac35b8ac9ed0b46c92901a7986424c34b91144d6c8885e9875b7ec8d46d326a30c69986ab0b55d9a6619ee222ec88aacd3568a1aec69aadaa07592ca41022242b89e853aaad6a4645dad5871107548bb44d63630ced9c8acc064abd1da244ad69976d551bac0ed2d4fe39c6d560ab2129f4499f1b2228285ac44ad9f85ac6d9e07b88ad50975d0c2d5e2234b1568812128d2c5fa12e4fc25ab235d8a116246ab48daac8488535484ab65e971254e92eb7698678f6ab0cf55bf4b7619514b4a7b4c63a361ab4f69986891da2d4ed8594f6998634d2e2ecd330d133f18630c7ea7c6a9867b3fd7617a5694f80bf4f169c8c889626a84895ad524abd698929bc94a6a768ed9ca227761bad466b0fd2dd860f6a32dda628c5687d889aabb2227eb0c6186ac5c7ea4a1127f205ab3b5192530d6ed39f8c315a25458bf4d52b6862b4f6bb276d3678fd28c92a222041ed2a8d2c5fa22efd147096aaee4613a46b0c619da7b24a888eda1ab43c5da2f4ed9ca221dc9f15abd92a8c4257628709152aea72ed558849daab212d351b55d683)
(k 9 14 0x4485bcc4cf69cec1ab093b606ab0578cf7ba07253b5561daaf5b8b76992522e8951c2c1a6bd9282f4aba1bb428d7b2556850c9e3f91767aac3f87f69a8c233397691984a2eaf6abac889da9a8ed4b87b12e5a8b5568976a85a8ed54b55d6cf49858a6a889fa28467c5daa97698fd0f621469a55fa9761876a7c4b9054fad48896219f1b25e0a8508d8ba229484ba1562fd12e49d4f22276bad1a2542d4eacd4988ba5ccf58ab427e7b94a0a758a9679173b4b10f64692f31ad52e1627509aad60676b3d1724e92a2e8ec153ed55d8b51da40d6a61aec6196a970f26993f43c58e2e2b30561b3e36850858b986fd078b4d2a498bb50d1b2364b91b67b4e2e2868dc747fa03352364fd1b819a7115a8931774346c67c0ddaad09398caca6ad34a9264c469b3c88a6a978b87ba34970bb25ca6935a88896267c0c67a62f776b5556206559236990575c9481956415d6ed105548ed41542c35b83fd62bb13acf2ac788eb24ecf4fe0ac30af3e8cf31dda152bb31c97275867b0b16988d0d342ac57645d560bb3da544bac586fd1a61634511a2edfa75cd62e2a2f73c52924e818cf7599b112f46985f918d340d9eb1928eb31cab26a44467d0d2a4949558aeddaad076bad2e40d5607bb3e2e97698ed1db3f0eb8b9db0f12634d2acf162549bc3b562975d9052ec9cb4c3de16699d7251a633c975d9d71757b543dd05698d3929037684bc14d361add072b)))))
(br 94
(br 83
(k 7 11 0x4d4b71093f88f7bc948bbf55651c0c3f89d21cf77e89a89d92c8d46c30d62124e9ad054b95e08f55936a523f237b857c8c9751bcc485e651821f435b9e7218284ea8c429469b01ce56f74287f43d034eade4aeb)
(k 9 16 0x34d03063a7de6819ac4fd0981aac1fea5518cf4fcaf82c2c15f2551bac49d8e758fd35467bccb7698fd6187b9a66b0ce42e7f430d64a89569cc5561a6ad2072535469c5c79852ade4a25dab210d39293315f257986995e61cd5fa2bc57b4daa951aa274d318e75a873f0c23eabde70541cac25d6e758fd35475905418ad9d66f27ea0a6aad35bcc27497828d5274d6b76986b27e49492c2492a126b63c2c1aa9ca4a4964f5b3d84ee623567e7b4190b4fd231091f6169735b4c9a89aa467792bad463548bbf505494297094fd4649c20d473f3dde628c4c5e6951e651882a256e6b6993508351c95d66155831cca34cef354ac1752ef30fe638a512a52aac4d6b6919ec4b66aeb3ba8d871f12e12512e93c258ea551a062bcc73dc2bd2a829ee519f44ad8e6f799251f41acdf1f1053e87b96c33e0aa925c255054ba74df2b698a3089ada744b8fe81825eb71f40d3a7b08fbf546798adc7da61a72581aac4b8fd1fa7f5284bd6c144fe7ea953b2b61a3c5b86abdde61471f13f8f90595bccd569890a0a4858e579470b1394848fcfdeef306f47a1e0db3f19e390a39f9be3e1ad311463dca337c7e46d32164fc7b93f579868616e6b95842b3c79b4c4fcdea38fbaca7a7e7b83590f3148da7039292f26a81c8c85a068f24679a1649607312060cf42cd5e64d5fa1a68540daa26a7bc8c9891f0392cdc52c929ab21858af3dde62b45195b3516e2be4685a6b257591d16f2581d0c4bd5a8e9fa6aa4b1f8490f14b0311f26a8fc8e7248ca7c0e4aa312b699ee81bcc8786b147439189d2565643c2969591b1cd33dca9a6aa38fbf5869b))
(br 106
(k 9 13 0x1ad0b28c47d2e518874dc53e429ea851f1ac829237bcad4ed309757841a940aafd41a8e3e50ca54fc9e9472353aec2acbb34e3e247094d87e8af2454179aacae8fd48a82bb0a3242ab8fb4e2e08326de6af1174b8cf57aac2b4af318579f51a4d8af7eaec9aa4a21f3514325416ba45e7a157177eb4e569512150c236432326c0c651a2451a0a90c66671f1361ae7a4f4fd4a92726c87a668d8287d0da9b236432b5d8bb49c99a4e255763f5471f09aaad2e7b8f726d5f2b0a5a821ccd5560c143a9d771723e5393d47656256af2ed372179a7c24b0916ac15587d22e8ea16b56783f9410da5ab051eab9b85b956878b74f9213dd9e830c134d9e6b0c1559a667a3c419265b8b725da61dccf27d767d063286cf5d83ca4246d0d56698c13dc85b3c4759ed347ad65648c2ed3e47d3c4767f43242919234f87527e3a27f25475213dc97aecd336ad53703)
(br 130
(k 9 15 0x146bb34c286eb9293719f1f798699761dd871f6088f304bb42cd38b8275d6c318667b4c2c69f95f5d4b57627425e5a4ea3d871113a4b8976795e1869711eeb2429eb3da6f31d62355e69896a948d5d933284478fe4ba7487cf447a3f2d61b065695256465460539fe56a52668d60845d1e8f846aacbb95b061614e90d0c3e91e2d49d235821cd6f2b7592727e2366693c7c4fccf3063e53c84274eb538579f41e47d3191ab567cade69f14e29d86759179c821e8fa94eb61cad6e26667c7c47441937418fcfc33e6e4fccf8fc8433e725144b8b77599f5d3e84b9d75d4e8851ee699763b2b7982dca3adc7c8faec8fb4c93a7ef30ff3d94a698b756d8667cac14e59083aea7a7d23e56eb88aa44ade6495111a661b065a24a475830b060c74479825bcb656c328a16e23e8b2b8ebcd4a1829324a60a3ea305bcad82d3041a846b23c5b94a7d95bcc1ad820d74b08cccd835b8f93623c5ba5c1d5394785d4e506c195b0d3ac7)
(br 126
(k 9 16 0x3cb3c47d1234d1f9f850aecc39191718669c7d9e951761e48747d4e48e1243c8faa503618bb14e30d1e791a66188f5591f5da1c0fe579a65dd9d43418c32ecd38f8c347a5421d095d94f4fda614ed3679ae2e8d09f9a8c727cb74e85d8c32ed5230ca781cbcf7468d32a429d9f0308f8b902c742c7495a0627b2b063bcc46aee9f3515633cc15dd162e4d52b0bba2c5c1e4aa3289faac34c79a5956cf428791ac8746c0d4e13695c0c7baa44d58e54a7440d3619e60c5d358f8559ec4ea3cc195a5587110c303bc7ca75da7e6a12abb12ac39581471f5584b8fe9595b0c08350cd52a3596d1454acac849ac256b2838f88753aee2e2129b4ac9aa126789328e2f0b04d49547c5e56c310b8b8c312a7ba3e56f36380a255d65828f26c47ccc67a6e2ee567d0cf2ad1f1712f29e9b0d64aa3e56c31423693f0dac1274d630ccf3c8cf182bb43a9e06a5)
(k 9 15 0x859e675b3c95aec9f1273dde62dda65db1c3e93327c679566d53c0c9891e2eccfa18ab2ec9b3693e1033fb3c95a3ebb4a87991f85a8cbb24681a6d8ea509cc7c97ab495895c2ceb4fb066a1370b3ac4daa43ad9e55976548c32ac75b3d2b2b888cf3ac538eb479b45da4e1471f75833cba959592734e2e19e8f1a6a71a66793e1568f26cda751d68181c44619765184ad866d29c28cfe770da9b81851aed3ea592ad422a6a4d8bb2acb74bc8f24acf9584530424c8d228ba3cb3e860ba23deeab3687b946116072520651cd53e0ea3dda68f26c519369f1a679add8e3ccbb28c4dbdd520a75da4aa327e4bbcc484a3858a35d8bb4ad0b1768d26de69f1e61564dbcdee25e889367551aa43dd526984f91e754d93f304cfa18c3182ab1fc9f0d353b3c988d32ad8234cf767a3e57035a85dbcc92a8c1094b9eecf79890b04a312153936f35da7c45d4625647975e627ea33de22a91e64442f93ef323d361e64fd2f4854ebb14ecfa184bd5a60aec8896e17c8f79982c31525a94e3058692b3e570318630c932dde630c8ba8e3e092c5e16a3256f3256c3478c32063dd9f254db1d4b1d)))))))))
(br 125
(br 86
(br 99
(br 102
(br 136
(k 8 14 0x2a66f1519e0f6a99991319f3791d143492225ce24fc97294cf2c833e26d5ae83da64cf54cb44b99e41879a94cf9b89715679a9441922cf89cd44d93791a724fcf910689b3e6a10653e26971069abe457a9f2312a899352c74341b3e5b0d048a1d56266875186d22a994d8a2a6b1f10e48d034d9fc4392e4db3ce214a3cccf3d9564b1563dd3c8f99e9b1332994f79a1d2a03c8a287aec7c43a3c3a9367f1221fb63258fd4392350d36cf4192d14a136c93a8a2dbd328f47ca390652d36cf89cc43d89755883192956793f1ec99a5c4a94341a26cf9a86d08799a5c479ec4b936478f657d0e09d99a7f355143ccb506cf6a89128a6125a4dc4d4b1923e5788727eab15e4da64da1fc8f2664cabcf61463dabc57a267f11f55abe1846d4ca6d4a2ac9aa322bc38a1e868328652e2691a6d9f25)
(k 9 15 0x588999e6919ece2d514a33c58d65ab2516233d598d8cf1eca57981ee6250a9421d4a48d2eb1a182ae826112e25c8da2cda67ac44b9fe679313d9c5ab352269292a20d52494951531368cc6d2b4109b8d9e7355284588b92a36505e66d08723e3735588a34fc50abc8b10e4792a458439c4751ed371b0a9a7f655052b2508b98bcd924c44cd5f988a34cd139cdc4464c998841c66826d07b518871ec32662751fd364b4378ff3f41aa444c839887b29e9fa1cab33ec208b8987b22ce3611fcd5ab15046e47430cf1fe47511068d841b3e4a19e7120c67c9687590cf928cf23e361226d27e9710643b3e87355889ac6422c8f1eccf9ac6d250a39f99e07545942a38ace48ca6a1e49c9067f4d91b458891ed4731649171564387b21d9f353fc9a9fe631160eacf4dc8c918cf9ac0c3f847cd5162629cb3d37130de7fa8c4e551464ba1fd9223c3db3c9f8b1cac7b67d0e6a2872d7f87b50e46836ac3437931496464fc86a5ccf282acc54282754951541c8c4391648d434b91e5184fe474341cd56226b310790bb28d1291d055998a54575532c6b21b444a4695a0c954a246495e68b22a1c59e0fe5319c8f99f2591a6c8f91623e87918713d925528a126b5126b4144a8c4667e4659e26b0943519919418aa0d92fd14a46eaa3244188391cb433e5b1b4e61a3cc488e233d53398a8318ff5589b67c6cf30cf3fe362accf89d0e6af9))
(br 137
(k 9 15 0xf32467f9e70126252d3312e67cb422ca54799e20d5ef380cd4559393dd364592d44a461fe8b5289108348aac52e5a8da6d9e26a892ba9391981a949a848cd5564db3e1220693a5424536cf246244874489ca6c8b528872ac9ca6d9f3580b5447c4893652d1eba4d64e8184c912608a326d4a8f1563dd234394a4dc7caf0a3a8691558f74db3e222371f50c51e7281a6c6095e18d1f2bd4655c9df325272798f910ea925a8dcd63e1ab2d3049ac6dfe4646a97a64aa4424c193be44ed4a4cd1f43cd4849829ac2d1e11b3526b0b5785291b7f9ac7f1358f91b7fa1d561fc46e6eaf2728dbfc4de6a2736f4de168f45821d1a9695ea909146cd45ea4f250448da8725a84916919a88710e48cb552d51274d69ef3419311424c87f67d8423ccf48e8f2528ea78a51924ca3cff4586a94a6d1aaa94d65a264c957ce454d358f939a38a0be5359bc6d37151395188b26cfe2a48d42c4d48ac2d228b043cd62a24b277ca0c51d7a648f9455324569e9b47939085a8e961625ea5d4ba1cb5fe48c4d6728dc549293b9ca6af95793940caf545432ac9686aa232d329451532d5ea2a2a3110632366a45673478da6d9f0d)
(br 81
(k 9 15 0x92a6ad52361be7e2f58315092ac4d537c348a88d9835992be48c841c36a2455f247c3e5835992bb4496226493948cf7ae8f79a9f21f32517b0147a6c7c925588a7c551a435454d5150f7255e89dc2c8d2b3276a92721a7ca3492893c55f2b11828aa4abd079d1d234ee324ee1621a92d664ed53e893a2b1f1f26a9152072588a243f69e3f4d58fa5d0e1aa9712e8f4dc244d66226335848ed2f49697b3b12258a77358c896c249ac444ee1693937153f66e12260c251122249c9b1e70b8a86f47c8f95dfb310ab3ce9e4da4e504911fac19dc652a47c8fbf48fc2427e2a8486b1bc8f8c858a3dfb3b18242d413e5598fc9c308618fa6e4a50443943a7cd44266b0b09ac7d0e11747e6b7515e9efd0bd4d4f98fa6c929f32780a94aa8aabe5197693926a4e49cc7df36d8a9438689fc5448d2786d0c86a324cd3f8ab548aa67114190945519131a1c34469564351529486a6ceb114a8889930d12396a6abd139868ba98cbd9ab5602ff2228c8bd80a4a26c7ea1288a321c61a324bd80a4b3f3d82b3279a9271ee4ac91194266a88a351224e92b2492bb449dfa49e5a4252792af58249d350555664f257c896c05190958cbb493a02fd13b9ca4f255286724e83127278ce8724e52e024a88d3895c5e8f6494fd9d9ac3e6aa4964e324bd8c8b3c6479c066b3308caab3b9f90d256b24dd25a5c2e2aaf)
(k 9 16 0x15f2507fcce227ea36405252bde68b24a49c79c054a7faec3e53246cc64451b14b2581a6c9ba3e939437f93f53d1f3fc8b29a0616138a622964b1514592c4498a4f0179892a029b04de36cf47d3622a9b0898da86bb8498c8fa121fc9b9189294b3113f152cf98c6d274268642c93aae66530c9444a57e931135a79c62a4d4fd1339aa4f158092792bcc8f86b33d3319e2228d2a667155787cc9492c045dc343cd3357c564e23e972ec9a8a1be64b2711146a6a3ce4f1584a0eb287091306322864cde71919e99c444188c91b3320de71557911455fe14c4964649666819ec2f55e25d032ba4bc8d36295774313e4fca0a7d0e57bce1204fcc4ff4dd0c3fc0c45501117115295ef3a58859faa52bcbb0cf8da6c24b33456167e91b237234d8a59395e2369b1768da4693a4b431aa80a4b338494c45536112872f48ab3d5e2448aa4b11304a19fa2f4c992c061283085c55114054a578d54553524e8ac044894b2584bceb29524a1fd5628692c3479983154184aa5cab1378aa2c23e4a11e67cd5aa45525798d51f335496868309dc9515458fd45450e32d515d455039d8c193c95067d1563cd060ca6a88b4a94c49d334fa3e834b92526ad53f479aed9e8784821e1253119929fa8abcc10ecf123989fd2a49c79a1e4abb5284584890f435594c54e324650d0976ac2686837fac4405090a6af9186aa4a1fd4b035584c9113b4f7312224d492c44ed98b3c8d87b92884d0e0206a9453e67cc45ec24a72322276a4640491a7688c954b034d8435116a9b458e3e7b0eda1a3288b3c8c8a1b3e1a286cf88abc86a4a26afd22258c9446936d5ae8d5123a8a872581c2506f7))))
(br 93
(br 127
(k 8 13 0x4650119b1120223614ea383ca431a7b11048a35464451b43cd62a45443c65da135988a720e828713f43c6422c98a5e22e7b3f43c45aaa91625183a9d63ad9b2b8896b28daa1369310e4cc8e5e1264fd0f190934a92d4e5452533f41c2e0f0d09faa621d3542d17318a851a5e83cc61a4b50d10b98b553584851ac4918a39fc1c4fd539ec6c18e464fd472f8c93d153968579c431a1e6b2f80af428c8d98e2a45428c8dd4e5a46e2b6d4d831a5437a8c52e5a868a34451b8aa1d524ac9798e4e08098e3ea30ce51c4449901444c72f0cd38838d552a53c6e6af9)
(br 134
(k 9 13 0x162752654f10e41d324951b37cfc2c4991625e932658184ca9e372f13f9292f8091520f2d4fd1b4ab3c928f9418f93f8f997c9c1fe864fe6a2f4b1112879193f16323839071273fd0c264fe9b20e877c825d7a49d3291080af52e7ca6c2651280a1e5e2364956217b0197a6c838714065e8767c2408736cfd5621c9b4c897a2c45a5c6d0879fa0c9390f255888711b43cd4938718da5e6f12f9a9634268625483939fdf221c45e7e6f09991a2e29c9b21e7e2564e7f1624c86d41d0f2f6a849a86f90c6499dc4d90f2528e4467e26c87a189b83a0c1c5f246c8dcc5aa24c968f2752648788a559ecd071558bd09141aac995390324743246a3041dae230743923145a8c5c2c4f3271118191729891a6686194a751843c451783cfcfe0fe8b94c9a83898e5610f3f27e8391d0d9eeb11a2553225d7a25e992f6460614aa3421e86bd418871f2cd202514eb88a5526af)
(k 9 14 0xbd2563cc54c1e7f1525f031f32720e79891bf449a2f154a9523057a2f49593abc9291510f257c895246fd454a1cd5255ec247ea6a45d2a33d5248d7a12a7f13d9fa5f032f43fbe4678995493f4be0611d235e867bb48f99f257ca6e621bc7c9fc3e4953fa9481837a3f257ca1c24d2a127257cabe4e4945299f35092a94fe952aa1fc9b19e7112258a1e4af90cfb1892b3c8943af61210e1b436cd4de67c0c88a5426c554de579c65a0e24a94e8733e6af966c6c12792be44487f47df2878489719c4a9467721c4260649df27f12acf52867a4ef922a2224450f3f92c0c0f951c94fe2a72567c5c20c53222a37cc7dd64449a9fa1fc4399e9588c5c1fe821fc8c962cf9a836a1c369d67f15138ac6a7b3e2303088a373538888cd63e14346ce3356792b2631747ca1c9cfef966aac42d2a22aa913f8aaf5360874a9255ec044aa964e40c4b59e29d230fe43a36958b90725e872c67f125438874ab3e07116681555319152504cf5ec5492a7aa287f33e5a4fc38b3e5613f92b352f19e3367e24a6d979dc9f9253f8671e59e9581897a1c498ea29c9ea33511d50f3f54c45d64044fd434bebb2519a97cd425ceb21c9e10e449d7253fa545390e2469b3ac879795911353137238f84dc8c4890e8937885a6a87122495629b67af612d5)))
(br 103
(br 117
(k 9 13 0x6ac546ac44888d58cc5c319262751b6483ca0c8dc251558cd426b1b8a8ed8c8c919335808d522b1b19a25dab2b0939a951516331788a54336227681fe4a9ac44254cd88c653a3b49299b11558496863366b1126a92c25196ac0c4d6368085aa6a46c9da2b3489926d588866a2e3366b1b8aaa48089b8489ac25158d825d37096aaf4425154d9263b44e627354951512589a2a8bd4c3fcdd1e22688cd52d137254e84d56b132c444e6aa192d4d622cd5583ba6c55936531153b53533556334495354299a374d98c96a4a8a92f28f139a93566a4e36f907726a631477c84aa274776895aa62219a714050328f139a9ec44489c6d5223c9f9ec57c6e6a935a84bd1c5392e57cd421686830a925e8e089cc6368525c89aa66a50e469b5e8631fc4d6724d51988838a5c91a564c65a7fa1a0c8d93927266d0c668ff1b9a91b4ae224b51b91a6d630d)
(k 9 14 0x2261f30944c44513548898e3357cb352615227cf9589153252a9b21a09343c949bc55f3090184ee9b8689322a9b7cc4cff1b10d5e94a434f90d541af612095a0d630d1065586324c8386be59a42513226f322693a587e956952f4438799fa835e9f3091357cc4c548712a5f2cd99a5c2370d8983554a66a549f4190908bc452a1930d44552cd19a8ba1b134989f12a4194346e270d06ac264689af536f71aa27643c94d5848a193a4f17a978984f6684be9e12f9ab250f0929e11b64cd4f911b64c450ecd1116687f2a50e4e9153b5821b4a909d8c91a4f0ca4e99d93134988a9aa7687f9ac4ca50899de6a339312228aa2e3551189cd49aa23253fb3557031525e91b7c822ac93e43f8f71166aa47ca229527c3dc95919e689af5364d49d2228a91166a54899150e226f61465174accb1166aa426acd4ebe47b8648cd7c9c42559b118dc35261fa84af43dd154f92a1957b0d13e66a7506af))
(br 87
(k 9 14 0x11a1d4f352a544688ac2d193f54a234456220b2fd46682a54a93f170ed05751c551a45449c964ef91358688cbb49cbf49aa5279a3647c549288f27aff8abe446cc2a59134fcf99c82e8aaa344c0ff595153f7ec062b0d459351277cc94ff1237e9019a89320c8b8a2a392a7426c835094588851c9c7ec56030d4f883ca5191eefd093439ee236f989c344588f419261171b3ce271554b249a88dd05fa8c91b1328f888389d426d0b89a641ed4288b261a29413649cad0d4c9191fc8c9e64191949cad4b114a8a0a3286879943418ab244190e27f45455353ccf60c23a8e28b26d320e33513a145fe25d17144f332cfc23c79a5665b0c5527115491546c8a88db266a4d49ac6c46e4649c36a27109ea1a994d92d25447c55520e2873ce6b117cb3486853c6de61ac3da9c8c9fa202657b91524a4265f191378a9531b9994c759159288ca6b152a6371328a8a88a95ca78dbcd163ac953dc8da2a25e5e42d2a195ef233cc22b1b3cd17134d8839273ae870d24e7e8929861226b4349448e6aff8087ea5c2b301a1bad07869948a8a90f3584ba305015869f159993d22f1393a3d063f460c64809073e4eb86d2c8492526aff8087b3ae1a612023d9171fb4126e7fc054a1ad0b45d821e73d435257cc9c41dfe27e7127e4753c8087b48c34ae1d51747c5546bd)
(k 9 14 0x42cfd1e67f52c5c758a33dd4b030afaaaa38a893c541fe4f254892d0fe0fe4fd664f25759254f48d12751a267f52be45192e2273512e44c0427e8f94d2eb18487ba1c518f34bc7c9aa36819037b9593de4e18c45c2e268f489033dc819ee974d879a5c304613ba8c21713459134b9037b8f924e405ef1740d468f528f942453c3441a363392e2033551c7c5aca38a851a6a7126e4a28e3624b0923693c36869f759331093e6664364ea33ac8a845cf438a8c8ac4e6a7cc6dfebd09788935254fd11e3f92b118b93524ad5294fd2826a88f1fe6b151d64391e2d45924a4fe626d3fc460607f38b541c4819b67e4b88f3fdd7110ff24e8a9439f9fcda29c93c4d2e1fc9a93f8ca368b75ac61a24d3526a711d63cd2e4d5471f0eb40d3626ab193a3c2274314338c451b9a8a1ac5615064eff12d24f0da19e623c41a2638a8e72207115a9fdf2cd)))))
(br 80
(br 99
(br 126
(k 9 15 0x8d1237bb549f91949505325821f6460f34a954799467d8a9059387bc8c46992c1a2abc919821414556264a0b2b20a8aca6da24ac922a9199329115a7d05053e84968e1ef2591ca42752f351ee8a982c90c147e565dc168a12ab10389d45192a7ba368e91ca47b8f7469633598b0c4d51a182c97b962176799dc2ed045892f354a89728ec182c244acf39292a4948ad3d764948a92a8d9a848ecb25454436564c62a56d255dcd56220c92bcc971390c320d1a4c88340cacf32ee9315828f326c7ba0c7993146506b126a3cc1767e838aaadaa27656e6a5da240caaf92c8c28e7e57a825063222ebb1412eabe931564b3427d7646c9b2ee464c49acdc4ae162ee329511545d1f6691582d248488fa2f6f298af414ce42c9b47a463352752cf7a1c94a588faadef01398334cebb8189c99a8a9fc92a630b19a51d4982aac9ca629aaede62928d20a8f1358f95e4049ac7d1e40537630a4a4acd47b2586a5)
(k 9 14 0x9b23c1ad1ac108f3051b1b02576dacc2cfa0ba4798298a5653d478cdb51af3182295e623252c6c67a2a33e32454cfae8ae9fd4af33e83e5460bb304c7478cc6c89a1248499a5715b6867d3d478cbcd1a1472519f1b24a4b893c9493d854f7c8c367bcc174ff5591961b053b0513a1dc649765323ca315e61cac58851e4ef9325469d928991624c9926d08f61b3c849224d562245f230ca364a745d91330df213647b0d9f058dc340c933cfc9aa168cabe2a4560a3242251a58889648b119e8bb251e26d331522a2166a4c8a322a22d9e8f64c344c9864acbb08f8cce62a4649b52861a3d9f058d8bb2648aa3208367a3e560be99132cf5dac42ed3226d1ea5026d76991368f5289b1628f67c141273f9094daec399164dabd32454cf2951e22aaf11926d5e8951b264a51c23d6264994a0cd44fc57c96162c292c9d0b5884ee4295d6423ebe9f8a9a7cc495a4e54d259220ca942e824e47111b310aa4694b619ac540a6cf8d8cf90867aa44ce9f358a8858733fa94858fecf92c15e6cd04d9191065485d55ce59acf11a7fb060a116b110e112872454626c45a3713295561474960a3442c85cac4199319458871473f1371b548830e619d072b18733a7e8dce43fbcd56cd8a8cf1f445bfc0fa8b649153dd06cd0ea648f741864a1c46cf7989d536a923644c9fb362a44d1223713106cd67aae1ad5))
(br 93
(br 134
(k 9 13 0x6195e42484abe529516245592cd058d1c90963234bcea15ec3162cd1daeb8b915234618c38493f09631d0dd69521261ad65223657b0d09031a6c8aa0d92cd67c1c4be525892f187172ac368c37cc144d49aa6d9a61b3e363b4759f276c5c20d9a619f276b3c3f8ff5899e61ca47f91b61c160e8515e668cd75936334af8589f2be4e30c4f8feeb424398feaf27e9ba18c918684891a555f297e8cd30c39abc9b24e4fe463368e5f19a61a9e362b2a2abc4b9f3090fe578634bc9c64bf48495e7e8f9b6a6e5e56475bb40feeb4252b2928a66c147599a26d6a514eb4860a30c90a52eb0e6af4ad0c42652272cd64bf4579fe15e731169fa0d9b0b83a644159a12646955d625d39a792924493b344159a9b0ee4b88da4b0537b0c82a4a102468ef291fe0eeb9f8469924ca6c82932cd14e102649db29414ee414de8db0c7c861a5e525b4a713d33099793f21229e7f2f1050fe5392b299f871254a731c1dfea3)
(k 9 16 0x2944d67b093e44d67a09f4d8ff85ac4fa06b4693d3fd3e4ab042551a4d5179ec6c4667b072424a8f927b178dbcd4b151252569494a67a431b3cc79d74fa2643cd3e1f493954a92e9143ace63ad0214e264bf1b153077fad44f8da4d88cd0cf341c4f8953b9371bb1a967a3ad0911984bcc4ad43a2a32c124213e97c85196088a9f2994663619e7cc6d1979db47f94a3e61203b8df598db0ceb2363e5e7090a78da0eff228c13ccad92b1b12946e567fc1ec73d46c14a0a0692867c6cf39a82833f2be4251c9426d274cc6c8bc1c9f91b8bbce2a26492bcc7fc1c266920c71b92c5c2ae4a1126f09b4c97ccf8dc0e0acd252828eb8b89712aeb8c882a53172c226e0682c85322bc09f31cae86eb1024f9572714a57c2c7c92f90a069b09488bd15032f10255cfdd6a39292948505085d164282d0c3f9172ae4e27e172560895a63150f94d91785c948195e24b03618b1c5c92c0dd7290b0ca62aff8388192ac326aff24e295fea2c149f84cc8ca57fc844a86793e3b8be859a8538994abfca53f89513251a9d1a4d87cd942664230c9b7cd1493937150771b43993f5f42cd4e3311464ad2148c415fe9f42c644f8cf668cf619273f84a4ab9f89567b0c2f89330d9ecd3881cdf24fd7d474dc9636ed1865791b48a6241484a0484aac4a9099e8a4c560b1b4f8a52c493c140ce57b0d0782aa46698657855cd485c168a26a91abe524144fcd40b12fcc66a2be52718da56564bd052546091b5285892b4f57c9c608b19dcc18f852a049557b0c11657a068a15ea555883d2636cd8b84c9629b236a50812631b97b0c91a2a5586f8db3606fd))
(br 97
(br 84
(k 8 13 0x12b9ec14679924ac33cfc48a9e32ed0a727c341754b9d652769190f73dc359241602434829da910a77691566b263629c8287586ad44559224c8da9e0acd9ca8c10e4a895519d4f93261a19ac98a88dcf5192564ac3894642ca606516370d27e95c55da4342be7e4f6361ec9375cac436b20f64e91a42a9dfe2349d49ce60b0711b11f64b362a49d3f2bc93a744682ea24cf66a331b82bcc24c9aa0b1f192a7519031573f0659fa4cce26a7684fe574582a5d3a126539cc2529a93d634893f798a2a9d92a319a176b627e5f4999e3626a82c9d232324a61a26b0d6493982cfc4351b1d66b317b8cd246f70c92567ba2a9d5efd)
(k 9 15 0x19a24acd938335e6af28d1b1510725c95a03413268a28caf192cd8a84bd1492b366a19aaf3dd4afd11e41cfd4b8974184e8552bd6b292362bcf77e947359c853bac3f53a9708d83932335faaf95857bf48aa8e0214ea311a4548bb35faaf648a3a1441c7693d0a1c56aeb10a5a9d64bc918d9ee7324e4260e7ea5c24cff5a84245594ad43dce2eda38ed48a02109328aacd64a8cef0d19a0974da94839828d20e92b362a047a6d6b290974792f13b394054735146c98689298229c33b3e372b11a137250cf3d14e7599f0d36ce60a2524d61ac930423ccf29e6a13598cad3d3884d6629e9b51a28d371b22a5461b0708f3893618c9b64c95da0c992947389dc368a33ba026f0aba39265f09d9c86b24e5614b4926a71a3860a96028f1224be024bd92a77ec0c7592e51a0a28b1b7689f93f81831a7672a313af30518ce634e8398c9518ce6376c6e6a23caf11eb50a398d1e23c479c44d51e6382a74579092571b47831a3d3b0d10d1c6360c95189d4798e4aed938ed40c79a5c86882c0d3a76a8d36f90c11f28a94657bce7a11f2b40457bcc9d3364a23ca310699868f30f328cfa174850de41b053b0533464c36320ee47c6c8aa0af320ac10a33b864a8c7347c9481873192858d897798869dc799933d51cd41cc97479e61e6b1429053b4c95183fd3b0560c64c62320c193c04f39e90124a29e372b26af341d3b05334404c95185195f0132457cae4a232c92b2399057595f2b8d897236415d72b24481b260f0d0a3928c90f9398a775cae362631b40e0eed38882b041e707538c147a8c4be02415e6af46823cea24e5703122798a79588723e4e14e24d1f2b24501819017b9cc41582a31da8296243884ac53a971e626b17808a724e6b95abdfa95))
(k 9 14 0x206988a38a9d68320a22e2af30913acff09f758a19e68ca7d228d829097e823c9f81badaa12541492a87214fbac8ba064acf992a45da0da7f40c468f33f9fa8b52b047c94a216a51f220cf34aa362a13e4a893a0c369fd4b3d28a7f88b8c89512b399569f12799be67a8d82846a5406f95d052a282734fa95fa14390a4a9f7688d9e68b1451372551c344194628aa38b860d15150f739a95160f739a953e28b2f3dd52fd060c843dc368a46cfd9a91941cfd8a83a9fc9b92bb59222a55c5c7ea0aa916282c345894a4c95614afd398a50b182c1c5894a8289ac54a555bf5072b06b8a8991fa83a0c3da8e1a0ab1523286cbc8aa324d61b1b14642e1a28e2f252763e96348c44a8e2efd4584ed070702ed242ed062afd54b2445855c5dfa2568bc6c8b917a092b4fd4f9aaae2a156a982bcd9aaf045a3cf31e646cf3849d70509d4d88575c345284592f0d4d88ca727d45420cfe22e3225d370d75b5413635506f73ae1a1aaab81892a3c9aa32d51aa83a0cc93cd16cd5883ec24cd21a1da21ccd86b5552eb14a338d58088da0f093ad3e22b0922acd79a2c798d5669093344c9036a9e7133f8f30ed435aaeb08dc15e6cd54a4d6a2071304660713829da911154993e0ed415568d8191520b214642362a82c2d16a509d0ab27e8652cf42967a8d09d4994b19829213e446c0ddaeb60905434cd1ec20b0d66a0c668c976891a7cc986a642362a14b3d0ab299068d8288d76b0446e2a204459371b2760a115415171b66bcd5ecf))))
(br 93
(br 102
(k 8 14 0xed22e55a34c9098c6d12bd0ed4a87c9fe8696a8709fc34ff43a559245ced28af90c6ff4686303c98e5f0d3fd7b070874a91a529431ff1b5590d1ff0704b21c6f6184dc847f9c4e71b5ea140c6f98d8869fe896491a2352a0e24265f0d12a1bd0a1f4711bd1b1b0718cbfd7aa30898d9f24c4929c41fa738da257a1fa4d9b43fd2f38af61a2bc3585f15d3648c89318c939c6c88bfc50ce6ab19283911325370d4aa64b188cc6c8da2efd13f5591b8bc45094a89f93f97a1cab0c998a661a13f12f8cc251b44d047e9234c91512f9ac2458c7f1923e0ba6397bf51331091cc5fa26b318a91b4fc9fd8cff8c9c57ad5)
(br 127
(k 8 13 0x735ac345a9154abb4297218685498e2abd09eaa60a8688cbb44d4f9989538caf4415525eb0e36187211f2ed25690c1461c344142bc85060d73f61af60e851f20c7075e84bd1b41d2aa924246ea280af60a41c48431cc52b1b7683184acfd8691c1c54cbe1a9917a76b047c84f67ea982883a369576818d6a4a9533f8684b9f260a0e8d98c4064286a323e63683cfd7aa310e8288288ca0b1b31cad2a0893193f43cf49ec549ec1428e360da41a1d050c6a39fc655213528e63151824d6630923e84a2b0112f8488b1cca38dc657a24651cfc97c261ad5)
(k 9 15 0x54a648d0fd43532951e6305021cc39bcc79bf52aa50fd398e212afd247196082e88138a2c1c6327379af482925485da1e4c120eaf20f3f8a85e8a4b052b297e8a8c148285f7e876cfc3060b519ea544a921528579c57b258d84c97a44cbc5491a2431b4444c90b074a91b0e290c1d7b3f17a25f4b4cabe1a152ed1528d12140a9438871306324852f2be1abd0998284da0e8cc84715e9070be97c6caf868a514b1b1078ba56af7e90513f8caf40e63f9962e17a8299656fd60a568ac308da1b115a9da28d1a16a46c345a92aed21a76a8d924bd3f3f4ed4c88a9fb291079f8389323e5473f97c344392a1cd0a0de64c94f94c8f951c6d7a2c68aaf48b1473f1928697a4fcf3438bd234c94a9471b6a8c91369909964c6c46982fd14660bb48a851c367e464fd6089fc944a90af98daf58645cbd2645ebccc112a5ebf43ce42ab13552d3d1e61fe2e952f62a13321465da13f3540dfb1b13e1db1b3f52ad552cc43e5e61e683a349acf56a4f49090aa5264c1829aa295fa25410f2f518f93260eb50a321e7e48e0e21c9997b561a1aa798304c62551939d7e363560e9f1e63063683abc246d5a1851b244d9822158651c86365043551b2983cfc1469b46636838876a9fb1f06aa250e20e60a544090a4cc3446a2486c058620260bf55e2347d12e811232250d4047e8521a4490d224de57a6416d2e9fb55372f5ec2427f0308d2d67f0d889821e482c2476a1b3f125829da09591cfe1a992325e9dac127ed5a18b52330524aed2f430d03769053b5255eca439b5441a0650d3f61c360e2648d2d4232819fbb41bc54a3437a667f0d1074344a50d38c967ebd0c18b9172f63e0cc4c97b239fb5546eb)))
(br 97
(br 128
(k 7 9 0x3e479a544c91e60c0c548255832b759452a5ef0504c5ef111467bb252a40c7ca0a992068f1d67ca8d3b0d2564ad0d0c12752f17a5852c5dee16f47c5c3c9824ecbe06fd2067b8a1c8515608af798eb13aa31824dd4351bdcaf92886a5c97c0caf25e91bddfabd)
(br 134
(k 8 12 0x5497aeb088a15d63f838c1d2f3f0eb5884a90b51548479cd9b1b105839fa81a362228f15246c1dd69d162668fd5eabc2c50520acd839fa11a5e87154c1c5e93f58bf55e274415524fd9a19b3f4ec445ea32468872c4cd04f9fa570554c1dd607758a14991edee8311e4690a4648ca0e8f4a88d20e1bd46952062233f758f98d875ce5ee855486d2250726a4a90781bac51a0af94e8b11ee328ff1d64bcfe331108f8dbe43aca39f9073ac1c49f3f8d8993adef0566a444788d9fcf71237ea0e8aabca3469211531123ca5a12991124d5f2a34e88186d8d9ee9120e3d85551aa445552996693f41c9907f3d91922e7f478a91fd331b27e22532f71259489fa6d327c8989fcff4483789f3f83a8d2ac9)
(k 9 14 0x13f54d144fe36f9048c6d523cd7b1513f12252c6df25ebb42369181bf41e6bd8a8f950c2f63735768207077cb3446e422a622ed11b3cd7a46d9b15111305d641d063e5e7059ea247e8335360f782b34ed9a86093b2f0ed414fb3f7ea44668a2cbd3f7eb26060fa7f21275a74418eb40d2227592ed7c87595f2b1fa5195ef35ec94325ee10751d22cf0cd4889d335933f8181c441a14f34ec148d89fc168afd0714e93f27f153e84167eeb3dd0aed28a9aa0a4143fd071115ec93d864c6d46cd5491b1fa972bc7e87e9833f57a0c25e732be36f35ec643b5154160e24238bae4a13f75c14414cf75bb446cf64691b55b3622415821058195f450ba14a7926260994e71b7e82069d8c81a5d72b92c1426b1b7c852c6622cd23683a224ad3f8c851a8f1b4fc5191f0307f8d90533dd72b92bb420f2f19f23819354662e19b1b20b4595bf52217b0922f1525625e2efd1fa4150945696af22e24b2b3e60a3e4496327311939abd7a0fe39cac9ec5dfb1b79846e2e7f021e6b1b26b0938a4a243094c919133030f6a33de22cd22a7c8f940e0e2631b24b2951bb59295)))
(br 103
(k 9 18 0x5ea6c2d66a7c8c9868f35ec2454d1764b34484bd4fe324fdfa3f4d50c93ce36bd13646e6a23cc135632202bd7ea966220b213e44f91979992bd09e1f4b52362a4985897b19399222d43e8fd4d49b44af5e617b19435931b08726c91182c98d86a97b013265f3f8489107eaf60e9fa0c8d8f6096732128aa228cccd1ec966a2c489e63044da264be12bd8083f61266a2479a547e99a6a9820cd7ea0c84bcd7b199987e8836ab342f5fa2c5aa9b9fa5c276c18c9014648d957317e883132c91da0834ec14bd29632c1898244c98da233520e2f50560c66121fa838fd5ea0c911198da1a838f63f532c966c0c66a1a8d882a549595246d370d050e1a734f907196a8d522a82a1a14739c164a0a1cf4e671888399c42373d399270d6aa7c2a50d88c056a26d1b027b1b86a124ce0a734f845c351542506d55e880af4d53b4418e70506d4a93a6ac6582eb0cd2668aaf50617ac921a3357a8324dfa4ac2f64a2264453566aa4bd8c897a26814842a59b1186b25013d8918e701089af536c94c84152a28a94a0d7b190a54592a20d7afd6085a92b15095a2846d7e364ec14fd2124668a1354be8a8b8daf5e6af)
(k 9 15 0x3e44788f81c647f90350e7e8d88b47c348d9aab50ff04f5d67139a7e3627c849ef017e91b44c1cd3e3de030933443515115389cd3eeb6a90910939c6de6bd1d646ceb03e503759fe9d829aa04fc960a80bad7a24281badda71a19fa0eb3fe0a9d1d6d512145a06a50f34054abd8cb044056a232a520279a560a7681e74545a94798a524e56957e88cbb44d51551a8afd04d91b155a9197688d0739da95fa8b22a76be4455457e9daa9132087455fa8324c1ed3f9d9158b91545a8d1a26444a8d3a23c439ec4ed123888945a8d6b0d6484161a529f23e4ed41443562fd2331154a0c8681c62f2546458c351619438c54499154782c8e2873d9330d54b259a21a2e8a2c3505454e26090548c5159b2b2570d7e88ca0f331024ecfc3f62a66cae4a8322a19a3ea6c335fa8a9c64a2127ed84246839f31b3f6c2711462a60f2186892a3c7bbf47ea2a710cd3da2aa324a4494a8ab0632c91233e5461ff196084193f45546759c451a6e4a1471943451c5491c25fb012128a9214253a15f52cc945c26363048b26c7ec94b393348d1695a2f19a2bcd7aaf))))))
(br 128
(br 83
(br 94
(br 117
(k 9 16 0x23ab70ab3fe2a2267bc7e6a23f3560867c4c8a8774fe6b1f5187f91345c5489c156f3915a24695ad56e40d231ee9fc7c21e85256aa43d1f3291f5a85121e8fa56653fb0447d5648d1f7f90986ab66a1fe6095a6b0ff3ba7e8195aa38e90f1ff1d21a7f8ff60cae0b43246090bc68e8b89822a9ad7cd64a85f28e8b82bc65624282a3a7f212cf9b8f726611a652249b9e2771e29f9084dceeab7bcd5158fbcc579413ea3e505e254dfe0f1878f18acac7893f15f374cd433588b3ec860a20a5acdca198651bfe3b07095274ad3cca38f9054365615f371ee12b2b57c3421d82ab2563b8e642a069da191f1ec8fbcc8fa8c32a8220656a8cf39b90d95d44224ad1966e2161a4e856a1d57433f83dc350727ea5c7c4f4f791a06799473726e16a829473f424af3de1a4e91f43d57434d8a340d071ee121959cd034ea7c829ee51cfc82c3d6f25)
(br 97
(k 8 15 0x4d69e154f73049d97c0c8f8814d6261e2a325cee1831381892a8c4eb041324ec8e1afd4dc2347d51c4c928ff519fa07f8ba74ff60d0cb60cfa192333ea20f49d92a8c1c5464ebf44dcfe4ebcc1fa819952a40d3ac135d2c4b8fd23ef37b90d2744e9c422a92cdcfe998191348c0aa849de474b246f713aa791513b2597c0d469b09740cf77e88ba3e9729f033dde61063fa7420671286639a8f350cfe8960aac819253f6468f8994545190d7ec8d072a8fd41cf357915246fd495071562661b4384847e6a893fd82bb24a3f47ea5c7f528546067f1fa83aecaa0ff03123929fa83c3c52899829073f52a974e8389321c51f050812951e4c9ac4ca0e799fa955782764a4ada44e92b192963fe6687c15832b)
(k 9 15 0x22a86ade1e3c48a9c495a642551586ab44860e8a99ed5578d57b83fd167d1ee9b07d60a12cf139456764d6960d54e4b73b8b9393e4c141c1f4558cc5516af51852b04478c14bccc22e7216ea521c82d0d822628b6ac3c1a66a2b54a6abdd571307d8993519f3b8481ef3b5ba9452c4c41d255bc25163043047f1ce8709030d0d5a4956e255faa555852d0c43e628ebf4435ee102468fb2f51add37031373546aa6e0f79b9fd567384835c0c7b1377e8f123d0329ef75ba2c4ba067b8819749ba96f73faad4a0d545a12cf147031378ea263ea868fbdd3644d174ad1502098cf64da569d10748d1311348ecf3b3d9361f434a551644c91982f725656d51214152345626f157bcc918fd9aa2a3f497947032474325e4acae1a3cc435fa90c8daa2dc6091f5b9faab1e65b9fa3f5e3315284c86156bc415b2f8185696f230ad97c0cf378890bcc45c8daa9b04dcfe86998d53c5e70527ea38e856c8cf31252b4fd91c342566a4fd1522a7ec1d0248441cc634a564608b4ae466b8eb555e455432062de472511743e863f63eab0a7a6e5e2dd2f12f2569efd1463f52a1329b2be5e26caf21d5b4391c3445e864848a9fa878f8fd8391722e9acbd217986b1193e91f4fd36a32c626cb6950fa2566a50e1b2191b561228c8ea2b2f21260c7c4860a8ac1c909395193522c8ea6b1f9791d83c8c87a1a9a935354529076ac85333590d4d52a27ed541cc182cadfebb)))
(br 93
(br 106
(k 8 13 0x8ead4a510913643cc5921ff3348cf352a349190e47463416561e6a520a79ad60e7d1211ac8752843a948d5783f63e4744bbf68622b2f41d433ec2410748cfb3d4cabc8495e1e6fd43a95031711a3e94a47c50d3584c5d0e26c7d3fe0a23ab52946d21252a348ca0e4767e3cd43848b5265a67d90a7c47e627fa12277355153d3f45168634e9eaf26a1e6a54d4a0c8dfb098b9451367f98291d745293b48d5e7fcf64247c9e8c17ea949da464d5231034531abc4c95d15f3d31a0aff95a542562e20a4acee3e4744aabcff9584256a56884cbd326b0288aa9b4ca8c2655e1369984a56470d)
(k 9 15 0x11108583845c856e2acf179a34214f326435add023ccb7558b741dff3d1fe45c810feab3fc798f38bd2cf2204ff3c65e09b4cc1c559e2f3156c10614c9e655ade431d0c92967a3fc4856ea53e879aacf122283bfd1a1352ddd6810fac91e62ae7aa5928ff206ab081bacd3409ff070ff31956b713e20e8fbad0253d1f559e2f31d6789fea38ead423b4353e068b94387892a563e4548aa944be0654c75e211a4453228e3aa911f8abe5fead23a41c254a94c96f2b1d62949983c84fa08d2655f451e62572183c742433f83a56eb4091718675c3c61a3b1f55841d3246d148389995bac8fa2e95c75e213390c1c1f6222a60e4fd6e60cadff0512a0f38ba5695528459a657c544ad0328e3b0710ea54088fa1c8fa555630c8728cad25422e0640d0e207414d52aa578bf416f2b256eb14654a2248cd32bd0964bf51a234c90af978f9212c9a1a64235d711222fd4a881a5650e3eeb0894391f4d9d62868fa6d92a3109919d63e5112771d3c93b518eb82add6a156f903fd1671358a198cf25189b246af4a888a5f231d71f1d63ad0991d0d0e8d0da21d5250d0313657a13234aa655b0d))
(br 97
(k 8 12 0x14595b2495c343c50d64c0c7baa40f74b4ac3de6e95bad530520e4d52b54895c8c8ec1e061254cc8c4d64a4ae22eb26a92be61a11e83d4c4ba732b13343e56631e60ff2b3cdf223aa2cae0e41c4c9073ccba88cadd6a982a741adfa47879a86ab3ac82cac9b1ee79a2a82addf21e64d9b4175e62751e4c9823cd6f1d07b2ac9b099789572b3c87f3042ca74d6fd81a943f91a1d669974699d6993047c87323cab8b8af304d395cf488a422ae2e10747abcd395a34515356090712b839d7251d711348ab12160d2c92a42eb2663cd07698c141e1e41cff43d1175cacba9d82881b3cc9414424f764a64455f28293234d93251313adee2748d32607118689d434528b650d571713609d35d2c4ca6e9f0314a2bcd3468a2956a5a08972bd0d88cadfa95)
(br 96
(k 8 13 0x3546aa548abe44161e7b847ccc829ab0f45aac528f93e822cfaa58e8957e8a31fa8b9b93a13f3307f8e93ef755895abc7ba7c4cc36abe6a12a3eabe3245dfa8b6abcc4153a27daa12ac90459f64210e8b2547d8bb561213b05121438874ab5626d312b889214d54a47df21567f96a528f74ea429f16e1a72b5a95af98e839824e6f2b479567f9b4908a5215f31d12a43d134adf21cd0708f6988f164e72b4fa760aeb15a5287c9f45ba942951e29556ad8a8d3069a86695696a52aae3a09ba2c6d55a95fb03)
(k 9 13 0xa951c4c849461aa78cad5ef3046a26878494b0310d5193d7984795640cd50d889131e72b828a19f28eab4818af22a8ea2e56f3468f94148e9f2ad09b9763af311fa294586c4552eb033e26f94154625633d46f99282be2e45d1a67c749592b8992b8e9d70583884a3475be428b2b75c149b8eb26e9b4f89d468af14595bad023e4eb55c75e62568d2acaf1371d08f43503469571325623f45549f24ad1f86bae220fa8ec54cf0a14390912b508d6af25611707a29f5031723a48c4690e14d033b84845a1c359168189c343dc8784923455369f6ab4c3e5ee41e0a2230d4147c8f93590d1f305459f6262b48ead6122b48e9134951d7cad4568ab7ca230d22607d1ccaba3d6b45023ce635bce8a9d13a57d6b0d95c15d61ee274a522b0d45c4c27642277092728ac4e1ad36aadc4449921aad116d5578a91164dad51508b57c34a59e222e2ad55187b10d43a8cad21216a7928d36b781856a8d03136b71f256854ab62a7e84551a3e94f44e2e8b6aabde6206869158390d1455a9f48b6ac4c48ccf22f071179ebcc398fad52b69607d2564a455aab52b6770912341daa3f4d59d8869e420ed5409ae56af13a28cf35a90327491a3af108aa7c9528e7628d1367c355a12b212270d6aa6da6c9)))))
(br 137
(br 99
(k 8 13 0x15e2659f2b0cf3e857b2437a948aa4e3186f38af4d6474c92668ba944494a4259ed50fa3fcee0ea7d47af616a316e44592455321418a847abc919ace57a0d6af0892448367a8c1bcd6264b633e168f6ab4c3a90e08f8bc2d4a0c6c11821c62b1914a60c2d7a4c4ae89784cd452de31d13178cb43268ea7a325bc55e62643c5aabd0b76a8d54557a7d69a2c515154c91950cb733c6aa124c9167f04522e6a4aa2a22daa5f06ab4cc2849ad2221a17e6a84916711167f43884cd52d08535916b7141424ee359fd4aab16e7c9924b4a0c557a1ef1d0bda0cb54a33c43a83156a8576623261a751924c49ac55aa86a1c4e66286af5164c4cf1377bc744e54a889394bd1167cb4308d367c544b6467c923454c23e62243d2d1ab394559f0d4c8a1cd4649439ac3456e6b1512326b0d8ab56129b)
(k 9 14 0x23d1a52a5422e2a7fbe411f1d818b508f45c55f2ab115318d508f8abe48a93685c351611f1543552c90a94784795f11868af4c875c45561170d40daa0b588aad8222e81c448ba0707206d522e22a9b2bdab0d64b4c8b9527c8549f28bb24549f228d03439032a4f975ad51e11d4d5f2b5559aa28c8714669abc3e6861265f0a94c8ea8f1327788bac4d8a95184dd15a6c986b3c34c8b8e87f11e8b6a8245aa88b4c889093c503137156485781ad375738993156aa2e1a435157c88b3ac8a8af23d038ea1ad354adc84a1a43c86bac4d51e6a89ccae1af74d9273dd0326a4d51e868916ac2447a1a6ac5d4625c9b1e286bac788eb1e2a5968ff23e2a23c9b6a9033ae1a8b5b852cb4a1cd445936ff095a94d63ea3a29e7d8abc4519153e8458f649d9e22e2aa335b543dcf64d8319f5464f4324ea45535324c6a345a3c454fa519394551633c30c548aa6c1866aeb84a2f0d5783fe2a22f0d1168f9ace4b29157f82bd2b41455e24741f48b9bc551f071034352227278a06912728691e8b4d9234548bb3d4628c4d6ce6b22a8f2128bc355ed56994312eb70b7529dc6090d355354887f52c5c25e1a8f8d547c96a6b431ab0d3f8d322aa32169747c249c939868174fe54cda9147a2d56bd))
(br 77
(br 99
(k 8 11 0xa510d3ca64495096783ea8d7a1435e9f452c250e4948f909a1a1c954cc8c84892c46960be3ba641ee4b1f222929fe84a1c2972598a1295918c91fe872944593192a12bd212cf51c2c324d523a7fa22990cf8ec963e0bd2ac9924acf8ebde562624963e9519e47d7a3545763f254cbdc6783e8d23d99f4f21292c7d7aa391b4c7b97a495153e4c925e8aa4abd3e87eaa2434f32f3dd323dd2f25f431ee97d3e3a23a9194f8acbe1303)
(k 9 14 0x9512aab0f37ba7c8195247cf74fc443de3a23e799e66a4a91d8188fc461a8d23a1531d95911476069923e7b9158690720f3d23a919ac42646f781b5411d45bde06b708abe5d6818789f2eb1164f9e4a357854bac3e5d68f4359e03ac35161ab3513d9d99f0d4f9e49191641d52a325641d25356628f847e772533e1a9569b242a491a553223b035284caa43ae3a8abe5fe4949911d4265e4bcfa4f484cbe87036a8b733ca1a1c1e52f254578def99d90f20622e474f2131f4399e8d20618c8733e12d50a7a2e468192f1b485a2cf255d2f0eb88d0d0e286f9103989d67fc452a9986aec1e31d3fc6ac2646495531fe78c8dd62ede629e6f818a1baca192550d3775c8c75bcc24b3f54e0e4765649496c1e46d321248da62ae22e9e6f5dc0e7a3ad03091c35d6cf13522af125f0d9190721b2f81aed0e3fceb4242ee5a156eb9285dc64528ab75c945dc8e134324a3ad9e1332335491bfd763fd2543c789fe6ac8da7310ff5d90726a8aa4b5969c7c5d826646bb40cd3a790334c50e46af176579a6acbae4a1334334c3dc0c48e86eb84c352a41d0348c69c7c8e92323e2a6a869d4c6acfd03a79f441e16435d60de3fc8d0769a2c678cf698cf75a0642cd340d1e40daa1a657c8d0b40c4de468fbae1b2519e42d0347869d3c8ea2a9ac8dfe42c9ac8d1540c348aa916a83481beb2653086164c8d0386c254624626b232129ad0dfe5592b28e1aeb1371f48f8e867cde128fbcc0fb239b8f13550d21aeb9588eb55354963ed31238490d5754f8ec0deebd))
(br 131
(k 8 11 0x79a5447c5cf90f1759f254b240d6ff3c5d623cff3c546bd1e613b6aa2e062a44f4d6bd75adc356061525ec2d0351b3c11e6ac260632552354c94a8eb12b4c91eaf1d62932d4f5fe3fc8f57a548488f3c55e3c5d659484c74a9c55fea35eb4c758819158ba554a23e988519849996a9475c557a1154ae228eaa4f910651831c7d2a34ca38e9338aaf5fe294872bc4be3a84c0c57a129e92b14b170a521e2f1fa2a5412e46c24af4f4d64a8ff43af5aabb)
(br 143
(k 9 13 0x8baf447a7e164951d24b273fc4ba4f0963a8c4f92a5e8876383fe6ac11fe52af42f4d529612c75187cb047b8a314f30bdd4abd79aac354c9868a3146d55e90b6389caf4264f64d495558a3424d6c70bd518f62f46ab1cd67d7f80c292aae224953219e7b13530aadaac711e25cd623d561aa972ad2a2169dcd48eb545064f2551af522d304b88d51b557a264bd6388d2645ebc44aaac4755649c97c257a4cb1c4243ba8d7a4bca36392524b4b4252ad54881edaa951395ea8c4c8a34cd7b2f7f8a33fc3b9fe1dd46bd0789ff233ccfe494ab355061fa92aacd53ba549792a2de6691946c7528ff4244d5ff231f2f315228ece4344ca12951aa78af41fb2384b1eb2831aa4954a29492a1abd356127743aec2f4a99f8ee2a428d6af9478971095ea8e1a1e6bd03bad55242486c957aa30a37f90608d9a92b88ad492b251e9f698d316a2d5f2c11ee4750d848f728e4abd558ff2ac265fe5598c7c9112128d2661a952a48687125ea1a1de228cab41af45e884a3492af61a24a9aaf50d559dd76eb)
(k 9 15 0x1d6cf31c75abc439d62f5fe17aeb5790b17aeb67a8c4eda626a8ba4b091a71d0c755c9de60c9578af69c5c57c36162f492c35d759127798b7818ff276af698ab2bc2f64acf75cf4819d627d561fed33ad9222cab63bdc22d8e5b86a9e4955d8b702fa2de6c719e3f51d788cf6aaec0fef30fe9ec0cf231c85a1ebb33d2a7baad4a7f8f3049ad61acf17a275e697adc33cbd86aedd60f357b24cf2dc6a93252aec6a95633dd60e2bb7f8a51febd3acd3579ac3c57a354ab0d59aaed4a2edfe24a5e932bb12586b3dd6494d50ebabd9c5d8d57986963d0c5e88d24d76a1c355e951562bd923556e29ef333caf3fd8ef741cac2f44391712234af54ac713e4a8876394b49d7ac105ea7cc7938c72f612cf518b71275189f7bb3c358a5426164188e96ea545b1de614ac12dc42d4a41b1e0649c4c9275ea44af084b24889aab58689aa3ac14557aff69892a6679a2af9146475a70d40dd62544baf4930aba7d9e33c7d5e9092bd8ea310b638a521d0b67860a9460c2557030f740d9e2f55e11da5a167b63bcc818b57c9922067c9932510b869111471d81ad59eeba18a533cc72bc16ef7558c133c7badcc752c0c5b92f3dc3dc9d8e2067bb3c7badc53d16c752864a2cc70da548f932516f711663a555ef311d5b833e3af75e88aa555ed30934a9152a5922a4f35b82be6a3ce3a88ad47badc7b92ac96984f9f24a9932521a9a90d153378e90d888a934d92b567bae568f))))))
(br 93
(br 134
(k 9 18 0x276eb04c994d54895f2334c53e5e35441ac677030af358ee53c58bb4be15f171d657bb5064bca3132cd5384cb34ff25aeb15e244ef094a88d15e81a648187fc45a72f0bd48a8c5b9034cb3448d3634cbe1ff2b2132308b8caa33b418cd1a6544ca9b92ac6f2450612c4fe19ab13b84c9e422c634cb344c91676ac4be18c26475849da7f1322656a2bcff3adda5f117758b124612774a89917aa32468b932245317686117a9184a542467f136cf848849da8b9fdd634dfeb11aa425622127f4cb35060f24a9463fcaf31a344d9d62bceb78af43c8636692a9953d8c5b96250cd33552f28c5151a4c92f255ab09488fd25a3547d84c8c8ea220be8b2d50991b4dfe162970929dd630f12334d624993f40d6e5f17a3a9327f08d0be993c9471d0b13b85b9d4634bc244b425cc709919a6ff132929da84b3d36354454d5319a6790cf2f4991f26ac264669cbca2a2e849a649a555e12b495db470f22f5471d04ad2cea286954cc442c506818ed3fd473b07f519271775911212f9091c65433db5422e2240daa7cadc4d92e425173b87fc8d0345ac418e860ff5ba2c959191d354a8c44b781a659a711163b8bd1dd461254d9fc770834d8ee4597d6228d2507fa6516836683a9264c9fccf022e628895d363b4beff12545cfe2f9172f4eeeb132cd12641abd2b0b07f2be2e564a313f4ca4a8b9da838590b109496b27f92576cec3b54649c5c4963e8b8833b5174967f11759173fc7c92258c24489623fcbe4254e4f15e2bdfa49517968ed878bd262a19dc9551612839192f4a466a132324a91a5297bb47595166c460687)
(br 106
(k 8 12 0x1253fc2665a92bc4ed26215f2d444ed4a8933fd15267110ff3acb2ed4388b22276a5656a913623f49759310d358d25fe4c41ac87488d32469b21d63498494529f1515e34d234cdfe8b28aa715e759197fcfc2ea467fcade2bd10e34d31458cd21cc60a584bcc84b4cee21caf50c8495f2314a758a543bcc475225295ed335876c253d14a1fdd6b141c5c8aa3226c4dcbe3a4542567b11267191199f86ba8c95d624a7f29292ac40e27710e6ba4cbe120b5425254d9646d115465624892978d244a5e288a559b03)
(k 9 17 0x12b3e43e5e628d371d22e4f491d54aac95f3090958b9232ddf2cd1da33446abc4399a1ad5e958b857bf5524c42474584bb57a3f4ed1371d0b24957a15576a1d2b0916ecd818fd0ed518714dc7424eaa58c919c5364949327a4cd43aabb50f0916ecd7c994212872bca99f8ed958a548c438a53f8956786b57bb62e212425da8710e7697c529fa4c5da1373d8e92524ab1252a0cf6127f1da8ea1221d9acf818fd4b440d372511a14efd23e24e7eaf99f2516218d9eed4dcc49196a2ab237e94927f555664b090e21fc4db3d471d16e2dce22de5a195facd7cc6c4a5fa4f48ea8288c54a4a3250bb4255db2b54828e1653cc4ed42469c6429d339892976cac9994628c4cb4c4187d31917338a9234761214699c551948ddb495e855636ed2371d1312675545898a5499a47554c9315acb4998898d84a8a152cf47693211a7112a38a6c4397c834596f53d5646fd7cbfc8891a589252629b126af222cd4c9154954a262a53fc31badda11a4450f1511a262954ccaca588abae56ed548564ed98a542a62a929312a5daeb24a4956225a929fca352b3433646799524aabe2e23499087978994abb476a942951112aed92bac264872de5212b450954ccf622cd818ed49492a947ea4a10e7f7683f936ed11644932fd52cc47693346c9ec8dfaff2aa948999884d96e8b2665a2667acd7c8579d65b8d34cca37fd5421e3e8c9593891947d061ff33a4a5691d143fc4dcc5163fc43cc532952921e6794588f8d32de4685d24c24ca945791934c8352c5c1ad5e267497f85192a9b1fe8729662fd15e5565227eff8c842eaab2954aabf458e474598bb413e9e0f3337694e3cd33458f30af38b4c41c2e7e1a65d3b6562bd318bc557af1)))
(br 105
(k 9 15 0x4a4fd13675bc4468eb5894a3ad6a354fd1d71522a929d6f14ac5c4b4b711789c45aa2d52b8e8ff3ac6aa6c89adc579d612b2b4db262aa90a0c6c8f8a9fa4bc6a916a58e91b23c1ad621ae5ed5848c9111294c935916a707d31884d1cf61f4a745ade2623a6ac241b4d689c44475253c898c95625493112998c552ac94dc0c14b4d916359468d03bbad46938e88d33cff13d52d1aeb888eb1034d9e5aa1d475c44425fe75b55295b824516ff3ac4db3d6214f4b25c5aa12ff2bc3c875518a5c25625483ac252a9b64c340be17e5685bc54a8481ecfa85bc626266848fd43696424f110960d2d92859ac6090b988c13c5093ea2dfe4c4ff4248ba2af122f0d758eb14a8483c6b641a2dfe759e4504a9bc54a2e28ed2cf17f9413c5d66b08b4ad0398a1211e8b40de3135b846c8f7e88b54d1778a949491e8da1b0906f529153ea2f130fd45666324a4c6e121fa8accc476970945bfc7f88fc6cff8483fa2b17788ff86bad46354425ab0d075a0c4c9adaa47d043586b1f68227a6b4c8a5945379ae2ef15790d42425491aa6819ae9e1c494b2491bf41c4de919930d9284a4d54ad8c44ee294cdcc984cc48d9aa14a6b15e6e0a344e366164d041321166f389926ba783ac8ca522a98a26c9a0bc492925356124951310d3f99f092590d44c2072f86c24de103929036a87f28a6f86c26461e28ad3c91aa686a6f097fac536bd)
(k 9 14 0x22a78a2eeb12578a1aa31134d9e6f9115798ed1ab1d455d64daa4454fd4a88b46c4aa3e2e46cf37cb046a99244d327c89f254889930d1faf9519113e48890b4a885a2e2e7cbc5e6cd08ca166b5191328c954d8f311b8ca16a34790d137096a876c4c50d193f63685a8c6abcc84884d0e3650daaeba08a58fd3287ed2519232a77f86346c76c2d1ea360896a2a4551976c4ca19178c96d3f517232ed8d896a1a8b3b435c5e16a322a44d434648b9fc89c2e5af30a1a174145e5a3b61aeb78af48d8cd878970d6af5e8cd2a422d622bc8b66c343c55ebd8582228b66aa49289b0fe8b66be484a6e2268b11345cb5e2bd79846e1246c9d2361fe12d589a4c5884be12d5488a73554a0ed4251e7d10f1fcfa1229d47b56268b0a73c9629b08f2d5092aa86b55332261e288ad51e26e8f3c4651099db55067f05d94a9d16cd8183cc948d893117316ac547f8636ac44768938a92b22c3b4c7136a89993345c459aa91254e9257884ec444464af16692b4cc9dc945887f426269326c0ca7f4cd1e8b6ac0c117033c849a068b5885a9aa496224d838c7492c45170366c34a089b988ff355413587fcc422ccb25769492447f9ab31849038689888ba49ac45cb50d78af5d6b70f946c24af989abd36115959f2af7987f1ec4ac488ce6b8e887848d52747c95150ca976c6e26938190b213374a51b23684844c9b98c6ddb530952f412d4a8f17a6b8585e9ac5e92a54bb63717066ac457936ed8dc3499a124ce264b51d2124dc949296b39125849258984c5da634da143b536a90ca3790929d925ab3636f90870fd43a3c4aa7484c36762544a8763d866b24d73b1256683b84a1c92a12254bd2a5db138dc0d46cf))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H3_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [] [89, 107, 95] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3) h3 h15
