import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H3.R1.H2`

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

def rootR115 : Nat := 0x2000000000000000000000000081800000000000000000000000000
def rootB115 : Nat := 0x7e000020000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 108 ∨ x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 < x.val ∧ x.val < 115) ∨ x.val ∈ ([89] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 134
(br 81
(br 117
(br 136
(k 8 14 0x47c56d6b27069ad4d193d4c5aa362d469a275515f968992d6a2698d109f69ad4e35b93844d5b550631deb6b58fce4539a69682559f578da468fcf41e56a5f8d1102b59a83aae4cd3f82556a992c53614ecd2d56e2b71b16a9ac7ec64e52d0992559a4d91b5115b8da26b710533e373525a2dcbf2d6262b64a2a266ad52a20a9f5cc9c8a0f32746c81d7c3bc7c9aa4e1d4ad23eb55ca7caf0cd415624e48dcd5275ab3ce224acd2564347042aa453ac45551f3aae5da29d2524a24ceab95684699e5589923552bb2c690ae52a2e42dcca8ca145c94f3513596a5416e71b4a5b2524a4194e388714c96256d73056688d29cb90c63bd6c54a6a47da7630b72795e678631ec6b4f867a2c4a9327726e5206bad93d1a0f6cf539c4278ca6986520e4f34ce226cd39293534e0234d5f53a1d6b3f)
(k 9 16 0x6796e7d17658972ed053aedf2455da14ebb2e66aad1f23e50a23e8bbe62a226d145c9fbee6a11713162fb45e0acd129469628284f9a4b115a448e21cc6b1551d68a366a49d6e27f031295799f130a49c4b929d139a9a71719e1ee7e69c9c2a9a71f40854902a72e44f91e679c52747ddab519a4a8bf4e8ed5690347c5a88167c8d361054093f2fd22cd045157375fa545fa7433cca28ab427cd226cea4dc871a27140ad66a105679a28116a8289d76ae4204992b59ebb12a4e8ad2549d5593e1549d408813b532bf939050ea49e0ab56985a93a4c9f49f9dc9b1724dd6a49d2344d3abf5bc944e55542a2a23c9b3456a3ed3bb28cd17e57a1212acf2a4346b2669c5e2b515e224d1789095fa345c9a226cd15a8f166ac66a17e2fd9a5684fd5c38a274719f375abc63a0329120d2959ebc59eb52dc5895e1d5352c49dc7de2b97693f1e21cd22bf19eb12a293845a9c9fb4e722dc93a6acf78ad49c9352dcb1a485b89d2d66a9f78ae45883b9133526d6a15440a6d7e27c4ed3f4dcd6bf5bb360b1b1025a959689158b85fc0c22ab168a4acd172469329508d34d025bad6523444ec94408815b852d3ba8a044ca76b738ad63a2e41c5324fd3b4eadc2c59a5cbec1fd765cc5c4091d4a53b494715bad60a4f44fd765a9052d5733923a4fe2f3116e23a8caec8aafd1f46cec2657e1c56a5c81725a93e7e715bca5db07))
(br 141
(br 103
(k 9 15 0xb52b612710a77e96a568fd2bcc4d11865656af10bf4e8f1668712b361066d26c2ef2b21c59af15aa044c8ef17ef126ad14e8d1569471a35715129e46234689c66af10759aa46ef5ac742fc4ab0d3a49c334e268cd4ac838b366a24af193a056b051162659a17e9930ccd4a8a73455a49d3515293a6af1071a8c145389e9a6aeef5ac44464a924a53c8c5a9a229e475916b1116a5395b3581832ad4a719a9b0a95aa227d7884db348894946527409f60a3345ad6492c5c2d525acc8c4c5394f56b110652094e4e95a10a5aa3c38a1d9b3577ac49da324945aa4a959384488d56ad48c91256a9e6a33454936950ca3892a3351222432a564e116a725552b5788a74249d334ad7eb244a83aa6c7d255521a24a9169d0a74695122d0a4d4ea4aaa5862244aab4a9648a72a2710e29f07153a2ca8820bc66a95083db4e21a52a4d53d53aa4485319f8ad9c869264811528b9ebbd6aed)
(br 131
(k 7 11 0x16e9f4ec288ad8a871494ca2a4b734d0a46d643aa4a2a62e2d47ec96764ab24266729289f4c6462ecb92349eaa62e47caf23c4aa3676ed1329d8ea186712e50a264b927298a76715a9174eca89a29992c7430c8dac8d32e8254715a88d5fd451934d0217339768908e268c75590719fced6f05)
(k 9 17 0x6b5ccfb1f67f027beced438b74ccbc5b96a274b55c835bc4fb56a7c3f8d64448d324997dafc5c853ac59a2656eef09556856c9d6a2af355c89f5797e1d4999794b7791113e5fcd45fa644c992789da222649daad4f97e1dab977d5c2e4ad2549e5f9df2f9885797eab17e57a345a95a689df1d10e3ed571113a5696a0ee68a7495232752d572ed14e5f888a1c988e275568bf4ab24778fd3be2276992990ac9dc9b5a85b9f4a715e71669195c8955f8b923ab50e29968c167e7b0abad5de2b42557e40cf13bd6a8d9a85f96a4cd4c77d5e222b4b513e5fa55921d49521422cfe4789977ad5da274cd2d457a343a93277c742e55a45c994a8fb2a6b091facbbd6b1116a7e9177db245c8ef468852a4fb53bb44a8cd388b716e619c481a88fb3b48eb0e4216a66d45216892788c167e133093449f13635afc4f91757bc44a94e2aa755cbb4a4a6e5667e2a299a3bec6696eef918cd1de335e2b50f1a88bb3c4ea8d1563a87d4c9358b8cd26278ad5df1d1722ed5a22eb930d2a2a5350631dca98e9723ea2ef11163a96eef5ac443366a7e8752651778b24988b53267a458549e3353a8f15bbb4444f13441e33534cef1f222409fc469028f5a8f1335721dc8b27c78a3ad15bc16b68919a4e47119b61344f15a8bf08b5fab45fac215e6278ad51a27a4d95b5909b5a9a266cd44d5177790d624c4b722e9f9debb07898c8ba3a7ec3345da4ed1715938ad49519a4aa444651e4d95ab11592b917a4cc45689aad50e4d5494c4ea2b2b59d85655b498bbc59315)))
(br 129
(k 9 17 0x192ad0ad2d65226aad64a2d090ad648ad2d66a2d443ab4d194cfc2d65219b099a8fb0bfa88b59fa6e2216e3fcec779acfb1de274b53fa6e4b232961e5099389f3fcc99d82b696346772909aab676c98a8ef3a477c464613ac31054a4e298a021c4fb889a2b51258e8752d65210efb8891116ed182ae45688d2056a4caec2756e1dc88a6d6a213294c51156b267e7b19a4e96a2fcc346845c5445cd4fd648b58e8e98287522c2d4753cc8c5c96a325164d9052657648df73f88a243255a4d5290755d9f7115a84aae420b3f88aecf20b1568b15acd6129703a9254cd2e3a212bb0e25c92afb9489f2fe464651516f2516a68c74275a2478b71a27d9fe7e2dd7f2909f24abf35925252fb3fb26770724a2d62227eb59a892a33354584aa645a9e50915a5a89916a812c64a1deb50e29588cfd76494d10bf24a38b450740ad448d6a42c74205395acd492854a9d5a1133941d6ac92a22767226a9d92ac676cf)
(br 125
(k 9 15 0x25cf996cbc0cd3255f158b891cb62211764c55fa1298487faeca996c8d3b83d8c7c8c91524f9df2d0ad64a2c6691764abe2a3bd151def992884cc4971de84be65e4548d0bf8a92f2922ac97e8b1325252432f093969fb1783d2c82a6a4ee4230c22caf9a9dab51627cb345a95ac98a8619c50120a9ab442e4714b9f2b10b594c2476a0a2c4c914ea93beca16a9794c865e1365689b5fbe464a6a7789ac26467b9285cab49aa549aad43f9268ca6acd0bb29e47218887fc8458986094a557e571fd929b2223b62a4464210e21cc93fad652a92527695f82c641fe635d89561929848619615fca4b110998b262a8d8389d2fcb917261cd45c99b1122e8087533622c97ecfc1d457bb5052649f92a3bb25121e50919a5aa652e17e57c15f22d4bf2e47117e9518c5a8c95f9dcef3d8ed13e57c14648c948cd43366a82a5c3367e324ee3253e779ec4e99a15ecd82be6724542fcea66cd438a0244848abe2ac97e8768bf2b5927b17e2ec98962c956be64b27)
(k 9 14 0x1ad6a4a4fd0ae18729414d72f7f8c3324890c994a5e7b25282cfd158f8ed3240d6ed5a86b5884a9ad9315192f98b92f25ec93e43ac74929a25c8b75ac142559317838c907e9fd93153e44e53e2d4b732474c1464bf67e24a2b5fac98ac7c325162ddda273155abfe76d319e3e5362644c9524a5da4a4994aba49a96e4fd3725a585a972750b141c58c962e2043bdd2929dc61a54ea6b0b52b4958a8537885c9ec5374cec2b496a12789deb922a1dc9f84ad4f609e7795e7515e77ca4d75b12a4e89d109494eead24a956484b63e9f9fe7716243bbd6a9b69853b348b87176a4a53ab445d25424438fa42bb4425d2b5589dc21cfa5c899495173c432c259a1730749492cd444603272a284a7eb75aa04172751553f76896d6c3a9624ca6d6aa9117408ea3b4789da93a6a8167884c1c93c451a2b23c438cb59a84d442fe2274c9d32955dc8c1f268ac6762fcd13d8d1468919f22d62a8112345676558cd20ab53db456e25aab5492d0b57fa13313e42ddf2768594259315458769ec458f9264f6cd7783e4bdc565e8b2ac414f19792f8486490f2f8a8948f922e0b2f9cd6c7c8589fe5a90856b24b58aceda62c461a34930cd2d4ee20a88ad5122353968de456939689c42ddf230cb744a743e67a3b9de4249d3beb67b0cf829057c91520acf15a4ebe64a0afada249726af91decf88aae4e25c2c4c923aff3bd6b31064a2dfe77c54619a2f926a3bd2e4b4ff3be463b4ef8aba47791f2bcbf3bcf63b42b562ef8a83ba749513ad124ead16ebf7cc969713)))))
(br 105
(br 91
(k 9 15 0x53b24789254884f62685045a247d979d315549254548d088baebe29e768558bb41d2d13a82151a71126469073ab443a52f3abc63a10aa715f4293f3ab45258884bd1692cc453a4b1114e45bc59246d3b1223c4f244d0b3113d0f198c4d0a891253c90b89bac2268b989e23a52f68c55da2441f4da3f86342a4c57d3b42a7d62ad1523b8ed5589ccbc76cec76aad0a2c441e3a8b25e58a3a94b0c979d275bb4ea20f0307778c7491a0ec90f175bb494956f925291877839f2b192a7490921979a28484e9ac97922ed0d6d1aa827e7b09262ed13ed14288b0f2d108b3451eab11676aa43ca7e2a028a1662ad27c95a5e3acad1f2ab89a4441d729d92af44f93a13abd216ed4451243ced53888bfd2f15b42ceb216ab47916418984051eab20275a9c80a74d6444d1028a033145485bad1eab09e1dce61ee069d09fc75111172981a9c4f6229f3c829d0768a342367f113b5d22743ea7d62b514e688911274e4faeb07d345263e4eb53a356242cbb12244aac7c9d63453944a7d7a23c1b441aca243e9274ad0b75a7c1ac8b689214490f46c40cadd6a75a8b5104ac88b2d4c38e9c4ada167698645a44489f227f1b1232b75a9ca8a029083b9ec3ba2d2289074a7291228ea27f591073890792d2457d3f394f4a224c75a7c839f277588711039eba4498d653ce5027d07d3bae53b05)
(br 86
(k 9 15 0x3443c65e74c7462a5e74c44789d24abb4888e97698a9f1a244c78ba63a3a45392e25d8a5ac4e222447f9de9723646de2950e246e623ae22b576aac3c5114290922254a9cd19a92a4a483d44474ed8da5e83cc48e9fe75a0ed120635a5e40cab2be2615681cfd0774c456a1da83a22790f64b9520de279c5172f0e225f4941e6278a557610348d1b2fb448b1078e9e453976459a32f14e1c4914bd114589ca5da31362a342069b12b3f3d912212954b889a244f9e427c7b3f9269507b4d8954f8c52552e7112e4bd1618a9727cf2519888b1178dcf44bc4e2227c256468e98c979d425e978f925254ff3b09522a8d538954f9271778b2489a5e2551522efdac8eda8841e2a6289f929e41c5362e52f2f0ed479164bc4c5586f428fd4b8978589735830d25073f88b0be839857695988c50c53c8ff3b4d72f1d64b92555c4c494fd0f2edaca2e7584baae5a9548827e4a9e9e52f12f1368af492a2e6894e09b27c93819b6621da8ba544892aa72369f12528a6e4609f2769b8d9fc4a87f4d926bb8a89f7593b08d8a85342a6a1d4ab42dd288dac9a9d234623572529d86f5e8eb2f4b884a2e9522e9325e948b968a5c24697a5295848949dcbd92a6e0eb1)
(br 116
(k 8 15 0x105768959372f0db1b0879fc1d2ab113b22a829f43e9da21e4615f278a9094b89fb0d0983a5562bb15e53858a558612aab3d8a791894a56950ee4e92b4ac152e15e4ec144b60a9583ae44688d838246b91365595e3d91e89809a28d9a88f1bc2992b388f6404d19acfd0782877c6d2714e4d93d4fc8d070694d9561a43a9f53e23626e075946cfe2244481d641f438a6c951368dac89b0da959ac5446c534f829bbd372312a246889c537075884f889298f7210a79fc44426462549b8aac5dab5)
(br 71
(k 8 13 0x2369d12a22a8d2744e92f769d55ec91a220ad157888a36c311b88b4449c9556414c912b7c992fd20711036cd51a889924ecc98a9d71b53b141d6a734453986fd469079480ead14ec1e3a11b53986c5888a725ceb13b0782ae4689153ad023ae3a10e9dcc59225f610e35113b3899228cc5da344812a213e87ce502eb8289a9d4c992840c7440c14c9839132b31b135415572709f648559366b25f532373d46cc5071058da4eeb88ad4488f24293e4d91349df249c4dcc5013462a424ed1da68c14494b5779db310a5ab2813466a9da5f158d8298df2512f8dc248da5ec37e84e60b1b2969ecac9c86ba5cbe0ebd)
(k 9 14 0x3e4b912f8892f7cb1425d8a57b244f89b27d0e564893e52a97af420a935c8459364550ebd1864b9262ec8b43b147c98624c9b64a55522ec3a91a3f81d7294aaf50537891ca4c94149fc450e9b5a812c874aaec4153a0bebb4aa4c2d67e424c31feb53b89d1e4de2b291af5090ffa9a4688ad4fe9b1232972f1365db0d2a975885aa544896ac904ac5c83859175da349c92212d2a4182589cd4cdf254daf4424d19492f254ea296c52a2958b837b14d182a4d5f0705ea0ac35c89d1a2c509192a122449d68af55e274256528292f48d7a1dc9564a6d6a254559f2c53241868d9aae446c2564b3bac88faac4d6368fa169fa5a5ebd7e8b90ab619a2c523e9f87715b9fa7a7d4f84690f3f1dc8f93f3ca7d034dad6227b09c8bb3ae7eed588eb5c92f1571321d8a13614f2b26c7b4fc0c20a9f9c83da7e7eeb5a853892a2eab276a77cb14256a746a22b907b9a9311f32545c4d92b35a589dc3d1f45eb297af5fa2b6a910e54aec234829de875a895262408e277a1d7a9b0d15a8eb1b52b20ad15c835c5c8762840a224fdda874158627a779e31712a8741562a70c33b6b621d4e1599f9d6778f8ada1ca9ab67787877162a711d76aa51777aac474ed9e90e2a298bb52a2aeeb12a3e9049e9b5620e2889b488bae0a1c4425d69512a544a8cf5da8291fac9051d5e9172d488a9c9562a7e3609521d86a922282ae4415114dad421d764b86b2549293138a1d36bd0565173f90e955d89fa5e8745d054984acad090eb988acaf672d14bac60e85)))))
(br 97
(br 141
(k 9 14 0x18c9929c4fd4e910cf3da7410a9d1d2a943956274912969f84450f3f81a154e2dc4fe1e5f99e854d96c0c55aa649d23e4dc5e8e99ad4d9ea94389927424e995a8fb4eb3d1e28ebf47c1dd1a0855f92b477db3d5643c628b13252a23d7b1510f4bd0a194894ad2b311fa3f53a264195f68509932a5552cf539cc1c48d0b92555b42aa44a9fa5490562a650e254cf12a7b21c22e3f68e9fb3d2a775582150ea920a43b145450f44af4448ca95538b71624ab3c679dc54e1e2f5119f86120a6d4c90f26a88a0b3f42a1c0dab15b9d26f4daec4162e5f9d2096cf478b12546292a870d12567f050a2bd18a5e836994894ac5d4e0955d93d1318bafd0e85122468b13b52ae92dd5217e1f678cf48953a14344bd2c59e8f2dc958874167e7b4e86292b3148ccf12a18d6a4c488b3d23588632254efb0959e93133e561cc2056a6344aec2556a5f9ed3241426552bf17a194752d5d2828829b4cf589c4274a92f67e58a9c3699e428f6192574ca55367f05f9f8992f57e11554cbc1c5524e8b510e4caa4bf3fad90f09e2a4bf3f2b8991363c532b51122de2aa93f85f43c4bd3f5b8e29b2420be854392a2250738aa426e1e3f882b14be995d89aad49a92a2544aba4e22fd372544aa6c1f49527d6d0a4451d4caa59e8b)
(k 9 14 0x9d7daa4c50bd3fd059691648d2f84ba42552f95bf41d65e5445497c589c45a952950fd2f929a8ae60e4442f536e9918c50f690c44fd127077d92f16a13d3a54adc4e9475a84297c4ca547154c1d173f0f99582751f253f5f61524c94c7b0e98486792d7ccacfb5892b3f53a8f0f69187ca7656b73f889a571112afd07f3d8a5cb5098995195ba52f2724a83845c9445cbe2618af94143c5054ccbc679e3250a8ac4a9499395444a9735924d2e152cf45c1c11b2911e83be52afd95c3c136a93165e1ee2225c5ea9c992a484a7e9b16a7b74862cb44dc24a7c3e0e4a462a656e1054cc444abf4829fe25e4e2e4789c67ee922211196a55fa132b5749ec12f631330f458e918a999fcbc3887ea54b99e8b1256a256551878c526c1c51617a949c4eea99fc1c5a836a6d621c55217d251c53253ade5633c968999fc4467bf47e92713f4392f2d12e27c25332f04bbfc4db3ec621c21d5262a6421d524d962908b5849c67f077daec275fa0629faa79f9ad324545d8d73f748a718a4dad418a4acfd4e22c4c9364d52b3f5ac4425695539354a4cf4ebf417b3f5385d8fe9726d6ae93d895a9cb512b539635124e4566e4d5d3091d288a2c95a4e7ea751e0bf4d932c50e94dc244ca2a8b1324d8b57489926d622644acdaa71769b82cfc9496214e26e4a6d82a469d5b85d937230b99e85897e67d9d5fa889d5468f2b23a12697152444b71c56a8b0c52d4e2bb94cfe0f03))
(br 129
(br 93
(k 9 15 0x1094aac44a99a0975aac444af5d224c8d07f4daf4235094a888a6d6ab1839c4468a75e90e255622f4b141845af448d7a58ba43e96a538cf45c46ae3bcbd17a222cf2f5f6a913f5ea9c10ecf4aac6362a467c4454af488a8e20e76b183a1412a43a0b110cd7e9d2bd539ec4990e12b1108b5453f8890954e52933a8146368ea5210e8b88cf4445724aafd1a545294f4e95e84fe228384ad4636fb2a24ede23cc948da0f0958ab44fcfa2c458a4d5a548cd4149fc949fc24277317783b9c67eb54d93b44446ca412b26e6271669d22249b90af49fc154eb724e21e7e06558c9d064947e925a8cc45fbac5f9114a88756b3c4754f496a33f06b20ce2438514d92518b3f21831a6c88952832a8ad26295246e92622fc9b75c94f23fab8fd2247ecac44512b50e932ab4f63fc4acfe4dbac334e290cc44244459a58c94e33f5b862ca47eaaa8323a9496b492b2919214c62227efb4265295256475299fa77258384ee0e5249598afcef0fa1f5594a889222954590ecf0a73a46296b5926cb13891143cfe3699)
(br 69
(k 9 16 0x66a7cc92646487b9487b23cc682a9c12a62a64fe46e164fcfd2770712b1b67afc4f8ea4f5134693223683a34838f18ea64aba268da7e9bc457e2329acc426a5121d4e7b06322287538cd4f88c88d9aa17315fc6d92ad098c6d078e91b3a60a4d43ab15471313ac2e222b5151a27b20a6897f1b223074689f26229cf63bc9f8dab59211183a6c83afc27f1b8ea22ef07b3ae4a4c636839073be22c51d646c5fc46630b4c87512b9aa04992169aa8e2267f1107526a81479571f4bf29c51e228eaa50a4cc6c4751154c1d9eb50ad4f94e0e2a721268ab62a6783e91256a7c7492b7ea9cf64ad0b10b928a728efb42dfb310c542e4a2b3314050b494a726ea3bedfb1525619b3b7eb3d1e23c9f2fc0519aa9d1e3153e5fc540d6714f97e2247b53cfc2fd3223ce24a90551c4c4ca448e3350e268c754ecf8d89f20498a4a7f33c988c5acc749dab32919a9092b4783af45a853b1502468a3a7b2b1315a9033b31892cfc20e9d2591b3b3a8d11c53f2244ae4aeb257074c91d49485a4a132895a84497f3b2658b310b52b48d9dc55922b4b54945698a57d6a6326e3367e75038b34da1df1b42e628393f75a662229c9d05fab49d928bf6296a6d27e0933aa7685ab64a1d48d12238ab49962937324899c50b5acc4496561c6770715214e81136755a885925a59a2389d55a5750946c5413a4cc959a4958aeb9489f2268f112418992751e4d95c1f480a24715a9a24a537848651f46693b1d0e25693b29929fc87a7e1065acc51d4489eaaa4f6b33b2d246ca62a2a72575a9c46ea6a8a961374b55e2a75c2d7a29c4c9fc891264ac8d4454e710da44a6e3893d53a4a9d14e122a762a224dc26ce21dd3b3f92bae0ab7)
(br 77
(k 9 14 0x1255e827cf2b588a144448d2c56a1072325d7ae91119887f16a0a27f5eba43f97f1191885ad45fc45d69917a648b1264da758954bab49f9fa3362219aa74942552ec95682166f32533251a2e90f21fe7f115a89f8e64e9094fcff25252ac90e66bf453d0f91a7ee95e9ec4955a2657e1d6cd588e90992c6b29ac943cc456a24b314557a8f0fe4c6aea387323c589925e9fc335622b5921cc92a3c7f5ec56de3249da6aaa899ac931abaf5de08d2f50a4ccdd7e2f46297e424fb344a75ea14ad1052658a5f882b456216a7b26592144acb443a4eb095e9fe7f1b19224a4ab255a25456b242b4718a89fa767f92b356225c48d394ed3f929fd7a28f2924238c744c87f92858ca52a084ac6528e9fce2c92629ea7e4fe4b115ac1c4287b18cf2065488773ca64a70f63bad4863a49fc449fc945a8b564881244b594885244cd5ec547fa1e4248dac62a1d4b54a466c445aac66229cd12d67e6d05fa0b3f92bacb619a5ea9c2625566a6498b44588eb4c877b34c553931689494f53713e77d1d6a79131b78b5335de4dd7f1b20a3788ec1c5ec8d6a2f54e9d054e53259bc24e6b7)
(k 8 13 0xcf5891141d7241d7a9f09fb349fb16220f73f17a44a333b7ea9c9a82b66a0511e5a29962a9c415725e84ec9d0b2657e56a7e4a1064b94e47b3c28e9fbed3e33c234f74708d3dcfd4eb909e9e53e9fad4a8a7ebf88888ae4bd094a653b41afe0e12b92a7498a729ba5699256a713e4a495a7f05112bd5389fc953a7b5bbac2fe569f8b12b62a2e59e26467ab5d614eb912b53b14bf16315125629115cbac24a1e6232b5cb3d1e2644ccfc8ea223ee0a18b294154e1a27eb3d3ab923a12ecf888979498a27592ad3d85fcfc1929556925588fb345732b8389d0eb8889d94875a760b3f13f27f2b3ae524fe0aa72624967e8584e8f32b75a6417e2c4ff2b3c84a5059b8e32b20a5b9fb444749fca69675c256e93))))
(br 117
(br 131
(k 8 12 0x9990afc62952bd24a908cd38adc496728d85b97b259f8bfa3a6c2656a588b510538ae53e27a855f8ed44487ca56e7304ca730ba3a7e2ec57ce42ed1b519d84cafc3b552bb20a3b5054fae49c8bb1c4859f90520a25abb4aa6485a38fb17717344ed9dac44f89fca476a0b474d894a427126290a15524ec90a5b4785af6c68310f12a2555a45c4abb5533f15a45d2b4aabd763b4b113f88a2e94a548c9398596f055c93d51c2657654cfc3469690c742656e1c4fb2a72557c158a93)
(br 136
(k 8 13 0x4a95a24e7b5a88f66c4c3351e16a8f9385ac1637531130f624d1356b366a22d1b42827caf4690ab909f5c91758932cd82853a563192b14e734795f5315645a3e6795f135ace423c7b2debe91849aa68f8ba3e47c438b582d5e373d0f24589f13e5fa2c9b0b53ed9a45aae361cc5a99e48d135797f5717e2fd6a5319a5a97f1b4c831d5c5f88b8994c44d5645c6d5a0995fb345fa26ad0ad4b92a15f13559261f63b5e295335054f8ab29cbf2bd1ab909f24ebf9184bb3caf89ad4f62fc2fe4e632169324a5ac8c22d7e57c4d6f472365b82162f63418589722c4b9668b126a92b355a531ec3364a2c5dab74989b136ad0bf2eccda8a4e991722356a49d327b2de473f)
(k 9 15 0x4298af94d458bb445d0e21e93878b162ef96688545447cd562931269aa5a15646932c52f5163e51d4d55f1319a428996296a7687cb3453932c50c54c845cad4f053b526264b516b2d21e8b18a5aabe26b717a5f95317a66c8d362d4bb226bf938145234f89b57af44dad4418f629afe162ec3baac91936959a2a704293a45aae2691afd8a17ef93b427c6317a7699e874d93518a9918aa8af4f7230995794726516116c542c425224e9173555c4c4a99a43ccf18aaf89a4d5a45c5693b274ac8ba1e9384153eb920a4cad4e61da82ae429caf82b15275310b0cf40cd56a4ac78ab57210b4c9564ec9d7e1f2ad2fd8b134784fd4782cac3b45fbe64e3b617531f24c97a6689f2645ea749b5fc8c4b48b2be722449d2ac958ee93a587d2b4b9116bfa3c4d6f251365e8b50b543a34bd16a569725ecf4b10cf7db366a2e4bd0f14acf44dac521768b919e66ac449c4db34e2b50cf559368509b5e98a998289e93d5abb45c96b05053ad6729a8b525692b10ed14e5a97a29d73059c8ed4167a13ebd12a5c9f6cf24abf9aa142c53d76adc5e858ce5da13e53af453b160a993982a59ea72aea3a7c6894e992dc5384cbc55e15a2fd6b1d264bd3b4a3bed3e7b084d26aea3a6e132a933458932f19fa6e4622c2fd325596f1d0bf15ebd4594756d5355cd4a4a8e2bca3add1629ccf55c16271b)))
(br 93
(br 145
(k 9 15 0x1da9516a8d03bad536bd0b54b88dbed093b45ec945e8eeb54d91b2bd094aac42d6225e9ec2a4b1938a8c3c4dc260e23433d2ab113653af45393629c9b54bb63685152136b525a2d63684a556225a7d4248496a972a4494ed23683ad4e29b13621632a75eba43a854a6c43a55da12b1b1f676a13070ed444f94399f2f4686311b3ba1c4260e971da1dce233e4a9b1173ee5a45ca8beced8d90784a55621224266225c426929b58cbc42cc596a1307095245da27e9b25e9fa1df71b5eab492a22564acaf453e7f11131475e325ab843a6c7115a6698c5aa045f9098b931136cd96a560e1f6bd0bf4b6a68b9095667e958d88d9d2bd15531ab45ead4978fe23688cfcf641a564e3a45ac1d2722251d4b8397b2d46e16484bf2a29fa5ae914e4b5214d8952d50f2f21e9087da54b596c1c254fe4394e27e634dc6d524b490a5b1111d90a7e2f65b2f0a92f65b072b31b62a641cc8349509488bd19a569625ec94569014957b091620de3b9c57ab54d8f91024fd1b4251246af54e494cd31441a4a404511e58a5aa04a91014294f629012029b5a90192af532b7)
(k 9 15 0x13166bf4e90a92551a45d6222d174cc1ca391712a4cc9dfa51e0efb0ab29c953d8952346692abd7e9d20c5256222a65ef94c8951362bd2ab10c53887ecf52a9983cac889da5e96229c5aa548d3b429c95428ef3eced38af44aac62a1364152ab18381c516a90b138a6c5a93526dda7da559e1daaf0ed445de3b4ef97cc44aa2e4f52f77b3d331b11a44436c6d0a25f1b0b12f5370b5b87112f3be369512a0a2b75ea253206f5e956fd24a7d8a93ee5e9912d38addf23f44ccbc96895335fa74c2c254a92c45492abd42858a6c957483ece24a9debd0e24abb5331b678f90fdb1878962ad2647cabe1f2f1f2b71fa0974ccb44cc241c488a1d5a29c97152874ccfe5efb09b2664222c2648d2ba6ce22c5114150e3f41fdf7110feb112aed12a4c8994dbbe620875655a8d0ef5a862a362e7d871254ef29d3311135848aca632f7daf456c9529d33054482f4ed4d8ed4aba42c52a3eced548ed4da143ed7a2547dcd5622349576ab59f1b31d4caba4e1327e92d49d6f310bd7eb3ea6262990ed8aba453d1633e2e4cbf44c9da8bc1ec622e9fc448ba4efd04ccb68e2f4852667f077da0c334ad4c8939525bab5da16eff19a62a6443c8aabe5e83c5c1e562ed3881d256c3cee2f81bc5d5f2f0546b34b8b95176c1d2a1fa83c5c56a0eed5c8254c557c1d2725276a0b0f0f138cfc52df353928e93f492927888997e9275bcc48b8b72b652588e92b5db150994168e55e5649517a5c1e162c49f95356c949fc44fd15e428ed3342b8be953153225c25ce23fd0f3f2133112284a4ef933d5b2f121978ed21c2be569945d05a5888c84569514a87162ca5059fc1df693))
(k 9 16 0x17a4b4e9918cf099909259cc1c7ea0f63074af4cd1ec8aadeae832ae55e225ba0f23578ed3bc2bd163b53e26f3148c2bd9a5a9c498a5532262ed5ea0a26ebd2c59e2624c532b519a74af5de738d85b83b55abf2dd153f92f270cd4ca2e3a4ad2643a932829ed2e1df2916268c5e2a1328b88124a8bb160b3952e0eaf49c2c3f5154f96e679571de934b867a2ae9264959ecb70fd678fd58e2a8312e1a28f2de2a93578888ff3bc7f9dee9a5a5c2b62d4f65b8890b19a6291585a2eae224d108f2ddf3252be778bd44a2ae9a5abca58a74586896c5654e49a2d5a22d1533e4a09d2be9645ce48a99f3b74c3e264fcaf071ad94e89022e6a7157b3c769358797e314bd2b29ed4dde2f47e9df353b62a0615f902215633512a669354f4ef5ac44688855ac144151227b594a8e95cbb417e58a144a91a58ba66a2549d13d8b97e85829394f53112a992e5db53679cc476b626a76c54cf578989dea745c4e36ab0b52e60e8992617b2f41d231fa83a0c2e4c597a0e930cf2fca7978bd2fe0e418bf042c957e64ab5268b9f80f6ad928bf7ea4c2adfa7325e4e24f252b4fd22648c91ab64a08166c9dfa4fe227b12649c24e971592a220835e90124593157ea3c3981a2ad265f34b1fa33d5a33493952c94ccfd272f24248d2b52ce620b3948c9699f3b4fd0610b4c8c58b838b160b4b49c1d5e0c53bd472b33f3fc8cab11e20ac52d4bd4f956324cd1928f5385490ab510a1c552bd67829e632f22b4789a2c3f9175389f2fe8e2ac4d8ee4b53920b511625fcd53e152254cd9aad4bd2fd1747678ab29c9914e6d20b071394f62e2160a10aa91924c57a58a6e5e0e2cd2632f9ab3ea606697f475ea14255523bd9a99919ce36fb)))))))
(br 130
(br 104
(br 141
(br 81
(k 8 15 0x33c2b6bf30d1227cc38a899608579759f3d17e30e2a30e0e265822bc2466a939759f2d1623488aa7cb724ecf2e85bd2c7349d1512a5d96883a7ccf22a83adcfa40c5bc1c2a29f60a0e67c963ab50a19fe42085a0a2a7f9b9490fa29261174fe1fccf370b73e8cf5796e7a2dc47c9e578d34f9ec7728647e9647d4330de21e2a4984789a45d1966e7f1365253b699495b9f65a2266b13e4951f5b33d2116e4d88f26cff378ea9441d8610742cfd6e41d7216c27e4b2152bb44d4a12764fd42bf276b54487f11eb5528b12d4f11172d4ee0e294bf11d38ad4b11621ed86a117e5aa2d9e41cacaa31d608a507396c1d0329241ce29bcfd6e8d11e5c83da357e5ba7e27c8f2b69f9ac359493bc7d4a232af08989a819aa321f4912256e204b138d262a2c452c644796244c715fa3451d29a4a769fade0ecd)
(k 9 15 0x15b4ec8cd5d3f28e33eae256c13fa9c2144dd9e734f873578ab89acdd7acf03fdbccf9bb045a97a26f6f62cfc27d8211ab50e2464acd466ebd67a9cb789f60892a949f9fadde613246a846084fceeb52254ab71374789eaf4b77f8b79f99ea781a2c9f99e3182157acf398f13342d5e219d9aa516e5a8b57886766cfc2aea39cd7acf798ff26e5f9ff150bf2dd121fd6b3f81a6c3d8af52847ad59e0a1a3d6acf31848867a556a672bc389fe8b89817a9108e56c6b2eb344692ab533cfde6524951d2cf39aac2aca74889126478a2aa73f85087d52bc45292a3153550c551629c33d365594e9122c44d2b4dd4a7f23847916a111e23cfe24a95a269b9fccf45a94478cf45aac4287fa95153fa9cba10aa70854d99c2a2bd2554e0b6772554a7f07d2feae17e7e0ff43e5689a6ea53f93526d9e8b44833d1eb1284ab26e6784c943a8af582a739b0c0d6891127b2568f08f4fcd641ce6995b883af40d7075ea5441d7a9927e2d91e4fcf6a5578991ed152942f92d23f3f3b95e8916a95a3d562f4a517a7312b5e95e8907b2167e17b6127f5b8a9494954ab54d844ad49516e58932852942568f5a93223d4b1d10a4854aed14a4f5128d538bd0c242ad44ad7a89092c84f64fca0a7e9e96fa4d6cb6a52562931f28f2bb092baa92d07f96cac74cf6b7150852567a4f5254c856cb73d6292b8eb053ed3))
(br 129
(k 8 13 0x24e573f07b0ff45ad6520a7459473b42e3213d49cdcb916e1a759538952352729958909294ae7a2963a46a4c52a3a4651aa3a1b044fcf113f4bae63a172cf9082ea94c1051d3d60a9572cf8cbcc9b9370c19b8a32d67f297d8a52528d0a57fa524fd735d22a52b349b85bbfcb99fcf6571108d6090b22d4a4f64e3fcf11273726e8caf44566f3d958bd0b7458b74d9464ad433dad45ac544697a2356ac194ba4619362054e2c5261164da0429d164dbc56e2f4b53c453ae4f611e51afc23c995388ea656ec514e26d6ebd7c8b516a5b9374fc5a9373988b40cf54e6d16b1d0b753af58210ef11164dcdc478875c93f9bcf43f845b14d3a785ba2cd32e88b34d6b6f0b54dc2d4a2950b10b52c7428c874a8b952cf422d4e52af59f25)
(br 105
(k 8 15 0x53cad2f4247498251c9c2972b838af29616848a4a172b8a85b95e52c2e4e14a53c3c52a0e4b5830ba9a3c10b1cd32b7212b146889a56a72261763e53b052a304f320eaf62883abc4ed0b4cadd7a26c4ad4e8120e8f5aca44ed0f3d9f21ec8748447c3d275289fa34c52d45b91ea544e222268f91f4a96b2d14b0f13d5296b157492b12b9fc9c25eb65752725e7f1f79aac44d6e47d1360a221625bc860eff1e6888f323e799ee7e23e4fd2195bcd2e08749e26a316a485275185baf50b253cc8988525e57115281ae4e4863a25c9596a944ba358205297a97958bda5c8485895a4c3bace9f9ee972d83ae441d134ad4a2268fa3410744d2d3b90a956e15f070ab8fbcd8a11f5190aa505d28c8552c9493a562953f8fbcc2351314b2b96c1d72f1)
(k 9 16 0xc11565c9e27f8f13fd173f0b73f92f27156182975c8f12e4ab678a52dcb93f8f9454888ff3f17ac153c3c449d22c4a51729793878972a59ec538ff2b22e1e24f11116b711533d5e4b496a3445ade1ee9558af0f6bf1167f08d21516558f966c243d9560ff37458a54a4ab8cc5483846b04b78f860a0eb93f99e116b78a9292e43f8c14696f1f11acf16a66abe1212d5c8a56188b5a9fc3d8e25babde34b15e2e53d0f1748c133e4b4b358bf1f252abccf55c9d471309f13e73609562531512733e4a74aac47a2a29455d4396a5582253150955ccb60e935781ce4a94ba409933d4ccf9285299f4374aae1f0b10b8387b33e220a35c92d334e70790833e6f118a890a8c97850d2a62a4d5e4b48d51b04146b990c1e961272115e618b90fe8315e93a1b04294ab2e5861ec8319a935791711106618af22d27070933362212661a548d2d652234cd5587f46490a228cb3572a39f894972a314a6189e91eaf1cc96ae5262d4a52c23e6128d51b064efb07f89822e5f1384a4244d090b938c848e86196af133e2641e42a3a58b1146b703fbed4737204334e22dd46b92563345a91a334e2978faac5589f33d6a5b8b923a0e2ab26e3eb54bbc67e0f93056e58a4c588f152b0c26495be56e3e427a9aa3572c14f9cc2d5e217d3b3357297113173253593f13d5cb06762d4b925a46b05f6a30714b84bc7c9f7c8cd224a52224c85ab34e2979faae4ef3))))
(br 94
(br 92
(k 8 16 0x25e7e93842c6606fd13f57c1c4d521858cf938fb9f867c2e064d4a524e9a9cc81a9c3191a9710b8391b2872124a85a2693a37351258dcad9e24b471253ed9f6f9fabcf6f31f62bde61cc79abd1243d4a216e924e9fbcd2eab0912255610367a154e0f73f0fb7e9037988529c0a27392a3e36cf08f8dc1d3a2028f2147e9d28d9fd4a4acfb13546bcc81a4ee93f52ec315e24525558af109adaad121869d10652cf6af83842aac1fc8527682b75284863ec34248fbf490921a092123f2b61c1d2ed30735383b686af27c45ca1c8616831253d92ed383885abc9aa7c9ac24256912755e26a5d20f0b1c53f2524a4847395a9de64ac89a567b1254fd22ab10a3fa94959033d86f39a74819254ace69f1e681a2644d0321e7395a9d6eeb)
(br 116
(k 8 13 0x84d5d4b095a4aed296a70f13539c6c57889202a5878af43e2623a57a24a58daac949fe102589830fa992b14b1f2bc8489b92b3c205364c8609cd2b2910f52aae160cf1de922b2879f89595d0c4d94e44858a6d9e5289529d83538daec4b9769382949747c9e2611e3fa94459848b8ab9f99e711368393567ac422e8f0da8953b0636c322619f13578af8493723eab9f889a6f2b4fe4e13620516cf13e5289f08984a4aaf25e9ba2d9e2bc9ba2d83350c1a0a4a45cac57916559394dcfe36f324e958506ee8152838a6c1c5165d8714d924528975899426d629d020a32a74587f4d8832552529d76819f8a510b22516465069f14ac314a4aaec46d122de7a2a68b2ec47a7e838ca9d8303)
(br 128
(k 8 13 0x14b533ecc334c2ed3f49df649d863e5a634c4d97f53758fb2ec54e4ec309b4088b4e8e6eb97a6420d4a898ff44d0b1f3256982ae1e93d0cd309ca2e6f1375adc579862bca77588596e43d4eeb04a9130b4f96ed324e87b0d3a0fb93a1ec321e85b4d1e21ec32ec9d8999cb4dfec10d347841bacc32429690b9cb4d3a04dad67ed37fc1c4be2a27cf99393f0ee7dc845b9353e53e9fc9c4b5214583ecb63acd7274f84f95e7b22c8316e4f9ae7f6f4e890d1d1347c1753f270b525e3f3f55819e609cd3f271164d95653bae6ef3)
(br 98
(k 9 14 0x731331b0af798a5618a9a95a68f053a367b2dc3e64e8f92854cded33ecc37e8d31ec41c9c8faa6971d6734ca744c8eb398a526429dd6738d8a5112f32dd56611167588da2d3e3ad4e22e858898da2d5642d171e6a749469c1cfb5784e60f810eb8da4a30cd38fa0f594e8d34e4619a7271fe40d6f3f1e65bbe44956eeba89c48187d2068b29e362069b1d6a72b69f9d614b5392a36bb4c857bac9b09cd051757b4cbb8387308b5595f0b0a74592e49c7357bec26686296a6bb12b3ed1953c0c45e0e8f88bd0656d37e8929fc459158191b4add6a7115b08a722a75a2c539f64bd174914f2b4fe36af1a65788da2695c54eb4fd16ab79845c2c43d1545c4c29c99a1aec264a7496862728b89bac4ddd647e3649c8fc6ceb9584dc9495a4a8b9fbcc9b9324ac9fc654e4fc4e936eb92c0d6e811a65d9f229dd630cd313b2507f4d97619c7761c6d4a24a4b9761c55ed313ac38384d9170b1254d9435392b41d32bb125264a7a1bac9b94e3aca52764b035bc842657611b9c9ed5e399fe3ccc313e711a675a0645844abc9f7d9867b2653a116f334c819a69f081a2de622c14d3f2569889a3641edeada748dcdd86a54787311627e8b8dbcc399febb22626e4a4e9434ace6eb2268c85f936eb92c0d6e91)
(br 140
(k 9 15 0x9d116a50b73cd4a41d0b2111e16e5dce48f528974fd5625cbb2153640c81b3c7d97681cfd4e81081a368f6793983ac442506187094e8c30fb4ba4e818ba116619ac57c2cbb9ca0d4a1873f0f345c6c4589fbed07030a9a87094094abb53b042163627ca70858d8b77fa96421a65389b34d5e8f08b5388a99f1b57bcc1154e54a6b29d1626ca75dadd020738d88f2de06799a69f09caed6e7991b49d150d33cd1ba384f1747b85ce51eaf4888191557a3c34d3e85589f4819a641ea62bc5bc0e6e5249d0de3391634c8b47a9445a7c9ba26af29e3629c619a68d9ff0713a5594af31569b8ab4191b53ade422bd071274555e53bcc4593ab715e1168bb4e0e15e7d19e8b2068da9de622c5da9d6f3926e5bcbba08ab1a6a52f8fb11703418f323b0353bf5022ac9ca6cd322685237071374793a3ed2755bcc5593720d3620da6fd1da458ff4dc9d28885a3c9d24eaba0add2222c9f176af0bb25efb46e122ed038ea9d82890a77d8fb2ae4e135524cf39a6c9faac27e9abecf34f95627ea4a6afb3cc799f54e8b14ec38d9152ac89927419434d4e6fb2722ae2a9383ea9ca3b3e36f357892a2e7d8609ac46e6acf45a7c8d8ff53d1660841a1441a748d96e8b9f8731069d27e46e8e9aa2d9ea78184fbb47d045ce53a4dc1c495174fb044d93a8b89b3ecfda671)
(br 146
(k 9 15 0x2dd4a4c8eb27f034dcdc26cb7819a66784fa4499759cc1eceb08575b4d3e1da5b985362dd3244d0330cd3528d316e9b0c334ec2a514a4f87334d3254cb0d1d36eb09926da7079084ca6d6248c6c4ca1615e9915ef34d84dbad1327e75bcc9fc0d6e810b69ba1622c67c0d024dd0b4890b23681a6d628f1562ad224089b13e5797655c9c48885588f390b4c48bf5f21371b057aae42f31a68f061a3cab488f3156d330bf54a1034087348bf48d88b81a3c93a068d845cac9b90bcd9e069c6e421fd0b26d029913627e9b488a72ac579a72b28e9fa6e42f3758f31e70b10661bf426caf8d8854e91e242acc6d76d3838af40c1cd3e20c6357bac318fd11e064ac57d4ce6bb0319666a3f47f3794ac314a2957623c4ca571b4fb4d829517e0f981a2c83b4ceb5b873264bf23d62244799a633ce6950e67990769a3d5e46c8dbcc256c18db0ca888b1352dd17299585b1ec9f99e8b32c0c39841a14cd328811ce56eb538d31e63060617ecf17eeb8d9cc83a4e46de6256c1819a68f4f817ecf45c0c29cbf818a72fce641bac2e8de20d5e5b9033ad4ef310b46ceb3b9479584b1bd5e3e5075bb4c33d07479275f92b2570f40d4ec34e8f321679abc61c3c798f32bcf6272c3838319e69f1e6a99cd9f1b1f22d4acce60ed316a1944295e819c8bf33d2f16f0f39bac204b7a89f243d3f75c0d362871b116c334cf31e6699ec698d35bbe43cc9f2bec224269aa70f4d8855fbad5671)
(k 9 13 0x20693cdde62760e2ac3cdd681cdd6e0baf31a68f20626e6195adc898b74754e850d3378bb30c9b34d4a40c819e6699772b5ba6637411565395e8385595e53c545594eb5275e62bcbb40c799d681cdc81a756e15ed341c44d6a53bcc44d164745593b135a92b53ade7249c8d93f9396f0921e81a4e27637410fb34e5e49d037991329e37514ca040db1b5388da13354ac20d3e4ad4eeb2ec46d4e4ad1b4eb0cfe1865dd44a8c747597627587594251a27da646c53a269d0a775cdd6ec118630d762953f3e5a61361eda6852bc4490330cd352a663646c2eaac8122a84885265f2b1798619774308daed3246d0a9b087d05022648558b4e0e43c75c4c57c6c94a364251b41dd67988aa1f2b46d867f15e618af5d85dabeb22ec9f176af84a343cd3e578972958646d77272c29484bcbc8f89a3e27c998d84ea36c32ee0ed3608c32ec39bac89a3ed319e42cd38a884a24185a6a50e6eb4cc6c3ecbb3189923d062ed862048f0b54d86b1bc4b18d5e7103fd3661a58ff5da65a70712b8aa6e44c9fcac69c7d561168914a4499f4b1d6730911c5169dc5636f30e655853bccc334ce22ac2367357bec8490639aec8dbcc8fa56d3408d330c8b87361c7c5d833a2ed32ecc3a9cac4b95e5d839916cf2ee36fb48bf69295)))))))
(br 124
(br 98
(k 9 15 0x15e9cbac759a72713a5288b34c9d53c0c34d4e47cfb23a66a057617eeb1d681a2c53956d32ec3ad035389f47d565fa764a99049abdf62958629695abda624af15dc1c08f9fd0237d8d3252857a552611d49a845594e9d11e4e9e2a5618f11e25061f2b14b0769852b0c1ec9da3e2a8ea9c509e32581bf44dd1e4e892a2c7f7888b2732b09d95c0c454f195b4d4e1154fda72b44c4793f2747d5649cfb0b0a4c49bece24a4f153cac95c743c67e13af1a5a4f2513a558559272b18c97a8e236968b78c4d5ef303ece693819d61f6735d8fd0bb8b9f68d578952048ea654e1167d9e7374f8d32ec22ccb3708b9b849cddd669a3d4a2069310334d3ea51d644c9ccada60599ea9606a74eb0433525949294dc9d6189d2ac87a2e2622b2b22695abc127379589955c9de649d2528292cac2ac9e26e4953a93958993192f0e3390af9ccdd17137589ca2c4dc9d6190f4fd4f2b137409e21dcbf2c2538bf49cac9b4ec9606b7)
(k 9 16 0x265073f4475e2c3027a5645a0713409e2b71274ad021fa815d986a517e27a995d8a73ec96a7ac3798bf21e69b0c265e2bb8384ad2252b0c5591f78aedfa264fb30c20d644794b455033f44994661c9e6ea509d13a5395e5d899434bc4ea6f277dc2582951e65193f3ad075f843d3983a758620e8d5d85da348190361a756e08b27656c30264c38fd8e56bb7e85f9865b9f4619214dd6e60c7445656212bf11ec1898bb8f83887360ca460cde3a8d0bb30e562c6bb8fbf6aa136f32123ea8c3ed4683afc26c67c9de683b0c7d94683aec4de7e57a125284ae72c34eadc4251a22e6e49c3eceb9ba34e613793a94759f68d4792723453986b74eb045f9635d84ecac4ec7d86fd9ea842ae7e849764fd0349c81a4ec32ec61976fd2065d92757a124247d698f330cbb34e5ab124e8489bc9cd39690327dfac14a824eeb40cd347b04819374795628c7f34c7e94f4fda68b285e2c31563f4a178aed4a2aca326c29e0629dd60eb3ece2509dc678965299507518a769b04071b0a8e4e15651c9e260811dc9f51c9dd624c9b0c123d26a10714f88b67926a381afc29695518194bf9fa56fd26e9fa6e0619c7f2ac8f0e247afc23c935895651a564e1e2a52c4369c48ba0689a4e9569b0c7588ecada64e6262c32b2fe4e293095651d818eb0de53c0c26e06c3508eb0b0cad270320645b0c52e0e2c6c2d33eadd3b2507d9d6bf2ed1a11afb3ac5b94e11631a35466508abed1a8f608a31277d9d68f156bb1564dd1ec352875c9d130a7799277d87727cb721ea7758b721ea769b04146fb93afca59a6878ab11f1793b0d3b01))
(br 129
(br 96
(br 78
(k 9 15 0x29c5398623517132564f824d872b4a8a730c9092afbaaae49b97253939899217db141ec9f30d724fd0f4754e14f1b7d89312a7b10e3b8cf3d9171b21e67ce45a94e29c8babbae273d085d764e9591b4ae7222cb529e5222c34e36a79eba41ed862944b33d1627d2627c951864f96229c45b154a5b8b7499b4428629ec87142933692a408be7a2dc619629514e5296e8b3288b2dc7599e85a7c5c9f64d59ea718a4a9425ca4e560fd519accf13e878de6790f4ad277589922d099fa4cee24e9f2dc8319ea3071314d667a165ba2c9587328df62dd16935fc94499461ec678d6a30a11de4a93848a328e9f33c2c8da2e48a937d87b34c5098a93062a953e833798607e37a948705d679ec4187302ddbe767da0cab9eca29f1f6358a33d8cf4fdd681538b7106a3102a727a55d1b9a82393f259f95d1268dcf66f0924a4e6262dc9f2054f1d0b240853d3d393288162a951719)
(k 9 14 0x21694a6e17e632dd432525642e722173792a52e914e479fe2de6f191195396e2428ccdcff4f84fc648f2324aca9c651649cdcff52b14284ba23c8113eb9af93246c2ca3c4dd0620dd28116e4f902b95291b0b9afcac4997622692d7c5e28c9f24e6f27102528bad34a8b91064a9736314a409294a96c22d4e06b8da2d3f3762847c644aca45392a29c53d1c4fcfcb655c4acfd0f1b1274a893628459954a18a5ba9c939f85ba9dd73736cf49e840ae64a14e69a4246616b9528a52648da2c8ca4a9f08b529194953e46490cad4e8162c747d9165b8b74c84644bcad26812654e10325112488a71f6b940c653e2e49ba5646d379eba429c40d0551a792b1dd3f251372e93e368832e4a740c654a24e4f652fb099244a5a08b6a4ca794cac408a7d054a19ea30de40a9ce61468111e40a94b94fc952afd25224e264dd13176fb6291d4acfb5c8a1252830a344943131098d91328652950c5224d628cc5224a149cdc25d6a61ae67a1fe8ba173914623689dbd153592b4989f2fe1735049cad865aca49b972418834dcdb3d74845ca44fae445cdc50885a0c85c5d3e284c520d1735022d26bf2ed424f8834dd4a6d16e2eca38b8a528df63148345a06328d))
(br 103
(k 8 13 0x44d2b16af33f417e8b44c49d872b8d845ad4c379a8452851d8442bc5115a8b53c49a94b1108f889e6b14a8429471b09d61bcd433d11b52851a847ea757e294a35d84e9c461a3c4ea36a358c644d53a3c49d5283ad2a458a19f5029d040a2d1e46d46a15f878a9451a857624ef1204348a34fc9d40a54518a32a6a1a56639a8a31ee4e22e16a114e204734f853cd51650d460ee7b1099aa2ca34e9c56a17641a14275868f11b204fa6691b4ea8d632521226a711dc93a16954e91d4f44ab0e3609aad4f642cf44d48c9ed3ecd888b50f6a730c0e33f2768624c95a7e4e85c944251a26a9f4ec65e62045283d926910f6f14ec9492a2e8dbedfab9)
(br 117
(k 8 13 0xb913f4d89e92626d32a762851a044cbc57611947a7ea307f51a946695749d3a0514ec653d51a7d720714ed5ca326e3150b2e89398abb42d02995fc9492a3216b25788b55f8bf2d51966813e7faed0d191624953e5a94b3d12627ea1c653ecd0fb29e5627ca78c9639ea3573111255a98a464a713f92853a76329f5cbcc09d508e2b50e3610fe49cdca76284ea4c9fa1ea75c87f0f1629095c93a7b2729322e262e45cb349d27e9ba2c9bc249d88b9b85f9fa9e320a35ca944f4f21226da8849936819f9371e33f45b14102999488b2066e276717889f5cb341b48b2867fb792b4f8399fd0b5f9434ae1e1167f0be3da9c59656939fa764ab7)
(br 138
(k 8 13 0xb70a3256b74093788ad423e567985d9626d08d3890252963498d92b2edfa951e64ac5da351d1764db342356f551865d86d5bcf63611694afc94b0c5f976fb7ea845d8bf1fe8daed1a5884e4fd7faec8da6ec352848adcb10a3499415b976fd66c6446d4e252426364266e8d5f97627e4466ec35287d0a7255861b57e8d588bf28e95a6e73045afe6e34e561a71b18645cde7a8f5aba45398646d2b14f53a3e2230c9f088caca12e8714dd02a726ea57e84fad49da56a7799474fc90ced3744c44d376189f5a81c5033f53cad6ec5)
(k 9 14 0x25474ad4c51e64f45acadd234dfab90bb928e946443a17254787722462a7c3a56a6185b62a3e3646c3f51b44656c51395d8a75b888a9d8a4ad3561c644f4c38da56e97f895b1493a56e90ee4d90f25789194ac5a90a7e8a745dd33d12bb69258e842c6c69c943e902e99ed0446833ba4859eac444d253ba56f15c862a37131fe8dc6428d1b89917748c32e633350bb7893a50d0b5ca3243d3630cc526d0ba7c9431442e32b74583fae5461127f618674dcdc8d85d9edfe85caeeea5172948c32dcb97e862849a9cc35cbf45cbce3a173411363151618ab73f976b50b9254fec30c62e4713da9e362aab90b54a94e18a950f6b516e3da9d733d888fd1294a929629295cc4428d7e12a50a9d8621d762641949d539ed8a28d731b7d8b91729d9772717e5d9864456b2917e5d8bf9b8bb2e44f9162ecd336ad4c39ec6c5a97e34d721fd864f5772b748bf2ecb10655b962cd0a75b8ff05f29d02895d853bfd3761a947e8c326ea75bb14628935f852bf51b618931163da9d6e9d0939ca6a2de5628cc38d91128d764441ed4efd2dc1f4fb52a8d022dc7b27628e9d7da8d3eb98c8c510278ad4509024a96f4fae42056a24c9f5c8711dc95a7c4da056e9d1622dc66ac4ca09b5b849a84b75fb3450ad41ed3e29ca126d6ec54089329cbb18a31542b71762ec9b66ac427ca72dd165d8b74dad5e216253b0c4c89949afc22c7b3f94e1dc5fdad2b49936b74e9b44e8a718a9fa785b98a5ca7e3218a9f0c530de34f18626d8a9da891b1165da04b91629d9ea964b3f)))))
(br 79
(br 105
(k 8 12 0xfa80a743ad3a13b251f4898dcac22a75cade61c495a743ec6c2c5218da94186928892a28e88cace2eb9288fbccff1e7153ae0247c4aa4a9ec6c0a54fd4f3d8dc5c23cacc6e2a46c8f52cadd2b51274e89286d53c6dd2236a7449011e68dc7c8dc952a27442d274ec05199093d1069d1022564b1b8b82a7194f54e16af34aa743a519586168f14e1b4994ac6e56c111b4789fa2b1f14e92c6de62771f2330b11953a4b1b6091109d859fec11254c92560c6e4246e2e304585828f18229c718a8a514f1578bcc8b8c1294ea304a592c6e56c5)
(br 117
(k 8 14 0x28679c942d4c1808bf3064b270bf4a9722745f982950916697e2767ab99284eafcc13343999ab91473f8cc6c858bf26c335360e76f5fd0ca1c2c102cd2757260842d0d7f279284e99a76c6c5c89d9294376c9e323051b7d8c116ecd13a929f6b983c8446d825c8b90e6c12a68f172a39289cae44e6a6c119a608cd274ed4f572a38c84ea169ea32c107385ae60f1719a5b97e24ef35a9821825ba4c8cbcd3a0bf88a3c9297f0708f4989539b06a6304cd28e509821424ad1d7e732ae4967ef38d8398cf79ad4bf788b5334ed0cd88a7af314760860abe7f2bea7a18a7799cc0f28f8889d2358283866d049fc95e614e92b344fe22ed5ba4d732b)
(k 9 13 0x892b276b3c12a6367d0c4a99a6285ac947696a92a547eae44f6869aba59e7312a1fd7208dadafc4a90252b0444a0e5f8c12c67acf7481fc6b5ca944ab042fcfa3b4e22fd2acf92844b3c4f52ac10b567a2a669e2bf0c1228a5a4ae66a2fc83ae43e8b9294c13ba0e5fc944e884a24b9669db1990a8c454cf0cd8da2a2c59e9b3995741d27418b904bae5d25b8c53a5010e72560c9c2dc486a70762845d8a4aa058222e4a91ac127245e5a1749d1f56352e43075cabd270b14341e423f490b045cc1c3160e8b9f813a939f8419273f5cbf44e8a5a4d8a121a5a4d73071064dce611a935cb055e18a2043dcfd72fd0fe276420a6b91215ca5c23572af11ea19cd26c193841d3f629fc18ac14598c62a0e29d82287170bf4a97335679ce3646c83a744a89d2552614b432329d90b04498fd4b5126083fd054a23292cfc92c9d1b9a849d0c1fd4a839f44494a4658283a7642b951bec2e40e2c58abc55e314b924a9d4dc5c9150718aa2d8af19f8cf1829524af118239cdc9e9f6a087b24d5e1fa8ea7ac139ae64e0a1a4c742de7e60d042e64e5b860cdd5747d3f62d663619f2510125446d16a167ad422aa70f64f495b362ab58d8f146d3f1e28dc555ec5146256cf57a7e3ed254248fcfc4f56a84b3e4e33c9e9ccada8e36b924e3991f4653a13d5aa13275c855ce645a9c5b656314a1254b99ead42367a8cc2636c19a89d1424aad40b5939f7014eb0441d5e2d4b741c4596241ccf57a864acd1075a883a8c83a56973e8af26aa3125ac8fb49526712dd3a47c5a8af92b3d0766ae642f3)))
(br 74
(br 149
(br 105
(k 8 13 0x79aac48a42a51322ad1b74ac4799153ad1e4c88a8a738d84f11e67e941839e29357844a2af3112fd5587e9e6ab115b0a3d1b0677e91ef152b143c5415290a225070ab46e8246e4278a9532236ed23678a95d2bb2361331b4488f156b0bcc58ba62a264b1758a0a429904c93a9b37ac49e8d65da060eb5242928ab24c55c94ba14a677e92d294ae9fa30e5a977484baac83a4d0a12d43cf149c1ceb2951eb90a5478a521e83ae526116a54b8931728da9576252fd23646c4194cf54ec1)
(k 9 15 0xc5172578a499caf5ab3e36ab0b54c9622e4b12d4c167bac7e876b3dd23ad324bd570af96c6d21608852647b14ec11726099e4c874b3d565d14e4ca2455972429d2564eb4cad686bb0c52e4c17d8a7758a11ec2e55ec110a2bd82b12da236969fc7eabec63f4506376d565824b5d6995d82fcaf5dc55567318a2fca73d8cf44487ba46791562c6d57130528fb5cb064e314b93061e1e3071fa1ccf183b14cf20eb912145696939611bc93c94e92e616c157857b144e95e83a22b915d1ce524e8af5cb05d63b5111728510a4bc22abcff33bf42bcfa2bdfa2c65a4550733cff76ba441cfe1ec78c1c8e3fcce49cfd42cbe9915e2bb590ab6d9492d3f5fe45c7ebed72c15da4c5a83f636a70e67ea36af608a727eab1e23c54a559274548aca444bc526af628970979faac5593f48460c9cfd49abd72f311b8a87ea9d2760852a3c9d0f6b90ff2e62260c3c45562132c14556a5292543d4e26485455371b3f8454fe4d59eb51498daac4dd21a583059f1b23e2aa545871484558e9444fd485727fcfc8b121839fa9d11a49e7a294b97eb04678b14e91f33d567f8ad99f113a4ad99e8fb05732d4b8991ec5a4a13dc6c5291a8d9fec11425891b4b53f88982450c61832d3f467c6cee3a4fd4451b3f852637351495052950bf4bf63111628ed4293f41d3260c8576c3))
(k 9 16 0xd3186518a330c9d3b67e28d9e30d831b16a6089faad1b618c35cbcc24d8a525553acaa9d6990b6a4d8ac1978c5888b9798388cf2ed37490e64fd86c58dbec759f61fe5ccb43ed869d608c12e469a4ec379c047d8b51a6b9798ed8d8d317efb46cf336826d7661a64f318646c8da6d76a352851c6c4e8ee46d36f367828d72564a58dcb449946618b169a7582274bb30428d8228d7228d767726c39873a184cc6c4ec9d46bf75c94928735f91b618c35a8991c58a1762ee3ed342d7220c9b34c7db3c699d6858851cdf6931f650e36c34e8fb0b9a3c2c34cc3a4925a3c6c499467994f1e25cc95a74b1613e94a25ceb0fb30cb5264e6bb46cf1b68b53ecc35cd0e5b070678235d32d60a8c294c133d46146cf55c9e2633c39bf443d9ee917e24a9ba86af60a4c33cc1928498e6c1a1aee1614aa30c32ec8f28d4a67c94a1a029e85dcb424d3b2792b0490a2a30c810ce51aacb99fc4449d56618ab6289bcf525608ab5d844d2572fd7d9130a352c9428d4a3c4a592bf430d12e90a728d3a2ed72c1698a4c4c2bd02425833d11311b539ec4428d76608bb2ac55a3c34d726087f5da8cee17262a3cc128cd39ec95d633cc51535d953399465455961cf45a986162cf39889295464c8bf1cc897ed24225466189ab3c6099ea330e86e90fd608a99cd9e182bb34c60a8c528a1d659ec33b860aec679cc5298267a8c6798252b0c58982d39e850ce651b3d7f258d8579cc5ca0c17262d2c182b996c2d5e93126eb30c4b6261fab97d9d614a7f27aa1b3e36a3092a7a5a9727f5185a9ac9325b0b57b4c282c128e5a4b642788d328d3f50d3b8daee0f17))
(br 139
(k 9 15 0x47a24898ab33d46a12169f846a8e36bf09ac6c934688941c8db3d3a0ff130be28cfed30e93f59e224e93fc6d4ac3033d5685528496368550842d4a83a849ea02894caec29546618e94691317e2ad12a32263a4a18db0e6a41d138583fa8cab69ad428d1a28cc3528e6284468a561ba45a94b258d899216a547869a36c31251a6e94649ea30d352a9d3ac113a578f1274c32ac61a95fa46c529269d60841ca561c6c61a7475a36ab4c8990a553935202a585aac4550729636c347b141724558ac10c52e672a5c1d5e24c5389346d7e8b1828987eb3c46b05063349933d152970717262b0526af7d85c849a3d1b6291910649b1582a72263150718a4dd1ac141846ae483b1526af75867abc879165309fa2afd62844d2b57ba59e67085c555e8f09cb1489ad51e2e622eb19e284b911ec514916b254f6a6cf3185c84f6868d275d2cf39c6d560cf49ae445507b1a8449c9cd8d06a509f99e7f236a198c839cd4233c18c7350927075ca1444841a94a9a9d8a1068d29ca55cb04448fb1fb530eba9c9446cfe7ecf54242e0219d1b14a6092b495d75362a65762e4c133c529822bd9f271825f949678b913ac10ca5257ecf928a14947119f433f60f1b0b98391b16abb334769fa66ae5121fa3fae4bb529192e582fb19a11ac12867a24ea11827192892bb4a4b349ec9d7213ac11dab92a6cf8cbad4629427293c4d4628d0780ad48c8837484ec644eba54ec1049abcab29dfa3ac75aac9591283aed3213da9a36a760b1420eaf499563054e1824290ebb10a33aad4a10ea551ae5a681)
(k 8 13 0x186993cd0b0cd79bec2741c4a526536cda4c1c1571b6689bb0446d76619f4256ff5bbb45ba0e8db354a33c83afc5390920e75b34e2b72168d8a752b053b190bb3b4cd5293a15e5b8eb55b343cd0733d9ab517e2b2b7838bf758c36092b23230e6b1b42d9e9d389071073ad6e9d0d35d986a53e879a94619f4609869d3b4858cf26636132af83818c9b67c6d4628ccf20e5299eaf79b35432520e5b98261883b4cf314679bec55c2d6a30c75afc7590f698bf858a57db053b01182928b795880a4ab704ea96a6c1858eb0f71114ac10eb49cbdf61827313a1fd4ac38d8a51327125a668c34ec9485c060ec5))))))))
(br 126
(br 129
(br 95
(k 9 16 0x11b0f94c51b111f283854b3c45936bd2666280c749491da49d28083ea7447692ad2670733e323e48dd04304bda0c644c53756c44126619c47fd26561325f20c99a9e7198a031daa9d420f418c8a933e223c4b941c3c67f194063a0a12a4ea679331d07dcfc4cc6d531116e475febd98a1445d1b2f6827c88399f1b1494f5f633cbb28e36859765227c4990e2e8ea26d1a4ca2495be4c127a46e62cf88a548c87ccf44598646d3331888306932b4cc20d328dcc63a274a92642f498a64b7458a14997499907618c17d9ce52c5045af47dc4666959fe506364c5410a128cbb3f0a911649a84ba11aa90ea46a84e749949170a34894228ca5aae8b99a2f29045adc933a9f26497b419bc540e6a12b4a34996e24c36a7c27d5a1b5423046d4e9d63a46c9d182951312eca46798241cc133d1622ca33c49d4f8bb26c932dc9d36c753224456b3cc118a5095a0fac133d3b4964846c8092238a3d3e2831d2453156899c1ccf4ea2c8593f42d6e9b5e8bd25424d164d85d26576a11461ac78a4d6b2532b458f15dab45867e4d91d9592b45c78c76969d7cc948ea3645d124a4871525089f569d46191b45a366215227d5a509d44dcce9f9373fc7f99ca3458c38da34c98a88d2849d2b424e2e8da8c2e55a28ca146aec4e93e404ad6484e99ca346d1a8b609257c88b3ed1b0c38d846e6e7fa2e173126223e03155e82968f28e2f010b94f8712e53a2ed5b2522a2e4a8a762e50d3f8dbed9f35)
(br 102
(k 9 13 0x1264dd1628e9e65146ff25241ca4a9483a7e4af10f92a532223374954a1fc8b08146c8f45aa53e444f92224ad177ca4c3d9f29910645a2e4ca954ec51120851ecc24dc4659f1b3fce28b53873115478455df418da248da52e90de6494152c646493e1848152c9536bd1258ea6a8894e252a74fca59f6cf4984fcfc8941d46b914b09998c2c1e53f3e839ca54e4c4f9225332b4989fd2c5389f419133b14f1b5191d26e85cc44fd152969227e6e2951577d043be3631652a720e649325e9595054a9fc95361fe5b324475199da163fe66830ff9591b3fe765e88ca571594a9c296324c63a266a5ca62aef2228c9330fa26c752f51256d062b37102649325e959504f152c9516b70bd8c8ff8aa2e4a4b99393b1f298d3c3c59f1711920e67c967653e57574543e9f64a5324d62f633385cb3c33de24ad197fd3c3fe3a89a89250a12eca441e2e99bc48c8f995bfd161748ea6a456828922aff0895289551b3e36bb)
(br 116
(k 8 11 0x30c92a36bb0a16193f5c8b960830e368bae44de2a8d89f11ea38bb051b351254e8ad5d986235722328114e5d16e928754a8a5a8d1a7360ca44957245432c958246cf15d8bb26c60a1c5da66160caa327a1964ac1236c38b9250818c8a327e4ac110b929e2465fe3be36bb22e8db0e821a651c5c6991546d165389328c8b8bb048a8893fe36bb11b8bb0e6aa524a9a94a46cff3f9318591925641c956e46d1953898a0f2914e77c6c4594f1911b98885a2d1b153a0a754b254d91909583ca443e628cbfc3be8292c6d762944d8a595c6c53c6494c1d86bd)
(br 81
(k 9 13 0x22e2951653c644ebec3f99e4e84fbe44fa95e3250a78c91d456020fea192adc4051a548a723cff509254650733c92be53a081282f13ec9447c054a3fd292741fd4a4f59e83c6d2ac329ea19159d8cf4a4ff9993b11252c5c569174ab3cffa884aa9498a24ff3bc9295a1952a44b3e36bb11b9a95124c9d10740a163a3ed1b4fe220f19ac6c1f67630c98ccde71d1f7110fb9f93d475254d4a23c87f32c5d4ab92aa22355328813e62a2266a193192031d2521dc598e99204f83a327d4088f33c9f7cc941dc649964b354e8f911e7fa4c7d843bfd168d14e679fec90753ec8b4791d3253a5ca7d5a0594e87d9165947c04445418c877195412b2a0d3e4a7d08f9288f27e6e4d5dead11d45e9679a6a40919778613ec929ad3eb952832c948dbcc26f1545c4fc6d4b410cf27e4af91fe9ba364062f3519e1fe67c6ce7292364c48a4a51b2d8fb9bc452ac1)
(br 74
(k 8 13 0x9913225e2222e9f265f2a7236789313c5f23c622a50ea4687fa5c4991769a7d4a3e4499a68106b27a64459e67f8d322e36a553b04495e63ed179aa5288ae48b8fb9487fca6560fb398bb3d4ae362528b2744ae2a27e5f98a0e4459f1b548c12043051b294457216c12f115c92b7fd3c445727f959445418d9754ac32828887b3fccf9a821d1722ecf9a8cf88ae44d64a8ba22f10871d66295bfe9e49492d042cca442878a36a515246d4a659ad64678f9445292c8f9428a92848b9fe8da966b3d2e8f91fe4c88abfd1b52d048d8ff46cf12367b110c643a2e46d9e2e446c6eb33544aec9282e860a9cde1bc9b52c9682256a70a7959367394852c9415e621368d196033511b9886094aa714a9b92d0453898a9c9b39ca69622f014552922a2249b13f078dcc45d85da9467a9cca2ec9f839072367b236a54dc96b2bd)
(k 9 14 0xc10654cb14bb099888995d8f926e8d60ab42366a10246a9c9f88ae42328b88880a758646d7626b1726f115c888ae49d4dc20cda3b93746d165d1194e89d9e73746d169f60a942b5923fd4aa083fcb9a4cac4ed73018e895a6e455de1dcb93ee92c5948568ad5ec54788ad2dcc32f5fe27c898d91b1871d5ca947c88dbcd4a4751b16e774c8c318645a9d7ac5988458ee9b1e29f0c92949953b144c94a11ead4fb044092b194771329b52b0c4089f52ae44a4938e83262a7c94a5b1cd36b7047ab4b94f87db0c568ad309f68b53af64a274c11177c898be532c511a62ab456892be53a174959254dbe58ab70a762a22b908dbcd4e46c7993f376081e6a79b9fe8b20c9b5b83f8815399f1b3fc9d618f311b79c4572a59e9e48aa5227c3c54a8a9f28b9280cb3580a6220e8b34e4aa512645ab5824d52920480aa58646d250ff45ab40caa726e4b015e8618a7c062e0d352d3cad92cd492ca5723043ee36bd26a2ed4a8ac0429e7d0ca8daed4a136710fb33d4e655ec942345e8c34e9966a09f83af64a26246d9e4bcd5114289c8659ac5c5d8d32ee9e83c954ab9ac87ca7426aa142aa422c93569191175309f35917371171b52b04215523c4ff5682e9131b52aec22e8d9a86519e98a16220a78dcd435977172371152ae67a87))))))
(br 124
(br 121
(k 8 11 0x3bd25a584aaf4cd55c9c2ae4e192f10af7895727928146ad6498af18f8714d45a42ea858a30d2a4cd9b290ba5298614ac52b592f195c549889b18af118aab8f8c54dcf125425c78abc8b56845cdc57bc58acd95c448a845946ad0f12ad5aa5057e2b2795a569230c2b25d2952ac19e92b1e2af078abc9ea9e56d329652e568b0a5bbda657aad8a1568b156d324e5067aaf12b57b2420556244a13c54ac30aba081c69695b0af64b17)
(k 9 16 0xa196f0f1494c652044a9693177891d7fbbc9e8a308762943390186b29e99d2a730a65b88493d46895585255a6314643850c246741d4c6686351a7aef7f96321c5295a6293d4552a674b5e31f084aacf18fc944a98a2b4a19289ea5b1f19f25789ff070c52b455a966611258c715088ba4b53099b68ff53d8c77a4a284af38a4d8a5d978285da63264448c539aac508a111699629073fd5a935f8ff3c45b8f14c87fa2d561c487a651749ab41e31749853aac8bbc54a1c48110329222ff4cb159a204f13fc45c99789567fa2426478c5c1554257ca4ba2ac33c5d12930673a90f948a18b8ed45d1a5e88ba1e8fca46690f98bc488bfd32116969ec222998f99d56734acac21d8a4a96e1dc3ba5546214a510ec50baa7a56620eea3929251765596e2849551c7e7a1294a9494f4cf8b94f33cf192a2c6292abb838b68e2c5494508a522f2510f3ca9d8b3d0a92849d93afc2f52e5d89d1414f61e88bfcba2ec60a9c45aa4428e2444f6ab22e4f61e9d39a5656c32922ee7a4451d6294b296c5446622a694cf4225562ecc59dcc61e25ec51766092f62cf4788a3b0a7a14c60a8e97258b8c13c48b9825e96e8b0c52865e438ff4aaec5089962a2e2f42856e9d16ef192d2e0e41d170fa6291752a6222a7d1328b956a521e8bb14f33d0bb2dcbd448b73e894adcbb50878a94bb22eaf2523c62ea762cbc3385d9760e2ec2e8bb24ce7298782bd765454f2f081b694b3d8ba5656d3))
(br 94
(br 105
(k 9 14 0x11522a13f15a4827ce29bc5662ad0a598ae441d1f42d2e11e4bca54111f3155b1423c4eae56e23d5613155ab53f251258585c9133113e77a7f258d90b18b418390b8085297325405078b9012e462a5307115808c192a0f170a54484fc944fbbd8a494c35cc6eb28720e1ff3141c3053f25858a0a532b87929504478f341d2b1dcc5018a941283078b892c2d1f13f1b41c8f88f27c73988c19291b183250f71f41c776f11f858a54c42653e61b063683cb48fc048a941528bb60a0f17a582ee622248f41e670f13b3d9354951579a0f1f0ab3388faade62ee0f1704da24a5305158f8ab26cbb2669f98830a944fb064a2a69fd0435c5e0f1baca542bca9a96324c483a2a5464a989c53622aaf2a2a0a9426cbb52cc51207f9ad2e5d892a1d36a50de8baa6af628a48ff46e62a522e9294183abd2a2732915e4dc6c324d64d8c14c516ff23641d224ac8dd4e6222d828f5685b95e4652f510a55b9094bcc5732f)
(br 97
(k 8 12 0x274a592ae422f61929f61fd1529497958b912eab256a798b143b5414d636454c18b8b947d1741cfb13141d8a4c5075cc6eb2871313054e23298a9ce241c9b54e0210ea91764ba9c7fa3625c8b4ea958a2748f0e6a71f627656975ccbc628e24c4e64cc628e31b4588522a8388b46e62c54055226a9fa44a908f8da7572bf256808bb9288aa5c949febba7880c9446eb33110132cd446d16294fe43d1f4b8ab5dcb44e91743d564952b41cbf8dd04ba11f46c67c5cca3053195a9c47d0f236bf98a2aab39a548f8a58b88b2ee0e1fe5d92eab2929292aa512eb99588ca5692d945385391f41529745399e609ce36e9)
(br 121
(k 7 11 0x4548ad24b9055d262ac50ab8aa373113139855cfd1725095c6c2628c93e368b539192e4526331b1498ca2d5e11239c6d372f12e4d61684855a02a5116c18b88b091405319a927a083ed132747eb2ab8a89883991749a5cd45393e52531449834126e8f88aa2d1fa488b988a533e4b598da544fd564dc5b93f1b4485793f1b24a98aad2a09ac6e62ab25c92abd72cd)
(k 9 14 0x1ed31294578af74a241c51511e4fcc59a214897498c5f99a2fc4fb366223c6b19a7494d4a17ead2546697e718a81c50a54ba513332827f941958ed505de506a60952261276dbc76c7ca79a8a71255f9c45fa2450512958a9cc4f8338fee93361e4b8e919a2535374c3d0611b98b34213356790f46e62e93990f26230d0c74cac59c7908552ba4cd8787f97f31459351492e66214b3174a03334b94c4c5d21d2a54555e1d35722b3308974c3d16831258a822e6a254e976a7c99bfc9aa570f989cd570b15e4b88091556afc9799aaf17e47a7c6693f4557eab998ab25c334bf4bc4fc1e6612acf4fd2f0cf11e8953b36368b31849d2e224c142d174550757a54928ab8a85cced418cb35061358ba324dd2b8aabc60892b3e163352f8c817e712249545a3e2b3315e4550955c9c29295b18ab29e6229caf6088c9c4892544bd35668acd25314aa6d9f1b39bec7499a282893061e7d8ad3044a9744c535848efa0a26362522263655ba44094e14f1b44b340952ebee5221289334e955844a5444b342e912e98d98e864550708d38912cd0814b931304a71c51614f1b3fc98aad12e904ba048ca354e1fe8710ae956847d2e8aaad2a10e1028d1954f1b0654b5d2ff2363fdd2ab4498e6645c9ac7d193ec8fa4b0b19a3052a4650742dd32912a4659a2630b7488fa16e944aac4c5d226283ba666ff418a92bc9b29c4495646d4e8713138853cc512cd14e2168da24cf4d86533d32e918246c4d636c132880b3c5b5598d91b84b055e4ac8f97c7fa251555a54e6bb))))
(br 119
(br 105
(k 8 14 0x892944f54a2964aad08d98894a831511a4ccc52a156ed12e9974929504f10ed55932e956855a24448f12ecbc22a8ba373d4968298a544ad5608b1f78a36e952aec2263645440aac99948a12063a2ac994bc87888af12ea76482633b8da2f592631d22a87a2e204224d63d956958dd0425cbb22e7b1152b144ad2629c8494eab888970c553cfd0223a852544ba2e224978494f276972254f354689dc748c9465dccc9aa3a21e22a70a7bc66a88c5d4ab915a44495a77195288da226b032cf53ac91115ca36a55391745446421d4b1545ccc3fe2a8fa2f4b2664954a1134b4cc6d4622f4b2333b12a74cac076298b76f308e64cc5298b4b8ac6d3e22e94a546292a991175c9fe8da9576c1)
(br 121
(k 8 13 0xa599c542550250ca45089acfc894094b1b131113418dadc0e6b78d85bc6c5b92b55c56522365b95ecd8e91b21c20d5e2bc9fa2d56958891515698c6c66c7496a7b1152b149a888ade6e296a712aaf2de5214239a9caf12a11262adca7a592f16e52d2c52d662a8b8d9111173514256875174811cd2b291179aa749e895ac850cd6aa1d4a5a485092a99a5c6d46c12da9e91a628a121450b34336128b8cd8da366a2129724ccd0ca42a8e3a2373d0fa7da545ba8e2223288a5c4cd6ea352ae42dccf12988cfd164b8a53355e1cc66abc27a5d2244f538cf3990a548b733d9a8b0e6548cf2948966a6e36c9)
(k 9 15 0x26b17424ed39ae4578992b29531854a2b4139b144fcf645c994486b5288a9f44ca256e12aed224a55c840ca51127a848448ad84cd6920e68acd6668d10e928aca83159992522c4b8ba9444942555254f52a9960a8c3c5321d2b93c54a55897224c11834326a7689588a2b6331838a6425623634542551a4cb04e60a588a2b6305b889298aa54296324a61e3c5298aba44a6322962e4a61e8ab352628c84a4c568ff62a6422e84a366a3c63a890858e9da2a4a15b8a32551a1471d42533311d266a7a19d464a56e52531116f11428c95b2946c54254a312a51ca51a4cb048b9e2475fe1469ac5d190a378c56c6a52128c8a9254ad94884a4d722c6a578b3e662e4c50ea4c93352ba44cd4acd19e19c7f1dd4aa308d2643c54199a94a62aca72644c5492659a74a844f51a4c83bd0d569531898994529dd3d51974234992944d5415299b432985052aab19a424a74452a8d0954467a98a9299319114748bd04474ea265175054b490812969220465679573551a2426aa12a476a551a2a4c522276a55561b4a93143d9122fa5532234469db4b11a262ed12b4155d8e2a14645d2a8d13d6292a996082559aa32ac4f5daa9679ce36bb1164fca557894c544a5571b0ab9fa371162873088a5e5e935c88ca368accc52888a12af4aa0d8222c45c6cc52e48b8812866a14b1b2368aa0682af668c5264a518231652234a524d722945d8dcbc8b9115c884d0d561824996c22b4f989c65254c46a24a5935b1aa6738da5445d724d498a64cf29636cd5d852d051712e12f2755855a241fc6655a9636bb0cd9a9197689aa25314fe224651152ae42129523481948229028d11b84a56222324dc998dd048dc451752b0546fb)))
(br 139
(br 82
(k 9 15 0x10b46ca4a4af30f16991b23cf15188f12566c6c4950179bc55ec91a6478d31252791ea3a58519a73746e2ac10af7d9e61e7373c5a621f4b21c79b3556c5099b348778a36bb099d26320651dde247d2c4bc8fa5a1f2b0bb1b9287f21e4bd0f47cce02256455414753599bc42ec6dd2c310608fa0b1556314b9698835d8a119c45ba586404b951822d4ed3172a308f2e546c30d343946bba78579a633556c50852ada63ec558d63fb4d46b908b0be3fb4dd21f725404b951b0c494c5668d34387d2e546bb9c879abcd315eab03fb4d72a320210e83338672028733c7f51aed12810ab28cc32ee3230dd2146bb80845b0cbb11e20d768712623d56cd62874b0cab08343aec46e76a35caa412f92aeea249480cf6b212646d46619e73d8885ca4c5cbcc41aec328ea2ed063ba8c5db4c5191ec39a8932ec60976a311e4f63695b0c1be56d3a08f10f328cc32eec3015242929ec6cb9608ab28cc3172bb808d323e83aede3592869685cbcc46cfe45b0cbb9ec441068b2bd566998234c95a0ef12ad762ad1b61d04ba15e30616930f157bcc5c9f6a308f51b0c20ca35c9e2bb10210ebb5c81f90ebb78b4e9e156c5146b922a9691b202f12ae8228e220f133b4c7da8e6abb44a545c85ca4c93a0df62bcac93d6099a8b798b91821ad72fb081358ad64895609251e5731b51851ab4c514e6292a4e8538db05a69f)
(br 138
(k 9 14 0xf10c564a448d1823c58a1e6c5648c946a9c64982a32ac55a92524ed1826199a5fcd49a8cd41cbfa4ca51a19b250a37d9a7372931b64a84222bf55855afdda304bf4e51a1d5391f6519a7372b6a4ab31b3c592ad080abd923a4a36089799a9318664a9cab6289ea92ab0a366b24578cd47556c508d9cc43aad0a458a723a46a3d46c31635187166aed42810a1608a1619564ac5195e5dd3c60974245833540851b0469156cd08397f49398e920e95d869f29469410ba46cf622156bf0a126695bc692bb76a5441857b25e6314668e9282cd859f6af4985248d8dafd464f45653d8899a8eb145195b28ca59ce36bf559074ac2551b49146ab0ce52656f127a23a8da4c6d762acfb11a2ad424199c5fa7a839e617c9595a2c9587d256920fa4aa2ca19ec6d86a90ab1924dd82a37d878b14c1798f317e4458aab27a9289aafc46b0456b2692a38d8ad31451a3a8db05a69f)
(k 9 16 0x27c4183348545afc1658a4d59aaf49bec222c5558c532445b355ef311113ec96282eaad72d31f62051d4d64a284a974b0c3b45d973114a84994628d1b55afc51b24254cd4995609eab51ae451895ae52650c8324c78a36a346aec6497e3cc51aacd33ed733f9a8d3106192af49bec4f55988aac8e84caec46cf39eaae235b62a2417e2fd26519a61cca961895a66a1a4c50a04b1d3c49975772903c55e9328d725f9494b53d5dbb52a2bc296ed5c99213ec98da8c52d26bb0bf4fe36c31864c992d39287da4c0be5faa516c3142205322bcbf49aec2657627a4aa4d5ed362c1c1869d0fb768a364a7c5c93a2e5da64a064a32430d3b250a32fd1a28d9301046b0cbb97846c6c7f2ed7e11aab66ae4ad26611a489ce862b54615e8d85846d1aa961ba66a1bc2e4ab2ecc339a0439a345c9765d1464b432c95762ec734b4a8c95f6ed13d7dc441613c5d343399460b9a19ce162c6af0e71b7d8a1974752057611ab961cd52acf09d8e93228cad1a75d648e60e6a34087da8cd31a6ad4f8e928469a7c808d31131b74a8c29de629da62e5865f8d346d469d1a626e8da597628cd34fab66a1768127d8a495090bb28d0214628cb74b49c2ba12bb498fb22cd31f6799a6931f6a309347e929eaecba212932b29ea4a991264f4e9579465ca349e925a08b93c8a346a04e72912b15e519774117651995021772b4046991b74c242bde6699860c72b5dae51b3508dbec46aee7a80c452ac1)))
(br 84
(k 9 14 0x454cf294cf1f2028fb0c28d11456022e4c38fbcc799019982ad5ee9768e917f0145c2c67a622fccd9382fe025ccce2201451ebf99a2c27aa7a3e66af8abec5c97622b492e54628cbb538a37685cb3d8617eab043956cd9e8cda4c545ca942e69288b3df6176ab17e5dc545da942e5024cc46bb45c8ca81b09e2cf08faad4a1036127af167b0dd22eca712f5d92f67bec4a867ae51ac398c6c14a4aae5da10f3d1dcbf2245c8c7430a11c57e629375c94e661f48919e25556a08954cafc5695529632c90a599895295dab95188cc3d1f0ed5052983a2c8c8a5b289aa82e941c509e288cf45b683194c4bb1b618c34444c88b28e6661c6c2acc34a8c314ab95189b132ab66c7c97c05e62745290aed0bf4e957414a4a08c32fc5fa8e5219af317ea355c545f92a628cd9b89799ac5408bf0f399b15564bccd1fc55926af19aa35cc444d8bf19ecd558c526cab31867a2c33d16cd798cf1312e9fd8629c7f156bf324b951c6df73f21e252314954cb352613357b34bf0af46d9a5fa6c5798a2e52a22a88abd9a937d92926311294769d2b921e9f91622a8593f88bed5e18c8b15e4fd173322a738db340889c62a8b99844666fb2aea39477d9db1539afd5609357b14b914a5ca542ae7e45488cfd164a515173115788f27c57a6c989cc112b79f91e15d5e4fa2e36cd798af22c508579c58a5ca4c3b5113182fcc5322244ca223b62a7355888cc476c5419caf94c1d262654a951723fc3b60eb9319314c88b1117d9163b62a7355afc8e9322e5157683ed24952e54ae95d91b06787a4c3c4b99f90f4653a971423c51b62a2c398fe45499c1d16bf052c6e821c6520be9905f295336312e7188a548a8713c455ae63a26c8a94aab262a492a4d4e28b8dba5872b)
(k 9 15 0x78860b0dff0f10715ec139855bfd12304bb1b262838f360c2c858ff5d95642d0f46da646d86a51822e5561e6c14558614f31262bf08b98b0c558a70e6ab5d91557b3461ae430d72c14685d8c16991b619d45d8672e5a661aac859318dbcd4b350935d89330e1e176579867519a60a362a4550715ec118299024edac1578314cf31455567503da3f315d9075f88aa0ebb2bd9a0aabb2bd821867dc1c85b05728d398bf3cc3055e9315e5cb4c284b93192630532bb21e8fa2a25d8a5c9155faacbb290e64550b2ad7e4c452c3c9794b1b085ac6a139c1c1428d9490f78c55762628a9ccb90bb508ff23d4a7522a10738a849d39ca487a2aab61bb44d8af15ebf3ed262640e7312e51a630991e82eb047f9e2752d8c11d51a935d9312447dae45d97e8915e5da4c314b923617e66bf989cd5615eab15ec1334b9798194bac12e479a94398e2ab61c443352646caf2224ab149e81d526a52568288b04b90ed444e6bf7d888a54889da4751157b348e85789739a54cd88b1422315998ed454e6bf558314b988cf415e55b14b988a5414952cdcb98e8ad314952e622cd79860c7422a7d296233d2544561660ba5a64942add292c2c449431b0fb51851bec22d0e669a651c6d5ac91d20e3494dd5a4a8ad92a1612a74c2c4abfc5683ad2d594a90949452a9dd31b6989512a7312780a745095a234ad2867a2854b5652b1b79b043359e33d5e3c444aac294ad92945461da6795e425334baae161829512a66c6c8fa5619b2784a5c4959aaf2363351b84a8de624f0b4451b236a37dae42668b2228aa8df604ac545cb3d56731314555607164c959ea38dafe6a9f)))))))
(br 118
(br 131
(br 104
(k 8 12 0x22eaf222216328d8af1625c90b57a369511e8d972a5968bd043aa666bf15e8324e2afb0872de4a4649d96f259988b17278cec5c8af0f6bf78d2e5a2dc5bca62a4a45c90b191625f88ca95732d253157d892ac44664a52ae423a949c67eb78da8c0e3194b5155184193f0b5e9432350b11951a948cd943d90b498793353e51c957246529474519293c52b2d04fcce1725078a7d53155fbac23e5644c589532b3ed2e2669f9ac94bed460a938a1f2b2b6438e210b194eccd161628f0e952867ba5528b11e2367e67a8e36c3)
(k 9 16 0x324b92328aa5212aa30e243a528b8db0c12d5cc451916b291497f9e3159984a5467122a94a1e36bb222294858c8c3504a4bfc142a32fec3298abec5c87893b558ca522763aeb0b122abf2e5f61e2ad2d4b116a5bb3478afc498c6b97582e4e618caf8ea949cd7eeb085a2d7e5ca4c8d9d64b97e588735aa6c879164b5154bb0c569362652925278c4433d3715b18ff1254c99e44526f112646d254554230d6b29388ff85aed2a54c9ebc475976b915a2b4b95a91b17661a662ecc38dd552b29186898f14a9d224cbb5ccb45c9d644cc38dc748d949788a117649ab6531554cac8c8a9ccd3f5788ac2c113492b4851c667194590b08c9c494a5525a9c6d362745692a928634f92544d6e24b534dc6c85a8641ae45795254d361c4b95bca5d612a464e33f1d22455a2569b4a8a916a9925495a6ce32908cd26464ed234cd3f41bfd7614a25c8b4ec642c61e0e32b5da6c556328aaa586bd0af2fd1622c45616af4984aad48a95a5ab24bd24ab9083409525e972af758b52fc1c6365ca7c1925abc492ae5d611a38ad517491d250a4a6492524acd589155f8a15a9192d5255ca043ad1b92a5aa192d4551a951f625a9ea54b98d8255933d455d6a9519252a2a190e29ea4c56c69524a5a896d253f545434a9c438a4a2a2a198c57943679cc294fe50d9ea34ac6c4a84ce92a98a8254fe8715a509c64af114a92843ad5524952ab95dc5c848c92de662fcbd2bc2c4af46953337d8a91f73f0b745ccc10b3d508a94ac3d8642487a12ad1515b61e143aac8e129549407196d4646ff0932caaaccd235692d2aa969c496aa4175261c4e72b0879e9494c65b234a8b792bc576f9))
(br 124
(k 9 13 0x4854268c3c1a244a8d5617ea10ee558f631a25d71304a64e156bf84c4d461e25189113a8955c4c2ac9e27cbd42c25d623a949e3171df095dab443d6e45e6247d1722ab7688bb43d1709bbac7faed623ed1f51c555b391137d84daf4bf75857a5489a955569890a955521e84a55764251717f1f0a15dbbcfb1424d512688a1345624d5274557f135190943c459a64f50a1128b2f54b130c668c556e0a926a8b64ccd27226fb1264551626b1342489c551e19f354e889c742deab1578bac8a89ac3c98c75157f898c5d1578aed5b2f0ab1a6c3528559f6cd0fb5791351855b34f175afc28d52c30338f72b559e2bb4a86197649c5d99b091de93cb5569598849e267d8ab226f175afc7d9314f6662aa7195955455e2bb568b145c8997e9905fcadd64cdf68f0a5619a7370ea8a9334552d49d2a1a6c32dd4aab68c44758eb2ec56aacc30eb78a8e4e2f4bb778eb5b92748da624e4c9275696eeb26693b0c24eab3c52a3c55abb14a58b4e22064a8e4efb27e778ab93aec51bac0f14a92150aed3251b4e2e0f15f8ef8aa8c558bf4ea2a1fc6897eb7788ef2dd5f4b16e30ccf3bc55add463bc55add5f3317a52c9d5fa6a15f4b253153c56eeb11e28cb0a153a558ab90850a3cab8a85191ec30ee68adde2d316e3c546558b72ada60633dbc4ab578b728c2fd46472825beb25d1325e8a367957654ec9e2725)
(br 125
(br 136
(k 8 12 0x14f3d4644392614b6151ae4172eb5f86697f192b43ad7e66ae55228647ccc9492d4fd72eb1725d99e2a2cf61c6d2b2b15e519761533f8a8a997339232929255ccfdd619a255773d8dc5c26d6a2c44fccf8daa48da6d2a2c44da964b21057a8d1b5c850ca34a95aab2e42629931899399471b5dbbc9ba823d8cf90a2a2e43dabc8b156254cd5ca8e7e08f54a2c8588aa3d52af17e5ca8e6611e55ac4429478a92d287334fd2abf14147a7224c5499aa39f866d0e5ab9758a926c559464dac428eaab90fe51b0e36d1)
(k 9 16 0x1170588871d6759aae66693c640d175ac6322a4d10ff779a2b18a8eb294919a222f61242ff22eb95287fc84d13bd0a48d3f3acff9ac644f89fc655246499ab47fb35de0e2ab30da31551ce4939d627e8b15abb3ac75a8e2e2c4548bb779a25ca94689de9fa142e4ff9f8b975cd43457228caf938b92f428d72d11465dbbe66ad8ccbc579215d9d62ae4e1deaf3ad27898af2ee160e24faf467afc455deaf22b2709cae62eeb4785da94cf1763dc9c4a52a11eaf5ec549a9352a2958b9155ebad5a04aabc9f1d6bf55c845dbbc2e54a102bb15ac91024fae5d71751c944f93f578b52f4b919e4d4a95ea9ce64951515ab50719aa32bd13118d135a91318ca915a42c657aa71de33ce689abd1622a9aa4277b242655ecd33c3acc62be462627149466a149939af53615c66b3c68a4a9b8b1334e25cccc5e99a4553f0955e97266bfccf338b9334cf7598c15b45bfccf2be6a3fe4277c4c9292a7f9de6699e33532735593f12b3127e778a167c94548a75e9df1913d26d2a25448d433bc9b4acc6420e2ef50d2392a648a8bd3bd4a10ebd2544bcc6ef67ab5760cf39af439a2ad119e9085d94f195493114f190e24dc957a68a158617253c6494956226662e53f35296979312a3199fc8498844a9e7a3aca592c5c2ec52ac4af12392a659a0f652c6572ef2aa30e6a22f21528c38ab45471b))
(br 133
(br 116
(k 8 14 0x5eabcd39ac241573557c745d972465215ea5c22e2bda2224bb5e9df330815e88368a2f398c899bbd170ab5bb463a43d170ab46d76ef08344e82bd1262751b22c9cabd562728f2ada6d19284cadc41af492a367faec19caf9288b25c77aeceeab90a9411ebd0bd478ff5b8ab5fa2e662e64e2d439af43fe6627c5cbbce6ab8d8b505ac85fe9513346dfebd2668dbbd7624a52b44bb08f4fad5a7310bd1094957b0f09f3bd7b1b4d84caa48d9354c52b7faf577231a62bc23d3e0ead15bb4e6e2ee363bc2559ad11a25489f5a89aabd9a5f9845b9176697e8d2669b93313ed3a3c455715)
(k 9 14 0x2ed0f232eb0f65d8bd75c242ecd33ac688ab5e89f69c55633912d1572152a62485d63bd15256455de08355a951568b342ac55a0d4a8a9156885296aab98c8672b7242324b93349aaf4d107334d3f1714227ce20d355976b2a652b219885ccd42ac9f9ab341365593e8538c86320995a8a9b357b312629bc8c095a98b5a1cc4e6ab23298aeddf1b12a4c8bb5c8ad2e498a2a9555a42236ab1722369598aedde2dcbf2e45ca1c2956e3ad7e991623a898bad2a11e41adc66a2c24e898988366abd4a1a72b163318aaada3111562ae4e4cc779a2730b12a6bd39a6e36255172f42849555bbd76254d122ead08f558851b53ebd6991b34cbb9189508d9a6d15ba848d91eb11174a847b4da2ad11ebd016e8bb3b45214ae662fcaf898ad255a6ab8a82431b5ea6c2e490af43456ecd8790f459172f419a835bb455eab11b23cab68856a7c3293ab72ac8f5eb4c46cab9085091b4aa644aab62e1e490c6c56aad7a46cab77aed4a172ab1762657e04d9ccd34ca7d6f2115e5d97234d5b1708ba7c47aad7211eab26e196a6995fb444f8bf17e4dabc9f4c9612e454e429b1565c8714eafd6e156d30bb27cab3c95e69d2c45afd1356af5d725))
(br 127
(k 9 15 0x1870f1dea30a52a458b44a36188abbd2b0a32f64695c65761153ec842964258b4477a32a31464ec5e9df1558ab5a7391de2328aa2ca3257292f586254bd0bd91c64ef131266424661f2b5d89513b2469b2ee32a908793b8aa3c10a8aa84a59d9ec89a2d6ed126223289a248ca628aa3d6e25cbb11589a2c9b56af45696a5e88ca2aad5dbbda72f09a92154852add173325690c3c3be5a90a8e2617a226a32268b908bd84d2c22e573f08e9c5219588d1a2712a556156a951856d2b4dd531d2431345ccd86242475df332423bcb999a322961f2b090a5a84a6d354657a14b1954c8d76e92624c45d9b63250c61a86255a73108b5388545553199f88ac4ce917248d761568961c6466850d3155a8d729f11311345a9e3210a8acc51e34c98aed5a1366d08b619568974af66a2863a444c4e6aab1564f96ed313d10ab18c8859889aa16264745395654cd5d2c3688528a99fa9ca9c7c2ac2ad52132895ba2e7b1314e146a79f913176a752c64618595354daf4e230cab28c29499448c32d5428b8988552c3184494a8b186855e933535385da64a8a6c619e3350bb4cb4d2b319086688c9b57a2a4488634a952675caac14ebd0ce96a566252aec475190bda9c854a3448b23285116e99f8a52849a94a42b444286d38af49598b0e560bd39aac2b56a465314f57a27a0da4aa6662b52624ee7abd4d9312b436af556d327a254a1989190899ead4b16683a956891eca55ca8c242a59e93f8c895095abc849989b699467198aeddf1b)
(k 9 15 0x49519232b70eb2ee4b1727a5693d4d44cc86361565c8a1d544c8f73d5dcae220cf2ad72eb09b4c8eb1d71756aee4a9508aab51315b199789ad545690b3d10a9ac66361732b0b51769595cf458c6622a90466361c64aab5c92522b135b829d0b1b24a14a8b89add86d104ab34a1ae4d33ac9883dba59a146569d266d0ceb5caac2e5d2cf8d9111359885593e858cc6c1358db3d235093a46d132369f5aba4888142c39a933318d8558ab69ad446d6a47d56c3236bb74a564219e5d9a60959ea325ca8c2ecd34aab5d72f19e559767589ead5a71122a214ad9a8ab2eca306da8b4d2b1b19e2e4cf8d84d59f1b55898a7b1b1498aaada6e98b889bac48d3575ab4699d62544acc532172eb11ed356cbc5c89fa244db3c5690aeb9e85ba24952145952a9926aad9891510a2455b358cc6c50c8ca2444cd44bc4d5626b231534fd355392b1b5d8a722691a5c0ff134b9129526d86e95e85c9d29711950972569d2cf0b72d5d26794b296971ed723a424e89519354452eb933d571317a5a8974555a888296ab449372ae2ab574b4c136b5285a6156699b45ea64335473f3d89a8af1cd72ab16e4f5354fc4ccc59aa32629e93d4c57ad34481cd6aab09b98856a649b9eaec508ad4c419a8144cf56aa367889aac99aec449199a8e9465024aa8c224952b4a1a08e910e5da845eab696d38ac6ddf09))))))
(br 138
(br 94
(br 141
(k 9 14 0x26c2566a688895b891a830b13ed345c11b1345cd55a09bb1aec89aac22495344a0ab6b62249526c3ea3cada5b4ddf090bf2be2626da7071350ea5bbbe924d426d9a5bbbe7a29cb708b9aab49a9929598a4a2829abbc58d263222f25296ef85bcc8994b98a3227c586268b9e8c3136d34c5199f8998ad3447189aac99aec4793e2b4958489b12a3ca7da2d3182c3a4899aec4f96a52e122969f14938a6da2d377bfc21682568bf0e6af0e69f1e661a3e4e4a44f88b8b9599fd058a14e4d91e4f8cd14f1345a574719aaacfe3222c8994e892548ca6244ec216248d25314a858cc69568a3c344e6898cd799c4464d13a8a744c7113e5fb14953451685226a589fcf453bcca3c4d16ad9a8af0e6ab15e39a6c58ce6bb77bec44e329e8754f44a9a21c632cd11e2dea745c4ec22833d26e4ded3311139c91394913a094198d869650525276a0845986bf3366b3104a94e4dcfe529a9253bcbf44d07a0d8412a53cc5619a84da7c4dafc8ebbe833dab898a7a87252a0a5429d1629c8f61c4c44c5056ea74492a2827d9287793747a6da214f1938b340e29f1fead216b74584aa147da4a689c4b74dafeaa182a73bc950cd539de4acc47792a4ece3252c230c459dea798b16b303)
(br 127
(k 7 13 0x2c6069b08b89aac58aec899a226c9758b4c5d85888b68a6da72f22644c9b81844b35761c47d10613d99a2e2635a2489ab41166b5293ed169899aec3454a5691ed397adc89a327d86886b4a917354658627cad0ad458b12b52f2f698a708722d5a8d3ed76c108b7d88b618fb30c418a945ccd76147858aaa2e6622e9721133346164cd764d894ccd17491364f48d458bb10a8b99cfda707)
(k 9 16 0x7ca0ec320224a68cac38a03137ca0ed310169852d5f134bd173e48b89b2be5e89c04b614e8b13649e561ee96af25ed338bcc4ad5e15ef3938972bc2a5e64d4e28b99bec22cfb9994f9a81c5167dccc1a73138cae8e26b4f52e2f031257d88b49606092a627945d2c57917130fa14c7da0ac5e626292d2d1369c2c2068b34c53b0d82282858cd4dc0c406268193626ce6eb07d4fb4d6e216fb1f27db0c273137ca16d305ba6b3d45845a16c19c90b1193e51669cec609a74192c0d1f37099abdf6232a716a9b819a63aca908d5d88b75a9c8587d05748902bf81a6d6e29c3ee327d08334dde7d8b529e569514ed1608fb34c4e60669a3d5a2a49512516a7181a6c419523152e42cd34a8b71c5368109b9d8a3c0df68f83ca408b89b14d17c91380889be55a3ed0b10b45c4cd30fb3150b45838c4d5e24f0169a3c7c88b899a6b79287126ca0b1434c84a5c8ba4ab458893bbd1fa0a433d0715889b9091f49d0ba0c942068242d622be4289c6427e9734cd60476991f77a249b4ac044f4ba404aca058a26d2a2133d212812332124442a73312722ec05123bd4f13153eb31719b3538df4898ef34c1848b85cac95a169b4a845a54409e58a22c9129457916810af22e263ca3c44cef85adc2066a1e6b21de972bc89a2c91a0975120b685a5c44d228b5683ecb54b6b31715e6992b4fd17472428999b3538d85e6ab)))
(br 102
(br 85
(k 8 12 0x569a288919232a909aa2e26d18dbfc2a42066ad1518a32c64a0a958c5c11eb168d048995a17ea92549fb4547358d88b2a429f354793551a544cd1e133a79c45faa546d188bec2dda216e9111671568ad1a2eb4ac5195a26da262bee22f91252bd4227e6723caf6288f26a45cabcae16a10e2c50a562a16ad4587322c7da2e0c21c5171195abc27a8d88888cad02b54a91316b1f071256232b088abd8afb549112c271116ad2568b838abdf64ac7dccd16c57c890a570b3e422d8a7495b3516a4a895568af2568b62c453ef3)
(br 127
(k 7 11 0x68adc1a3294f56e465134f55a88c0c88a0e8dbec83845a9440e324cddea75b85296249bbd5abb1213e6721619ac6d074452a4d464aa5422549f2367daa55a1762c5f739252aa91d504b19e8a1a4c6dde2364fdf6a91f652636ef2c2abc0e32a3)
(br 141
(k 9 14 0x117758d145d47071635d8752dc2ed428d11d5aa04a4a6a688a134502b151891a6e16ef1598885399e8b2469b548b16894177a2e4fcd10af2fe9211e63ad8811022052b352a6b317176578875894145c8752bbd46fb24a236922054628c4451a52abd2a2265ba2c4fe627da8c9586f19f3f7da6d5223f3527aa4a4aadc5c4acad3e0a54d8b0cd51d50546b5102129b0a04949619aa851a52abca0adc5095a4f54152536b177bcc1113e942b516a8f14a88ab431622468c552992a70d60e2a967a16bf08923ca52ba164fcef53add1651c2d51a529636f05a96273ab93149537b7a7c2de6eabafc5b8b72c6aeef0e22fccf3f4d8b714a58a3c2d51935a7c4091746844902c90e28d35afc4f96253bbca5a260c92c4e33116b135493d4fdde4fd4726b578cb3d462768bd8d471294f451d05de11651ad59f570a32dc88a34b13891943cfd7703)
(k 9 13 0x3e47cbac95899cd51168925779117cbec3ec5ba2c9ecae2216b2b3a66b030a915e5aa5622505de3ac8b14753e232b8188b1f6af0718888b2bd02b59a852dde7dc9c2555e2bcfa7d8b71c5172b7cbcc8588b97ed112645ab4b77584d86715e8f49ab443858bbe2e3be4a2bc2b6bf3f07f52b4622a37d8479464ed6f4112622c9b478755b89b2129fbed471108b10951a057e42c9aa168b88ba6073714b778ad16ed17c8ef12b56be5762ec1633949846abdd20b12a4ad99a4c91a6d6eef8582a454ade5668a2f0775826d628f102a3068a6ca340adc2b5761252d5933b519254d83e9a28b2b4a324a9b5bc1cac895b148496b3116ed1a3c44568a12d51a29cd108b68ab445ad56ee981851936b5092c0c4dbbd42b1077ce477d85422051114288a358a25458bbe4a14f4aa048b94f77a35d2af09b2d5d21f29b62adc5787f25caf4983bcea64abd034d8952a443bbd460779d5527cadc50a6a53e16c945ab5e729))))
(br 86
(br 85
(k 7 12 0x87aec468799e54ac52fc7d9e624c7da8cd33ce2e951f67f84d516bf116c5888ff3ed46445e60a33a622b569a7c46d463cc2951713628b728d761e43da36bb2821b622b569bbc3a56a1d63a21c9722c9334c3bdf6a3888b752962d11d62edf611688a4abb0fb22d0e3cb14b7999253ac7797efb518315173989889a2de6f9)
(br 120
(k 7 12 0x24c43a3422d92f311a64b4c12abb4694a588bb34cf3888d313669952f364cac57888b1516315d60a983b254641cc520e41d1aa95d822d7664c1da71708d87199bfd76ef0d35b8b752b446491713d16f4189a2cd127b111922958a5bc95d622e48c9ecce231f04f4c652a9d1788cac99a47255d8eb226af0719592f52e268b0af378af538aca7b2b25f1345b25e6f9)
(br 127
(k 8 13 0x324bf0c98dc4c9b0d13be1625c8b7da4c7d89f05ccc7317db255230460a2c64982fb7c8087a09d4634a6931b2be94a66fb77a8c2250e518fb4987da4c8886343a367e18cfb7c8338f631c6d0b0ea5883351851962511d526292a34f4b70e28d31ccddebb12a58a762d44d8b7325173f54888a7c49916226758ea22b708522d6ea52c5a218c55535525418da227511a2ed632977b4c628c9476725ac99c2e221a253cfc51d2c345365dd5e362ec8b116a3192345633927a849a228d3d53c6e320a36096e7b22c18d461bd629eaec46d765b9629b7788b0936087b69846b04b716e29d52c945ce421cc9458c951c6e2703)
(br 141
(k 8 14 0x345170a334e2e34ca368c1c4a51132516918c95192951e5611a26ca33aaa49f17e4fd4764a2e6a56c27e6a54a8e2e294b168bec524a562885d6592304cf3240fec9518a769c5d2a1496098b1718a22d83354f8c533cb70a322e62c954bcc27eaba2cb79e8b72225d13e5b9d488828d16c1292bb9aa3426a9f5189f69976b18488b26cbb858af14a8b26c2c4a560a8c18d46bb7dbbc0b7459464d9d415347b6a92256aa8d9484d92ab112ac90954f9dea5a089b2ec51d1b6104690eb55d8b551862a34c945d5e6a071b6cc53d1364f94a46d2485993412265f8ef51d563a27a2c6c27f146cf1463bd3617e8d294c945d2c3a91a146a92559225451b454b550b529d76254a914ad1518ef4d8c910e64cfc52bbc9aafd17573294b0a5a091752e6a88cdc3051a3054a5b96267d1c8896e528d14d888b3c8751d5d1f03)
(k 9 15 0x24ddf0b0cf9a8a38b8c1779a2fb1115b99e62bcc6085b89360d05355891728e9ecac849173388c0c3064a40d131d64960717182cf3ccb626b0325eeb43be47789312a5489518dde68a8df6126eb2126797e116c14e6261fc3f9dec17da8df217e9318a9b19c445414993617f1150516b70af9fd9224c8d5f88b18c8760a8e0642c8491624ca344dd6f92262bd26125445f22be2ec91f22951177b0546fb0b730428d82a5a088b08b5f8a322d82e99a846b05f217f0930460a8cd31629b16a2896e528b73aa2e230347cdc26aa37d898a4ac979883bec4595e69bcc7d8a5b4de7174a87f26cd328c5b92b44d928b0a32ed1a22d9228d26fb548d3146fb689131826296ef311649982588a35dbec2dd164d8c549855d27335dc2dde2fc9ca46c10bf51bec226a322d8222d8a5bbcc468a37da4abb7c8f3162499925bc944696ee90c92debf4112b7996d8389333cc95189724c6f1a27f58a26345d34717e74845adcc95a90958e4623673550bf26ac1325460cf2b49849afc4dd7eb72265192b5fb251612ac94d87d11a8b29cb5495775713617e8b498c924cf629cef33de64d4ef51836a4c9b1923a91a8b5bd2e0614979a3452531495e6c904994707495f633c45b25e69515e4d94669895a6289b2516a91a624ca37db4497a4a52e262bcbb28c62c95f630457b14b779be4304b745885add264d9a64acd3127332670b5dbbcae182f90ef49c2c898609a2af498d122ec951bec458ef25c64abca31928b2e8a95abcc549a277b4c24c8b5f868952d3292a0a968b5b846b04b71821467d68ac672116751828d5ac0d1f29)))))
(br 98
(br 70
(k 9 13 0x57ca4ab46df7112530705a871579836d9488b88bcc46df612b11798fb1fec104f56ad37f9f71b15e3ed01a591b236fb9ebce6a9f1f64048dbee222528dbed8210ebb1762bdd69315ed330e0e1574b1573d27a9f0ab9e894bed07406968b1014c66a29f0794855a373d88a55e7171e620d371e6a78889f6091b41cf323b3d3c83fd4f1b306262d4c3253071319aa52f30bb2966a94b0429eda236f39ec452a41d111f661a2f1b5fc0c34c7dc4d562ac53917295b827da65dcd43ed5f29608af14f1b15e21d1345aad1d14e1f713578fb2268b55ca5e640c29e3655bcc69cbc22d562d49ea9da6870ab968fb4483dbed0315622e36f39ea5622ef08b94913559234cc539168bc0c53a2e43b4cfb2664cc87698438f73f4cdf6ab888b72fcd31febb1139cbed8209595abc2268b5392b44d5f2908b34d4e44d5ef10f227b176989ec5d33579334ad1345aade6f9)
(k 9 16 0xf92943e64ab71194c54a7c892be5e24944c5425d94bcc5b8b5258f37d8b73045495ef3ae82a6674f51c4a9392073740df4539524f976222bc79aa479a7c26ceb31a5279addf22dcc11e2f32363cde3591559ba73111373fd823c5e75d529f4788d322ec31f6ab2e98213e1431b5395e55975e611ea91565a8ab3cde29508f43a046892a29ca92ed0e1865b98d1711e8712af3409f469a067d8a96191b1175ac0cd34f8a71e22049512a7d5aa7de60ef8dbfc8d91b3dbec448af4abcd565d8883d8bb3ed0e23caccacfb55c4455adc888b729de2f30a73d8eb34cc3479822856e2bc57bc5e65d0f62a4af4798205d78abde61367598cf35b9f5f246c4793e4aa2f071526989f29caf7dc4422f1b53bcc2bcb7758f92a51761854bfc54c1da622ea7799759246c95a36ab0ab4595e69a2245e0e1df1b7f91b446068f1039d956b713b45c45d17033ee6e11745c0e36c1116222af1f288a2d5606daca848bcc456516c1117118dbcd4b3d1a21f53e27c47aa50e2ecaf2d43d9e6ab4a869a7c6984066ad347887255e6a9648839079c8ef3464a8f0ab68adc4c63655917495e2f313e779a20f6ab11e22d56f34a8689ec999e63bda68f43c4413ef38d9fec152cb431a5225255be5039c877bfc30c8b89a622dca568c0e3645c909a2ff14254ca60e1037fa36631fe90885a2d7eab888a105d50a4c34da245a2ea520669a7d820ba89a84a920e2be268116e2a488a2d4a0fab54fc6c3e67a2a4ef1de8b89aade71d))
(br 90
(br 142
(k 8 12 0x1fe85846afca35485f8a989c6e0628dde1363cd6e8b14e4d96e7fc0c5ba36838632ae22a916e46d46ef9ea248d8755b9e63c4ff3cd070efa0a631b4285d20f1328c818d37fcf6723fc69a7d82a108b4fd528b9de8387127ef179869bfc9f608798f39faa44f5e6ef40e23010a72956e1ec85a2281a3dd6206b74d88f2228da7c29d164f51eb76993d1139cadc9e81e51f3d69c45562369f2ac46dde81a0e690e2699de46c80ced295b956811de4d8ef448f13ea9546d1)
(br 70
(k 8 13 0x539464c4518839f6a398c455226a60847b4d3788cf606046e7aa360cd45191b2ec519e655b4e7b1177a243c63679a0e1fe81c6c84bcc9895f34e5307b087d8c320679a0f293ed249a9359ec248185fc0e362fdfe34e0f31608999cc8b9dea330c3be7e45e9eaec0c3ed03af8ef40d0e23c9ba36a38b9562370979cf6229516e60917648cf2c31714b3912ac111284bce6a08954a8cbf156950ef55d6420512a50fb40e6e7f9f6230108f60a02788a908f2fe37030ab69bbd6223d1b2ac8b94777cb44f8c334d5246e061b5df3d8890b40c306067998640d0b12b81d85a68f1a64ac8926c4d94645afe06305e71b1091130169aacf19a8bf41c95a0e9511e83847b4d365fc0e52e9)
(br 150
(k 7 11 0xab294808b1748479feb12369ba2f113ea7c3fe220fb5197f11989350ab9fc44c98092341c3ebcc83ac5d2a922e95a6a4d479cacba3a4c1088cae3655bcc8595610f959fd868f5892946cff64a545184acfad34f84daeca33cd6e3cc44b4d5626ca0a027d0d388a254aef0f646d463ec3ec6c999a68f4f96e1a50955869c1c4cd1e2369ca227d51bed6228c4dc6c7da163ed4669a3c69a2651aad4ad1)
(k 9 16 0x344f3078bcd622de5325055a5662566021a6ff1a6ab68c441a5e67893710ef158879bc54ae904da16a11dec18d9e22571b4bc09b8dd26073b272ff1033bc495e72b8d9e3595889c9e62551385a042557628d524ac74c0c74b4536b11521d28b26e0626ca368ade52051b05a34118274a4ab11e6345822dc589830b92860c0dd3290d377879cad2974a0242c77d1c78cfe4b11ae9f480850823d5709689763612a50975e6608a907d4593e5484dc0da2b711b40ca33cd3e5b956ef08b0a3459deab44822c7b619b52b350b7448f32025393ed31a6798af51bbcfa811a23450221d092127f4a843a3c69081a2cbb28d9e22d867d549033ccbb236a307d8191b519e69f14679aadde1a31b2ac409522ada28f08d902f357d3e7d69976221e2e90d14d92b111d335042b454e1a24fa1484a05420fb9a96ea12121178dc254655b451e2ec46cfe0ff1b47b0c45e3683b4cab212779a6f34a97426c4fb4e066884399ea326dde15e34d4e79a543bd463fda69f0d1519868f2e9f56228cf334c54a2e8f26c89075946619e7113066a3cc79b0ca3146a91fe839e6d32ea559214661b3d173cc619d630c928d188a8df650426c8bb1c460737077b3c564fa61c5df627c88bbde627c9aa2ca9344509a25d16256542689b47498258e2234cefa09f6071b04ce22a93be020a388beda2ab10334e22116d11a681a167626ca307d54aec8da0e34622d34381b5a6d155bfd4b3d))))
(k 9 16 0xf31e69b0ef40cfa68a8c46c8f4a8549f28f0a37d8a979c6cf157b2481845a1cab8888913d449338084cd172183bfc3ea2e7785894244cf6071b428ef10245d530124a9b23678a02778ff236ef7da2441e360ff1b7da542a62e77821e7ea940c88bbdfe45c8cc0c8ca9292bbe367d5184f6071b1113ea3af174aec3450369921558ff3c48d9564647f9573d45a2419f038da847f9e24f636d142846cfe688d37ccac3ed1b3fc5c699378dc0c4d93d40e321d488aada68b4783a99f0324a80c5c3fc8b9fd1219e671fcfaa90fe6789ac051e22e8f1fd1240c3f9d480c5c81b3cfa8b25a5599e2367f20e8da3e2e9508f2367f8b8f146d9e23d56d151823d17171e211647c5e37070fe4594634d1e8dc0dd245cf922c4a88f518f969916ab08b548449114a9fe2e4f51927f2b81c6c478fe1a7257c83fa249b20d524048947450d742f91e679474fcfe7d0fa8d45bc5e6c31e2445fe27c418ff3a5a6a92367fc0e7615277cb47fa8234e227d0ef48542809d31d3a8ef3e4819df1b11d909f2f179834d4e92be4ef0ca2427ccf5128b55888c0cf13fc3e85d444e98e9d422e063a51b3c49ebfda640d473b0af14e8b8988f22da622546ab68adc4ae2e898f9698f945df645c9334e16116c31a26184f64a9528444cb645b45a6f942c22e652049f3bcd124d5e2268f459273444467ab09a2ef51bec22d6e131519949ac651a5053521d172af3b9ec0e6e22c50a7c8c91e22d4228c5ba2cfb03142445595044aeb2a0d24faef25a25af3958fb40e7a83a548188b1fd8623c9f69896a54819de7d51b46361df0108746a848c8a0c66067c880d3c21e8319779f440d0b146ef34e9e83a542ab11698758eb45fec1))))))
(br 142
(br 98
(k 9 16 0x46cd32668d8c32ec55c6e569fa42a90c30e6ab8d92f44d2169b448d855c6da61572185bbc5389f5a99a242c119b3f133517f83354e4f5de89a66370304f94e5b8a545bbe3627c9fc6e06256689df1b899372e452cd499a36a940c4fd164fd5656e36d166bcc2e606156f3156991fec1689331334595ef31de548bd7faec4dda2eb9784e956d10b7305a333083a3d7303898eb1565d9d63ae5eb7137458ff3b9373fda2c120661972136d32edff07909234fc61c9c60cccbb0ab689072657aeb18283c0d7f0118622f254bc68c4d076992522e4bd1713758399264dd0d072263c8bd4ed7f258187591635cf50341c26e5f0144de621f4324e8bc943366711266404f266bcc999114484595e4ea346993a57a867313117758a5c5c3c99b27799172628090179a4a791118fb366611144ccc34c9d2bc8b9989d34c68abc8ba5ce6277d558a72fcbb1d69d25e60a0e79a34c30699772f4c84dc0cd330cbb83840d3aa72bc66a26ab7998281266758eb9ca0683d1c14e5f93b031d669a272f4c83893b035689597f0344d8244c9593b038386b2067944c68b35e6930ad818999d72f2fc22e721fc8b81c4ce220e89a56990baa190887a6675c4c95a4b034eade522261e4cd7995f3312b27cab7998727182157138893379b4c50e66112569a2af9c8b726c3cb4492afe0215e69ce49fa7253bce2eeb9b8c318691aec8898244c83a5f4b4cb4c5d9a689c3c6989099b115589ec4480cbd773312b26e8614f2b2571388c0dfef9)
(br 90
(br 128
(k 9 14 0x69aac378c12dcfe20f21345fe41d03478c13ad4e8b11645c45e668b619d63bca95d9171563c516d11a645c0e261fe8b0ab5bd0c459772f156458ab22e7a27e8b68bcc4597707909743bd179993f446468389b9e33f4cc4b8eb4f95727798f33c46084dbad3f79a0e9d8189d2e49f94b2ae7a27c972ada24fd36f341e4241d1720ebd13a4b95678b4483c0e26136f330c3bd325caec9b879bc5a2eb979ac26de6698f3227074584cd3f45bccbb0c179a0ed38b8bb34c48da6f3778d33ac4f8f355c9c798f341cc1699d67368879cfceb41c2354e4793eb9819e42657617b373c5d64cd863acc141cb91325bbc606bf0f3176a541c78a2e2e0e2eb0fad30b91f67a83bcd3e4bc9199ef31e699a4f171e63fe0f211e73f27eeb5488d264a534d23172459564dbcdde3ac5f93ec141c548a93bd4a16c779ac9d4fae4a58cfa78cf7992317eeb4ebc6062ac0f67d1c4939ade65b84bccd274fc93bad56812767985d559e21fc609f66e4953aa520e41caaa92a8bcce22247111f37608ab88a35a2a3)
(k 9 14 0x236a93bd031e67f95277a06226f30632adfea940c81bbd133d046d4628cd356aa5fe55c5388b34e26ff8190377cc407155cfde649dde81c94618c6558d330ca32ae624f8a3035a8c7b9f91b9593d90a7de62ec5d92b6193e631765193e7512e5db3c4b91e4953d4fbce0629450d2ebb0753cd4aa32265193f79aaddeb909b34dfe1314591a2353703318b73ac4fb4c81a6cea117036789993d6989789bfd5628c51867ccd3f459373727a20666cf6aead93d28eab1b2668d91f7588b225211c67eab79b4414697a22eb688ad206a484fbacf334ca3689c41fd4640d865d9a6b983866bccbd0d34788b26c8f28ce625eeb116cf0ea3ad2740d2427dd7670a33f9164dcfde6d110b4c9294089f8883ba8c45afd821d68f27e8b28c9b68c0e4a40c5588db3536f302667aa38d93d8184467a9b2ade6286bb0d129240aeccd8da8c28d9af3ada2485943818ab79a5c27a68a8e3627a28e7f1b818a4a7a68c6c5091b68a2de6cf77c243365654a42494d10c346e63210eb6891b77b342dd16778ab68c4e1e237312369f0a1a37234fe7a1772f05fdb6569aa4251c6e62a91465593113251ccd76ef0cd44d56d17f838b3c38bccad0cd568cf79a9c88a360f6cf27de6b916e669464fc51b3e7aef11b519162728b75c4c1ec9ba1822d9a5fcfc3f8ef1c5361b4a95d86b1a27f2b547578dcc41a2cf326ae0f69927c668715fa6e7e14ad127e33e9633e9e7115ac9458eb44c7599ebf136918bf7599ea34ec9606f1))
(br 82
(br 120
(k 9 15 0x1871b2dc4ed6f1323679b3422c79946a9618559e6f940d6e1de5b933215d83cd1a8b116d32ec819f21767790add433104dc0c69be5865d8c32dd3750c94206a35d879946a9618103259d9e7035bc643bc45c0c3ce62f96684959b0307766946ef26277a4af95d8929de44cdb033e592ad054a657645d862ec81b0c30e6aa392845c843fc5ca5c0de628679c856f01226518a32de4213b69c4c5bc84da34c56aec99a36a37784bbcc799258da8d3e23d112dc4ae4289bcc215863ccfaa354ae430d36699134056e08b9fa02f334d3e0a33eae428cb97f891cfe02bb19e4fcfe80899a968b26a95c6c1deda419729bcfdfec354845b0e2e146b934c4cd2b90aeddee92262ac25d5ad33cc798f381a8d722741fcd3a59369924289bcc3cc4ec960249498bcc9b81a8c4ba3623516e9618a308b8188b61903699d4699361dd1640d469914669a26ab099a8e021fc92b34a381bcd6ed1)
(br 116
(k 8 13 0x172bb1562ed730f4cc5dc6c34c55cfe6e4cd274fc77b4d723349eab2adcfc4fd87558d8ab2e4929de1de67a2e6e5cccc3066e5cc9c2ae6e306931b85bcc42e4234c619465d9a7215c8bb1528b9a2a322ed309b67b0e370713a5597252d865d861c5c5baf4619764fd72a9176ef9983053a5cbccbb30e4f0115613645d2d8652d235189f97b235d868c4c68c2e1e046aa516c313f6197a25da22a4c3256909a2b745aac2dd7a4fc9ea2d524f4a377aee662ec54a8689aac549dea309b5e8a326c8b54b0e36ff)
(k 9 16 0xef17667864d5e624f513568a0d5d55688750fe3c9865db3d73031de4fda21de68a8c4ad21346668b27a90b4e6e4c466ab44f6ae0d73d26ea3aab463624229cf303266971a277a42d320677986304d34fd1b68a8d72f30d169903153335d90b15ac115a3eaec5d91b40d46b913644da6d13a822d865da2481ab46995513669d056e56d1f26d86d14c830e3228d72a91215dbbc9088b34d1b8999ad155bfc30cc1688f344414ecd44e22ad242a1146668b74e50f89b45561d4ab27e969a628cd1619823459af31e6758509a2f32972569c5c609a22245ba8642224a12b4d199c4e6e34cbb182c31a634d6e1168909b69a8489b4586204ad25e90a8576990c32ee6226cbb568c30d6d368af413d99c45765095a0d39cc4ccd68aadfef906096e8b998b72add62e60625c3ccc360d2c8398279c84304b779986578f34bccc618b730c9779c9c899e63049288b79af66eeb077bfe6617aff91aec4f92561982444f311ac15cc0cd630499a4e2e577170c39b9fe55be479976ef0853ccc12dd73033c8d129cff1d622de6b71e61ec6794b79a4e06b90a94b84d5ff334587f23c3ce96b981b0c1533349d865baac778ef2a57224721121459df337faecba2dc4f87b68b049387f81b0c23d863456eab032bcd6e2668b0f345cb58634583370fe81830c0d3e1e67d24281b0d17549033cdde1833b2a29f9824ebcc77aada2b9242264bb16eab99bfd4701)))
(br 94
(k 9 15 0x1562ada2710b7989a2991374c8e268ab41ade6206895b840e0ebf3884dde630ceb2ee5e6b1d681afd330108b25dfe25c7fa65760ef87a370b237234d8ff6189085bc1e7f6f1173746de6e90ab80868a75821a245c4d5a46c99899bfda284aac26e464cd6ef30ff558458ceff54b0c2ad2e186ff4daedd206b7989b3ae5f0120e1accd799c43453ac117e89ab4808977f8975d90b0ff68c6d3649d073fd862033f49c55a173346de6e9aa9d44dcef449514844bd05728c89b9ff210ff60ab44fc56bacd39b87917645ab5ff317c845bacd316f0313a83822d3a4dadc9ba9cab798eb2ee5e6b1d63ad0383afe022ac0e68185a2661893d6455a05e76f1173713742de630e0f1b2629c88b26689a5d5614f2309777ccd7646c46e6260cfd2161bfdd2851126888ca15e6608bf568388819d6a72ad0a6b0eb539fe20627af34f9ad3ac180825d7222d498d89f2ae6ef326626e3615eb912eab13645c6de70b11342d334ba7e25caf2ac4bb0d722bc8b9bc043463608989a2c9755854c6c2368954a2c4be9699a429761853c8c2254e4bccc5494e4db0d76ff74cd42dd1b8191b4dde6236f319a3e4f30308b799a6ad042addf2ab47842cd33cd0345ab43a6364245fc04f955a153e17e6692374a04699099ba36854d87ca067116f0b3243cd0b74c6c848c33acd33a4bf80cdd32304479038c87b23cf2246f374881a969b9e5f2d10eb42a4e13f6f81893b0c4dbae5e48dd230ceb1f3035fc053b25)
(br 102
(k 9 14 0x3e4d11027c8f384840d46b73ccab689c4117036484b8f349916717cab45b8f354845a7454a128d10b45a1281778f32ada2e91522acb76885cbbc3ce62a9345d21377ccc44c93745c44819def10ab328eb26cab3c93178b455a224b9172d12122acb7689c45b881adcaf68a643bc36c0de2286f17c822de6b71e6ab20679a4da2ad04ec1d6e4250b4f9075489328c51a1eb710b4caedde10979adcab68ba6aa751e2538f18b9192b453ae6062ecad17651926a0ae46d205de071988a778ab5f2173030ad81bc414ef156be4324a12e6422b4b98184cadc78ab5f243d03324bb2b4b977cf442e4228c7faeddee9b2878a120f384ae502ef0c9788b940c0c5d878a656e264c9508ef205720ff77aecb974c8408b9bbc56e3c55af9aaa147c9fe3fe723fc539730319f098d8d11a229e06b9888a108d88a12b979857a3655c2cff0ab7faa42adfe858235e69f21625de6ef84ae5d23e4849d475a060f6b979a7c42ceb3ce6e42d03212f35c8bb1032eebe51222689d5fe931fe798459c4d17caac9ba36c956cd4142569115cbcc56bc53e28c8595ea115607f9fbcceb49ab441d7e9d222839e299688a12643a485b4532b719e78ab43c532bb778bf17ef1091bc56ed10936896e9d10b948cf8d84d9269978878a6576a1252264cf8d86887b16e8b22a649195d3d9d6c978ab428d6e114d14989d4f89f40ae60725)
(k 9 15 0x10b41c79a0f3f1722e4cf325460da931d64466283a2d7e89c0c16ee99f851c459e91bbc34c45bcdd251b44212a36483894ea35d8bb212eb12b50d2641d17035fbe4246bb7c9033e626129849760b69f5cc0cef0717fa6e3fcef5dbe5463c448d7675be4a1a7ea5932378889f2712671345c0d7e34d0b0b97990f78aa47896e3fc8da670942d76ef1a61fc79a2c9f9e283b4d6ed17484cd3f176e97f9e2a910b5da2278bbc5f85ccce262fcb93bc98c4de3031233ad13089bc533035fbe4978930819173178ade26156ff0b769c3cf174b46ca7520e7f9e21568d27c36a4cc93c62e1733d192a313138972bf1265b9922dcc933e731381845a36325e313176a31e233cab5dba5de192a310345afc6497ef11427891ae9548bb0a38b91345b243fd76609171e2eb64cf438982898ff13784b2547557ca1444c459a29327c5faadfe33c53917138193d44de63cc79a7c9e97f030f33ae5e51b441d47f95622636bb33d46ef84868c4c79cdc5f976ff08b5faadf219f1b1770b11a4f8751828d5cbcc46d465d8bf2ed56ff74cd4689de19e8f24c9f818f30a367bbc5197e8885fa6445946c950894b2583030d216e49cbcead1848778b768c3c5f93f2ecbf4988997e755b88b26cbb17622dd6bf4c84fd2c5f9475d64c0de209327dd6c1146d102fe86930bb509a2b781ca445dd7371275f8a144576ab0eb14b49c0d7e22c17f0345ce293265761264d87f26d470364bc5f325))))))
(br 146
(br 94
(br 124
(k 8 13 0xb730cd322c2161281a6c7584fb4e2e34cc12de061f69513ef3264759a2b716e9b849cc5794e568bb34c699bc629de69c8d32163090df034d875c4c2fd324dc0d6f29226998af15ef321252b0e4e49c2a6afa5a73071275295f136987f04f9c58284c9c45b1484a6c26e8b5f838a6e8b3cadc52b4e068f0af49df64cc4dabc57c9de611314b1747c9d86212a71c49b31445d3f27226b77585793d5bd3ef315e5bc4c5b936428b72bc9b9cc1da62450114ad12b271192c511e4fb4c2c4caa09929b1a629cf61c4654597e4dade069d0714a90a2ec8b5691e1e669c5d13529090688e2af9cc4d6eab)
(br 128
(k 9 14 0x1f6c314eeb14e3a4b71066752aec25ebb9f8852de129b05fbad6e4d94e21ce952a2c30e4e14afb42e6642d0769959085a2e76cf2770781885bec3ed8641d364d426dd233d7f0b45c0c42d8283b4ea68f023d06af26df61fc8b79986213231373f0ce29d16a513542cb745b060609b4c9b44f97c23c954fb05a62642652aaf0e645a9c40c834cafc8593f9190b81881a7e9579881afd6e9b75cdc799a634e4e3ace645d3b81826e7e91828a7ca726dd6f30d10e2a7759a661b066a20ed31d2619a70f49c428a726e969397eeb1d683ada488e92dc74a6d4b03a092724ec322e91a0ed3065117171a73b6089b918b734c9da6e0f030ee13ef30e28334d0a4bc4fc7d0f3989f938b71370f27c8389b5bafe06ebaca7409d4fc0c4aabde60631fcf69f09d3597eb77587f107628fe9d61890adc23d2aaf69ae44d5417983da5416f0b879162dd76255a74f26c45afe622ec3395e5dd0c85cccc33cd4a2fc4f90b4abcdd6ab)
(k 9 15 0x9b2ad3313148d371b0af9989f19eaf93833d5b9a94a9f14aab2b6a3a6e36f304ec64466de7b4f94e0c18c8fe17f31306169f0a58ca9c9894b27c53a758229c7d28285a3d4ab74589911e959a2a50fe8ca9d861de5ba944cca44c92a4654f1b5d93520443e5226a6d8dcc455d514fe528d9594ec8c458ce344814e819dde432cb3f8da953703182136f3136eb0eb4db4e5e1f483a7e75a7475aacb91d69fc6c619764d9d63ec64bccd3478c33cceb4e8d33ad732f13e27c9b289924c8873a44099295608811333eb259e50d4775c2c619d642cb75d89921474add3612a4dd4d0316e144c9195373f8d9434644a97e2bd070b2dc3b8e9a98cd2167e81a6d3a4650b34c4f93ab75cc8eca24e8db3c569a2eb09b3bd9e838699e6569a29b75cbca8875b449bd4536136d113232536812756e13e4dcdda723ac82ed9e2ee7e9b0d30ca9b0955794ec12dea626c5a972b79fbac559a63d8bb6784aaed82ef13a4c8bb568ad50c5dbbd4e274ad5b8eb41c6496b3f48d3703948e9206ad15a4dbcc1e69f0b18da6dd256cc4569d227c8da6de7232062acadc6de64a4651565c9442acd2b515ac9988abc6c4fae49d919ec40d1e74842a9c48a7c336369b07f22c9b68a75e61e69b2ed5acf17229c9b27da21364f89b4eb444dd362d5a295798ab194c956bac5d822ccaa70ca95176ad81864cf446d3e53b44254caad75b066b09)))
(br 102
(br 136
(k 9 13 0x13f43c2ade7270a35cbac9f9d62642acf162a96428b12b22f2344de212b4d59f331025c90955cfdf62aca31024fd3249c93cfd9eaf798cf3cc3c55a5aa647894e5c9572124f170ab7896a2d5933575899a7efb156f305191dd689a462bde6f152a5419f3518a57cac95a6215f2b67c9c45899a2de21eca35c8c555cfde62e4559412d572f32a6999415445ccfde6f175a7c0b752a2c2dd473f1472713f559274fd3e27d72eb79b44a0aae4f535a9852932bb28c9ba78bf14375a169f0f14c94abb143758815dadcab8a59e90b26e9f753c95722f534dc85a0e3c48f5290b67d3d1613f531334f29f2341ccf848bf10b4fd3c115e22fe67070b74797e2b4b94f84f91ead4cbac4a9765895a27c42a9d72cf08b1e64ca6e6e48c4d98b4f27de2a5a888b26c4a9325896a12a58a6ccb291d65d8bb26d621c56e4dc519c56a810f6458f34d8715d85a94356a1c5696ec92a27175bc453965498eb518eb4fae67f03)
(k 9 14 0x81c1c819decf25e26cd191d948399e79879b3dde33c20495b2c8e06c92ce9f86d136499925bcfc264b75fc8c4fd365bc1c85b3e06206326367b4c45895acf77ca479826cab79a84b13692909f5c96af32ac94898ab4af79b24f610aa11c42eca3778a381ac4588a35a97228c51ad481d5c459464f0b92d5e6819ed428167cd40cf57cd5e616f238185dc2cf311b23e6246e4610b5bcc45d8b54d97f2394c0d322ed1b24e57a36f3116519362049bb444c89b40d056e27f411df1b5dc0d4ae9052d045bca5355584ca544c94aef5d89aa544d556d1758648a32ee2e2dda329838ad26c28d5a33d7e17e6b1fd36c916e1ac7f29d360fe9b58c8c13f56b24f6146ef918ad344c9758b70eebb136950f2136bb4aab42656ed152d045d96a2fcbb3bc91a6d3248d620c540a756e0f61ed16ad15a5fa5593291d6116a167867a8d761d69f28d6a33c1dd464dad592146cf588a34ac5d9dc5d98b1910e9d9e69b52cd606f1))
(br 86
(br 124
(k 9 13 0x11713e5bbcc3166620eb71116296ef11e26283cc456f3379a268b062ccc8989d8bc9df607b4ea534b13b27089a2e969388b64bc5e6af12710993b25e6424ef49c93afc8493713b1793b25f61df4b192389df333c4788c933d3a55c9e26a30cf8482de5f0924f1319262c5d1e1472709319ea393c4c5b8c133cb742c253a31488a26bf559270a393afc5198b1717e294932ad8a2ac9922d6f1378bac1de5bccca196f2384895c9c96ccc77a4e51a871723e4cd5393c25564cd2325e3ad2651a46a1c5c91a670778aec4d8af9fd466096e28c8b5f8bb19e5f9773526cb79489489327d4645afc45adc3c916c526e24c9ba8e4e27c5fa4d8ac1478b70cfa98bf314b794867c266a2fcb7a0a4c6296e8b1264f88ba4d7e49d35678771ec7f64a8c64a6d3a07f4987f4d94645b243ca26c50b74592b16e8b49afcafa9e5f8bf286879faede303)
(k 9 14 0xcf0bb67bbc6798281b2434eba9f8c91b4345465db3c2c576c1778932dcc90c93d83d916b7368bb42d9e5d06d3456e64ad44d9765b99e5fc8e072916a5d98240cd305d99606c10a32edde2ee06cf5884e9d62759f0329e10acf4fcc47791b4a49d81b05933502acb95dccceb7d93f3ad27798f328cd33ad270a379a4eb90fb519a675aad3e13f75bec699d693bce2e2ac42ae42ded396842b4ca30b72951e4fa2e662bb291d645946ab14669ae67e0ca7f34cab28e4ef36888f14669aacbb0a334cbb608bb67c246997655c3c55c9dde257571173319e60d0d3f192136b15b9825fcdc146bf2d59e50e521368742ea61464acfb49b066e8f13e698955d87f2449f13f424fe950fed1498bf2c4a527d46b981c442dd565d8953bcd14c8ef2542ae26d1528bb589921a7290d34ab24629a634cbb948d364c5c52b460e41c69976a50875dc8c6884d9a65dc1d6212ab904da1d2abb3454b41262127132fd6e2fc989a2b74c8b716f0748d63290f6758eb4a8eb50416537293e8a32969b1369f1465f90f89a2c499133d9d6959883c9461e517491624594613e7f29cf29552b26060eb9ebcc79976136993cdd6951e65d9a675c5cef12a9e95199a462c4bf4f67e5744d851b24b745d9c69917135293d22c5c89f6497f5117f3f75c0e22f1))
(br 98
(k 9 13 0x919d69d1de1d655a75a299242156d1969212829ad2c909a3272b3034ea94908ebaea5a0eeef20f213ac529d7271d652a0e41d7f034eb24919d63ae1e1e69d818eb13a68adc498bf4f45fa462fdd69d5bc0c9e875abcb74ec1e5240c4bd0379a74878d11a72183d054a45c618b775c3c5394a3ccb74ec0c22e9d4093e0f34dad52b0764bc43c66618295818f130469a67079082ae66fb25668bcc4089f3e8bb2ac9fbcd2af10b54092a3c64291a7f039e8f314aab1a2779cc1569579c9c0f69555aec4a9173cd4af196c444f937226ab22e8997f3150847c5d4a22e89bac3cd5e52bc44d8f152c0c808a72fd82226f378d74fa1e6af26481883ccc8bc9d03aca844a92126f59509b43cd4220e89ccc8bc9c50c0d1e44556a51034c9333ac47b4c3cc0d4e3cc9f5783cd5e60a3d4a40cf334caf789f67a17eeb15e156f330e4e3cca72add613d93bcda71724234d8215f2115f3949cf19588b93255c9d7e1395595478a95a3130fb07ba5bcd5e284af9983cd263dabda7071e23c92144c799333d539212bf135b8c324c94932b75fc0d3af9)
(br 136
(k 8 11 0x295d28f055c2e9e4a4ab1a6569521e90894cfe069b1360879fbcd56d10d14793e3f88f69ae4859273bc79c868e146c11e64dabe8634d4f49e7e7d095848d1528eb207591a24fd3781c248192a3ad3eb9103479564cd039b881b4d72a5368cf3ac87a7e4fe067f10367a7eef1092948553868bad1e23c851a2a55cb4cba2ec296069b13748445a0606b713e14a6d81a42d30d3183039b9e2ef3ecf43ea2e779721e717095b4d1e2ed36ef368b9908b13bcf31566110b87a66759cc758cf3ade7270eb3ed2b42cef55aed2a28c9b2ac798f3679623cceb49d5695295a32d)
(k 9 14 0x79956d1304819decf23649d034e85dbbe5e40e47651e620ef34a8d333dde03dbcd2a9d81b244e84fde73da584dcfc216c13ae6ea18d15867e9d0ba5b85d94268add033d81ca44a868b3d0a64850853bcda2cf3ac4f9033cd426d40861b04a327a33ceb1eda2f3068bccfb67982102d1759cc79c9c75851a84b167845d7c3bb3c51916bf60c0d3b351d645a7e33ceb8483ad1f3d1d6bf36875b4475a8d3a2553249c93bbc26d3a40c0c40d3b2120648ca33cc4dc0d3ad11de2760628c28d3b0368d0421e1e30606304c33cca3147271864d947034ecd54a43d270959ac2447a94478734acb490875a7d0227c9b2048f4a9f434ca34a9de3bd1724675cd4e61a6519dc51a564e28c4592a651dd071469b81a759301060a76063bd0313181ca5322122ee16ef27e46c9d9189f30ca360c0d621762e4d179c2c4f9df0122e858d39b97223e6a08b60d644dd04fa11f371a6b913b49e82304d1acc6e7a0d322d8268d641fcee459a64d9a3414ec0d4ae906893687879354fe061de40a941629b81ca47998641d034db24fa41d0320e41d33411a226cb781ca4c908f8789f9d611e5567a0607359e8f348ceb113559d661c3c5b864a55370704dced656487f1923454a9b2de8226cb794875a3c7599ea39ac0d3af1))))))
(br 150
(br 98
(k 9 14 0x2b42ecab999871b0d1468256832b4849d9e6d10c34786d3455a1a2ada0c5d4a16f2118669c5d93071a25b9074bcbf25eef20e08b4eb0d4a5b956d14c897a26a50af27d2227d722ec8b3454ac19a8eb2dc26643071def3648c33acbb2265fadc4e8d39f8ff2e64307226f35ec0424699aee422ecd34ccc3958234e2bb8b889cd4859a689956d1808c32ac266662ac498fe4da6656bb15669a7c558bb3e8bb2ad6a6185dc1c699773f1864d89755852a55772b4caa5fe12a66bfcb92ac55a2c2e44c9cd3e1fe9fa5d573317224e2e2a48d94956af14a61936295571b15611a52b044da652a24cad12a438ab5fa6552bb7d824c7b57bec7d94354e36294972ae8b89aac43a26d31a60fa99286a590842ec2994aaedde22e9fa7cd13bc459a277852a2ca9344efaca1c459e22ac46cfe20cab578f145a96b2950ef8d85594a1176f27bbc55aa4499569557c4c27eab14aaf4a81ed2a9bcad3e15645d1ea55488da7c8da7eb727eab13f458fea568b35e711)
(br 90
(br 128
(k 8 12 0x2ad46ef09d9571351b44558bb77a64849e61fe971cc619a6b9608b9425d203bb46273911ef30a368b054b350737989b10b7fa5d2a4f826e0eff548699234dbcddec915b48d865d8bf26dd64bc6b1a675c4cbf5b8eb0954fb4c22dfe2966ac36084ba746993f5dbfe0e0fa5d13626d3a47897559ac27f4122e12957985792eab13a9b956f323e4d66693b0c137237faedd2bd1235d87fa8df621da679851aa4478a51d5463ad3eb99a8a33fd0b48cd33cdde11e9f2344f895558ab46ae475a26519e628d1355a95a311)
(k 9 15 0x953bd13137294c891aec4ab0d135ebfc5b6367f8c312a9b2664aaee5230c79a6c26dfebb5ec1c3a5e612f1311383ba64222e9a8fb559357fab426ecd79ba44d5f64d5d6b94f852bfc328cd44de6227617fab4959ff31044aae263fe0e26e7d20ecd79ba45d8c314643aec98aadfe2ec5860e4d666a37dae55222f290a96197675ae419e55ae6560ab95a6e7a4ad0b98bec46cfb519364c5561847325c74a0e1fe62a961a163ec99a7f074c441c7b4c9572b5dbfc9e89741d3f7484d91b3d0f64ba0ee966bcd2a34c1ee868592969bac4d9564cd460f6a31728988f58aac9b156cda1a1619e75cac15ecdb1a267b9abec5b91627a9f8d875a7d3f558d30d28b0d2b7ac8b1116cf1278da6e9f08fad93f9ba26b73e85f44c34d1e4d917375289b846a5425e667155cfc7f03da55569ba7c75a0e8f66bcda214655c6cd3256bb039c6d564d857ae455b45461fe991fea35dbec2ada22ec9b98a270b22625c458da890cf3992e959e8679cc8f16e4f54b1b0939a5124b86d52aada216e55a252325dd2f377c44749114c488ba434dd25ca7c839823a469c1c8ba58b13252e3a41a6ff4cc1d7611283a659a95909072ec19a8b5688b3352af308b79986559a6e98b85849912ec189a2434e0e334b179857bacd312732b0d82950bb91883a553779847b0cab89ba57a25efb3cc4bc1c7d9d3350eb3896e839e674ac42465bd85e612a9f25d8212e93bcdd2bd1f64d48d4ba4e156fb20e3d8714bbcd9b1168855ba479a5ccf1e669b04559fe4b982990ab7485dba6622ac2acb74499e4bbcc79ba5a260af4799a6c91a6226ab938ab3ccfb42d2e42cd3157435dc45df09))
(br 94
(k 9 15 0x275e62a45ca5d864a5770713355923153335d85d89b25643654d586ff156584c18c8c33acd31d6b75c9233ccef157137482ecca68b043ed729b9de157430eb55bce26ad0ab79ba66a1235d8971ed23699d612eab089b466aeb2ee86ad13a17445ab4acd85569bbcc252eb2ee864a491bfd362e4ff69c1c2bc9755897618ab4dde6246ff5dba47f96241d863cc39bac7fb4d3e3cc94bad5e5845265e83bfd76c14ac24344246ad5d9a6ff0ff448ab6883fd7723176b156c3eaa0ab7985d9a6ff83a2499a4679ab4798f36989d2ae1e83b454a2acbb1d6698ff5d8bb56cbc2ecd3978c32ee86c126e13f3714aab8bbcc4d9e661923136ff5d929031aec9b91bfda7074abe43a5363a5565494748c9badd320c15bbcd0721cbfb88bb26ca92adf20d3a592e54c1c2acd62acbaf308f5793ec1089a5d0fb2ba4ea1124ec8455c4c4f93ac10bb8fa462bcab89ba66a084bacd34f93757b04a58c334d2e5dc1c3995e041975a237a7d3a51c22dd73555bcc22d562bcab798ab618ab5dba52a30cbb1769b1d65d8bb61c1c5d8eb2ecd689adc459d62557661b044592711713478a5a4e4b9ad134e90b4e422e6a5d55bcd4b01)
(k 9 16 0x1a2b1038ac5a21a30f56be43be520ad2e6229f12b3ecff5697274aa4425d2efb28878f32470743eaaad7c9d488844bed4628c859d6549f7115c8a33cc1d6b12e51b11688549d47fa128d74868c24114e22a4759e69f3ac443461e88be55b350bb4c8345322b5930778883a6456b26120e268c24518fb48d5b2f026646f13fd77071e2484f157bcdf21e667a8c9b1367587b33d46bf09b9e9d2bb1e64f8731e6f14cabc3ce561f6bf2ec7d9e685aae623ed095c88389b95aedd2750bb2ae566883edf2a312b3e5167daac55947172c8af2ad3627aaf79a344ad0775a267988db443cd5e55cad3641cfb3cd521d6d185dd47d8e9324999084999e5589b4cbec57956f3958bb1569b2a49b8eb3ecf355cc5f21728d17e1d679955569968d947f867bed721f6973acf968879a5ccf74cd6229523256856a7c8ba545bb460e264ad3443f9462ec68a8e5e28caf2ade7170952b4ff5d845d5a68bc5e7077c87daa4579764d83fabde60fb55aee6295176499564d9e63fcf34f84d517191fe2e3fcab157317cab47989bbcd1e8d8af55b4622a5))))
(br 154
(br 102
(br 136
(k 9 13 0x952ec46d4656d3f558955dbfc2b6562b4d10c599aae26f9055ab45f91347d56d17cbac908b927b211567f972a39f8b9173211733f758ff2e4ab0935c956ad2322b5fe2333f5ca8c578a9569723ac972bda28ca3e6609b232ab368f651cfc578d12b69551a942aca329e7e51c8728eab5fbac5c95a4ab3e36fb09b2369f7487b27e3224c45a7c4d8935391b2e53e27cb51368d479b48d85692ab59489f5c9ee623147fab5f24c45396ae931447ab54a0b5478f12fcb59ea545aab428d3f2fdf653895a7d6ab9758a92c4262a35f96a952325aab449a12465f62a4912154e2ed6ab967c0c46d413c55e4fccf226eb5a8831c445906a508b95a544d8974aad5d21c475a3c49d3f4b91b4fdd695688cf19f1b14f648a95aa3c1c52e75aad5a46c9f9374595b8da7c4fe364fd16ab0e27d91b89abd8a4245589728e3e7dcfc46d561d4514f91b20684a369f46cc423ed1558b52362351f9fb453eeb07b5ab3d72f3)
(k 9 16 0x3454e5597628dfe2fca726cbb2462fc35ad4bb29e622fcef4659ea381c6cf3095272d18982eca1aad4e2ada30f1464599e1269da184eb3e720d122ce33955c4d5a12757c4de6f90f67d83dc0d0b3ed264d9763ecf955858ae4ff44cfb0931ec8733df6ad9784d95731206cf1a212b750af2fd1a43956713d83be2e8d448891c420542ef67a8c2067b9f9199188bd6d5798844e06555dea167a1413ecf588cf1de7b64ab6360714aabc204714a83db3d4225c2ae267b68ad44c50a525314a91b2369f12eab68af444cee9e8976891326267c6d23baae47c877a848dcc592ad79c24908b519ebb8d9e62165da469fc844654a1dea52f576295471b7f826d7a236b5988a726c53916bb236b552c8422d1a08b7f88b78a957629c5488f448e28b5ec66062ec48c97a0ae45797e5d9564dd1367a842ad722368ba06a1a8846cab28ad42aca2b998827e36f32acbf68a342254e0958d9729f7985aa54a75d8538cf4c53f7792b1b4d885a269755af612e9))
(br 94
(br 116
(k 8 13 0x46c22e362373190bcc29d862acc32ec4cd565d82a6268b29c9526d871b90bfc2249b194b9528a72e53791854a9c8db0c511166504dbfc4da7cbf8dad66213646ca515576a708f5294ec304291e9f2a4468ff23d0aa798921504539449fa04c152a2e33031135785ac2d762e42a4a545b0c8ba7e116a952aac2963e3fe46bb9989f2bcbb045cfe8f52b0e4e48c45cdc8ba3c53986b981c041729f85846a5caf15e4fc6cf616a9712e818858da9d8614b7fc8c3fe47030ea578c33bcafa594319d0a3bce650c3acc6071b4d8429cc2277d44abc89a5d5625ca726cab25eff0cf225361d52b1b5d8f322e29e330329681c4c61853b049b94ecf7989bbcd13a597614e8914f3f14ec181c6d1709)
(k 9 15 0xe681cc439a06cf1d61d7411d72144889aac9f136a71929598861a9c1d50f989d6ab5c869a7ca70957d9de9b6893f1ed2313d2feae898ca147592a255723ada2236950eb55b444f891d055e4bae4ba29cab22627cab26ca790cf4918ab04745a9d13191374f9134dc33d171b53b4423cef558973ad4eb9089dbd2e7593145a550af30bb5893a1171b2ed4e17622e3675a9c3ae264e8f325eeb9b83bcca5aa9e373d13e1171b2ed4f1944897a2c46d76ef1d7490c3236bb588d33ad3e1d70f22d4f314a812b1b4fb4c4dd1b26e8da553e46d4ef311b53bada2c10ef1fe9f699d648c91a6c89a1e75aac94aee86246bb1fed30975cbae5e22c97a9622d7e2ae26911943d9d62acd32ee1e45a545d94917731a58af10ebb978ab899d414e5597f41465121764d94f31466462eb31464a89173d4fa163622c559729b9ac8d8eb5591b156eb45c4c12ed1304ea44d1b45a55e6ad15e2aeeb5381ae062d626c334d1e047ce6d1a184191f39d0d4eeb044c84954fb4cad81aeaf0345e9645b0d3a2429f06ba591345b0c2472f53aedfe116eb15f270cf4589d232b94b85aa74b94f9032428b3ad4e27f21559742429b27c22dd6a79b89787dcfe429b24647dd6a722e8c85a9c6429f4e84ea9c275d639a7c4e94a34d0a975c89fa5cd3559ac15645c5d1f99860c5c9bc8e1214e45c5e060d34ea5c469594256a9f0c141abc344b575aae4e27eab15e1173753956653244dcab9f99eb590a55e701))
(k 9 17 0x262876195685186ff16a61a2f03053c667af3206759762ec951772f44cbf46923465133242465298317a588ba2caf97a268d2464fd233066647dd648ceb246c94a8af3ae5e89a75e701075977434be1e252932664a6728b038b4672ab898bb14e275a621ca55dc3c90c0c57894a9d261d44e5a68752c4d8214eeb1562be4f1379be44acfb998d33ec6998717978d32bc8b1e655c6c55c9c46c8b53c0e26176c11ff1b49d035f83cd3e3c4bb25c8b55a24952a418681a5d724aad421d1722ec35487da1c81a36f35390334c56e36f34f93111b7f9e67dcfd568521e8ca947f9e63e61e10aab3ec60a7e296def38d87996ab978846d4f3107b53ae48b9e6a581a346182631b5597627da6b54cc54b0dfe34cbb1a65d9868722623e66ab7c855ccc3d94b1b7d85ca7c30d733f3e494a2f3122ea5818b92629f89fa2c4fd46df1b1f2f108b5294f03799b67a0fb3e5567fccc2ed56295f608b43a15e71b0a524ca7c5d4e2966f031a646df72f1f681afc22d563ccab8d868a4c4baae4e24c5f91e8b81c4d5b11)))
(br 98
(br 136
(k 9 14 0x9f97661a4634c8992b2b18669a272183bc443c25e573f619074fd0f24225657335d826656549debb0bb34452aa532c32567793330e7eab8d91b13321055ad4998dbbc998ab8db45a6ff0f108f45ccc95c3d8611f3344d562ac506c687bfc61bc4b1a2e78c8c47d56154677f8ad78ccd765b4ff1ff211027f88b4ad1f3314e0faa929cc62ed0ef125689aada6f909329e7e4fc4ac1d7619a5aa64854dc4992b4fc43be576ff24242aae660bb31bbc77c8c44d162bd9aa51323bd215db042989b132bb319562eca91769510a54a9d873f8dbec7c8b530c8b9f86b1f2ab1064aabc27e875592b304f919b3f9b8f978a2e663342959a950cd9fb444fcbe4dca7255162ad9aa888515ecdadc5c4fd562acbe5b9572b33f45bbe36f31f60f645176459a491a048d57cc627cad23e2e29d374c87b2dc4996e2d5174f95a6914e13e7b2dccd5aa04619e227d6a5d15a94a2e8d17e5d8b729cca22d634dd1a4dc98a46ef5aa66c24acfb2ec2355a548fb4f98c538a7468ad29d2646c4654e8b4fc5c3364222cfb46e6e994281fd32a72467c906bf1f2528fb4194e4dd32cd0b53d8b54ca55360ad458b95aa7c55e62a7a6ea711b1168d5288b5388d9ec9b22d6a9508b5b92b46c8b20eb54fb35e703)
(k 8 12 0xfa2d51a16b0709d4596a68adc81bccba2dc5bc0c10389b0d03079c8d156ca43ac54b0e1e2264ac860ec90bb8791740c758ab8791781a9c75897bc5164e5571356891a5f0f0ff819d655917135b92740c34ceb8baacf1798116a92ede2950d330c43a2de313838ad15e55c9c5098211acd15e7d68ce4156f39388d344c1286731741c4e626305073ce2f030d130444d3ab79c8d344e5e2ed4f30e0f0f94893143539f49b8abd053aa5139538bb919d60ff95a9e0630c9ca2ceb15e45aae26b71437d89b0994db4c4ca8299a2ebb132c313a949fefb4a8c3256931ec4ea522dde28b89c1e42f9))
(br 136
(k 9 14 0x7d3a4236eb14e8d5884c533033cd6ed114e40ceb11af368ae42e656172d1468d12b5360a72268b7cab4b904ccae0679b456f6505fa8cbb2bd021f681afc78aed3215aeb6485197657a043ce368192346d2b40de2991d63ae365fb25362647d9d6c9548fb3acab1561fe78be5075da644ad567b05dccd237c92e345033da8c27d724ad5ef346a54819029089b4a879adda226481ab4d112b5d9f6819e69508151916a904ca2d5a68adc6892a9b22895206a32ec4a9a29b0b1265f626606a9045c0d5a748f368adeca206e909b1f6630f6ab95a2e7983da6cf381a545d839c1dd645c9f798bb81ae4147331571b7d84a9733f79829cf73f48e062ac8f14647c0c4ad1fafbcdd6d146ad48b8b7818ff236f316a26d4f0374917136116ab5bbe41966e8d8b77fc0d5a48d1f3cc558af79a34a91038da6d2a2349b2dc7d9e681a3c2d5e6ab206ff15e7fa0679c6da2a5)
(k 9 14 0x5dbbe36176bd236a58cbfc16a79af6430711b5284dc8d075e8459a2538bb26d4abd8c88b2d6530302e50b655885ba14b51e69564a3214e6895a0ef8dc3d0341d329509946850a64e990887a268d688b7234ad14ee91434aa6606b594bc423606324b1779031d24496eef2820f346d72ef1e6d1b2ac42b5dec9192172f31e697c4c2ade7271562dd4e5c94177c6ecabd42877a267dcbc40c2ed32ef3d9131b11a6489b1567b24e975ebcc5d903468a32b59226d7b074a84b962ef2f47f8bd33ca377c6d132363444c4d18daf65efb0bda085bcc4cf16f0794c0c4fca0bbe363bccf1933f9391b506422ae2e94bcd6b090a31215eadd122a55a08b3cc1be822889b2268b78a656e1fcef20e9b1373fe42b75ea24798f35e8f35bb446495644de213eb134612ad4285b85dbfe0e79c8455ab455b454a132f12262ee1e3ee132f212136bf819217d881242ff132f15dc1c2129f2ad7a103093c52157bcd2af9))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H3_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [107] [89] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
