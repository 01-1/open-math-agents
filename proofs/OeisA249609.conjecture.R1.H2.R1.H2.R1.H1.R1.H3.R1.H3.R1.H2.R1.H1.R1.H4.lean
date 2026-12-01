import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1

namespace PascalCertK
open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

private def wt (n : ℕ) := (Nat.digits 2 n).count 1

private lemma half (n : ℕ) : wt n = wt (n / 2) + n % 2 := by
  have h := count_ones_append (n / 2) 1 (n % 2) (by simpa using Nat.mod_lt n (by decide : 0 < 2))
  rw [pow_one, Nat.div_add_mod'] at h
  change wt n = wt (n / 2) + wt (n % 2) at h
  rw [h]
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with e | e <;> rw [e] <;> rfl

private lemma xorParity (a b : ℕ) : wt (a ^^^ b) % 2 = (wt a + wt b) % 2 := by
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases hn : n = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst_vars; rfl
    have hh := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
    have ha := half a
    have hb := half b
    have hab := half (a ^^^ b)
    rw [Nat.xor_div_two] at hab
    have hm := Nat.xor_mod_two_eq (m := a) (n := b)
    omega

private def stepPlain (d base digit : ℕ) (state : ℕ × ℕ) : ℕ × ℕ :=
  let v := state.1 * base + digit
  (v % d, (state.2 + wt (v / d) % 2) % 2)

private theorem stepPlain_spec (d k chunk n : ℕ) (hd : 0 < d) (hc : chunk < 2 ^ k) :
    stepPlain d (2 ^ k) chunk (n % d, wt (n / d) % 2) =
      ((n * 2 ^ k + chunk) % d, wt ((n * 2 ^ k + chunk) / d) % 2) := by
  simp only [stepPlain]
  have h1 : (n % d * 2 ^ k + chunk) % d = (n * 2 ^ k + chunk) % d := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  have hdiv : (n * 2 ^ k + chunk) / d = (n / d) * 2 ^ k + (n % d * 2 ^ k + chunk) / d := by
    have hsplit : n * 2 ^ k + chunk = d * (n / d * 2 ^ k) + (n % d * 2 ^ k + chunk) := by
      have := Nat.div_add_mod n d
      nlinarith
    rw [hsplit, Nat.mul_add_div hd]
  have hlt : (n % d * 2 ^ k + chunk) / d < 2 ^ k := by
    rw [Nat.div_lt_iff_lt_mul hd]
    have hmod : n % d + 1 ≤ d := Nat.mod_lt n hd
    nlinarith
  have hwt := count_ones_append (n / d) k ((n % d * 2 ^ k + chunk) / d) hlt
  change wt ((n / d) * 2 ^ k + (n % d * 2 ^ k + chunk) / d) =
    wt (n / d) + wt ((n % d * 2 ^ k + chunk) / d) at hwt
  rw [h1, hdiv, hwt]
  ext
  · rfl
  · omega


private def bitsParity : ℕ → ℕ → ℕ
  | 0, n => wt n % 2
  | h + 1, n =>
    let w := 8 * 2^h
    bitsParity h ((n >>> w) ^^^ (n &&& ((1 <<< w)-1)))

private theorem bitsParity_spec (h n : ℕ) : bitsParity h n = wt n % 2 := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    rw [bitsParity, ih, xorParity, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    have hjoin := count_ones_append (n / 2^(8 * 2^h)) (8 * 2^h) (n % 2^(8 * 2^h))
      (Nat.mod_lt _ (by positivity))
    rw [Nat.div_add_mod'] at hjoin
    exact congrArg (· % 2) hjoin.symm

private def fillBit (b : Bool) (e : ℕ) : ℕ := if b then 2^e-1 else 0

private theorem fill_lt (b : Bool) (e : ℕ) : fillBit b e < 2^e := by
  cases b <;> simp [fillBit]

private theorem fill_add (b : Bool) (e f : ℕ) :
    fillBit b (e+f) = fillBit b e * 2^f + fillBit b f := by
  cases b
  · simp [fillBit]
  · simp only [fillBit, if_true, pow_add]
    have he := Nat.one_le_two_pow (n := e)
    have hf := Nat.one_le_two_pow (n := f)
    have hef : 1 ≤ 2^e * 2^f := Nat.mul_pos he hf
    zify [he, hf, hef]
    ring

private def val (b : Bool) (e r : ℕ) := r*2^e + fillBit b e
private def run (d : ℕ) (b : Bool) (e : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  stepPlain d (2^e) (fillBit b e) st

private theorem val_add (b : Bool) (e f r : ℕ) :
    val b (e+f) r = val b f (val b e r) := by
  simp only [val, pow_add, fill_add]
  ring

private theorem run_add (d : ℕ) (hd : 0 < d) (b : Bool) (e f : ℕ) (st : ℕ × ℕ) :
    run d b (e+f) st = run d b f (run d b e st) := by
  obtain ⟨r,p⟩ := st
  have hs := stepPlain_spec d f (fillBit b f) (val b e r) hd (fill_lt b f)
  have h1 := congrArg Prod.fst hs
  have h2 := congrArg Prod.snd hs
  change (val b f ((val b e r)%d))%d = (val b f (val b e r))%d at h1
  change (wt ((val b e r)/d)%2 + wt ((val b f ((val b e r)%d))/d)%2)%2 =
    wt ((val b f (val b e r))/d)%2 at h2
  apply Prod.ext
  · change (val b (e+f) r)%d = (val b f ((val b e r)%d))%d
    rw [val_add, h1]
  · change (p + wt ((val b (e+f) r)/d)%2)%2 =
      ((p + wt ((val b e r)/d)%2)%2 + wt ((val b f ((val b e r)%d))/d)%2)%2
    rw [val_add]
    omega

private theorem run_zero (d : ℕ) (b : Bool) (r p : ℕ) (hr : r < d) (hp : p < 2) :
    run d b 0 (r,p) = (r,p) := by
  simp [run, stepPlain, fillBit, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr,
    Nat.mod_eq_of_lt hp, show wt 0 = 0 by rfl]

private theorem run_double (d : ℕ) (hd : 0 < d) (b : Bool) (l r p : ℕ)
    (hp : p < 2) (hret : val b l r % d = r) :
    run d b (l+l) (r,p) = (r,p) := by
  rw [run_add d hd]
  apply Prod.ext
  · change val b l (val b l r % d) % d = r
    simp only [hret]
  · change ((p + wt (val b l r / d)%2)%2 + wt (val b l (val b l r % d) / d)%2)%2 = p
    rw [hret]
    omega

private theorem run_reduce (d : ℕ) (hd : 0 < d) (b : Bool) (l r p e : ℕ)
    (hp : p < 2) (hret : val b l r % d = r) :
    run d b e (r,p) = run d b (e%(l+l)) (r,p) := by
  have hstep := run_double d hd b l r p hp hret
  have hper (m n : ℕ) : run d b ((l+l)*m + n) (r,p) = run d b n (r,p) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, show (l+l)*m+(l+l)+n = (l+l)+((l+l)*m+n) by omega,
        run_add d hd, hstep, ih]
  calc
    _ = run d b ((l+l)*(e/(l+l)) + e%(l+l)) (r,p) := by rw [Nat.div_add_mod]
    _ = _ := hper _ _

private def smallRun (d : ℕ) (b : Bool) (e level : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let v := (st.1 <<< e) + (if b then (1 <<< e)-1 else 0)
  (v % d, (st.2 + bitsParity level (v/d))%2)

private theorem smallRun_eq (d : ℕ) (b : Bool) (e h : ℕ) (st : ℕ × ℕ) :
    smallRun d b e h st = run d b e st := by
  simp only [smallRun, bitsParity_spec, Nat.shiftLeft_eq, one_mul, run, stepPlain, fillBit]

private theorem run_forward (d : ℕ) (hd : 0 < d) (b : Bool) (e l n h r p : ℕ)
    (rp : ℕ × ℕ) (hp : p < 2) (hret : val b l r % d = r) (hl : e%(l+l) = n)
    (hc : smallRun d b n h (r,p) = rp) : run d b e (r,p) = rp := by
  rw [run_reduce d hd _ l _ _ _ hp hret, hl, ← smallRun_eq d b n h, hc]

private theorem run_backward (d : ℕ) (hd : 0 < d) (b : Bool) (e l n h r p : ℕ)
    (rp : ℕ × ℕ) (hr : r < d) (hp : p < 2) (hret : val b l r % d = r)
    (hl : (n+e)%(l+l) = 0) (hc : smallRun d b n h (r,p) = rp) :
    run d b e rp = (r,p) := by
  rw [smallRun_eq] at hc
  calc
    _ = run d b e (run d b n (r,p)) := by rw [hc]
    _ = run d b (n+e) (r,p) := (run_add d hd b n e _).symm
    _ = run d b 0 (r,p) := by rw [run_reduce d hd _ l _ _ _ hp hret, hl]
    _ = _ := run_zero d b r p hr hp

private theorem val_ret (d l r : ℕ) (b : Bool) (u : ℕ)
    (h : 2^l % d = u) (hn : (r*u + if b then (u+d-1)%d else 0)%d = r)
    (hd : 0 < d) : val b l r % d = r := by
  have hpow : 2^l ≡ u [MOD d] := by
    show 2^l % d = u % d
    rw [← h, Nat.mod_mod]
  have hfill : fillBit b l % d = (if b then (u+d-1)%d else 0) := by
    cases b
    · simp [fillBit]
    · simp only [fillBit, if_true]
      have hpos : 0 < 2^l := by positivity
      have hsum : 2^l + d - 1 = (2^l-1) + d := by omega
      have hsum' : 2^l + d - 1 = 2^l + (d-1) := by omega
      calc
        (2^l-1)%d = (2^l + d - 1)%d := by rw [hsum, Nat.add_mod_right]
        _ = (u + d - 1)%d := by
          rw [hsum', show u+d-1 = u+(d-1) by omega]
          exact hpow.add_right (d-1)
  have hm : fillBit b l ≡ (if b then (u+d-1)%d else 0) [MOD d] := by
    show fillBit b l %d = _
    rw [hfill]
    cases b <;> simp
  exact Eq.trans ((hpow.mul_left r).add hm) hn

private theorem joinRun (d : ℕ) (b : Bool) (total m n : ℕ) (st mid out : ℕ × ℕ)
    (hd : 0 < d) (hm : m+n = total) (h : run d b m st = mid) (j : run d b n mid = out) :
    run d b total st = out := by rw [← hm, run_add d hd, h, j]

private def modPow (a : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m =>
    if (e + 1) % 2 = 0 then
      let h := modPow a ((e + 1) / 2) m
      (h * h) % m
    else
      (a * modPow a e m) % m
termination_by e _ => e

private theorem modPow_eq (a e m : ℕ) : modPow a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero => simp [modPow]
    | succ e =>
      unfold modPow
      split_ifs with he
      · rw [ih ((e + 1) / 2) (by omega), ← Nat.mul_mod, ← pow_add]
        congr 2; omega
      · rw [ih e (by omega), Nat.mul_mod_mod, ← pow_succ']

private def fullWord (d e : ℕ) (st : ℕ × ℕ) (s : Bool × ℕ) : ℕ × ℕ :=
  stepPlain d (2^90) s.2 (run d s.1 e st)

private theorem fullFold_spec (d e : ℕ) (hd : 0 < d) :
    ∀ (ls : List (Bool × ℕ)) (n : ℕ), (∀ s ∈ ls, s.2 < 2^90) →
    ls.foldl (fullWord d e) (n%d, wt (n/d)%2) =
      let m := ls.foldl (fun acc s => (acc * 2^e + fillBit s.1 e) * 2^90 + s.2) n
      (m%d, wt (m/d)%2)
  | [], _, _ => rfl
  | s :: ss, n, hh => by
    simp only [List.foldl_cons, fullWord, run]
    rw [stepPlain_spec d e _ n hd (fill_lt _ _),
      stepPlain_spec d 90 _ _ hd (hh _ (by simp))]
    exact fullFold_spec d e hd ss _ (fun t ht => hh t (by simp [ht]))

private theorem fullEval (d k r : ℕ) (ds : List (Bool × ℕ)) (hr : 90 ≤ r) (hd : 0 < d)
    (hs : ∀ s ∈ ds, s.2 < 2^90)
    (hf : ds.foldr (fun s n => (n * 2^(r-90) + fillBit s.1 (r-90)) * 2^90 + s.2) 0 =
      (2^r).descFactorial k) :
    (ds.reverse.foldl (fullWord d (r-90)) (0,0)).2 = wt ((2^r).descFactorial k / d)%2 := by
  have hh := fullFold_spec d (r-90) hd ds.reverse 0 (by simpa using hs)
  have hz : (0%d, wt (0/d)%2) = (0,0) := by simp [wt]
  simp only [hz, List.foldl_reverse] at hh
  have h := congrArg Prod.snd hh
  rw [List.foldl_reverse]
  simpa only [hf] using h
private def runMod (d : ℕ) (b : Bool) (e r : ℕ) : ℕ :=
  let u := modPow 2 e d
  (r*u + if b then (u+d-1)%d else 0)%d

private theorem runMod_ret (d : ℕ) (b : Bool) (l r : ℕ) (hd : 0<d)
    (h : runMod d b l r = r) : val b l r % d = r := by
  apply val_ret d l r b (modPow 2 l d) (modPow_eq 2 l d).symm h hd

private def level (n : ℕ) := (n-1).log2-2

private def chunks (d : ℕ) (b : Bool) (size : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, st => st
  | n+1, st => chunks d b size n (smallRun d b size (level size) st)

private theorem chunks_spec (d : ℕ) (hd : 0<d) (b : Bool) (size m : ℕ)
    (st : ℕ × ℕ) (hv : st.1<d) (hp : st.2<2) :
    chunks d b size m st = run d b (size*m) st := by
  induction m generalizing st with
  | zero =>
    obtain ⟨r,p⟩ := st
    simpa [chunks] using (run_zero d b r p hv hp).symm
  | succ m ih =>
    rw [chunks, smallRun_eq, ih]
    · rw [Nat.mul_succ, Nat.add_comm (size*m) size, run_add d hd]
    · exact Nat.mod_lt _ hd
    · exact Nat.mod_lt _ (by decide : 0<2)

private def streamed (d : ℕ) (b : Bool) (n : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let block := 8388608
  let v := chunks d b block (n/block) st
  smallRun d b (n%block) (level (n%block)) v

private theorem streamed_spec (d : ℕ) (hd : 0<d) (b : Bool) (n : ℕ)
    (st : ℕ × ℕ) (hv : st.1<d) (hp : st.2<2) :
    streamed d b n st = run d b n st := by
  unfold streamed
  rw [smallRun_eq, chunks_spec d hd _ _ _ _ hv hp, ← run_add d hd, Nat.div_add_mod]

private def unpack (z : ℕ) : ℕ × ℕ := (z/2,z%2)

private def highState (d e : ℕ) (s : Bool × ℕ) (st out : ℕ × ℕ) : ℕ × ℕ :=
  let r := runMod d s.1 e st.1
  let q := (r*2^90 + s.2)/d
  (r, (out.2 + bitsParity 4 q)%2)

private def suffix (d : ℕ) (s : Bool × ℕ) (hi : ℕ × ℕ) : ℕ × ℕ :=
  let n := hi.1*2^90+s.2
  (n%d, (hi.2+bitsParity 4 (n/d))%2)

private theorem suffix_eq (d : ℕ) (s : Bool × ℕ) (hi : ℕ × ℕ) :
    suffix d s hi = stepPlain d (2^90) s.2 hi := by
  simp only [suffix,stepPlain,bitsParity_spec]

private def wordOK (d e : ℕ) (s : Bool × ℕ) (st : ℕ × ℕ) (l : ℕ) (out : ℕ × ℕ) : Bool :=
  let hi := highState d e s st out
  let m := e%(l+l)
  decide (st.1<d ∧ st.2<2 ∧ hi.1<d ∧ hi.2<2) &&
    (suffix d s hi == out) &&
    (if m≤l then
      (runMod d s.1 l st.1 == st.1) && (streamed d s.1 m st == hi)
    else
      (runMod d s.1 l hi.1 == hi.1) && ((l+l-m+e)%(l+l) == 0) &&
        (streamed d s.1 (l+l-m) hi == st))

private theorem wordOK_sound (d e : ℕ) (hd : 0<d) (s : Bool × ℕ)
    (st : ℕ × ℕ) (l : ℕ) (out : ℕ × ℕ) (hw : wordOK d e s st l out = true) :
    fullWord d e st s = out := by
  let hi := highState d e s st out
  let m := e%(l+l)
  unfold wordOK at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
  obtain ⟨⟨⟨h1,h2,h3,h4⟩, hs⟩, hh⟩ := hw
  change suffix d s hi = out at hs
  rw [suffix_eq] at hs
  unfold fullWord
  suffices he : run d s.1 e st = hi by rw [he,hs]
  by_cases hdir : m≤l
  · rw [if_pos hdir] at hh
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨hrt,hg⟩ := hh
    rw [streamed_spec _ hd _ _ _ h1 h2] at hg
    have hr := runMod_ret d _ _ _ hd hrt
    have ht := run_reduce d hd s.1 l st.1 st.2 e h2 hr
    exact ht.trans hg
  · rw [if_neg hdir] at hh
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨⟨hrt,hlen⟩,hg⟩ := hh
    change streamed d s.1 (l+l-m) hi = st at hg
    rw [streamed_spec _ hd _ _ _ h3 h4] at hg
    apply run_backward d hd s.1 e l (l+l-m) 0 hi.1 hi.2 st h3 h4 (runMod_ret _ _ _ _ hd hrt) hlen
    simpa only [smallRun_eq] using hg

private inductive Chain (d e : ℕ) : List (Bool × ℕ) → List (ℕ × ℕ) → ℕ × ℕ → ℕ × ℕ → Prop
  | nil (st : ℕ × ℕ) : Chain d e [] [] st st
  | step {s ss l z zs st fin}
      (h : wordOK d e s st l (unpack z) = true)
      (rest : Chain d e ss zs (unpack z) fin) :
      Chain d e (s::ss) ((l,z)::zs) st fin

private theorem Chain.sound {d e : ℕ} (hd : 0<d) {ss cs st fin}
    (hc : Chain d e ss cs st fin) : ss.foldl (fullWord d e) st = fin := by
  induction hc with
  | nil => rfl
  | step h rest ih =>
    simp only [List.foldl_cons, wordOK_sound _ _ hd _ _ _ _ h, ih]
private structure Info where
  d : ℕ
  e : ℕ
  s : Bool × ℕ
  st : ℕ × ℕ
  ell : ℕ
  out : ℕ × ℕ
  mask : ℕ
  hiR : ℕ
  rs : List ℕ

private def hi (i : Info) : ℕ × ℕ :=
  let q := (i.hiR * 2^90 + i.s.2)/i.d
  (i.hiR, (i.out.2 + bitsParity 4 q)%2)
private def reduced (i : Info) := i.e%(i.ell+i.ell)
private def forward (i : Info) : Bool := decide (reduced i ≤ i.ell)
private def gap (i : Info) := if forward i then reduced i else i.ell+i.ell-reduced i
private def src (i : Info) := if forward i then i.st else hi i
private def dst (i : Info) := if forward i then hi i else i.st
private def off (i : Info) (t : ℕ) := min (gap i) (t*250000000)

private def snap (i : Info) (t : ℕ) : ℕ × ℕ :=
  ((if t=0 then (src i).1 else i.rs[t-1]?.getD (dst i).1),
    ((src i).2 + bitsParity 3 (i.mask%(1 <<< t)))%2)

private def Leaf (i : Info) (t : ℕ) : Prop :=
  let w := off i (t+1) - off i t
  smallRun i.d i.s.1 w (level w) (snap i t) = snap i (t+1)

private instance (i : Info) (t : ℕ) : Decidable (Leaf i t) := by
  unfold Leaf
  infer_instance

private inductive Leafs (i : Info) : ℕ → Prop
  | zero : Leafs i 0
  | next {t} (hs : Leafs i t) (h : Leaf i t) : Leafs i (t+1)

private theorem Leafs.sound {i : Info} {n : ℕ} (hs : Leafs i n) (hd : 0<i.d)
    (hv : (src i).1<i.d) (hp : (src i).2<2) (h0 : snap i 0=src i) :
    run i.d i.s.1 (off i n) (src i) = snap i n := by
  induction hs with
  | zero =>
    rw [h0, show off i 0 = 0 by simp [off]]
    exact run_zero _ _ _ _ hv hp
  | @next t hs hc ih =>
    have ht : off i t ≤ off i (t+1) := by
      unfold off
      exact min_le_min_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
    apply joinRun i.d i.s.1 (off i (t+1)) (off i t) (off i (t+1)-off i t)
      (src i) (snap i t) (snap i (t+1)) hd (by omega) ih
    simpa only [Leaf,smallRun_eq] using hc

private def basicGate (i : Info) (n : ℕ) : Bool :=
  decide (i.st.1<i.d ∧ i.st.2<2 ∧ (hi i).1<i.d ∧ (hi i).2<2 ∧
    (src i).1<i.d ∧ (src i).2<2) &&
    (snap i 0 == src i) && (snap i n == dst i) && (off i n == gap i) &&
    (suffix i.d i.s (hi i) == i.out) &&
    (if forward i then runMod i.d i.s.1 i.ell i.st.1 == i.st.1
     else (runMod i.d i.s.1 i.ell (hi i).1 == (hi i).1) &&
       ((gap i + i.e) % (i.ell+i.ell) == 0))

private def Correct (i : Info) := fullWord i.d i.e i.st i.s = i.out

private theorem valid_of_gate (i : Info) (n : ℕ) (hd : 0<i.d)
    (hg : basicGate i n=true) (hs : Leafs i n) : Correct i := by
  simp only [basicGate, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨h1,h2,h3,h4,h5,h6⟩,h0⟩,hend⟩,hlen⟩,hsuf⟩,hret⟩ := hg
  have hr := hs.sound hd h5 h6 h0
  rw [hlen,hend] at hr
  rw [suffix_eq] at hsuf
  unfold Correct fullWord
  suffices ht : run i.d i.s.1 i.e i.st = hi i by rw [ht,hsuf]
  by_cases hf : reduced i ≤ i.ell
  · have hfb : forward i = true := by simp [forward,hf]
    simp [hfb] at hret
    apply run_forward i.d hd i.s.1 i.e i.ell (reduced i) 0 i.st.1 i.st.2 (hi i)
      h2 (runMod_ret _ _ _ _ hd hret) rfl
    rw [smallRun_eq]
    simpa [gap,src,dst,hfb] using hr
  · have hfb : forward i = false := by simp [forward,hf]
    simp [hfb] at hret
    apply run_backward i.d hd i.s.1 i.e i.ell (gap i) 0 (hi i).1 (hi i).2 i.st
      h3 h4 (runMod_ret _ _ _ _ hd hret.1) hret.2
    rw [smallRun_eq]
    simpa [src,dst,hfb] using hr

private structure Cell where
  ell : ℕ
  z : ℕ
  mask : ℕ
  hiR : ℕ
  rs : List ℕ
  deriving Inhabited

private structure RowInfo where
  d : ℕ
  a : ℕ
  words : List (Bool × ℕ)
  data : List Cell

private def atWord (r : RowInfo) (j : ℕ) : Info :=
  let c := r.data[j]?.getD default
  let prev := if j=0 then (0,0) else unpack (r.data[j-1]?.getD default).z
  ⟨r.d,r.a-90,r.words[j]?.getD (false,0),prev,c.ell,unpack c.z,c.mask,c.hiR,c.rs⟩

private inductive FastChain (d e : ℕ) : List (Bool × ℕ) → List (ℕ × ℕ) → ℕ × ℕ → ℕ × ℕ → Prop
  | nil (st : ℕ × ℕ) : FastChain d e [] [] st st
  | step {s ss l z zs st fin}
      (h : fullWord d e st s = unpack z)
      (rest : FastChain d e ss zs (unpack z) fin) :
      FastChain d e (s::ss) ((l,z)::zs) st fin

private theorem FastChain.sound {d e : ℕ} {ss cs st fin} (hc : FastChain d e ss cs st fin) :
    ss.foldl (fullWord d e) st = fin := by
  induction hc with
  | nil => rfl
  | step h rest ih => simp only [List.foldl_cons,h,ih]
private def word22 : List (Bool × ℕ) :=
  [(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)]

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem falling22 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    word22.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 22 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123993) 25024) 1237940039285380274897434459) 79721795) 1237940039285380272106956538) 75289668849) 1237940039285378675180735494) 27188611869880) 1237940039285007173899321693) 4154823851430524) 1237940039247779739812264479) 276019109275035345) 1237940037650399577652540768) 7744654310169576799) 1237940010345796877563676464) 83637381699544802975) 1237939857620400754202048128) 284093315901811468799) 1237939740653477411682740224) 186244810780170239999) 1237939988194438103189684224) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide)
        have f2 := lift 1 _ f1 (by decide)
        have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide)
        have f5 := lift 4 _ f4 (by decide)
        have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide)
        have f8 := lift 7 _ f7 (by decide)
        have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide)
        have f11 := lift 10 _ f10 (by decide)
        have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide)
        have f14 := lift 13 _ f13 (by decide)
        have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide)
        have f17 := lift 16 _ f16 (by decide)
        have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide)
        have f20 := lift 19 _ f19 (by decide)
        have f21 := lift 20 _ f20 (by decide)
        have f22 := lift 21 _ f21 (by decide)
        rw [f22]
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring



private theorem cert22 (a : ℕ) (cs : List (ℕ × ℕ)) (ha : 90 ≤ a)
    (h : FastChain 2143861251406875 (a-90) word22.reverse cs (0,0) (0,0)) :
    wt ((2^a).descFactorial 22 / 2143861251406875) % 2 = 0 := by
  have hf := falling22 (2^(a-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, Nat.sub_add_cancel ha] at hf
  rw [← fullEval 2143861251406875 22 a word22 ha (by decide) (by dsimp only [word22]; decide) hf]
  exact congrArg Prod.snd (h.sound)
private def word23 : List (Bool × ℕ) :=
  [(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)]

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem falling23 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    word23.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 23 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123971) 30106) 1237940039285380274896883909) 116896625) 1237940039285380270353077026) 136717357941) 1237940039285377018808020794) 62382416421940) 1237940039284409024438184311) 12363045847086206) 1237940039156373615080792929) 1103230881185949735) 1237940031577979173601763156) 43714229649594412831) 1237939839963402053832986864) 720308216440924653695) 1237938017598003364216382656) 4280722865357147142911) 1237933490600527571830426624) 6756146673770930687999) 1237935890808600939444404224) 1124000727777607680000) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide)
        have f2 := lift 1 _ f1 (by decide)
        have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide)
        have f5 := lift 4 _ f4 (by decide)
        have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide)
        have f8 := lift 7 _ f7 (by decide)
        have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide)
        have f11 := lift 10 _ f10 (by decide)
        have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide)
        have f14 := lift 13 _ f13 (by decide)
        have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide)
        have f17 := lift 16 _ f16 (by decide)
        have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide)
        have f20 := lift 19 _ f19 (by decide)
        have f21 := lift 20 _ f20 (by decide)
        have f22 := lift 21 _ f21 (by decide)
        have f23 := lift 22 _ f22 (by decide)
        rw [f23]
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring



private theorem cert23 (a : ℕ) (cs : List (ℕ × ℕ)) (ha : 90 ≤ a)
    (h : FastChain 49308808782358125 (a-90) word23.reverse cs (0,0) (0,0)) :
    wt ((2^a).descFactorial 23 / 49308808782358125) % 2 = 0 := by
  have hf := falling23 (2^(a-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, Nat.sub_add_cancel ha] at hf
  rw [← fullEval 49308808782358125 23 a word23 ha (by decide) (by dsimp only [word23]; decide) hf]
  exact congrArg Prod.snd (h.sound)
private def word24 : List (Bool × ℕ) :=
  [(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)]

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem falling24 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    word24.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 24 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123948) 35925) 1237940039285380274896191448) 168423870) 1237940039285380267664454628) 241276443495) 1237940039285373874308788128) 137272511800830) 1237940039282974228860479668) 34701806448704205) 1237940038872023560597810168) 4070384057007569520) 1237940006203668906324919228) 220984454979433717395) 1237938834536120113161491728) 5304713715525445812975) 1237921450509025222949347648) 50779532534302850198975) 1237835033974624357446139648) 157375898285941510732799) 1237780499435104208038580224) 96538966652493066239999) 1237914187268641389922484224) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide)
        have f2 := lift 1 _ f1 (by decide)
        have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide)
        have f5 := lift 4 _ f4 (by decide)
        have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide)
        have f8 := lift 7 _ f7 (by decide)
        have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide)
        have f11 := lift 10 _ f10 (by decide)
        have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide)
        have f14 := lift 13 _ f13 (by decide)
        have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide)
        have f17 := lift 16 _ f16 (by decide)
        have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide)
        have f20 := lift 19 _ f19 (by decide)
        have f21 := lift 20 _ f20 (by decide)
        have f22 := lift 21 _ f21 (by decide)
        have f23 := lift 22 _ f22 (by decide)
        have f24 := lift 23 _ f23 (by decide)
        rw [f24]
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring



private theorem cert24 (a : ℕ) (cs : List (ℕ × ℕ)) (ha : 90 ≤ a)
    (h : FastChain 147926426347074375 (a-90) word24.reverse cs (0,0) (0,0)) :
    wt ((2^a).descFactorial 24 / 147926426347074375) % 2 = 0 := by
  have hf := falling24 (2^(a-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, Nat.sub_add_cancel ha] at hf
  rw [← fullEval 147926426347074375 24 a word24 ha (by decide) (by dsimp only [word24]; decide) hf]
  exact congrArg Prod.snd (h.sound)
private def R22_3 : RowInfo := ⟨2143861251406875,93350345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1906912141734203,0,1650697702541842,[]⟩,⟨3536379000,650712042567862,0,1916273040754018,[]⟩,⟨130977000,2467312933201818,0,928165194859175,[]⟩,⟨1178793000,2656913783943166,1,514104813413412,[]⟩,⟨196465500,3325393365337404,0,426854225092436,[]⟩,⟨196465500,3305601535482576,1,686284165342161,[]⟩,⟨1768189500,1814371050988186,1,1728776792707501,[]⟩,⟨1768189500,3169238912590762,0,2038554136299649,[]⟩,⟨589396500,361233980527837,0,694860660437150,[]⟩,⟨589396500,2398392892403351,0,138874169158374,[]⟩,⟨196465500,4143776842316124,1,269409552773867,[]⟩,⟨196465500,231144010101859,1,1924691138428266,[]⟩,⟨353637900,3171258638079358,0,343704098343364,[]⟩,⟨1768189500,3981678221038955,1,1051476875810272,[]⟩,⟨589396500,3648773061649872,1,1364630845126703,[]⟩,⟨196465500,443774534479954,1,890927751518298,[]⟩,⟨130977000,864822990377701,0,10293197403203,[]⟩,⟨1746360,3951501656791498,1,627101685592425,[]⟩,⟨83160,1553791298928751,1,1482880198676624,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_3_0 : Correct (atWord R22_3 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_3_1 : Correct (atWord R22_3 1) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_3_2 : Correct (atWord R22_3 2) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_3_3 : Correct (atWord R22_3 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_3_4 : Correct (atWord R22_3 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_3_5 : Correct (atWord R22_3 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_3_6 : Correct (atWord R22_3 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_3_7 : Correct (atWord R22_3 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_3_8 : Correct (atWord R22_3 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_3_9 : Correct (atWord R22_3 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_3_10 : Correct (atWord R22_3 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_3_11 : Correct (atWord R22_3 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_3_12 : Correct (atWord R22_3 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_3_13 : Correct (atWord R22_3 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_3_14 : Correct (atWord R22_3 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_3_15 : Correct (atWord R22_3 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_3_16 : Correct (atWord R22_3 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_3_17 : Correct (atWord R22_3 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_3_18 : Correct (atWord R22_3 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_3_19 : Correct (atWord R22_3 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_3_20 : Correct (atWord R22_3 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_3_21 : Correct (atWord R22_3 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_3_22 : Correct (atWord R22_3 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_3 : wt ((2^93350345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 93350345 (R22_3.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_3_0 (.step W22_3_1 (.step W22_3_2 (.step W22_3_3 (.step W22_3_4 (.step W22_3_5 (.step W22_3_6 (.step W22_3_7 (.step W22_3_8 (.step W22_3_9 (.step W22_3_10 (.step W22_3_11 (.step W22_3_12 (.step W22_3_13 (.step W22_3_14 (.step W22_3_15 (.step W22_3_16 (.step W22_3_17 (.step W22_3_18 (.step W22_3_19 (.step W22_3_20 (.step W22_3_21 (.step W22_3_22 (.nil _))))))))))))))))))))))))
private def R22_12 : RowInfo := ⟨2143861251406875,368912345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2185335680877952,0,1789909472113717,[1060286469556875]⟩,⟨3536379000,1318928536512862,0,106520036319643,[1317578129194601]⟩,⟨130977000,239924620051819,1,1958332289691050,[]⟩,⟨1178793000,3380814985716917,0,876055414300287,[1977473315286534]⟩,⟨196465500,2267383916591154,0,2041710752126186,[]⟩,⟨196465500,409996728387577,0,1382343013201536,[]⟩,⟨1768189500,2538272252761936,3,2090727393594376,[796492214483163]⟩,⟨1768189500,329318813324512,1,618594086666524,[510164282744093]⟩,⟨589396500,3479577618937837,1,110171228235275,[1521639537776006]⟩,⟨589396500,1451752859314601,2,1809415404020874,[450513230180793]⟩,⟨196465500,3586929764028624,1,2134847265036992,[]⟩,⟨196465500,3516541771998108,0,1423528767969516,[]⟩,⟨353637900,219969123155608,3,1011920592288364,[260308098472114]⟩,⟨1768189500,1086073413943955,2,1747535723669647,[434258418242804]⟩,⟨589396500,1978231826787372,1,529360227695453,[1339206551455727]⟩,⟨196465500,3005271094602455,0,27814780172673,[]⟩,⟨130977000,1700093607808950,1,427928506118828,[]⟩,⟨1746360,2782122792387749,0,42412253390550,[]⟩,⟨83160,4282341982537501,0,703294289074124,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_12_0 : Correct (atWord R22_12 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_12_1 : Correct (atWord R22_12 1) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_12_2 : Correct (atWord R22_12 2) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_12_3 : Correct (atWord R22_12 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_12_4 : Correct (atWord R22_12 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_12_5 : Correct (atWord R22_12 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_12_6 : Correct (atWord R22_12 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_12_7 : Correct (atWord R22_12 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_12_8 : Correct (atWord R22_12 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_12_9 : Correct (atWord R22_12 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_12_10 : Correct (atWord R22_12 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_12_11 : Correct (atWord R22_12 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_12_12 : Correct (atWord R22_12 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_12_13 : Correct (atWord R22_12 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_12_14 : Correct (atWord R22_12 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_12_15 : Correct (atWord R22_12 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_12_16 : Correct (atWord R22_12 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_12_17 : Correct (atWord R22_12 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_12_18 : Correct (atWord R22_12 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_12_19 : Correct (atWord R22_12 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_12_20 : Correct (atWord R22_12 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_12_21 : Correct (atWord R22_12 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_12_22 : Correct (atWord R22_12 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_12 : wt ((2^368912345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 368912345 (R22_12.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_12_0 (.step W22_12_1 (.step W22_12_2 (.step W22_12_3 (.step W22_12_4 (.step W22_12_5 (.step W22_12_6 (.step W22_12_7 (.step W22_12_8 (.step W22_12_9 (.step W22_12_10 (.step W22_12_11 (.step W22_12_12 (.step W22_12_13 (.step W22_12_14 (.step W22_12_15 (.step W22_12_16 (.step W22_12_17 (.step W22_12_18 (.step W22_12_19 (.step W22_12_20 (.step W22_12_21 (.step W22_12_22 (.nil _))))))))))))))))))))))))
private def R22_19 : RowInfo := ⟨2143861251406875,583238345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,496232876739202,4,945358070044342,[1060286469556875,306139762025625]⟩,⟨3536379000,409411641976612,3,1795622840458393,[473026727125226,44192283402101]⟩,⟨130977000,2318820378991818,0,853918917754175,[]⟩,⟨1178793000,132540362373166,5,1395779354035287,[873059943349659,1351960403959659]⟩,⟨196465500,2397314901524904,1,2106676244593061,[]⟩,⟨196465500,3398409381863826,1,732688088532786,[]⟩,⟨1768189500,2148479297960687,0,1895830916193751,[146837289814413,952538143870038]⟩,⟨1768189500,2408214572264513,7,1658041966136524,[315267805343468,1315763440122218]⟩,⟨589396500,2570060724401587,7,1799274032374025,[417226165839131,81208183002881]⟩,⟨589396500,1191890889447101,6,1679484419087124,[2139616034319543,1085060418187668]⟩,⟨196465500,2677412869492374,1,1680088817768867,[]⟩,⟨196465500,1307715028124358,1,319115396032641,[]⟩,⟨353637900,2688657836896858,1,102403697752114,[]⟩,⟨1768189500,2645245233148955,2,383260381865272,[1668602775113429,2035912495397804]⟩,⟨589396500,3537403645992372,2,1308946137297953,[2118792461058227,65684629503227]⟩,⟨196465500,2615478139801205,0,1976779554178923,[]⟩,⟨130977000,920507698206451,1,38135551317578,[]⟩,⟨1746360,443365063580248,1,1016894640393675,[]⟩,⟨83160,1163998344127501,0,1287983721275999,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_19_0 : Correct (atWord R22_19 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_19_1 : Correct (atWord R22_19 1) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_19_2 : Correct (atWord R22_19 2) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_19_3 : Correct (atWord R22_19 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_19_4 : Correct (atWord R22_19 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_19_5 : Correct (atWord R22_19 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_19_6 : Correct (atWord R22_19 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_19_7 : Correct (atWord R22_19 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_19_8 : Correct (atWord R22_19 8) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_19_9 : Correct (atWord R22_19 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_19_10 : Correct (atWord R22_19 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_19_11 : Correct (atWord R22_19 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_19_12 : Correct (atWord R22_19 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_19_13 : Correct (atWord R22_19 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_19_14 : Correct (atWord R22_19 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_19_15 : Correct (atWord R22_19 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_19_16 : Correct (atWord R22_19 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_19_17 : Correct (atWord R22_19 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_19_18 : Correct (atWord R22_19 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_19_19 : Correct (atWord R22_19 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_19_20 : Correct (atWord R22_19 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_19_21 : Correct (atWord R22_19 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_19_22 : Correct (atWord R22_19 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_19 : wt ((2^583238345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 583238345 (R22_19.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_19_0 (.step W22_19_1 (.step W22_19_2 (.step W22_19_3 (.step W22_19_4 (.step W22_19_5 (.step W22_19_6 (.step W22_19_7 (.step W22_19_8 (.step W22_19_9 (.step W22_19_10 (.step W22_19_11 (.step W22_19_12 (.step W22_19_13 (.step W22_19_14 (.step W22_19_15 (.step W22_19_16 (.step W22_19_17 (.step W22_19_18 (.step W22_19_19 (.step W22_19_20 (.step W22_19_21 (.step W22_19_22 (.nil _))))))))))))))))))))))))
private def R22_32 : RowInfo := ⟨2143861251406875,981272345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,421986599634203,4,908234931491842,[1060286469556875,306139762025625,574816136895000]⟩,⟨3536379000,4233094912884112,10,1563603224505268,[1048435374688976,1844664503198351,921841941445226]⟩,⟨130977000,54308927289319,0,1865524443309800,[]⟩,⟨1178793000,225348208754416,7,1442183277225912,[1272133682789034,525970571166534,680068962756534]⟩,⟨196465500,3251147088232404,0,389731086539936,[]⟩,⟨196465500,1597937162067576,0,1976313230041536,[]⟩,⟨1768189500,812046310070687,8,1227614422248751,[165398859090663,664833820088163,1995991849099413]⟩,⟨1768189500,2593830265027012,4,1750849812517774,[2097178455863468,1566344625351593,318300466857218]⟩,⟨589396500,880957920262837,1,954722630304650,[]⟩,⟨589396500,3159417232729600,1,519386339321499,[]⟩,⟨196465500,2825905423702374,1,1754335094873867,[]⟩,⟨196465500,2718394293119358,1,1024455028530141,[]⟩,⟨353637900,1760579373084359,3,1782225717252739,[1393146229859679]⟩,⟨1768189500,3703254681895204,3,912265106238397,[285765864032804,959341477375304,1946815303574054]⟩,⟨589396500,3982881308622372,1,1531684968612953,[]⟩,⟨196465500,2504108724143704,0,1921094846350173,[]⟩,⟨130977000,697768866891451,0,2070627387066953,[]⟩,⟨1746360,1612743927983999,1,1601584072595550,[]⟩,⟨83160,2723170163332501,1,2067569630878499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_32_0 : Correct (atWord R22_32 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_32_1 : Correct (atWord R22_32 1) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_32_2 : Correct (atWord R22_32 2) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_32_3 : Correct (atWord R22_32 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_32_4 : Correct (atWord R22_32 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_32_5 : Correct (atWord R22_32 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_32_6 : Correct (atWord R22_32 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_32_7 : Correct (atWord R22_32 7) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_32_8 : Correct (atWord R22_32 8) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_32_9 : Correct (atWord R22_32 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_32_10 : Correct (atWord R22_32 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_32_11 : Correct (atWord R22_32 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_32_12 : Correct (atWord R22_32 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_32_13 : Correct (atWord R22_32 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))





private theorem W22_32_14 : Correct (atWord R22_32 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_32_15 : Correct (atWord R22_32 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_32_16 : Correct (atWord R22_32 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_32_17 : Correct (atWord R22_32 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_32_18 : Correct (atWord R22_32 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_32_19 : Correct (atWord R22_32 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_32_20 : Correct (atWord R22_32 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_32_21 : Correct (atWord R22_32 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_32_22 : Correct (atWord R22_32 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_32 : wt ((2^981272345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 981272345 (R22_32.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_32_0 (.step W22_32_1 (.step W22_32_2 (.step W22_32_3 (.step W22_32_4 (.step W22_32_5 (.step W22_32_6 (.step W22_32_7 (.step W22_32_8 (.step W22_32_9 (.step W22_32_10 (.step W22_32_11 (.step W22_32_12 (.step W22_32_13 (.step W22_32_14 (.step W22_32_15 (.step W22_32_16 (.step W22_32_17 (.step W22_32_18 (.step W22_32_19 (.step W22_32_20 (.step W22_32_21 (.step W22_32_22 (.nil _))))))))))))))))))))))))
private def R22_34 : RowInfo := ⟨2143861251406875,1042508345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2389512942916702,28,1891998103133092,[1060286469556875,306139762025625,574816136895000,722764633655625]⟩,⟨3536379000,1523105798551613,6,208608667339018,[807134974097726,1297098209548976,1905605113086476,811004288922101]⟩,⟨130977000,35747358013068,1,1856243658671675,[]⟩,⟨1178793000,4197524033871916,1,1284409938377787,[344055218976534,2048019251819034,670788178118409,346674709600284]⟩,⟨196465500,2063206654552405,0,1939622121106811,[]⟩,⟨196465500,1642204310076,0,1178165751162786,[]⟩,⟨1768189500,1925740466645686,24,1784461500536251,[1817378524676913,785484020383788,1197844370220663,1218546561572538]⟩,⟨1768189500,1962736909634513,23,1435303134821524,[2041493748034718,285596345290343,875147545144718,1488410021839718]⟩,⟨589396500,621095950395337,0,824791645370900,[]⟩,⟨589396500,2472639169508350,1,175997307710874,[]⟩,⟨196465500,3178575239951124,1,1930670002998242,[]⟩,⟨196465500,3924896296075608,1,1627706030008266,[]⟩,⟨353637900,628323647233109,2,1216097854327114,[1690131338279679]⟩,⟨1768189500,3536200558408954,22,828738044495272,[1557233359455929,1618277186682179,1380687440648429,1256619769304054]⟩,⟨589396500,753168254554872,0,2060689692986078,[]⟩,⟨196465500,1167675736253704,1,1252878352405173,[]⟩,⟨130977000,2312625393925200,0,734194399176953,[]⟩,⟨1746360,2782122792387749,0,42412253390550,[]⟩,⟨83160,4282341982537501,0,703294289074124,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_34_0 : Correct (atWord R22_34 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_34_1 : Correct (atWord R22_34 1) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_34_2 : Correct (atWord R22_34 2) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_34_3 : Correct (atWord R22_34 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_34_4 : Correct (atWord R22_34 4) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_34_5 : Correct (atWord R22_34 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_34_6 : Correct (atWord R22_34 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_34_7 : Correct (atWord R22_34 7) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_34_8 : Correct (atWord R22_34 8) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_34_9 : Correct (atWord R22_34 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_34_10 : Correct (atWord R22_34 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_34_11 : Correct (atWord R22_34 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_34_12 : Correct (atWord R22_34 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_34_13 : Correct (atWord R22_34 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W22_34_14 : Correct (atWord R22_34 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_34_15 : Correct (atWord R22_34 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_34_16 : Correct (atWord R22_34 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_34_17 : Correct (atWord R22_34 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_34_18 : Correct (atWord R22_34 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_34_19 : Correct (atWord R22_34 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_34_20 : Correct (atWord R22_34 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_34_21 : Correct (atWord R22_34 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_34_22 : Correct (atWord R22_34 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_34 : wt ((2^1042508345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 1042508345 (R22_34.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_34_0 (.step W22_34_1 (.step W22_34_2 (.step W22_34_3 (.step W22_34_4 (.step W22_34_5 (.step W22_34_6 (.step W22_34_7 (.step W22_34_8 (.step W22_34_9 (.step W22_34_10 (.step W22_34_11 (.step W22_34_12 (.step W22_34_13 (.step W22_34_14 (.step W22_34_15 (.step W22_34_16 (.step W22_34_17 (.step W22_34_18 (.step W22_34_19 (.step W22_34_20 (.step W22_34_21 (.step W22_34_22 (.nil _))))))))))))))))))))))))
private def R22_48 : RowInfo := ⟨2143861251406875,1471160345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3299029837452952,28,202895298994342,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750]⟩,⟨3536379000,3991794512292862,4,1442953024209643,[1261893421365851,1751856656817101,216502308947726,1265762736190226,665855051378351]⟩,⟨130977000,4193538875893068,0,1791278166204800,[]⟩,⟨1178793000,1988697289998166,1,179996566440912,[359788958237787,1048118857905912,508072978229037]⟩,⟨196465500,2323068624419904,1,2069553106040561,[]⟩,⟨196465500,1690745008448827,1,2022717153232161,[]⟩,⟨1768189500,1146154557043186,37,1394668545735001,[518068675339413,1630035422453163,2042395772290038,2063097963641913,423435114415038]⟩,⟨1768189500,1832805924700762,36,1370337642354649,[1651700793233468,2039664641895968,485354590343468,1098617067038468,2065010506189718]⟩,⟨589396500,3089784664136587,0,2059136002241525,[1660851307347881]⟩,⟨589396500,1952915229773351,2,2059996589250249,[255616752780168]⟩,⟨196465500,1359541450878624,0,1021153108461992,[]⟩,⟨196465500,3794965311141859,0,1562740537541391,[]⟩,⟨353637900,1277978571901858,0,1540925316661489,[]⟩,⟨1768189500,2366821694005204,26,244048612293397,[1882060821790304,1943104649016554,1705514902982804,1581447231638429,1340407391354054]⟩,⟨589396500,3871511892964873,3,1476000260784203,[1060783012311977]⟩,⟨196465500,388089826651204,1,863085397603923,[]⟩,⟨130977000,753453574720201,0,2098469740981328,[]⟩,⟨1746360,2392329837586499,1,1991377027396800,[]⟩,⟨83160,2333377208531251,1,1872673153477874,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_48_0 : Correct (atWord R22_48 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_48_1 : Correct (atWord R22_48 1) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_48_2 : Correct (atWord R22_48 2) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_48_3 : Correct (atWord R22_48 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_48_4 : Correct (atWord R22_48 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_48_5 : Correct (atWord R22_48 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_48_6 : Correct (atWord R22_48 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_48_7 : Correct (atWord R22_48 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_48_8 : Correct (atWord R22_48 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_48_9 : Correct (atWord R22_48 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_48_10 : Correct (atWord R22_48 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_48_11 : Correct (atWord R22_48 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_48_12 : Correct (atWord R22_48 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_48_13 : Correct (atWord R22_48 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_48_14 : Correct (atWord R22_48 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_48_15 : Correct (atWord R22_48 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_48_16 : Correct (atWord R22_48 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_48_17 : Correct (atWord R22_48 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_48_18 : Correct (atWord R22_48 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_48_19 : Correct (atWord R22_48 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_48_20 : Correct (atWord R22_48 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_48_21 : Correct (atWord R22_48 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_48_22 : Correct (atWord R22_48 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_48 : wt ((2^1471160345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 1471160345 (R22_48.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_48_0 (.step W22_48_1 (.step W22_48_2 (.step W22_48_3 (.step W22_48_4 (.step W22_48_5 (.step W22_48_6 (.step W22_48_7 (.step W22_48_8 (.step W22_48_9 (.step W22_48_10 (.step W22_48_11 (.step W22_48_12 (.step W22_48_13 (.step W22_48_14 (.step W22_48_15 (.step W22_48_16 (.step W22_48_17 (.step W22_48_18 (.step W22_48_19 (.step W22_48_20 (.step W22_48_21 (.step W22_48_22 (.nil _))))))))))))))))))))))))
private def R22_49 : RowInfo := ⟨2143861251406875,1501778345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,4282793009094202,92,694776884814967,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625]⟩,⟨3536379000,2636799955126613,91,765455745626518,[1141243221070226,406142884288976,708383894768351,1145112535894601,1464002530257101,2069442257807726]⟩,⟨130977000,2040396839848069,0,714707148182300,[]⟩,⟨1178793000,3974785202556916,11,1173040522720287,[1046567021459037,1122365135010912,1501116934508412]⟩,⟨196465500,1729098407579905,0,1772567997620561,[]⟩,⟨196465500,892597529570077,1,1623643413792786,[]⟩,⟨1768189500,1703001635330686,37,1673092084878751,[1344058508132538,618429896897538,1643322032850663,745226545028163,1555690840266288,245078504293788]⟩,⟨1768189500,1517259247004512,37,1212564303506524,[1623858439319093,1399290501865343,763778129487218,1070774713124093,1424636366159093,973432525688468]⟩,⟨589396500,2959853679202837,3,1994170509774650,[890546182383506]⟩,⟨589396500,3753387449569600,2,816371447741499,[190651260313293]⟩,⟨196465500,3679737610409874,1,37389936820742,[]⟩,⟨196465500,2254355061213109,0,792435412577016,[]⟩,⟨353637900,2855711960383108,0,185930759495239,[]⟩,⟨1768189500,139433380855205,63,1274215707125272,[1445863943798429,1200641877966554,350520345816554,1145250353646554,597944620304054,486175424125304]⟩,⟨589396500,2256655365931122,3,668571997267328,[1172152427969477]⟩,⟨196465500,4007595835519955,0,528977150631423,[]⟩,⟨130977000,3704743089643951,1,1430253247036328,[]⟩,⟨1746360,833158018381499,0,1211791117794300,[]⟩,⟨83160,3112963118133751,0,118604856872249,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_49_0 : Correct (atWord R22_49 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_49_1 : Correct (atWord R22_49 1) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_49_2 : Correct (atWord R22_49 2) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_49_3 : Correct (atWord R22_49 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_49_4 : Correct (atWord R22_49 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_49_5 : Correct (atWord R22_49 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_49_6 : Correct (atWord R22_49 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_49_7 : Correct (atWord R22_49 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_49_8 : Correct (atWord R22_49 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_49_9 : Correct (atWord R22_49 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_49_10 : Correct (atWord R22_49 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_49_11 : Correct (atWord R22_49 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_49_12 : Correct (atWord R22_49 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_49_13 : Correct (atWord R22_49 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_49_14 : Correct (atWord R22_49 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_49_15 : Correct (atWord R22_49 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_49_16 : Correct (atWord R22_49 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_49_17 : Correct (atWord R22_49 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_49_18 : Correct (atWord R22_49 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_49_19 : Correct (atWord R22_49 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_49_20 : Correct (atWord R22_49 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_49_21 : Correct (atWord R22_49 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_49_22 : Correct (atWord R22_49 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_49 : wt ((2^1501778345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 1501778345 (R22_49.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_49_0 (.step W22_49_1 (.step W22_49_2 (.step W22_49_3 (.step W22_49_4 (.step W22_49_5 (.step W22_49_6 (.step W22_49_7 (.step W22_49_8 (.step W22_49_9 (.step W22_49_10 (.step W22_49_11 (.step W22_49_12 (.step W22_49_13 (.step W22_49_14 (.step W22_49_15 (.step W22_49_16 (.step W22_49_17 (.step W22_49_18 (.step W22_49_19 (.step W22_49_20 (.step W22_49_21 (.step W22_49_22 (.nil _))))))))))))))))))))))))
private def R22_54 : RowInfo := ⟨2143861251406875,1654868345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,626163861672952,92,1010323562511217,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625]⟩,⟨3536379000,149549672109112,31,1665691855524643,[537992219592101,109157775868976,1023930572464601,541861534416476,1167017421837101,241127684097101]⟩,⟨130977000,4137854168064319,0,1763435812290425,[]⟩,⟨1178793000,1042057256909417,6,1850537801303412,[192734834751537,1493596520535912]⟩,⟨196465500,3046969826193654,1,287642455520561,[]⟩,⟨196465500,1189582637990077,1,1772135968002786,[]⟩,⟨1768189500,199514523954436,91,921348529190626,[1186285169284413,1991986023340038,1791814587060663,587453206180038,785385715301913,393571058503788]⟩,⟨1768189500,4227248361337012,24,423697609265899,[1484646669747218,341281053119093,12034573799093,931562943552218,366626917412843,221688970000343]⟩,⟨589396500,2310198754534087,3,1669343047440275,[1326743060375381]⟩,⟨589396500,4180303542923351,3,1029829494418374,[2009685049385793]⟩,⟨196465500,2417550899624875,1,1550157832835117,[]⟩,⟨196465500,3126748817196859,0,1228632290568891,[]⟩,⟨353637900,2168933897161858,0,1986402979291489,[]⟩,⟨1768189500,1865659323546454,124,2137328678470897,[1408740805245929,1776050525530304,7131314205929,1108127215094054,1173353267867804,142786392514679]⟩,⟨589396500,2757817736389872,0,919153182496703,[1728999506256977]⟩,⟨196465500,666513365794955,1,1002297167175798,[]⟩,⟨130977000,1310300653007700,0,233032028718203,[]⟩,⟨1746360,1612743927983999,0,1601584072595550,[]⟩,⟨83160,2723170163332501,1,2067569630878499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_54_0 : Correct (atWord R22_54 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_54_1 : Correct (atWord R22_54 1) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_54_2 : Correct (atWord R22_54 2) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_54_3 : Correct (atWord R22_54 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_54_4 : Correct (atWord R22_54 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_54_5 : Correct (atWord R22_54 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_54_6 : Correct (atWord R22_54 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_54_7 : Correct (atWord R22_54 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_54_8 : Correct (atWord R22_54 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_54_9 : Correct (atWord R22_54 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_54_10 : Correct (atWord R22_54 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_54_11 : Correct (atWord R22_54 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_54_12 : Correct (atWord R22_54 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_54_13 : Correct (atWord R22_54 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_54_14 : Correct (atWord R22_54 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_54_15 : Correct (atWord R22_54 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_54_16 : Correct (atWord R22_54 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_54_17 : Correct (atWord R22_54 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_54_18 : Correct (atWord R22_54 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_54_19 : Correct (atWord R22_54 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_54_20 : Correct (atWord R22_54 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_54_21 : Correct (atWord R22_54 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_54_22 : Correct (atWord R22_54 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_54 : wt ((2^1654868345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 1654868345 (R22_54.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_54_0 (.step W22_54_1 (.step W22_54_2 (.step W22_54_3 (.step W22_54_4 (.step W22_54_5 (.step W22_54_6 (.step W22_54_7 (.step W22_54_8 (.step W22_54_9 (.step W22_54_10 (.step W22_54_11 (.step W22_54_12 (.step W22_54_13 (.step W22_54_14 (.step W22_54_15 (.step W22_54_16 (.step W22_54_17 (.step W22_54_18 (.step W22_54_19 (.step W22_54_20 (.step W22_54_21 (.step W22_54_22 (.nil _))))))))))))))))))))))))
private def R22_59 : RowInfo := ⟨2143861251406875,1807958345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1257257217065452,92,1325870240207467,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000]⟩,⟨3536379000,1950021891905363,123,422066714015893,[2078602469520851,1956033918855851,1339477250160851,2082471784345226,870032313417101,556674361793351,1653376515242726]⟩,⟨130977000,1947588993466818,1,668303224991675,[]⟩,⟨1178793000,2397051814075667,0,384173828479662,[1482763899450912,1864827906060912]⟩,⟨196465500,77118741993654,1,946578164827436,[]⟩,⟨196465500,1486567746410076,0,1920628522212786,[]⟩,⟨1768189500,2983749915391937,5,169604973502501,[571569486686251,1099324847930626,890609094840001,597828238580626,1765770510313126,982630500566251]⟩,⟨1768189500,2649514972855762,41,1778692166432149,[2121808469645899,560495054679649,824285744713399,250648099817149,1398030134936524,2001535046066524]⟩,⟨589396500,1660543829865336,6,1344515585105900,[1168472214656525,776002282159025]⟩,⟨589396500,319497133463350,3,1243287541095249,[1415547895700874,1430856563628999]⟩,⟨196465500,1155364188839874,1,919064477442617,[]⟩,⟨196465500,3999142573180609,1,1664829168560766,[]⟩,⟨353637900,1482155833940608,2,1643013947680864,[1197667346922739]⟩,⟨1768189500,3591885266237705,87,856580398409647,[704641779331522,1851030229104022,1504110229482772,1830780574362772,615500372292772,2139633535400272]⟩,⟨589396500,3258980106848623,2,1169734367726078,[1882968822791078,1124684976581078]⟩,⟨196465500,1613153398883704,1,1475617183720173,[]⟩,⟨130977000,3203580719185201,1,1179672061806953,[]⟩,⟨1746360,2392329837586499,1,1991377027396800,[]⟩,⟨83160,2333377208531251,1,1872673153477874,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_59_0 : Correct (atWord R22_59 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))









private theorem W22_59_1 : Correct (atWord R22_59 1) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))









private theorem W22_59_2 : Correct (atWord R22_59 2) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_59_3 : Correct (atWord R22_59 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_59_4 : Correct (atWord R22_59 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_59_5 : Correct (atWord R22_59 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_59_6 : Correct (atWord R22_59 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_59_7 : Correct (atWord R22_59 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_59_8 : Correct (atWord R22_59 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_59_9 : Correct (atWord R22_59 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_59_10 : Correct (atWord R22_59 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_59_11 : Correct (atWord R22_59 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_59_12 : Correct (atWord R22_59 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_59_13 : Correct (atWord R22_59 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))








private theorem W22_59_14 : Correct (atWord R22_59 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_59_15 : Correct (atWord R22_59 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_59_16 : Correct (atWord R22_59 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_59_17 : Correct (atWord R22_59 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_59_18 : Correct (atWord R22_59 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_59_19 : Correct (atWord R22_59 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_59_20 : Correct (atWord R22_59 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_59_21 : Correct (atWord R22_59 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_59_22 : Correct (atWord R22_59 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_59 : wt ((2^1807958345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 1807958345 (R22_59.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_59_0 (.step W22_59_1 (.step W22_59_2 (.step W22_59_3 (.step W22_59_4 (.step W22_59_5 (.step W22_59_6 (.step W22_59_7 (.step W22_59_8 (.step W22_59_9 (.step W22_59_10 (.step W22_59_11 (.step W22_59_12 (.step W22_59_13 (.step W22_59_14 (.step W22_59_15 (.step W22_59_16 (.step W22_59_17 (.step W22_59_18 (.step W22_59_19 (.step W22_59_20 (.step W22_59_21 (.step W22_59_22 (.nil _))))))))))))))))))))))))
private def R22_74 : RowInfo := ⟨2143861251406875,2267228345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3150537283242953,988,128649021889342,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875]⟩,⟨3536379000,3063716048480362,28,978913792303393,[268849465086476,1065078593595851,142256031842726,272718779910851,2122938239563976,1503314394882101,1987484762215226,511833578147726,351028936808351]⟩,⟨130977000,3952238475301818,1,1670627965909175,[]⟩,⟨1178793000,2174312982760667,1,272804412822162,[]⟩,⟨196465500,4030732997834904,0,779524041341186,[]⟩,⟨196465500,2377523071670077,0,222244933435911,[]⟩,⟨1768189500,2761011084076937,41,58235557845001,[153934177970626,69157753098751,779239679182501,180192929865001,735603415481251]⟩,⟨1768189500,2204037310225762,25,1555953335117149,[1286537852214649,644022116422774,601546913398399,1559238733792774,1481557196679649]⟩,⟨589396500,3999301558672837,1,370033198102775,[]⟩,⟨589396500,1600245413524600,0,1883661681125874,[]⟩,⟨196465500,1656526559298625,1,1169645662671992,[]⟩,⟨196465500,2328601338318109,0,829558551129516,[]⟩,⟨353637900,3709544147090608,1,612846852848989,[]⟩,⟨1768189500,195118088683954,4,1302058061039647,[231321762787147,1683976105617772,1949587892112772,1357460557818397,448446248806522]⟩,⟨589396500,474744715411123,1,1921477923414203,[]⟩,⟨196465500,165350995336205,1,751715981946423,[]⟩,⟨130977000,307975912090201,1,1875730909666328,[]⟩,⟨1746360,443365063580248,1,1016894640393675,[]⟩,⟨83160,1163998344127501,0,1287983721275999,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_74_0 : Correct (atWord R22_74 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W22_74_1 : Correct (atWord R22_74 1) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W22_74_2 : Correct (atWord R22_74 2) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_74_3 : Correct (atWord R22_74 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_4 : Correct (atWord R22_74 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_5 : Correct (atWord R22_74 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_6 : Correct (atWord R22_74 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_74_7 : Correct (atWord R22_74 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_74_8 : Correct (atWord R22_74 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_74_9 : Correct (atWord R22_74 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_10 : Correct (atWord R22_74 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_11 : Correct (atWord R22_74 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_12 : Correct (atWord R22_74 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_13 : Correct (atWord R22_74 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_74_14 : Correct (atWord R22_74 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_74_15 : Correct (atWord R22_74 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_16 : Correct (atWord R22_74 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_17 : Correct (atWord R22_74 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_18 : Correct (atWord R22_74 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_19 : Correct (atWord R22_74 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_20 : Correct (atWord R22_74 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_21 : Correct (atWord R22_74 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_22 : Correct (atWord R22_74 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_74 : wt ((2^2267228345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 2267228345 (R22_74.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_74_0 (.step W22_74_1 (.step W22_74_2 (.step W22_74_3 (.step W22_74_4 (.step W22_74_5 (.step W22_74_6 (.step W22_74_7 (.step W22_74_8 (.step W22_74_9 (.step W22_74_10 (.step W22_74_11 (.step W22_74_12 (.step W22_74_13 (.step W22_74_14 (.step W22_74_15 (.step W22_74_16 (.step W22_74_17 (.step W22_74_18 (.step W22_74_19 (.step W22_74_20 (.step W22_74_21 (.step W22_74_22 (.nil _))))))))))))))))))))))))
private def R22_76 : RowInfo := ⟨2143861251406875,2328464345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,830341123711703,988,1112412193530592,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875]⟩,⟨3536379000,353726934147863,848,1767780486544018,[27549064495226,517512299946476,1126019203483976,31418379319601,1575371945914601,343216315116476,1746184361623976,2108128535905226,1334792108449601]⟩,⟨130977000,3933676906025568,1,1661347181271050,[]⟩,⟨1178793000,1858766305064417,1,115031073974037,[]⟩,⟨196465500,2842792564154904,0,185553824501186,[]⟩,⟨196465500,781228113912576,0,1567958705964036,[]⟩,⟨1768189500,3874705240651936,30,615082636132501,[98249470141876,932270724444376,1336086757470001,124508222036251]⟩,⟨1768189500,1572943954833262,25,1240406657420899,[1889788853692774,941007224842774,286000235702149,18628483864024]⟩,⟨589396500,3739439588805336,0,240102213169025,[]⟩,⟨589396500,913467350303350,0,1540272649515249,[]⟩,⟨196465500,2009196375547374,0,1345980570796367,[]⟩,⟨196465500,3535103341274358,1,1432809552607641,[]⟩,⟨353637900,2577288421239358,0,46718989923364,[]⟩,⟨1768189500,28063965197705,1,1218530999296522,[454060594102147,375385471642147,1866060830369647,1580199389133397]⟩,⟨589396500,1532754164157373,0,306621396380453,[]⟩,⟨196465500,3116640510259954,1,83499488001423,[]⟩,⟨130977000,1922832439123950,0,539297921776328,[]⟩,⟨1746360,1612743927983999,0,1601584072595550,[]⟩,⟨83160,2723170163332501,1,2067569630878499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_76_0 : Correct (atWord R22_76 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W22_76_1 : Correct (atWord R22_76 1) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W22_76_2 : Correct (atWord R22_76 2) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_76_3 : Correct (atWord R22_76 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_4 : Correct (atWord R22_76 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_5 : Correct (atWord R22_76 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_6 : Correct (atWord R22_76 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_76_7 : Correct (atWord R22_76 7) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_76_8 : Correct (atWord R22_76 8) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_76_9 : Correct (atWord R22_76 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_10 : Correct (atWord R22_76 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_11 : Correct (atWord R22_76 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_12 : Correct (atWord R22_76 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_13 : Correct (atWord R22_76 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_76_14 : Correct (atWord R22_76 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_76_15 : Correct (atWord R22_76 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_16 : Correct (atWord R22_76 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_17 : Correct (atWord R22_76 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_18 : Correct (atWord R22_76 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_19 : Correct (atWord R22_76 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_20 : Correct (atWord R22_76 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_21 : Correct (atWord R22_76 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_22 : Correct (atWord R22_76 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_76 : wt ((2^2328464345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 2328464345 (R22_76.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_76_0 (.step W22_76_1 (.step W22_76_2 (.step W22_76_3 (.step W22_76_4 (.step W22_76_5 (.step W22_76_6 (.step W22_76_7 (.step W22_76_8 (.step W22_76_9 (.step W22_76_10 (.step W22_76_11 (.step W22_76_12 (.step W22_76_13 (.step W22_76_14 (.step W22_76_15 (.step W22_76_16 (.step W22_76_17 (.step W22_76_18 (.step W22_76_19 (.step W22_76_20 (.step W22_76_21 (.step W22_76_22 (.nil _))))))))))))))))))))))))
private def R22_97 : RowInfo := ⟨2143861251406875,2971442345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,50755214109202,476,722619238729342,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875,195580324128750,492388359560625]⟩,⟨3536379000,1912898753352862,1262,403505144739643,[1781617361100851,127719345145226,736226248682726,1785486675925226,1185578991113351,2097284611722101,1356391406822726,1718335581103976,944999153648351,239408481013976,54362408367101]⟩,⟨130977000,1594919177218068,0,491968316867300,[]⟩,⟨1178793000,689387440660666,0,1674202893179037,[1123641128579034,683743910014659]⟩,⟨196465500,3232585518956154,1,380450301901811,[]⟩,⟨196465500,1171021068713826,1,1762855183364661,[]⟩,⟨1768189500,2705326376248186,0,30393203930626,[1657421289346876,347581292242501]⟩,⟨1768189500,3521908728839512,1,71027793017149,[720409989289024,1915489611845899]⟩,⟨589396500,1010888905196586,7,1019688122771525,[843644752322150,451174819824650]⟩,⟨589396500,133881440700851,7,1150479694713999,[710208263203374,1644314610305874]⟩,⟨196465500,3568368194752375,1,2125566480398867,[]⟩,⟨196465500,1196345612466859,1,263430688203891,[]⟩,⟨353637900,1407909556835609,0,1605890809128364,[]⟩,⟨1768189500,417856919998954,3,1413427476697147,[648957071502772,570281949042772]⟩,⟨589396500,1922547118958622,1,501517873781078,[1521018221904203,1375266161810453]⟩,⟨196465500,1947261645856205,1,1642671307206423,[]⟩,⟨130977000,3871797213130200,1,1513780308779453,[]⟩,⟨1746360,3171915747188999,0,237308730791175,[]⟩,⟨83160,1943584253730000,1,1677776676077249,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_97_0 : Correct (atWord R22_97 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W22_97_1 : Correct (atWord R22_97 1) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))













private theorem W22_97_2 : Correct (atWord R22_97 2) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_97_3 : Correct (atWord R22_97 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_97_4 : Correct (atWord R22_97 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_97_5 : Correct (atWord R22_97 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_97_6 : Correct (atWord R22_97 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_97_7 : Correct (atWord R22_97 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_97_8 : Correct (atWord R22_97 8) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_97_9 : Correct (atWord R22_97 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_97_10 : Correct (atWord R22_97 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_97_11 : Correct (atWord R22_97 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_97_12 : Correct (atWord R22_97 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_97_13 : Correct (atWord R22_97 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_97_14 : Correct (atWord R22_97 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_97_15 : Correct (atWord R22_97 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_97_16 : Correct (atWord R22_97 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_97_17 : Correct (atWord R22_97 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_97_18 : Correct (atWord R22_97 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_97_19 : Correct (atWord R22_97 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_97_20 : Correct (atWord R22_97 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_97_21 : Correct (atWord R22_97 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_97_22 : Correct (atWord R22_97 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_97 : wt ((2^2971442345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 2971442345 (R22_97.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_97_0 (.step W22_97_1 (.step W22_97_2 (.step W22_97_3 (.step W22_97_4 (.step W22_97_5 (.step W22_97_6 (.step W22_97_7 (.step W22_97_8 (.step W22_97_9 (.step W22_97_10 (.step W22_97_11 (.step W22_97_12 (.step W22_97_13 (.step W22_97_14 (.step W22_97_15 (.step W22_97_16 (.step W22_97_17 (.step W22_97_18 (.step W22_97_19 (.step W22_97_20 (.step W22_97_21 (.step W22_97_22 (.nil _))))))))))))))))))))))))
private def R22_108 : RowInfo := ⟨2143861251406875,3308240345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2296705096535453,2524,1845594179942467,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875,195580324128750,492388359560625,368734704463125,1192772812295625]⟩,⟨3536379000,4158848635779113,10661,1526480085952768,[454465157848976,331896607183976,1859201189895851,458334472673351,1389756253152101,1076398301528351,29239203570851,1922512843142726,2067974094861476,1056117529168976,258539670405851,128299390393976,1290631528888976]⟩,⟨130977000,3636691797605569,1,1512854627061050,[]⟩,⟨1178793000,1097741964738167,1,1878380155217787,[306932080424034,479566647975909,327399146507784]⟩,⟨196465500,986635636529905,0,1401336612095561,[]⟩,⟨196465500,966843806675076,1,1660766552345286,[]⟩,⟨1768189500,255199231783187,1,949190883105001,[]⟩,⟨1768189500,50895274180763,0,479382317094649,[]⟩,⟨589396500,3869370573739087,1,305067705635900,[]⟩,⟨589396500,2788185847204600,1,333770646558999,[]⟩,⟨196465500,3364190932713625,1,2023477849379492,[]⟩,⟨196465500,1400522874505609,0,365519319223266,[]⟩,⟨353637900,1612086818874358,1,1707979440147739,[]⟩,⟨1768189500,1642920492231454,1,2025959262813397,[]⟩,⟨589396500,1310015332842373,0,195251980722953,[]⟩,⟨196465500,3172325218088704,1,111341841915798,[]⟩,⟨130977000,2034201854781450,1,594982629605078,[]⟩,⟨1746360,3171915747188999,0,237308730791175,[]⟩,⟨83160,1943584253730000,1,1677776676077249,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_108_0 : Correct (atWord R22_108 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))















private theorem W22_108_1 : Correct (atWord R22_108 1) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))















private theorem W22_108_2 : Correct (atWord R22_108 2) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_108_3 : Correct (atWord R22_108 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_108_4 : Correct (atWord R22_108 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_108_5 : Correct (atWord R22_108 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_6 : Correct (atWord R22_108 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_7 : Correct (atWord R22_108 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_8 : Correct (atWord R22_108 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_9 : Correct (atWord R22_108 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_10 : Correct (atWord R22_108 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_11 : Correct (atWord R22_108 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_12 : Correct (atWord R22_108 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_13 : Correct (atWord R22_108 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_14 : Correct (atWord R22_108 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_15 : Correct (atWord R22_108 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_16 : Correct (atWord R22_108 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_17 : Correct (atWord R22_108 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_18 : Correct (atWord R22_108 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_19 : Correct (atWord R22_108 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_20 : Correct (atWord R22_108 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_21 : Correct (atWord R22_108 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_22 : Correct (atWord R22_108 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_108 : wt ((2^3308240345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 3308240345 (R22_108.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_108_0 (.step W22_108_1 (.step W22_108_2 (.step W22_108_3 (.step W22_108_4 (.step W22_108_5 (.step W22_108_6 (.step W22_108_7 (.step W22_108_8 (.step W22_108_9 (.step W22_108_10 (.step W22_108_11 (.step W22_108_12 (.step W22_108_13 (.step W22_108_14 (.step W22_108_15 (.step W22_108_16 (.step W22_108_17 (.step W22_108_18 (.step W22_108_19 (.step W22_108_20 (.step W22_108_21 (.step W22_108_22 (.nil _))))))))))))))))))))))))
private def R22_112 : RowInfo := ⟨2143861251406875,3430712345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1944035280286702,2524,1669259271818092,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875,195580324128750,492388359560625,368734704463125,1192772812295625]⟩,⟨3536379000,3026592909927862,5276,960352223027143,[2115725608073351,1380625271292101,1682866281771476,2119594922897726,294623665853351,900063393403976,1690499653795226,827380255843976,1891639186737101,573516727986476,1307268334513976,2095825733676476,808030727706476]⟩,⟨130977000,3599568659053069,0,1494293057784800,[]⟩,⟨1178793000,466648609345667,3,1562833477521537,[594636404205909,1379802757874034,308837577231534,597255894829659]⟩,⟨196465500,2898477271983655,0,213396178415561,[]⟩,⟨196465500,2061976393973826,0,64471594587786,[]⟩,⟨1768189500,2482587544933187,0,2062885039680001,[]⟩,⟨1768189500,3076431066209513,0,1992150213109024,[]⟩,⟨589396500,3349646634004087,1,45205735768400,[]⟩,⟨589396500,1414629720762100,0,1790853834744624,[]⟩,⟨196465500,4069530565211125,0,232286414221367,[]⟩,⟨196465500,3813526880418108,1,1572021322179516,[]⟩,⟨353637900,3635297869985608,1,575723714296489,[]⟩,⟨1768189500,1308812245258954,0,1858905139327147,[]⟩,⟨589396500,3426034230334873,1,1253261429469203,[]⟩,⟨196465500,499459242308705,1,918770105432673,[]⟩,⟨130977000,976192406035201,1,65977905231953,[]⟩,⟨1746360,1222950973182748,0,1406687595194925,[]⟩,⟨83160,774205389326251,1,1093087243875374,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_112_0 : Correct (atWord R22_112 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))















private theorem W22_112_1 : Correct (atWord R22_112 1) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))















private theorem W22_112_2 : Correct (atWord R22_112 2) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_112_3 : Correct (atWord R22_112 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_112_4 : Correct (atWord R22_112 4) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_112_5 : Correct (atWord R22_112 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_112_6 : Correct (atWord R22_112 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_112_7 : Correct (atWord R22_112 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_112_8 : Correct (atWord R22_112 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_112_9 : Correct (atWord R22_112 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_112_10 : Correct (atWord R22_112 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_112_11 : Correct (atWord R22_112 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_112_12 : Correct (atWord R22_112 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_112_13 : Correct (atWord R22_112 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_112_14 : Correct (atWord R22_112 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_112_15 : Correct (atWord R22_112 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_112_16 : Correct (atWord R22_112 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_112_17 : Correct (atWord R22_112 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_112_18 : Correct (atWord R22_112 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_112_19 : Correct (atWord R22_112 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_112_20 : Correct (atWord R22_112 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_112_21 : Correct (atWord R22_112 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_112_22 : Correct (atWord R22_112 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_112 : wt ((2^3430712345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 3430712345 (R22_112.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_112_0 (.step W22_112_1 (.step W22_112_2 (.step W22_112_3 (.step W22_112_4 (.step W22_112_5 (.step W22_112_6 (.step W22_112_7 (.step W22_112_8 (.step W22_112_9 (.step W22_112_10 (.step W22_112_11 (.step W22_112_12 (.step W22_112_13 (.step W22_112_14 (.step W22_112_15 (.step W22_112_16 (.step W22_112_17 (.step W22_112_18 (.step W22_112_19 (.step W22_112_20 (.step W22_112_21 (.step W22_112_22 (.nil _))))))))))))))))))))))))
private def R22_118 : RowInfo := ⟨2143861251406875,3614420345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3558891807320452,11974,332826283928092,[2041444666243717,806754906581842,676160276179342,1377768871586842,1419820335182467,1052595130599967,2092057425315592,1245894523748092,279454952164342,1208814789414967,1684964839181842,1386563146856842,1093392753936217]⟩,⟨3536379000,3472070572557862,1798,1183091054342143,[527927329515268,1631150791700893,1485873003812143,757615095322768,492726445892143,203926301525893,1901258129606518,178307931482143,1152738905640268,89040606240268,792371917642768,1678603419189643,553154117351518]⟩,⟨130977000,3543883951224318,1,1466450703870425,[]⟩,⟨1178793000,3807731079070666,17,1089513460977162,[1269305852774037,1957635752442162,1417589872765287,1035520478451537]⟩,⟨196465500,3622378473757405,1,575346779302436,[]⟩,⟨196465500,1560814023515076,1,1957751660765286,[]⟩,⟨1768189500,1535947511844436,0,1589565023135626,[]⟩,⟨1768189500,1183151000032012,0,1045510180020274,[]⟩,⟨589396500,2570060724401586,1,1799274032374025,[]⟩,⟨589396500,3642018033912100,0,760686739912749,[]⟩,⟨196465500,839817511143624,0,761291138594492,[]⟩,⟨196465500,3145310386473108,0,1237913075207016,[]⟩,⟨353637900,238530692431858,1,1021201376926489,[]⟩,⟨1768189500,807649874800204,1,1608323954097772,[]⟩,⟨589396500,2312340073759872,0,696414351181703,[]⟩,⟨196465500,777882781452455,0,1057981875004548,[]⟩,⟨130977000,1533039484322700,1,344401444375703,[]⟩,⟨1746360,443365063580248,0,1016894640393675,[]⟩,⟨83160,1163998344127501,0,1287983721275999,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_118_0 : Correct (atWord R22_118 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))















private theorem W22_118_1 : Correct (atWord R22_118 1) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))















private theorem W22_118_2 : Correct (atWord R22_118 2) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_118_3 : Correct (atWord R22_118 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_118_4 : Correct (atWord R22_118 4) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_118_5 : Correct (atWord R22_118 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_6 : Correct (atWord R22_118 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_7 : Correct (atWord R22_118 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_8 : Correct (atWord R22_118 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_9 : Correct (atWord R22_118 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_10 : Correct (atWord R22_118 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_11 : Correct (atWord R22_118 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_12 : Correct (atWord R22_118 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_13 : Correct (atWord R22_118 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_14 : Correct (atWord R22_118 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_15 : Correct (atWord R22_118 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_16 : Correct (atWord R22_118 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_17 : Correct (atWord R22_118 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_18 : Correct (atWord R22_118 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_19 : Correct (atWord R22_118 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_20 : Correct (atWord R22_118 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_21 : Correct (atWord R22_118 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_22 : Correct (atWord R22_118 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_118 : wt ((2^3614420345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 3614420345 (R22_118.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_118_0 (.step W22_118_1 (.step W22_118_2 (.step W22_118_3 (.step W22_118_4 (.step W22_118_5 (.step W22_118_6 (.step W22_118_7 (.step W22_118_8 (.step W22_118_9 (.step W22_118_10 (.step W22_118_11 (.step W22_118_12 (.step W22_118_13 (.step W22_118_14 (.step W22_118_15 (.step W22_118_16 (.step W22_118_17 (.step W22_118_18 (.step W22_118_19 (.step W22_118_20 (.step W22_118_21 (.step W22_118_22 (.nil _))))))))))))))))))))))))
private def R22_124 : RowInfo := ⟨2143861251406875,3798128345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,886025831540453,11972,1140254547444967,[1317543464469967,1307917277040592,1483588539696217,653867669813092,1920982705641217,1860023394116842,1368156223541842,1747056894206842,1086883215681217,484913587641217,42265958233717,50130158966842,369491552162467]⟩,⟨3536379000,3917548235187862,12862,1405829885657143,[1363197946946518,1547623729957768,1708611835127143,1592885712754018,409199384149018,426665132840893,592667495630893,94780869739018,1375477736955268,924311223671518,708844855899643,1901342250504643,1388424734782768]⟩,⟨130977000,3488199243395569,1,1438608349956050,[]⟩,⟨1178793000,2861091045981916,10,616193444432787,[1102251729287787,259252163665287,944269856220912]⟩,⟨196465500,58557172717404,0,937297380189311,[]⟩,⟨196465500,1059651653056326,0,1707170475535911,[]⟩,⟨1768189500,589307478755687,1,1116245006591251,[1121319676817538]⟩,⟨1768189500,3577593436668262,3,98870146931524,[1679543147147843]⟩,⟨589396500,1790474814799086,1,1409481077572775,[1001915598041006]⟩,⟨589396500,1581683844248350,2,1874380896487749,[1749823079518293]⟩,⟨196465500,1897826959889875,0,1290295862967617,[]⟩,⟨196465500,2477093892528109,1,903804828234516,[]⟩,⟨353637900,1129486017691858,2,1466679039556489,[47432457331554]⟩,⟨1768189500,306487504341455,1,1357742768868397,[889016865510929]⟩,⟨589396500,1198645917184873,2,139567272894203,[949413596654477]⟩,⟨196465500,1056306320596204,0,1197193644576423,[]⟩,⟨130977000,2089886562610200,1,622824983519453,[]⟩,⟨1746360,3951501656791498,0,627101685592425,[]⟩,⟨83160,1553791298928751,1,1482880198676624,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_124_0 : Correct (atWord R22_124 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))















private theorem W22_124_1 : Correct (atWord R22_124 1) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))















private theorem W22_124_2 : Correct (atWord R22_124 2) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_124_3 : Correct (atWord R22_124 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_124_4 : Correct (atWord R22_124 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_124_5 : Correct (atWord R22_124 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_124_6 : Correct (atWord R22_124 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_124_7 : Correct (atWord R22_124 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_124_8 : Correct (atWord R22_124 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_124_9 : Correct (atWord R22_124 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_124_10 : Correct (atWord R22_124 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_124_11 : Correct (atWord R22_124 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_124_12 : Correct (atWord R22_124 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_124_13 : Correct (atWord R22_124 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_124_14 : Correct (atWord R22_124 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_124_15 : Correct (atWord R22_124 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_124_16 : Correct (atWord R22_124 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_124_17 : Correct (atWord R22_124 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_124_18 : Correct (atWord R22_124 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_124_19 : Correct (atWord R22_124 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_124_20 : Correct (atWord R22_124 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_124_21 : Correct (atWord R22_124 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_124_22 : Correct (atWord R22_124 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_124 : wt ((2^3798128345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 3798128345 (R22_124.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_124_0 (.step W22_124_1 (.step W22_124_2 (.step W22_124_3 (.step W22_124_4 (.step W22_124_5 (.step W22_124_6 (.step W22_124_7 (.step W22_124_8 (.step W22_124_9 (.step W22_124_10 (.step W22_124_11 (.step W22_124_12 (.step W22_124_13 (.step W22_124_14 (.step W22_124_15 (.step W22_124_16 (.step W22_124_17 (.step W22_124_18 (.step W22_124_19 (.step W22_124_20 (.step W22_124_21 (.step W22_124_22 (.nil _))))))))))))))))))))))))
private def R22_130 : RowInfo := ⟨2143861251406875,3981836345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2500882358574202,339,1947682810961842,[593642262696217,1809079647499342,147155551806217,2073827719446217,278283824693092,523590406226842,644255021768092,104358013258717,1894311479198092,1904873637274342,543428328692467,857558422483717]⟩,⟨3536379000,75303395004113,2823,1628568716972143,[54607312970893,1464096668214643,1931350666442143,284295078778393,325672322405893,649403964155893,1427938113062143,11253807995893,1598216568270268,1759581841102768,625317794156518,2124081081819643]⟩,⟨130977000,3432514535566818,1,1410765996041675,[]⟩,⟨1178793000,1914451012893167,0,142873427888412,[935197605801537,704729826295287]⟩,⟨196465500,782458374491155,0,1299247981076186,[]⟩,⟨196465500,558489282597577,1,1456589290306536,[]⟩,⟨1768189500,3930389948480687,0,642924990046876,[1789536170762538]⟩,⟨1768189500,1684313370490762,2,1296091365249649,[1512489023661593]⟩,⟨589396500,1010888905196587,3,1019688122771525,[667807351068506]⟩,⟨589396500,3809072157398351,3,844213801655874,[1360030124717043]⟩,⟨196465500,2955836408636125,0,1819300587340742,[]⟩,⟨196465500,1808877398583109,0,569696581262016,[]⟩,⟨353637900,2020441342951859,0,1912156702186489,[241746529195864]⟩,⟨1768189500,4093047636696455,0,1107161583639022,[415696848966554]⟩,⟨589396500,84951760609872,2,1726581446013578,[1617630090599477]⟩,⟨196465500,1334729859739955,1,1336405414148298,[]⟩,⟨130977000,2646733640897701,1,901248522663203,[]⟩,⟨1746360,3171915747188999,1,237308730791175,[]⟩,⟨83160,1943584253730000,1,1677776676077249,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_130_0 : Correct (atWord R22_130 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))














private theorem W22_130_1 : Correct (atWord R22_130 1) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))














private theorem W22_130_2 : Correct (atWord R22_130 2) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_130_3 : Correct (atWord R22_130 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_130_4 : Correct (atWord R22_130 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_130_5 : Correct (atWord R22_130 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_130_6 : Correct (atWord R22_130 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_130_7 : Correct (atWord R22_130 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_130_8 : Correct (atWord R22_130 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_130_9 : Correct (atWord R22_130 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_130_10 : Correct (atWord R22_130 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_130_11 : Correct (atWord R22_130 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_130_12 : Correct (atWord R22_130 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_130_13 : Correct (atWord R22_130 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_130_14 : Correct (atWord R22_130 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_130_15 : Correct (atWord R22_130 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_130_16 : Correct (atWord R22_130 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_130_17 : Correct (atWord R22_130 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_130_18 : Correct (atWord R22_130 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_130_19 : Correct (atWord R22_130 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_130_20 : Correct (atWord R22_130 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_130_21 : Correct (atWord R22_130 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_130_22 : Correct (atWord R22_130 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_130 : wt ((2^3981836345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 3981836345 (R22_130.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_130_0 (.step W22_130_1 (.step W22_130_2 (.step W22_130_3 (.step W22_130_4 (.step W22_130_5 (.step W22_130_6 (.step W22_130_7 (.step W22_130_8 (.step W22_130_9 (.step W22_130_10 (.step W22_130_11 (.step W22_130_12 (.step W22_130_13 (.step W22_130_14 (.step W22_130_15 (.step W22_130_16 (.step W22_130_17 (.step W22_130_18 (.step W22_130_19 (.step W22_130_20 (.step W22_130_21 (.step W22_130_22 (.nil _))))))))))))))))))))))))
private def R22_158 : RowInfo := ⟨2143861251406875,4839140345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,32193644832953,361,713338454091217,[1503159157232467,574735290628717,1056672446342467,839483362575592,1187800719229342,1433107300763092,1553771916304342,1013874907794967]⟩,⟨3536379000,724958319672862,80,1953396179306518,[379434775305268,1788924130549018,112316877369643,609122541112768,650499784740268,974231426490268,1752765575396518,336081270330268]⟩,⟨130977000,3172652565699318,0,1280835011107925,[]⟩,⟨1178793000,1784520027959417,0,77907935421537,[]⟩,⟨196465500,1302182314226154,0,1559109950943686,[]⟩,⟨196465500,3936694890875076,1,1001830843038411,[]⟩,⟨1768189500,2371218129275687,9,2007200331851251,[1334777723494413,1834212684491913,1021509462096288,735945760390038,627612376453788]⟩,⟨1768189500,1424451400623263,35,1166160380315899,[732903114059093,202069283547218,1097886376459718,179819387864093,227415147840968]⟩,⟨589396500,1660543829865336,1,1344515585105900,[]⟩,⟨589396500,2769624277928350,0,324489861920874,[]⟩,⟨196465500,3605491333304874,1,266798268242,[]⟩,⟨196465500,1549015428715609,1,439765596328266,[]⟩,⟨353637900,3319751192289358,1,417950375448364,[]⟩,⟨1768189500,1754289907888954,59,2081643970642147,[1065351773635304,1738927386977804,582539961769679,764738183483429,1136230129315304]⟩,⟨589396500,2033916534616122,1,557202581609828,[]⟩,⟨196465500,4063280543348704,1,556819504545798,[]⟩,⟨130977000,3816112505301451,0,1485937954865078,[]⟩,⟨1746360,2392329837586499,1,1991377027396800,[]⟩,⟨83160,2333377208531251,1,1872673153477874,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_158_0 : Correct (atWord R22_158 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W22_158_1 : Correct (atWord R22_158 1) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))










private theorem W22_158_2 : Correct (atWord R22_158 2) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_158_3 : Correct (atWord R22_158 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_4 : Correct (atWord R22_158 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_5 : Correct (atWord R22_158 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_6 : Correct (atWord R22_158 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_158_7 : Correct (atWord R22_158 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_158_8 : Correct (atWord R22_158 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_158_9 : Correct (atWord R22_158 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_10 : Correct (atWord R22_158 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_11 : Correct (atWord R22_158 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_12 : Correct (atWord R22_158 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_13 : Correct (atWord R22_158 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_158_14 : Correct (atWord R22_158 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_158_15 : Correct (atWord R22_158 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_16 : Correct (atWord R22_158 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_17 : Correct (atWord R22_158 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_18 : Correct (atWord R22_158 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_19 : Correct (atWord R22_158 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_20 : Correct (atWord R22_158 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_21 : Correct (atWord R22_158 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_22 : Correct (atWord R22_158 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_158 : wt ((2^4839140345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4839140345 (R22_158.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_158_0 (.step W22_158_1 (.step W22_158_2 (.step W22_158_3 (.step W22_158_4 (.step W22_158_5 (.step W22_158_6 (.step W22_158_7 (.step W22_158_8 (.step W22_158_9 (.step W22_158_10 (.step W22_158_11 (.step W22_158_12 (.step W22_158_13 (.step W22_158_14 (.step W22_158_15 (.step W22_158_16 (.step W22_158_17 (.step W22_158_18 (.step W22_158_19 (.step W22_158_20 (.step W22_158_21 (.step W22_158_22 (.nil _))))))))))))))))))))))))
private def R22_159 : RowInfo := ⟨2143861251406875,4869758345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1015956816474202,245,1205220039911842,[1382508956936842,1372882769507467,1548554032163092,718833162279967,1985948198108092,1924988886583717,1433121716008717,1812022386673717]⟩,⟨3536379000,3657686265320363,487,1275898900723393,[1233266962012768,1417692745024018,1578680850193393,1462954727820268,279268399215268,296734147907143,462736510697143,2108711136212143]⟩,⟨130977000,1019510529654318,1,204263993085425,[]⟩,⟨1178793000,3770607940518166,1,1070951891700912,[]⟩,⟨196465500,708212097386155,0,1262124842523686,[]⟩,⟨196465500,3138547411996326,1,602757103599036,[]⟩,⟨1768189500,2928065207563186,45,141762619588126,[16906304880663,822607158936288,622435722656913,1561935593183163,1759868102305038]⟩,⟨1768189500,1108904722927012,8,1008387041467774,[705060760144718,1705556394923468,1376309915603468,151977033949718,1730902259217218]⟩,⟨589396500,1530612844931586,0,1279550092639025,[]⟩,⟨589396500,282373994910851,1,1224725971818999,[]⟩,⟨196465500,1637964990022375,1,1160364878033867,[]⟩,⟨196465500,8405178786859,1,1813321722770766,[]⟩,⟨353637900,609762077956859,0,1206817069688989,[]⟩,⟨1768189500,3814624097552704,39,967949814067147,[629154895643429,996464615927804,1371406656010304,328541305491554,393767358265304]⟩,⟨589396500,419060007582372,1,1893635569499828,[]⟩,⟨196465500,3395064049403704,1,222711257573298,[]⟩,⟨130977000,2479679517411450,0,817721460920078,[]⟩,⟨1746360,833158018381499,1,1211791117794300,[]⟩,⟨83160,3112963118133751,0,118604856872249,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_159_0 : Correct (atWord R22_159 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W22_159_1 : Correct (atWord R22_159 1) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))










private theorem W22_159_2 : Correct (atWord R22_159 2) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_159_3 : Correct (atWord R22_159 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_4 : Correct (atWord R22_159 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_5 : Correct (atWord R22_159 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_6 : Correct (atWord R22_159 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_159_7 : Correct (atWord R22_159 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_159_8 : Correct (atWord R22_159 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_159_9 : Correct (atWord R22_159 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_10 : Correct (atWord R22_159 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_11 : Correct (atWord R22_159 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_12 : Correct (atWord R22_159 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_13 : Correct (atWord R22_159 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_159_14 : Correct (atWord R22_159 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_159_15 : Correct (atWord R22_159 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_16 : Correct (atWord R22_159 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_17 : Correct (atWord R22_159 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_18 : Correct (atWord R22_159 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_19 : Correct (atWord R22_159 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_20 : Correct (atWord R22_159 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_21 : Correct (atWord R22_159 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_22 : Correct (atWord R22_159 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_159 : wt ((2^4869758345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4869758345 (R22_159.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_159_0 (.step W22_159_1 (.step W22_159_2 (.step W22_159_3 (.step W22_159_4 (.step W22_159_5 (.step W22_159_6 (.step W22_159_7 (.step W22_159_8 (.step W22_159_9 (.step W22_159_10 (.step W22_159_11 (.step W22_159_12 (.step W22_159_13 (.step W22_159_14 (.step W22_159_15 (.step W22_159_16 (.step W22_159_17 (.step W22_159_18 (.step W22_159_19 (.step W22_159_20 (.step W22_159_21 (.step W22_159_22 (.nil _))))))))))))))))))))))))
private def R22_163 : RowInfo := ⟨2143861251406875,4992230345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,663287000225453,349,1028885131787467,[899908155754342,277750182208717,1372219124038717,236232361097467,890815610809342,1748653978459342,950520914826217,716889799374967]⟩,⟨3536379000,2525430539469113,40,709771037797768,[360873206029018,2076628454330893,1012552987267768,590560971836518,938204108522143,1874467536388393,1734204006120268,623785594112143]⟩,⟨130977000,982387391101819,1,185702423809175,[]⟩,⟨1178793000,3139514585125667,2,755405214004662,[511109342462784]⟩,⟨196465500,2620053732839904,0,74184408843686,[]⟩,⟨196465500,4233679999295076,1,1150323397248411,[]⟩,⟨1768189500,867731017899436,49,1255456776163126,[1177004384646288,1063907559527538,1170002016306288,578172421541913,2001168502896288]⟩,⟨1768189500,4134440514955763,39,377293686075274,[593691344487218,1287921086207843,346142820771593,40607618292218,1313266950501593]⟩,⟨589396500,1010888905196587,1,1019688122771525,[974073244126631]⟩,⟨589396500,3196540371282100,1,537947908597749,[1360030124717043]⟩,⟨196465500,2343304622519875,1,1513034694282617,[]⟩,⟨196465500,2421409184699359,0,875962474320141,[]⟩,⟨353637900,2632973129068108,1,74561343837739,[]⟩,⟨1768189500,3480515850580205,28,800895690580897,[1028228635082804,170474783134679,239150930159054,727615044930929,1711638776879054]⟩,⟨589396500,2535078905074873,3,807783766839203,[1005098304483227]⟩,⟨196465500,722198073623704,0,1030139521090173,[]⟩,⟨130977000,1421670068665200,1,288716736546953,[]⟩,⟨1746360,3171915747188999,0,237308730791175,[]⟩,⟨83160,1943584253730000,1,1677776676077249,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_163_0 : Correct (atWord R22_163 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W22_163_1 : Correct (atWord R22_163 1) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))










private theorem W22_163_2 : Correct (atWord R22_163 2) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_163_3 : Correct (atWord R22_163 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_163_4 : Correct (atWord R22_163 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_163_5 : Correct (atWord R22_163 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_163_6 : Correct (atWord R22_163 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_163_7 : Correct (atWord R22_163 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_163_8 : Correct (atWord R22_163 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_163_9 : Correct (atWord R22_163 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_163_10 : Correct (atWord R22_163 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_163_11 : Correct (atWord R22_163 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_163_12 : Correct (atWord R22_163 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_163_13 : Correct (atWord R22_163 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_163_14 : Correct (atWord R22_163 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_163_15 : Correct (atWord R22_163 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_163_16 : Correct (atWord R22_163 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_163_17 : Correct (atWord R22_163 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_163_18 : Correct (atWord R22_163 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_163_19 : Correct (atWord R22_163 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_163_20 : Correct (atWord R22_163 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_163_21 : Correct (atWord R22_163 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_163_22 : Correct (atWord R22_163 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_163 : wt ((2^4992230345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4992230345 (R22_163.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_163_0 (.step W22_163_1 (.step W22_163_2 (.step W22_163_3 (.step W22_163_4 (.step W22_163_5 (.step W22_163_6 (.step W22_163_7 (.step W22_163_8 (.step W22_163_9 (.step W22_163_10 (.step W22_163_11 (.step W22_163_12 (.step W22_163_13 (.step W22_163_14 (.step W22_163_15 (.step W22_163_16 (.step W22_163_17 (.step W22_163_18 (.step W22_163_19 (.step W22_163_20 (.step W22_163_21 (.step W22_163_22 (.nil _))))))))))))))))))))))))
private def R22_172 : RowInfo := ⟨2143861251406875,5267792345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,941710539369203,212,1168096901359342,[1957917604500592,1029493737896842,1511430893610592,1294241809843717,1642559166497467,1887865748031217,2008530363572467]⟩,⟨3536379000,3193647033414112,45,1043879284770268,[1613779132175893,879407236012768,1346661234240268,1843466897983393,1884844141610893,64714531954018,843248680860268]⟩,⟨130977000,3042721580765568,0,1215869518641050,[]⟩,⟨1178793000,3863415786899417,3,1117355814891537,[622478758120284,2020176897904659]⟩,⟨196465500,1562044284093654,1,1689040935877436,[]⟩,⟨196465500,1338075192200077,1,1846382245107786,[]⟩,⟨1768189500,1591632219673187,35,1617407377050001,[35467874156913,534902835154413,1866060864165663,1580497162459413,1472163778523163,467817335608788]⟩,⟨1768189500,1294520415689512,107,1101194887849024,[343110159257843,1956137580152843,708093421658468,1933887684469718,1981483444446593,917747817859718]⟩,⟨589396500,4129232543606586,4,434998690569650,[472910873667881,1361956463064131]⟩,⟨589396500,2249900338193350,4,64627892053374,[775340692515168,1864646327790168]⟩,⟨196465500,1786457544232374,0,1234611155138867,[]⟩,⟨196465500,1419084443781858,0,374800103861391,[]⟩,⟨353637900,3969406116958109,1,742777837782739,[743491305190929]⟩,⟨1768189500,584911043485205,2,1496954538440272,[1390179235969679,2063754849312179,907367424104054,1089565645817804,1461057591649679,1043022502412804]⟩,⟨589396500,864537670212373,2,2116374400814828,[2007423045400727,1791910572194477]⟩,⟨196465500,3283694633746205,1,167026549744548,[]⟩,⟨130977000,2256940686096450,1,706352045262578,[]⟩,⟨1746360,2002536882785249,0,1796480549996175,[]⟩,⟨83160,384412434525001,0,898190766474749,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_172_0 : Correct (atWord R22_172 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))









private theorem W22_172_1 : Correct (atWord R22_172 1) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))









private theorem W22_172_2 : Correct (atWord R22_172 2) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_172_3 : Correct (atWord R22_172 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_172_4 : Correct (atWord R22_172 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_172_5 : Correct (atWord R22_172 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_172_6 : Correct (atWord R22_172 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_172_7 : Correct (atWord R22_172 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_172_8 : Correct (atWord R22_172 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_172_9 : Correct (atWord R22_172 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_172_10 : Correct (atWord R22_172 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_172_11 : Correct (atWord R22_172 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_172_12 : Correct (atWord R22_172 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_172_13 : Correct (atWord R22_172 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))








private theorem W22_172_14 : Correct (atWord R22_172 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_172_15 : Correct (atWord R22_172 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_172_16 : Correct (atWord R22_172 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_172_17 : Correct (atWord R22_172 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_172_18 : Correct (atWord R22_172 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_172_19 : Correct (atWord R22_172 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_172_20 : Correct (atWord R22_172 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_172_21 : Correct (atWord R22_172 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_172_22 : Correct (atWord R22_172 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_172 : wt ((2^5267792345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 5267792345 (R22_172.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_172_0 (.step W22_172_1 (.step W22_172_2 (.step W22_172_3 (.step W22_172_4 (.step W22_172_5 (.step W22_172_6 (.step W22_172_7 (.step W22_172_8 (.step W22_172_9 (.step W22_172_10 (.step W22_172_11 (.step W22_172_12 (.step W22_172_13 (.step W22_172_14 (.step W22_172_15 (.step W22_172_16 (.step W22_172_17 (.step W22_172_18 (.step W22_172_19 (.step W22_172_20 (.step W22_172_21 (.step W22_172_22 (.nil _))))))))))))))))))))))))
private def R22_179 : RowInfo := ⟨2143861251406875,5482118345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3540330238044203,7,323545499289967,[1113366202431217,184942335827467,666879491541217,449690407774342,798007764428092,1043314345961842]⟩,⟨3536379000,2284130138877862,19,589120837502143,[1159020684907768,424648788744643,891902786972143,1388708450715268,1430085694342768,1753817336092768]⟩,⟨130977000,833894836891818,1,111456146704175,[]⟩,⟨1178793000,615141163555666,12,1637079754626537,[1661926637590284,915763525967784,1069861917557784]⟩,⟨196465500,1691975269027405,0,1754006428344311,[]⟩,⟨196465500,38765342862576,1,1196727320439036,[]⟩,⟨1768189500,1201839264871936,5,1422510899649376,[1518209519775001,1433433094903126,2143515020986876,1544468271669376,2099878757285626,91675175306251]⟩,⟨1768189500,3373416174629512,59,2140642767319024,[1871227284416524,1228711548624649,1186236345600274,66914587774,2066246628881524,219624395546524]⟩,⟨589396500,3219715649070336,0,2124101494708400,[1948058124259025]⟩,⟨589396500,1990038368325851,1,2078558158526499,[1332020833957749]⟩,⟨196465500,876940649696125,1,779852707870742,[]⟩,⟨196465500,3497980202721858,0,1414247983331391,[]⟩,⟨353637900,2150372327885608,0,1977122194653364,[]⟩,⟨1768189500,2144082862690205,28,132679196635897,[1205804149790272,514597241214022,780209027709022,188081693414647,1422928635809647,1415732333626522]⟩,⟨589396500,2423709489417372,2,752099059010453,[852801727959203]⟩,⟨196465500,2893901678944954,1,2115991323750798,[]⟩,⟨130977000,1477354776493950,1,316559090461328,[]⟩,⟨1746360,3951501656791498,0,627101685592425,[]⟩,⟨83160,1553791298928751,1,1482880198676624,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_179_0 : Correct (atWord R22_179 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_179_1 : Correct (atWord R22_179 1) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_179_2 : Correct (atWord R22_179 2) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_179_3 : Correct (atWord R22_179 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_179_4 : Correct (atWord R22_179 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_179_5 : Correct (atWord R22_179 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_179_6 : Correct (atWord R22_179 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_179_7 : Correct (atWord R22_179 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_179_8 : Correct (atWord R22_179 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_179_9 : Correct (atWord R22_179 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_179_10 : Correct (atWord R22_179 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_179_11 : Correct (atWord R22_179 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_179_12 : Correct (atWord R22_179 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_179_13 : Correct (atWord R22_179 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_179_14 : Correct (atWord R22_179 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_179_15 : Correct (atWord R22_179 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_179_16 : Correct (atWord R22_179 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_179_17 : Correct (atWord R22_179 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_179_18 : Correct (atWord R22_179 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_179_19 : Correct (atWord R22_179 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_179_20 : Correct (atWord R22_179 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_179_21 : Correct (atWord R22_179 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_179_22 : Correct (atWord R22_179 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_179 : wt ((2^5482118345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 5482118345 (R22_179.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_179_0 (.step W22_179_1 (.step W22_179_2 (.step W22_179_3 (.step W22_179_4 (.step W22_179_5 (.step W22_179_6 (.step W22_179_7 (.step W22_179_8 (.step W22_179_9 (.step W22_179_10 (.step W22_179_11 (.step W22_179_12 (.step W22_179_13 (.step W22_179_14 (.step W22_179_15 (.step W22_179_16 (.step W22_179_17 (.step W22_179_18 (.step W22_179_19 (.step W22_179_20 (.step W22_179_21 (.step W22_179_22 (.nil _))))))))))))))))))))))))
private def R22_181 : RowInfo := ⟨2143861251406875,5543354345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1220134078512952,19,1307308670931217,[872065801839967,1781237293584967,1650642663182467,208390007183092,250441470778717,2027077517603092]⟩,⟨3536379000,3861863527359112,61,1377987531742768,[722823806915893,1826047269101518,1680769481212768,952511572723393,687622923292768,398822778926518]⟩,⟨130977000,815333267615569,1,102175362066050,[]⟩,⟨1178793000,299594485859417,13,1479306415778412,[733848173777784,293950955213409,1060581132919659]⟩,⟨196465500,504034835347404,0,1160036211504311,[]⟩,⟨196465500,2730192887918826,1,398579841560286,[]⟩,⟨1768189500,2315533421446936,107,1979357977936876,[1462524811946251,152684814841876,556500847867501,1488783563840626,819130477224376,648522253593751]⟩,⟨1768189500,2742322819237012,124,1825096089622774,[330617034487774,1525696657044649,870689667904024,603317916065899,219370485894649,2047938969257149]⟩,⟨589396500,2959853679202836,2,1994170509774650,[1818127139325275]⟩,⟨589396500,1303260305104600,0,1735169126915874,[1294897695405249]⟩,⟨196465500,1229610465944874,0,956187615995117,[]⟩,⟨196465500,416759702864359,0,2017498984809516,[]⟩,⟨353637900,1018116602034359,1,1410994331727739,[]⟩,⟨1768189500,1977028739203955,114,49152134892772,[1428542981105272,1349867858645272,696681965965897,410820524729647,114338001834022,1332205271883397]⟩,⟨589396500,3481718938163622,1,1281103783383578,[156742880099828]⟩,⟨196465500,1557468691054954,0,1447774829805798,[]⟩,⟨130977000,3092211303527700,0,1123987353978203,[]⟩,⟨1746360,833158018381499,1,1211791117794300,[]⟩,⟨83160,3112963118133751,0,118604856872249,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_181_0 : Correct (atWord R22_181 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_181_1 : Correct (atWord R22_181 1) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_181_2 : Correct (atWord R22_181 2) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_181_3 : Correct (atWord R22_181 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_181_4 : Correct (atWord R22_181 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_181_5 : Correct (atWord R22_181 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_181_6 : Correct (atWord R22_181 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_181_7 : Correct (atWord R22_181 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_181_8 : Correct (atWord R22_181 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_181_9 : Correct (atWord R22_181 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_181_10 : Correct (atWord R22_181 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_181_11 : Correct (atWord R22_181 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_181_12 : Correct (atWord R22_181 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_181_13 : Correct (atWord R22_181 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_181_14 : Correct (atWord R22_181 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_181_15 : Correct (atWord R22_181 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_181_16 : Correct (atWord R22_181 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_181_17 : Correct (atWord R22_181 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_181_18 : Correct (atWord R22_181 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_181_19 : Correct (atWord R22_181 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_181_20 : Correct (atWord R22_181 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_181_21 : Correct (atWord R22_181 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_181_22 : Correct (atWord R22_181 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_181 : wt ((2^5543354345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 5543354345 (R22_181.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_181_0 (.step W22_181_1 (.step W22_181_2 (.step W22_181_3 (.step W22_181_4 (.step W22_181_5 (.step W22_181_6 (.step W22_181_7 (.step W22_181_8 (.step W22_181_9 (.step W22_181_10 (.step W22_181_11 (.step W22_181_12 (.step W22_181_13 (.step W22_181_14 (.step W22_181_15 (.step W22_181_16 (.step W22_181_17 (.step W22_181_18 (.step W22_181_19 (.step W22_181_20 (.step W22_181_21 (.step W22_181_22 (.nil _))))))))))))))))))))))))
private def R22_199 : RowInfo := ⟨2143861251406875,6094478345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1776981156800453,10,1585732210074967,[844223447925592,1140863153554342,1929066202326217]⟩,⟨3536379000,910574012435363,0,2046204025687768,[1084774407802768,1575466083872143,205124723750893]⟩,⟨130977000,648279144129318,1,18648300322925,[]⟩,⟨1178793000,1747396889406917,1,59346366145287,[1157936437116537,1540000443726537,387422777933412]⟩,⟨196465500,2675738440668654,0,102026762758061,[]⟩,⟨196465500,1226705776542576,1,1790697537279036,[]⟩,⟨1768189500,3763335824994437,10,559397928303751,[961362441487501,1489117802731876,1280402049641251]⟩,⟨1768189500,1350205123518262,9,1129037241763399,[1472153544977149,2054701381417774,174630820044649]⟩,⟨589396500,621095950395336,0,824791645370900,[]⟩,⟨589396500,3697702741740850,0,788529093827124,[]⟩,⟨196465500,115916309369875,1,399340537707617,[]⟩,⟨196465500,2699832723843109,1,1015174243892016,[]⟩,⟨353637900,3690982577814359,3,603566068210864,[158219467452739]⟩,⟨1768189500,473541627827705,5,1441269830611522,[1289331211533397,291858409899022,2088799661684647]⟩,⟨589396500,140636468438623,0,1754423799927953,[]⟩,⟨196465500,2392739308486204,0,1865410138521423,[]⟩,⟨130977000,475030035576451,0,1959257971409453,[]⟩,⟨1746360,2782122792387749,1,42412253390550,[]⟩,⟨83160,4282341982537501,0,703294289074124,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_199_0 : Correct (atWord R22_199 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_199_1 : Correct (atWord R22_199 1) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_199_2 : Correct (atWord R22_199 2) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_199_3 : Correct (atWord R22_199 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_199_4 : Correct (atWord R22_199 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_199_5 : Correct (atWord R22_199 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_199_6 : Correct (atWord R22_199 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_199_7 : Correct (atWord R22_199 7) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_199_8 : Correct (atWord R22_199 8) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_199_9 : Correct (atWord R22_199 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_199_10 : Correct (atWord R22_199 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_199_11 : Correct (atWord R22_199 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_199_12 : Correct (atWord R22_199 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_199_13 : Correct (atWord R22_199 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))





private theorem W22_199_14 : Correct (atWord R22_199 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_199_15 : Correct (atWord R22_199 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_199_16 : Correct (atWord R22_199 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_199_17 : Correct (atWord R22_199 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_199_18 : Correct (atWord R22_199 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_199_19 : Correct (atWord R22_199 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_199_20 : Correct (atWord R22_199 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_199_21 : Correct (atWord R22_199 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_199_22 : Correct (atWord R22_199 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_199 : wt ((2^6094478345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6094478345 (R22_199.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_199_0 (.step W22_199_1 (.step W22_199_2 (.step W22_199_3 (.step W22_199_4 (.step W22_199_5 (.step W22_199_6 (.step W22_199_7 (.step W22_199_8 (.step W22_199_9 (.step W22_199_10 (.step W22_199_11 (.step W22_199_12 (.step W22_199_13 (.step W22_199_14 (.step W22_199_15 (.step W22_199_16 (.step W22_199_17 (.step W22_199_18 (.step W22_199_19 (.step W22_199_20 (.step W22_199_21 (.step W22_199_22 (.nil _))))))))))))))))))))))))
private def R22_201 : RowInfo := ⟨2143861251406875,6155714345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3744507500082953,1,425634130309342,[602923047334342,593296859904967,768968122560592]⟩,⟨3536379000,2488307400916613,15,691209468521518,[648577529810893,833003312822143,993991417991518]⟩,⟨130977000,629717574853068,0,9367515684800,[]⟩,⟨1178793000,1431850211710666,15,2045434278704037,[387631312152162,1688492997936537,229649439085287]⟩,⟨196465500,1487798006988655,1,1651917797324936,[]⟩,⟨196465500,3918133321598827,0,992550058400286,[]⟩,⟨1768189500,589307478755687,5,1116245006591251,[905677733658751,208369522670626,1837249127928751]⟩,⟨1768189500,719111768125762,1,813490564067149,[2075404546455274,207825238430899,2002945393755274]⟩,⟨589396500,361233980527837,3,694860660437150,[1716536015176631]⟩,⟨589396500,3010924678519600,1,445140062216499,[1035202662382668]⟩,⟨196465500,468586125618625,0,575675445831992,[]⟩,⟨196465500,3906334726799359,0,1618425245370141,[]⟩,⟨353637900,2558726851963109,0,37438205285239,[]⟩,⟨1768189500,306487504341455,0,1357742768868397,[1512070042848397,1127129027330272,2005272599941522]⟩,⟨589396500,1198645917184873,2,139567272894203,[949413596654477]⟩,⟨196465500,1056306320596204,0,1197193644576423,[]⟩,⟨130977000,2089886562610200,1,622824983519453,[]⟩,⟨1746360,3951501656791498,0,627101685592425,[]⟩,⟨83160,1553791298928751,1,1482880198676624,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_201_0 : Correct (atWord R22_201 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_201_1 : Correct (atWord R22_201 1) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_201_2 : Correct (atWord R22_201 2) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_201_3 : Correct (atWord R22_201 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_201_4 : Correct (atWord R22_201 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_201_5 : Correct (atWord R22_201 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_201_6 : Correct (atWord R22_201 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_201_7 : Correct (atWord R22_201 7) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_201_8 : Correct (atWord R22_201 8) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_201_9 : Correct (atWord R22_201 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_201_10 : Correct (atWord R22_201 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_201_11 : Correct (atWord R22_201 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_201_12 : Correct (atWord R22_201 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_201_13 : Correct (atWord R22_201 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_201_14 : Correct (atWord R22_201 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_201_15 : Correct (atWord R22_201 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_201_16 : Correct (atWord R22_201 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_201_17 : Correct (atWord R22_201 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_201_18 : Correct (atWord R22_201 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_201_19 : Correct (atWord R22_201 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_201_20 : Correct (atWord R22_201 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_201_21 : Correct (atWord R22_201 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_201_22 : Correct (atWord R22_201 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_201 : wt ((2^6155714345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6155714345 (R22_201.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_201_0 (.step W22_201_1 (.step W22_201_2 (.step W22_201_3 (.step W22_201_4 (.step W22_201_5 (.step W22_201_6 (.step W22_201_7 (.step W22_201_8 (.step W22_201_9 (.step W22_201_10 (.step W22_201_11 (.step W22_201_12 (.step W22_201_13 (.step W22_201_14 (.step W22_201_15 (.step W22_201_16 (.step W22_201_17 (.step W22_201_18 (.step W22_201_19 (.step W22_201_20 (.step W22_201_21 (.step W22_201_22 (.nil _))))))))))))))))))))))))
private def R22_220 : RowInfo := ⟨2143861251406875,6737456345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,997395247197952,2,1195939255273717,[454430493124342]⟩,⟨3536379000,2469745831640363,2,681928683883393,[1864360317405268]⟩,⟨130977000,2597243918135569,1,993130687326050,[]⟩,⟨1178793000,578018025003167,1,1618518185350287,[573247004914662]⟩,⟨196465500,3065531395469904,1,296923240158686,[]⟩,⟨196465500,1616498731343826,0,1985594014679661,[]⟩,⟨1768189500,2593956960590686,1,2118569747508751,[376673009285626]⟩,⟨1768189500,3299169897524512,2,2103519628766524,[302774680573399]⟩,⟨589396500,2180267769600337,0,1604377554973400,[1428334184524025]⟩,⟨589396500,2918116832138350,3,398736139025874,[570996493631499]⟩,⟨196465500,1675088128574875,1,1178926447310117,[]⟩,⟨196465500,361074995035608,1,1989656630895141,[]⟩,⟨353637900,2521603713410608,3,18876636008989,[1717391286657739]⟩,⟨1768189500,863334582628955,3,1636166308012147,[1484227688934022]⟩,⟨589396500,530429423239872,3,1949320277328578,[518693480986703]⟩,⟨196465500,1223360444082455,1,1280720706319548,[]⟩,⟨130977000,2423994809582700,1,789879107005703,[]⟩,⟨1746360,53572108778999,0,821998162993050,[]⟩,⟨83160,3502756072935000,0,313501334272874,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_220_0 : Correct (atWord R22_220 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_220_1 : Correct (atWord R22_220 1) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_220_2 : Correct (atWord R22_220 2) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_220_3 : Correct (atWord R22_220 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_220_4 : Correct (atWord R22_220 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_220_5 : Correct (atWord R22_220 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_220_6 : Correct (atWord R22_220 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_220_7 : Correct (atWord R22_220 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_220_8 : Correct (atWord R22_220 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_220_9 : Correct (atWord R22_220 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_220_10 : Correct (atWord R22_220 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_220_11 : Correct (atWord R22_220 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_220_12 : Correct (atWord R22_220 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_220_13 : Correct (atWord R22_220 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_220_14 : Correct (atWord R22_220 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_220_15 : Correct (atWord R22_220 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_220_16 : Correct (atWord R22_220 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_220_17 : Correct (atWord R22_220 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_220_18 : Correct (atWord R22_220 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_220_19 : Correct (atWord R22_220 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_220_20 : Correct (atWord R22_220 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_220_21 : Correct (atWord R22_220 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_220_22 : Correct (atWord R22_220 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_220 : wt ((2^6737456345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6737456345 (R22_220.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_220_0 (.step W22_220_1 (.step W22_220_2 (.step W22_220_3 (.step W22_220_4 (.step W22_220_5 (.step W22_220_6 (.step W22_220_7 (.step W22_220_8 (.step W22_220_9 (.step W22_220_10 (.step W22_220_11 (.step W22_220_12 (.step W22_220_13 (.step W22_220_14 (.step W22_220_15 (.step W22_220_16 (.step W22_220_17 (.step W22_220_18 (.step W22_220_19 (.step W22_220_20 (.step W22_220_21 (.step W22_220_22 (.nil _))))))))))))))))))))))))
private def R22_221 : RowInfo := ⟨2143861251406875,6768074345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1981158418839203,0,1687820841094342,[333780292828717]⟩,⟨3536379000,1114751274474113,1,4431405300268,[574331252705893]⟩,⟨130977000,444101882090568,1,2060420920710425,[]⟩,⟨1178793000,2564105937561917,1,467700890222787,[1260025068135912]⟩,⟨196465500,2471561178629904,1,2143799383145561,[]⟩,⟨196465500,818351252465076,0,1586520275240286,[]⟩,⟨1768189500,3150804038878186,2,253132035245626,[348830655371251]⟩,⟨1768189500,2983623219828263,3,1945746289918399,[1676330807015899]⟩,⟨589396500,2050336784666586,3,1539412062506525,[1363368692057150]⟩,⟨589396500,430866549120850,2,1298972248923999,[552434924355249]⟩,⟨196465500,3995284288106125,0,195163275668867,[]⟩,⟨196465500,3108187247920608,0,1219351505930766,[]⟩,⟨353637900,4099337101891858,2,807743330249614,[1281194408665864]⟩,⟨1768189500,2923668772292705,1,522472151437147,[1595597104591522]⟩,⟨589396500,3203295399019873,2,1141892013811703,[1242594682760453]⟩,⟨196465500,555143950137455,0,946612459347048,[]⟩,⟨130977000,1087561821692700,0,121662613060703,[]⟩,⟨1746360,2782122792387749,0,42412253390550,[]⟩,⟨83160,4282341982537501,0,703294289074124,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_221_0 : Correct (atWord R22_221 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_221_1 : Correct (atWord R22_221 1) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_221_2 : Correct (atWord R22_221 2) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_221_3 : Correct (atWord R22_221 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_221_4 : Correct (atWord R22_221 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_221_5 : Correct (atWord R22_221 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_221_6 : Correct (atWord R22_221 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_221_7 : Correct (atWord R22_221 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_221_8 : Correct (atWord R22_221 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_221_9 : Correct (atWord R22_221 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_221_10 : Correct (atWord R22_221 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_221_11 : Correct (atWord R22_221 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_221_12 : Correct (atWord R22_221 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_221_13 : Correct (atWord R22_221 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_221_14 : Correct (atWord R22_221 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_221_15 : Correct (atWord R22_221 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_221_16 : Correct (atWord R22_221 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_221_17 : Correct (atWord R22_221 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_221_18 : Correct (atWord R22_221 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_221_19 : Correct (atWord R22_221 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_221_20 : Correct (atWord R22_221 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_221_21 : Correct (atWord R22_221 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_221_22 : Correct (atWord R22_221 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_221 : wt ((2^6768074345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6768074345 (R22_221.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_221_0 (.step W22_221_1 (.step W22_221_2 (.step W22_221_3 (.step W22_221_4 (.step W22_221_5 (.step W22_221_6 (.step W22_221_7 (.step W22_221_8 (.step W22_221_9 (.step W22_221_10 (.step W22_221_11 (.step W22_221_12 (.step W22_221_13 (.step W22_221_14 (.step W22_221_15 (.step W22_221_16 (.step W22_221_17 (.step W22_221_18 (.step W22_221_19 (.step W22_221_20 (.step W22_221_21 (.step W22_221_22 (.nil _))))))))))))))))))))))))
private def R22_227 : RowInfo := ⟨2143861251406875,6951782345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3596014945872952,0,351387853204342,[]⟩,⟨3536379000,1560228937104113,1,227170236615268,[]⟩,⟨130977000,388417174261818,0,2032578566796050,[]⟩,⟨1178793000,1617465904473167,1,2138242125085287,[]⟩,⟨196465500,3195462380403654,1,361888732625561,[]⟩,⟨196465500,317188882006327,1,1335939090010911,[]⟩,⟨1768189500,2204164005789436,1,1923673270108126,[]⟩,⟨1768189500,1090343153650763,1,999106256829649,[]⟩,⟨589396500,1270750875064087,0,1149619107705275,[]⟩,⟨589396500,2658254862270850,0,268805154092124,[]⟩,⟨196465500,765571234038625,0,724168000041992,[]⟩,⟨196465500,2439970753975609,1,885243258958266,[]⟩,⟨353637900,702569924338109,0,1253220992879614,[]⟩,⟨1768189500,2422506401833954,1,271890966207772,[]⟩,⟨589396500,2089601242444873,0,585044935524203,[]⟩,⟨196465500,833567489281204,0,1085824228918923,[]⟩,⟨130977000,1644408899980201,0,400086152204453,[]⟩,⟨1746360,2002536882785249,1,1796480549996175,[]⟩,⟨83160,384412434525001,0,898190766474749,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_227_0 : Correct (atWord R22_227 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_1 : Correct (atWord R22_227 1) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_2 : Correct (atWord R22_227 2) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_3 : Correct (atWord R22_227 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_4 : Correct (atWord R22_227 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_5 : Correct (atWord R22_227 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_6 : Correct (atWord R22_227 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_7 : Correct (atWord R22_227 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_8 : Correct (atWord R22_227 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_9 : Correct (atWord R22_227 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_10 : Correct (atWord R22_227 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_11 : Correct (atWord R22_227 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_12 : Correct (atWord R22_227 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_13 : Correct (atWord R22_227 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_14 : Correct (atWord R22_227 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_15 : Correct (atWord R22_227 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_16 : Correct (atWord R22_227 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_17 : Correct (atWord R22_227 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_18 : Correct (atWord R22_227 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_19 : Correct (atWord R22_227 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_20 : Correct (atWord R22_227 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_21 : Correct (atWord R22_227 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_22 : Correct (atWord R22_227 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_227 : wt ((2^6951782345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6951782345 (R22_227.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_227_0 (.step W22_227_1 (.step W22_227_2 (.step W22_227_3 (.step W22_227_4 (.step W22_227_5 (.step W22_227_6 (.step W22_227_7 (.step W22_227_8 (.step W22_227_9 (.step W22_227_10 (.step W22_227_11 (.step W22_227_12 (.step W22_227_13 (.step W22_227_14 (.step W22_227_15 (.step W22_227_16 (.step W22_227_17 (.step W22_227_18 (.step W22_227_19 (.step W22_227_20 (.step W22_227_21 (.step W22_227_22 (.nil _))))))))))))))))))))))))
private def R22_229 : RowInfo := ⟨2143861251406875,7013018345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1275818786341702,1,1335151024845592,[]⟩,⟨3536379000,3137962325585362,1,1016036930855893,[]⟩,⟨130977000,369855604985568,0,2023297782157925,[]⟩,⟨1178793000,1301919226776917,0,1980468786237162,[]⟩,⟨196465500,2007521946723655,1,1911779767192436,[]⟩,⟨196465500,3008616427062576,1,537791611132161,[]⟩,⟨1768189500,3317858162364437,1,336659096988751,[]⟩,⟨1768189500,459249798258262,1,683559579133399,[]⟩,⟨589396500,1010888905196586,1,1019688122771525,[]⟩,⟨589396500,1971476799049600,1,2069277373888374,[]⟩,⟨196465500,1118241050287374,1,900502908166367,[]⟩,⟨196465500,3646472756931859,0,1488494260436391,[]⟩,⟨353637900,3858036701300608,1,687093129953989,[]⟩,⟨1768189500,2255452278347704,1,188363904464647,[]⟩,⟨589396500,3147610691191123,1,1114049659897328,[]⟩,⟨196465500,3784857004204955,0,417607734973923,[]⟩,⟨130977000,3259265427013951,1,1207514415721328,[]⟩,⟨1746360,3171915747188999,1,237308730791175,[]⟩,⟨83160,1943584253730000,1,1677776676077249,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_229_0 : Correct (atWord R22_229 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_1 : Correct (atWord R22_229 1) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_2 : Correct (atWord R22_229 2) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_3 : Correct (atWord R22_229 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_4 : Correct (atWord R22_229 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_5 : Correct (atWord R22_229 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_6 : Correct (atWord R22_229 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_7 : Correct (atWord R22_229 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_8 : Correct (atWord R22_229 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_9 : Correct (atWord R22_229 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_10 : Correct (atWord R22_229 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_11 : Correct (atWord R22_229 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_12 : Correct (atWord R22_229 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_13 : Correct (atWord R22_229 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_14 : Correct (atWord R22_229 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_15 : Correct (atWord R22_229 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_16 : Correct (atWord R22_229 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_17 : Correct (atWord R22_229 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_18 : Correct (atWord R22_229 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_19 : Correct (atWord R22_229 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_20 : Correct (atWord R22_229 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_21 : Correct (atWord R22_229 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_22 : Correct (atWord R22_229 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_229 : wt ((2^7013018345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 7013018345 (R22_229.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_229_0 (.step W22_229_1 (.step W22_229_2 (.step W22_229_3 (.step W22_229_4 (.step W22_229_5 (.step W22_229_6 (.step W22_229_7 (.step W22_229_8 (.step W22_229_9 (.step W22_229_10 (.step W22_229_11 (.step W22_229_12 (.step W22_229_13 (.step W22_229_14 (.step W22_229_15 (.step W22_229_16 (.step W22_229_17 (.step W22_229_18 (.step W22_229_19 (.step W22_229_20 (.step W22_229_21 (.step W22_229_22 (.nil _))))))))))))))))))))))))
private def R22_230 : RowInfo := ⟨2143861251406875,7043636345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2259581957982952,0,1827032610666217,[]⟩,⟨3536379000,1782967768419113,1,338539652272768,[]⟩,⟨130977000,2504436071754318,1,946726764135425,[]⟩,⟨1178793000,3288007139335667,0,829651491109662,[]⟩,⟨196465500,1413551729883654,0,1614794658772436,[]⟩,⟨196465500,2210468948183827,1,138717871692786,[]⟩,⟨1768189500,3874705240651936,1,615082636132501,[]⟩,⟨1768189500,143703120562012,0,525786240285274,[]⟩,⟨589396500,880957920262836,0,954722630304650,[]⟩,⟨589396500,3771949018845850,0,825652232379624,[]⟩,⟨196465500,3438437209818625,0,2060600987931992,[]⟩,⟨196465500,2105862507003109,0,718189135472016,[]⟩,⟨353637900,1148047586968108,0,1475959824194614,[]⟩,⟨1768189500,28063965197705,1,1218530999296522,[]⟩,⟨589396500,1532754164157373,0,306621396380453,[]⟩,⟨196465500,3116640510259954,1,83499488001423,[]⟩,⟨130977000,1922832439123950,0,539297921776328,[]⟩,⟨1746360,1612743927983999,0,1601584072595550,[]⟩,⟨83160,2723170163332501,1,2067569630878499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_230_0 : Correct (atWord R22_230 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_230_1 : Correct (atWord R22_230 1) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_230_2 : Correct (atWord R22_230 2) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_230_3 : Correct (atWord R22_230 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_230_4 : Correct (atWord R22_230 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_230_5 : Correct (atWord R22_230 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_230_6 : Correct (atWord R22_230 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_230_7 : Correct (atWord R22_230 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_230_8 : Correct (atWord R22_230 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_230_9 : Correct (atWord R22_230 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_230_10 : Correct (atWord R22_230 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_230_11 : Correct (atWord R22_230 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_230_12 : Correct (atWord R22_230 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_230_13 : Correct (atWord R22_230 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_230_14 : Correct (atWord R22_230 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_230_15 : Correct (atWord R22_230 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_230_16 : Correct (atWord R22_230 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_230_17 : Correct (atWord R22_230 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_230_18 : Correct (atWord R22_230 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_230_19 : Correct (atWord R22_230 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_230_20 : Correct (atWord R22_230 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_230_21 : Correct (atWord R22_230 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_230_22 : Correct (atWord R22_230 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_230 : wt ((2^7043636345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 7043636345 (R22_230.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_230_0 (.step W22_230_1 (.step W22_230_2 (.step W22_230_3 (.step W22_230_4 (.step W22_230_5 (.step W22_230_6 (.step W22_230_7 (.step W22_230_8 (.step W22_230_9 (.step W22_230_10 (.step W22_230_11 (.step W22_230_12 (.step W22_230_13 (.step W22_230_14 (.step W22_230_15 (.step W22_230_16 (.step W22_230_17 (.step W22_230_18 (.step W22_230_19 (.step W22_230_20 (.step W22_230_21 (.step W22_230_22 (.nil _))))))))))))))))))))))))
private def R23_7 : RowInfo := ⟨49308808782358125,215822345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,87308692381760409,0,18625252805672467,[]⟩,⟨3536379000,29640962698242918,1,24654556237222847,[]⟩,⟨707275800,51613653352207561,1,41953831009785154,[]⟩,⟨235758600,85768765036305671,0,25208364652437165,[]⟩,⟨1178793000,63574525640206459,1,12021524816889872,[]⟩,⟨196465500,43539574206670938,0,47991804567614172,[]⟩,⟨353637900,87309953781126471,1,25006569633826834,[]⟩,⟨353637900,67346356292060670,1,31059133707187730,[]⟩,⟨1768189500,73654869177037278,1,44506005309852997,[]⟩,⟨196465500,73115175913538458,1,37047072444356052,[]⟩,⟨117879300,72344880182763631,1,8388242535592139,[]⟩,⟨39293100,71760208185478380,0,28034949548210670,[]⟩,⟨1768189500,75654888421287188,0,5360343061273387,[]⟩,⟨1768189500,35151801907540578,0,11800974803276867,[]⟩,⟨353637900,75588540128161590,1,34418009776509469,[]⟩,⟨117879300,46742108072931521,1,14859968343443310,[]⟩,⟨392931000,74573160267114918,0,43584183695717522,[]⟩,⟨130977000,74856199011913348,1,43222191663030687,[]⟩,⟨1746360,84960276097662000,1,49273929974240774,[]⟩,⟨83160,84703442637948749,0,31713974757501750,[]⟩,⟨3960,21438612514068750,1,2255515787621249,[]⟩,⟨11,0,1,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_7_0 : Correct (atWord R23_7 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_1 : Correct (atWord R23_7 1) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_2 : Correct (atWord R23_7 2) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_3 : Correct (atWord R23_7 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_4 : Correct (atWord R23_7 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_5 : Correct (atWord R23_7 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_6 : Correct (atWord R23_7 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_7 : Correct (atWord R23_7 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_8 : Correct (atWord R23_7 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_9 : Correct (atWord R23_7 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_10 : Correct (atWord R23_7 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_11 : Correct (atWord R23_7 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_12 : Correct (atWord R23_7 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_13 : Correct (atWord R23_7 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_14 : Correct (atWord R23_7 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_15 : Correct (atWord R23_7 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_16 : Correct (atWord R23_7 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_17 : Correct (atWord R23_7 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_18 : Correct (atWord R23_7 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_19 : Correct (atWord R23_7 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_20 : Correct (atWord R23_7 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_21 : Correct (atWord R23_7 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_22 : Correct (atWord R23_7 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_23 : Correct (atWord R23_7 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_7 : wt ((2^215822345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 215822345 (R23_7.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_7_0 (.step W23_7_1 (.step W23_7_2 (.step W23_7_3 (.step W23_7_4 (.step W23_7_5 (.step W23_7_6 (.step W23_7_7 (.step W23_7_8 (.step W23_7_9 (.step W23_7_10 (.step W23_7_11 (.step W23_7_12 (.step W23_7_13 (.step W23_7_14 (.step W23_7_15 (.step W23_7_16 (.step W23_7_17 (.step W23_7_18 (.step W23_7_19 (.step W23_7_20 (.step W23_7_21 (.step W23_7_22 (.step W23_7_23 (.nil _)))))))))))))))))))))))))
private def R23_27 : RowInfo := ⟨49308808782358125,828182345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,25517228261124158,5,2736549505202467,[7491870223777500,8881584767653125,9150261142522500]⟩,⟨3536379000,58485641353535419,11,30501450559241597,[21202609074053329,49003106132226454,43700732788637704]⟩,⟨707275800,77358549938366311,0,31243805537388904,[25015096048023904,45634278652367029]⟩,⟨235758600,942393443843170,1,8521513873088415,[]⟩,⟨1178793000,82525887871257709,13,19353344681008622,[36844442923012835,35007383078434085,34993212385682210]⟩,⟨196465500,5933834852988439,0,7750322376704172,[]⟩,⟨353637900,20859535772151470,0,28227001903256209,[]⟩,⟨353637900,60422890952019421,1,23309678534353355,[]⟩,⟨1768189500,89840557585927278,11,31160237000229247,[9370037748752835,37863254048432835,11803822149417210]⟩,⟨196465500,63388913612783458,1,36471663796792302,[]⟩,⟨117879300,12576627113238631,1,27812924783187764,[]⟩,⟨39293100,79129151188149631,0,46726449809394420,[]⟩,⟨1768189500,77603853195293438,5,47068189225007137,[17838903338562315,24186026079291690,7355871862495440]⟩,⟨1768189500,59615950213638078,13,450575190849992,[31028939188316719,32146747180331719,26348431016244844]⟩,⟨353637900,67180149246020340,0,6631340569963219,[]⟩,⟨117879300,87893107158377771,0,33291606634759560,[]⟩,⟨392931000,28856015139711168,1,48595807400305022,[]⟩,⟨130977000,39997571911115848,1,12929710604190687,[]⟩,⟨1746360,27660711741878250,0,16336425293535149,[]⟩,⟨83160,76127997632321249,0,5987639740619250,[]⟩,⟨3960,42877225028137501,1,17262544547469374,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_27_0 : Correct (atWord R23_27 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_27_1 : Correct (atWord R23_27 1) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W23_27_2 : Correct (atWord R23_27 2) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W23_27_3 : Correct (atWord R23_27 3) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_27_4 : Correct (atWord R23_27 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_27_5 : Correct (atWord R23_27 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_27_6 : Correct (atWord R23_27 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_7 : Correct (atWord R23_27 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_8 : Correct (atWord R23_27 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_27_9 : Correct (atWord R23_27 9) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_27_10 : Correct (atWord R23_27 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_11 : Correct (atWord R23_27 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_12 : Correct (atWord R23_27 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_27_13 : Correct (atWord R23_27 13) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W23_27_14 : Correct (atWord R23_27 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_27_15 : Correct (atWord R23_27 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_16 : Correct (atWord R23_27 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_17 : Correct (atWord R23_27 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_18 : Correct (atWord R23_27 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_19 : Correct (atWord R23_27 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_20 : Correct (atWord R23_27 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_21 : Correct (atWord R23_27 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_22 : Correct (atWord R23_27 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_23 : Correct (atWord R23_27 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_27 : wt ((2^828182345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 828182345 (R23_27.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_27_0 (.step W23_27_1 (.step W23_27_2 (.step W23_27_3 (.step W23_27_4 (.step W23_27_5 (.step W23_27_6 (.step W23_27_7 (.step W23_27_8 (.step W23_27_9 (.step W23_27_10 (.step W23_27_11 (.step W23_27_12 (.step W23_27_13 (.step W23_27_14 (.step W23_27_15 (.step W23_27_16 (.step W23_27_17 (.step W23_27_18 (.step W23_27_19 (.step W23_27_20 (.step W23_27_21 (.step W23_27_22 (.step W23_27_23 (.nil _)))))))))))))))))))))))))
private def R23_45 : RowInfo := ⟨49308808782358125,1379306345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,64663577864735408,53,45892198072483717,[7491870223777500,8881584767653125,9150261142522500,28592960901945000,42816264132489375]⟩,⟨3536379000,77585496138796669,44,25044349192024097,[31894072977173329,11917090718278954,18252821310898954,13597087664942704,25338887335883329]⟩,⟨707275800,39214525075672561,0,25034960614483279,[]⟩,⟨235758600,44654889089411921,0,28233900444465915,[]⟩,⟨1178793000,87147718621043958,11,28095843810122372,[7386087698977997,12096974360104247,1159213381914872]⟩,⟨196465500,16680983463937188,1,6692312927957922,[]⟩,⟨353637900,29657719609093971,0,34769955073134334,[]⟩,⟨353637900,48617732892324420,1,4543931996064605,[]⟩,⟨1768189500,19510771598216028,2,11002372766221747,[23681007660741585,28285484301887835,8045104370976585,23123805267494085,17739674262122835]⟩,⟨196465500,35769298529723458,1,48388191272144802,[]⟩,⟨117879300,57402816915382381,0,917210901901514,[]⟩,⟨39293100,3008155586248381,1,32248425773919420,[]⟩,⟨1768189500,42912280217982189,56,14715373976503387,[34293734501957940,21039840086967315,22891905346716690,40386591489049815,25949079862407315]⟩,⟨1768189500,89351584194190578,48,28181559689567492,[37265626465136719,10513238188862344,19721950784623594,32777751178241719,2319655205651719]⟩,⟨353637900,71189448209690341,0,6492128800391344,[]⟩,⟨117879300,33600517025346521,0,12576895322464560,[]⟩,⟨392931000,42164660310782418,0,48818546231620022,[]⟩,⟨130977000,18057797026588348,1,4103684413333812,[]⟩,⟨1746360,88858205645674500,0,34072004736992024,[]⟩,⟨83160,3236715084487499,1,33857836008908625,[]⟩,⟨3960,72891282547833750,1,8687099541841874,[]⟩,⟨11,0,1,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_45_0 : Correct (atWord R23_45 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W23_45_1 : Correct (atWord R23_45 1) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W23_45_2 : Correct (atWord R23_45 2) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_45_3 : Correct (atWord R23_45 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_4 : Correct (atWord R23_45 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_45_5 : Correct (atWord R23_45 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_45_6 : Correct (atWord R23_45 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_7 : Correct (atWord R23_45 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_8 : Correct (atWord R23_45 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W23_45_9 : Correct (atWord R23_45 9) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_45_10 : Correct (atWord R23_45 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_11 : Correct (atWord R23_45 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_12 : Correct (atWord R23_45 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W23_45_13 : Correct (atWord R23_45 13) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W23_45_14 : Correct (atWord R23_45 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_45_15 : Correct (atWord R23_45 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_16 : Correct (atWord R23_45 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_17 : Correct (atWord R23_45 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_18 : Correct (atWord R23_45 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_19 : Correct (atWord R23_45 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_20 : Correct (atWord R23_45 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_21 : Correct (atWord R23_45 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_22 : Correct (atWord R23_45 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_23 : Correct (atWord R23_45 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_45 : wt ((2^1379306345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 1379306345 (R23_45.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_45_0 (.step W23_45_1 (.step W23_45_2 (.step W23_45_3 (.step W23_45_4 (.step W23_45_5 (.step W23_45_6 (.step W23_45_7 (.step W23_45_8 (.step W23_45_9 (.step W23_45_10 (.step W23_45_11 (.step W23_45_12 (.step W23_45_13 (.step W23_45_14 (.step W23_45_15 (.step W23_45_16 (.step W23_45_17 (.step W23_45_18 (.step W23_45_19 (.step W23_45_20 (.step W23_45_21 (.step W23_45_22 (.step W23_45_23 (.nil _)))))))))))))))))))))))))
private def R23_92 : RowInfo := ⟨49308808782358125,2818352345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3707384361530409,565,19701823823694967,[7491870223777500,8881584767653125,9150261142522500,28592960901945000,42816264132489375,21956542362129375,17437758904005000,41769501282856875,46622351722196250,40928944100859375,19787139622222500]⟩,⟨3536379000,21455310647416669,469,26993313966030347,[36942819820313329,10840519700256454,19932643330399579,16501973256675829,17830732563640204,7538171287947079,6367833024835204,26385243085697704,40436756536851454,9403059860100829,25964444880370204]⟩,⟨707275800,48476748144521311,1,3939737132025154,[]⟩,⟨235758600,53267457233591920,0,26108600762335290,[]⟩,⟨1178793000,46572128183161458,0,46397551116504872,[48306211951097210]⟩,⟨196465500,40217053306222188,0,1309457837845422,[]⟩,⟨353637900,79309917423062721,0,36013580214643084,[]⟩,⟨353637900,88302368004946920,1,13666943295341480,[]⟩,⟨1768189500,43826427350103529,0,12440894385131122,[24929841285815497,17846636812786747]⟩,⟨196465500,74655786163467209,1,39961238820727302,[]⟩,⟨117879300,15565039766714881,0,29307131109925889,[]⟩,⟨39293100,35546586527514631,1,3496554965008170,[]⟩,⟨1768189500,76434474330889688,1,12181719770295262,[30740841517849012,20397923305044637]⟩,⟨1768189500,51226120900773078,1,32701301808334367,[5288815345901867,2297760493223117]⟩,⟨353637900,47356393258985340,0,37452826353176344,[]⟩,⟨117879300,25470549682349021,1,47101414176289560,[]⟩,⟨392931000,61431569219529918,3,41301110674738772,[34370312665686272]⟩,⟨130977000,53194847666529598,0,47398544750186937,[]⟩,⟨1746360,39744293340717000,1,48104551109837024,[]⟩,⟨83160,97566610146389999,1,20994668500467375,[]⟩,⟨3960,81466727553461251,1,34413434558724374,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_92_0 : Correct (atWord R23_92 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W23_92_1 : Correct (atWord R23_92 1) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))













private theorem W23_92_2 : Correct (atWord R23_92 2) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_92_3 : Correct (atWord R23_92 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_92_4 : Correct (atWord R23_92 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_92_5 : Correct (atWord R23_92 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_92_6 : Correct (atWord R23_92 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_92_7 : Correct (atWord R23_92 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_92_8 : Correct (atWord R23_92 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_92_9 : Correct (atWord R23_92 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_92_10 : Correct (atWord R23_92 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_92_11 : Correct (atWord R23_92 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_92_12 : Correct (atWord R23_92 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_92_13 : Correct (atWord R23_92 13) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W23_92_14 : Correct (atWord R23_92 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_92_15 : Correct (atWord R23_92 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_92_16 : Correct (atWord R23_92 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_92_17 : Correct (atWord R23_92 17) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_92_18 : Correct (atWord R23_92 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_92_19 : Correct (atWord R23_92 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_92_20 : Correct (atWord R23_92 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_92_21 : Correct (atWord R23_92 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_92_22 : Correct (atWord R23_92 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_92_23 : Correct (atWord R23_92 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_92 : wt ((2^2818352345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 2818352345 (R23_92.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_92_0 (.step W23_92_1 (.step W23_92_2 (.step W23_92_3 (.step W23_92_4 (.step W23_92_5 (.step W23_92_6 (.step W23_92_7 (.step W23_92_8 (.step W23_92_9 (.step W23_92_10 (.step W23_92_11 (.step W23_92_12 (.step W23_92_13 (.step W23_92_14 (.step W23_92_15 (.step W23_92_16 (.step W23_92_17 (.step W23_92_18 (.step W23_92_19 (.step W23_92_20 (.step W23_92_21 (.step W23_92_22 (.step W23_92_23 (.nil _)))))))))))))))))))))))))
private def R23_122 : RowInfo := ⟨49308808782358125,3736892345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,97536117052974159,196,13019658884244967,[35860623887571217,42588847347420592,24082299133530592,18046058081659342,32482606518986842,876260222475592,20904207886794967,34452541958959342,15110148803888092,35027994010742467,13452999760324342,46231314518276842,19905543215415592]⟩,⟨3536379000,77585496138796668,2452,25044349192024097,[18957499827356597,58950471152222,9218338306339097,42363500081242847,19734866718639722,27525021075088472,32080517436307847,12527509798751597,26188166342124722,41124192897127847,18489055605217847,21652401835100972,31264423680330347]⟩,⟨707275800,72087064263911311,2,41471230208602654,[33711191253947029,42692269922081404]⟩,⟨235758600,11782349901173170,1,11797630850346540,[]⟩,⟨1178793000,21402640244566459,4,44532113404241747,[23822357293097372,28533243954223622,17595482976034247]⟩,⟨196465500,82426061840414688,1,39564852116196672,[]⟩,⟨353637900,95402797985571471,1,18333685479014959,[]⟩,⟨353637900,15745193704085670,1,37416471184303355,[]⟩,⟨1768189500,85255849974693528,1,43874911954460497,[]⟩,⟨196465500,68641837717962208,1,15515652083906052,[]⟩,⟨117879300,24530277727143630,0,33789750090140264,[]⟩,⟨39293100,35880694774487130,1,48684695368038795,[]⟩,⟨1768189500,42912280217982188,1,14715373976503387,[]⟩,⟨1768189500,23606505817713078,0,44617829283686867,[]⟩,⟨353637900,71189448209690341,0,6492128800391344,[]⟩,⟨117879300,33600517025346521,0,12576895322464560,[]⟩,⟨392931000,42164660310782418,0,48818546231620022,[]⟩,⟨130977000,18057797026588348,1,4103684413333812,[]⟩,⟨1746360,88858205645674500,0,34072004736992024,[]⟩,⟨83160,3236715084487499,1,33857836008908625,[]⟩,⟨3960,72891282547833750,1,8687099541841874,[]⟩,⟨11,0,1,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_122_0 : Correct (atWord R23_122 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))















private theorem W23_122_1 : Correct (atWord R23_122 1) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))















private theorem W23_122_2 : Correct (atWord R23_122 2) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W23_122_3 : Correct (atWord R23_122 3) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_122_4 : Correct (atWord R23_122 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_122_5 : Correct (atWord R23_122 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_122_6 : Correct (atWord R23_122 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_7 : Correct (atWord R23_122 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_8 : Correct (atWord R23_122 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_9 : Correct (atWord R23_122 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_10 : Correct (atWord R23_122 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_11 : Correct (atWord R23_122 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_12 : Correct (atWord R23_122 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_13 : Correct (atWord R23_122 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_14 : Correct (atWord R23_122 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_15 : Correct (atWord R23_122 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_16 : Correct (atWord R23_122 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_17 : Correct (atWord R23_122 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_18 : Correct (atWord R23_122 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_19 : Correct (atWord R23_122 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_20 : Correct (atWord R23_122 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_21 : Correct (atWord R23_122 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_22 : Correct (atWord R23_122 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_23 : Correct (atWord R23_122 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_122 : wt ((2^3736892345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 3736892345 (R23_122.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_122_0 (.step W23_122_1 (.step W23_122_2 (.step W23_122_3 (.step W23_122_4 (.step W23_122_5 (.step W23_122_6 (.step W23_122_7 (.step W23_122_8 (.step W23_122_9 (.step W23_122_10 (.step W23_122_11 (.step W23_122_12 (.step W23_122_13 (.step W23_122_14 (.step W23_122_15 (.step W23_122_16 (.step W23_122_17 (.step W23_122_18 (.step W23_122_19 (.step W23_122_20 (.step W23_122_21 (.step W23_122_22 (.step W23_122_23 (.nil _)))))))))))))))))))))))))
private def R23_139 : RowInfo := ⟨49308808782358125,4257398345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2779305897717909,1535,25669368346009342,[3795512962849342,45438048231324967,26012702338260592,3131837168192467,37475668654298092,9238247181426217,25284738235989967,48021049099898092,49198470779721217,17969911845868717,12014478141414967]⟩,⟨3536379000,29640962698242919,3534,24654556237222847,[35718596883810347,18963908779012847,34554880368420347,37685984623627847,23632796266652222,7840476857625347,40266169487134097,5706133089729722,23654512135916597,2144897417002847,18099262650416597]⟩,⟨707275800,23437191190860061,1,27865599929111404,[]⟩,⟨235758600,57592302874958170,1,11120133571763415,[]⟩,⟨1178793000,91750987801553958,3,26109755897563622,[31738866589417997]⟩,⟨196465500,29451343125997189,0,40947689027277297,[]⟩,⟨353637900,73221722700452721,0,17962454093489959,[]⟩,⟨353637900,25081663050039421,1,9926787086177105,[]⟩,⟨1768189500,59566638096363528,4,37461889769516122,[13138036311831585,7329472589001585]⟩,⟨196465500,44938713752190959,1,22958841363682302,[]⟩,⟨117879300,72344880182763630,1,8388242535592139,[]⟩,⟨39293100,29495514943457131,0,6902602927200045,[]⟩,⟨1768189500,75654888421287188,2,5360343061273387,[16604558981691690,44390294236489815]⟩,⟨1768189500,77416495149561829,7,32933321424287492,[23622873047092969,5445929776446094]⟩,⟨353637900,19235615805466590,0,6241547615161969,[]⟩,⟨117879300,4477414830910271,1,43036430504790810,[]⟩,⟨392931000,46396698105767418,2,29495952615043772,[47077999284241385]⟩,⟨130977000,32591505769892098,0,22089845042020062,[]⟩,⟨1746360,84960276097662000,1,49273929974240774,[]⟩,⟨83160,84703442637948749,0,31713974757501750,[]⟩,⟨3960,21438612514068750,1,2255515787621249,[]⟩,⟨11,0,1,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_139_0 : Correct (atWord R23_139 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W23_139_1 : Correct (atWord R23_139 1) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))













private theorem W23_139_2 : Correct (atWord R23_139 2) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_139_3 : Correct (atWord R23_139 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_139_4 : Correct (atWord R23_139 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_139_5 : Correct (atWord R23_139 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_139_6 : Correct (atWord R23_139 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_139_7 : Correct (atWord R23_139 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_139_8 : Correct (atWord R23_139 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_139_9 : Correct (atWord R23_139 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_139_10 : Correct (atWord R23_139 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_139_11 : Correct (atWord R23_139 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_139_12 : Correct (atWord R23_139 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_139_13 : Correct (atWord R23_139 13) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W23_139_14 : Correct (atWord R23_139 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_139_15 : Correct (atWord R23_139 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_139_16 : Correct (atWord R23_139 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_139_17 : Correct (atWord R23_139 17) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_139_18 : Correct (atWord R23_139 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_139_19 : Correct (atWord R23_139 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_139_20 : Correct (atWord R23_139 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_139_21 : Correct (atWord R23_139 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_139_22 : Correct (atWord R23_139 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_139_23 : Correct (atWord R23_139 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_139 : wt ((2^4257398345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 4257398345 (R23_139.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_139_0 (.step W23_139_1 (.step W23_139_2 (.step W23_139_3 (.step W23_139_4 (.step W23_139_5 (.step W23_139_6 (.step W23_139_7 (.step W23_139_8 (.step W23_139_9 (.step W23_139_10 (.step W23_139_11 (.step W23_139_12 (.step W23_139_13 (.step W23_139_14 (.step W23_139_15 (.step W23_139_16 (.step W23_139_17 (.step W23_139_18 (.step W23_139_19 (.step W23_139_20 (.step W23_139_21 (.step W23_139_22 (.step W23_139_23 (.nil _)))))))))))))))))))))))))
private def R23_145 : RowInfo := ⟨49308808782358125,4441106345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,60134554961330408,1138,41483825369374342,[35229530532178717,18069014333494342,5381518087708717,23846548480487467,27257524767722467,40059732964639342,3122224520147467,7788847693626217,39286592786203717,21533733146908717]⟩,⟨3536379000,63163156811150419,47,22120902031014722,[46048110186043472,18574115824211597,2007168642515972,7282134149130347,48969338328733472,3162961400010347,44164099035146597,35330397654624722,31840164186742847,44632329490339097]⟩,⟨707275800,47882777927681311,0,5786613275012029,[]⟩,⟨235758600,53583003911288171,1,11259345341335290,[]⟩,⟨1178793000,18971074669377708,0,19733856851171747,[3005557349782997]⟩,⟨196465500,47326134339025938,1,17727165862688547,[]⟩,⟨353637900,74725209811828970,0,48728255168874334,[]⟩,⟨353637900,56877631220255670,1,45119522433947105,[]⟩,⟨1768189500,70425156122969779,14,2157785006088622,[5759812524522210,563780587808460,14318914786349085]⟩,⟨196465500,68604714579409708,0,43367286782919177,[]⟩,⟨117879300,54414404261906130,0,48731813357521514,[]⟩,⟨39293100,48428315605232130,1,3505835749646295,[]⟩,⟨1768189500,91246606613337188,11,43170259676994637,[39240392714078565,29049157229669190,4868621579477940]⟩,⟨1768189500,91616095645893078,13,5731341649943117,[33562593394524844,21817233878098594,26738223971046094]⟩,⟨353637900,67736996324307841,1,32636099125989469,[]⟩,⟨117879300,76422057345655270,1,10405191717143310,[]⟩,⟨392931000,32252782317264919,2,39574884732047522,[31112757257704397]⟩,⟨130977000,23849006640778349,0,47732652997159437,[]⟩,⟨1746360,42472844024325751,1,47324965200234524,[]⟩,⟨83160,28963050101369998,0,12419223494839875,[]⟩,⟨3960,64315837542206251,0,32269573307317499,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_145_0 : Correct (atWord R23_145 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W23_145_1 : Correct (atWord R23_145 1) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))












private theorem W23_145_2 : Correct (atWord R23_145 2) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_145_3 : Correct (atWord R23_145 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_145_4 : Correct (atWord R23_145 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_145_5 : Correct (atWord R23_145 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_145_6 : Correct (atWord R23_145 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_145_7 : Correct (atWord R23_145 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_145_8 : Correct (atWord R23_145 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_145_9 : Correct (atWord R23_145 9) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_145_10 : Correct (atWord R23_145 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_145_11 : Correct (atWord R23_145 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_145_12 : Correct (atWord R23_145 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_145_13 : Correct (atWord R23_145 13) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W23_145_14 : Correct (atWord R23_145 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_145_15 : Correct (atWord R23_145 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_145_16 : Correct (atWord R23_145 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_145_17 : Correct (atWord R23_145 17) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_145_18 : Correct (atWord R23_145 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_145_19 : Correct (atWord R23_145 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_145_20 : Correct (atWord R23_145 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_145_21 : Correct (atWord R23_145 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_145_22 : Correct (atWord R23_145 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_145_23 : Correct (atWord R23_145 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_145 : wt ((2^4441106345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 4441106345 (R23_145.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_145_0 (.step W23_145_1 (.step W23_145_2 (.step W23_145_3 (.step W23_145_4 (.step W23_145_5 (.step W23_145_6 (.step W23_145_7 (.step W23_145_8 (.step W23_145_9 (.step W23_145_10 (.step W23_145_11 (.step W23_145_12 (.step W23_145_13 (.step W23_145_14 (.step W23_145_15 (.step W23_145_16 (.step W23_145_17 (.step W23_145_18 (.step W23_145_19 (.step W23_145_20 (.step W23_145_21 (.step W23_145_22 (.step W23_145_23 (.nil _)))))))))))))))))))))))))
private def R23_176 : RowInfo := ⟨49308808782358125,5390264345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,56329433259699158,54,11711068250269342,[35777096825828092,32092279921701217,3478957236893092,9387086014288717,45568512858743092,1711530839906842]⟩,⟨3536379000,53418332941119169,36,10816906341778472,[39031836999620972,24421010146230347,46443565489858472,19560612225369722,14082868874021597,24016884481877222]⟩,⟨707275800,73423497251801311,2,24988556691292654,[16922251843578904]⟩,⟨235758600,78603999295673170,0,25913704284934665,[]⟩,⟨1178793000,43843577499552709,5,47177137026107372,[45967454222289710,25448174901165335]⟩,⟨196465500,28913057616985938,1,25671517512923547,[]⟩,⟨353637900,14604286926055221,1,12236209971766834,[32960203104095584]⟩,⟨353637900,23206944553138171,0,11133289089133355,[39691359162337730]⟩,⟨1768189500,41487669621296029,91,41285573040423622,[17328878667191122,48835176719486122,8269245966693622,47033893534218622,26252185175247997,12970455820659247]⟩,⟨196465500,50098830010988458,1,46977512007149802,[]⟩,⟨117879300,60391229568858631,1,2411417228639639,[]⟩,⟨39293100,43342445623539631,1,22401513272868795,[]⟩,⟨1768189500,54606068862019688,103,18418407047115262,[9107332526379637,13771443073423387,40269892385923387,26826425240827762,1316805066362137,48360374205343387]⟩,⟨1768189500,31346680205909328,110,31337026466529992,[14643846261131867,43810710179556242,27110366160536867,12659016787629992,39091144268496242,1320583684579367]⟩,⟨353637900,18901507558494090,1,10362215994489469,[9517845780343219]⟩,⟨117879300,76533426761312771,1,25467905184820185,[]⟩,⟨392931000,94953763332437418,1,38767456468530647,[]⟩,⟨130977000,42280644932094599,0,1208079606238812,[]⟩,⟨1746360,19475059691052001,0,18675183022342649,[]⟩,⟨83160,50401662615438748,0,27426252254688000,[]⟩,⟨3960,30014057519696251,0,27981850804503749,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_176_0 : Correct (atWord R23_176 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W23_176_1 : Correct (atWord R23_176 1) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W23_176_2 : Correct (atWord R23_176 2) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_176_3 : Correct (atWord R23_176 3) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_176_4 : Correct (atWord R23_176 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_176_5 : Correct (atWord R23_176 5) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_176_6 : Correct (atWord R23_176 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_176_7 : Correct (atWord R23_176 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_176_8 : Correct (atWord R23_176 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))








private theorem W23_176_9 : Correct (atWord R23_176 9) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_176_10 : Correct (atWord R23_176 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_176_11 : Correct (atWord R23_176 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_176_12 : Correct (atWord R23_176 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W23_176_13 : Correct (atWord R23_176 13) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W23_176_14 : Correct (atWord R23_176 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_176_15 : Correct (atWord R23_176 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_176_16 : Correct (atWord R23_176 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_176_17 : Correct (atWord R23_176 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_176_18 : Correct (atWord R23_176 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_176_19 : Correct (atWord R23_176 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_176_20 : Correct (atWord R23_176 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_176_21 : Correct (atWord R23_176 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_176_22 : Correct (atWord R23_176 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_176_23 : Correct (atWord R23_176 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_176 : wt ((2^5390264345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 5390264345 (R23_176.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_176_0 (.step W23_176_1 (.step W23_176_2 (.step W23_176_3 (.step W23_176_4 (.step W23_176_5 (.step W23_176_6 (.step W23_176_7 (.step W23_176_8 (.step W23_176_9 (.step W23_176_10 (.step W23_176_11 (.step W23_176_12 (.step W23_176_13 (.step W23_176_14 (.step W23_176_15 (.step W23_176_16 (.step W23_176_17 (.step W23_176_18 (.step W23_176_19 (.step W23_176_20 (.step W23_176_21 (.step W23_176_22 (.step W23_176_23 (.nil _)))))))))))))))))))))))))
private def R23_180 : RowInfo := ⟨49308808782358125,5512736345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,13099538415312909,117,24397900850586217,[13855883510576842,33141008585809342,31172818597058092,32486958978581842,33754074014409967,40124698457106217]⟩,⟨3536379000,21455310647416668,64,26993313966030347,[33769632109804097,4151776496565347,30462054343007222,16442268586959722,245218978577222,27330124597687847]⟩,⟨707275800,29692440036956310,1,43856391860600779,[]⟩,⟨235758600,1610609937788171,1,280177114433415,[]⟩,⟨1178793000,98228975478965209,14,22917165982048622,[29521903843532210,18803133100267835,20320291872806585]⟩,⟨196465500,30824899252439688,1,45922189593312297,[]⟩,⟨353637900,69917763369280221,0,31317503187751834,[]⟩,⟨353637900,92998445031838171,1,16014981808787105,[]⟩,⟨1768189500,34434273296321029,112,7744817358239872,[48410226420271747,48371137487579872,4742547804206122,20230987499313622,61810926459247,30882370172240497]⟩,⟨196465500,55871478055902208,1,30569084766944802,[]⟩,⟨117879300,48437578954953631,1,45743400704045264,[]⟩,⟨39293100,73115202742644631,1,22280863072573170,[]⟩,⟨1768189500,76434474330889688,1,12181719770295262,[30740841517849012,20397923305044637,1875286338000262,1294986701345887,14374869052204012,29260519420082137]⟩,⟨1768189500,46530043873881829,22,30353263294888742,[17029007913129992,42214415221798742,34702047994523117,40770513456510617,16056236796669992,43214045541075617]⟩,⟨353637900,75532855420332840,0,2232248651491969,[]⟩,⟨117879300,95911705085717770,1,33013183095615810,[]⟩,⟨392931000,75519800300203668,1,48345226215075647,[]⟩,⟨130977000,25018385505182098,0,33310313669513187,[]⟩,⟨1746360,39744293340717000,1,48104551109837024,[]⟩,⟨83160,97566610146389999,1,20994668500467375,[]⟩,⟨3960,81466727553461251,1,34413434558724374,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_180_0 : Correct (atWord R23_180 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W23_180_1 : Correct (atWord R23_180 1) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W23_180_2 : Correct (atWord R23_180 2) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_180_3 : Correct (atWord R23_180 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_4 : Correct (atWord R23_180 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_180_5 : Correct (atWord R23_180 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_180_6 : Correct (atWord R23_180 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_7 : Correct (atWord R23_180 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_8 : Correct (atWord R23_180 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W23_180_9 : Correct (atWord R23_180 9) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_180_10 : Correct (atWord R23_180 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_11 : Correct (atWord R23_180 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_12 : Correct (atWord R23_180 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W23_180_13 : Correct (atWord R23_180 13) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W23_180_14 : Correct (atWord R23_180 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_180_15 : Correct (atWord R23_180 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_16 : Correct (atWord R23_180 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_17 : Correct (atWord R23_180 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_18 : Correct (atWord R23_180 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_19 : Correct (atWord R23_180 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_20 : Correct (atWord R23_180 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_21 : Correct (atWord R23_180 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_22 : Correct (atWord R23_180 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_23 : Correct (atWord R23_180 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_180 : wt ((2^5512736345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 5512736345 (R23_180.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_180_0 (.step W23_180_1 (.step W23_180_2 (.step W23_180_3 (.step W23_180_4 (.step W23_180_5 (.step W23_180_6 (.step W23_180_7 (.step W23_180_8 (.step W23_180_9 (.step W23_180_10 (.step W23_180_11 (.step W23_180_12 (.step W23_180_13 (.step W23_180_14 (.step W23_180_15 (.step W23_180_16 (.step W23_180_17 (.step W23_180_18 (.step W23_180_19 (.step W23_180_20 (.step W23_180_21 (.step W23_180_22 (.step W23_180_23 (.nil _)))))))))))))))))))))))))
private def R24_38 : RowInfo := ⟨147926426347074375,1164980345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,199272078256100363,19,138922783285048717,[106109487788493750,107499202332369375,9150261142522500,127210578466661250]⟩,⟨10609137000,11638249440173534,10,89658814638757333,[6208174328027681,44309930119082681,18739769072824556,32119832515442681]⟩,⟨10609137000,159796214981991650,30,142131768327018423,[45098681328439267,30305894365577392,21321984498743017,18831610833148642]⟩,⟨424365480,278577482639785541,0,71810811490536725,[128737557560907700]⟩,⟨1178793000,18586145420843502,11,98079031673113202,[75345465792449645,9924575829532145,139735444876567145,67103662108585895]⟩,⟨3536379000,263337769157144904,26,48667366996750218,[83304845808514251,137348408429336751,115871507787285501,132257882852049876]⟩,⟨757795500,156753801713109850,1,35464629801264628,[99822446951381503]⟩,⟨212182740,162967119527050610,1,109024689467941150,[]⟩,⟨5304568500,226339099429136822,10,60914912450497707,[144938579855223430,142502211827262805,29772817735580305,44896981208859055]⟩,⟨5304568500,265261293124929814,12,59418344526891473,[33070423452420286,72550016160710911,113699690642760286,91116687556999036]⟩,⟨1768189500,5719415328615301,13,62434984458737318,[124982398584111782,127385471780296157,2353891163674907,5388323381009282]⟩,⟨70727580,57543118116462391,1,33955462886057700,[]⟩,⟨5304568500,23358337978961902,24,101766368576281102,[123398164400614320,92596138778946195,121361133028249320,70626763089861195]⟩,⟨757795500,209511061801084005,3,33200516902357693,[21176179822121443]⟩,⟨5304568500,278591252394695750,13,146542576040933403,[145808318191050127,48711634085268877,22739242522768252,21548339303630752]⟩,⟨212182740,134719786616043700,0,134358932977733000,[]⟩,⟨3536379000,247343292324148663,1,8432755455533267,[67775475337803725,93049486757163725,144996187276379975,88947640111563725]⟩,⟨1178793000,10279622328077734,23,1152280230064533,[11645628111726831,25406065357364331,6339161400081831,22612767414846831]⟩,⟨392931000,150245657756071201,1,42982396252645598,[105338780281126367]⟩,⟨5239080,31637332957418998,1,74029137030533925,[]⟩,⟨249480,264285630779073750,1,76782065642659124,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_38_0 : Correct (atWord R24_38 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_38_1 : Correct (atWord R24_38 1) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_38_2 : Correct (atWord R24_38 2) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_38_3 : Correct (atWord R24_38 3) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_38_4 : Correct (atWord R24_38 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W24_38_5 : Correct (atWord R24_38 5) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_38_6 : Correct (atWord R24_38 6) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_38_7 : Correct (atWord R24_38 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_38_8 : Correct (atWord R24_38 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_38_9 : Correct (atWord R24_38 9) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_38_10 : Correct (atWord R24_38 10) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_38_11 : Correct (atWord R24_38 11) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_38_12 : Correct (atWord R24_38 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_38_13 : Correct (atWord R24_38 13) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_38_14 : Correct (atWord R24_38 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W24_38_15 : Correct (atWord R24_38 15) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_38_16 : Correct (atWord R24_38 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_38_17 : Correct (atWord R24_38 17) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_38_18 : Correct (atWord R24_38 18) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_38_19 : Correct (atWord R24_38 19) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_38_20 : Correct (atWord R24_38 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_38_21 : Correct (atWord R24_38 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_38_22 : Correct (atWord R24_38 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_38_23 : Correct (atWord R24_38 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_38_24 : Correct (atWord R24_38 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_38 : wt ((2^1164980345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 1164980345 (R24_38.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_38_0 (.step W24_38_1 (.step W24_38_2 (.step W24_38_3 (.step W24_38_4 (.step W24_38_5 (.step W24_38_6 (.step W24_38_7 (.step W24_38_8 (.step W24_38_9 (.step W24_38_10 (.step W24_38_11 (.step W24_38_12 (.step W24_38_13 (.step W24_38_14 (.step W24_38_15 (.step W24_38_16 (.step W24_38_17 (.step W24_38_18 (.step W24_38_19 (.step W24_38_20 (.step W24_38_21 (.step W24_38_22 (.step W24_38_23 (.step W24_38_24 (.nil _))))))))))))))))))))))))))
private def R24_90 : RowInfo := ⟨147926426347074375,2757116345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,276154098198327863,1219,100184788205514967,[106109487788493750,107499202332369375,9150261142522500,127210578466661250,92125072914847500,120574159926845625,116055376468721250,41769501282856875,95931160504554375,139546561665575625,69095948404580625]⟩,⟨10609137000,23146422391448535,3433,134002403639718583,[130709900248474556,53655680249674556,70043946552379556,47284634614138931,54082179479706431,63245581655931431,109348072713927056,75992929286277056,137687147022850181,116626797878888306,143818753988537681]⟩,⟨10609137000,36825818526835401,1589,119236072624764048,[39520929760926142,145703170556023642,20644487220159892,141885534350048017,27030625760218642,135875866645196767,67242449308523017,125954989735530517,61046738901201142,100633281604594267,25472264216104267]⟩,⟨424365480,8896442625149291,0,110623052847175475,[]⟩,⟨1178793000,279914479261167252,1,112974691017303827,[26871927627522770]⟩,⟨3536379000,75903042605572404,1189,141465932593362093,[100038100511053626,87009432552146751,117903999623034876,58948964995500501,7157301644222376,42772631612586126,29602012078969251,132656949539719251,38631269774222376,68740610322088626,37130731214681751]⟩,⟨757795500,89802221333676101,0,143483682204401503,[43070448889247128]⟩,⟨212182740,160275691981994360,0,81952640678530525,[]⟩,⟨5304568500,6700050183270573,1664,79727062911977082,[85402346401651555,84497307838981555,131332444030582180,146150341610802805,123138052486486555,87307072121313430,21708233462945305,14838895881472180,133332297239060305,83724608603039680,39563878870428430]⟩,⟨5304568500,26708004786564814,3939,43047040425238973,[66277070887631536,98100016269469036,81059171070474661,60007497450004036,96462845158894036,61126544741859661,30101653054076536,73433163937472161,86643392203590286,68072741760877786,46529620491943411]⟩,⟨1768189500,195270160777680300,14,9283930836195443,[65969912325028568,99420089453164193,127832651814382943]⟩,⟨70727580,121190739164723640,0,136526694706615200,[]⟩,⟨5304568500,109149911173789403,1852,35325231351944227,[128576842228688070,102368805002891820,18121684713746820,114394943443258695,87537982119765570,95930032198114320,109797767454853695,4058160132328695,61233855920226195,23894791150708695,76286717487032445]⟩,⟨757795500,54521958344396505,2,142221894046412068,[90382990868619568]⟩,⟨5304568500,106673997758068251,2039,86310283739502153,[99246621661577002,59727925450723252,86739533387278252,103618317858570127,73170909924392002,76942361151802627,142064200775261377,139736665447533877,112881558956938252,60573122852006377,67100360341794502]⟩,⟨212182740,223147102648098700,0,62804083417789250,[]⟩,⟨3536379000,190544890338823662,70,18623056988194517,[19190567757219350,19657041838871225,60578170207994975,98246986318964975,10931973435569975,105955252786948100,78481809057134975,31991312882966225,104467285626268100,60756812390257475,74284689576033725]⟩,⟨1178793000,56887722780741485,0,18024746702175783,[91664553261640581]⟩,⟨392931000,198357245320111201,1,41311855017783098,[131135462605542473]⟩,⟨5239080,136881430753756498,0,107356434666040800,[]⟩,⟨249480,187106625728426250,0,141097903184865374,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_90_0 : Correct (atWord R24_90 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W24_90_1 : Correct (atWord R24_90 1) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))













private theorem W24_90_2 : Correct (atWord R24_90 2) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))













private theorem W24_90_3 : Correct (atWord R24_90 3) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_90_4 : Correct (atWord R24_90 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W24_90_5 : Correct (atWord R24_90 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))













private theorem W24_90_6 : Correct (atWord R24_90 6) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_90_7 : Correct (atWord R24_90 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_90_8 : Correct (atWord R24_90 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W24_90_9 : Correct (atWord R24_90 9) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))













private theorem W24_90_10 : Correct (atWord R24_90 10) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_90_11 : Correct (atWord R24_90 11) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_90_12 : Correct (atWord R24_90 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W24_90_13 : Correct (atWord R24_90 13) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_90_14 : Correct (atWord R24_90 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))













private theorem W24_90_15 : Correct (atWord R24_90 15) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_90_16 : Correct (atWord R24_90 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W24_90_17 : Correct (atWord R24_90 17) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_90_18 : Correct (atWord R24_90 18) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_90_19 : Correct (atWord R24_90 19) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_90_20 : Correct (atWord R24_90 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_90_21 : Correct (atWord R24_90 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_90_22 : Correct (atWord R24_90 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_90_23 : Correct (atWord R24_90 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_90_24 : Correct (atWord R24_90 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_90 : wt ((2^2757116345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 2757116345 (R24_90.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_90_0 (.step W24_90_1 (.step W24_90_2 (.step W24_90_3 (.step W24_90_4 (.step W24_90_5 (.step W24_90_6 (.step W24_90_7 (.step W24_90_8 (.step W24_90_9 (.step W24_90_10 (.step W24_90_11 (.step W24_90_12 (.step W24_90_13 (.step W24_90_14 (.step W24_90_15 (.step W24_90_16 (.step W24_90_17 (.step W24_90_18 (.step W24_90_19 (.step W24_90_20 (.step W24_90_21 (.step W24_90_22 (.step W24_90_23 (.step W24_90_24 (.nil _))))))))))))))))))))))))))
private def R24_121 : RowInfo := ⟨147926426347074375,3706274345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,75113741367264112,1219,70412031086409967,[106109487788493750,107499202332369375,9150261142522500,127210578466661250,92125072914847500,120574159926845625,116055376468721250,41769501282856875,95931160504554375,139546561665575625,69095948404580625,4656457207276875,18343662823550625,143204394605745000]⟩,⟨10609137000,2301780094219785,422,117148498736883583,[116250437782275806,71966668340695181,130313361992363306,71414674673263931,40235248799623931,27041240782605806,139909696527272681,81440749868856431,11440633590435806,24988330362042056,78519153274690181,24231478327731431,53240464942086431,52553850856009556]⟩,⟨10609137000,187879869296957900,5840,53268255416971548,[88514191865588017,84134445266702392,35948501088428017,120131375158283017,49072489275765517,106158794233920517,58351457625199267,38659929429326767,147098174065896142,143194959955035517,92535214011195517,95249004794621767,15228707662406767,39373321846564267]⟩,⟨424365480,136804216507788041,0,78103183475185475,[107252541123648325]⟩,⟨1178793000,123774558509352252,23,99220568183602577,[50981809651545077,96394053135157577,137335762568370077,50462612079526952]⟩,⟨3536379000,274363341307237404,3060,60611736826017093,[538441670558343,60481716089848968,87473386417043343,59742362787523968,102461731981412718,76612789338462093,118805787659850843,32568528530091468,55649397852550218,76904551469912718,131096292856958343,86617279046800218,110336764845098343]⟩,⟨757795500,255946827925389850,5,72197975398963378,[103476031767179952,137862220907174952]⟩,⟨212182740,128739585781645610,0,98342506349459275,[]⟩,⟨5304568500,160482651637001823,445,111597277359298332,[5012189866212805,134270155853245930,134859142193069680,123644438863349680,50710809170559055,20086348987374055,82812919520360305,45316992633074680,78974741613562180,35492370838704055,37884056850927805,145690592628500305,119236775450071555,69768046549113430]⟩,⟨5304568500,279293839497774815,15919,34276698942210848,[9636442241154661,91686994084524661,42181964221369036,99840625116836536,83618239219729036,2954586630092161,12050526932923411,34862222981424661,99218855388249661,114337453181930911,52979765815440286,120968307326839036,62634657880273411,77144550929910286]⟩,⟨1768189500,35176625770024051,0,77163589679441693,[]⟩,⟨70727580,77255504687839890,1,37380072417525825,[]⟩,⟨5304568500,189484383001399403,11782,69060883511528602,[79964092294189320,58350043464264945,9017234983746195,104371696034083695,11361301810035570,138278252501878695,106206103799899320,95102657432334945,13539903664901820,46029462512636820,96583793490611820,19974235175383695,16383026657976195,113975167405526820]⟩,⟨757795500,146661588231701504,5,46796866397210818,[127567092274027826,14246464214254076]⟩,⟨5304568500,162006035770569500,6083,17502546432443403,[15459697948584502,142855913454408877,107083013314048252,90578815442004502,72688309123209502,142306927358117002,116161530850254502,100664562121027627,62477617587281377,131144209240308877,21596673261067627,83744775317850127,92018586502232002,111349018891515127]⟩,⟨212182740,163063302900877450,0,97078021086384875,[]⟩,⟨3536379000,250684374793873662,7658,16534880444616392,[27689934997030142,69437039637122642,119860459804744517,3283153593025142,37096503717555767,86310657374850767,138855625098120767,43857505503844517,117383356386580142,118181546329652642,131255789591959517,67496586949075142,65655018670422017]⟩,⟨1178793000,211078678758550235,30,88688640936859533,[20347821722616408,45860803655220783,60556397109672033,100216934522342658]⟩,⟨392931000,145902250545428701,0,47242276401544973,[]⟩,⟨5239080,194180995109540248,0,90985130564388300,[]⟩,⟨249480,251422463270632501,0,38192563117335374,[]⟩,⟨3960,98617617564716249,0,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_121_0 : Correct (atWord R24_121 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))
















private theorem W24_121_1 : Correct (atWord R24_121 1) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
















private theorem W24_121_2 : Correct (atWord R24_121 2) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
















private theorem W24_121_3 : Correct (atWord R24_121 3) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_121_4 : Correct (atWord R24_121 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W24_121_5 : Correct (atWord R24_121 5) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))















private theorem W24_121_6 : Correct (atWord R24_121 6) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_121_7 : Correct (atWord R24_121 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_121_8 : Correct (atWord R24_121 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))
















private theorem W24_121_9 : Correct (atWord R24_121 9) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
















private theorem W24_121_10 : Correct (atWord R24_121 10) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_121_11 : Correct (atWord R24_121 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_121_12 : Correct (atWord R24_121 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))
















private theorem W24_121_13 : Correct (atWord R24_121 13) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_121_14 : Correct (atWord R24_121 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
















private theorem W24_121_15 : Correct (atWord R24_121 15) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_121_16 : Correct (atWord R24_121 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))















private theorem W24_121_17 : Correct (atWord R24_121 17) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_121_18 : Correct (atWord R24_121 18) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_121_19 : Correct (atWord R24_121 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_121_20 : Correct (atWord R24_121 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_121_21 : Correct (atWord R24_121 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_121_22 : Correct (atWord R24_121 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_121_23 : Correct (atWord R24_121 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_121_24 : Correct (atWord R24_121 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_121 : wt ((2^3706274345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 3706274345 (R24_121.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_121_0 (.step W24_121_1 (.step W24_121_2 (.step W24_121_3 (.step W24_121_4 (.step W24_121_5 (.step W24_121_6 (.step W24_121_7 (.step W24_121_8 (.step W24_121_9 (.step W24_121_10 (.step W24_121_11 (.step W24_121_12 (.step W24_121_13 (.step W24_121_14 (.step W24_121_15 (.step W24_121_16 (.step W24_121_17 (.step W24_121_18 (.step W24_121_19 (.step W24_121_20 (.step W24_121_21 (.step W24_121_22 (.step W24_121_23 (.step W24_121_24 (.nil _))))))))))))))))))))))))))
private def R24_138 : RowInfo := ⟨147926426347074375,4226780345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,14658710234517862,115907,136658271833346217,[106109487788493750,107499202332369375,9150261142522500,127210578466661250,92125072914847500,120574159926845625,116055376468721250,41769501282856875,95931160504554375,139546561665575625,69095948404580625,4656457207276875,18343662823550625,143204394605745000,78065574648311250,95945072845936875]⟩,⟨10609137000,225727389472441035,16771,68071709570478583,[54171269337857681,34082505447868931,10043673866901431,35061841245728306,79530090957445181,138308567809086431,58535776820192681,133598759535118931,13371036795165806,59382918230933306,34203406627643306,32593465286682056,106929804073639556,66122357996948306,95661534611567681,56041624601509556]⟩,⟨10609137000,24241074557537901,104536,93648949377453423,[128867043472155517,114686788295409892,51187549464229267,18989384171996767,98919583567134892,31355670050633017,130862228002869892,17759602424269267,7979212340402392,22758217706087392,84498054514579267,142645971941526142,10560472989429892,82788832383713017,111678869626001767,79809422839509892]⟩,⟨424365480,169602509418921790,0,100933913684972975,[]⟩,⟨1178793000,173835110847398503,1,40640255547757577,[19965427390931327]⟩,⟨3536379000,164107619806312405,3993,89094464880422718,[128251319075796468,84370455748382718,32345525666580843,84549900125232093,113487304131505218,130821852409750218,27844817421587718,140067856993493343,103426877169617718,114575256316062093,32784941185300218]⟩,⟨757795500,84400804674287351,2,127919806366265878,[43126133597075878]⟩,⟨212182740,99412306325170610,1,109405201638104275,[]⟩,⟨5304568500,198756607484629322,69019,143597422791553332,[90803763061040305,7206933372676555,17290162397302180,48646418202661555,32984510511740305,82601714309784055,104288655172981555,21159110220035305,122195355673310305,147010279050414055,135926265768080305,111732201637600930,147144094856913430,64904915398735930,44400373372649680,82620450996612805]⟩,⟨5304568500,267600050853737314,77760,79882474653957098,[86045142166837786,100410931644362161,9866272111417786,21891314941224661,73047425516904661,60681067079229661,56301308087503411,95038830575027161,73334747032519036,55682894268980911,100293205900601536,56494696445784661,36138017738426536,73005320981306536,33007873333532161,96100417122814036]⟩,⟨1768189500,233692609179517801,6,28495155037114193,[74699107414750532,70670596856714282]⟩,⟨70727580,188847659176654890,0,41723479628168325,[]⟩,⟨5304568500,38931494601735653,88289,128847698150329852,[89820285579878070,14915971357839945,122697566016139320,139954224336654945,45106234754258070,39716319644991195,96767545822926195,141710757884998695,101493899680412445,4432985764560570,46718137629966195,114359814945114945,142007727519636195,121993765332866820,21925917553654320,67158449148268695]⟩,⟨757795500,103413131818039004,0,147372729520571443,[129529340472230818]⟩,⟨5304568500,107286529544184500,32901,144500803420545903,[48350798706099502,57528379491487627,40437698827672627,136333083707960752,25950277685612002,43503694100638252,65442042802901377,60358114437650752,130895561939538877,138308974980941377,7016560594573252,81415298373680752,34867514700658252,51747819945476377,61038719116271377,68881994819027002]⟩,⟨212182740,94014265193227451,0,126869339774766125,[]⟩,⟨3536379000,217273550096623662,3930,83440056900859517,[3634141215010142,4954147971430142,103155047456119517,24248446090549517,107676870890496392,31015742500902017,44052410019673892,62985202643020142,55656857758410767,4083579988543892,92499232943149517]⟩,⟨1178793000,42521068160923984,0,145904678230900158,[11410426116102033]⟩,⟨392931000,47841480058999951,0,23938226175213098,[109515133368282617]⟩,⟨5239080,150913977126601498,1,82214789081360175,[]⟩,⟨249480,212832960745308750,0,70350481888438499,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_138_0 : Correct (atWord R24_138 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


















private theorem W24_138_1 : Correct (atWord R24_138 1) := valid_of_gate _ 17 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


















private theorem W24_138_2 : Correct (atWord R24_138 2) := valid_of_gate _ 17 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


















private theorem W24_138_3 : Correct (atWord R24_138 3) := valid_of_gate _ 17 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_138_4 : Correct (atWord R24_138 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W24_138_5 : Correct (atWord R24_138 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))













private theorem W24_138_6 : Correct (atWord R24_138 6) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_138_7 : Correct (atWord R24_138 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_138_8 : Correct (atWord R24_138 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


















private theorem W24_138_9 : Correct (atWord R24_138 9) := valid_of_gate _ 17 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


















private theorem W24_138_10 : Correct (atWord R24_138 10) := valid_of_gate _ 17 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_138_11 : Correct (atWord R24_138 11) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_138_12 : Correct (atWord R24_138 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


















private theorem W24_138_13 : Correct (atWord R24_138 13) := valid_of_gate _ 17 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_138_14 : Correct (atWord R24_138 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


















private theorem W24_138_15 : Correct (atWord R24_138 15) := valid_of_gate _ 17 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_138_16 : Correct (atWord R24_138 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W24_138_17 : Correct (atWord R24_138 17) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_138_18 : Correct (atWord R24_138 18) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_138_19 : Correct (atWord R24_138 19) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_138_20 : Correct (atWord R24_138 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_138_21 : Correct (atWord R24_138 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_138_22 : Correct (atWord R24_138 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_138_23 : Correct (atWord R24_138 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_138_24 : Correct (atWord R24_138 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_138 : wt ((2^4226780345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 4226780345 (R24_138.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_138_0 (.step W24_138_1 (.step W24_138_2 (.step W24_138_3 (.step W24_138_4 (.step W24_138_5 (.step W24_138_6 (.step W24_138_7 (.step W24_138_8 (.step W24_138_9 (.step W24_138_10 (.step W24_138_11 (.step W24_138_12 (.step W24_138_13 (.step W24_138_14 (.step W24_138_15 (.step W24_138_16 (.step W24_138_17 (.step W24_138_18 (.step W24_138_19 (.step W24_138_20 (.step W24_138_21 (.step W24_138_22 (.step W24_138_23 (.step W24_138_24 (.nil _))))))))))))))))))))))))))
private def R24_202 : RowInfo := ⟨147926426347074375,6186332345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,64756385711116613,10732739,917515716129967,[106109487788493750,107499202332369375,9150261142522500,127210578466661250,92125072914847500,120574159926845625,116055376468721250,41769501282856875,95931160504554375,139546561665575625,69095948404580625,4656457207276875,18343662823550625,143204394605745000,78065574648311250,95945072845936875,146838584541371250,133558369515821250,64077752607433125,4002189055837500,19752327246526875,17815471054445625,112567438756245000,120177121303614375]⟩,⟨10609137000,11322702762477285,28070561,5890452495041083,[106477771558330181,27279690308123306,86545181638965806,93799927220421431,92022027080361431,124767903022062056,143000197811768306,75343274361608306,83440960813009556,98826252942964556,136737515309648306,141252891829849556,114215220014567681,72182710365643931,62826118561881431,82621791805099556,32447051278144556,146867796305029556,146790351870709556,134147396176797056,98273125316415806,24454193576359556,1752805390213931,5387577047777681]⟩,⟨10609137000,123229923507779150,4235070,110985455081470923,[63623127466136767,13303496908532392,59753713685218642,5198138199743017,3967875934478017,59216585534284267,27028809471527392,96460656155569267,113019132874701142,2535387979613017,118178021966334892,112622633637191767,28927145788279267,84310881064365517,133108201355432392,104607679392579892,31977704473044892,99072934354697392,92277929233603642,2960801727589267,52048398164190517,46269942347492392,130363449352967392,75691151323215517]⟩,⟨424365480,178066585008891791,0,111597535234178600,[]⟩,⟨1178793000,173890795555227252,7,72826016672775077,[87065500324575077,45191964286621952,14467454744233202]⟩,⟨3536379000,11587205063366154,1,96444846313817718,[65773076891938968,23729808922873968,104011744642182093]⟩,⟨757795500,102925250811984850,1,85729359401349628,[]⟩,⟨212182740,142605078031004360,0,124570003736800525,[]⟩,⟨5304568500,158979164525625573,183402,130140285066272082,[98631672292563957,63429458757579582,119446978349679582,28158432771504582,37225477821947082,115764089301716457,109210326758943957,85943938551635832,55657563467987082,126013778947592082,12002743275562707,62848672481825832,12489385619621457,111885783769674582,127311835169499582,80742390125557707,125425258462168332]⟩,⟨5304568500,250059367887681065,69583,364711874502098,[139198548297349598,134352743958403973,76378041970330223,108942999222973973,11109977432149598,99531417882246473,17890652161673348,84672068492732723,73744804237579598,65328664025415848,25933330181980223,61988379079602098,24743257916042723,111635742869121473,85746724656818348,78910097949598973,93764231140425848]⟩,⟨1768189500,284922540381967801,3,54110120638339193,[110796102127172318,144246279255307943,24732415269452318]⟩,⟨70727580,86109373232611141,1,125417595494779575,[]⟩,⟨5304568500,52500001742674403,187001,32726611653269227,[16653422347840477,96957853198021102,32909066363832352,21830708398026727,90500829007529227,46986984408647977,114568862698067977,51384663371481727,71420696236172977,98355628669201102,107885810699106727,29478356939815477,96038852990483602,112775748793397977,114817920496562977,132450550390686727,26169464431300477]⟩,⟨757795500,185752253127484005,0,8457945057116443,[]⟩,⟨5304568500,99527793586712001,80363,147053019196030278,[84841185199527153,74060085784761528,62478025567279653,108119998395915903,42379060089692778,77640971068733403,8109111520641528,96775599279810903,106164724695852153,74610088589417778,72803426078584653,37262226458779653,120208501374968403,85470457910414028,64762772071945278,109215119688180903,33668353417525278]⟩,⟨212182740,63331991179586200,1,143686121539048625,[]⟩,⟨3536379000,180020480559189913,4,497684589936392,[83318958117951392,107608906853730767,84528512687402642]⟩,⟨1178793000,246327098814148984,8,48428597176673283,[39809627108764533,75429383512287033,78180607137471408]⟩,⟨392931000,267350598319932450,0,127261201551458723,[]⟩,⟨5239080,169624038957061498,0,98001403750810800,[]⟩,⟨249480,7022280610248751,0,44624146871555999,[]⟩,⟨3960,98617617564716249,0,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_202_0 : Correct (atWord R24_202 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


























private theorem W24_202_1 : Correct (atWord R24_202 1) := valid_of_gate _ 25 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


























private theorem W24_202_2 : Correct (atWord R24_202 2) := valid_of_gate _ 25 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


























private theorem W24_202_3 : Correct (atWord R24_202 3) := valid_of_gate _ 25 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_202_4 : Correct (atWord R24_202 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W24_202_5 : Correct (atWord R24_202 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_202_6 : Correct (atWord R24_202 6) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_202_7 : Correct (atWord R24_202 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_202_8 : Correct (atWord R24_202 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



















private theorem W24_202_9 : Correct (atWord R24_202 9) := valid_of_gate _ 18 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



















private theorem W24_202_10 : Correct (atWord R24_202 10) := valid_of_gate _ 18 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_202_11 : Correct (atWord R24_202 11) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_202_12 : Correct (atWord R24_202 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



















private theorem W24_202_13 : Correct (atWord R24_202 13) := valid_of_gate _ 18 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_202_14 : Correct (atWord R24_202 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



















private theorem W24_202_15 : Correct (atWord R24_202 15) := valid_of_gate _ 18 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_202_16 : Correct (atWord R24_202 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W24_202_17 : Correct (atWord R24_202 17) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_202_18 : Correct (atWord R24_202 18) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_202_19 : Correct (atWord R24_202 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_202_20 : Correct (atWord R24_202 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_202_21 : Correct (atWord R24_202 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_202_22 : Correct (atWord R24_202 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_202_23 : Correct (atWord R24_202 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_202_24 : Correct (atWord R24_202 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_202 : wt ((2^6186332345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 6186332345 (R24_202.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_202_0 (.step W24_202_1 (.step W24_202_2 (.step W24_202_3 (.step W24_202_4 (.step W24_202_5 (.step W24_202_6 (.step W24_202_7 (.step W24_202_8 (.step W24_202_9 (.step W24_202_10 (.step W24_202_11 (.step W24_202_12 (.step W24_202_13 (.step W24_202_14 (.step W24_202_15 (.step W24_202_16 (.step W24_202_17 (.step W24_202_18 (.step W24_202_19 (.step W24_202_20 (.step W24_202_21 (.step W24_202_22 (.step W24_202_23 (.step W24_202_24 (.nil _))))))))))))))))))))))))))
private def R24_304 : RowInfo := ⟨147926426347074375,9309368345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,242279234269171613,138523428035,96110523749378092,[106109487788493750,107499202332369375,9150261142522500,127210578466661250,92125072914847500,120574159926845625,116055376468721250,41769501282856875,95931160504554375,139546561665575625,69095948404580625,4656457207276875,18343662823550625,143204394605745000,78065574648311250,95945072845936875,146838584541371250,133558369515821250,64077752607433125,4002189055837500,19752327246526875,17815471054445625,112567438756245000,120177121303614375,66975744686915625,147323536911148125,121457072039428125,4047013195665000,88014546901503750,88739651282782500,31296108097443750,111694990439505000,88263067288646250,95607090785270625,45368219643594375,16750043047237500,77366712257649375]⟩,⟨10609137000,78422775696121035,126809068824,33008905207642333,[100603034882397056,12216976840446431,1653844554036431,10746185493840806,141275151154890806,84897652216677056,47083288576746431,86006895910813931,75728628778727681,99383100021252056,140969553104633306,114245808532905806,56887813304869556,50688413143746431,106566456561364556,89610222637607681,55973840335791431,29818540448997056,115189280177893931,41905677658472681,77697625773692681,134347964476397681,38142761956302056,74854250064143306,23390078300385806,94691806161705806,116328749732620181,4382871508062056,73050179486912681,127834033931153306,112351102672605806,56473250061606431,45501425261592056,64952841957175181,13501003264752056,114441547734688931,41378114191836431]⟩,⟨10609137000,144724220729676650,18575572551,108869436183978423,[22750551919834267,87280631259026767,119030085168923017,41504567704088017,13629172742766142,73471870738444267,76198406484313642,144711455489181142,95116499307758017,103157655026164267,24933978707093017,114014751332910517,39507240275741767,16793172822006142,63752897754724267,50871936337836142,67365336298215517,42580798262430517,77131688704183642,6190514781656767,47008932105688642,37555285572293017,4961487322622392,128535939052699267,106342946052581767,135098504967006142,117429022366834267,109749969312221767,131811718298841142,121679446370910517,104252263638761767,85327178814958642,47003285737461142,73246396767407392,37051080041556142,28096041429634267,115258046794003642]⟩,⟨424365480,194771997357516791,1,4181733832519850,[]⟩,⟨1178793000,204127591906238503,1,94375998602501327,[]⟩,⟨3536379000,173295596598056155,224,74393702013632718,[137486066525888001,75761121570739251,2831550894923001,12786342205466751,40930076942359251,62763441723107376,92776313110686126,50661217261884876]⟩,⟨757795500,128428846997552351,0,34165319951927128,[]⟩,⟨212182740,172452081427214361,1,68746084138478650,[]⟩,⟨5304568500,285717559543860572,46,13425137457212082,[10399252737909582,102909916608163332,34889749511722707,36399769530159582,70274351918310207]⟩,⟨5304568500,154170301006573565,42,48893934747257723,[123411933627898973,73545043009408973,28433508529776473,99587968307743973,117523454092890848]⟩,⟨1768189500,292607030062335301,62,57952365478522943,[51241307104324193,105823830853470443,28574660109636068,70238583360407318,113808792361744193]⟩,⟨70727580,112503924743438640,0,145046455004413950,[]⟩,⟨5304568500,242551909562198153,41,121320981808810477,[39094359602826727,89997264719427352,127935020273594227,63566396915674852,141424494316921102]⟩,⟨757795500,42030022221480254,1,71660088442747693,[]⟩,⟨5304568500,182832116498522001,10,72936673075964028,[24506804267076528,118468640278189653,104130187023184653,99238287497230278,93219198337341528]⟩,⟨212182740,266469805338866201,0,103760186025834875,[]⟩,⟨3536379000,211092547527632413,183,61054804353702017,[95060982173891225,4566486017279975,5060516502731225,90506811930768725,40862503893523100,37574431573243100,32152132143614975,94079762112022475]⟩,⟨1178793000,289761170920573984,0,5829795687679533,[]⟩,⟨392931000,180649508230568701,0,13163235210349973,[]⟩,⟨5239080,102969443686047748,0,32516187344200800,[]⟩,⟨249480,45611783135572501,1,12466228100452874,[]⟩,⟨3960,98617617564716249,0,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_304_0 : Correct (atWord R24_304 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







































private theorem W24_304_1 : Correct (atWord R24_304 1) := valid_of_gate _ 38 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







































private theorem W24_304_2 : Correct (atWord R24_304 2) := valid_of_gate _ 38 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







































private theorem W24_304_3 : Correct (atWord R24_304 3) := valid_of_gate _ 38 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_304_4 : Correct (atWord R24_304 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_304_5 : Correct (atWord R24_304 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W24_304_6 : Correct (atWord R24_304 6) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_304_7 : Correct (atWord R24_304 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_304_8 : Correct (atWord R24_304 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W24_304_9 : Correct (atWord R24_304 9) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W24_304_10 : Correct (atWord R24_304 10) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W24_304_11 : Correct (atWord R24_304 11) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_304_12 : Correct (atWord R24_304 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W24_304_13 : Correct (atWord R24_304 13) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_304_14 : Correct (atWord R24_304 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W24_304_15 : Correct (atWord R24_304 15) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_304_16 : Correct (atWord R24_304 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W24_304_17 : Correct (atWord R24_304 17) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_304_18 : Correct (atWord R24_304 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_304_19 : Correct (atWord R24_304 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_304_20 : Correct (atWord R24_304 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_304_21 : Correct (atWord R24_304 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_304_22 : Correct (atWord R24_304 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_304_23 : Correct (atWord R24_304 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_304_24 : Correct (atWord R24_304 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_304 : wt ((2^9309368345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 9309368345 (R24_304.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_304_0 (.step W24_304_1 (.step W24_304_2 (.step W24_304_3 (.step W24_304_4 (.step W24_304_5 (.step W24_304_6 (.step W24_304_7 (.step W24_304_8 (.step W24_304_9 (.step W24_304_10 (.step W24_304_11 (.step W24_304_12 (.step W24_304_13 (.step W24_304_14 (.step W24_304_15 (.step W24_304_16 (.step W24_304_17 (.step W24_304_18 (.step W24_304_19 (.step W24_304_20 (.step W24_304_21 (.step W24_304_22 (.step W24_304_23 (.step W24_304_24 (.nil _))))))))))))))))))))))))))
private def R24_326 : RowInfo := ⟨147926426347074375,9982964345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,96700846435542862,1084474563,23321329832563717,[106109487788493750,107499202332369375,9150261142522500,127210578466661250,92125072914847500,120574159926845625,116055376468721250,41769501282856875,95931160504554375,139546561665575625,69095948404580625,4656457207276875,18343662823550625,143204394605745000,78065574648311250,95945072845936875,146838584541371250,133558369515821250,64077752607433125,4002189055837500,19752327246526875,17815471054445625,112567438756245000,120177121303614375,66975744686915625,147323536911148125,121457072039428125,4047013195665000,88014546901503750,88739651282782500,31296108097443750,111694990439505000,88263067288646250,95607090785270625,45368219643594375,16750043047237500,77366712257649375,33855614253058125,40109529203493750]⟩,⟨10609137000,172344316233946035,855988267828,79969675476554833,[119387342989962056,16913053867337681,76791076984296431,29530493601405806,145971228181782056,12108458299862681,65867596684311431,90702972937705181,2939434861913306,118167408128817056,145665630131524556,41456614616091431,75672121412434556,55384490170637681,33777262644550181,108394530745172681,60669917362682681,104955772879257056,133973588285458931,46601754685363931,4908431856878306,5205846236888306,42838838983193306,2065056147328931,42174386407950806,99387883188597056,43539555815805806,23167179615627056,77746256513803931,55044840014338931,131135410780170806,61169327088497681,120638657691852056,83737150064740181,18197080291643306,41652353817874556,60162422299401431,76165680509922056,48227135244212681]⟩,⟨10609137000,238645761267501650,828172622719,7903780105816548,[34490744487062392,127197285987602392,18064429090761142,53244760271316142,53545827471341767,120432641007356767,87938599051541767,36701683870682392,142077269576670517,114897847593392392,64850633435668642,13049095254748642,51247432842969892,56709827550581767,110713668023636767,62612128905064267,107281991026791142,89541568531343017,88871881271411767,46107169510232392,93969702374601142,49295478139521142,44878142051198017,27570282974537392,118083138619809892,27088733348507392,16463366288672392,121490161879449892,23801946680342392,20713790292748642,115992456205989892,125243833543534267,93964056006373642,84986589334635517,76967734770131767,75056811698546767,126998239361231767,85833276253680517,106285101714594892]⟩,⟨424365480,265213152760885541,0,39402311534204225,[]⟩,⟨1178793000,218215822986912252,2,101420114142838202,[24561012252629645,38156722698708395]⟩,⟨3536379000,46501516871992404,1687,10996662150600843,[102265488824203626,103937583732086751,9875666435259876,125492190850856751,69106539103706751,69807557263444251,57555735409001751,78837679423232376,14213525391315501,90262749897900501,111943136182607376]⟩,⟨757795500,278703311858072351,7,109302552382187128,[10114382639265253,113974449309095878]⟩,⟨212182740,55050155754933110,1,10045121302338025,[]⟩,⟨5304568500,182403864952253073,2,109694716508482707,[71448254087495832,44208953772022707]⟩,⟨5304568500,154170301006573564,2,48893934747257723,[123411933627898973,73545043009408973]⟩,⟨1768189500,236254105739640301,6,29775903317175443,[44197191563987318,141044408555154818]⟩,⟨70727580,154768617985459890,1,18252375278350200,[]⟩,⟨5304568500,26532366325200652,6,13311210190311727,[86055129871739227,101737457286655477]⟩,⟨757795500,65510407355936505,3,83400281009975818,[18085678537625818,102605189087908318]⟩,⟨5304568500,192224270552304500,0,77632750102855278,[99644036697336528,137252948385754653]⟩,⟨212182740,196028649935497450,1,68539608324150500,[]⟩,⟨3536379000,253357240769653662,3330,82187150974712642,[123237444335238725,11610601557616850,117766365148121225,118683274092116225,47906619433859975,2353853871558725,60328594304962475,101123877652359350,97339643024188100,36172013883864350,124122503082764975]⟩,⟨1178793000,78437704710467735,7,48094488929700783,[93669202743475581,27494241900942456]⟩,⟨392931000,96120121746526200,0,118824968315403098,[]⟩,⟨5239080,102969443686047748,1,32516187344200800,[]⟩,⟨249480,45611783135572501,1,12466228100452874,[]⟩,⟨3960,98617617564716249,0,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_326_0 : Correct (atWord R24_326 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))









































private theorem W24_326_1 : Correct (atWord R24_326 1) := valid_of_gate _ 40 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))









































private theorem W24_326_2 : Correct (atWord R24_326 2) := valid_of_gate _ 40 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))









































private theorem W24_326_3 : Correct (atWord R24_326 3) := valid_of_gate _ 40 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_326_4 : Correct (atWord R24_326 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W24_326_5 : Correct (atWord R24_326 5) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))













private theorem W24_326_6 : Correct (atWord R24_326 6) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_326_7 : Correct (atWord R24_326 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_326_8 : Correct (atWord R24_326 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W24_326_9 : Correct (atWord R24_326 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_326_10 : Correct (atWord R24_326 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_326_11 : Correct (atWord R24_326 11) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_326_12 : Correct (atWord R24_326 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W24_326_13 : Correct (atWord R24_326 13) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_326_14 : Correct (atWord R24_326 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_326_15 : Correct (atWord R24_326 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_326_16 : Correct (atWord R24_326 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W24_326_17 : Correct (atWord R24_326 17) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_326_18 : Correct (atWord R24_326 18) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_326_19 : Correct (atWord R24_326 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_326_20 : Correct (atWord R24_326 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_326_21 : Correct (atWord R24_326 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_326_22 : Correct (atWord R24_326 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_326_23 : Correct (atWord R24_326 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_326_24 : Correct (atWord R24_326 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_326 : wt ((2^9982964345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 9982964345 (R24_326.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_326_0 (.step W24_326_1 (.step W24_326_2 (.step W24_326_3 (.step W24_326_4 (.step W24_326_5 (.step W24_326_6 (.step W24_326_7 (.step W24_326_8 (.step W24_326_9 (.step W24_326_10 (.step W24_326_11 (.step W24_326_12 (.step W24_326_13 (.step W24_326_14 (.step W24_326_15 (.step W24_326_16 (.step W24_326_17 (.step W24_326_18 (.step W24_326_19 (.step W24_326_20 (.step W24_326_21 (.step W24_326_22 (.step W24_326_23 (.step W24_326_24 (.nil _))))))))))))))))))))))))))
private def R24_398 : RowInfo := ⟨147926426347074375,12187460345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,13173784692417863,47486655336,116621057799634342,[54013838639743717,121382708925101842,80518750517968717,141248474152768717,130571219359329967,16579347830183092,120524150192428717,61793733502875592,65115016434105592,40318041254473717,102966167595039967,85516875891459967,140964098035118092,92818335102116842,100711286485322467,124837543531058092,33051116198224342,105227849817853717,145464753556980592,81566369602967467,114959556803479342,123744352349475592,104964105050929342,39208121400711217,111500946884559967,68499561442311217,9710265301749967,32867759076384967,132218458748124967,147408180739958092,74582208335993092,23369825361506842,42168255214223092,20486245213541842,37363532899316842,27250168048991842]⟩,⟨10609137000,154636579144403535,1775725368,51821055669121708,[85758849813249208,86682719923640458,73119449241202333,111566225835802333,53668628787989833,16308431564664208,132019553986057333,142647599341587958,112076667237774208,4875938719889833,63475384093837333,54207217984533583,111295522643667958,113500941641427958,17798802270237958,143995705455839833,25635935846611708,6290792044025458,67926654182624833,28550542059254833,135806915557051708,101315056323468583,128028588684712333,51912162177114208,24776622884501083,74132629596491083,6733809016548583,6928339775594833,16209973842402958,75662220549779833,45179185601287333,86532263660808583,37181783731831708,72359020217596708,97334029216014208,83391660635647333]⟩,⟨10609137000,168315975279790400,7494396417,37054724654167173,[46479597970555923,79424749240445298,130920812415237798,18483223827318423,45279704370884673,65006186105830923,80840793890857173,16453152138907173,86949805130658423,24799565022232173,28655218067459673,37922057947869048,133303252672715298,23454190622095923,45881789892408423,138736958291932173,45963095551231548,137650251474080298,106762178921022798,116885029617965298,10759127306772798,86641753607909673,117760166248458423,106171005430835298,59448688965415923,1515497380630923,75531417359868423,50111118257950923,11815689923896548,38712714234914673,92884851773589048,34488639807230298,55070181345899673,108814781085760923,39612228979807173,24937255369621548]⟩,⟨424365480,107514060189865541,2,12005435282459225,[72356790884298325]⟩,⟨1178793000,181296861696451003,0,63665882234945702,[76180736409880895]⟩,⟨3536379000,75903042605572404,187,141465932593362093,[52909909383497718,133066732744624593,136169663413285218,15640074187153968,33551906043334593,144603817597365843,132587752847466468]⟩,⟨757795500,122674760521914851,0,11993525451446503,[]⟩,⟨212182740,291765848734949361,1,147697719055008025,[]⟩,⟨5304568500,39572589371509322,58,96163332506096457,[101838615995770930,51624768650742805,49151096059985305,14660184857847805,90265513298247805,5125724150716555]⟩,⟨5304568500,26708004786564814,52,43047040425238973,[33404531699392786,15918668298872161,97495440664594036,27134958261765286,14281497188297161,77562814335979036]⟩,⟨1768189500,293887778342396550,57,58592739618553568,[76453175711356157,143172086449746782,63161592112669907,53332856821563032,22913786015599907,91437833836399907]⟩,⟨70727580,121190739164723641,1,136526694706615200,[]⟩,⟨5304568500,43404832797311902,124,2452692163705477,[128576842228688070,102368805002891820,18121684713746820,114394943443258695,87537982119765570,95930032198114320]⟩,⟨757795500,87394497532635254,1,10731737293457068,[]⟩,⟨5304568500,238164154511023251,93,4128935768905278,[66374082473338252,125473003827200752,103175802981397627,70745778670331377,138915988300869502,93378630745922002]⟩,⟨212182740,124529485083382451,0,13495274635431125,[]⟩,⟨3536379000,190544890338823662,24,18623056988194517,[43560076728223892,42123690447120767,89790717577219517,70605965357983892,16214738281774517,75535666409987642,116136264303990767]⟩,⟨1178793000,56887722780741485,0,18024746702175783,[91664553261640581]⟩,⟨392931000,198357245320111201,1,41311855017783098,[131135462605542473]⟩,⟨5239080,136881430753756498,0,107356434666040800,[]⟩,⟨249480,187106625728426250,0,141097903184865374,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_398_0 : Correct (atWord R24_398 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






































private theorem W24_398_1 : Correct (atWord R24_398 1) := valid_of_gate _ 37 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






































private theorem W24_398_2 : Correct (atWord R24_398 2) := valid_of_gate _ 37 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






































private theorem W24_398_3 : Correct (atWord R24_398 3) := valid_of_gate _ 37 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_398_4 : Correct (atWord R24_398 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_398_5 : Correct (atWord R24_398 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))









private theorem W24_398_6 : Correct (atWord R24_398 6) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_398_7 : Correct (atWord R24_398 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_398_8 : Correct (atWord R24_398 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W24_398_9 : Correct (atWord R24_398 9) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W24_398_10 : Correct (atWord R24_398 10) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W24_398_11 : Correct (atWord R24_398 11) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_398_12 : Correct (atWord R24_398 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W24_398_13 : Correct (atWord R24_398 13) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_398_14 : Correct (atWord R24_398 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W24_398_15 : Correct (atWord R24_398 15) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_398_16 : Correct (atWord R24_398 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))









private theorem W24_398_17 : Correct (atWord R24_398 17) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_398_18 : Correct (atWord R24_398 18) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_398_19 : Correct (atWord R24_398 19) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_398_20 : Correct (atWord R24_398 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_398_21 : Correct (atWord R24_398 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_398_22 : Correct (atWord R24_398 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_398_23 : Correct (atWord R24_398 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_398_24 : Correct (atWord R24_398 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_398 : wt ((2^12187460345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 12187460345 (R24_398.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_398_0 (.step W24_398_1 (.step W24_398_2 (.step W24_398_3 (.step W24_398_4 (.step W24_398_5 (.step W24_398_6 (.step W24_398_7 (.step W24_398_8 (.step W24_398_9 (.step W24_398_10 (.step W24_398_11 (.step W24_398_12 (.step W24_398_13 (.step W24_398_14 (.step W24_398_15 (.step W24_398_16 (.step W24_398_17 (.step W24_398_18 (.step W24_398_19 (.step W24_398_20 (.step W24_398_21 (.step W24_398_22 (.step W24_398_23 (.step W24_398_24 (.nil _))))))))))))))))))))))))))
private def R24_439 : RowInfo := ⟨147926426347074375,13442798345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,143550247288797862,3241766191,130356619064059342,[59786486684657467,96222501771144967,145706981816158717,5526279604828717,124705763468034967,139651832916358717,10528290661371217,133107282662228092,123871663978074967,33227521790946217,39216457915759342,34936599613678717,101715659800487467,80521295456601217,56562593961761842,104883856559089342,78638330340694342,86805492311175592,54763645288584967,62837746203231217,51516113017256842,45906411589521217,124824984176516842,91533185190459967,85115676158370592,94792024322119342,81330080354160592,64366742138181217,36310830297741217,354148148867467,41765353855583092]⟩,⟨10609137000,209226154385854785,3391311454,46957924518744208,[38937291313908583,76000536805158583,100414236861927958,13291997302696708,36554861915287333,24308467922727958,123787498012040458,99807497452002958,42897698545190458,60959720288079208,65656368483796708,120091508130582958,128789801686533583,147839844802490458,32230422382522333,7131974397410458,40680087745012333,110764584715398583,53263014454387333,114342115254082333,8743693076482333,131672502874775458,53030568024024208,34185863518295458,87291988206911083,95608365249112333,130502352950583583,50148953835342958,127727882054112958,25778003119857958,11220794610387958]⟩,⟨10609137000,191332321182340401,3838796168,125741902656089673,[118934683640397798,117271788994719048,142428985366512798,7327720692292173,128147830404702798,63651191548664673,31095788230507173,131479196943828423,34142140539727173,116549401954735923,124386511609719048,75156565916026548,51400328241262173,42006479113707798,147432135402772173,101855120140023423,51652216534402173,52684668112045923,102038259540217173,71121480567370923,67288386537592173,62623082964442173,14112363409878423,136973929644772173,106177439618375298,110109958431331548,3429001506275298,83976701402469048,81820648449273423,146694643499499048,75297764884342173]⟩,⟨424365480,92033711413473040,1,87875849699131100,[]⟩,⟨1178793000,56117638497421003,5,46097356914975077,[31854112512369452,10194125416252577]⟩,⟨3536379000,86928614755664904,4,5483876075554593,[25345979008266468,71507288239941468]⟩,⟨757795500,173533460338839850,0,69580794131012128,[]⟩,⟨212182740,264164795221165610,1,121034024789674900,[]⟩,⟨5304568500,231759077657801823,3265,37898566547947707,[16678136156335930,104590206580522180,86803239336858430,83857715119707805,14599276143614680,100662121215575305,133068368335807180,131405550936322180,82371508791115930,2137230849282805,21067275086645305]⟩,⟨5304568500,45418066617024815,1402,58833655094689598,[132560434773120286,138350779245017161,71388593477548411,55543440039065911,72397770592235911,6434880869389036,38500763151579661,87957591896137786,147720235907090911,127924521892145911,67485632204829661]⟩,⟨1768189500,215762133258660300,5,19529917076685443,[55083551944507943,46269035830622318]⟩,⟨70727580,144411262329312390,0,96684286255144575,[]⟩,⟨5304568500,31395497475578152,64,112216532078809852,[9717833368221195,57013610476374945,87616200084026820,21262269599674320,119361792643896195,101108710026188070,119570433678799320,48745138164900570,105002036273623695,1509538603551195,24499939206294945]⟩,⟨757795500,261539140482412754,0,27056637471918943,[]⟩,⟨5304568500,203045665440358250,3074,70180280038440903,[67385687998893877,93714158795537002,29458530600770752,33167881670563252,139315062040308877,116135114678604502,65182180833033877,38659639953714502,94190058695754502,105891194239970752,36770756144402002]⟩,⟨212182740,164566790012253701,0,78535013379411125,[]⟩,⟨3536379000,247677400571121162,0,53620895858563892,[102446655257127017,45882408225561392]⟩,⟨1178793000,254178642618002734,3,901699044835158,[33628624539773283,87624334526783283]⟩,⟨392931000,57196510974229950,0,105794746683475598,[]⟩,⟨5239080,10588513398151499,1,37778392234017675,[]⟩,⟨249480,71338118152455001,1,89645233151100374,[]⟩,⟨3960,98617617564716249,0,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_439_0 : Correct (atWord R24_439 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

































private theorem W24_439_1 : Correct (atWord R24_439 1) := valid_of_gate _ 32 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))

































private theorem W24_439_2 : Correct (atWord R24_439 2) := valid_of_gate _ 32 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))

































private theorem W24_439_3 : Correct (atWord R24_439 3) := valid_of_gate _ 32 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_439_4 : Correct (atWord R24_439 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W24_439_5 : Correct (atWord R24_439 5) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_439_6 : Correct (atWord R24_439 6) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_439_7 : Correct (atWord R24_439 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_439_8 : Correct (atWord R24_439 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W24_439_9 : Correct (atWord R24_439 9) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))













private theorem W24_439_10 : Correct (atWord R24_439 10) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_439_11 : Correct (atWord R24_439 11) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_439_12 : Correct (atWord R24_439 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W24_439_13 : Correct (atWord R24_439 13) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_439_14 : Correct (atWord R24_439 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W24_439_15 : Correct (atWord R24_439 15) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_439_16 : Correct (atWord R24_439 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W24_439_17 : Correct (atWord R24_439 17) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_439_18 : Correct (atWord R24_439 18) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_439_19 : Correct (atWord R24_439 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_439_20 : Correct (atWord R24_439 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_439_21 : Correct (atWord R24_439 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_439_22 : Correct (atWord R24_439 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_439_23 : Correct (atWord R24_439 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_439_24 : Correct (atWord R24_439 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_439 : wt ((2^13442798345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 13442798345 (R24_439.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_439_0 (.step W24_439_1 (.step W24_439_2 (.step W24_439_3 (.step W24_439_4 (.step W24_439_5 (.step W24_439_6 (.step W24_439_7 (.step W24_439_8 (.step W24_439_9 (.step W24_439_10 (.step W24_439_11 (.step W24_439_12 (.step W24_439_13 (.step W24_439_14 (.step W24_439_15 (.step W24_439_16 (.step W24_439_17 (.step W24_439_18 (.step W24_439_19 (.step W24_439_20 (.step W24_439_21 (.step W24_439_22 (.step W24_439_23 (.step W24_439_24 (.nil _))))))))))))))))))))))))))
private def R24_500 : RowInfo := ⟨147926426347074375,15310496345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,100654460691384112,15265761,89613974502690592,[144612858277119967,99888411703204342,124259088517451842,310478638202467,6171582069902467,47456518321224967,88923078499613092,117478441331625592,44539516891382467,2285385807437467,139356124161128092,7057122560751217,77205107571199342,52029286617557467,86567370696819967,106099639346683717,127325326552298092,52494431504027467,10958341796634967,124387909923276217,55794554735432467,117869615673542467,89901391583252467]⟩,⟨10609137000,208873484569606035,14786270,40350005856399208,[57749441775387958,51322930452384208,100237901953803583,51398899026837958,69761509350498583,49858468031486083,91146978439754833,68698307345007958,23426612374404208,41182368224234833,73136680902125458,68462503188693583,12538693309379833,13825314627965458,147822595050369208,96691546155316708,80318318934444208,7682909739744208,78506748670087333,108959260163969833,66451611956343583,47579313268724833,15489794162808583]⟩,⟨10609137000,61178597417275401,10760815,92822959544660298,[85709474635910298,111304244472404673,77352123483980298,25555181721569673,128611869636609048,17869080928794048,107207503047770298,9743144845542798,65539034970504048,128345279229792798,105555799578963423,119416627855244673,101785708041642798,138944274658923423,95218441028680923,10745657347550298,19958336995205298,58355227525940298,36655131764626548,116606606078821548,8643108409280298,100145295256381548,72460656429770298]⟩,⟨424365480,278577482639785541,1,71810811490536725,[]⟩,⟨1178793000,18586145420843502,11,98079031673113202,[75345465792449645,9924575829532145,139735444876567145,67103662108585895]⟩,⟨3536379000,263337769157144904,26,48667366996750218,[83304845808514251,137348408429336751,115871507787285501,132257882852049876]⟩,⟨757795500,58136184148393601,1,134082247365980878,[]⟩,⟨212182740,64349501962334360,1,59715880685583025,[]⟩,⟨5304568500,127721481864420572,239658,11606103668139582,[95629771072865305,93193403044904680,128390435300296555,143514598773575305,93244645167085930,116522982162130930,115546246939027180,126440331154925305,143253456017215930,119678368291135930,125438979126999055,81337631947741555,113380600343414680,35122877494992805,104047976241879055,23130621466231555,139931847612719680,32198643136329055]⟩,⟨5304568500,265261293124929814,420796,59418344526891473,[131688041017136536,23241207378352786,64390881860402161,41807878774640911,66625122547322161,31595088023345911,121238958200464036,75753360097003411,5659265451311536,4852036805970286,29555065388812786,130314057457430911,113938835359828411,92309353028606536,81100899328295911,96722229693568411,116043826934874661,134030434748932786]⟩,⟨1768189500,5719415328615301,13,62434984458737318,[124982398584111782,127385471780296157,2353891163674907,5388323381009282]⟩,⟨70727580,57543118116462391,1,33955462886057700,[]⟩,⟨5304568500,220593573108394402,223656,52457559793922977,[123398164400614320,92596138778946195,121361133028249320,70626763089861195,109923234666923070,147716810478851820,59598003347235570,7148661416824320,55136380412978070,95895118373282445,2198213720880570,42275960660798070,8364428730636195,141789678965987445,142789575895956195,68578409197901820,112208873096372445,70294138718042445]⟩,⟨757795500,110893444236367754,1,131818134467073943,[]⟩,⟨5304568500,179973634829979500,198032,97233767258575278,[96499509408692002,147329251649985127,121356860087484502,120165956868347002,70730063564565127,137286022868891377,87864418488611377,72979981545500752,128204134394482627,19236508073797627,38933178965085127,136608124616610127,89447809157471377,12917017019561377,51915707816994502,78441202996295752,126969110208345127,49167095526195127]⟩,⟨212182740,134719786616043700,0,134358932977733000,[]⟩,⟨3536379000,247343292324148663,1,8432755455533267,[67775475337803725,93049486757163725,144996187276379975,88947640111563725]⟩,⟨1178793000,10279622328077734,23,1152280230064533,[11645628111726831,25406065357364331,6339161400081831,22612767414846831]⟩,⟨392931000,150245657756071201,1,42982396252645598,[105338780281126367]⟩,⟨5239080,31637332957418998,1,74029137030533925,[]⟩,⟨249480,264285630779073750,1,76782065642659124,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_500_0 : Correct (atWord R24_500 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

























private theorem W24_500_1 : Correct (atWord R24_500 1) := valid_of_gate _ 24 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))

























private theorem W24_500_2 : Correct (atWord R24_500 2) := valid_of_gate _ 24 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))

























private theorem W24_500_3 : Correct (atWord R24_500 3) := valid_of_gate _ 24 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_500_4 : Correct (atWord R24_500 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_500_5 : Correct (atWord R24_500 5) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_500_6 : Correct (atWord R24_500 6) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_500_7 : Correct (atWord R24_500 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_500_8 : Correct (atWord R24_500 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




















private theorem W24_500_9 : Correct (atWord R24_500 9) := valid_of_gate _ 19 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




















private theorem W24_500_10 : Correct (atWord R24_500 10) := valid_of_gate _ 19 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_500_11 : Correct (atWord R24_500 11) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_500_12 : Correct (atWord R24_500 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




















private theorem W24_500_13 : Correct (atWord R24_500 13) := valid_of_gate _ 19 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_500_14 : Correct (atWord R24_500 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




















private theorem W24_500_15 : Correct (atWord R24_500 15) := valid_of_gate _ 19 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_500_16 : Correct (atWord R24_500 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_500_17 : Correct (atWord R24_500 17) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_500_18 : Correct (atWord R24_500 18) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_500_19 : Correct (atWord R24_500 19) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_500_20 : Correct (atWord R24_500 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_500_21 : Correct (atWord R24_500 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_500_22 : Correct (atWord R24_500 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_500_23 : Correct (atWord R24_500 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_500_24 : Correct (atWord R24_500 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_500 : wt ((2^15310496345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 15310496345 (R24_500.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_500_0 (.step W24_500_1 (.step W24_500_2 (.step W24_500_3 (.step W24_500_4 (.step W24_500_5 (.step W24_500_6 (.step W24_500_7 (.step W24_500_8 (.step W24_500_9 (.step W24_500_10 (.step W24_500_11 (.step W24_500_12 (.step W24_500_13 (.step W24_500_14 (.step W24_500_15 (.step W24_500_16 (.step W24_500_17 (.step W24_500_18 (.step W24_500_19 (.step W24_500_20 (.step W24_500_21 (.step W24_500_22 (.step W24_500_23 (.step W24_500_24 (.nil _))))))))))))))))))))))))))
private def R24_503 : RowInfo := ⟨147926426347074375,15402350345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,700410138777862,3676902,7479030455284342,[112092988905129967,89419686631399342,74282063241148717,64264365579521842,137197699590951217,126111168129334342,94992711652946842,74851797488717467,46015161648844342,72670856502977467,141750566597764342,143596026156846217,109001075741415592,86581647825296842,23727177912075592,131464023762679342,142582936497375592,79696411278371842,10596391195748092,62466514817706217,147312372051983092,14602325005125592,15116828969241217]⟩,⟨10609137000,264947985353157284,9061296,55524088739733583,[25146045341654833,128975255519576083,128275152345579208,57385005118428583,115255915646587333,129348388457026708,103564668285566083,133487464903758583,12874360240856083,79326393086928583,67178417164449208,141520839860013583,5661631892529208,20730218398730458,111544007899938583,57656565967362958,138675892738974208,125762332690608583,58766519744795458,77274661409411083,62330943577016083,105018089394080458,67415784213117958]⟩,⟨10609137000,71647322489080401,7711217,78762570817900923,[126776946659613423,127564179158399673,82586486019882798,124506907533258423,22671712992412173,100282448515344048,141843391317252798,6708328268875923,12889143718420923,53644243677524673,70363064231193423,118219406636926548,33516256243595298,123046290573815298,3979047251274048,116128966913459673,81239357960744673,50726422553401548,97017355050991548,42824368205727798,39603805962065298,128349599771643423,50131088590441548]⟩,⟨424365480,164813624545649290,1,143560557527881100,[]⟩,⟨1178793000,197668165798103502,9,58988366777330702,[41069931658027577,50649065653839452,26356139865671327,124161322890877577]⟩,⟨3536379000,204534717689984904,40,83581678805376468,[142525532584389876,84475778345938626,128233512925268001,107867980823057376,23918398700676126]⟩,⟨757795500,166331571459654851,0,98137768462522753,[]⟩,⟨212182740,50094216758174360,1,104040908117268025,[]⟩,⟨5304568500,282023807257886822,702379,146641520152858332,[71044972566472180,143031216551635930,63378538910230930,93203465250299680,65903453623169680,115826923314271555,110256199695295930,86235972102567805,103967894644032805,146546239818507805,33781950040876555,35620486820337805,120953720608124680,33508020967959055,32604496097592805,101451163027368430,54706402280817805,5776249271587180,30914903439824680]⟩,⟨5304568500,182235393752263564,296068,146537069924970848,[96745886854595911,53533688437192786,57931455752267161,51886810891644661,84054436097720911,134472585736961536,15549382741496536,41730003613637161,102105179410706536,27794136431415286,85573881464535286,53107210052869036,59701929934625911,64717580299460911,48915138203278411,29622156759924661,49862551680405286,134002592395018411,78376829750698411]⟩,⟨1768189500,266992064461110300,28,45144882677910443,[134922118931543657,143756775881948657,38019946527989282,98938632533309282,132835399269552407]⟩,⟨70727580,144578316452798640,1,45315143283122700,[]⟩,⟨5304568500,19237669599634403,884198,86842866878176102,[69523209576298695,126925761155370570,145583980933755570,106793980824634320,118526522026464945,94760653333710570,12154632277140570,60773035055910570,137243482106469945,9862244777863695,87980506131069945,72930392320524945,63826397728071195,60350793766440570,115559753767697445,98314043178454320,101517409193252445,107380154131989945,996045502179945]⟩,⟨757795500,125204414148356505,0,119678868160406443,[]⟩,⟨5304568500,259602767025092001,919220,117753582093469653,[91710624535419502,22177870804869502,57764923747052002,51061234452868252,48484022786979502,86557254036900127,57349198598456377,18576021996812002,128928035596256377,143079298284937627,3823970679058252,47289853259295127,91090508038419502,54986813784182002,46208025264547627,35062815597699502,33975648134332627,82048915499072002,35371198543820752]⟩,⟨212182740,275379358591466201,0,76057043881031750,[]⟩,⟨3536379000,184697996016804913,43,41425944844067642,[128917284533771225,84362672335878725,138146968213443725,66478860502663100,94932355195239350]⟩,⟨1178793000,136405485560196484,0,122099465634109533,[126343663074642033,52626495656413908,23219800510495158,141896938332162033]⟩,⟨392931000,19442279066337450,1,29033376941543723,[67404314495538098]⟩,⟨5239080,119340747787700249,0,27838671886585800,[]⟩,⟨249480,19885448118690000,0,83213649396879749,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_503_0 : Correct (atWord R24_503 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

























private theorem W24_503_1 : Correct (atWord R24_503 1) := valid_of_gate _ 24 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))

























private theorem W24_503_2 : Correct (atWord R24_503 2) := valid_of_gate _ 24 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))

























private theorem W24_503_3 : Correct (atWord R24_503 3) := valid_of_gate _ 24 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_503_4 : Correct (atWord R24_503 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_503_5 : Correct (atWord R24_503 5) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W24_503_6 : Correct (atWord R24_503 6) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_503_7 : Correct (atWord R24_503 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_503_8 : Correct (atWord R24_503 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





















private theorem W24_503_9 : Correct (atWord R24_503 9) := valid_of_gate _ 20 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





















private theorem W24_503_10 : Correct (atWord R24_503 10) := valid_of_gate _ 20 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W24_503_11 : Correct (atWord R24_503 11) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_503_12 : Correct (atWord R24_503 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





















private theorem W24_503_13 : Correct (atWord R24_503 13) := valid_of_gate _ 20 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_503_14 : Correct (atWord R24_503 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





















private theorem W24_503_15 : Correct (atWord R24_503 15) := valid_of_gate _ 20 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_503_16 : Correct (atWord R24_503 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W24_503_17 : Correct (atWord R24_503 17) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_503_18 : Correct (atWord R24_503 18) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_503_19 : Correct (atWord R24_503 19) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_503_20 : Correct (atWord R24_503 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_503_21 : Correct (atWord R24_503 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_503_22 : Correct (atWord R24_503 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_503_23 : Correct (atWord R24_503 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_503_24 : Correct (atWord R24_503 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_503 : wt ((2^15402350345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 15402350345 (R24_503.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_503_0 (.step W24_503_1 (.step W24_503_2 (.step W24_503_3 (.step W24_503_4 (.step W24_503_5 (.step W24_503_6 (.step W24_503_7 (.step W24_503_8 (.step W24_503_9 (.step W24_503_10 (.step W24_503_11 (.step W24_503_12 (.step W24_503_13 (.step W24_503_14 (.step W24_503_15 (.step W24_503_16 (.step W24_503_17 (.step W24_503_18 (.step W24_503_19 (.step W24_503_20 (.step W24_503_21 (.step W24_503_22 (.step W24_503_23 (.step W24_503_24 (.nil _))))))))))))))))))))))))))
private def R24_657 : RowInfo := ⟨147926426347074375,20117522345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,165063106079971612,17,89660378425881217,[95656719311010592,122292225819638092,8536984864671217,47828095985402467]⟩,⟨10609137000,34840211035486034,26,88396627927972333,[107327393312251708,112538985925456708,13221265186743583,139566353089025458]⟩,⟨10609137000,137392400865557900,9,111635110006139673,[61031868283135923,111127909564280298,115459025208121548,58761829156780923]⟩,⟨424365480,66196006980933041,3,94251748745522975,[65815225564144850]⟩,⟨1178793000,432930668671002,12,108297175559688827,[90378740440385702,99957874436197577,75664948648029452,25543705326161327]⟩,⟨3536379000,204534717689984904,12,83581678805376468,[27183574366615218,55887727693977093,52559074608417093,60661160466698343]⟩,⟨757795500,34841414706699850,1,32392690086045253,[104394829446354327]⟩,⟨212182740,115839295134651860,1,136913447305506775,[]⟩,⟨5304568500,150533650504931823,31,80896441776380832,[128710695304727082,134241845546473332,115224221339332707,45374288275226457]⟩,⟨5304568500,182235393752263564,0,146537069924970848,[66697058704317098,145461843170239598,42466054902621473,87894179663706473]⟩,⟨1768189500,168374446896394050,30,143762500242626693,[52522055384385443,85972232512521068,114384794873739818,71519331640468568]⟩,⟨70727580,144578316452798641,0,45315143283122700,[]⟩,⟨5304568500,282217983105544403,12,70406597284056727,[56477269230034852,93904475052077977,147768057045267352,145265144085089227]⟩,⟨757795500,289567110089550255,2,53933789783928943,[26313731872084076]⟩,⟨5304568500,29494992707420751,22,2699694934634028,[13379143485964653,24036656585267778,27461625127634028,68815875453456528]⟩,⟨212182740,78144123462033701,1,125365852663389875,[]⟩,⟨3536379000,184697996016804913,10,41425944844067642,[98520883355200142,45631827040332017,86867270416210142,48387766934312642]⟩,⟨1178793000,136405485560196484,0,122099465634109533,[126343663074642033,52626495656413908,23219800510495158,141896938332162033]⟩,⟨392931000,19442279066337450,1,29033376941543723,[67404314495538098]⟩,⟨5239080,119340747787700249,0,27838671886585800,[]⟩,⟨249480,19885448118690000,0,83213649396879749,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_657_0 : Correct (atWord R24_657 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_657_1 : Correct (atWord R24_657 1) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_657_2 : Correct (atWord R24_657 2) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_657_3 : Correct (atWord R24_657 3) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_657_4 : Correct (atWord R24_657 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W24_657_5 : Correct (atWord R24_657 5) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_657_6 : Correct (atWord R24_657 6) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_657_7 : Correct (atWord R24_657 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_657_8 : Correct (atWord R24_657 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_657_9 : Correct (atWord R24_657 9) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_657_10 : Correct (atWord R24_657 10) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_657_11 : Correct (atWord R24_657 11) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_657_12 : Correct (atWord R24_657 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_657_13 : Correct (atWord R24_657 13) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_657_14 : Correct (atWord R24_657 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W24_657_15 : Correct (atWord R24_657 15) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_657_16 : Correct (atWord R24_657 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_657_17 : Correct (atWord R24_657 17) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_657_18 : Correct (atWord R24_657 18) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_657_19 : Correct (atWord R24_657 19) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_657_20 : Correct (atWord R24_657 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_657_21 : Correct (atWord R24_657 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_657_22 : Correct (atWord R24_657 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_657_23 : Correct (atWord R24_657 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_657_24 : Correct (atWord R24_657 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_657 : wt ((2^20117522345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 20117522345 (R24_657.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_657_0 (.step W24_657_1 (.step W24_657_2 (.step W24_657_3 (.step W24_657_4 (.step W24_657_5 (.step W24_657_6 (.step W24_657_7 (.step W24_657_8 (.step W24_657_9 (.step W24_657_10 (.step W24_657_11 (.step W24_657_12 (.step W24_657_13 (.step W24_657_14 (.step W24_657_15 (.step W24_657_16 (.step W24_657_17 (.step W24_657_18 (.step W24_657_19 (.step W24_657_20 (.step W24_657_21 (.step W24_657_22 (.step W24_657_23 (.step W24_657_24 (.nil _))))))))))))))))))))))))))
private def R24_667 : RowInfo := ⟨147926426347074375,20423702345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,59132230220412862,4,4537021724998717,[109457246067902467,59526279311998717,103497973281966217]⟩,⟨10609137000,148863931099489784,3,68229482909326708,[82259994004676083,79814939291427958,70233125218745458]⟩,⟨10609137000,215165376133045400,3,144090013885662798,[140039187907494048,40983739269331548,6419086494790923]⟩,⟨424365480,25713224389431791,1,67578773695551725,[]⟩,⟨1178793000,288656978390281002,11,136640691844522577,[69107182049803202,56635171745430077,71850546161760077]⟩,⟨3536379000,4236823629971154,7,137790741876664593,[84149030475426468,15460629810304593,100336553925484593]⟩,⟨757795500,241134695642942351,6,90518244274622128,[142065534292503702,105704302136071827]⟩,⟨212182740,158363850346540611,0,61701968598141775,[]⟩,⟨5304568500,60305862253080573,3,48645715158896457,[130149216923636457,95865801067826457,70110327213407082]⟩,⟨5304568500,154170301006573565,10,48893934747257723,[123411933627898973,73545043009408973,28433508529776473]⟩,⟨1768189500,250342336820314050,2,36820018857512318,[8976613862302943,21294444369427943,7442313488625443]⟩,⟨70727580,70239231501417390,0,123914108383403325,[]⟩,⟨5304568500,228463678481524402,14,114276866268473602,[74314937304511102,61820802558079852,120890904733257352]⟩,⟨757795500,281529950592934005,0,43483626281400193,[127761988751428451,104483533250743451]⟩,⟨5304568500,41949805691784501,13,2495517672595278,[80859728589771528,132556871358863403,33689031619815903]⟩,⟨212182740,139675725612802450,1,40363146162803000,[]⟩,⟨3536379000,168827854285611163,7,39922457732691392,[57509096039325767,118550951942080142,78932199550613267]⟩,⟨1178793000,205231784436531485,1,111491528792732658,[75308628349592658,49368940248432033,57632949948662658]⟩,⟨392931000,265178894714611200,0,55427928452371223,[]⟩,⟨5239080,102969443686047748,1,32516187344200800,[]⟩,⟨249480,45611783135572501,1,12466228100452874,[]⟩,⟨3960,98617617564716249,0,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_667_0 : Correct (atWord R24_667 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W24_667_1 : Correct (atWord R24_667 1) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_667_2 : Correct (atWord R24_667 2) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_667_3 : Correct (atWord R24_667 3) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_667_4 : Correct (atWord R24_667 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W24_667_5 : Correct (atWord R24_667 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_667_6 : Correct (atWord R24_667 6) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_667_7 : Correct (atWord R24_667 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_667_8 : Correct (atWord R24_667 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W24_667_9 : Correct (atWord R24_667 9) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_667_10 : Correct (atWord R24_667 10) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_667_11 : Correct (atWord R24_667 11) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_667_12 : Correct (atWord R24_667 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W24_667_13 : Correct (atWord R24_667 13) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_667_14 : Correct (atWord R24_667 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_667_15 : Correct (atWord R24_667 15) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_667_16 : Correct (atWord R24_667 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W24_667_17 : Correct (atWord R24_667 17) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_667_18 : Correct (atWord R24_667 18) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_667_19 : Correct (atWord R24_667 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_667_20 : Correct (atWord R24_667 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_667_21 : Correct (atWord R24_667 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_667_22 : Correct (atWord R24_667 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_667_23 : Correct (atWord R24_667 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_667_24 : Correct (atWord R24_667 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_667 : wt ((2^20423702345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 20423702345 (R24_667.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_667_0 (.step W24_667_1 (.step W24_667_2 (.step W24_667_3 (.step W24_667_4 (.step W24_667_5 (.step W24_667_6 (.step W24_667_7 (.step W24_667_8 (.step W24_667_9 (.step W24_667_10 (.step W24_667_11 (.step W24_667_12 (.step W24_667_13 (.step W24_667_14 (.step W24_667_15 (.step W24_667_16 (.step W24_667_17 (.step W24_667_18 (.step W24_667_19 (.step W24_667_20 (.step W24_667_21 (.step W24_667_22 (.step W24_667_23 (.step W24_667_24 (.nil _))))))))))))))))))))))))))
private def R24_688 : RowInfo := ⟨147926426347074375,21066680345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,221286099417732863,1,92045540077879342,[]⟩,⟨10609137000,206943081364876034,1,58679555516696083,[]⟩,⟨10609137000,5456766449972901,0,84256795323670923,[]⟩,⟨424365480,155514278338248041,1,93889798144636100,[]⟩,⟨1178793000,230188035170093503,0,68816717709105077,[]⟩,⟨3536379000,248637006290354904,1,131359158122443968,[]⟩,⟨757795500,291028193857502350,0,83307074610799003,[]⟩,⟨212182740,122892691459626861,0,121145394205332400,[]⟩,⟨5304568500,278589916941780573,1,35587651173054582,[]⟩,⟨5304568500,267600050853737314,1,79882474653957098,[]⟩,⟨1768189500,8280911888737801,1,63715732738798568,[]⟩,⟨70727580,62053579450591141,1,126252866112210825,[]⟩,⟨5304568500,259647114865624402,0,91279081935199852,[]⟩,⟨757795500,98717054791147755,0,145024691007125818,[]⟩,⟨5304568500,46237528194598250,1,113976302745752778,[]⟩,⟨212182740,108102496273901200,1,133913455315103000,[]⟩,⟨3536379000,90479470370559912,0,20043017037827642,[]⟩,⟨1178793000,84785761402945235,0,19110598504836408,[]⟩,⟨392931000,5576786816978701,1,2805879554202473,[]⟩,⟨5239080,150913977126601498,1,82214789081360175,[]⟩,⟨249480,212832960745308750,0,70350481888438499,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_688_0 : Correct (atWord R24_688 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_1 : Correct (atWord R24_688 1) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_2 : Correct (atWord R24_688 2) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_3 : Correct (atWord R24_688 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_4 : Correct (atWord R24_688 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_5 : Correct (atWord R24_688 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_6 : Correct (atWord R24_688 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_7 : Correct (atWord R24_688 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_8 : Correct (atWord R24_688 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_9 : Correct (atWord R24_688 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_10 : Correct (atWord R24_688 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_11 : Correct (atWord R24_688 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_12 : Correct (atWord R24_688 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_13 : Correct (atWord R24_688 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_14 : Correct (atWord R24_688 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_15 : Correct (atWord R24_688 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_16 : Correct (atWord R24_688 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_17 : Correct (atWord R24_688 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_18 : Correct (atWord R24_688 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_19 : Correct (atWord R24_688 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_20 : Correct (atWord R24_688 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_21 : Correct (atWord R24_688 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_22 : Correct (atWord R24_688 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_23 : Correct (atWord R24_688 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_688_24 : Correct (atWord R24_688 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_688 : wt ((2^21066680345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 21066680345 (R24_688.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_688_0 (.step W24_688_1 (.step W24_688_2 (.step W24_688_3 (.step W24_688_4 (.step W24_688_5 (.step W24_688_6 (.step W24_688_7 (.step W24_688_8 (.step W24_688_9 (.step W24_688_10 (.step W24_688_11 (.step W24_688_12 (.step W24_688_13 (.step W24_688_14 (.step W24_688_15 (.step W24_688_16 (.step W24_688_17 (.step W24_688_18 (.step W24_688_19 (.step W24_688_20 (.step W24_688_21 (.step W24_688_22 (.step W24_688_23 (.step W24_688_24 (.nil _))))))))))))))))))))))))))

set_option maxRecDepth 8192 in
theorem finite_K22 (r : ℕ) (hr : r ∈ ([93350345, 368912345, 583238345, 981272345, 1042508345, 1471160345, 1501778345, 1654868345, 1807958345, 2267228345, 2328464345, 2971442345, 3308240345, 3430712345, 3614420345, 3798128345, 3981836345, 4839140345, 4869758345, 4992230345, 5267792345, 5482118345, 5543354345, 6094478345, 6155714345, 6737456345, 6768074345, 6951782345, 7013018345, 7043636345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c22_3
  · exact c22_12
  · exact c22_19
  · exact c22_32
  · exact c22_34
  · exact c22_48
  · exact c22_49
  · exact c22_54
  · exact c22_59
  · exact c22_74
  · exact c22_76
  · exact c22_97
  · exact c22_108
  · exact c22_112
  · exact c22_118
  · exact c22_124
  · exact c22_130
  · exact c22_158
  · exact c22_159
  · exact c22_163
  · exact c22_172
  · exact c22_179
  · exact c22_181
  · exact c22_199
  · exact c22_201
  · exact c22_220
  · exact c22_221
  · exact c22_227
  · exact c22_229
  · exact c22_230

set_option maxRecDepth 8192 in
theorem finite_K23 (r : ℕ) (hr : r ∈ ([215822345, 828182345, 1379306345, 2818352345, 3736892345, 4257398345, 4441106345, 5390264345, 5512736345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c23_7
  · exact c23_27
  · exact c23_45
  · exact c23_92
  · exact c23_122
  · exact c23_139
  · exact c23_145
  · exact c23_176
  · exact c23_180

set_option maxRecDepth 8192 in
theorem finite_K24 (r : ℕ) (hr : r ∈ ([1164980345, 2757116345, 3706274345, 4226780345, 6186332345, 9309368345, 9982964345, 12187460345, 13442798345, 15310496345, 15402350345, 20117522345, 20423702345, 21066680345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c24_38
  · exact c24_90
  · exact c24_121
  · exact c24_138
  · exact c24_202
  · exact c24_304
  · exact c24_326
  · exact c24_398
  · exact c24_439
  · exact c24_500
  · exact c24_503
  · exact c24_657
  · exact c24_667
  · exact c24_688

end PascalCertK

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
  exact ⟨PascalCertK.finite_K22, PascalCertK.finite_K23, PascalCertK.finite_K24⟩
