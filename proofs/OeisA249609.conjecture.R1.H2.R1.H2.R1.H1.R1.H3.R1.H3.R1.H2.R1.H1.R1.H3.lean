import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1

namespace PascalCertJ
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
private def R22_4 : RowInfo := ⟨2143861251406875,123968345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2890675313375453,1,2142579288362467,[]⟩,⟨3536379000,3583439988215363,0,1238775762170893,[]⟩,⟨130977000,314170897156818,0,1995455428243550,[]⟩,⟨1178793000,355279193688166,1,1507148769692787,[]⟩,⟨196465500,2731423148497405,1,129869116672436,[]⟩,⟨196465500,2507454056603826,0,287210425902786,[]⟩,⟨1768189500,2371218129275687,0,2007200331851251,[]⟩,⟨1768189500,2853692234894513,1,1880780797451524,[]⟩,⟨589396500,231302995594086,0,629895167970275,[]⟩,⟨589396500,4198865112199600,0,1039110279056499,[]⟩,⟨196465500,2176250499033625,1,1429507632539492,[]⟩,⟨196465500,2978256262986858,1,1154386013463891,[]⟩,⟨353637900,461269523746859,0,1132570792583989,[]⟩,⟨1768189500,1754289907888954,0,2081643970642147,[]⟩,⟨589396500,2033916534616122,1,557202581609828,[]⟩,⟨196465500,4063280543348704,1,556819504545798,[]⟩,⟨130977000,3816112505301451,0,1485937954865078,[]⟩,⟨1746360,2392329837586499,1,1991377027396800,[]⟩,⟨83160,2333377208531251,1,1872673153477874,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_4_0 : Correct (atWord R22_4 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_4_1 : Correct (atWord R22_4 1) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_4_2 : Correct (atWord R22_4 2) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_4_3 : Correct (atWord R22_4 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_4_4 : Correct (atWord R22_4 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_4_5 : Correct (atWord R22_4 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_4_6 : Correct (atWord R22_4 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_4_7 : Correct (atWord R22_4 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_4_8 : Correct (atWord R22_4 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_4_9 : Correct (atWord R22_4 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_4_10 : Correct (atWord R22_4 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_4_11 : Correct (atWord R22_4 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_4_12 : Correct (atWord R22_4 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_4_13 : Correct (atWord R22_4 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_4_14 : Correct (atWord R22_4 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_4_15 : Correct (atWord R22_4 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_4_16 : Correct (atWord R22_4 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_4_17 : Correct (atWord R22_4 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_4_18 : Correct (atWord R22_4 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_4_19 : Correct (atWord R22_4 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_4_20 : Correct (atWord R22_4 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_4_21 : Correct (atWord R22_4 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_4_22 : Correct (atWord R22_4 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_4 : wt ((2^123968345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 123968345 (R22_4.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_4_0 (.step W22_4_1 (.step W22_4_2 (.step W22_4_3 (.step W22_4_4 (.step W22_4_5 (.step W22_4_6 (.step W22_4_7 (.step W22_4_8 (.step W22_4_9 (.step W22_4_10 (.step W22_4_11 (.step W22_4_12 (.step W22_4_13 (.step W22_4_14 (.step W22_4_15 (.step W22_4_16 (.step W22_4_17 (.step W22_4_18 (.step W22_4_19 (.step W22_4_20 (.step W22_4_21 (.step W22_4_22 (.nil _))))))))))))))))))))))))
private def R22_8 : RowInfo := ⟨2143861251406875,246440345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2538005497126702,0,1966244380238092,[]⟩,⟨3536379000,2451184262364113,0,672647899245268,[]⟩,⟨130977000,277047758604319,0,1976893858967300,[]⟩,⟨1178793000,4011908341109416,1,1191602091996537,[]⟩,⟨196465500,355542281137404,1,1085789934399311,[]⟩,⟨196465500,3602586643902577,0,834776719552161,[]⟩,⟨1768189500,310883939611936,1,977033237019376,[]⟩,⟨1768189500,1591505524109513,1,1249687442059024,[]⟩,⟨589396500,3999301558672836,1,370033198102775,[]⟩,⟨589396500,2825308985757101,0,352332215835249,[]⟩,⟨196465500,2881590131531125,0,1782177448788242,[]⟩,⟨196465500,1103537766085608,0,217026765013266,[]⟩,⟨353637900,2484480574858108,1,315066732739,[]⟩,⟨1768189500,1420181660916455,0,1914589847155897,[]⟩,⟨589396500,4149935432108623,1,1615212030356078,[]⟩,⟨196465500,1390414567568705,1,1364247768062673,[]⟩,⟨130977000,2758103056555201,1,956933230491953,[]⟩,⟨1746360,443365063580248,1,1016894640393675,[]⟩,⟨83160,1163998344127501,0,1287983721275999,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_8_0 : Correct (atWord R22_8 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_8_1 : Correct (atWord R22_8 1) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_8_2 : Correct (atWord R22_8 2) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_8_3 : Correct (atWord R22_8 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_8_4 : Correct (atWord R22_8 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_8_5 : Correct (atWord R22_8 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_8_6 : Correct (atWord R22_8 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_8_7 : Correct (atWord R22_8 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_8_8 : Correct (atWord R22_8 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_8_9 : Correct (atWord R22_8 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_8_10 : Correct (atWord R22_8 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_8_11 : Correct (atWord R22_8 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_8_12 : Correct (atWord R22_8 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_8_13 : Correct (atWord R22_8 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_8_14 : Correct (atWord R22_8 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_8_15 : Correct (atWord R22_8 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_8_16 : Correct (atWord R22_8 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_8_17 : Correct (atWord R22_8 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_8_18 : Correct (atWord R22_8 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_8_19 : Correct (atWord R22_8 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_8_20 : Correct (atWord R22_8 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_8_21 : Correct (atWord R22_8 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_8_22 : Correct (atWord R22_8 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_8 : wt ((2^246440345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 246440345 (R22_8.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_8_0 (.step W22_8_1 (.step W22_8_2 (.step W22_8_3 (.step W22_8_4 (.step W22_8_5 (.step W22_8_6 (.step W22_8_7 (.step W22_8_8 (.step W22_8_9 (.step W22_8_10 (.step W22_8_11 (.step W22_8_12 (.step W22_8_13 (.step W22_8_14 (.step W22_8_15 (.step W22_8_16 (.step W22_8_17 (.step W22_8_18 (.step W22_8_19 (.step W22_8_20 (.step W22_8_21 (.step W22_8_22 (.nil _))))))))))))))))))))))))
private def R22_10 : RowInfo := ⟨2143861251406875,307676345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,217809337595453,2,806146300472467,[1060286469556875]⟩,⟨3536379000,4028917650845362,0,1461514593485893,[1558878529785851]⟩,⟨130977000,258486189328069,1,1967613074329175,[]⟩,⟨1178793000,3696361663413167,3,1033828753148412,[761690527692159]⟩,⟨196465500,3455324350271155,1,491819717559311,[]⟩,⟨196465500,2006291686145076,1,36629240673411,[]⟩,⟨1768189500,1424578096186936,3,1533880315306876,[1288373800303788]⟩,⟨1768189500,960412168717012,2,934140764362774,[565848990572843]⟩,⟨589396500,3739439588805336,3,240102213169025,[918388536297881]⟩,⟨589396500,2138530922535851,0,8943184224624,[580444215114543]⟩,⟨196465500,3234259947779875,1,1958512356912617,[]⟩,⟨196465500,2310039769041859,0,820277766491391,[]⟩,⟨353637900,1352224849006859,3,1578048455213989,[270171288646554]⟩,⟨1768189500,1253127537430205,3,1831062785412772,[1306652174226554]⟩,⟨589396500,920222378041123,2,355503322328,[1116467720140727]⟩,⟨196465500,53981579678705,0,696031274117673,[]⟩,⟨130977000,85237080775200,1,1764361494008828,[]⟩,⟨1746360,1612743927983999,0,1601584072595550,[]⟩,⟨83160,2723170163332501,1,2067569630878499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_10_0 : Correct (atWord R22_10 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_10_1 : Correct (atWord R22_10 1) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_10_2 : Correct (atWord R22_10 2) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_10_3 : Correct (atWord R22_10 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_10_4 : Correct (atWord R22_10 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_10_5 : Correct (atWord R22_10 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_10_6 : Correct (atWord R22_10 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_10_7 : Correct (atWord R22_10 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_10_8 : Correct (atWord R22_10 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_10_9 : Correct (atWord R22_10 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_10_10 : Correct (atWord R22_10 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_10_11 : Correct (atWord R22_10 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_10_12 : Correct (atWord R22_10 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_10_13 : Correct (atWord R22_10 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_10_14 : Correct (atWord R22_10 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_10_15 : Correct (atWord R22_10 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_10_16 : Correct (atWord R22_10 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_10_17 : Correct (atWord R22_10 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_10_18 : Correct (atWord R22_10 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_10_19 : Correct (atWord R22_10 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_10_20 : Correct (atWord R22_10 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_10_21 : Correct (atWord R22_10 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_10_22 : Correct (atWord R22_10 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_10 : wt ((2^307676345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 307676345 (R22_10.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_10_0 (.step W22_10_1 (.step W22_10_2 (.step W22_10_3 (.step W22_10_4 (.step W22_10_5 (.step W22_10_6 (.step W22_10_7 (.step W22_10_8 (.step W22_10_9 (.step W22_10_10 (.step W22_10_11 (.step W22_10_12 (.step W22_10_13 (.step W22_10_14 (.step W22_10_15 (.step W22_10_16 (.step W22_10_17 (.step W22_10_18 (.step W22_10_19 (.step W22_10_20 (.step W22_10_21 (.step W22_10_22 (.nil _))))))))))))))))))))))))
private def R22_13 : RowInfo := ⟨2143861251406875,399530345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3169098852519202,0,137929806527467,[1060286469556875]⟩,⟨3536379000,4251656482160362,2,1572884009143393,[1196927928898976]⟩,⟨130977000,2374505086820569,0,881761271668550,[]⟩,⟨1178793000,1079180395461916,0,1869099370579662,[1513434083380284]⟩,⟨196465500,1673413699751154,1,1744725643706186,[]⟩,⟨196465500,3899571752322576,0,983269273762161,[]⟩,⟨1768189500,3095119331049437,0,225289681331251,[1622482047276288]⟩,⟨1768189500,13772135628263,1,460820747818399,[482321928829718]⟩,⟨589396500,3349646634004087,1,45205735768400,[751334412811631]⟩,⟨589396500,3252225079110850,2,565790262512124,[385547737713918]⟩,⟨196465500,1619403420746125,0,1151084093395742,[]⟩,⟨196465500,1975931522069358,0,653223643005141,[]⟩,⟨353637900,1797702511636859,1,1800787286528989,[1967972471887114]⟩,⟨1768189500,3146407603607705,1,633841567094647,[2141922791657804]⟩,⟨589396500,363375299753623,0,1865793215585453,[1450575967113227]⟩,⟨196465500,2337054600657455,0,1837567784607048,[]⟩,⟨130977000,363660619918950,0,1903573263580703,[]⟩,⟨1746360,1222950973182748,1,1406687595194925,[]⟩,⟨83160,774205389326251,1,1093087243875374,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_13_0 : Correct (atWord R22_13 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_13_1 : Correct (atWord R22_13 1) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_13_2 : Correct (atWord R22_13 2) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_13_3 : Correct (atWord R22_13 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_13_4 : Correct (atWord R22_13 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_13_5 : Correct (atWord R22_13 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_13_6 : Correct (atWord R22_13 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_13_7 : Correct (atWord R22_13 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_13_8 : Correct (atWord R22_13 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_13_9 : Correct (atWord R22_13 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_13_10 : Correct (atWord R22_13 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_13_11 : Correct (atWord R22_13 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_13_12 : Correct (atWord R22_13 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_13_13 : Correct (atWord R22_13 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_13_14 : Correct (atWord R22_13 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_13_15 : Correct (atWord R22_13 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_13_16 : Correct (atWord R22_13 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_13_17 : Correct (atWord R22_13 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_13_18 : Correct (atWord R22_13 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_13_19 : Correct (atWord R22_13 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_13_20 : Correct (atWord R22_13 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_13_21 : Correct (atWord R22_13 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_13_22 : Correct (atWord R22_13 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_13 : wt ((2^399530345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 399530345 (R22_13.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_13_0 (.step W22_13_1 (.step W22_13_2 (.step W22_13_3 (.step W22_13_4 (.step W22_13_5 (.step W22_13_6 (.step W22_13_7 (.step W22_13_8 (.step W22_13_9 (.step W22_13_10 (.step W22_13_11 (.step W22_13_12 (.step W22_13_13 (.step W22_13_14 (.step W22_13_15 (.step W22_13_16 (.step W22_13_17 (.step W22_13_18 (.step W22_13_19 (.step W22_13_20 (.step W22_13_21 (.step W22_13_22 (.nil _))))))))))))))))))))))))
private def R22_20 : RowInfo := ⟨2143861251406875,613856345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1479996048380452,0,1437239655864967,[1060286469556875,306139762025625]⟩,⟨3536379000,3342139587624112,1,1118125561875268,[352376526829601,842339762280851]⟩,⟨130977000,165678342946818,1,1921209151138550,[]⟩,⟨1178793000,2118628274931917,1,244962058907787,[409020711443409,2112984744285909]⟩,⟨196465500,1803344684684905,1,1809691136173061,[]⟩,⟨196465500,2600261902985077,1,333614349093411,[]⟩,⟨1768189500,2705326376248187,5,30393203930626,[972827122607538,2084793869721288]⟩,⟨1768189500,2092667894568263,4,1500268627288399,[287425451429093,675389300091593]⟩,⟨589396500,2440129739467837,1,1734308539907150,[1558265169457775,1165795236960275]⟩,⟨589396500,2992363109243351,0,435859277578374,[2139449097474624,929694193170249]⟩,⟨196465500,709886526209875,0,696325646127617,[]⟩,⟨196465500,4054827281009359,1,1692671522475141,[]⟩,⟨353637900,4266391225378109,0,891270391992739,[]⟩,⟨1768189500,417856919998954,6,1413427476697147,[1232405897121554,1293449724347804]⟩,⟨589396500,1922547118958622,1,501517873781078,[1521018221904203,1375266161810453]⟩,⟨196465500,1947261645856205,1,1642671307206423,[]⟩,⟨130977000,3871797213130200,1,1513780308779453,[]⟩,⟨1746360,3171915747188999,0,237308730791175,[]⟩,⟨83160,1943584253730000,1,1677776676077249,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_20_0 : Correct (atWord R22_20 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_20_1 : Correct (atWord R22_20 1) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_20_2 : Correct (atWord R22_20 2) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_20_3 : Correct (atWord R22_20 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_20_4 : Correct (atWord R22_20 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_20_5 : Correct (atWord R22_20 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_20_6 : Correct (atWord R22_20 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_20_7 : Correct (atWord R22_20 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_20_8 : Correct (atWord R22_20 8) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_20_9 : Correct (atWord R22_20 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_20_10 : Correct (atWord R22_20 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_20_11 : Correct (atWord R22_20 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_20_12 : Correct (atWord R22_20 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_20_13 : Correct (atWord R22_20 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_20_14 : Correct (atWord R22_20 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_20_15 : Correct (atWord R22_20 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_20_16 : Correct (atWord R22_20 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_20_17 : Correct (atWord R22_20 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_20_18 : Correct (atWord R22_20 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_20_19 : Correct (atWord R22_20 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_20_20 : Correct (atWord R22_20 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_20_21 : Correct (atWord R22_20 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_20_22 : Correct (atWord R22_20 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_20 : wt ((2^613856345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 613856345 (R22_20.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_20_0 (.step W22_20_1 (.step W22_20_2 (.step W22_20_3 (.step W22_20_4 (.step W22_20_5 (.step W22_20_6 (.step W22_20_7 (.step W22_20_8 (.step W22_20_9 (.step W22_20_10 (.step W22_20_11 (.step W22_20_12 (.step W22_20_13 (.step W22_20_14 (.step W22_20_15 (.step W22_20_16 (.step W22_20_17 (.step W22_20_18 (.step W22_20_19 (.step W22_20_20 (.step W22_20_21 (.step W22_20_22 (.nil _))))))))))))))))))))))))
private def R22_29 : RowInfo := ⟨2143861251406875,889418345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1758419587524203,12,1576451425436842,[1060286469556875,306139762025625,574816136895000]⟩,⟨3536379000,4010356081569112,5,1452233808847768,[1410385975575851,1594083317968976,1590058435390226]⟩,⟨130977000,2226012532610569,0,807514994563550,[]⟩,⟨1178793000,2842529476705667,7,606912659794662,[520390127100909,386758801594659,1765920765417159]⟩,⟨196465500,745335235938655,0,1280686411799936,[]⟩,⟨196465500,3992379598703827,0,1029673196952786,[]⟩,⟨1768189500,3429227578021936,2,392343804817501,[1975151863525038,1555789145348163,1049351816010663]⟩,⟨1768189500,3540470298115762,9,80308577655274,[36844266199718,1343605794036593,1626891100832843]⟩,⟨589396500,1270750875064087,2,1149619107705275,[973575737255900]⟩,⟨589396500,2045723076154600,1,2106400512440874,[1972394973988374]⟩,⟨196465500,153039447922375,1,417902106983867,[]⟩,⟨196465500,3052502540091859,1,1191509152016391,[]⟩,⟨353637900,1315101710454358,1,1559486885937739,[]⟩,⟨1768189500,1809974615717705,6,2109486324556522,[1594356498008429,1042868539118429,1724076472259054]⟩,⟨589396500,252005884096122,2,1810108507756703,[1604545283647328]⟩,⟨196465500,221035703164955,0,779558335860798,[]⟩,⟨130977000,419345327747701,1,1931415617495078,[]⟩,⟨1746360,2002536882785249,1,1796480549996175,[]⟩,⟨83160,384412434525001,0,898190766474749,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_29_0 : Correct (atWord R22_29 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_29_1 : Correct (atWord R22_29 1) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_29_2 : Correct (atWord R22_29 2) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_29_3 : Correct (atWord R22_29 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_29_4 : Correct (atWord R22_29 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_29_5 : Correct (atWord R22_29 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_29_6 : Correct (atWord R22_29 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_29_7 : Correct (atWord R22_29 7) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_29_8 : Correct (atWord R22_29 8) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_29_9 : Correct (atWord R22_29 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_29_10 : Correct (atWord R22_29 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_29_11 : Correct (atWord R22_29 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_29_12 : Correct (atWord R22_29 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_29_13 : Correct (atWord R22_29 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_29_14 : Correct (atWord R22_29 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_29_15 : Correct (atWord R22_29 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_29_16 : Correct (atWord R22_29 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_29_17 : Correct (atWord R22_29 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_29_18 : Correct (atWord R22_29 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_29_19 : Correct (atWord R22_29 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_29_20 : Correct (atWord R22_29 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_29_21 : Correct (atWord R22_29 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_29_22 : Correct (atWord R22_29 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_29 : wt ((2^889418345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 889418345 (R22_29.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_29_0 (.step W22_29_1 (.step W22_29_2 (.step W22_29_3 (.step W22_29_4 (.step W22_29_5 (.step W22_29_6 (.step W22_29_7 (.step W22_29_8 (.step W22_29_9 (.step W22_29_10 (.step W22_29_11 (.step W22_29_12 (.step W22_29_13 (.step W22_29_14 (.step W22_29_15 (.step W22_29_16 (.step W22_29_17 (.step W22_29_18 (.step W22_29_19 (.step W22_29_20 (.step W22_29_21 (.step W22_29_22 (.nil _))))))))))))))))))))))))
private def R22_53 : RowInfo := ⟨2143861251406875,1624250345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3930123192845452,92,518441976690592,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625]⟩,⟨3536379000,1504544229275363,114,199327882700893,[658642419887726,1454871548397101,532048986643976,662511734712101,368869942958351,1893107349683351]⟩,⟨130977000,2003273701295568,1,696145578906050,[]⟩,⟨1178793000,3343691847164416,0,857493845024037,[1649818022937162,1419350243430912]⟩,⟨196465500,3640940043033654,1,584627563940561,[]⟩,⟨196465500,1987730116868827,0,27348456035286,[]⟩,⟨1768189500,3930389948480687,85,642924990046876,[360295336491288,859730297488788,47027075093163,1905324624793788,1796991240857538,792644797943163]⟩,⟨1768189500,255072536219513,6,581470948114024,[1512489023661593,981655193149718,1877472286062218,959405297466593,1007001057443468,2087126682263468]⟩,⟨589396500,2440129739467836,3,1734308539907150,[2097048185339756]⟩,⟨589396500,2379831323127100,2,129593384520249,[2074650541852668]⟩,⟨196465500,97354740093625,0,390059753069492,[]⟩,⟨196465500,379636564311858,1,1998937415533266,[]⟩,⟨353637900,591200508680608,1,1197536285050864,[]⟩,⟨1768189500,4093047636696455,67,1107161583639022,[1844937683237804,374652045173429,1362125871372179,1544324093085929,1915816038917804,1497780949680929]⟩,⟨589396500,84951760609872,2,1726581446013578,[1617630090599477]⟩,⟨196465500,1334729859739955,1,1336405414148298,[]⟩,⟨130977000,2646733640897701,1,901248522663203,[]⟩,⟨1746360,3171915747188999,1,237308730791175,[]⟩,⟨83160,1943584253730000,1,1677776676077249,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_53_0 : Correct (atWord R22_53 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_53_1 : Correct (atWord R22_53 1) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_53_2 : Correct (atWord R22_53 2) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_53_3 : Correct (atWord R22_53 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_53_4 : Correct (atWord R22_53 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_53_5 : Correct (atWord R22_53 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_53_6 : Correct (atWord R22_53 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_53_7 : Correct (atWord R22_53 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_53_8 : Correct (atWord R22_53 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_53_9 : Correct (atWord R22_53 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_53_10 : Correct (atWord R22_53 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_53_11 : Correct (atWord R22_53 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_53_12 : Correct (atWord R22_53 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_53_13 : Correct (atWord R22_53 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_53_14 : Correct (atWord R22_53 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_53_15 : Correct (atWord R22_53 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_53_16 : Correct (atWord R22_53 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_53_17 : Correct (atWord R22_53 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_53_18 : Correct (atWord R22_53 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_53_19 : Correct (atWord R22_53 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_53_20 : Correct (atWord R22_53 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_53_21 : Correct (atWord R22_53 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_53_22 : Correct (atWord R22_53 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_53 : wt ((2^1624250345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 1624250345 (R22_53.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_53_0 (.step W22_53_1 (.step W22_53_2 (.step W22_53_3 (.step W22_53_4 (.step W22_53_5 (.step W22_53_6 (.step W22_53_7 (.step W22_53_8 (.step W22_53_9 (.step W22_53_10 (.step W22_53_11 (.step W22_53_12 (.step W22_53_13 (.step W22_53_14 (.step W22_53_15 (.step W22_53_16 (.step W22_53_17 (.step W22_53_18 (.step W22_53_19 (.step W22_53_20 (.step W22_53_21 (.step W22_53_22 (.nil _))))))))))))))))))))))))
private def R22_69 : RowInfo := ⟨2143861251406875,2114138345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2519443927850453,476,1956963595599967,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250]⟩,⟨3536379000,1263243828684113,355,78677682405268,[872100466564601,1362063702015851,1970570605553351,875969781388976,276062096577101,1187767717185851,446874512286476,808818686567726]⟩,⟨130977000,1854781147085569,1,621899301801050,[]⟩,⟨1178793000,819318425594416,1,1739168385645912,[]⟩,⟨196465500,2712861579221154,0,120588332034311,[]⟩,⟨196465500,2080537963250077,1,73752379225911,[]⟩,⟨1768189500,4264498195453187,37,809979113533126,[293145947542501,1127167201845001,1530983234870626,319404699436876,1793612864227501]⟩,⟨1768189500,3781770698707013,0,200958777950899,[850340974222774,2045420596779649,1390413607639024,1123041855800899,739094425629649]⟩,⟨589396500,361233980527836,0,694860660437150,[]⟩,⟨589396500,1173329320170851,1,1670203634448999,[]⟩,⟨196465500,2918713270083625,0,1800739018064492,[]⟩,⟨196465500,1456207582334358,1,393361673137641,[]⟩,⟨353637900,108599707498108,1,956235884459614,[]⟩,⟨1768189500,2756614648806454,34,438945089694022,[1818335935906522,1739660813446522,1086474920767147,800613479530897,504130956635272]⟩,⟨589396500,4261304847766122,1,1670896738184828,[]⟩,⟨196465500,3506433465061204,0,278395965402048,[]⟩,⟨130977000,2702418348726451,0,929090876577578,[]⟩,⟨1746360,3951501656791498,1,627101685592425,[]⟩,⟨83160,1553791298928751,1,1482880198676624,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_69_0 : Correct (atWord R22_69 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W22_69_1 : Correct (atWord R22_69 1) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))










private theorem W22_69_2 : Correct (atWord R22_69 2) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_69_3 : Correct (atWord R22_69 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_4 : Correct (atWord R22_69 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_5 : Correct (atWord R22_69 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_6 : Correct (atWord R22_69 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_69_7 : Correct (atWord R22_69 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_69_8 : Correct (atWord R22_69 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_69_9 : Correct (atWord R22_69 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_10 : Correct (atWord R22_69 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_11 : Correct (atWord R22_69 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_12 : Correct (atWord R22_69 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_13 : Correct (atWord R22_69 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_69_14 : Correct (atWord R22_69 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_69_15 : Correct (atWord R22_69 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_16 : Correct (atWord R22_69 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_17 : Correct (atWord R22_69 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_18 : Correct (atWord R22_69 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_19 : Correct (atWord R22_69 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_20 : Correct (atWord R22_69 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_21 : Correct (atWord R22_69 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_22 : Correct (atWord R22_69 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_69 : wt ((2^2114138345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 2114138345 (R22_69.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_69_0 (.step W22_69_1 (.step W22_69_2 (.step W22_69_3 (.step W22_69_4 (.step W22_69_5 (.step W22_69_6 (.step W22_69_7 (.step W22_69_8 (.step W22_69_9 (.step W22_69_10 (.step W22_69_11 (.step W22_69_12 (.step W22_69_13 (.step W22_69_14 (.step W22_69_15 (.step W22_69_16 (.step W22_69_17 (.step W22_69_18 (.step W22_69_19 (.step W22_69_20 (.step W22_69_21 (.step W22_69_22 (.nil _))))))))))))))))))))))))
private def R22_87 : RowInfo := ⟨2143861251406875,2665262345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3076291006137953,1500,91525883336842,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875,195580324128750]⟩,⟨3536379000,2599676816574113,1806,746894176350268,[844258112650226,721689561985226,105132893290226,848127427474601,1779549207953351,1466191256329601,419032158372101,168444546537101,313905798255851,1445910483970226]⟩,⟨130977000,1687727023599318,1,538372240057925,[]⟩,⟨1178793000,2267120829141916,3,319208336012787,[1476310944827784]⟩,⟨196465500,596842681728655,0,1206440134694936,[]⟩,⟨196465500,577050851873827,0,1465870074944661,[]⟩,⟨1768189500,1424578096186936,7,1533880315306876,[1935844828490626,319738938328126,111023185237501]⟩,⟨1768189500,2389653002988263,14,1648761181498399,[1991877484712149,430564069745899,694354759779649]⟩,⟨589396500,2310198754534086,3,1669343047440275,[1633008953433506]⟩,⟨589396500,3567771756807100,3,723563601360249,[2009685049385793]⟩,⟨196465500,1805019113508624,0,1243891939776992,[]⟩,⟨196465500,3739280603313109,1,1534898183627016,[]⟩,⟨353637900,2781465683278108,0,148807620942739,[]⟩,⟨1768189500,1253127537430205,11,1831062785412772,[1679124166334647,681651364700272,334731365079022]⟩,⟨589396500,920222378041123,2,355503322328,[1116467720140727]⟩,⟨196465500,53981579678705,0,696031274117673,[]⟩,⟨130977000,85237080775200,1,1764361494008828,[]⟩,⟨1746360,1612743927983999,0,1601584072595550,[]⟩,⟨83160,2723170163332501,1,2067569630878499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_87_0 : Correct (atWord R22_87 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W22_87_1 : Correct (atWord R22_87 1) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))












private theorem W22_87_2 : Correct (atWord R22_87 2) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_87_3 : Correct (atWord R22_87 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_87_4 : Correct (atWord R22_87 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_87_5 : Correct (atWord R22_87 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_87_6 : Correct (atWord R22_87 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_87_7 : Correct (atWord R22_87 7) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_87_8 : Correct (atWord R22_87 8) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_87_9 : Correct (atWord R22_87 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_87_10 : Correct (atWord R22_87 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_87_11 : Correct (atWord R22_87 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_87_12 : Correct (atWord R22_87 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_87_13 : Correct (atWord R22_87 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_87_14 : Correct (atWord R22_87 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_87_15 : Correct (atWord R22_87 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_87_16 : Correct (atWord R22_87 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_87_17 : Correct (atWord R22_87 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_87_18 : Correct (atWord R22_87 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_87_19 : Correct (atWord R22_87 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_87_20 : Correct (atWord R22_87 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_87_21 : Correct (atWord R22_87 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_87_22 : Correct (atWord R22_87 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_87 : wt ((2^2665262345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 2665262345 (R22_87.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_87_0 (.step W22_87_1 (.step W22_87_2 (.step W22_87_3 (.step W22_87_4 (.step W22_87_5 (.step W22_87_6 (.step W22_87_7 (.step W22_87_8 (.step W22_87_9 (.step W22_87_10 (.step W22_87_11 (.step W22_87_12 (.step W22_87_13 (.step W22_87_14 (.step W22_87_15 (.step W22_87_16 (.step W22_87_17 (.step W22_87_18 (.step W22_87_19 (.step W22_87_20 (.step W22_87_21 (.step W22_87_22 (.nil _))))))))))))))))))))))))
private def R22_96 : RowInfo := ⟨2143861251406875,2940824345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3354714545281703,476,230737652908717,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875,195580324128750,492388359560625]⟩,⟨3536379000,3267893310519113,4030,1081002423322768,[1902267561396476,1473433117673351,244344662862101,1906136876220851,387431512234601,1605403025901476,1477041607118351,920188102225226,453117567827726,360058681309601,1400076180895226]⟩,⟨130977000,3748061213263068,0,1568539334889800,[]⟩,⟨1178793000,2991022030915666,1,681158936899662,[1587680360485284,2066580821095284]⟩,⟨196465500,3826555735796154,1,677435410321811,[]⟩,⟨196465500,1969168547592577,0,18067671397161,[]⟩,⟨1768189500,2148479297960686,6,1895830916193751,[1685263643261251,987955432273126]⟩,⟨1768189500,3837455406535763,4,228801131865274,[1490715114253399,1766997057635899]⟩,⟨589396500,1140819890130337,1,1084653615238400,[1131846582974756,795828600138506]⟩,⟨589396500,2621131723718351,4,250243584815874,[1424995617183918,370440001052043]⟩,⟨196465500,1248172035221124,1,965468400633242,[]⟩,⟨196465500,2736955862395608,1,1033735813168266,[]⟩,⟨353637900,4117898671168109,0,817024114887739,[]⟩,⟨1768189500,2645245233148955,6,383260381865272,[537587655845272,152646640327147]⟩,⟨589396500,3537403645992372,2,1308946137297953,[2118792461058227,65684629503227]⟩,⟨196465500,2615478139801205,0,1976779554178923,[]⟩,⟨130977000,920507698206451,1,38135551317578,[]⟩,⟨1746360,443365063580248,1,1016894640393675,[]⟩,⟨83160,1163998344127501,0,1287983721275999,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_96_0 : Correct (atWord R22_96 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W22_96_1 : Correct (atWord R22_96 1) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))













private theorem W22_96_2 : Correct (atWord R22_96 2) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_96_3 : Correct (atWord R22_96 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_96_4 : Correct (atWord R22_96 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_96_5 : Correct (atWord R22_96 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_96_6 : Correct (atWord R22_96 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_96_7 : Correct (atWord R22_96 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_96_8 : Correct (atWord R22_96 8) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_96_9 : Correct (atWord R22_96 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_96_10 : Correct (atWord R22_96 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_96_11 : Correct (atWord R22_96 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_96_12 : Correct (atWord R22_96 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_96_13 : Correct (atWord R22_96 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_96_14 : Correct (atWord R22_96 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_96_15 : Correct (atWord R22_96 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_96_16 : Correct (atWord R22_96 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_96_17 : Correct (atWord R22_96 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_96_18 : Correct (atWord R22_96 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_96_19 : Correct (atWord R22_96 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_96_20 : Correct (atWord R22_96 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_96_21 : Correct (atWord R22_96 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_96_22 : Correct (atWord R22_96 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_96 : wt ((2^2940824345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 2940824345 (R22_96.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_96_0 (.step W22_96_1 (.step W22_96_2 (.step W22_96_3 (.step W22_96_4 (.step W22_96_5 (.step W22_96_6 (.step W22_96_7 (.step W22_96_8 (.step W22_96_9 (.step W22_96_10 (.step W22_96_11 (.step W22_96_12 (.step W22_96_13 (.step W22_96_14 (.step W22_96_15 (.step W22_96_16 (.step W22_96_17 (.step W22_96_18 (.step W22_96_19 (.step W22_96_20 (.step W22_96_21 (.step W22_96_22 (.nil _))))))))))))))))))))))))
private def R22_101 : RowInfo := ⟨2143861251406875,3093914345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3985807900674203,6620,546284330604967,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875,195580324128750,492388359560625,368734704463125]⟩,⟨3536379000,780643027501612,646,1981238533220893,[1299016559918351,1176448009253351,559891340558351,1302885874742726,90446403814601,1920949703597726,873790605640226,623202993805226,768664245523976,1900668931238351,1103091072475226,972850792463351]⟩,⟨130977000,1557796038665569,1,473406747591050,[]⟩,⟨1178793000,58294085268167,4,1358656215482787,[1411345452360909,1583980019912784]⟩,⟨196465500,856704651596154,0,1336371119628686,[]⟩,⟨196465500,2266153656012576,1,166560225607161,[]⟩,⟨1768189500,644992186584436,1,1144087360505626,[1546051873689376]⟩,⟨1768189500,2259722018054513,0,1583795689031524,[1926911992245274]⟩,⟨589396500,491164965461586,1,759826152904025,[583782782454650]⟩,⟨589396500,3048047817072101,3,463701631492749,[635961986098374]⟩,⟨196465500,4273707827249875,0,334375045240742,[]⟩,⟨196465500,3609349618379358,0,1469932691160141,[]⟩,⟨353637900,3431120607946859,0,473635083277114,[919826213315304]⟩,⟨1768189500,83748673026455,2,1246373353210897,[1094434734132772]⟩,⟨589396500,4038566016451123,1,1559527322527328,[128900526185453]⟩,⟨196465500,3562118172889954,0,306238319316423,[]⟩,⟨130977000,2813787764383950,1,984775584406328,[]⟩,⟨1746360,1222950973182748,1,1406687595194925,[]⟩,⟨83160,774205389326251,1,1093087243875374,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_101_0 : Correct (atWord R22_101 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))














private theorem W22_101_1 : Correct (atWord R22_101 1) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))














private theorem W22_101_2 : Correct (atWord R22_101 2) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_101_3 : Correct (atWord R22_101 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_101_4 : Correct (atWord R22_101 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_101_5 : Correct (atWord R22_101 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_101_6 : Correct (atWord R22_101 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_101_7 : Correct (atWord R22_101 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_101_8 : Correct (atWord R22_101 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_101_9 : Correct (atWord R22_101 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_101_10 : Correct (atWord R22_101 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_101_11 : Correct (atWord R22_101 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_101_12 : Correct (atWord R22_101 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_101_13 : Correct (atWord R22_101 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_101_14 : Correct (atWord R22_101 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_101_15 : Correct (atWord R22_101 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_101_16 : Correct (atWord R22_101 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_101_17 : Correct (atWord R22_101 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_101_18 : Correct (atWord R22_101 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_101_19 : Correct (atWord R22_101 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_101_20 : Correct (atWord R22_101 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_101_21 : Correct (atWord R22_101 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_101_22 : Correct (atWord R22_101 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_101 : wt ((2^3093914345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 3093914345 (R22_101.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_101_0 (.step W22_101_1 (.step W22_101_2 (.step W22_101_3 (.step W22_101_4 (.step W22_101_5 (.step W22_101_6 (.step W22_101_7 (.step W22_101_8 (.step W22_101_9 (.step W22_101_10 (.step W22_101_11 (.step W22_101_12 (.step W22_101_13 (.step W22_101_14 (.step W22_101_15 (.step W22_101_16 (.step W22_101_17 (.step W22_101_18 (.step W22_101_19 (.step W22_101_20 (.step W22_101_21 (.step W22_101_22 (.nil _))))))))))))))))))))))))
private def R22_103 : RowInfo := ⟨2143861251406875,3155150345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1665611741142952,6620,1530047502246217,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875,195580324128750,492388359560625,368734704463125]⟩,⟨3536379000,2358376415982863,1174,626243976054643,[1057716159327101,628881715603976,1543654512199601,1061585474151476,1686741361572101,760851623832101,632490205048976,75636700155851,1752427417165226,1659368530647101,555524778825851,1956613964104601]⟩,⟨130977000,1539234469389318,0,464125962952925,[]⟩,⟨1178793000,4030469910385666,13,1200882876634662,[483266988548409,962167449158409,1422531733806534]⟩,⟨196465500,3956486720729904,1,742400902788686,[]⟩,⟨196465500,669858698255077,0,1512273998135286,[]⟩,⟨1768189500,1758686343159436,2,1700934438793126,[1490367165860626]⟩,⟨1768189500,1628628662662013,0,1268249011335274,[386301742316524]⟩,⟨589396500,231302995594086,3,629895167970275,[453851797520900]⟩,⟨589396500,2361269753850851,2,120312599882124,[598838847545874]⟩,⟨196465500,338655140684875,1,510709953365117,[]⟩,⟨196465500,528129118521859,0,2073183692638266,[]⟩,⟨353637900,2298864882095608,2,2051368471758364,[1216811321735304]⟩,⟨1768189500,4204417052353955,0,1162846291467772,[1317173565447772]⟩,⟨589396500,808852962383623,3,2088532046900453,[1576702929732953]⟩,⟨196465500,2225685184999955,1,1781883076778298,[]⟩,⟨130977000,140921788603951,0,1792203847923203,[]⟩,⟨1746360,2392329837586499,1,1991377027396800,[]⟩,⟨83160,2333377208531251,1,1872673153477874,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_103_0 : Correct (atWord R22_103 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))














private theorem W22_103_1 : Correct (atWord R22_103 1) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))














private theorem W22_103_2 : Correct (atWord R22_103 2) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_103_3 : Correct (atWord R22_103 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_103_4 : Correct (atWord R22_103 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_103_5 : Correct (atWord R22_103 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_103_6 : Correct (atWord R22_103 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_103_7 : Correct (atWord R22_103 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_103_8 : Correct (atWord R22_103 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_103_9 : Correct (atWord R22_103 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_103_10 : Correct (atWord R22_103 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_103_11 : Correct (atWord R22_103 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_103_12 : Correct (atWord R22_103 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_103_13 : Correct (atWord R22_103 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_103_14 : Correct (atWord R22_103 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_103_15 : Correct (atWord R22_103 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_103_16 : Correct (atWord R22_103 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_103_17 : Correct (atWord R22_103 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_103_18 : Correct (atWord R22_103 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_103_19 : Correct (atWord R22_103 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_103_20 : Correct (atWord R22_103 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_103_21 : Correct (atWord R22_103 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_103_22 : Correct (atWord R22_103 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_103 : wt ((2^3155150345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 3155150345 (R22_103.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_103_0 (.step W22_103_1 (.step W22_103_2 (.step W22_103_3 (.step W22_103_4 (.step W22_103_5 (.step W22_103_6 (.step W22_103_7 (.step W22_103_8 (.step W22_103_9 (.step W22_103_10 (.step W22_103_11 (.step W22_103_12 (.step W22_103_13 (.step W22_103_14 (.step W22_103_15 (.step W22_103_16 (.step W22_103_17 (.step W22_103_18 (.step W22_103_19 (.step W22_103_20 (.step W22_103_21 (.step W22_103_22 (.nil _))))))))))))))))))))))))
private def R22_134 : RowInfo := ⟨2143861251406875,4104308345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2148212542325452,1938,1771347902837467,[111041461513717,713947060200592,2114681895088717,1591226918263717,1327012488801217,347255498102467,161654220585592,1153086677366842,1717976571073717,1422272836091842,1592156992800592]⟩,⟨3536379000,3230770171966613,3878,1062440854046518,[1326074808394018,2123032377521518,1365222803516518,1555762574201518,984608031712768,83276101230268,555544357078393,670189517302768,1032088705344643,887188085119018,1284253503463393]⟩,⟨130977000,3395391397014318,0,1392204426765425,[]⟩,⟨1178793000,1283357657500667,7,1971188001599037,[1538448607279662,1001714934715287]⟩,⟨196465500,2694300009944904,0,111307547396186,[]⟩,⟨196465500,1653621869896326,0,2004155583955911,[]⟩,⟨1768189500,1870055758816937,3,1756619146621876,[805772999121288,386410280944413]⟩,⟨1768189500,422126659705763,2,664998009857149,[1401119608004093,564019884434093]⟩,⟨589396500,491164965461586,7,759826152904025,[1874309354024756,6961905897881]⟩,⟨589396500,2435516030955850,0,157435738434624,[1100168154849543,45612538717668]⟩,⟨196465500,3661176041133625,0,28109152182617,[]⟩,⟨196465500,4221881404495608,1,1776198584218266,[]⟩,⟨353637900,4043652394063109,0,779900976335239,[]⟩,⟨1768189500,3758939389723954,0,940107460152772,[814770588405929,263282629515929]⟩,⟨589396500,2200970658102372,5,640729643352953,[2063107753229477,928797600848852]⟩,⟨196465500,2949586386773704,0,2143833677665173,[]⟩,⟨130977000,1588724192151451,1,372243798290078,[]⟩,⟨1746360,1222950973182748,0,1406687595194925,[]⟩,⟨83160,774205389326251,1,1093087243875374,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_134_0 : Correct (atWord R22_134 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W22_134_1 : Correct (atWord R22_134 1) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))













private theorem W22_134_2 : Correct (atWord R22_134 2) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_134_3 : Correct (atWord R22_134 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_134_4 : Correct (atWord R22_134 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_134_5 : Correct (atWord R22_134 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_134_6 : Correct (atWord R22_134 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_134_7 : Correct (atWord R22_134 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_134_8 : Correct (atWord R22_134 8) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_134_9 : Correct (atWord R22_134 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_134_10 : Correct (atWord R22_134 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_134_11 : Correct (atWord R22_134 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_134_12 : Correct (atWord R22_134 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_134_13 : Correct (atWord R22_134 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_134_14 : Correct (atWord R22_134 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_134_15 : Correct (atWord R22_134 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_134_16 : Correct (atWord R22_134 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_134_17 : Correct (atWord R22_134 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_134_18 : Correct (atWord R22_134 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_134_19 : Correct (atWord R22_134 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_134_20 : Correct (atWord R22_134 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_134_21 : Correct (atWord R22_134 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_134_22 : Correct (atWord R22_134 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_134 : wt ((2^4104308345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4104308345 (R22_134.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_134_0 (.step W22_134_1 (.step W22_134_2 (.step W22_134_3 (.step W22_134_4 (.step W22_134_5 (.step W22_134_6 (.step W22_134_7 (.step W22_134_8 (.step W22_134_9 (.step W22_134_10 (.step W22_134_11 (.step W22_134_12 (.step W22_134_13 (.step W22_134_14 (.step W22_134_15 (.step W22_134_16 (.step W22_134_17 (.step W22_134_18 (.step W22_134_19 (.step W22_134_20 (.step W22_134_21 (.step W22_134_22 (.nil _))))))))))))))))))))))))
private def R22_137 : RowInfo := ⟨2143861251406875,4196162345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,811779554435453,3278,1103131408892467,[1892952112033717,964528245429967,1446465401143717,1229276317376842,1577593674030592,1822900255564342,1943564871105592,1403667862596217,1049760077128717,1060322235204967,1842738178029967]⟩,⟨3536379000,3453509003281613,839,1173810269704018,[1743710117109643,1009338220946518,1476592219174018,1973397882917143,2014775126544643,194645516887768,973179665794018,1700356612134643,1143458121002143,1304823393834643,170559346888393]⟩,⟨130977000,1223687791693069,1,306352624104800,[]⟩,⟨1178793000,2953898892363166,1,662597367623412,[1454921545536537,1224453766030287]⟩,⟨196465500,912389359424905,1,1364213473543061,[]⟩,⟨196465500,3546901936073826,0,806934365637786,[]⟩,⟨1768189500,3540596993679436,1,448028512646251,[1139881246093788,1639316207091288]⟩,⟨1768189500,3763209129430762,5,191677993312774,[1317592546260968,786758715749093]⟩,⟨589396500,101372010660337,3,564929675503400,[388886305054025,2140277623963400]⟩,⟨589396500,3549210187530851,2,714282816722124,[2111606743560249,289320053139624]⟩,⟨196465500,2046319514099874,0,1364542140072617,[]⟩,⟨196465500,3887773157523108,1,1609144460732016,[]⟩,⟨353637900,201407553879358,0,1002639807650239,[]⟩,⟨1768189500,1364496953087705,2,1886747493241522,[1650041205837179,179755567772804]⟩,⟨589396500,1644123579814872,0,362306104209203,[463008773157953,623522606122328]⟩,⟨196465500,944936904938705,1,1141508936747673,[]⟩,⟨130977000,1867147731295201,0,511455567861953,[]⟩,⟨1746360,833158018381499,0,1211791117794300,[]⟩,⟨83160,3112963118133751,0,118604856872249,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_137_0 : Correct (atWord R22_137 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W22_137_1 : Correct (atWord R22_137 1) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))













private theorem W22_137_2 : Correct (atWord R22_137 2) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_137_3 : Correct (atWord R22_137 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_137_4 : Correct (atWord R22_137 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_137_5 : Correct (atWord R22_137 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_137_6 : Correct (atWord R22_137 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_137_7 : Correct (atWord R22_137 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_137_8 : Correct (atWord R22_137 8) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_137_9 : Correct (atWord R22_137 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_137_10 : Correct (atWord R22_137 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_137_11 : Correct (atWord R22_137 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_137_12 : Correct (atWord R22_137 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_137_13 : Correct (atWord R22_137 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_137_14 : Correct (atWord R22_137 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_137_15 : Correct (atWord R22_137 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_137_16 : Correct (atWord R22_137 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_137_17 : Correct (atWord R22_137 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_137_18 : Correct (atWord R22_137 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_137_19 : Correct (atWord R22_137 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_137_20 : Correct (atWord R22_137 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_137_21 : Correct (atWord R22_137 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_137_22 : Correct (atWord R22_137 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_137 : wt ((2^4196162345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4196162345 (R22_137.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_137_0 (.step W22_137_1 (.step W22_137_2 (.step W22_137_3 (.step W22_137_4 (.step W22_137_5 (.step W22_137_6 (.step W22_137_7 (.step W22_137_8 (.step W22_137_9 (.step W22_137_10 (.step W22_137_11 (.step W22_137_12 (.step W22_137_13 (.step W22_137_14 (.step W22_137_15 (.step W22_137_16 (.step W22_137_17 (.step W22_137_18 (.step W22_137_19 (.step W22_137_20 (.step W22_137_21 (.step W22_137_22 (.nil _))))))))))))))))))))))))
private def R22_142 : RowInfo := ⟨2143861251406875,4349252345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1442872909827953,570,1418678086588717,[1289701110555592,667543137009967,1762012078839967,626025315898717,1280608565610592,2138446933260592,1340313869627467,1106682754176217,1365306754824967,457071233726842]⟩,⟨3536379000,966258720264112,1530,2074046379602143,[1725148547833393,1297042544728393,232967077665268,1954836313640893,158618198919643,1094881626785893,954618096517768,1988060935916518,2043694230900268,1286261824558393]⟩,⟨130977000,3321145119909318,1,1355081288212925,[]⟩,⟨1178793000,21170946715666,3,1340094646206537,[601089358829037]⟩,⟨196465500,2230260778038654,0,2023149182849936,[]⟩,⟨196465500,3843887044493827,1,955426919847786,[]⟩,⟨1768189500,2037109882303186,15,1840146208365001,[982107907245663,869011082126913,975105538905663]⟩,⟨1768189500,2185475740949513,11,1546672550479024,[1178380776689093,1872610518409718,930832252973468]⟩,⟨589396500,3739439588805336,1,240102213169025,[64058842719650]⟩,⟨589396500,3976126280884600,2,927740863398999,[2018798897178999]⟩,⟨196465500,784132803314875,0,733448784680117,[]⟩,⟨196465500,472444410693109,0,2045341338723891,[]⟩,⟨353637900,3802351993471858,1,659250776039614,[]⟩,⟨1768189500,3090722895778954,10,605999213180272,[1612918067284679,755164215336554,823840362360929]⟩,⟨589396500,2145285950273622,2,612887289438578,[1938653530619828]⟩,⟨196465500,1891576938027454,1,1614828953292048,[]⟩,⟨130977000,3760427797472700,0,1458095600950703,[]⟩,⟨1746360,1612743927983999,0,1601584072595550,[]⟩,⟨83160,2723170163332501,1,2067569630878499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_142_0 : Correct (atWord R22_142 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W22_142_1 : Correct (atWord R22_142 1) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))












private theorem W22_142_2 : Correct (atWord R22_142 2) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_142_3 : Correct (atWord R22_142 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_142_4 : Correct (atWord R22_142 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_142_5 : Correct (atWord R22_142 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_142_6 : Correct (atWord R22_142 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_142_7 : Correct (atWord R22_142 7) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_142_8 : Correct (atWord R22_142 8) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_142_9 : Correct (atWord R22_142 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_142_10 : Correct (atWord R22_142 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_142_11 : Correct (atWord R22_142 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_142_12 : Correct (atWord R22_142 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_142_13 : Correct (atWord R22_142 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_142_14 : Correct (atWord R22_142 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_142_15 : Correct (atWord R22_142 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_142_16 : Correct (atWord R22_142 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_142_17 : Correct (atWord R22_142 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_142_18 : Correct (atWord R22_142 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_142_19 : Correct (atWord R22_142 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_142_20 : Correct (atWord R22_142 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_142_21 : Correct (atWord R22_142 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_142_22 : Correct (atWord R22_142 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_142 : wt ((2^4349252345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4349252345 (R22_142.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_142_0 (.step W22_142_1 (.step W22_142_2 (.step W22_142_3 (.step W22_142_4 (.step W22_142_5 (.step W22_142_6 (.step W22_142_7 (.step W22_142_8 (.step W22_142_9 (.step W22_142_10 (.step W22_142_11 (.step W22_142_12 (.step W22_142_13 (.step W22_142_14 (.step W22_142_15 (.step W22_142_16 (.step W22_142_17 (.step W22_142_18 (.step W22_142_19 (.step W22_142_20 (.step W22_142_21 (.step W22_142_22 (.nil _))))))))))))))))))))))))
private def R22_151 : RowInfo := ⟨2143861251406875,4624814345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1721296448971703,170,1557889856160592,[203849307894967,1419286692698092,1901223848411842,1684034764644967,2032352121298717,133797451425592,254462066966842,1858426309864342,1504518524396842]⟩,⟨3536379000,1634475214209112,12,264293375167768,[834193222573393,99821326410268,567075324637768,1063880988380893,1105258232008393,1428989873758393,63662771257768,790839717598393,233941226465893]⟩,⟨130977000,1093756806759319,0,241387131637925,[]⟩,⟨1178793000,745072148489417,0,1702045247093412,[]⟩,⟨196465500,1172251329292405,0,1494144458476811,[]⟩,⟨196465500,948282237398826,1,1651485767707161,[]⟩,⟨1768189500,2761011084076937,3,58235557845001,[1984432648163163,340006357753788,1671164386765038,1385600685058788]⟩,⟨1768189500,3633278144497012,22,126712500845899,[927799591459718,396965760947843,1292782853860343,374715865264718]⟩,⟨589396500,2570060724401586,1,1799274032374025,[]⟩,⟨589396500,3029486247795850,0,454420846854624,[]⟩,⟨196465500,227285725027375,0,455025245536367,[]⟩,⟨196465500,3757842172589359,0,1544178968265141,[]⟩,⟨353637900,851062478548109,2,1327467269984614,[1800918348400864]⟩,⟨1768189500,195118088683954,18,1302058061039647,[1974868668171554,504583030107179,1492056856305929,1674255078019679]⟩,⟨589396500,474744715411123,1,1921477923414203,[]⟩,⟨196465500,165350995336205,1,751715981946423,[]⟩,⟨130977000,307975912090201,1,1875730909666328,[]⟩,⟨1746360,443365063580248,1,1016894640393675,[]⟩,⟨83160,1163998344127501,0,1287983721275999,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_151_0 : Correct (atWord R22_151 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W22_151_1 : Correct (atWord R22_151 1) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W22_151_2 : Correct (atWord R22_151 2) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_151_3 : Correct (atWord R22_151 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_4 : Correct (atWord R22_151 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_5 : Correct (atWord R22_151 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_6 : Correct (atWord R22_151 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_151_7 : Correct (atWord R22_151 7) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_151_8 : Correct (atWord R22_151 8) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_151_9 : Correct (atWord R22_151 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_10 : Correct (atWord R22_151 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_11 : Correct (atWord R22_151 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_12 : Correct (atWord R22_151 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_151_13 : Correct (atWord R22_151 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W22_151_14 : Correct (atWord R22_151 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_151_15 : Correct (atWord R22_151 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_16 : Correct (atWord R22_151 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_17 : Correct (atWord R22_151 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_18 : Correct (atWord R22_151 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_19 : Correct (atWord R22_151 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_20 : Correct (atWord R22_151 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_21 : Correct (atWord R22_151 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_22 : Correct (atWord R22_151 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_151 : wt ((2^4624814345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4624814345 (R22_151.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_151_0 (.step W22_151_1 (.step W22_151_2 (.step W22_151_3 (.step W22_151_4 (.step W22_151_5 (.step W22_151_6 (.step W22_151_7 (.step W22_151_8 (.step W22_151_9 (.step W22_151_10 (.step W22_151_11 (.step W22_151_12 (.step W22_151_13 (.step W22_151_14 (.step W22_151_15 (.step W22_151_16 (.step W22_151_17 (.step W22_151_18 (.step W22_151_19 (.step W22_151_20 (.step W22_151_21 (.step W22_151_22 (.nil _))))))))))))))))))))))))
private def R22_154 : RowInfo := ⟨2143861251406875,4716668345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,384863461081702,729,889673362215592,[1985759958414967,1669867877927467,1233007354466842,1322084163758092,139072055121217,1609442208887467,2036372717486842,2109007495093717,836302030451842]⟩,⟨3536379000,1857214045524112,134,375662790825268,[1251828531289018,1129988421242143,678444740295268,1481516297096518,2135425326840268,1540359289415893,481298079973393,1821006812430268,345310642123393]⟩,⟨130977000,3209775704251819,0,1299396580384175,[]⟩,⟨1178793000,2415613383351917,1,393454613117787,[]⟩,⟨196465500,3678063181586154,1,603189133216811,[]⟩,⟨196465500,2841562303576326,0,454264549389036,[]⟩,⟨1768189500,143829816125687,30,893506175276251,[174679643728788,1592912283900663,473943168446913,1719708932031288]⟩,⟨1768189500,2686638111408262,2,1797253735708399,[844272529716593,619704592262843,2128053471291593,291188803521593]⟩,⟨589396500,2180267769600337,0,1604377554973400,[]⟩,⟨589396500,4143180404370851,1,1011267925142124,[]⟩,⟨196465500,2900151700807375,0,1791458233426367,[]⟩,⟨196465500,3423733925616858,1,1377124844778891,[]⟩,⟨353637900,1296540141178109,1,1550206101299614,[]⟩,⟨1768189500,2088398154861454,31,104836842721522,[666278034195929,421055968364054,1714795687620929,365664444044054]⟩,⟨589396500,4205620139937372,1,1643054384270453,[]⟩,⟨196465500,2448424016314955,1,1893252492435798,[]⟩,⟨130977000,586399451233950,0,2014942679238203,[]⟩,⟨1746360,53572108778999,0,821998162993050,[]⟩,⟨83160,3502756072935000,0,313501334272874,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_154_0 : Correct (atWord R22_154 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W22_154_1 : Correct (atWord R22_154 1) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W22_154_2 : Correct (atWord R22_154 2) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_154_3 : Correct (atWord R22_154 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_4 : Correct (atWord R22_154 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_5 : Correct (atWord R22_154 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_6 : Correct (atWord R22_154 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_154_7 : Correct (atWord R22_154 7) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_154_8 : Correct (atWord R22_154 8) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_154_9 : Correct (atWord R22_154 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_10 : Correct (atWord R22_154 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_11 : Correct (atWord R22_154 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_12 : Correct (atWord R22_154 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_13 : Correct (atWord R22_154 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_154_14 : Correct (atWord R22_154 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_154_15 : Correct (atWord R22_154 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_16 : Correct (atWord R22_154 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_17 : Correct (atWord R22_154 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_18 : Correct (atWord R22_154 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_19 : Correct (atWord R22_154 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_20 : Correct (atWord R22_154 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_21 : Correct (atWord R22_154 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_22 : Correct (atWord R22_154 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_154 : wt ((2^4716668345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4716668345 (R22_154.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_154_0 (.step W22_154_1 (.step W22_154_2 (.step W22_154_3 (.step W22_154_4 (.step W22_154_5 (.step W22_154_6 (.step W22_154_7 (.step W22_154_8 (.step W22_154_9 (.step W22_154_10 (.step W22_154_11 (.step W22_154_12 (.step W22_154_13 (.step W22_154_14 (.step W22_154_15 (.step W22_154_16 (.step W22_154_17 (.step W22_154_18 (.step W22_154_19 (.step W22_154_20 (.step W22_154_21 (.step W22_154_22 (.nil _))))))))))))))))))))))))
private def R22_155 : RowInfo := ⟨2143861251406875,4747286345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1368626632722953,964,1381554948036217,[1865109758119342,324154105399342,1724888940287467,1201433963462467,937219533999967,2101323794708092,1915722517191217,763293722565592,1328183616272467]⟩,⟨3536379000,502219488357862,127,1842026763649018,[2105660717996518,758757035717143,947461712143,191487232397143,1764193941315268,862862010832768,1335130266680893,1449775426905268,1811674614947143]⟩,⟨130977000,1056633668206819,0,222825562361675,[]⟩,⟨1178793000,113978793096917,0,1386498569397162,[]⟩,⟨196465500,3084092964746155,0,306204024796811,[]⟩,⟨196465500,2043414824697576,0,55190809949661,[]⟩,⟨1768189500,700676894413187,31,1171929714420001,[1000669476521913,581306758345038,74869429007538,401837513417538]⟩,⟨1768189500,2371091433712012,10,1639480396860274,[816430175802218,2123191703639093,262615759028468,263346449607218]⟩,⟨589396500,2050336784666586,1,1539412062506525,[]⟩,⟨589396500,1655930121353350,0,1911504035040249,[]⟩,⟨196465500,932625357524874,1,807695061785117,[]⟩,⟨196465500,1883123675688109,1,606819719814516,[]⟩,⟨353637900,2874273529659359,1,195211544133364,[]⟩,⟨1768189500,4148732344525205,3,1135003937553397,[230081156204054,1822454448720929,359801130454679,2073328817459054]⟩,⟨589396500,2590763612903623,1,835626120753578,[]⟩,⟨196465500,1780207522369954,1,1559144245463298,[]⟩,⟨130977000,3537688966157700,1,1346726185293203,[]⟩,⟨1746360,2782122792387749,0,42412253390550,[]⟩,⟨83160,4282341982537501,0,703294289074124,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_155_0 : Correct (atWord R22_155 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W22_155_1 : Correct (atWord R22_155 1) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W22_155_2 : Correct (atWord R22_155 2) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_155_3 : Correct (atWord R22_155 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_4 : Correct (atWord R22_155 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_5 : Correct (atWord R22_155 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_6 : Correct (atWord R22_155 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_155_7 : Correct (atWord R22_155 7) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_155_8 : Correct (atWord R22_155 8) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_155_9 : Correct (atWord R22_155 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_10 : Correct (atWord R22_155 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_11 : Correct (atWord R22_155 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_12 : Correct (atWord R22_155 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_13 : Correct (atWord R22_155 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_155_14 : Correct (atWord R22_155 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_155_15 : Correct (atWord R22_155 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_16 : Correct (atWord R22_155 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_17 : Correct (atWord R22_155 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_18 : Correct (atWord R22_155 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_19 : Correct (atWord R22_155 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_20 : Correct (atWord R22_155 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_21 : Correct (atWord R22_155 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_22 : Correct (atWord R22_155 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_155 : wt ((2^4747286345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4747286345 (R22_155.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_155_0 (.step W22_155_1 (.step W22_155_2 (.step W22_155_3 (.step W22_155_4 (.step W22_155_5 (.step W22_155_6 (.step W22_155_7 (.step W22_155_8 (.step W22_155_9 (.step W22_155_10 (.step W22_155_11 (.step W22_155_12 (.step W22_155_13 (.step W22_155_14 (.step W22_155_15 (.step W22_155_16 (.step W22_155_17 (.step W22_155_18 (.step W22_155_19 (.step W22_155_20 (.step W22_155_21 (.step W22_155_22 (.nil _))))))))))))))))))))))))
private def R22_160 : RowInfo := ⟨2143861251406875,4900376345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1999719988115453,294,1697101625732467,[1261858756641217,27168996979342,2040435617983717,598182961984342,640234425579967,273009220997467,1312471515713092,466308614145592]⟩,⟨3536379000,2302691708154113,4,598401622140268,[2087099148720268,1046461359499018,901183571610268,172925663120893,2051898265097143,1763098120730893,1316568697404643,1737479750687143]⟩,⟨130977000,3154090996423068,1,1271554226469800,[]⟩,⟨1178793000,1468973350263167,0,2063995847980287,[]⟩,⟨196465500,114241880546154,0,965139734103686,[]⟩,⟨196465500,2340399933117577,1,203683364159661,[]⟩,⟨1768189500,3484912285850687,27,420186158731876,[842896137673788,1954862884787538,223361983217538,244064174569413,748262576749413]⟩,⟨1768189500,793358045230763,52,850613702619649,[677218406230343,1065182254892843,1654733454747218,124134680035343,1090528119186593]⟩,⟨589396500,1400681859997837,1,1214584600172150,[]⟩,⟨589396500,2082846214707100,0,2124962081717124,[]⟩,⟨196465500,3958161149553624,0,176601706392617,[]⟩,⟨196465500,2755517431671858,1,1043016597806391,[]⟩,⟨353637900,2187495466438108,1,1995683763929614,[]⟩,⟨1768189500,1587235784402705,11,1998116908899022,[192958017651554,254001844877804,16412098844054,2036205678906554,1795165838622179]⟩,⟨589396500,3091925983362373,1,1086207305982953,[]⟩,⟨196465500,2726847555458704,0,2032464262007673,[]⟩,⟨130977000,1143246529521450,0,149504966975078,[]⟩,⟨1746360,3561708701990249,1,432205208191800,[]⟩,⟨83160,3892549027736251,0,508397811673499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_160_0 : Correct (atWord R22_160 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W22_160_1 : Correct (atWord R22_160 1) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))










private theorem W22_160_2 : Correct (atWord R22_160 2) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_160_3 : Correct (atWord R22_160 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_4 : Correct (atWord R22_160 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_5 : Correct (atWord R22_160 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_6 : Correct (atWord R22_160 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_160_7 : Correct (atWord R22_160 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_160_8 : Correct (atWord R22_160 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_160_9 : Correct (atWord R22_160 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_10 : Correct (atWord R22_160 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_11 : Correct (atWord R22_160 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_12 : Correct (atWord R22_160 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_13 : Correct (atWord R22_160 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_160_14 : Correct (atWord R22_160 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_160_15 : Correct (atWord R22_160 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_16 : Correct (atWord R22_160 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_17 : Correct (atWord R22_160 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_18 : Correct (atWord R22_160 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_19 : Correct (atWord R22_160 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_20 : Correct (atWord R22_160 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_21 : Correct (atWord R22_160 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_22 : Correct (atWord R22_160 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_160 : wt ((2^4900376345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4900376345 (R22_160.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_160_0 (.step W22_160_1 (.step W22_160_2 (.step W22_160_3 (.step W22_160_4 (.step W22_160_5 (.step W22_160_6 (.step W22_160_7 (.step W22_160_8 (.step W22_160_9 (.step W22_160_10 (.step W22_160_11 (.step W22_160_12 (.step W22_160_13 (.step W22_160_14 (.step W22_160_15 (.step W22_160_16 (.step W22_160_17 (.step W22_160_18 (.step W22_160_19 (.step W22_160_20 (.step W22_160_21 (.step W22_160_22 (.nil _))))))))))))))))))))))))
private def R22_166 : RowInfo := ⟨2143861251406875,5084084345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3614576515149202,18,360668637842467,[537957554867467,528331367438092,704002630093717,2018143011617467,1141396796038717,1080437484514342,588570313939342]⟩,⟨3536379000,2748169370784112,159,821140453455268,[778508514744643,962934297755893,1123922402925268,1008196280552143,1968371203354018,1985836952045893,7978063429018]⟩,⟨130977000,3098406288594318,1,1243711872555425,[]⟩,⟨1178793000,522333317174417,1,1590675831435912,[1262852898150909]⟩,⟨196465500,838143082319905,0,1327090334990561,[]⟩,⟨196465500,1839237562658826,0,2096963430337161,[]⟩,⟨1768189500,2538272252761936,7,2090727393594376,[1511112631618788,172952234267538,2116642049395038,912280668514413,1110213177636288,718398520838163]⟩,⟨1768189500,3187800481867013,111,2047834920937774,[510164282744093,1510659917522843,1181413438202843,2100941807955968,1536005781816593,1391067834404093]⟩,⟨589396500,621095950395337,0,824791645370900,[807019120640381]⟩,⟨589396500,22512025043351,0,1094794986885249,[1165133647316418]⟩,⟨196465500,728448095486124,0,705606430765742,[]⟩,⟨196465500,2087300937726859,1,708908350833891,[]⟩,⟨353637900,3078450791698109,0,297300175152739,[]⟩,⟨1768189500,1086073413943955,106,1747535723669647,[1863499252514054,86947721391554,461889761474054,1562885662362179,1628111715135929,597544839782804]⟩,⟨589396500,1978231826787372,1,529360227695453,[1339206551455727]⟩,⟨196465500,3005271094602455,0,27814780172673,[]⟩,⟨130977000,1700093607808950,1,427928506118828,[]⟩,⟨1746360,2782122792387749,0,42412253390550,[]⟩,⟨83160,4282341982537501,0,703294289074124,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_166_0 : Correct (atWord R22_166 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))









private theorem W22_166_1 : Correct (atWord R22_166 1) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))









private theorem W22_166_2 : Correct (atWord R22_166 2) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_166_3 : Correct (atWord R22_166 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_166_4 : Correct (atWord R22_166 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_166_5 : Correct (atWord R22_166 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_166_6 : Correct (atWord R22_166 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_166_7 : Correct (atWord R22_166 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_166_8 : Correct (atWord R22_166 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_166_9 : Correct (atWord R22_166 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_166_10 : Correct (atWord R22_166 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_166_11 : Correct (atWord R22_166 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_166_12 : Correct (atWord R22_166 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_166_13 : Correct (atWord R22_166 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_166_14 : Correct (atWord R22_166 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_166_15 : Correct (atWord R22_166 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_166_16 : Correct (atWord R22_166 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_166_17 : Correct (atWord R22_166 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_166_18 : Correct (atWord R22_166 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_166_19 : Correct (atWord R22_166 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_166_20 : Correct (atWord R22_166 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_166_21 : Correct (atWord R22_166 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_166_22 : Correct (atWord R22_166 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_166 : wt ((2^5084084345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 5084084345 (R22_166.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_166_0 (.step W22_166_1 (.step W22_166_2 (.step W22_166_3 (.step W22_166_4 (.step W22_166_5 (.step W22_166_6 (.step W22_166_7 (.step W22_166_8 (.step W22_166_9 (.step W22_166_10 (.step W22_166_11 (.step W22_166_12 (.step W22_166_13 (.step W22_166_14 (.step W22_166_15 (.step W22_166_16 (.step W22_166_17 (.step W22_166_18 (.step W22_166_19 (.step W22_166_20 (.step W22_166_21 (.step W22_166_22 (.nil _))))))))))))))))))))))))
private def R22_171 : RowInfo := ⟨2143861251406875,5237174345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,4245669870541703,177,676215315538717,[2078567804796217,231346259018092,1019549307789967,1414892010139342,844411687618717,1395984162210592,2129180563868092]⟩,⟨3536379000,260919087766612,204,1721376563353393,[759946945468393,1250638621537768,2024158512823393,989634711275893,112214275729018,742211810537143,2133277745559643]⟩,⟨130977000,908141113996818,0,148579285256675,[]⟩,⟨1178793000,1877327874340666,5,124311858612162,[1086517990026534,1259152557578409]⟩,⟨196465500,2156014500933655,1,1986026044297436,[]⟩,⟨196465500,2136222671078827,0,101594733140286,[]⟩,⟨1768189500,1034785141385686,55,1338983837906251,[1353339292770663,1546508360710038,121273352198163,754507329666288,339908052671913,866891075048163]⟩,⟨1768189500,1610067093385762,18,1258968226697149,[370952513172218,452650468776593,429669882514718,1961730038384093,477996333070343,639324278715968]⟩,⟨589396500,4259163528540337,1,499964183036525,[1243215998632256,1213463908854131]⟩,⟨589396500,449428118397100,7,1308253033562124,[840306184982043,1929611820257043]⟩,⟨196465500,3753983887514874,1,74513075373242,[]⟩,⟨196465500,2959694693710608,0,1145105228825766,[]⟩,⟨353637900,2391672728476858,1,2097772394948989,[594998750980929]⟩,⟨1768189500,2812299356635205,13,466787443608397,[1826376113961554,662356368955304,118500729863429,1525762523809679,59659111292804,254155808172179]⟩,⟨589396500,2479394197246123,4,779941412924828,[1896053629743227,1374275263478852]⟩,⟨196465500,3951911127691205,0,501134796717048,[]⟩,⟨130977000,3593373673986450,0,1374568539207578,[]⟩,⟨1746360,3561708701990249,1,432205208191800,[]⟩,⟨83160,3892549027736251,0,508397811673499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_171_0 : Correct (atWord R22_171 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))









private theorem W22_171_1 : Correct (atWord R22_171 1) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))









private theorem W22_171_2 : Correct (atWord R22_171 2) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_171_3 : Correct (atWord R22_171 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_171_4 : Correct (atWord R22_171 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_171_5 : Correct (atWord R22_171 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_171_6 : Correct (atWord R22_171 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_171_7 : Correct (atWord R22_171 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_171_8 : Correct (atWord R22_171 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_171_9 : Correct (atWord R22_171 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_171_10 : Correct (atWord R22_171 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_171_11 : Correct (atWord R22_171 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_171_12 : Correct (atWord R22_171 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_171_13 : Correct (atWord R22_171 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))








private theorem W22_171_14 : Correct (atWord R22_171 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_171_15 : Correct (atWord R22_171 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_171_16 : Correct (atWord R22_171 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_171_17 : Correct (atWord R22_171 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_171_18 : Correct (atWord R22_171 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_171_19 : Correct (atWord R22_171 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_171_20 : Correct (atWord R22_171 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_171_21 : Correct (atWord R22_171 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_171_22 : Correct (atWord R22_171 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_171 : wt ((2^5237174345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 5237174345 (R22_171.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_171_0 (.step W22_171_1 (.step W22_171_2 (.step W22_171_3 (.step W22_171_4 (.step W22_171_5 (.step W22_171_6 (.step W22_171_7 (.step W22_171_8 (.step W22_171_9 (.step W22_171_10 (.step W22_171_11 (.step W22_171_12 (.step W22_171_13 (.step W22_171_14 (.step W22_171_15 (.step W22_171_16 (.step W22_171_17 (.step W22_171_18 (.step W22_171_19 (.step W22_171_20 (.step W22_171_21 (.step W22_171_22 (.nil _))))))))))))))))))))))))
private def R22_188 : RowInfo := ⟨2143861251406875,5757680345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3818753777187953,2,462757268861842,[27514399770592,936685891515592,806091261113092,1507699856520592,1549751320116217]⟩,⟨3536379000,2952346632822863,48,923229084474643,[268065359647768,1371288821833393,1226011033944643,497753125455268,232864476024643]⟩,⟨130977000,2894229026555568,1,1141623241536050,[]⟩,⟨1178793000,1339042365329416,3,1999030355513412,[1773296053247784,1333398834683409,2100029012389659,1775915543871534]⟩,⟨196465500,633965820281155,0,1225001703971186,[]⟩,⟨196465500,1430883038581326,1,1892786168298411,[]⟩,⟨1768189500,1925740466645686,0,1784461500536251,[1267628334545626,2101649588848126,361604370466876,1293887086440001,624233999823751]⟩,⟨1768189500,533496075363262,33,720682717685899,[1370064913957774,421283285107774,1910137547374024,1642765795535899,1258818365364649]⟩,⟨589396500,2050336784666586,1,1539412062506525,[]⟩,⟨589396500,1043398335237100,0,1605238141982124,[]⟩,⟨196465500,320093571408624,0,501429168726992,[]⟩,⟨196465500,2495655461804358,0,913085612872641,[]⟩,⟨353637900,3486805315775609,0,501477437191489,[]⟩,⟨1768189500,3536200558408954,21,828738044495272,[64267639300897,2129453768247772,1476267875568397,1190406434332147,893923911436522]⟩,⟨589396500,753168254554872,0,2060689692986078,[]⟩,⟨196465500,1167675736253704,1,1252878352405173,[]⟩,⟨130977000,2312625393925200,0,734194399176953,[]⟩,⟨1746360,2782122792387749,0,42412253390550,[]⟩,⟨83160,4282341982537501,0,703294289074124,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_188_0 : Correct (atWord R22_188 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_188_1 : Correct (atWord R22_188 1) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_188_2 : Correct (atWord R22_188 2) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_188_3 : Correct (atWord R22_188 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_188_4 : Correct (atWord R22_188 4) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_188_5 : Correct (atWord R22_188 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_6 : Correct (atWord R22_188 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_188_7 : Correct (atWord R22_188 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_188_8 : Correct (atWord R22_188 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_188_9 : Correct (atWord R22_188 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_10 : Correct (atWord R22_188 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_11 : Correct (atWord R22_188 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_12 : Correct (atWord R22_188 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_13 : Correct (atWord R22_188 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_188_14 : Correct (atWord R22_188 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_188_15 : Correct (atWord R22_188 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_16 : Correct (atWord R22_188 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_17 : Correct (atWord R22_188 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_18 : Correct (atWord R22_188 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_19 : Correct (atWord R22_188 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_20 : Correct (atWord R22_188 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_21 : Correct (atWord R22_188 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_22 : Correct (atWord R22_188 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_188 : wt ((2^5757680345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 5757680345 (R22_188.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_188_0 (.step W22_188_1 (.step W22_188_2 (.step W22_188_3 (.step W22_188_4 (.step W22_188_5 (.step W22_188_6 (.step W22_188_7 (.step W22_188_8 (.step W22_188_9 (.step W22_188_10 (.step W22_188_11 (.step W22_188_12 (.step W22_188_13 (.step W22_188_14 (.step W22_188_15 (.step W22_188_16 (.step W22_188_17 (.step W22_188_18 (.step W22_188_19 (.step W22_188_20 (.step W22_188_21 (.step W22_188_22 (.nil _))))))))))))))))))))))))
private def R22_196 : RowInfo := ⟨2143861251406875,6002624345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3113414144690452,25,110087452613092,[1206174048812467,890281968324967,453421444864342,542498254155592]⟩,⟨3536379000,687835181120362,21,1934834610030268,[667139099087143,545298989040268,93755308093393,896826864894643]⟩,⟨130977000,2819982749450569,1,1104500102983550,[]⟩,⟨1178793000,76855654544417,16,1367937000120912,[1241463498859662,1317261612411537,1696013411909037,1007678124537162]⟩,⟨196465500,169926588374905,1,992982088018061,[]⟩,⟨196465500,3621148213178827,1,844057504190286,[]⟩,⟨1768189500,2092794590131937,6,1867988562279376,[1044889503230626,1266378971416876,445131432210001,1071148255125001]⟩,⟨1768189500,2296845156607012,13,1602357258307774,[1639207668463399,1609223718787774,647950836589024,1911908550041524]⟩,⟨589396500,1010888905196586,1,1019688122771525,[]⟩,⟨589396500,2584008585165850,0,231682015539624,[]⟩,⟨196465500,1730772836403624,0,1206768801224492,[]⟩,⟨196465500,3033940970815608,1,1182228367378266,[]⟩,⟨353637900,3245504915184358,1,380827236895864,[19590103417179]⟩,⟨1768189500,2867984064463955,1,494629797522772,[955222964560897,1182813735159022,1142159628595897,2081361759592147]⟩,⟨589396500,697483546726122,0,2032847339071703,[]⟩,⟨196465500,109666287507454,0,723873628032048,[]⟩,⟨130977000,196606496432701,0,1820046201837578,[]⟩,⟨1746360,3171915747188999,1,237308730791175,[]⟩,⟨83160,1943584253730000,1,1677776676077249,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_196_0 : Correct (atWord R22_196 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_196_1 : Correct (atWord R22_196 1) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_196_2 : Correct (atWord R22_196 2) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_196_3 : Correct (atWord R22_196 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_196_4 : Correct (atWord R22_196 4) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_196_5 : Correct (atWord R22_196 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_196_6 : Correct (atWord R22_196 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_196_7 : Correct (atWord R22_196 7) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_196_8 : Correct (atWord R22_196 8) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_196_9 : Correct (atWord R22_196 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_196_10 : Correct (atWord R22_196 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_196_11 : Correct (atWord R22_196 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_196_12 : Correct (atWord R22_196 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_196_13 : Correct (atWord R22_196 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W22_196_14 : Correct (atWord R22_196 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_196_15 : Correct (atWord R22_196 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_196_16 : Correct (atWord R22_196 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_196_17 : Correct (atWord R22_196 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_196_18 : Correct (atWord R22_196 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_196_19 : Correct (atWord R22_196 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_196_20 : Correct (atWord R22_196 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_196_21 : Correct (atWord R22_196 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_196_22 : Correct (atWord R22_196 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_196 : wt ((2^6002624345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6002624345 (R22_196.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_196_0 (.step W22_196_1 (.step W22_196_2 (.step W22_196_3 (.step W22_196_4 (.step W22_196_5 (.step W22_196_6 (.step W22_196_7 (.step W22_196_8 (.step W22_196_9 (.step W22_196_10 (.step W22_196_11 (.step W22_196_12 (.step W22_196_13 (.step W22_196_14 (.step W22_196_15 (.step W22_196_16 (.step W22_196_17 (.step W22_196_18 (.step W22_196_19 (.step W22_196_20 (.step W22_196_21 (.step W22_196_22 (.nil _))))))))))))))))))))))))
private def R22_200 : RowInfo := ⟨2143861251406875,6125096345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2760744328441702,10,2077613795895592,[723573247629967,1939010632433092,277086536739967]⟩,⟨3536379000,3843301958082863,1,1368706747104643,[1938606594510268,1204234698347143,1671488696574643]⟩,⟨130977000,2782859610898069,0,1085938533707300,[]⟩,⟨1178793000,3733484801965666,1,1052390322424662,[1844714500337787,1614246720831537,1380466734212787]⟩,⟨196465500,2081768223828655,1,1948902905744936,[]⟩,⟨196465500,428558297663826,1,1391623797839661,[]⟩,⟨1768189500,32460400468186,3,837821467447501,[933520087573126,848743662701251,1558825588785001]⟩,⟨1768189500,1034658445822013,3,971263902915274,[701848420012774,59332684220899,16857481196524]⟩,⟨589396500,491164965461586,1,759826152904025,[]⟩,⟨589396500,1210452458723350,0,1688765203725249,[]⟩,⟨196465500,2436112468901124,1,1559438617473242,[]⟩,⟨196465500,1159222473914359,1,244869118927641,[]⟩,⟨353637900,980993463481859,1,1392432762451489,[]⟩,⟨1768189500,2533875817491455,9,327575674036522,[1400700627190897,709493718614647,975105505109647]⟩,⟨589396500,2813502444218622,0,946995536411078,[]⟩,⟨196465500,1724522814541205,1,1531301891548923,[]⟩,⟨130977000,3426319550500200,0,1291041477464453,[]⟩,⟨1746360,1222950973182748,1,1406687595194925,[]⟩,⟨83160,774205389326251,1,1093087243875374,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_200_0 : Correct (atWord R22_200 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_200_1 : Correct (atWord R22_200 1) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_200_2 : Correct (atWord R22_200 2) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_200_3 : Correct (atWord R22_200 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_200_4 : Correct (atWord R22_200 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_200_5 : Correct (atWord R22_200 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_6 : Correct (atWord R22_200 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_200_7 : Correct (atWord R22_200 7) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_200_8 : Correct (atWord R22_200 8) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_200_9 : Correct (atWord R22_200 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_10 : Correct (atWord R22_200 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_11 : Correct (atWord R22_200 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_12 : Correct (atWord R22_200 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_13 : Correct (atWord R22_200 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_200_14 : Correct (atWord R22_200 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_200_15 : Correct (atWord R22_200 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_16 : Correct (atWord R22_200 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_17 : Correct (atWord R22_200 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_18 : Correct (atWord R22_200 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_19 : Correct (atWord R22_200 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_20 : Correct (atWord R22_200 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_21 : Correct (atWord R22_200 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_22 : Correct (atWord R22_200 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_200 : wt ((2^6125096345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6125096345 (R22_200.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_200_0 (.step W22_200_1 (.step W22_200_2 (.step W22_200_3 (.step W22_200_4 (.step W22_200_5 (.step W22_200_6 (.step W22_200_7 (.step W22_200_8 (.step W22_200_9 (.step W22_200_10 (.step W22_200_11 (.step W22_200_12 (.step W22_200_13 (.step W22_200_14 (.step W22_200_15 (.step W22_200_16 (.step W22_200_17 (.step W22_200_18 (.step W22_200_19 (.step W22_200_20 (.step W22_200_21 (.step W22_200_22 (.nil _))))))))))))))))))))))))
private def R22_206 : RowInfo := ⟨2143861251406875,6308804345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,87878352661702,11,741180808005592,[2143533297263092,296311751484967,1084514800256842]⟩,⟨3536379000,1057117899112,3,1591445578419643,[630015960534643,1120707636604018,1894227527889643]⟩,⟨130977000,2727174903069318,0,1058096179792925,[]⟩,⟨1178793000,2786844768876917,11,579070305880287,[1677660376851537,2059724383461537,907146717668412]⟩,⟨196465500,2805669425602404,1,166992255224936,[]⟩,⟨196465500,4215118430018827,0,1141042612610286,[]⟩,⟨1768189500,3373542870193187,3,364501450903126,[766465964086876,1294221325331251,1085505572240626]⟩,⟨1768189500,3429100882458263,5,24623869826524,[367740173040274,950288009480899,1214078699514649]⟩,⟨589396500,3999301558672837,3,370033198102775,[8871641761631]⟩,⟨589396500,3437840771873350,0,658598108893374,[710375200048293]⟩,⟨196465500,3494121917647375,1,2088443341846367,[]⟩,⟨196465500,491005979969359,0,2054622123362016,[]⟩,⟨353637900,1871948788741858,1,1837910425081489,[]⟩,⟨1768189500,2032713447032704,3,76994488807147,[2068917121135897,1071444319501522,724524319880272]⟩,⟨589396500,1699808287643622,2,390148458123578,[1506260674941977]⟩,⟨196465500,2002946353684955,1,1670513661120798,[]⟩,⟨130977000,3983166628787700,0,1569465016608203,[]⟩,⟨1746360,443365063580248,0,1016894640393675,[]⟩,⟨83160,1163998344127501,0,1287983721275999,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_206_0 : Correct (atWord R22_206 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_206_1 : Correct (atWord R22_206 1) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_206_2 : Correct (atWord R22_206 2) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_206_3 : Correct (atWord R22_206 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_206_4 : Correct (atWord R22_206 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_206_5 : Correct (atWord R22_206 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_206_6 : Correct (atWord R22_206 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_206_7 : Correct (atWord R22_206 7) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_206_8 : Correct (atWord R22_206 8) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_206_9 : Correct (atWord R22_206 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_206_10 : Correct (atWord R22_206 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_206_11 : Correct (atWord R22_206 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_206_12 : Correct (atWord R22_206 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_206_13 : Correct (atWord R22_206 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_206_14 : Correct (atWord R22_206 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_206_15 : Correct (atWord R22_206 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_206_16 : Correct (atWord R22_206 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_206_17 : Correct (atWord R22_206 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_206_18 : Correct (atWord R22_206 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_206_19 : Correct (atWord R22_206 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_206_20 : Correct (atWord R22_206 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_206_21 : Correct (atWord R22_206 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_206_22 : Correct (atWord R22_206 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_206 : wt ((2^6308804345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6308804345 (R22_206.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_206_0 (.step W22_206_1 (.step W22_206_2 (.step W22_206_3 (.step W22_206_4 (.step W22_206_5 (.step W22_206_6 (.step W22_206_7 (.step W22_206_8 (.step W22_206_9 (.step W22_206_10 (.step W22_206_11 (.step W22_206_12 (.step W22_206_13 (.step W22_206_14 (.step W22_206_15 (.step W22_206_16 (.step W22_206_17 (.step W22_206_18 (.step W22_206_19 (.step W22_206_20 (.step W22_206_21 (.step W22_206_22 (.nil _))))))))))))))))))))))))
private def R22_217 : RowInfo := ⟨2143861251406875,6645602345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2333828235087952,3,1864155749218717,[816381094011217]⟩,⟨3536379000,2247007000325363,1,570559268225893,[1446725008689643]⟩,⟨130977000,481225020643069,1,2078982489986675,[]⟩,⟨1178793000,3195199292954416,2,783247567919037,[656774066657787]⟩,⟨196465500,559719543176155,0,1187878565418686,[]⟩,⟨196465500,4010941167980076,1,1038953981590911,[]⟩,⟨1768189500,923415725728187,3,1283299130077501,[460200071028751]⟩,⟨1768189500,4245809930613263,3,432978393904024,[469828804059649]⟩,⟨589396500,2570060724401586,3,1799274032374025,[1623230661924650]⟩,⟨589396500,1804422675563350,3,1985750312145249,[626681201460249]⟩,⟨196465500,3289944655608625,0,1986354710826992,[]⟩,⟨196465500,695183242008109,0,12849502974516,[]⟩,⟨353637900,2076126050780608,1,1939999056100864,[994072490420304]⟩,⟨1768189500,3257777019265204,1,689526274923397,[1150119441961522]⟩,⟨589396500,1087276501527373,3,83882565065453,[490851127072328]⟩,⟨196465500,3228009925917454,1,139184195830173,[]⟩,⟨130977000,2145571270438950,1,650667337433828,[]⟩,⟨1746360,443365063580248,0,1016894640393675,[]⟩,⟨83160,1163998344127501,0,1287983721275999,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_217_0 : Correct (atWord R22_217 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_217_1 : Correct (atWord R22_217 1) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_217_2 : Correct (atWord R22_217 2) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_217_3 : Correct (atWord R22_217 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_217_4 : Correct (atWord R22_217 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_217_5 : Correct (atWord R22_217 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_217_6 : Correct (atWord R22_217 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_217_7 : Correct (atWord R22_217 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_217_8 : Correct (atWord R22_217 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_217_9 : Correct (atWord R22_217 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_217_10 : Correct (atWord R22_217 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_217_11 : Correct (atWord R22_217 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_217_12 : Correct (atWord R22_217 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_217_13 : Correct (atWord R22_217 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_217_14 : Correct (atWord R22_217 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_217_15 : Correct (atWord R22_217 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_217_16 : Correct (atWord R22_217 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_217_17 : Correct (atWord R22_217 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_217_18 : Correct (atWord R22_217 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_217_19 : Correct (atWord R22_217 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_217_20 : Correct (atWord R22_217 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_217_21 : Correct (atWord R22_217 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_217_22 : Correct (atWord R22_217 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_217 : wt ((2^6645602345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6645602345 (R22_217.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_217_0 (.step W22_217_1 (.step W22_217_2 (.step W22_217_3 (.step W22_217_4 (.step W22_217_5 (.step W22_217_6 (.step W22_217_7 (.step W22_217_8 (.step W22_217_9 (.step W22_217_10 (.step W22_217_11 (.step W22_217_12 (.step W22_217_13 (.step W22_217_14 (.step W22_217_15 (.step W22_217_16 (.step W22_217_17 (.step W22_217_18 (.step W22_217_19 (.step W22_217_20 (.step W22_217_21 (.step W22_217_22 (.nil _))))))))))))))))))))))))
private def R22_222 : RowInfo := ⟨2143861251406875,6798692345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2964921590480452,2,35841175508092,[213130092533092]⟩,⟨3536379000,4047479220121613,2,1470795378124018,[1428163439413393]⟩,⟨130977000,2578682348859319,1,983849902687925,[]⟩,⟨1178793000,262471347306916,0,1460744846502162,[1946803131357162]⟩,⟨196465500,1877590961789905,0,1846814274725561,[]⟩,⟨196465500,20203773586326,1,1187446535800911,[]⟩,⟨1768189500,3707651117165686,2,531555574389376,[320988301456876]⟩,⟨1768189500,2668076542132013,1,1787972951070274,[906025682051524]⟩,⟨589396500,1920405799732836,0,1474446570039650,[1298403199590275]⟩,⟨589396500,2231338768917101,3,55347107415249,[533873355078999]⟩,⟨196465500,2027757944823624,1,1355261355434492,[]⟩,⟨196465500,1567576997991858,1,449046380966391,[]⟩,⟨353637900,1389347987559358,3,1596610024490239,[844997530673989]⟩,⟨1768189500,696280459142704,0,1552639246269022,[1706966520249022]⟩,⟨589396500,1588438871986122,0,334463750294828,[1966495884534203]⟩,⟨196465500,4174649959006204,1,612504212374548,[]⟩,⟨130977000,4038851336616450,1,1597307370522578,[]⟩,⟨1746360,1222950973182748,1,1406687595194925,[]⟩,⟨83160,774205389326251,1,1093087243875374,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_222_0 : Correct (atWord R22_222 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_222_1 : Correct (atWord R22_222 1) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_222_2 : Correct (atWord R22_222 2) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_222_3 : Correct (atWord R22_222 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_222_4 : Correct (atWord R22_222 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_222_5 : Correct (atWord R22_222 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_222_6 : Correct (atWord R22_222 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_222_7 : Correct (atWord R22_222 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_222_8 : Correct (atWord R22_222 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_222_9 : Correct (atWord R22_222 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_222_10 : Correct (atWord R22_222 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_222_11 : Correct (atWord R22_222 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_222_12 : Correct (atWord R22_222 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_222_13 : Correct (atWord R22_222 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_222_14 : Correct (atWord R22_222 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_222_15 : Correct (atWord R22_222 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_222_16 : Correct (atWord R22_222 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_222_17 : Correct (atWord R22_222 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_222_18 : Correct (atWord R22_222 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_222_19 : Correct (atWord R22_222 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_222_20 : Correct (atWord R22_222 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_222_21 : Correct (atWord R22_222 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_222_22 : Correct (atWord R22_222 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_222 : wt ((2^6798692345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6798692345 (R22_222.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_222_0 (.step W22_222_1 (.step W22_222_2 (.step W22_222_3 (.step W22_222_4 (.step W22_222_5 (.step W22_222_6 (.step W22_222_7 (.step W22_222_8 (.step W22_222_9 (.step W22_222_10 (.step W22_222_11 (.step W22_222_12 (.step W22_222_13 (.step W22_222_14 (.step W22_222_15 (.step W22_222_16 (.step W22_222_17 (.step W22_222_18 (.step W22_222_19 (.step W22_222_20 (.step W22_222_21 (.step W22_222_22 (.nil _))))))))))))))))))))))))
private def R22_223 : RowInfo := ⟨2143861251406875,6829310345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3948684762121702,1,527722761328717,[]⟩,⟨3536379000,2692484662955362,0,793298099540893,[]⟩,⟨130977000,425540312814319,0,2051140136072300,[]⟩,⟨1178793000,2248559259865667,0,309927551374662,[]⟩,⟨196465500,1283620744949905,0,1549829166305561,[]⟩,⟨196465500,3509778797521326,0,788372796361536,[]⟩,⟨1768189500,4264498195453187,0,809979113533126,[]⟩,⟨1768189500,2352529864435763,1,1630199612222149,[]⟩,⟨589396500,1790474814799086,0,1409481077572775,[]⟩,⟨589396500,4031810988713350,1,955583217313374,[]⟩,⟨196465500,60231601541125,1,371498183793242,[]⟩,⟨196465500,26966748063109,1,1822602507408891,[]⟩,⟨353637900,2967081376040609,1,241615467323989,[]⟩,⟨1768189500,2756614648806454,1,438945089694022,[]⟩,⟨589396500,4261304847766122,1,1670896738184828,[]⟩,⟨196465500,3506433465061204,0,278395965402048,[]⟩,⟨130977000,2702418348726451,0,929090876577578,[]⟩,⟨1746360,3951501656791498,1,627101685592425,[]⟩,⟨83160,1553791298928751,1,1482880198676624,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_223_0 : Correct (atWord R22_223 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_223_1 : Correct (atWord R22_223 1) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_223_2 : Correct (atWord R22_223 2) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_223_3 : Correct (atWord R22_223 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_223_4 : Correct (atWord R22_223 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_223_5 : Correct (atWord R22_223 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_223_6 : Correct (atWord R22_223 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_223_7 : Correct (atWord R22_223 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_223_8 : Correct (atWord R22_223 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_223_9 : Correct (atWord R22_223 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_223_10 : Correct (atWord R22_223 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_223_11 : Correct (atWord R22_223 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_223_12 : Correct (atWord R22_223 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_223_13 : Correct (atWord R22_223 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_223_14 : Correct (atWord R22_223 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_223_15 : Correct (atWord R22_223 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_223_16 : Correct (atWord R22_223 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_223_17 : Correct (atWord R22_223 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_223_18 : Correct (atWord R22_223 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_223_19 : Correct (atWord R22_223 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_223_20 : Correct (atWord R22_223 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_223_21 : Correct (atWord R22_223 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_223_22 : Correct (atWord R22_223 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_223 : wt ((2^6829310345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6829310345 (R22_223.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_223_0 (.step W22_223_1 (.step W22_223_2 (.step W22_223_3 (.step W22_223_4 (.step W22_223_5 (.step W22_223_6 (.step W22_223_7 (.step W22_223_8 (.step W22_223_9 (.step W22_223_10 (.step W22_223_11 (.step W22_223_12 (.step W22_223_13 (.step W22_223_14 (.step W22_223_15 (.step W22_223_16 (.step W22_223_17 (.step W22_223_18 (.step W22_223_19 (.step W22_223_20 (.step W22_223_21 (.step W22_223_22 (.nil _))))))))))))))))))))))))
private def R23_16 : RowInfo := ⟨49308808782358125,491384345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,48997613395580408,1,14476742072430592,[7491870223777500]⟩,⟨3536379000,58485641353535418,0,30501450559241597,[11810455020270829]⟩,⟨707275800,30397779669453811,0,7763420402932654,[9146101533291459]⟩,⟨235758600,19726701551408170,0,17913667926870915,[]⟩,⟨1178793000,63741579763692709,0,9961190627226122,[39192481436458460]⟩,⟨196465500,81071067283248438,1,45318938591834172,[]⟩,⟨353637900,95996768202411470,1,16486809336028084,[]⟩,⟨353637900,22854274736889420,0,4525370426788355,[]⟩,⟨1768189500,66360172451471028,2,19420044433001122,[4673960721861585]⟩,⟨196465500,16428143343870959,1,12991278662336052,[]⟩,⟨117879300,45449166301477380,1,44249194377307139,[]⟩,⟨39293100,74433074161258380,0,44378411295948795,[]⟩,⟨1768189500,77603853195293439,0,47068189225007137,[29579095905790440]⟩,⟨1768189500,97184566428768078,1,19234883298414992,[31028939188316719]⟩,⟨353637900,39003687084672840,1,41851918271647594,[]⟩,⟨117879300,17451951755009020,0,47379837715433310,[]⟩,⟨392931000,14767784059037418,3,41551691859968147,[16551206160486272]⟩,⟨130977000,68174034072463348,0,27017941684864437,[]⟩,⟨1746360,27660711741878250,0,16336425293535149,[]⟩,⟨83160,76127997632321249,0,5987639740619250,[]⟩,⟨3960,42877225028137501,1,17262544547469374,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_16_0 : Correct (atWord R23_16 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_16_1 : Correct (atWord R23_16 1) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_16_2 : Correct (atWord R23_16 2) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_16_3 : Correct (atWord R23_16 3) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_16_4 : Correct (atWord R23_16 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_16_5 : Correct (atWord R23_16 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_16_6 : Correct (atWord R23_16 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_16_7 : Correct (atWord R23_16 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_16_8 : Correct (atWord R23_16 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_16_9 : Correct (atWord R23_16 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_16_10 : Correct (atWord R23_16 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_16_11 : Correct (atWord R23_16 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_16_12 : Correct (atWord R23_16 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_16_13 : Correct (atWord R23_16 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_16_14 : Correct (atWord R23_16 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_16_15 : Correct (atWord R23_16 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_16_16 : Correct (atWord R23_16 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_16_17 : Correct (atWord R23_16 17) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_16_18 : Correct (atWord R23_16 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_16_19 : Correct (atWord R23_16 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_16_20 : Correct (atWord R23_16 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_16_21 : Correct (atWord R23_16 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_16_22 : Correct (atWord R23_16 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_16_23 : Correct (atWord R23_16 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_16 : wt ((2^491384345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 491384345 (R23_16.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_16_0 (.step W23_16_1 (.step W23_16_2 (.step W23_16_3 (.step W23_16_4 (.step W23_16_5 (.step W23_16_6 (.step W23_16_7 (.step W23_16_8 (.step W23_16_9 (.step W23_16_10 (.step W23_16_11 (.step W23_16_12 (.step W23_16_13 (.step W23_16_14 (.step W23_16_15 (.step W23_16_16 (.step W23_16_17 (.step W23_16_18 (.step W23_16_19 (.step W23_16_20 (.step W23_16_21 (.step W23_16_22 (.step W23_16_23 (.nil _)))))))))))))))))))))))))
private def R23_31 : RowInfo := ⟨49308808782358125,950654345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,29452280947689158,5,8991798351298717,[7491870223777500,8881584767653125,9150261142522500]⟩,⟨3536379000,30810341562646669,8,10232216909576597,[16432285770057079,2886887265383329,28517369120665204]⟩,⟨707275800,3613435203825060,1,9378276929966404,[16625266735158904]⟩,⟨235758600,39717511661929420,1,34340656736352165,[]⟩,⟨1178793000,8279610766257709,9,3668818642577372,[46125227561137835,6923728763467835,28654436477842835]⟩,⟨196465500,24996566499697188,1,30144855708499797,[]⟩,⟨353637900,33295787187238971,1,17294237599544959,[]⟩,⟨353637900,70186276391326920,1,45342261265262105,[]⟩,⟨1768189500,95650328769393529,0,36208983843369247,[36609140661649710,47645201057016585,46699572388767210]⟩,⟨196465500,34859781635187209,1,15775514053773552,[]⟩,⟨117879300,622976499333630,0,21836099476235264,[]⟩,⟨39293100,57449238273489630,0,40174215854878170,[]⟩,⟨1768189500,5102363602260939,12,4385860674270262,[14349328314627315,7527017653857315,28673834176268565]⟩,⟨1768189500,44785256361914329,4,8042257024836242,[11929084403055469,15190753646477344,15824021236611094]⟩,⟨353637900,42344769554397840,0,645234478372594,[]⟩,⟨117879300,77257327963086520,0,103520768824560,[]⟩,⟨392931000,26572942118732418,0,11008629615898772,[]⟩,⟨130977000,78475705020782098,1,15017887147768812,[]⟩,⟨1746360,86519447916867001,1,13607874609926399,[]⟩,⟨83160,37538495106997499,0,38145558511722375,[]⟩,⟨3960,60028115039392500,0,19406405798876249,[]⟩,⟨11,0,1,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_31_0 : Correct (atWord R23_31 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_31_1 : Correct (atWord R23_31 1) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W23_31_2 : Correct (atWord R23_31 2) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_31_3 : Correct (atWord R23_31 3) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_31_4 : Correct (atWord R23_31 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_31_5 : Correct (atWord R23_31 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_31_6 : Correct (atWord R23_31 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_7 : Correct (atWord R23_31 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_8 : Correct (atWord R23_31 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_31_9 : Correct (atWord R23_31 9) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_31_10 : Correct (atWord R23_31 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_11 : Correct (atWord R23_31 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_12 : Correct (atWord R23_31 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_31_13 : Correct (atWord R23_31 13) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W23_31_14 : Correct (atWord R23_31 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_31_15 : Correct (atWord R23_31 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_16 : Correct (atWord R23_31 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_17 : Correct (atWord R23_31 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_18 : Correct (atWord R23_31 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_19 : Correct (atWord R23_31 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_20 : Correct (atWord R23_31 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_21 : Correct (atWord R23_31 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_22 : Correct (atWord R23_31 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_23 : Correct (atWord R23_31 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_31 : wt ((2^950654345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 950654345 (R23_31.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_31_0 (.step W23_31_1 (.step W23_31_2 (.step W23_31_3 (.step W23_31_4 (.step W23_31_5 (.step W23_31_6 (.step W23_31_7 (.step W23_31_8 (.step W23_31_9 (.step W23_31_10 (.step W23_31_11 (.step W23_31_12 (.step W23_31_13 (.step W23_31_14 (.step W23_31_15 (.step W23_31_16 (.step W23_31_17 (.step W23_31_18 (.step W23_31_19 (.step W23_31_20 (.step W23_31_21 (.step W23_31_22 (.step W23_31_23 (.nil _)))))))))))))))))))))))))
private def R23_61 : RowInfo := ⟨49308808782358125,1869194345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,80403788610995409,181,21604384674510592,[7491870223777500,8881584767653125,9150261142522500,28592960901945000,42816264132489375,21956542362129375,17437758904005000]⟩,⟨3536379000,69789637042771668,197,6139390884163472,[12812779761188329,24687450380338954,6828175421367079,35249158225688329,12382911981060829,35167067155645204,48697491759323329]⟩,⟨707275800,18648306317587560,2,21183434989661404,[12654238126502709]⟩,⟨235758600,6807849335138171,1,45756021841245915,[]⟩,⟨1178793000,34562792861427708,2,8234964684534872,[4369832691587372]⟩,⟨196465500,71493297536703439,1,31954608712934172,[]⟩,⟨353637900,19374610230051471,2,8189787869544334,[12069156883676209]⟩,⟨353637900,19067714604534420,3,34790009131713980,[32108958112989605]⟩,⟨1768189500,12735798812384779,39,39772805144409247,[35417127926896747,48241206502646122,43202119344596122,26532640268600497,8507324947152997,45759467947154872]⟩,⟨196465500,67435335715005959,0,8480817328207302,[]⟩,⟨117879300,9588214459762381,1,26318718456449639,[]⟩,⟨39293100,14906121492324631,0,6039489955854420,[]⟩,⟨1768189500,53046897042814689,73,4775653629071512,[4040024113963387,34430469677889637,39490306476320887,11039810571377137,39126721682083387,415840764789637]⟩,⟨1768189500,8590196273226828,28,43541258265664367,[8778390369836867,18956768918657492,15732124194195617,34663757164624367,48538983030107492,43538873003409992]⟩,⟨353637900,74753269510730340,3,44719680724828219,[4367010306183844]⟩,⟨117879300,38222347775132771,1,21319394451578310,[]⟩,⟨392931000,11593755712798668,1,31389232681221272,[47105841638155760]⟩,⟨130977000,13324596861144598,1,29607280598901312,[]⟩,⟨1746360,58454355171177001,0,14582356996929524,[]⟩,⟨83160,16099882592928749,1,23138529751874250,[]⟩,⟨3960,90042172559088751,0,10830960793248749,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_61_0 : Correct (atWord R23_61 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))









private theorem W23_61_1 : Correct (atWord R23_61 1) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))









private theorem W23_61_2 : Correct (atWord R23_61 2) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_61_3 : Correct (atWord R23_61 3) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_61_4 : Correct (atWord R23_61 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_61_5 : Correct (atWord R23_61 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_61_6 : Correct (atWord R23_61 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_61_7 : Correct (atWord R23_61 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_61_8 : Correct (atWord R23_61 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))








private theorem W23_61_9 : Correct (atWord R23_61 9) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_61_10 : Correct (atWord R23_61 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_61_11 : Correct (atWord R23_61 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_61_12 : Correct (atWord R23_61 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W23_61_13 : Correct (atWord R23_61 13) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W23_61_14 : Correct (atWord R23_61 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_61_15 : Correct (atWord R23_61 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_61_16 : Correct (atWord R23_61 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_61_17 : Correct (atWord R23_61 17) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_61_18 : Correct (atWord R23_61 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_61_19 : Correct (atWord R23_61 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_61_20 : Correct (atWord R23_61 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_61_21 : Correct (atWord R23_61 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_61_22 : Correct (atWord R23_61 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_61_23 : Correct (atWord R23_61 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_61 : wt ((2^1869194345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 1869194345 (R23_61.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_61_0 (.step W23_61_1 (.step W23_61_2 (.step W23_61_3 (.step W23_61_4 (.step W23_61_5 (.step W23_61_6 (.step W23_61_7 (.step W23_61_8 (.step W23_61_9 (.step W23_61_10 (.step W23_61_11 (.step W23_61_12 (.step W23_61_13 (.step W23_61_14 (.step W23_61_15 (.step W23_61_16 (.step W23_61_17 (.step W23_61_18 (.step W23_61_19 (.step W23_61_20 (.step W23_61_21 (.step W23_61_22 (.step W23_61_23 (.nil _)))))))))))))))))))))))))
private def R23_70 : RowInfo := ⟨49308808782358125,2144756345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,50668154630442908,53,43182208958151217,[7491870223777500,8881584767653125,9150261142522500,28592960901945000,42816264132489375,21956542362129375,17437758904005000,41769501282856875]⟩,⟨3536379000,21455310647416668,45,26993313966030347,[18158511712748329,6144442673365204,43413028464855829,47026473931468954,13134655536748954,31018556422403329,36892333699628329,21689166058806454]⟩,⟨707275800,53172825171412561,5,6287775645470779,[22722742242407029,47935913242622029]⟩,⟨235758600,90836073448721921,0,44892908869900290,[]⟩,⟨1178793000,9003511968031459,1,27613243008939872,[]⟩,⟨196465500,91873900602025938,1,27137881485747297,[]⟩,⟨353637900,32349147154150221,1,12533195080186834,[]⟩,⟨353637900,13165135574686921,0,25407135862569605,[]⟩,⟨1768189500,95483274645907278,49,38269318033032997,[43714149393380497,22542713839677997,35267048478999247,15534910472422372,23542196060915497]⟩,⟨196465500,79351863190358459,0,42309277334172927,[]⟩,⟨117879300,81310118143192381,0,12870861515806514,[]⟩,⟨39293100,26154432473732130,0,48109286720475045,[]⟩,⟨1768189500,76434474330889688,33,12181719770295262,[30740841517849012,20397923305044637,1875286338000262,1294986701345887,14374869052204012]⟩,⟨1768189500,27745735766316829,12,20961109241106242,[14680969399684367,4645799006668742,25309893940740617,38422474943064992,27796429363898117]⟩,⟨353637900,89621086501006591,0,9276364191828844,[]⟩,⟨117879300,81823474005044020,0,25969067555278935,[]⟩,⟨392931000,33255107058182419,0,27212879594065022,[]⟩,⟨130977000,10930154424508349,1,26266198129176312,[]⟩,⟨1746360,39744293340717000,0,48104551109837024,[]⟩,⟨83160,97566610146389999,1,20994668500467375,[]⟩,⟨3960,81466727553461251,1,34413434558724374,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_70_0 : Correct (atWord R23_70 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W23_70_1 : Correct (atWord R23_70 1) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))










private theorem W23_70_2 : Correct (atWord R23_70 2) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W23_70_3 : Correct (atWord R23_70 3) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_70_4 : Correct (atWord R23_70 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_5 : Correct (atWord R23_70 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_6 : Correct (atWord R23_70 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_7 : Correct (atWord R23_70 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_8 : Correct (atWord R23_70 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W23_70_9 : Correct (atWord R23_70 9) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_70_10 : Correct (atWord R23_70 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_11 : Correct (atWord R23_70 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_12 : Correct (atWord R23_70 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W23_70_13 : Correct (atWord R23_70 13) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W23_70_14 : Correct (atWord R23_70 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_70_15 : Correct (atWord R23_70 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_16 : Correct (atWord R23_70 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_17 : Correct (atWord R23_70 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_18 : Correct (atWord R23_70 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_19 : Correct (atWord R23_70 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_20 : Correct (atWord R23_70 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_21 : Correct (atWord R23_70 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_22 : Correct (atWord R23_70 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_23 : Correct (atWord R23_70 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_70 : wt ((2^2144756345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 2144756345 (R23_70.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_70_0 (.step W23_70_1 (.step W23_70_2 (.step W23_70_3 (.step W23_70_4 (.step W23_70_5 (.step W23_70_6 (.step W23_70_7 (.step W23_70_8 (.step W23_70_9 (.step W23_70_10 (.step W23_70_11 (.step W23_70_12 (.step W23_70_13 (.step W23_70_14 (.step W23_70_15 (.step W23_70_16 (.step W23_70_17 (.step W23_70_18 (.step W23_70_19 (.step W23_70_20 (.step W23_70_21 (.step W23_70_22 (.step W23_70_23 (.nil _)))))))))))))))))))))))))
private def R23_80 : RowInfo := ⟨49308808782358125,2450936345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,77656676358110409,565,11655383542440592,[7491870223777500,8881584767653125,9150261142522500,28592960901945000,42816264132489375,21956542362129375,17437758904005000,41769501282856875,46622351722196250]⟩,⟨3536379000,70179429997572918,238,34204483629853472,[31959038469640204,41996113730442079,39756399317434579,9374330654595829,42554742839605204,8067176012320204,39973554199485829,25382918344780204,13095564992935204]⟩,⟨707275800,8161019676506310,3,24515236674748279,[23186781474313279]⟩,⟨235758600,22696552635608171,0,8679287211936540,[]⟩,⟨1178793000,24910776837777709,0,1265095421302997,[]⟩,⟨196465500,68783308422370939,0,43462781664209172,[]⟩,⟨353637900,46288885680613971,2,32366231851859959,[40838038061939844]⟩,⟨353637900,16134986658886921,3,16172755147635230,[44593183991988235]⟩,⟨1768189500,52123448816587279,2,25164850124000497,[13152525580034872,17094893257098622,13587135564339247,8555760424552372]⟩,⟨196465500,18748339503402209,0,22726821747729177,[]⟩,⟨117879300,51425991608429881,0,47237607030783389,[]⟩,⟨39293100,87723157763053380,1,33872563085591295,[]⟩,⟨1768189500,62401927958044688,5,37323365354975887,[34443874588460887,9093927615808387,44167821933935887,7141881023364637]⟩,⟨1768189500,31402364913738078,6,14213978809189367,[32435110412417492,11374367869309367,27138208514451242,32594142190322492]⟩,⟨353637900,10381747260695340,3,16821642102624469,[17326240674234039]⟩,⟨117879300,10212939737271521,1,5170829181240810,[]⟩,⟨392931000,55417620774024919,0,16855523937917522,[]⟩,⟨130977000,40665788405060849,1,4688373845535687,[]⟩,⟨1746360,17526094917045750,0,26276145640967024,[]⟩,⟨83160,41826217609811249,0,1699917237805500,[]⟩,⟨3960,85754450056275000,0,47276602067165624,[]⟩,⟨11,0,1,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_80_0 : Correct (atWord R23_80 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W23_80_1 : Correct (atWord R23_80 1) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W23_80_2 : Correct (atWord R23_80 2) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_80_3 : Correct (atWord R23_80 3) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_80_4 : Correct (atWord R23_80 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_80_5 : Correct (atWord R23_80 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_80_6 : Correct (atWord R23_80 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_80_7 : Correct (atWord R23_80 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_80_8 : Correct (atWord R23_80 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W23_80_9 : Correct (atWord R23_80 9) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_80_10 : Correct (atWord R23_80 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_80_11 : Correct (atWord R23_80 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_80_12 : Correct (atWord R23_80 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W23_80_13 : Correct (atWord R23_80 13) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W23_80_14 : Correct (atWord R23_80 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_80_15 : Correct (atWord R23_80 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_80_16 : Correct (atWord R23_80 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_80_17 : Correct (atWord R23_80 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_80_18 : Correct (atWord R23_80 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_80_19 : Correct (atWord R23_80 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_80_20 : Correct (atWord R23_80 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_80_21 : Correct (atWord R23_80 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_80_22 : Correct (atWord R23_80 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_80_23 : Correct (atWord R23_80 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_80 : wt ((2^2450936345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 2450936345 (R23_80.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_80_0 (.step W23_80_1 (.step W23_80_2 (.step W23_80_3 (.step W23_80_4 (.step W23_80_5 (.step W23_80_6 (.step W23_80_7 (.step W23_80_8 (.step W23_80_9 (.step W23_80_10 (.step W23_80_11 (.step W23_80_12 (.step W23_80_13 (.step W23_80_14 (.step W23_80_15 (.step W23_80_16 (.step W23_80_17 (.step W23_80_18 (.step W23_80_19 (.step W23_80_20 (.step W23_80_21 (.step W23_80_22 (.step W23_80_23 (.nil _)))))))))))))))))))))))))
private def R23_82 : RowInfo := ⟨49308808782358125,2512172345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,6732920153559158,565,42653204233778092,[7491870223777500,8881584767653125,9150261142522500,28592960901945000,42816264132489375,21956542362129375,17437758904005000,41769501282856875,46622351722196250,40928944100859375]⟩,⟨3536379000,58485641353535418,1469,30501450559241597,[18854570560607704,11434489917096454,34308578734855204,37003226522293954,35575592791735204,24057967943809579,33300670044673954,14116045794096454,16223189415983329,12753423114463954]⟩,⟨707275800,16309548588780060,0,719304862595779,[29711173074915154]⟩,⟨235758600,5638470470734421,0,10869552386534040,[]⟩,⟨1178793000,77829810844366459,1,17005306167562997,[]⟩,⟨196465500,24718142960553438,1,17142476430486672,[]⟩,⟨353637900,39643843879716470,2,37619155957038709,[28635357462729334]⟩,⟨353637900,51030736898236921,3,18613601507462105,[37371163002806480]⟩,⟨1768189500,10007248128776029,16,40552391054011747,[1894933813989247,10431289886924872,41837844002791747,35887671183830497]⟩,⟨196465500,2339912263197209,0,5947163121999177,[]⟩,⟨117879300,45449166301477380,1,44249194377307139,[]⟩,⟨39293100,3991918757889631,1,9157833594264420,[]⟩,⟨1768189500,77603853195293438,15,47068189225007137,[9886918435982137,29558057742874012,2459975770202137,25462149899023387]⟩,⟨1768189500,69008104267420579,30,5146652217741242,[32555760612713117,32014832904499367,45941078191292492,17707763630769992]⟩,⟨353637900,10827224923325341,1,27763687190973844,[43151409308908219]⟩,⟨117879300,45628413916356520,0,12159260013748935,[]⟩,⟨392931000,679552978363668,0,34507576319631272,[]⟩,⟨130977000,96350496233810848,1,41106172765538187,[]⟩,⟨1746360,27660711741878250,0,16336425293535149,[]⟩,⟨83160,76127997632321249,0,5987639740619250,[]⟩,⟨3960,42877225028137501,1,17262544547469374,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_82_0 : Correct (atWord R23_82 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W23_82_1 : Correct (atWord R23_82 1) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))












private theorem W23_82_2 : Correct (atWord R23_82 2) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_82_3 : Correct (atWord R23_82 3) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_82_4 : Correct (atWord R23_82 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_82_5 : Correct (atWord R23_82 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_82_6 : Correct (atWord R23_82 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_82_7 : Correct (atWord R23_82 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_82_8 : Correct (atWord R23_82 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W23_82_9 : Correct (atWord R23_82 9) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_82_10 : Correct (atWord R23_82 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_82_11 : Correct (atWord R23_82 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_82_12 : Correct (atWord R23_82 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W23_82_13 : Correct (atWord R23_82 13) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W23_82_14 : Correct (atWord R23_82 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_82_15 : Correct (atWord R23_82 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_82_16 : Correct (atWord R23_82 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_82_17 : Correct (atWord R23_82 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_82_18 : Correct (atWord R23_82 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_82_19 : Correct (atWord R23_82 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_82_20 : Correct (atWord R23_82 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_82_21 : Correct (atWord R23_82 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_82_22 : Correct (atWord R23_82 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_82_23 : Correct (atWord R23_82 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_82 : wt ((2^2512172345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 2512172345 (R23_82.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_82_0 (.step W23_82_1 (.step W23_82_2 (.step W23_82_3 (.step W23_82_4 (.step W23_82_5 (.step W23_82_6 (.step W23_82_7 (.step W23_82_8 (.step W23_82_9 (.step W23_82_10 (.step W23_82_11 (.step W23_82_12 (.step W23_82_13 (.step W23_82_14 (.step W23_82_15 (.step W23_82_16 (.step W23_82_17 (.step W23_82_18 (.step W23_82_19 (.step W23_82_20 (.step W23_82_21 (.step W23_82_22 (.step W23_82_23 (.nil _)))))))))))))))))))))))))
private def R23_91 : RowInfo := ⟨49308808782358125,2787734345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,54176291223654158,565,49223999757570592,[7491870223777500,8881584767653125,9150261142522500,28592960901945000,42816264132489375,21956542362129375,17437758904005000,41769501282856875,46622351722196250,40928944100859375,19787139622222500]⟩,⟨3536379000,70179429997572919,3969,34204483629853472,[41351192523422704,44344152243887704,28016206750206454,18766484708378329,44902781353050829,45635792227450204,56899470910204,27730956858225829,1355372425707079,18099155066023954,23022436150084579]⟩,⟨707275800,55121789945418810,0,47995621809204529,[]⟩,⟨235758600,3912244528043171,1,48595941940512165,[]⟩,⟨1178793000,43695084945342709,0,10657249475085497,[48129877042972835]⟩,⟨196465500,92263693556827189,1,5894165449079172,[]⟩,⟨353637900,69769270815070221,1,44106424419088084,[]⟩,⟨353637900,53703602874016921,0,34957063255200230,[]⟩,⟨1768189500,75603833951043528,6,36905042691228622,[3760371526252372,14746854743652997]⟩,⟨196465500,65709109772314709,0,46207206882185427,[]⟩,⟨117879300,18553452420191130,1,30801337436664014,[]⟩,⟨39293100,92419234789944631,0,36220601599036920,[]⟩,⟨1768189500,62401927958044689,5,37323365354975887,[34443874588460887,9093927615808387]⟩,⟨1768189500,92451366263324329,1,44738479483982492,[27739033385526242,34854753003765617]⟩,⟨353637900,38558209422042840,0,30909873183298219,[]⟩,⟨117879300,80654095140640271,1,40391406882925185,[]⟩,⟨392931000,69505851854698669,3,23899639478254397,[736749137121272]⟩,⟨130977000,12489326243713348,1,39908951547220062,[]⟩,⟨1746360,17526094917045750,1,26276145640967024,[]⟩,⟨83160,41826217609811249,0,1699917237805500,[]⟩,⟨3960,85754450056275000,0,47276602067165624,[]⟩,⟨11,0,1,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_91_0 : Correct (atWord R23_91 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W23_91_1 : Correct (atWord R23_91 1) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))













private theorem W23_91_2 : Correct (atWord R23_91 2) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_91_3 : Correct (atWord R23_91 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_91_4 : Correct (atWord R23_91 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_91_5 : Correct (atWord R23_91 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_91_6 : Correct (atWord R23_91 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_91_7 : Correct (atWord R23_91 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_91_8 : Correct (atWord R23_91 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_91_9 : Correct (atWord R23_91 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_91_10 : Correct (atWord R23_91 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_91_11 : Correct (atWord R23_91 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_91_12 : Correct (atWord R23_91 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_91_13 : Correct (atWord R23_91 13) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W23_91_14 : Correct (atWord R23_91 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_91_15 : Correct (atWord R23_91 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_91_16 : Correct (atWord R23_91 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_91_17 : Correct (atWord R23_91 17) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_91_18 : Correct (atWord R23_91 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_91_19 : Correct (atWord R23_91 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_91_20 : Correct (atWord R23_91 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_91_21 : Correct (atWord R23_91 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_91_22 : Correct (atWord R23_91 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_91_23 : Correct (atWord R23_91 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_91 : wt ((2^2787734345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 2787734345 (R23_91.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_91_0 (.step W23_91_1 (.step W23_91_2 (.step W23_91_3 (.step W23_91_4 (.step W23_91_5 (.step W23_91_6 (.step W23_91_7 (.step W23_91_8 (.step W23_91_9 (.step W23_91_10 (.step W23_91_11 (.step W23_91_12 (.step W23_91_13 (.step W23_91_14 (.step W23_91_15 (.step W23_91_16 (.step W23_91_17 (.step W23_91_18 (.step W23_91_19 (.step W23_91_20 (.step W23_91_21 (.step W23_91_22 (.step W23_91_23 (.nil _)))))))))))))))))))))))))
private def R23_129 : RowInfo := ⟨49308808782358125,3951218345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,10092564192560408,7118,12175107482175592,[39303794988315592,9586377174248092,29669331485681842,40783980445065592,8055581351441842,32189627591509342,22203517736132467,44327296813924342,1402429893377467,49190471368521217,12608448358254967,365676836663092]⟩,⟨3536379000,83822183415616669,6773,30306554081840972,[39226733477021597,16040461618003472,12336681944749097,6892341194329097,16421626602829097,22067919707870972,20191832314869722,30652882197009722,35738093734755347,24947785272875972,23751260495034722,41921635484765972]⟩,⟨707275800,8420881646373811,3,26789028911088904,[40467602470502029]⟩,⟨235758600,48552818637424420,1,13031975207217165,[]⟩,⟨1178793000,88706890440248958,5,41738597228166122,[12453396111394247,40746756537996122,1938799291517372]⟩,⟨196465500,61117380311279688,1,1040315083339797,[]⟩,⟨353637900,3541591637410221,0,28143474841513084,[15790751523564334]⟩,⟨353637900,56413591988349420,3,23448890303925230,[14948787317096480]⟩,⟨1768189500,81487851411614778,3,35559328918700497,[3996463443278460]⟩,⟨196465500,84103624925078459,0,27534268190277927,[]⟩,⟨117879300,3611389152809880,1,23330305802973389,[]⟩,⟨39293100,2228569676645880,0,25427049064897545,[]⟩,⟨1768189500,93975157296945938,3,42390673767392137,[1746022776053565]⟩,⟨1768189500,13731750962748078,2,7522533085101242,[24207562479294844]⟩,⟨353637900,21295949995130341,3,13703298464214469,[34910072550253219]⟩,⟨117879300,88951116607124020,0,3806553839436435,[]⟩,⟨392931000,32809629395552419,0,16270834505715647,[]⟩,⟨130977000,45733096817477099,1,24372918062998812,[]⟩,⟨1746360,42862636979127000,1,26081249163566399,[]⟩,⟨83160,20387605095742498,1,36001697260315500,[]⟩,⟨3960,94329895061902501,0,23694128301689999,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_129_0 : Correct (atWord R23_129 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))














private theorem W23_129_1 : Correct (atWord R23_129 1) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))














private theorem W23_129_2 : Correct (atWord R23_129 2) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_129_3 : Correct (atWord R23_129 3) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_129_4 : Correct (atWord R23_129 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_129_5 : Correct (atWord R23_129 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_129_6 : Correct (atWord R23_129 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_129_7 : Correct (atWord R23_129 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_129_8 : Correct (atWord R23_129 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_129_9 : Correct (atWord R23_129 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_129_10 : Correct (atWord R23_129 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_129_11 : Correct (atWord R23_129 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_129_12 : Correct (atWord R23_129 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_129_13 : Correct (atWord R23_129 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_129_14 : Correct (atWord R23_129 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_129_15 : Correct (atWord R23_129 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_129_16 : Correct (atWord R23_129 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_129_17 : Correct (atWord R23_129 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_129_18 : Correct (atWord R23_129 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_129_19 : Correct (atWord R23_129 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_129_20 : Correct (atWord R23_129 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_129_21 : Correct (atWord R23_129 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_129_22 : Correct (atWord R23_129 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_129_23 : Correct (atWord R23_129 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_129 : wt ((2^3951218345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 3951218345 (R23_129.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_129_0 (.step W23_129_1 (.step W23_129_2 (.step W23_129_3 (.step W23_129_4 (.step W23_129_5 (.step W23_129_6 (.step W23_129_7 (.step W23_129_8 (.step W23_129_9 (.step W23_129_10 (.step W23_129_11 (.step W23_129_12 (.step W23_129_13 (.step W23_129_14 (.step W23_129_15 (.step W23_129_16 (.step W23_129_17 (.step W23_129_18 (.step W23_129_19 (.step W23_129_20 (.step W23_129_21 (.step W23_129_22 (.step W23_129_23 (.nil _)))))))))))))))))))))))))
private def R23_136 : RowInfo := ⟨49308808782358125,4165544345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,8403461388421658,2110,22049862337140592,[25596076077804967,23748854532026842,28824780083612467,44227151545809967,24361919960627467,37776659943660592,44941440099538717,19900271646379342,32715797262411217,1180972435500592,22483203213219967]⟩,⟨3536379000,21455310647416669,512,26993313966030347,[33769632109804097,4151776496565347,30462054343007222,16442268586959722,245218978577222,27330124597687847,40461065964534722,46634393343860972,38856437373165347,38785435168320347,20438020379224097]⟩,⟨707275800,39084594090738811,0,48552468887492029,[]⟩,⟨235758600,76747842368048171,0,37848793329563415,[]⟩,⟨1178793000,23091743048705208,2,34657358549276747,[37530076203607997,14370766596444872]⟩,⟨196465500,35520976279330939,0,48270228106757922,[]⟩,⟨353637900,74613840396171471,1,33665541701197459,[]⟩,⟨353637900,41341597736034421,1,39495366943243355,[]⟩,⟨1768189500,39130350323212279,1,10092855871685497,[15755217579782835,7496526712487835]⟩,⟨196465500,65263632109684709,0,35265161793836052,[]⟩,⟨117879300,81310118143192381,0,12870861515806514,[]⟩,⟨39293100,54330894635079630,1,12888709018790670,[]⟩,⟨1768189500,76434474330889689,7,12181719770295262,[32084907758084190,33838042102941690]⟩,⟨1768189500,98186891169685578,1,6872878160432492,[6861775990639219,35849780250943594]⟩,⟨353637900,61444624339659090,0,44496941893513219,[]⟩,⟨117879300,11382318601675270,1,40057298635952685,[]⟩,⟨392931000,19166875977508668,1,20168764053728147,[]⟩,⟨130977000,39106616585855848,0,40354429209850062,[]⟩,⟨1746360,39744293340717000,1,48104551109837024,[]⟩,⟨83160,97566610146389999,1,20994668500467375,[]⟩,⟨3960,81466727553461251,1,34413434558724374,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_136_0 : Correct (atWord R23_136 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W23_136_1 : Correct (atWord R23_136 1) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))













private theorem W23_136_2 : Correct (atWord R23_136 2) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_136_3 : Correct (atWord R23_136 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_4 : Correct (atWord R23_136 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_136_5 : Correct (atWord R23_136 5) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_136_6 : Correct (atWord R23_136 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_7 : Correct (atWord R23_136 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_8 : Correct (atWord R23_136 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_136_9 : Correct (atWord R23_136 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_136_10 : Correct (atWord R23_136 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_11 : Correct (atWord R23_136 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_12 : Correct (atWord R23_136 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_136_13 : Correct (atWord R23_136 13) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W23_136_14 : Correct (atWord R23_136 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_136_15 : Correct (atWord R23_136 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_16 : Correct (atWord R23_136 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_17 : Correct (atWord R23_136 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_18 : Correct (atWord R23_136 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_19 : Correct (atWord R23_136 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_20 : Correct (atWord R23_136 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_21 : Correct (atWord R23_136 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_22 : Correct (atWord R23_136 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_23 : Correct (atWord R23_136 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_136 : wt ((2^4165544345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 4165544345 (R23_136.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_136_0 (.step W23_136_1 (.step W23_136_2 (.step W23_136_3 (.step W23_136_4 (.step W23_136_5 (.step W23_136_6 (.step W23_136_7 (.step W23_136_8 (.step W23_136_9 (.step W23_136_10 (.step W23_136_11 (.step W23_136_12 (.step W23_136_13 (.step W23_136_14 (.step W23_136_15 (.step W23_136_16 (.step W23_136_17 (.step W23_136_18 (.step W23_136_19 (.step W23_136_20 (.step W23_136_21 (.step W23_136_22 (.step W23_136_23 (.nil _)))))))))))))))))))))))))
private def R23_143 : RowInfo := ⟨49308808782358125,4379870345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,28152971098351658,938,46931645951953717,[7600634664480592,25048164381364342,38699534938577467,30519432635299342,38524397318406217,36932108541591217,48384611200283092,36206610255564967,38302829614562467,23918894798906842]⟩,⟨3536379000,53418332941119169,1764,10816906341778472,[39031836999620972,24421010146230347,46443565489858472,19560612225369722,14082868874021597,24016884481877222,35003964597317222,34745708222422847,7673000989065347,48335362560950972]⟩,⟨707275800,31158804009780060,0,3856210070282029,[]⟩,⟨235758600,36339306053651920,1,4781357663924040,[]⟩,⟨1178793000,86108270741573958,3,19000674864759872,[36880421278939247]⟩,⟨196465500,57089519778333438,0,39759748593597297,[]⟩,⟨353637900,42780749087402720,1,26324441052440584,[]⟩,⟨353637900,9118713472464421,0,4089173548796480,[]⟩,⟨1768189500,69664131782643528,0,6064995338739247,[1787636699404710,49269338368688460,9734207175115335]⟩,⟨196465500,7834136768967209,1,25845165386139177,[]⟩,⟨117879300,60391229568858631,0,2411417228639639,[]⟩,⟨39293100,29254214542865880,0,15357397732531920,[]⟩,⟨1768189500,54606068862019689,14,18418407047115262,[45272902728859815,25587424559648565,8144738556736065]⟩,⟨1768189500,45434911286583079,13,38381142006866867,[32393214530121094,22791716265101719,34144290112269844]⟩,⟨353637900,32989738639167840,1,17406331534826344,[]⟩,⟨117879300,62445195680639020,0,18423789644483310,[]⟩,⟨392931000,52689070090416168,2,17635109847520022,[2435132725898147]⟩,⟨130977000,28192413851420848,0,43472772848260062,[]⟩,⟨1746360,19475059691052001,1,18675183022342649,[]⟩,⟨83160,50401662615438748,0,27426252254688000,[]⟩,⟨3960,30014057519696251,0,27981850804503749,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_143_0 : Correct (atWord R23_143 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W23_143_1 : Correct (atWord R23_143 1) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))












private theorem W23_143_2 : Correct (atWord R23_143 2) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_143_3 : Correct (atWord R23_143 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_143_4 : Correct (atWord R23_143 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_143_5 : Correct (atWord R23_143 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_143_6 : Correct (atWord R23_143 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_143_7 : Correct (atWord R23_143 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_143_8 : Correct (atWord R23_143 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_143_9 : Correct (atWord R23_143 9) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_143_10 : Correct (atWord R23_143 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_143_11 : Correct (atWord R23_143 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_143_12 : Correct (atWord R23_143 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_143_13 : Correct (atWord R23_143 13) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W23_143_14 : Correct (atWord R23_143 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_143_15 : Correct (atWord R23_143 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_143_16 : Correct (atWord R23_143 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_143_17 : Correct (atWord R23_143 17) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_143_18 : Correct (atWord R23_143 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_143_19 : Correct (atWord R23_143 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_143_20 : Correct (atWord R23_143 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_143_21 : Correct (atWord R23_143 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_143_22 : Correct (atWord R23_143 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_143_23 : Correct (atWord R23_143 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_143 : wt ((2^4379870345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 4379870345 (R23_143.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_143_0 (.step W23_143_1 (.step W23_143_2 (.step W23_143_3 (.step W23_143_4 (.step W23_143_5 (.step W23_143_6 (.step W23_143_7 (.step W23_143_8 (.step W23_143_9 (.step W23_143_10 (.step W23_143_11 (.step W23_143_12 (.step W23_143_13 (.step W23_143_14 (.step W23_143_15 (.step W23_143_16 (.step W23_143_17 (.step W23_143_18 (.step W23_143_19 (.step W23_143_20 (.step W23_143_21 (.step W23_143_22 (.step W23_143_23 (.nil _)))))))))))))))))))))))))
private def R23_185 : RowInfo := ⟨49308808782358125,5665826345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,95197359324166658,0,41864337539537467,[28259661268946842,24268578471761842,22912920269126842,19020540468662467,39888672660210592]⟩,⟨3536379000,30810341562646668,3,10232216909576597,[14864673801943472,28124043216842222,35139569800622222,12544339038947222,19929763196040347]⟩,⟨707275800,69358513580302560,0,42250816118205154,[]⟩,⟨235758600,72590050850168171,1,1468117548113415,[]⟩,⟨1178793000,74024689142735209,13,36541357830816122,[13252688372899085,23359998357587210,45090706071962210]⟩,⟨196465500,57869105687935939,0,46581125302619172,[]⟩,⟨353637900,66168326375477721,0,33730507193664334,[]⟩,⟨353637900,4441198014849420,1,12469722077023355,[]⟩,⟨1768189500,29905250392916028,52,3336444655130497,[14906593876640497,40287574067772997,2478036352503622,42467747492261122,11272998769314247]⟩,⟨196465500,1987242446948459,1,48648053242012302,[]⟩,⟨117879300,33495515687572381,0,38272369070354639,[]⟩,⟨39293100,24576699085250880,1,23737946260758795,[]⟩,⟨1768189500,5102363602260939,60,4385860674270262,[20801121170417137,4026619203392137,15518039756044012,6362295113762137,43024651230095887]⟩,⟨1768189500,11912717173675579,57,40914796213074992,[18402564039572492,23068156513346867,17393384644419992,7842289560443117,41931064367762492]⟩,⟨353637900,42344769554397840,0,645234478372594,[]⟩,⟨117879300,77257327963086520,0,103520768824560,[]⟩,⟨392931000,26572942118732418,0,11008629615898772,[]⟩,⟨130977000,78475705020782098,1,15017887147768812,[]⟩,⟨1746360,86519447916867001,1,13607874609926399,[]⟩,⟨83160,37538495106997499,0,38145558511722375,[]⟩,⟨3960,60028115039392500,0,19406405798876249,[]⟩,⟨11,0,1,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_185_0 : Correct (atWord R23_185 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W23_185_1 : Correct (atWord R23_185 1) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W23_185_2 : Correct (atWord R23_185 2) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_185_3 : Correct (atWord R23_185 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_4 : Correct (atWord R23_185 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_185_5 : Correct (atWord R23_185 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_185_6 : Correct (atWord R23_185 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_7 : Correct (atWord R23_185 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_8 : Correct (atWord R23_185 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W23_185_9 : Correct (atWord R23_185 9) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_185_10 : Correct (atWord R23_185 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_11 : Correct (atWord R23_185 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_12 : Correct (atWord R23_185 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W23_185_13 : Correct (atWord R23_185 13) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W23_185_14 : Correct (atWord R23_185 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_185_15 : Correct (atWord R23_185 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_16 : Correct (atWord R23_185 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_17 : Correct (atWord R23_185 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_18 : Correct (atWord R23_185 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_19 : Correct (atWord R23_185 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_20 : Correct (atWord R23_185 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_21 : Correct (atWord R23_185 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_22 : Correct (atWord R23_185 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_23 : Correct (atWord R23_185 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_185 : wt ((2^5665826345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 5665826345 (R23_185.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_185_0 (.step W23_185_1 (.step W23_185_2 (.step W23_185_3 (.step W23_185_4 (.step W23_185_5 (.step W23_185_6 (.step W23_185_7 (.step W23_185_8 (.step W23_185_9 (.step W23_185_10 (.step W23_185_11 (.step W23_185_12 (.step W23_185_13 (.step W23_185_14 (.step W23_185_15 (.step W23_185_16 (.step W23_185_17 (.step W23_185_18 (.step W23_185_19 (.step W23_185_20 (.step W23_185_21 (.step W23_185_22 (.step W23_185_23 (.nil _)))))))))))))))))))))))))
private def R24_11 : RowInfo := ⟨147926426347074375,338294345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,211299975147110362,3,138505147976333092,[106109487788493750]⟩,⟨10609137000,124399782793392284,3,30271073739395458,[22328897244450806]⟩,⟨10609137000,14125019301981650,3,114317256766557798,[29813229029447392]⟩,⟨424365480,80451292185093040,2,49926721313837975,[48551578287507700]⟩,⟨1178793000,53333403105983502,1,63999990481918202,[2927503261160270]⟩,⟨3536379000,20775181855109905,2,81744083447027718,[97003283934386751]⟩,⟨757795500,96280209011087350,3,140291092288886503,[145740725009201202]⟩,⟨212182740,124043508754754361,1,95994467836013650,[]⟩,⟨5304568500,85345419206741822,3,74028661144168332,[115369999998157180]⟩,⟨5304568500,279293839497774815,2,34276698942210848,[244288187372161]⟩,⟨1768189500,21088394689350301,1,70119474139104818,[119135504262093032]⟩,⟨70727580,161784891171882391,1,79644765659547075,[]⟩,⟨5304568500,86170688409791902,3,17404036215724852,[16567052431157445]⟩,⟨757795500,29259662559420254,2,136022329908144568,[40689667276539701]⟩,⟨5304568500,115045265501657000,2,141948587645061528,[111729276999855127]⟩,⟨212182740,219416227223572450,0,125254483247732375,[]⟩,⟨3536379000,39360908583767413,0,58799573686637642,[64183811682849350]⟩,⟨1178793000,84284599032486485,0,25291601073827658,[108871127980724331]⟩,⟨392931000,272696330271492451,2,110639316264576848,[120290124333145742]⟩,⟨5239080,194180995109540248,0,90985130564388300,[]⟩,⟨249480,251422463270632501,0,38192563117335374,[]⟩,⟨3960,98617617564716249,0,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_11_0 : Correct (atWord R24_11 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W24_11_1 : Correct (atWord R24_11 1) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_2 : Correct (atWord R24_11 2) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_3 : Correct (atWord R24_11 3) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_4 : Correct (atWord R24_11 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_5 : Correct (atWord R24_11 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_6 : Correct (atWord R24_11 6) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_7 : Correct (atWord R24_11 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_11_8 : Correct (atWord R24_11 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W24_11_9 : Correct (atWord R24_11 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_10 : Correct (atWord R24_11 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_11 : Correct (atWord R24_11 11) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_11_12 : Correct (atWord R24_11 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W24_11_13 : Correct (atWord R24_11 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_14 : Correct (atWord R24_11 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_15 : Correct (atWord R24_11 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_11_16 : Correct (atWord R24_11 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W24_11_17 : Correct (atWord R24_11 17) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_18 : Correct (atWord R24_11 18) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_19 : Correct (atWord R24_11 19) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_11_20 : Correct (atWord R24_11 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_11_21 : Correct (atWord R24_11 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_11_22 : Correct (atWord R24_11 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_11_23 : Correct (atWord R24_11 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_11_24 : Correct (atWord R24_11 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_11 : wt ((2^338294345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 338294345 (R24_11.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_11_0 (.step W24_11_1 (.step W24_11_2 (.step W24_11_3 (.step W24_11_4 (.step W24_11_5 (.step W24_11_6 (.step W24_11_7 (.step W24_11_8 (.step W24_11_9 (.step W24_11_10 (.step W24_11_11 (.step W24_11_12 (.step W24_11_13 (.step W24_11_14 (.step W24_11_15 (.step W24_11_16 (.step W24_11_17 (.step W24_11_18 (.step W24_11_19 (.step W24_11_20 (.step W24_11_21 (.step W24_11_22 (.step W24_11_23 (.step W24_11_24 (.nil _))))))))))))))))))))))))))
private def R24_40 : RowInfo := ⟨147926426347074375,1226216345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,214102772107824113,19,82022292668704342,[106109487788493750,107499202332369375,9150261142522500,127210578466661250]⟩,⟨10609137000,134775700018816035,31,61185367368989833,[23117763938691431,103790478864825806,135492039820437056,81187340897209556]⟩,⟨10609137000,201077145052371651,8,137045898345325923,[29794667460171142,52060053557342392,147206547330270517,48548683244424892]⟩,⟨424365480,237036690599538041,2,25314080453530475,[98231618455390825]⟩,⟨1178793000,35068818938153502,31,9846612118458827,[111371875291824452,141164558229472577,92982892782770702,97989510211365077]⟩,⟨3536379000,215560289840077404,22,95526048634643343,[116353719904877376,33496428328718001,66228590757954876,139580421931530501]⟩,⟨757795500,100252384836204850,1,20077088871253378,[61771229935069003]⟩,⟨212182740,102010926023845610,1,33525506436794275,[]⟩,⟨5304568500,46217631172406822,1,41601599618559582,[51369709133647180,42808023244524055,31452639755080930,47801866800592180]⟩,⟨5304568500,154170301006573565,16,48893934747257723,[78379214055746536,52011639756540286,36502124022836536,27088554338574661]⟩,⟨1768189500,81283563852229050,29,100217058720544193,[146615907575581157,84703143229559282,62576902680468032,78474502406243657]⟩,⟨70727580,197033311227481141,0,39384721899360825,[]⟩,⟨5304568500,172110754158829403,15,86100404107126102,[61755192834188070,38303548645914945,4590300711360570,41141710294538070]⟩,⟨757795500,56118253302154004,0,78704203983084568,[90874872454440193]⟩,⟨5304568500,70126267853132000,23,16583748753269028,[144759589526942002,119635390289820127,48948178340833252,33362778147963877]⟩,⟨212182740,224205112096844950,1,82627839404824250,[]⟩,⟨3536379000,295621934011674912,5,103319497595723267,[52796288931869975,67963525880311850,131854596228794975,48242118688747475]⟩,⟨1178793000,162967091194510235,4,90359182171722033,[33043935107571408,112765980111463908,36500603327652033,35734042856650158]⟩,⟨392931000,11590735262483701,2,76560275073381848,[73585317064529348]⟩,⟨5239080,102969443686047748,0,32516187344200800,[]⟩,⟨249480,45611783135572501,1,12466228100452874,[]⟩,⟨3960,98617617564716249,0,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_40_0 : Correct (atWord R24_40 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_40_1 : Correct (atWord R24_40 1) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_40_2 : Correct (atWord R24_40 2) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_40_3 : Correct (atWord R24_40 3) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_40_4 : Correct (atWord R24_40 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W24_40_5 : Correct (atWord R24_40 5) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_40_6 : Correct (atWord R24_40 6) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_40_7 : Correct (atWord R24_40 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_40_8 : Correct (atWord R24_40 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_40_9 : Correct (atWord R24_40 9) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_40_10 : Correct (atWord R24_40 10) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_40_11 : Correct (atWord R24_40 11) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_40_12 : Correct (atWord R24_40 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_40_13 : Correct (atWord R24_40 13) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_40_14 : Correct (atWord R24_40 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W24_40_15 : Correct (atWord R24_40 15) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_40_16 : Correct (atWord R24_40 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_40_17 : Correct (atWord R24_40 17) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_40_18 : Correct (atWord R24_40 18) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_40_19 : Correct (atWord R24_40 19) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_40_20 : Correct (atWord R24_40 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_40_21 : Correct (atWord R24_40 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_40_22 : Correct (atWord R24_40 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_40_23 : Correct (atWord R24_40 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_40_24 : Correct (atWord R24_40 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_40 : wt ((2^1226216345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 1226216345 (R24_40.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_40_0 (.step W24_40_1 (.step W24_40_2 (.step W24_40_3 (.step W24_40_4 (.step W24_40_5 (.step W24_40_6 (.step W24_40_7 (.step W24_40_8 (.step W24_40_9 (.step W24_40_10 (.step W24_40_11 (.step W24_40_12 (.step W24_40_13 (.step W24_40_14 (.step W24_40_15 (.step W24_40_16 (.step W24_40_17 (.step W24_40_18 (.step W24_40_19 (.step W24_40_20 (.step W24_40_21 (.step W24_40_22 (.step W24_40_23 (.step W24_40_24 (.nil _))))))))))))))))))))))))))
private def R24_83 : RowInfo := ⟨147926426347074375,2542790345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,230678253471515362,1219,96741617104770592,[106109487788493750,107499202332369375,9150261142522500,127210578466661250,92125072914847500,120574159926845625,116055376468721250,41769501282856875,95931160504554375,139546561665575625]⟩,⟨10609137000,286776390822027284,1427,98596210245271708,[7210499068945181,22342312880640806,118053445485400181,136027497323890181,67789898390217056,98391913080510806,11575006551280181,121858566967890806,121380808413664556,12422147962020806]⟩,⟨10609137000,85290075907124151,1604,124173450052246548,[25553348880548017,88858364647508017,81712050139022392,63602115927463642,73091159919233017,61880170725426142,27548533411262392,139857605123441767,38503713015195517,67370949461554267]⟩,⟨424365480,141426047257574290,1,86845682604299225,[]⟩,⟨1178793000,286540959492788502,0,96993179870452577,[]⟩,⟨3536379000,37313540080248654,1306,25697425017390843,[6877584313554876,280500108868626,50469818442418626,49399037602869876,23333709268474251,136128044287485501,58641587211662376,116675438392868001,35512926135812376,104211769209002376]⟩,⟨757795500,4567495217136100,2,88003151637690253,[144091789675237753]⟩,⟨212182740,244990694158799361,1,34267969207844275,[]⟩,⟨5304568500,161187991269499323,795,124813114683988332,[72019454953475305,2510856345785305,90079356314116555,29862110095096555,28288433484849055,7464481879524055,85504347065416555,16463033193144055,47058123243050305,128225970942849055]⟩,⟨5304568500,267600050853737315,958,79882474653957098,[81349065139946536,25273699214102161,139008390350927161,17195237914333411,145836619433719036,41896758971664661,51605231060612161,19901598144767161,54550438924954036,50986817242089661]⟩,⟨1768189500,78722067292106551,10,98936310440482943,[7695865582241693,41146042710377318,69558605071596068]⟩,⟨70727580,231112352418676140,1,62855826249178950,[]⟩,⟨5304568500,283127500000080653,1520,103019274502427977,[132084978821899320,99445357841882445,143829912637149945,34292491231601820,129635621238300570,60848666266001820,139032239064947445,78313718021966820,122626246301423070,46697679006581820]⟩,⟨757795500,192638595328972754,0,44059034928963943,[103700916824328943]⟩,⟨5304568500,83806144409728250,1027,132760610853317778,[22522375058197627,88052880166280752,85050430583139502,110504660060058877,56474778360405127,88116425856105127,39613619154999502,90882615112443877,27581867347931377,112480551333039502]⟩,⟨212182740,122190727354574950,0,140957570855439875,[]⟩,⟨3536379000,259538243338644913,1215,104572403521870142,[20165050144222475,27063107980094975,87278987611880600,34905631163761850,121243379644323725,145519237699274975,53729956427255600,110144800320616850,47557514225285600,42436543514598725]⟩,⟨1178793000,127050454644966485,1,40242945125847033,[]⟩,⟨392931000,259164946269106201,0,129599959280266223,[]⟩,⟨5239080,150913977126601498,1,82214789081360175,[]⟩,⟨249480,212832960745308750,0,70350481888438499,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_83_0 : Correct (atWord R24_83 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W24_83_1 : Correct (atWord R24_83 1) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))












private theorem W24_83_2 : Correct (atWord R24_83 2) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))












private theorem W24_83_3 : Correct (atWord R24_83 3) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_83_4 : Correct (atWord R24_83 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_83_5 : Correct (atWord R24_83 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W24_83_6 : Correct (atWord R24_83 6) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_83_7 : Correct (atWord R24_83 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_83_8 : Correct (atWord R24_83 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W24_83_9 : Correct (atWord R24_83 9) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))












private theorem W24_83_10 : Correct (atWord R24_83 10) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_83_11 : Correct (atWord R24_83 11) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_83_12 : Correct (atWord R24_83 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W24_83_13 : Correct (atWord R24_83 13) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_83_14 : Correct (atWord R24_83 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))












private theorem W24_83_15 : Correct (atWord R24_83 15) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_83_16 : Correct (atWord R24_83 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W24_83_17 : Correct (atWord R24_83 17) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_83_18 : Correct (atWord R24_83 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_83_19 : Correct (atWord R24_83 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_83_20 : Correct (atWord R24_83 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_83_21 : Correct (atWord R24_83 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_83_22 : Correct (atWord R24_83 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_83_23 : Correct (atWord R24_83 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_83_24 : Correct (atWord R24_83 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_83 : wt ((2^2542790345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 2542790345 (R24_83.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_83_0 (.step W24_83_1 (.step W24_83_2 (.step W24_83_3 (.step W24_83_4 (.step W24_83_5 (.step W24_83_6 (.step W24_83_7 (.step W24_83_8 (.step W24_83_9 (.step W24_83_10 (.step W24_83_11 (.step W24_83_12 (.step W24_83_13 (.step W24_83_14 (.step W24_83_15 (.step W24_83_16 (.step W24_83_17 (.step W24_83_18 (.step W24_83_19 (.step W24_83_20 (.step W24_83_21 (.step W24_83_22 (.step W24_83_23 (.step W24_83_24 (.nil _))))))))))))))))))))))))))
private def R24_117 : RowInfo := ⟨147926426347074375,3583802345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,148357693731346612,17603,49149753480465592,[106109487788493750,107499202332369375,9150261142522500,127210578466661250,92125072914847500,120574159926845625,116055376468721250,41769501282856875,95931160504554375,139546561665575625,69095948404580625,4656457207276875,18343662823550625,143204394605745000]⟩,⟨10609137000,167648239207054784,1986,77621636963109208,[88862842315168931,120226748458945181,102619500632198306,146932419273687056,101358496426315181,37936881947764556,35343096009518306,46090241182238306,28767858509815181,87642907454023931,101052898376057681,67285038263993306,45147620737641431,10771758415170806]⟩,⟨10609137000,233949684240610401,18637,5555741592370923,[144848554619006767,117805131933819892,15716390577315517,15676144056186142,44153673417559267,118084602493911142,50369982836411767,27309529816899892,139729231063224892,77329231378262392,55458479381886142,10701056741303017,13678816627839892,47317673496799267]⟩,⟨424365480,39801455470105540,1,74622889235888600,[]⟩,⟨1178793000,232304054067586002,26,108464229683175077,[62063066509466327,91855749447114452,43674084000412577,48680701429006952]⟩,⟨3536379000,215560289840077404,4348,95526048634643343,[147546070338458343,142254709536368343,58071860683463343,13802478828805218,49171466589298968,85800766130205843,40707984930028968,30730933171742718,71268958398514593,18101500002752718,39216524939520843,127963174609647093,128712718428585843]⟩,⟨757795500,34507306459727351,7,135130976030089003,[57536147808461202,84571955515061202]⟩,⟨212182740,134883465212084361,0,49961776030913650,[]⟩,⟨5304568500,276325405490078072,11511,8729060430320832,[18497169945408430,108553101621001555,47888909349200305,14929327612353430,102172759988962180,16726704948372805,77003148336894055,109642110959919055,114204600099884680,145451107231209055,5735418864462805,39425608521969055,100563836758164055,95503662350634055]⟩,⟨5304568500,154170301006573565,17114,48893934747257723,[144124292432224036,68447909350659661,3629584834597786,92833632715052161,79673905748525911,22286461031306536,30769869548021536,108096894560869036,54234892247257786,88035709517484661,139077604903325911,114573846711170911,4174995444724036,66768633704486536]⟩,⟨1768189500,179901181416945301,0,1599441155827943,[]⟩,⟨70727580,197033311227481141,1,39384721899360825,[]⟩,⟨5304568500,7748058217635652,20143,3919056136529227,[61755192834188070,38303548645914945,4590300711360570,41141710294538070,4177974500126820,24514394407742445,10818199289250570,139372000156191195,54134055672060570,117862735611724320,50810963655379320,86294722199424945,17468878460636820,3886500028088070]⟩,⟨757795500,286226027619825255,6,45831664794845818,[137154142805210951,106831571764189076]⟩,⟨5304568500,102998807041370750,20761,33020018347388403,[62578241556345127,136071659883939502,16075639152594502,99107856524441377,98061974323843252,147773309509972627,118258988178470752,106743476058999502,10059745951151377,107515331551642627,98423008495466377,95642741223926377,113410795093110127,27385760270398252]⟩,⟨212182740,125587494532128701,0,33319030622466125,[]⟩,⟨3536379000,295621934011674912,13555,103319497595723267,[36376749418315142,76286258700058892,142329239413645142,114875308081840142,56808890288933267,147368939509075142,70363434468758267,115022562108987017,36946795927950767,68984106962952017,112378673638013267,12786361507328267,93636584354368892]⟩,⟨1178793000,162967091194510235,4,90359182171722033,[33043935107571408,112765980111463908,36500603327652033,35734042856650158]⟩,⟨392931000,11590735262483701,2,76560275073381848,[73585317064529348]⟩,⟨5239080,102969443686047748,0,32516187344200800,[]⟩,⟨249480,45611783135572501,1,12466228100452874,[]⟩,⟨3960,98617617564716249,0,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_117_0 : Correct (atWord R24_117 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))
















private theorem W24_117_1 : Correct (atWord R24_117 1) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
















private theorem W24_117_2 : Correct (atWord R24_117 2) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
















private theorem W24_117_3 : Correct (atWord R24_117 3) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_117_4 : Correct (atWord R24_117 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_117_5 : Correct (atWord R24_117 5) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))















private theorem W24_117_6 : Correct (atWord R24_117 6) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_117_7 : Correct (atWord R24_117 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_117_8 : Correct (atWord R24_117 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))
















private theorem W24_117_9 : Correct (atWord R24_117 9) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
















private theorem W24_117_10 : Correct (atWord R24_117 10) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_117_11 : Correct (atWord R24_117 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_117_12 : Correct (atWord R24_117 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))
















private theorem W24_117_13 : Correct (atWord R24_117 13) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_117_14 : Correct (atWord R24_117 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
















private theorem W24_117_15 : Correct (atWord R24_117 15) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_117_16 : Correct (atWord R24_117 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))















private theorem W24_117_17 : Correct (atWord R24_117 17) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_117_18 : Correct (atWord R24_117 18) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_117_19 : Correct (atWord R24_117 19) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_117_20 : Correct (atWord R24_117 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_117_21 : Correct (atWord R24_117 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_117_22 : Correct (atWord R24_117 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_117_23 : Correct (atWord R24_117 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_117_24 : Correct (atWord R24_117 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_117 : wt ((2^3583802345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 3583802345 (R24_117.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_117_0 (.step W24_117_1 (.step W24_117_2 (.step W24_117_3 (.step W24_117_4 (.step W24_117_5 (.step W24_117_6 (.step W24_117_7 (.step W24_117_8 (.step W24_117_9 (.step W24_117_10 (.step W24_117_11 (.step W24_117_12 (.step W24_117_13 (.step W24_117_14 (.step W24_117_15 (.step W24_117_16 (.step W24_117_17 (.step W24_117_18 (.step W24_117_19 (.step W24_117_20 (.step W24_117_21 (.step W24_117_22 (.step W24_117_23 (.step W24_117_24 (.nil _))))))))))))))))))))))))))
private def R24_167 : RowInfo := ⟨147926426347074375,5114702345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,210409019821850363,246979,67312249017276217,[106109487788493750,107499202332369375,9150261142522500,127210578466661250,92125072914847500,120574159926845625,116055376468721250,41769501282856875,95931160504554375,139546561665575625,69095948404580625,4656457207276875,18343662823550625,143204394605745000,78065574648311250,95945072845936875,146838584541371250,133558369515821250,64077752607433125,4002189055837500]⟩,⟨10609137000,56018961579687284,774285,2512246886763583,[48528552277877681,70091949843793931,37171407364140806,113029712990616431,70518449073825806,30373042467692681,27166724743330181,92429198880396431,104814607834611431,34445449908291431,12328597235582681,33994863767038931,107718670767880181,121426553655535181,32747095549718306,11809405016205806,36669808288491431,129651940801307681,114567467607139556,106212234416040806]⟩,⟨10609137000,69698357715074150,1170642,135672342218883423,[6648390572687392,63521822585426767,37080756814279267,109012995161809267,92775704136696142,4385709892241767,34369910120284267,43773641764933642,77483008495320517,67760742416355517,91217342592581767,6339087961384267,29836662682815517,12329115411068017,39687823188066142,144106698812439892,75764446395718642,57105226221096142,138208532407684267,66042294912924892]⟩,⟨424365480,107514060189865540,0,12005435282459225,[]⟩,⟨1178793000,181296861696451002,0,63665882234945702,[76180736409880895]⟩,⟨3536379000,75903042605572405,187,141465932593362093,[52909909383497718,133066732744624593,136169663413285218,15640074187153968,33551906043334593,144603817597365843,132587752847466468]⟩,⟨757795500,24057142957198601,7,110611143016162753,[59373743166809952,68952394969096827]⟩,⟨212182740,193148231170233110,0,98388910272649900,[]⟩,⟨5304568500,236807824500941822,1857443,46854523723738332,[52529807213412805,2315959868384680,147768713624701555,113277802422564055,40956704515889680,103743341715432805,136762120621780930,80583974257949680,1842140486105305,50852069414800930,105308957246905930,17105321467278430,128164890271947805,117898195682429680,52678833269857180,76504413920088430,42622820681979055,32282170198072180,25262905595206555,123001231818127180]⟩,⟨5304568500,26708004786564814,1068039,43047040425238973,[132022149264109036,114536285863588411,48186631882235911,125752575826481536,112899114753013411,28254005553620911,95846731430554036,89869433531591536,53770853015351536,133817820137355286,62965890086062786,88383472462382161,120704527361021536,54972756429429661,122780903138115286,58466835415217161,91570397844139036,66373514737001536,126516259668652786,59501925881111536]⟩,⟨1768189500,293887778342396550,57,58592739618553568,[76453175711356157,143172086449746782,63161592112669907,53332856821563032,22913786015599907,91437833836399907]⟩,⟨70727580,121190739164723641,1,136526694706615200,[]⟩,⟨5304568500,240640067926744402,1132348,101070309728421727,[128576842228688070,102368805002891820,18121684713746820,114394943443258695,87537982119765570,95930032198114320,109797767454853695,4058160132328695,61233855920226195,23894791150708695,76286717487032445,131984024972914320,39269441575592445,80814923893506195,123160716386321820,67325503271754945,102686788057656195,57096862962628695,92207596925672445,48968223217716195]⟩,⟨757795500,284629732662067754,4,109349354858173318,[65552889322076576,55750133115949076]⟩,⟨5304568500,139546536946307000,504240,102746553333621528,[17065273690980127,76164195044842627,53866994199039502,21436969887973252,89607179518511377,44069821963563877,59882852804664502,8246508694578877,80009019768699502,126318201228483877,83536629935913877,120570928761930127,145076832278392627,51088884236169502,16583760699652627,76185972329231377,139414642408070752,84582569705280127,25041685241587627,145469766516228877]⟩,⟨212182740,124529485083382451,1,13495274635431125,[]⟩,⟨3536379000,190544890338823662,24,18623056988194517,[43560076728223892,42123690447120767,89790717577219517,70605965357983892,16214738281774517,75535666409987642,116136264303990767]⟩,⟨1178793000,56887722780741485,0,18024746702175783,[91664553261640581]⟩,⟨392931000,198357245320111201,1,41311855017783098,[131135462605542473]⟩,⟨5239080,136881430753756498,0,107356434666040800,[]⟩,⟨249480,187106625728426250,0,141097903184865374,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_167_0 : Correct (atWord R24_167 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






















private theorem W24_167_1 : Correct (atWord R24_167 1) := valid_of_gate _ 21 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






















private theorem W24_167_2 : Correct (atWord R24_167 2) := valid_of_gate _ 21 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






















private theorem W24_167_3 : Correct (atWord R24_167 3) := valid_of_gate _ 21 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_167_4 : Correct (atWord R24_167 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W24_167_5 : Correct (atWord R24_167 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))









private theorem W24_167_6 : Correct (atWord R24_167 6) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_167_7 : Correct (atWord R24_167 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_167_8 : Correct (atWord R24_167 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






















private theorem W24_167_9 : Correct (atWord R24_167 9) := valid_of_gate _ 21 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






















private theorem W24_167_10 : Correct (atWord R24_167 10) := valid_of_gate _ 21 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W24_167_11 : Correct (atWord R24_167 11) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_167_12 : Correct (atWord R24_167 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






















private theorem W24_167_13 : Correct (atWord R24_167 13) := valid_of_gate _ 21 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_167_14 : Correct (atWord R24_167 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






















private theorem W24_167_15 : Correct (atWord R24_167 15) := valid_of_gate _ 21 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_167_16 : Correct (atWord R24_167 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))









private theorem W24_167_17 : Correct (atWord R24_167 17) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_167_18 : Correct (atWord R24_167 18) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_167_19 : Correct (atWord R24_167 19) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_167_20 : Correct (atWord R24_167 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_167_21 : Correct (atWord R24_167 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_167_22 : Correct (atWord R24_167 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_167_23 : Correct (atWord R24_167 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_167_24 : Correct (atWord R24_167 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_167 : wt ((2^5114702345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 5114702345 (R24_167.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_167_0 (.step W24_167_1 (.step W24_167_2 (.step W24_167_3 (.step W24_167_4 (.step W24_167_5 (.step W24_167_6 (.step W24_167_7 (.step W24_167_8 (.step W24_167_9 (.step W24_167_10 (.step W24_167_11 (.step W24_167_12 (.step W24_167_13 (.step W24_167_14 (.step W24_167_15 (.step W24_167_16 (.step W24_167_17 (.step W24_167_18 (.step W24_167_19 (.step W24_167_20 (.step W24_167_21 (.step W24_167_22 (.step W24_167_23 (.step W24_167_24 (.nil _))))))))))))))))))))))))))
private def R24_208 : RowInfo := ⟨147926426347074375,6370040345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,44932629724081612,10732739,81047810281701217,[106109487788493750,107499202332369375,9150261142522500,127210578466661250,92125072914847500,120574159926845625,116055376468721250,41769501282856875,95931160504554375,139546561665575625,69095948404580625,4656457207276875,18343662823550625,143204394605745000,78065574648311250,95945072845936875,146838584541371250,133558369515821250,64077752607433125,4002189055837500,19752327246526875,17815471054445625,112567438756245000,120177121303614375,66975744686915625]⟩,⟨10609137000,110608536821138534,51705999,145575542083460458,[60732784077012056,64226493952498931,12317466103242056,3033853459558931,141831998233178306,89129690011662056,20076205279802681,28679489201115806,54234331556830181,143123438020735181,31557590067056,137772597590552681,87764983795911431,19087341450930806,14324738043040181,69034723094884556,17941184888755181,66208497015085181,36729526847185181,126073113541628306,36908577289133306,120204048687895181,19404857771927681,21202034071142681,118583086333633931]⟩,⟨10609137000,92714703617624150,34077057,76433093873731548,[56300588386656142,46408055712724267,45080793172343017,100780939187792392,49935602247111142,83133167546732392,90453691688473642,45954626154893017,143367298641369892,85255021459221142,125556245753644267,20770708073668642,40899357971460517,27373267309468642,144161615859439267,129443059084202392,13629593243471767,77968430087601142,20639552611916767,138970700599311142,50238645159756142,32515819513791142,144173256894497392,3133977022354267,11261307434991142]⟩,⟨424365480,92033711413473041,1,87875849699131100,[135699533889226100]⟩,⟨1178793000,56117638497421002,5,46097356914975077,[31854112512369452,10194125416252577]⟩,⟨3536379000,86928614755664905,4,5483876075554593,[25345979008266468,71507288239941468]⟩,⟨757795500,74915842774123600,0,20271985348654003,[12515061528916827]⟩,⟨212182740,165547177656449361,1,71725216007316775,[]⟩,⟨5304568500,133141460093085573,84619,136516184112663957,[28747363967482707,124014420875259582,106528126133409582,48316297005512082,72084104922744582,25666232034798957,45757602188083332,17897225584903332,100622965039702707,23971551851407707,124040375427007707,56361404019776457,51942001116290832,56702238311383332,62940312919464582,94468670605344582]⟩,⟨5304568500,45418066617024815,108899,58833655094689598,[139783237729551473,109211098373723348,121983817682076473,70938186129852098,18126250618572098,93684523560227723,121380681661405223,72393590416493348,10013656127575223,143092358508265223,84402273402167723,62573068511803973,147528038678436473,9315092233793348,47741911563696473,85926371136021473]⟩,⟨1768189500,215762133258660300,5,19529917076685443,[55083551944507943,46269035830622318]⟩,⟨70727580,144411262329312390,0,96684286255144575,[]⟩,⟨5304568500,228630732605010653,92638,62907723296451727,[127688729758367977,112438201974413602,120974431795000477,10665924478362352,35233756487494852,70736512297609852,58382992498859227,8980758359888602,133759726650458602,10011839698889227,116934575721278602,98248971108321727,26989815282833602,31782341256481102,61388443334877352,140580517733684227]⟩,⟨757795500,162921522917696504,1,125674255036635193,[39640938612431576]⟩,⟨5304568500,104428047875642000,71315,20871471256082778,[72590549477202153,128881680642165903,64928152711744653,37985108885605278,71474319930214653,2912093162550903,2290059552537153,22965519052802778,18572679281228403,30201534095989653,31151264622679653,46143937357465278,69368363127319653,24523545191847153,15760229182645278,32648646423649653]⟩,⟨212182740,164566790012253701,0,78535013379411125,[]⟩,⟨3536379000,247677400571121162,0,53620895858563892,[102446655257127017,45882408225561392]⟩,⟨1178793000,254178642618002734,3,901699044835158,[33628624539773283,87624334526783283]⟩,⟨392931000,57196510974229950,0,105794746683475598,[]⟩,⟨5239080,10588513398151499,1,37778392234017675,[]⟩,⟨249480,71338118152455001,1,89645233151100374,[]⟩,⟨3960,98617617564716249,0,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_208_0 : Correct (atWord R24_208 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



























private theorem W24_208_1 : Correct (atWord R24_208 1) := valid_of_gate _ 26 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



























private theorem W24_208_2 : Correct (atWord R24_208 2) := valid_of_gate _ 26 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



























private theorem W24_208_3 : Correct (atWord R24_208 3) := valid_of_gate _ 26 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_208_4 : Correct (atWord R24_208 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))




private theorem W24_208_5 : Correct (atWord R24_208 5) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_208_6 : Correct (atWord R24_208 6) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_208_7 : Correct (atWord R24_208 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_208_8 : Correct (atWord R24_208 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


















private theorem W24_208_9 : Correct (atWord R24_208 9) := valid_of_gate _ 17 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


















private theorem W24_208_10 : Correct (atWord R24_208 10) := valid_of_gate _ 17 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_208_11 : Correct (atWord R24_208 11) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_208_12 : Correct (atWord R24_208 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


















private theorem W24_208_13 : Correct (atWord R24_208 13) := valid_of_gate _ 17 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_208_14 : Correct (atWord R24_208 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


















private theorem W24_208_15 : Correct (atWord R24_208 15) := valid_of_gate _ 17 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_208_16 : Correct (atWord R24_208 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W24_208_17 : Correct (atWord R24_208 17) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_208_18 : Correct (atWord R24_208 18) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_208_19 : Correct (atWord R24_208 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_208_20 : Correct (atWord R24_208 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_208_21 : Correct (atWord R24_208 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_208_22 : Correct (atWord R24_208 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_208_23 : Correct (atWord R24_208 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_208_24 : Correct (atWord R24_208 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_208 : wt ((2^6370040345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 6370040345 (R24_208.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_208_0 (.step W24_208_1 (.step W24_208_2 (.step W24_208_3 (.step W24_208_4 (.step W24_208_5 (.step W24_208_6 (.step W24_208_7 (.step W24_208_8 (.step W24_208_9 (.step W24_208_10 (.step W24_208_11 (.step W24_208_12 (.step W24_208_13 (.step W24_208_14 (.step W24_208_15 (.step W24_208_16 (.step W24_208_17 (.step W24_208_18 (.step W24_208_19 (.step W24_208_20 (.step W24_208_21 (.step W24_208_22 (.step W24_208_23 (.step W24_208_24 (.nil _))))))))))))))))))))))))))
private def R24_369 : RowInfo := ⟨147926426347074375,11299538345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,113276327799234112,170939607903,38040654268629967,[117540809487709342,111099599546059342,130570022071376842,146891191212748717,94561774963404967,137378040680018092,42556278447540592,70805375386494967,25124115428424967,71687093331336217,144135728249762467,141999731199088717,17975140010685592,114693144494177467,99309888004965592,124048676836817467,125673346886711842,20215862532628717,41770546795209967,13399006435939342,139284493340004967,52208064358808092,133270498197210592,57101474183016217,20669907631230592,38921700800606842,1877283067172467,12784141119482467,19030009301552467,36669858437850592,41635422870649342,19518299736684967,111514278030293092,84013216061507467,27080423520274342,77301439602399967,59763020103394342,139590124332533092,115001650426926217]⟩,⟨10609137000,28492154343008534,1086054624835,117380518352836708,[2166822577657333,112121350616741083,10047236840504833,85858452388196083,104833594497972958,30415224214614208,41995942996244833,865052424952333,139046627396165458,101368256602475458,37461344753172958,132629848176689833,66292997933399833,106781653563425458,6179259903305458,124719515762454208,96095652819256708,78281838481961083,3629378209694833,111873426540341083,98461038173236708,4859861579435458,114877716852489208,20997868547519833,95542605750204208,118866011552253583,1545850403836708,6946901344871083,144553944603033583,25453175657523583,58060914679004833,105539310599688583,102741246415546708,136693419329079208,122772659909114833,20319448234949833,100601519750969833,54036171387789208,63676548228031708]⟩,⟨10609137000,122858692122254151,780615586128,142957758159811548,[3231141556893423,145206950755475298,108192170836469673,33119021201641548,136788240902797173,119456549577710298,31160753722974048,62940602391275298,6336909763904673,13709027379672798,42984749548724673,8761832614880298,128644298784376548,57078473366022798,74605818347405298,11877913073401548,8839956998731548,102058442386870923,82808473770022173,92625058573906548,13756820744887173,30530129685805923,144952865238164673,115600282623170298,22631816305974048,86592450158322798,110687029569085923,90473250649156548,32576805159382173,28847240164587798,146110151673235923,93839257568039673,13046788504469673,65566324672098423,105394430494837173,2208613790853423,45278803022703423,135110368233824673,81903287142271548]⟩,⟨424365480,169602509418921790,0,100933913684972975,[86992588258621450]⟩,⟨1178793000,173835110847398503,1,40640255547757577,[19965427390931327]⟩,⟨3536379000,164107619806312405,3993,89094464880422718,[128251319075796468,84370455748382718,32345525666580843,84549900125232093,113487304131505218,130821852409750218,27844817421587718,140067856993493343,103426877169617718,114575256316062093,32784941185300218]⟩,⟨757795500,183018422239003600,2,29302188801549628,[128283569104888077,961366710193077]⟩,⟨212182740,198029923889886860,0,10787584073388025,[]⟩,⟨5304568500,1521372355196823,2,44979805226837082,[140112571843398430,56515742155034680]⟩,⟨5304568500,267600050853737314,4,79882474653957098,[135353950949195911,1793314079645911]⟩,⟨1768189500,233692609179517801,6,28495155037114193,[74699107414750532,70670596856714282]⟩,⟨70727580,188847659176654890,0,41723479628168325,[]⟩,⟨5304568500,137549112166451902,1,30230080585613602,[89820285579878070,14915971357839945]⟩,⟨757795500,202030749382755255,0,48755111955855193,[9107157153000326,139574179967494076]⟩,⟨5304568500,205904147108900751,4,45883185855829653,[97659607488457627,106837188273845752]⟩,⟨212182740,94014265193227451,1,126869339774766125,[]⟩,⟨3536379000,217273550096623662,3930,83440056900859517,[3634141215010142,4954147971430142,103155047456119517,24248446090549517,107676870890496392,31015742500902017,44052410019673892,62985202643020142,55656857758410767,4083579988543892,92499232943149517]⟩,⟨1178793000,42521068160923984,0,145904678230900158,[11410426116102033]⟩,⟨392931000,47841480058999951,0,23938226175213098,[109515133368282617]⟩,⟨5239080,150913977126601498,1,82214789081360175,[]⟩,⟨249480,212832960745308750,0,70350481888438499,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_369_0 : Correct (atWord R24_369 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))









































private theorem W24_369_1 : Correct (atWord R24_369 1) := valid_of_gate _ 40 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))









































private theorem W24_369_2 : Correct (atWord R24_369 2) := valid_of_gate _ 40 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))









































private theorem W24_369_3 : Correct (atWord R24_369 3) := valid_of_gate _ 40 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_369_4 : Correct (atWord R24_369 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_369_5 : Correct (atWord R24_369 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))













private theorem W24_369_6 : Correct (atWord R24_369 6) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_369_7 : Correct (atWord R24_369 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_369_8 : Correct (atWord R24_369 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W24_369_9 : Correct (atWord R24_369 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_369_10 : Correct (atWord R24_369 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_369_11 : Correct (atWord R24_369 11) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_369_12 : Correct (atWord R24_369 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W24_369_13 : Correct (atWord R24_369 13) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_369_14 : Correct (atWord R24_369 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_369_15 : Correct (atWord R24_369 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_369_16 : Correct (atWord R24_369 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W24_369_17 : Correct (atWord R24_369 17) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_369_18 : Correct (atWord R24_369 18) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_369_19 : Correct (atWord R24_369 19) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_369_20 : Correct (atWord R24_369 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_369_21 : Correct (atWord R24_369 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_369_22 : Correct (atWord R24_369 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_369_23 : Correct (atWord R24_369 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_369_24 : Correct (atWord R24_369 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_369 : wt ((2^11299538345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 11299538345 (R24_369.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_369_0 (.step W24_369_1 (.step W24_369_2 (.step W24_369_3 (.step W24_369_4 (.step W24_369_5 (.step W24_369_6 (.step W24_369_7 (.step W24_369_8 (.step W24_369_9 (.step W24_369_10 (.step W24_369_11 (.step W24_369_12 (.step W24_369_13 (.step W24_369_14 (.step W24_369_15 (.step W24_369_16 (.step W24_369_17 (.step W24_369_18 (.step W24_369_19 (.step W24_369_20 (.step W24_369_21 (.step W24_369_22 (.step W24_369_23 (.step W24_369_24 (.nil _))))))))))))))))))))))))))
private def R24_423 : RowInfo := ⟨147926426347074375,12952910345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,166399539067861613,8725830765,122486513690929342,[78867779900642467,83452142109084967,9205201358616217,82491826608799342,137661738822857467,80329057509463717,23178000123135592,101042171737506217,77412056079621217,84466733778034342,122919854567008717,39929661748989967,11460029194721842,35593017023438092,119439909885058717,40354560970206217,110889056958178717,85366970692266217,93139689767231842,107951640329156842,88667093923671217,52124537297064967,73465121989133092,135115749851094967,110628553128576217,101316415922721217,2712553684603717,19132197811959967,126445810703211217,24641961546840592,9393977037803092,11165593562372467,48033711105518092]⟩,⟨10609137000,176000945381367285,16213799883,23913736262279833,[90621980963626708,133504278422981083,83801632359684208,84271438215076708,4016430974021083,33422198437366708,124019517627993583,2953228968530458,6990342780284833,74054907412473583,7391602525647958,52026233594574208,45411232497618583,96006662598562333,131386325456249833,129564085343555458,14573240557966708,139173066492699208,111379287858326083,43214181787492333,50015342362224208,80451852456963583,97671142133405458,126910182837802333,42502921543319833,11617264274081083,133184499711001708,31086222188634208,120915786129729208,112070738685144208,95063403031209208,120490654651707958,9274464324989833]⟩,⟨10609137000,28306058229036651,705054320,76386689950540923,[118582013824149048,45559166095927173,60915853889860923,58427720909808423,62866791260131548,1432811334674673,140080042236009048,91924492816139673,49102765376384673,13291392070957173,39810721202485923,102980358261125298,134658247229881548,73199196282445923,78782171434561548,43618196535789048,102139684965802173,41918957931820923,69527670952865298,50861527702344048,140133265162235298,133017834444620298,6715578053292798,100481884447664673,144414272327450298,6239416761436548,121294966410462798,141508285374205923,35834360567364048,142360517073494673,62081927559652173,135686315501345298,94402146642273423]⟩,⟨424365480,179959865075069290,0,22502002708178600,[]⟩,⟨1178793000,117203762985559753,19,147387840455471327,[26036657010091520,108542193394248395,90426636094209020,17794853326227770]⟩,⟨3536379000,263337769157144905,19,48667366996750218,[28102372045789593,122041160594532093,81960600341997093,106601044425417093]⟩,⟨757795500,123881262524871100,4,19028360207145253,[132694986139620253,79134383777574628]⟩,⟨212182740,31476962774095610,0,43279611091463650,[]⟩,⟨5304568500,193466560240898072,944,44478642856378332,[128502310261104055,27448324668427180,111954165706177180,28460711614739680,27499566790608430,100086712568011555,492359780191555,60695252778447805,126817186423096555]⟩,⟨5304568500,265261293124929815,866,59418344526891473,[65942962640659036,6804937784233411,97263421048640911,123989226745237786,50188852953202786,64467627211584661,55493879823986536,59317090502884036,38531804639550286]⟩,⟨1768189500,202954650458047800,28,13126175676379193,[6415117302180443,60997641051326693,131674896654566693,25412393558263568]⟩,⟨70727580,57543118116462390,1,33955462886057700,[]⟩,⟨5304568500,89103416355439403,424,134638907764519852,[123398164400614320,92596138778946195,121361133028249320,70626763089861195,109923234666923070,147716810478851820,59598003347235570,7148661416824320,55136380412978070]⟩,⟨757795500,176638522612845255,1,16764247308238318,[54048719010360193,30762635204182693]⟩,⟨5304568500,147101095641740751,433,80797497664455903,[30754431032214502,130892982055865752,6302972928648877,54420878491869502,54293793970445752,22232135710055752,22119340112133877,56543711951381377,13150247235647002]⟩,⟨212182740,233337404180759950,1,35741315413016750,[]⟩,⟨3536379000,247343292324148663,13,8432755455533267,[143625496696487642,92574035739968267,118189918569882017,138513466555144517]⟩,⟨1178793000,10279622328077734,23,1152280230064533,[11645628111726831,25406065357364331,6339161400081831,22612767414846831]⟩,⟨392931000,150245657756071201,1,42982396252645598,[105338780281126367]⟩,⟨5239080,31637332957418998,1,74029137030533925,[]⟩,⟨249480,264285630779073750,1,76782065642659124,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_423_0 : Correct (atWord R24_423 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



































private theorem W24_423_1 : Correct (atWord R24_423 1) := valid_of_gate _ 34 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



































private theorem W24_423_2 : Correct (atWord R24_423 2) := valid_of_gate _ 34 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



































private theorem W24_423_3 : Correct (atWord R24_423 3) := valid_of_gate _ 34 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_423_4 : Correct (atWord R24_423 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_423_5 : Correct (atWord R24_423 5) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_423_6 : Correct (atWord R24_423 6) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_423_7 : Correct (atWord R24_423 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_423_8 : Correct (atWord R24_423 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W24_423_9 : Correct (atWord R24_423 9) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W24_423_10 : Correct (atWord R24_423 10) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_423_11 : Correct (atWord R24_423 11) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_423_12 : Correct (atWord R24_423 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W24_423_13 : Correct (atWord R24_423 13) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_423_14 : Correct (atWord R24_423 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W24_423_15 : Correct (atWord R24_423 15) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_423_16 : Correct (atWord R24_423 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_423_17 : Correct (atWord R24_423 17) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_423_18 : Correct (atWord R24_423 18) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_423_19 : Correct (atWord R24_423 19) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_423_20 : Correct (atWord R24_423 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_423_21 : Correct (atWord R24_423 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_423_22 : Correct (atWord R24_423 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_423_23 : Correct (atWord R24_423 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_423_24 : Correct (atWord R24_423 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_423 : wt ((2^12952910345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 12952910345 (R24_423.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_423_0 (.step W24_423_1 (.step W24_423_2 (.step W24_423_3 (.step W24_423_4 (.step W24_423_5 (.step W24_423_6 (.step W24_423_7 (.step W24_423_8 (.step W24_423_9 (.step W24_423_10 (.step W24_423_11 (.step W24_423_12 (.step W24_423_13 (.step W24_423_14 (.step W24_423_15 (.step W24_423_16 (.step W24_423_17 (.step W24_423_18 (.step W24_423_19 (.step W24_423_20 (.step W24_423_21 (.step W24_423_22 (.step W24_423_23 (.step W24_423_24 (.nil _))))))))))))))))))))))))))
private def R24_436 : RowInfo := ⟨147926426347074375,13350944345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,256367465349845362,1888632516,103154639289714967,[60148437285544342,10217470529640592,54189164499608092,108793570273245592,51563899734971842,86723518125131842,81637662558684967,111418088962929967,77374932941068717,123631644950921842,75411518004446842,14166203593554967,121372361664036217,52400518003082467,138697538009168092,137403725931079342,89107055412499342,136782517587478717,138736184694339967,79738055029256842,120787889556221842,39836778436187467,19525201672350592,90057540432998092,14730205462830592,92397581885483092,92717603105139967,32570773967964967,1758469090001842,63194340933611842,16400969439587467]⟩,⟨10609137000,50246313534773535,3835125886,18920674126968583,[32951185222317958,30506130509069833,20924316436387333,874307456885458,119692130703611083,34860720056276083,85643473149346708,105765761189679208,117765788220944833,67836781704929833,58751464713031708,8443668933939208,19898355527412958,89482270997960458,62077425778732333,26872203322702333,72364686499571083,114885253094726083,143750664676106083,62416125203772958,57885447735354208,61370559240978583,110441501795465458,115485536948270458,113463800886423583,146587715266332958,44580848770822333,18436512726869833,5054470707376708,10603920236523583,43824191044121083]⟩,⟨10609137000,116547758568329151,225987796,94781205103304673,[90730379125135923,139601356834047798,105036704059507173,107755091261442798,92593144456045923,532575224776548,54344153749010298,12313922190303423,16044610495383423,126934599964797798,114558160677944673,89216954642785923,10332856217559048,25746544427712798,142197772866869673,2903394328334673,9665946831524673,118197726872570298,67402371270734673,74156297144037798,119938277789675298,137324118516710298,49305098757648423,138171150863090298,26520465069348423,126007942516439673,94668395283682173,126519818183634048,20539627483734048,6397022124963423,14935541597977173]⟩,⟨424365480,25713224389431791,0,67578773695551725,[]⟩,⟨1178793000,288656978390281002,11,136640691844522577,[69107182049803202,56635171745430077,71850546161760077]⟩,⟨3536379000,4236823629971154,7,137790741876664593,[84149030475426468,15460629810304593,100336553925484593]⟩,⟨757795500,142517078078226101,3,41209435492264003,[104035923177090253]⟩,⟨212182740,59746232781824361,1,12393159815783650,[]⟩,⟨5304568500,257541097382513072,808,147263332723612707,[9105015891625930,106205063107555930,10320293134070305,5537173558570930,99824721475516555,127084515080317180,67610994283111555,107294072446473430,76635983884754680,136058953177426555]⟩,⟨5304568500,154170301006573565,1322,48893934747257723,[141776253918778411,30879293135529661,142163857127889661,90485594201606536,42105289533395911,12894306977524036,28421831034575911,70528278345739036,44842738193475286,85687671004039036]⟩,⟨1768189500,250342336820314050,2,36820018857512318,[8976613862302943,21294444369427943,7442313488625443]⟩,⟨70727580,70239231501417390,0,123914108383403325,[]⟩,⟨5304568500,129846060916808153,368,64968057486115477,[82887539455198695,80568241887936195,89119687195403070,62274056915548695,46442667742148070,109043780891784945,31950545910261195,33710267051138070,138663442156103070,138995082232734945]⟩,⟨757795500,182912333028217754,3,142101243846116443,[69742525833429568]⟩,⟨5304568500,239185040821217000,349,101113135237311528,[123627242905931377,77370697047798877,112345218203865127,12230431526953252,39361011487702627,96116462214168877,31381563180982627,48042513222858877,106329325002422002,20637906554154502]⟩,⟨212182740,139675725612802450,0,40363146162803000,[]⟩,⟨3536379000,168827854285611163,7,39922457732691392,[57509096039325767,118550951942080142,78932199550613267]⟩,⟨1178793000,205231784436531485,1,111491528792732658,[75308628349592658,49368940248432033,57632949948662658]⟩,⟨392931000,265178894714611200,0,55427928452371223,[]⟩,⟨5239080,102969443686047748,1,32516187344200800,[]⟩,⟨249480,45611783135572501,1,12466228100452874,[]⟩,⟨3960,98617617564716249,0,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_436_0 : Correct (atWord R24_436 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

































private theorem W24_436_1 : Correct (atWord R24_436 1) := valid_of_gate _ 32 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))

































private theorem W24_436_2 : Correct (atWord R24_436 2) := valid_of_gate _ 32 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))

































private theorem W24_436_3 : Correct (atWord R24_436 3) := valid_of_gate _ 32 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_436_4 : Correct (atWord R24_436 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W24_436_5 : Correct (atWord R24_436 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_436_6 : Correct (atWord R24_436 6) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_436_7 : Correct (atWord R24_436 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_436_8 : Correct (atWord R24_436 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W24_436_9 : Correct (atWord R24_436 9) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))












private theorem W24_436_10 : Correct (atWord R24_436 10) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_436_11 : Correct (atWord R24_436 11) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_436_12 : Correct (atWord R24_436 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W24_436_13 : Correct (atWord R24_436 13) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_436_14 : Correct (atWord R24_436 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))












private theorem W24_436_15 : Correct (atWord R24_436 15) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_436_16 : Correct (atWord R24_436 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W24_436_17 : Correct (atWord R24_436 17) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_436_18 : Correct (atWord R24_436 18) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_436_19 : Correct (atWord R24_436 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_436_20 : Correct (atWord R24_436 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_436_21 : Correct (atWord R24_436 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_436_22 : Correct (atWord R24_436 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_436_23 : Correct (atWord R24_436 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_436_24 : Correct (atWord R24_436 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_436 : wt ((2^13350944345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 13350944345 (R24_436.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_436_0 (.step W24_436_1 (.step W24_436_2 (.step W24_436_3 (.step W24_436_4 (.step W24_436_5 (.step W24_436_6 (.step W24_436_7 (.step W24_436_8 (.step W24_436_9 (.step W24_436_10 (.step W24_436_11 (.step W24_436_12 (.step W24_436_13 (.step W24_436_14 (.step W24_436_15 (.step W24_436_16 (.step W24_436_17 (.step W24_436_18 (.step W24_436_19 (.step W24_436_20 (.step W24_436_21 (.step W24_436_22 (.step W24_436_23 (.step W24_436_24 (.nil _))))))))))))))))))))))))))
private def R24_535 : RowInfo := ⟨147926426347074375,16382126345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,45043999139739112,208608,145419332531736217,[144677823769586842,31349817150651217,96453857741629342,45396530410213717,72696246355982467,128988211367153092,18240622695653092,132550435583940592,119639626183089967,60234605087889967,96543864625457467,56430896835576217,57975321801004342,73532864624093092,33035804904114967,74006686068047467,110239402033509967,31120784482425592,75339144831308092]⟩,⟨10609137000,177040393260837284,306779,82317713990000458,[11818838601307333,136167863614122958,84321356299419208,127668387182949208,77427437461589833,98257759919307958,64511126528336083,63501067947657958,33236401736902333,46704435083919208,16486771471010458,71840708796971083,146692435253476708,47217577755939208,125474465641764208,5739856701691708,30099993257549833,30355866610683583,122618318055095458]⟩,⟨10609137000,243341838294392901,298292,10251818619262173,[69598032504125298,97336663592026548,20507317575464673,86622744640432173,50328451214024673,63929615087808423,33211807127999673,117975655295356548,79441650358415298,105802253343787173,72293467435923423,4687568158743423,137126935943622798,131408277532765923,57668386382827173,129697474054398423,115327679936577798,33668340388527798,46270024649724048]⟩,⟨424365480,194771997357516791,3,4181733832519850,[140496311697412075]⟩,⟨1178793000,204127591906238503,1,94375998602501327,[]⟩,⟨3536379000,173295596598056155,224,74393702013632718,[137486066525888001,75761121570739251,2831550894923001,12786342205466751,40930076942359251,62763441723107376,92776313110686126,50661217261884876]⟩,⟨757795500,227046464562268600,1,83474128734285253,[40638883314058378]⟩,⟨212182740,271069698991930610,0,118054892920836775,[]⟩,⟨5304568500,88482324414428073,279342,62733946239570207,[59708061520267707,4292299043447082,84198558294080832,85708578312517707,119583160700668332,61220917983455832,108876218511971457,142575286413474582,71861813446153332,42069081895751457,113655177416945832,66189754951550832,37881612389531457,97769710335086457,79200247605459582,99703033141247082,92014433764918332,294289422532707,67500161380187082]⟩,⟨5304568500,154170301006573565,898954,48893934747257723,[123411933627898973,73545043009408973,28433508529776473,99587968307743973,117523454092890848,109471138229678348,34261956263325848,120338123857047098,19368687042805223,36678881847523973,74462553054735848,46201764410151473,111861983314122098,63691209428567723,76391693741588348,37397148263265848,103703951487857723,19528544602542098,124052318680080848]⟩,⟨1768189500,292607030062335301,62,57952365478522943,[51241307104324193,105823830853470443,28574660109636068,70238583360407318,113808792361744193]⟩,⟨70727580,112503924743438640,0,145046455004413950,[]⟩,⟨5304568500,45316674432765652,676766,22703364244094227,[88403168385184852,139306073501785477,29317402708877977,112875205698032977,42806876752204852,69121655770576102,134865938701647352,87301299921025477,48534281318556727,131515872181221727,34465523426899852,122360449598170477,32725340189194852,45787045275411727,79068338070505477,127021291377383602,132833522277271102,97346483553602977,123561574105122352]⟩,⟨757795500,140647639786196504,2,120968897225105818,[27477832591408318]⟩,⟨5304568500,281449734063238251,701945,122245481858322153,[73815613049434653,19851022713473403,5512569458468403,620669932514028,142528007119699653,39970266222584028,106420463192299653,74724454979625903,145673024900350278,108605602718869653,5731195498855278,89633694171719028,44867091682669653,134166734906655903,20660483471575278,40305293750102778,101659381676429028,23885161907929653,60998723974444653]⟩,⟨212182740,266469805338866201,0,103760186025834875,[]⟩,⟨3536379000,211092547527632413,183,61054804353702017,[95060982173891225,4566486017279975,5060516502731225,90506811930768725,40862503893523100,37574431573243100,32152132143614975,94079762112022475]⟩,⟨1178793000,289761170920573984,0,5829795687679533,[]⟩,⟨392931000,180649508230568701,0,13163235210349973,[]⟩,⟨5239080,102969443686047748,0,32516187344200800,[]⟩,⟨249480,45611783135572501,1,12466228100452874,[]⟩,⟨3960,98617617564716249,0,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_535_0 : Correct (atWord R24_535 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





















private theorem W24_535_1 : Correct (atWord R24_535 1) := valid_of_gate _ 20 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





















private theorem W24_535_2 : Correct (atWord R24_535 2) := valid_of_gate _ 20 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





















private theorem W24_535_3 : Correct (atWord R24_535 3) := valid_of_gate _ 20 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_535_4 : Correct (atWord R24_535 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_535_5 : Correct (atWord R24_535 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W24_535_6 : Correct (atWord R24_535 6) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_535_7 : Correct (atWord R24_535 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_535_8 : Correct (atWord R24_535 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





















private theorem W24_535_9 : Correct (atWord R24_535 9) := valid_of_gate _ 20 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





















private theorem W24_535_10 : Correct (atWord R24_535 10) := valid_of_gate _ 20 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W24_535_11 : Correct (atWord R24_535 11) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_535_12 : Correct (atWord R24_535 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





















private theorem W24_535_13 : Correct (atWord R24_535 13) := valid_of_gate _ 20 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_535_14 : Correct (atWord R24_535 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))





















private theorem W24_535_15 : Correct (atWord R24_535 15) := valid_of_gate _ 20 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_535_16 : Correct (atWord R24_535 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W24_535_17 : Correct (atWord R24_535 17) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_535_18 : Correct (atWord R24_535 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_535_19 : Correct (atWord R24_535 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_535_20 : Correct (atWord R24_535 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_535_21 : Correct (atWord R24_535 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_535_22 : Correct (atWord R24_535 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_535_23 : Correct (atWord R24_535 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_535_24 : Correct (atWord R24_535 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_535 : wt ((2^16382126345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 16382126345 (R24_535.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_535_0 (.step W24_535_1 (.step W24_535_2 (.step W24_535_3 (.step W24_535_4 (.step W24_535_5 (.step W24_535_6 (.step W24_535_7 (.step W24_535_8 (.step W24_535_9 (.step W24_535_10 (.step W24_535_11 (.step W24_535_12 (.step W24_535_13 (.step W24_535_14 (.step W24_535_15 (.step W24_535_16 (.step W24_535_17 (.step W24_535_18 (.step W24_535_19 (.step W24_535_20 (.step W24_535_21 (.step W24_535_22 (.step W24_535_23 (.step W24_535_24 (.nil _))))))))))))))))))))))))))
private def R24_545 : RowInfo := ⟨147926426347074375,16688306345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,132060635906799113,510045,47432808322412467,[119888848001154967,741789414114967,139962176125159342,1312803379119967,132130391178534967,146770194733800592,44904316960986217,108373991601624967,34516269482207467,74035131844781842,33777918117818092,3465458905796842,20323178524131217,4335334362233092,108702042058748092,126396715350263092,15315536754767467,29608016586411217]⟩,⟨10609137000,188158773257311034,60757,49287401462913583,[96088363115482333,135601735751197333,89880546297656083,31853566578946708,128313979632429208,110248533671765458,135917483534069833,24345437559408583,70953510506242333,47363370793226083,60941729887629208,64536731286766708,12288112124150458,130262038697881708,86012569360456708,70714629953204833,119576037953712958,10188721592037958]⟩,⟨10609137000,282525311036556651,328903,74864641269888423,[97152682094718423,20760909542857173,40099053946546548,127040561739466548,12342199690179048,51363432687787173,125082294260799048,86420987525731548,86170219221055923,107630567917497798,66465134683180923,88595142072031548,74639412975127173,80558858500479048,6512701457482173,105799453611226548,32320342133187798,33965325496947798]⟩,⟨424365480,141426047257574291,3,86845682604299225,[39114408160259225]⟩,⟨1178793000,286540959492788503,0,96993179870452577,[]⟩,⟨3536379000,37313540080248655,1306,25697425017390843,[6877584313554876,280500108868626,50469818442418626,49399037602869876,23333709268474251,136128044287485501,58641587211662376,116675438392868001,35512926135812376,104211769209002376]⟩,⟨757795500,201802730346568601,0,38694342855332128,[]⟩,⟨212182740,146373076594083111,0,132885586772560525,[]⟩,⟨5304568500,62570373704783073,78834,75504305901630207,[48283415630735832,75253178386550832,71242582939258332,145031353719412707,106933451238903957,93286028908177707,7409400063350832,91336074426386457,136084843141978332,37076019760440207,55984381675637082,111118033384713957,122930722813308957,14372579576895207,46949520987975207,101141554760156457,53638389286271457,103106821643681457]⟩,⟨5304568500,267600050853737315,423449,79882474653957098,[122242554763495223,123828334178770223,85148383453358348,27671168146913348,103490907720045848,121164926873715848,123134749958010848,144895080009525848,146830983262813973,29077919228899598,105451092961435223,45032385545747723,14218848136408973,120406084352149598,4474893580757723,23364601890420848,115397740131895223,108401338297227098]⟩,⟨1768189500,78722067292106551,10,98936310440482943,[7695865582241693,41146042710377318,69558605071596068]⟩,⟨70727580,231112352418676140,1,62855826249178950,[]⟩,⟨5304568500,184509882435364403,265089,53710465720069852,[67651333934337352,139380319778890477,98914006710177352,59965452476082352,94333793063074852,145149843526096102,101250936742358602,48786043672806727,2362377743884852,27153448925506102,79560855983549227,31167459743954227,89152510788994852,129471880357384852,103643855792260477,86974705663874227,75023514766390477,141216752538019852]⟩,⟨757795500,94020977764256505,1,142676652493680193,[]⟩,⟨5304568500,281041379539160751,17643,83451802070959653,[25527690577270278,76918567453304028,5308392196429653,68101255036320903,103121795546220903,46197672714765903,45269373211694028,93202497194132778,29700340062340278,124633517788911528,107819826518230278,76566349401239028,73758174261152778,126918442104280278,123361646277066528,120649046362350903,100842672628274028,145881075976082778]⟩,⟨212182740,122190727354574950,1,140957570855439875,[]⟩,⟨3536379000,259538243338644913,1215,104572403521870142,[20165050144222475,27063107980094975,87278987611880600,34905631163761850,121243379644323725,145519237699274975,53729956427255600,110144800320616850,47557514225285600,42436543514598725]⟩,⟨1178793000,127050454644966485,1,40242945125847033,[]⟩,⟨392931000,259164946269106201,0,129599959280266223,[]⟩,⟨5239080,150913977126601498,1,82214789081360175,[]⟩,⟨249480,212832960745308750,0,70350481888438499,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_545_0 : Correct (atWord R24_545 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




















private theorem W24_545_1 : Correct (atWord R24_545 1) := valid_of_gate _ 19 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




















private theorem W24_545_2 : Correct (atWord R24_545 2) := valid_of_gate _ 19 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




















private theorem W24_545_3 : Correct (atWord R24_545 3) := valid_of_gate _ 19 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_545_4 : Correct (atWord R24_545 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_545_5 : Correct (atWord R24_545 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W24_545_6 : Correct (atWord R24_545 6) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_545_7 : Correct (atWord R24_545 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_545_8 : Correct (atWord R24_545 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




















private theorem W24_545_9 : Correct (atWord R24_545 9) := valid_of_gate _ 19 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




















private theorem W24_545_10 : Correct (atWord R24_545 10) := valid_of_gate _ 19 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_545_11 : Correct (atWord R24_545 11) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_545_12 : Correct (atWord R24_545 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




















private theorem W24_545_13 : Correct (atWord R24_545 13) := valid_of_gate _ 19 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_545_14 : Correct (atWord R24_545 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




















private theorem W24_545_15 : Correct (atWord R24_545 15) := valid_of_gate _ 19 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_545_16 : Correct (atWord R24_545 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W24_545_17 : Correct (atWord R24_545 17) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_545_18 : Correct (atWord R24_545 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_545_19 : Correct (atWord R24_545 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_545_20 : Correct (atWord R24_545 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_545_21 : Correct (atWord R24_545 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_545_22 : Correct (atWord R24_545 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_545_23 : Correct (atWord R24_545 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_545_24 : Correct (atWord R24_545 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_545 : wt ((2^16688306345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 16688306345 (R24_545.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_545_0 (.step W24_545_1 (.step W24_545_2 (.step W24_545_3 (.step W24_545_4 (.step W24_545_5 (.step W24_545_6 (.step W24_545_7 (.step W24_545_8 (.step W24_545_9 (.step W24_545_10 (.step W24_545_11 (.step W24_545_12 (.step W24_545_13 (.step W24_545_14 (.step W24_545_15 (.step W24_545_16 (.step W24_545_17 (.step W24_545_18 (.step W24_545_19 (.step W24_545_20 (.step W24_545_21 (.step W24_545_22 (.step W24_545_23 (.step W24_545_24 (.nil _))))))))))))))))))))))))))
private def R24_562 : RowInfo := ⟨147926426347074375,17208812345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,45879269757170363,54048,36500044018701217,[115693933344722467,136510387885245592,96871493050344967,48570558756452467,126404147056811842,122974262921648092,2119899779229967,128374082496784342,87899342720702467,114861303467893717,8756922733433092,69711699652733092,99738852672566842,95082846553819342,78474526492374967,64317546905844967]⟩,⟨10609137000,205773702500472284,32676,122410703626700458,[20672707146078583,114701408746139833,98688010919236708,59343250677072958,120276820135812958,9719074471595458,131249248861092958,67760948096557333,124782061407367333,61989887382911083,14315067865689208,144091617204774208,104093633764482958,19319539133735458,120546368998919833,27456892754904208]⟩,⟨10609137000,67433846263371651,29915,108813751476149673,[79036590481098423,50728563139362798,80479747907028423,128219221388508423,100194107074670298,117470461665151548,55513532613414048,109957057368016548,107256161918875923,50924973778554048,128590707050789673,77523165998748423,69386488869948423,1189588275234048,14735476646860923,10504356946959048]⟩,⟨424365480,58455832592736791,0,58223742780321725,[]⟩,⟨1178793000,130790831695774752,7,12686532217725077,[67271183157280895,96486454149324020]⟩,⟨3536379000,210047503765031155,4113,15590650546472718,[65903374612029876,5097227336055501,146247515907868626,37677406604918001,111761025300529251,38958229126316751,59783123722151751,95765830603172376,54111618550614876,8879549406182376,25965947295017376,138173838897094251]⟩,⟨757795500,120298879654554851,4,68689838805752128,[7002275453870577,144293804661395577]⟩,⟨212182740,207087969696696861,1,118221947044323025,[]⟩,⟨5304568500,23665324501763072,49836,23893862529017082,[60376278014212707,38956029666843957,51790058337748332,105671546069124582,64204718764976457,54538753044005832,58091764972151457,22881006935576457,20158562227158957,4147795864372707,32550400464371457,130255011308527707,51412996391917707,23096517136732707,14633828878023957,23192244584544582]⟩,⟨5304568500,178727257159052314,15648,41877661560835223,[129258827949917723,117981439856751473,40711986606015848,15392690070673973,39759759610041473,51002195009490848,33677266831123973,145479769441727723,121689337678133348,74683694940645848,67446279868313348,52048658732170223,8371953814390223,75969687504807098,140122841851592723,107559880127490848]⟩,⟨1768189500,277238050701600300,0,50267875798155443,[22424470802946068]⟩,⟨70727580,21125319196459891,0,137946654756248325,[]⟩,⟨5304568500,123999166594789403,110506,87770945341988602,[79966935149129227,16020130368932977,68658648789889852,27259967411329852,131763197508632977,5557561784057977,36387532906502977,137668118152129852,17128106103141727,129511222699386727,78400757903783602,71659523120093602,120762863266448602,63995944735412977,99114832888855477,131448225649769227]⟩,⟨757795500,295172704010977754,0,88894505515745818,[56234981545399076,122998698603802826]⟩,⟨5304568500,110553365736804501,86519,11070962678222778,[57277254824295903,12500641280078403,67990811642325903,61261316758022778,70861788144098403,57427422126897153,31997851179175278,41647738529348403,130972262033560278,85635660739510278,127012489149872778,94227682567590903,79781403491295903,133247937227481528,102433476918094653,10903768016522778]⟩,⟨212182740,143183862206013701,0,145022554526938625,[]⟩,⟨3536379000,213264251132953663,7579,132888077452789517,[40768392040859975,35722080047465600,123501890054482475,132687978111046850,65586514169488100,136721053862332475,16449044535907475,93077437371104975,6601411617239975,56608301657015600,13170722733980600,42937182747648725]⟩,⟨1178793000,48535016606428984,2,71732647403005158,[89242268471089956,112190682508471206]⟩,⟨392931000,251146348341766200,0,80569574037051848,[]⟩,⟨5239080,30467954093015249,1,137760285140538300,[]⟩,⟨249480,97064453169337500,0,18897811854673499,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_562_0 : Correct (atWord R24_562 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


















private theorem W24_562_1 : Correct (atWord R24_562 1) := valid_of_gate _ 17 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


















private theorem W24_562_2 : Correct (atWord R24_562 2) := valid_of_gate _ 17 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


















private theorem W24_562_3 : Correct (atWord R24_562 3) := valid_of_gate _ 17 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_562_4 : Correct (atWord R24_562 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W24_562_5 : Correct (atWord R24_562 5) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))














private theorem W24_562_6 : Correct (atWord R24_562 6) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_562_7 : Correct (atWord R24_562 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_562_8 : Correct (atWord R24_562 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


















private theorem W24_562_9 : Correct (atWord R24_562 9) := valid_of_gate _ 17 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


















private theorem W24_562_10 : Correct (atWord R24_562 10) := valid_of_gate _ 17 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_562_11 : Correct (atWord R24_562 11) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_562_12 : Correct (atWord R24_562 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


















private theorem W24_562_13 : Correct (atWord R24_562 13) := valid_of_gate _ 17 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_562_14 : Correct (atWord R24_562 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


















private theorem W24_562_15 : Correct (atWord R24_562 15) := valid_of_gate _ 17 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_562_16 : Correct (atWord R24_562 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))














private theorem W24_562_17 : Correct (atWord R24_562 17) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_562_18 : Correct (atWord R24_562 18) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_562_19 : Correct (atWord R24_562 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_562_20 : Correct (atWord R24_562 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_562_21 : Correct (atWord R24_562 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_562_22 : Correct (atWord R24_562 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_562_23 : Correct (atWord R24_562 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_562_24 : Correct (atWord R24_562 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_562 : wt ((2^17208812345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 17208812345 (R24_562.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_562_0 (.step W24_562_1 (.step W24_562_2 (.step W24_562_3 (.step W24_562_4 (.step W24_562_5 (.step W24_562_6 (.step W24_562_7 (.step W24_562_8 (.step W24_562_9 (.step W24_562_10 (.step W24_562_11 (.step W24_562_12 (.step W24_562_13 (.step W24_562_14 (.step W24_562_15 (.step W24_562_16 (.step W24_562_17 (.step W24_562_18 (.step W24_562_19 (.step W24_562_20 (.step W24_562_21 (.step W24_562_22 (.step W24_562_23 (.step W24_562_24 (.nil _))))))))))))))))))))))))))
private def R24_654 : RowInfo := ⟨147926426347074375,20025668345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,265017156632577862,28,23868896126213092,[128176588683000592,132760950891443092,58514010140974342,131800635391157467]⟩,⟨10609137000,274618562946083535,0,73222545044637958,[139930789745984833,34886660858264833,133110441142042333,133580246997434833]⟩,⟨10609137000,126923675793752900,22,125695498732899048,[19964396259432798,94867974878285298,110224662672219048,107736529692166548]⟩,⟨424365480,179959865075069290,2,22502002708178600,[23467005260380475]⟩,⟨1178793000,117203762985559753,19,147387840455471327,[26036657010091520,108542193394248395,90426636094209020,17794853326227770]⟩,⟨3536379000,263337769157144905,19,48667366996750218,[28102372045789593,122041160594532093,81960600341997093,106601044425417093]⟩,⟨757795500,222498880089587351,2,68337168989503378,[2408287057998702]⟩,⟨212182740,130094580338811861,0,92588419873821775,[]⟩,⟨5304568500,292084177805614323,10,93787451638736457,[137926514450385207,26770359436985832,38073058642599582,80316442437767082]⟩,⟨5304568500,265261293124929815,9,59418344526891473,[114641592144870848,6890447738395223,83979004588954598,77954459316274598]⟩,⟨1768189500,202954650458047800,28,13126175676379193,[6415117302180443,60997641051326693,131674896654566693,25412393558263568]⟩,⟨70727580,57543118116462390,1,33955462886057700,[]⟩,⟨5304568500,187721033920155652,2,36021290199803602,[91001788083859852,60437965646999227,100519582452572977,141200160413590477]⟩,⟨757795500,275256140177561504,2,66073056090596443,[22248748200585326]⟩,⟨5304568500,245718713206457001,24,130106306446814028,[64525547626671528,57725904821661528,135573485377152153,62078025806177778]⟩,⟨212182740,233337404180759950,1,35741315413016750,[]⟩,⟨3536379000,247343292324148663,13,8432755455533267,[143625496696487642,92574035739968267,118189918569882017,138513466555144517]⟩,⟨1178793000,10279622328077734,23,1152280230064533,[11645628111726831,25406065357364331,6339161400081831,22612767414846831]⟩,⟨392931000,150245657756071201,1,42982396252645598,[105338780281126367]⟩,⟨5239080,31637332957418998,1,74029137030533925,[]⟩,⟨249480,264285630779073750,1,76782065642659124,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_654_0 : Correct (atWord R24_654 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_654_1 : Correct (atWord R24_654 1) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_654_2 : Correct (atWord R24_654 2) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_654_3 : Correct (atWord R24_654 3) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_654_4 : Correct (atWord R24_654 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W24_654_5 : Correct (atWord R24_654 5) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_654_6 : Correct (atWord R24_654 6) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_654_7 : Correct (atWord R24_654 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_654_8 : Correct (atWord R24_654 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_654_9 : Correct (atWord R24_654 9) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_654_10 : Correct (atWord R24_654 10) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_654_11 : Correct (atWord R24_654 11) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_654_12 : Correct (atWord R24_654 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_654_13 : Correct (atWord R24_654 13) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_654_14 : Correct (atWord R24_654 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W24_654_15 : Correct (atWord R24_654 15) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_654_16 : Correct (atWord R24_654 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_654_17 : Correct (atWord R24_654 17) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_654_18 : Correct (atWord R24_654 18) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_654_19 : Correct (atWord R24_654 19) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_654_20 : Correct (atWord R24_654 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_654_21 : Correct (atWord R24_654 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_654_22 : Correct (atWord R24_654 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_654_23 : Correct (atWord R24_654 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_654_24 : Correct (atWord R24_654 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_654 : wt ((2^20025668345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 20025668345 (R24_654.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_654_0 (.step W24_654_1 (.step W24_654_2 (.step W24_654_3 (.step W24_654_4 (.step W24_654_5 (.step W24_654_6 (.step W24_654_7 (.step W24_654_8 (.step W24_654_9 (.step W24_654_10 (.step W24_654_11 (.step W24_654_12 (.step W24_654_13 (.step W24_654_14 (.step W24_654_15 (.step W24_654_16 (.step W24_654_17 (.step W24_654_18 (.step W24_654_19 (.step W24_654_20 (.step W24_654_21 (.step W24_654_22 (.step W24_654_23 (.step W24_654_24 (.nil _))))))))))))))))))))))))))

set_option maxRecDepth 8192 in
theorem finite_J22 (r : ℕ) (hr : r ∈ ([123968345, 246440345, 307676345, 399530345, 613856345, 889418345, 1624250345, 2114138345, 2665262345, 2940824345, 3093914345, 3155150345, 4104308345, 4196162345, 4349252345, 4624814345, 4716668345, 4747286345, 4900376345, 5084084345, 5237174345, 5757680345, 6002624345, 6125096345, 6308804345, 6645602345, 6798692345, 6829310345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c22_4
  · exact c22_8
  · exact c22_10
  · exact c22_13
  · exact c22_20
  · exact c22_29
  · exact c22_53
  · exact c22_69
  · exact c22_87
  · exact c22_96
  · exact c22_101
  · exact c22_103
  · exact c22_134
  · exact c22_137
  · exact c22_142
  · exact c22_151
  · exact c22_154
  · exact c22_155
  · exact c22_160
  · exact c22_166
  · exact c22_171
  · exact c22_188
  · exact c22_196
  · exact c22_200
  · exact c22_206
  · exact c22_217
  · exact c22_222
  · exact c22_223

set_option maxRecDepth 8192 in
theorem finite_J23 (r : ℕ) (hr : r ∈ ([491384345, 950654345, 1869194345, 2144756345, 2450936345, 2512172345, 2787734345, 3951218345, 4165544345, 4379870345, 5665826345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c23_16
  · exact c23_31
  · exact c23_61
  · exact c23_70
  · exact c23_80
  · exact c23_82
  · exact c23_91
  · exact c23_129
  · exact c23_136
  · exact c23_143
  · exact c23_185

set_option maxRecDepth 8192 in
theorem finite_J24 (r : ℕ) (hr : r ∈ ([338294345, 1226216345, 2542790345, 3583802345, 5114702345, 6370040345, 11299538345, 12952910345, 13350944345, 16382126345, 16688306345, 17208812345, 20025668345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c24_11
  · exact c24_40
  · exact c24_83
  · exact c24_117
  · exact c24_167
  · exact c24_208
  · exact c24_369
  · exact c24_423
  · exact c24_436
  · exact c24_535
  · exact c24_545
  · exact c24_562
  · exact c24_654

end PascalCertJ

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
  exact ⟨PascalCertJ.finite_J22, PascalCertJ.finite_J23, PascalCertJ.finite_J24⟩
