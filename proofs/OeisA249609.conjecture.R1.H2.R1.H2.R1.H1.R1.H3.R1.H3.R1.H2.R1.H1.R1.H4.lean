import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1

/- Binary parity by exact remainder cycles and high-to-low long division. -/
namespace ClassThree
private abbrev d22 : ℕ := 2143861251406875
private abbrev d23 : ℕ := 49308808782358125
private abbrev d24 : ℕ := 147926426347074375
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
    bitsParity h ((n >>> w) ^^^ (n % (1 <<< w)))

private theorem bitsParity_spec (h n : ℕ) : bitsParity h n = wt n % 2 := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    rw [bitsParity, ih, xorParity, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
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


private theorem sj3_0_0 : run d22 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d22 false 1 0]
  decide +kernel

private theorem tj3_0 : fullWord d22 93350255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d22 = 0 := by
    apply val_ret d22 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1 (0, 0) = (0, 0) := by
    exact sj3_0_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 93350255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj3_1_0 : run d22 true 93350255 (0, 0) = (1650697702541842, 0) := by
  rw [← smallRun_eq d22 true 93350255 24]
  decide +kernel

private theorem tj3_1 : fullWord d22 93350255 (0, 0) (true, 1237940039285380274899123993) = (953456070867101, 1) := by
  have ht : val true 3536379000 0 % d22 = 0 := by
    apply val_ret d22 3536379000 0 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 93350255 (0, 0) = (1650697702541842, 0) := by
    exact sj3_1_0
  unfold fullWord
  rw [run_forward d22 (by decide) true 93350255 3536379000 93350255 0 0 0 (1650697702541842, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj3_2_0 : run d22 false 93350255 (953456070867101, 1) = (1916273040754018, 1) := by
  rw [← smallRun_eq d22 false 93350255 24]
  decide +kernel

private theorem tj3_2 : fullWord d22 93350255 (953456070867101, 1) (false, 25024) = (325356021283931, 0) := by
  have ht : val false 3536379000 953456070867101 % d22 = 953456070867101 := by
    apply val_ret d22 3536379000 953456070867101 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 93350255 (953456070867101, 1) = (1916273040754018, 1) := by
    exact sj3_2_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 93350255 3536379000 93350255 0 953456070867101 1 (1916273040754018, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj3_3_0 : run d22 true 93350255 (325356021283931, 0) = (928165194859175, 0) := by
  rw [← smallRun_eq d22 true 93350255 24]
  decide +kernel

private theorem tj3_3 : fullWord d22 93350255 (325356021283931, 0) (true, 1237940039285380274897434459) = (1233656466600909, 0) := by
  have ht : val true 130977000 325356021283931 % d22 = 325356021283931 := by
    apply val_ret d22 130977000 325356021283931 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 93350255 (325356021283931, 0) = (928165194859175, 0) := by
    exact sj3_3_0
  unfold fullWord
  rw [run_forward d22 (by decide) true 93350255 130977000 93350255 0 325356021283931 0 (928165194859175, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj3_4_0 : run d22 false 93350255 (1233656466600909, 0) = (514104813413412, 1) := by
  rw [← smallRun_eq d22 false 93350255 24]
  decide +kernel

private theorem tj3_4 : fullWord d22 93350255 (1233656466600909, 0) (false, 79721795) = (1328456891971583, 0) := by
  have ht : val false 1178793000 1233656466600909 % d22 = 1233656466600909 := by
    apply val_ret d22 1178793000 1233656466600909 false 1429240834271251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 93350255 (1233656466600909, 0) = (514104813413412, 1) := by
    exact sj3_4_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 93350255 1178793000 93350255 0 1233656466600909 0 (514104813413412, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj3_5_0 : run d22 true 93350255 (1328456891971583, 0) = (426854225092436, 0) := by
  rw [← smallRun_eq d22 true 93350255 24]
  decide +kernel

private theorem tj3_5 : fullWord d22 93350255 (1328456891971583, 0) (true, 1237940039285380272106956538) = (1662696682668702, 0) := by
  have ht : val true 196465500 1328456891971583 % d22 = 1328456891971583 := by
    apply val_ret d22 196465500 1328456891971583 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 93350255 (1328456891971583, 0) = (426854225092436, 0) := by
    exact sj3_5_0
  unfold fullWord
  rw [run_forward d22 (by decide) true 93350255 196465500 93350255 0 1328456891971583 0 (426854225092436, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj3_6_0 : run d22 false 93350255 (1662696682668702, 0) = (686284165342161, 1) := by
  rw [← smallRun_eq d22 false 93350255 24]
  decide +kernel

private theorem tj3_6 : fullWord d22 93350255 (1662696682668702, 0) (false, 75289668849) = (1652800767741288, 0) := by
  have ht : val false 196465500 1662696682668702 % d22 = 1662696682668702 := by
    apply val_ret d22 196465500 1662696682668702 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 93350255 (1662696682668702, 0) = (686284165342161, 1) := by
    exact sj3_6_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 93350255 196465500 93350255 0 1662696682668702 0 (686284165342161, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj3_7_0 : run d22 true 93350255 (1652800767741288, 0) = (1728776792707501, 1) := by
  rw [← smallRun_eq d22 true 93350255 24]
  decide +kernel

private theorem tj3_7 : fullWord d22 93350255 (1652800767741288, 0) (true, 1237940039285378675180735494) = (907185525494093, 0) := by
  have ht : val true 1768189500 1652800767741288 % d22 = 1652800767741288 := by
    apply val_ret d22 1768189500 1652800767741288 true 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 93350255 (1652800767741288, 0) = (1728776792707501, 1) := by
    exact sj3_7_0
  unfold fullWord
  rw [run_forward d22 (by decide) true 93350255 1768189500 93350255 0 1652800767741288 0 (1728776792707501, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj3_8_0 : run d22 false 93350255 (907185525494093, 0) = (2038554136299649, 0) := by
  rw [← smallRun_eq d22 false 93350255 24]
  decide +kernel

private theorem tj3_8 : fullWord d22 93350255 (907185525494093, 0) (false, 27188611869880) = (1584619456295381, 0) := by
  have ht : val false 1768189500 907185525494093 % d22 = 907185525494093 := by
    apply val_ret d22 1768189500 907185525494093 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 93350255 (907185525494093, 0) = (2038554136299649, 0) := by
    exact sj3_8_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 93350255 1768189500 93350255 0 907185525494093 0 (2038554136299649, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj3_9_0 : run d22 true 93350255 (1584619456295381, 0) = (694860660437150, 0) := by
  rw [← smallRun_eq d22 true 93350255 24]
  decide +kernel

private theorem tj3_9 : fullWord d22 93350255 (1584619456295381, 0) (true, 1237940039285007173899321693) = (180616990263918, 1) := by
  have ht : val true 589396500 1584619456295381 % d22 = 1584619456295381 := by
    apply val_ret d22 589396500 1584619456295381 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 93350255 (1584619456295381, 0) = (694860660437150, 0) := by
    exact sj3_9_0
  unfold fullWord
  rw [run_forward d22 (by decide) true 93350255 589396500 93350255 0 1584619456295381 0 (694860660437150, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj3_10_0 : run d22 false 93350255 (180616990263918, 1) = (138874169158374, 1) := by
  rw [← smallRun_eq d22 false 93350255 24]
  decide +kernel

private theorem tj3_10 : fullWord d22 93350255 (180616990263918, 1) (false, 4154823851430524) = (1199196446201675, 1) := by
  have ht : val false 589396500 180616990263918 % d22 = 180616990263918 := by
    apply val_ret d22 589396500 180616990263918 false 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 93350255 (180616990263918, 1) = (138874169158374, 1) := by
    exact sj3_10_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 93350255 589396500 93350255 0 180616990263918 1 (138874169158374, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj3_11_0 : run d22 true 93350255 (1199196446201675, 1) = (269409552773867, 0) := by
  rw [← smallRun_eq d22 true 93350255 24]
  decide +kernel

private theorem tj3_11 : fullWord d22 93350255 (1199196446201675, 1) (true, 1237940039247779739812264479) = (2071888421158062, 0) := by
  have ht : val true 196465500 1199196446201675 % d22 = 1199196446201675 := by
    apply val_ret d22 196465500 1199196446201675 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 93350255 (1199196446201675, 1) = (269409552773867, 0) := by
    exact sj3_11_0
  unfold fullWord
  rw [run_forward d22 (by decide) true 93350255 196465500 93350255 0 1199196446201675 1 (269409552773867, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj3_12_0 : run d22 false 93350255 (2071888421158062, 0) = (1924691138428266, 1) := by
  rw [← smallRun_eq d22 false 93350255 24]
  decide +kernel

private theorem tj3_12 : fullWord d22 93350255 (2071888421158062, 0) (false, 276019109275035345) = (115572005050929, 1) := by
  have ht : val false 196465500 2071888421158062 % d22 = 2071888421158062 := by
    apply val_ret d22 196465500 2071888421158062 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 93350255 (2071888421158062, 0) = (1924691138428266, 1) := by
    exact sj3_12_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 93350255 196465500 93350255 0 2071888421158062 0 (1924691138428266, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj3_13_0 : run d22 true 93350255 (115572005050929, 1) = (343704098343364, 1) := by
  rw [← smallRun_eq d22 true 93350255 24]
  decide +kernel

private theorem tj3_13 : fullWord d22 93350255 (115572005050929, 1) (true, 1237940037650399577652540768) = (1585629319039679, 0) := by
  have ht : val true 353637900 115572005050929 % d22 = 115572005050929 := by
    apply val_ret d22 353637900 115572005050929 true 731435015185876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 93350255 (115572005050929, 1) = (343704098343364, 1) := by
    exact sj3_13_0
  unfold fullWord
  rw [run_forward d22 (by decide) true 93350255 353637900 93350255 0 115572005050929 1 (343704098343364, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj3_14_0 : run d22 false 93350255 (1585629319039679, 0) = (1051476875810272, 1) := by
  rw [← smallRun_eq d22 false 93350255 24]
  decide +kernel

private theorem tj3_14 : fullWord d22 93350255 (1585629319039679, 0) (false, 7744654310169576799) = (1990839110519477, 1) := by
  have ht : val false 1768189500 1585629319039679 % d22 = 1585629319039679 := by
    apply val_ret d22 1768189500 1585629319039679 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 93350255 (1585629319039679, 0) = (1051476875810272, 1) := by
    exact sj3_14_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 93350255 1768189500 93350255 0 1585629319039679 0 (1051476875810272, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj3_15_0 : run d22 true 93350255 (1990839110519477, 1) = (1364630845126703, 0) := by
  rw [← smallRun_eq d22 true 93350255 24]
  decide +kernel

private theorem tj3_15 : fullWord d22 93350255 (1990839110519477, 1) (true, 1237940010345796877563676464) = (1824386530824936, 0) := by
  have ht : val true 589396500 1990839110519477 % d22 = 1990839110519477 := by
    apply val_ret d22 589396500 1990839110519477 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 93350255 (1990839110519477, 1) = (1364630845126703, 0) := by
    exact sj3_15_0
  unfold fullWord
  rw [run_forward d22 (by decide) true 93350255 589396500 93350255 0 1990839110519477 1 (1364630845126703, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj3_16_0 : run d22 false 93350255 (1824386530824936, 0) = (890927751518298, 1) := by
  rw [← smallRun_eq d22 false 93350255 24]
  decide +kernel

private theorem tj3_16 : fullWord d22 93350255 (1824386530824936, 0) (false, 83637381699544802975) = (221887267239977, 0) := by
  have ht : val false 196465500 1824386530824936 % d22 = 1824386530824936 := by
    apply val_ret d22 196465500 1824386530824936 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 93350255 (1824386530824936, 0) = (890927751518298, 1) := by
    exact sj3_16_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 93350255 196465500 93350255 0 1824386530824936 0 (890927751518298, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj3_17_0 : run d22 true 93350255 (221887267239977, 0) = (10293197403203, 0) := by
  rw [← smallRun_eq d22 true 93350255 24]
  decide +kernel

private theorem tj3_17 : fullWord d22 93350255 (221887267239977, 0) (true, 1237939857620400754202048128) = (432411495188850, 1) := by
  have ht : val true 130977000 221887267239977 % d22 = 221887267239977 := by
    apply val_ret d22 130977000 221887267239977 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 93350255 (221887267239977, 0) = (10293197403203, 0) := by
    exact sj3_17_0
  unfold fullWord
  rw [run_forward d22 (by decide) true 93350255 130977000 93350255 0 221887267239977 0 (10293197403203, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj3_18_0 : run d22 false 953185 (627101685592425, 0) = (432411495188850, 1) := by
  rw [← smallRun_eq d22 false 953185 17]
  decide +kernel

private theorem tj3_18 : fullWord d22 93350255 (432411495188850, 1) (false, 284093315901811468799) = (1975750828395749, 0) := by
  have ht : val false 1746360 627101685592425 % d22 = 627101685592425 := by
    apply val_ret d22 1746360 627101685592425 false 1714030304211226 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 953185 (627101685592425, 0) = (432411495188850, 1) := by
    exact sj3_18_0
  unfold fullWord
  rw [run_backward d22 (by decide) false 93350255 1746360 953185 0 627101685592425 0 (432411495188850, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj3_19_0 : run d22 true 44735 (1975750828395749, 0) = (1482880198676624, 1) := by
  rw [← smallRun_eq d22 true 44735 13]
  decide +kernel

private theorem tj3_19 : fullWord d22 93350255 (1975750828395749, 0) (true, 1237939740653477411682740224) = (776895649464375, 1) := by
  have ht : val true 83160 1975750828395749 % d22 = 1975750828395749 := by
    apply val_ret d22 83160 1975750828395749 true 1612949955967351 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 44735 (1975750828395749, 0) = (1482880198676624, 1) := by
    exact sj3_19_0
  unfold fullWord
  rw [run_forward d22 (by decide) true 93350255 83160 44735 0 1975750828395749 0 (1482880198676624, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj3_20_0 : run d22 false 2785 (21501586181250, 1) = (776895649464375, 1) := by
  rw [← smallRun_eq d22 false 2785 9]
  decide +kernel

private theorem tj3_20 : fullWord d22 93350255 (776895649464375, 1) (false, 186244810780170239999) = (1559171819204999, 1) := by
  have ht : val false 3960 21501586181250 % d22 = 21501586181250 := by
    apply val_ret d22 3960 21501586181250 false 54120778311601 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 2785 (21501586181250, 1) = (776895649464375, 1) := by
    exact sj3_20_0
  unfold fullWord
  rw [run_backward d22 (by decide) false 93350255 3960 2785 0 21501586181250 1 (776895649464375, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj3_21_0 : run d22 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
  rw [← smallRun_eq d22 true 5 0]
  decide +kernel

private theorem tj3_21 : fullWord d22 93350255 (1559171819204999, 1) (true, 1237939988194438103189684224) = (0, 0) := by
  have ht : val true 10 584689432201874 % d22 = 584689432201874 := by
    apply val_ret d22 10 584689432201874 true 1024 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
    exact sj3_21_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 93350255 10 5 0 584689432201874 0 (1559171819204999, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj3_22_0 : run d22 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d22 false 1 0]
  decide +kernel

private theorem tj3_22 : fullWord d22 93350255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d22 = 0 := by
    apply val_ret d22 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1 (0, 0) = (0, 0) := by
    exact sj3_22_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 93350255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c3 : wt ((2^93350345).descFactorial 22/d22)%2=0 := by
  have hf := falling22 (2^(93350345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 93350345-90+90=93350345 by decide] at hf
  rw [← fullEval d22 22 93350345 word22 (by decide) (by decide) (by dsimp only [word22]; decide) hf]
  rw [show 93350345-90=93350255 by decide]
  simp only [word22, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj3_0, tj3_1, tj3_2, tj3_3, tj3_4, tj3_5, tj3_6, tj3_7, tj3_8, tj3_9, tj3_10, tj3_11, tj3_12, tj3_13, tj3_14, tj3_15, tj3_16, tj3_17, tj3_18, tj3_19, tj3_20, tj3_21, tj3_22]

private theorem sj24_0_0 : run d22 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d22 false 1 0]
  decide +kernel

private theorem tj24_0 : fullWord d22 736328255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d22 = 0 := by
    apply val_ret d22 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1 (0, 0) = (0, 0) := by
    exact sj24_0_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 736328255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj24_1_0 : run d22 true 250000000 (0, 0) = (1060286469556875, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj24_1_1 : run d22 true 250000000 (1060286469556875, 0) = (306139762025625, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj24_1_2 : run d22 true 236328255 (306139762025625, 0) = (1260904747740592, 1) := by
  rw [← smallRun_eq d22 true 236328255 25]
  decide +kernel

private theorem tj24_1 : fullWord d22 736328255 (0, 0) (true, 1237940039285380274899123993) = (563663116065851, 1) := by
  have ht : val true 3536379000 0 % d22 = 0 := by
    apply val_ret d22 3536379000 0 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 736328255 (0, 0) = (1260904747740592, 1) := by
    exact (joinRun d22 true 736328255 500000000 236328255 (0, 0) (306139762025625, 0) (1260904747740592, 1) (by decide) (by decide) (joinRun d22 true 500000000 250000000 250000000 (0, 0) (1060286469556875, 0) (306139762025625, 0) (by decide) (by decide) sj24_1_0 sj24_1_1) sj24_1_2)
  unfold fullWord
  rw [run_forward d22 (by decide) true 736328255 3536379000 736328255 0 0 0 (1260904747740592, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj24_2_0 : run d22 false 250000000 (563663116065851, 1) = (2013636977053976, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj24_2_1 : run d22 false 250000000 (2013636977053976, 1) = (1891068426388976, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj24_2_2 : run d22 false 236328255 (1891068426388976, 1) = (551997698949643, 0) := by
  rw [← smallRun_eq d22 false 236328255 25]
  decide +kernel

private theorem tj24_2 : fullWord d22 736328255 (563663116065851, 1) (false, 25024) = (1104941930886431, 0) := by
  have ht : val false 3536379000 563663116065851 % d22 = 563663116065851 := by
    apply val_ret d22 3536379000 563663116065851 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 736328255 (563663116065851, 1) = (551997698949643, 0) := by
    exact (joinRun d22 false 736328255 500000000 236328255 (563663116065851, 1) (1891068426388976, 1) (551997698949643, 0) (by decide) (by decide) (joinRun d22 false 500000000 250000000 250000000 (563663116065851, 1) (2013636977053976, 1) (1891068426388976, 1) (by decide) (by decide) sj24_2_0 sj24_2_1) sj24_2_2)
  unfold fullWord
  rw [run_forward d22 (by decide) false 736328255 3536379000 736328255 0 563663116065851 1 (551997698949643, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj24_3_0 : run d22 true 49533745 (1902647581862300, 1) = (1104941930886431, 0) := by
  rw [← smallRun_eq d22 true 49533745 23]
  decide +kernel

private theorem tj24_3 : fullWord d22 736328255 (1104941930886431, 0) (true, 1237940039285380274897434459) = (64277602197159, 1) := by
  have ht : val true 130977000 1902647581862300 % d22 = 1902647581862300 := by
    apply val_ret d22 130977000 1902647581862300 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 49533745 (1902647581862300, 1) = (1104941930886431, 0) := by
    exact sj24_3_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 736328255 130977000 49533745 0 1902647581862300 1 (1104941930886431, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj24_4_0 : run d22 false 250000000 (64277602197159, 1) = (696725035225284, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj24_4_1 : run d22 false 250000000 (696725035225284, 0) = (869359602777159, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj24_4_2 : run d22 false 236328255 (869359602777159, 1) = (2073276632618412, 1) := by
  rw [← smallRun_eq d22 false 236328255 25]
  decide +kernel

private theorem tj24_4 : fullWord d22 736328255 (64277602197159, 1) (false, 79721795) = (743767459769708, 1) := by
  have ht : val false 1178793000 64277602197159 % d22 = 64277602197159 := by
    apply val_ret d22 1178793000 64277602197159 false 1429240834271251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 736328255 (64277602197159, 1) = (2073276632618412, 1) := by
    exact (joinRun d22 false 736328255 500000000 236328255 (64277602197159, 1) (869359602777159, 1) (2073276632618412, 1) (by decide) (by decide) (joinRun d22 false 500000000 250000000 250000000 (64277602197159, 1) (696725035225284, 0) (869359602777159, 1) (by decide) (by decide) sj24_4_0 sj24_4_1) sj24_4_2)
  unfold fullWord
  rw [run_forward d22 (by decide) false 736328255 1178793000 736328255 0 64277602197159 1 (2073276632618412, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj24_5_0 : run d22 true 49533745 (621750702493061, 0) = (743767459769708, 1) := by
  rw [← smallRun_eq d22 true 49533745 23]
  decide +kernel

private theorem tj24_5 : fullWord d22 736328255 (743767459769708, 1) (true, 1237940039285380272106956538) = (1857593160069327, 0) := by
  have ht : val true 196465500 621750702493061 % d22 = 621750702493061 := by
    apply val_ret d22 196465500 621750702493061 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 49533745 (621750702493061, 0) = (743767459769708, 1) := by
    exact sj24_5_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 736328255 196465500 49533745 0 621750702493061 0 (743767459769708, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj24_6_0 : run d22 false 49533745 (881180642742786, 0) = (1857593160069327, 0) := by
  rw [← smallRun_eq d22 false 49533745 23]
  decide +kernel

private theorem tj24_6 : fullWord d22 736328255 (1857593160069327, 0) (false, 75289668849) = (1847697245141913, 0) := by
  have ht : val false 196465500 881180642742786 % d22 = 881180642742786 := by
    apply val_ret d22 196465500 881180642742786 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 49533745 (881180642742786, 0) = (1857593160069327, 0) := by
    exact sj24_6_0
  unfold fullWord
  rw [run_backward d22 (by decide) false 736328255 196465500 49533745 0 881180642742786 0 (1857593160069327, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj24_7_0 : run d22 true 250000000 (1847697245141913, 0) = (2132925202373163, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj24_7_1 : run d22 true 250000000 (2132925202373163, 1) = (182233018905663, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj24_7_2 : run d22 true 236328255 (182233018905663, 1) = (1144087360505626, 1) := by
  rw [← smallRun_eq d22 true 236328255 25]
  decide +kernel

private theorem tj24_7 : fullWord d22 736328255 (1847697245141913, 0) (true, 1237940039285378675180735494) = (322496093292218, 0) := by
  have ht : val true 1768189500 1847697245141913 % d22 = 1847697245141913 := by
    apply val_ret d22 1768189500 1847697245141913 true 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 736328255 (1847697245141913, 0) = (1144087360505626, 1) := by
    exact (joinRun d22 true 736328255 500000000 236328255 (1847697245141913, 0) (182233018905663, 1) (1144087360505626, 1) (by decide) (by decide) (joinRun d22 true 500000000 250000000 250000000 (1847697245141913, 0) (2132925202373163, 1) (182233018905663, 1) (by decide) (by decide) sj24_7_0 sj24_7_1) sj24_7_2)
  unfold fullWord
  rw [run_forward d22 (by decide) true 736328255 1768189500 736328255 0 1847697245141913 0 (1144087360505626, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj24_8_0 : run d22 false 250000000 (322496093292218, 0) = (176056035771593, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj24_8_1 : run d22 false 250000000 (176056035771593, 0) = (257753991375968, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj24_8_2 : run d22 false 236328255 (257753991375968, 1) = (869175271895899, 0) := by
  rw [← smallRun_eq d22 false 236328255 25]
  decide +kernel

private theorem tj24_8 : fullWord d22 736328255 (322496093292218, 0) (false, 27188611869880) = (415240591891631, 0) := by
  have ht : val false 1768189500 322496093292218 % d22 = 322496093292218 := by
    apply val_ret d22 1768189500 322496093292218 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 736328255 (322496093292218, 0) = (869175271895899, 0) := by
    exact (joinRun d22 false 736328255 500000000 236328255 (322496093292218, 0) (257753991375968, 1) (869175271895899, 0) (by decide) (by decide) (joinRun d22 false 500000000 250000000 250000000 (322496093292218, 0) (176056035771593, 0) (257753991375968, 1) (by decide) (by decide) sj24_8_0 sj24_8_1) sj24_8_2)
  unfold fullWord
  rw [run_forward d22 (by decide) false 736328255 1768189500 736328255 0 322496093292218 0 (869175271895899, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj24_9_0 : run d22 true 250000000 (1474446570039650, 1) = (1298403199590275, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj24_9_1 : run d22 true 192464745 (1298403199590275, 1) = (415240591891631, 0) := by
  rw [← smallRun_eq d22 true 192464745 25]
  decide +kernel

private theorem tj24_9 : fullWord d22 736328255 (415240591891631, 0) (true, 1237940039285007173899321693) = (960202899866418, 0) := by
  have ht : val true 589396500 1474446570039650 % d22 = 1474446570039650 := by
    apply val_ret d22 589396500 1474446570039650 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 442464745 (1474446570039650, 1) = (415240591891631, 0) := by
    exact (joinRun d22 true 442464745 250000000 192464745 (1474446570039650, 1) (1298403199590275, 1) (415240591891631, 0) (by decide) (by decide) sj24_9_0 sj24_9_1)
  unfold fullWord
  rw [run_backward d22 (by decide) true 736328255 589396500 442464745 0 1474446570039650 1 (415240591891631, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj24_10_0 : run d22 false 250000000 (1892942465763999, 1) = (2065202820369624, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj24_10_1 : run d22 false 192464745 (2065202820369624, 1) = (960202899866418, 0) := by
  rw [← smallRun_eq d22 false 192464745 25]
  decide +kernel

private theorem tj24_10 : fullWord d22 736328255 (960202899866418, 0) (false, 4154823851430524) = (809403491400425, 1) := by
  have ht : val false 589396500 1892942465763999 % d22 = 1892942465763999 := by
    apply val_ret d22 589396500 1892942465763999 false 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 442464745 (1892942465763999, 1) = (960202899866418, 0) := by
    exact (joinRun d22 false 442464745 250000000 192464745 (1892942465763999, 1) (2065202820369624, 1) (960202899866418, 0) (by decide) (by decide) sj24_10_0 sj24_10_1)
  unfold fullWord
  rw [run_backward d22 (by decide) false 736328255 589396500 442464745 0 1892942465763999 1 (960202899866418, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj24_11_0 : run d22 true 49533745 (1048995462376367, 1) = (809403491400425, 1) := by
  rw [← smallRun_eq d22 true 49533745 23]
  decide +kernel

private theorem tj24_11 : fullWord d22 736328255 (809403491400425, 1) (true, 1237940039247779739812264479) = (707613079353687, 0) := by
  have ht : val true 196465500 1048995462376367 % d22 = 1048995462376367 := by
    apply val_ret d22 196465500 1048995462376367 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 49533745 (1048995462376367, 1) = (809403491400425, 1) := by
    exact sj24_11_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 736328255 196465500 49533745 0 1048995462376367 1 (809403491400425, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj24_12_0 : run d22 false 49533745 (755312274024516, 1) = (707613079353687, 0) := by
  rw [← smallRun_eq d22 false 49533745 23]
  decide +kernel

private theorem tj24_12 : fullWord d22 736328255 (707613079353687, 0) (false, 276019109275035345) = (1090054392054054, 1) := by
  have ht : val false 196465500 755312274024516 % d22 = 755312274024516 := by
    apply val_ret d22 196465500 755312274024516 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 49533745 (755312274024516, 1) = (707613079353687, 0) := by
    exact sj24_12_0
  unfold fullWord
  rw [run_backward d22 (by decide) false 736328255 196465500 49533745 0 755312274024516 1 (707613079353687, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj24_13_0 : run d22 true 29052455 (1090054392054054, 1) = (1902875917548364, 0) := by
  rw [← smallRun_eq d22 true 29052455 22]
  decide +kernel

private theorem tj24_13 : fullWord d22 736328255 (1090054392054054, 1) (true, 1237940037650399577652540768) = (1000939886837804, 0) := by
  have ht : val true 353637900 1090054392054054 % d22 = 1090054392054054 := by
    apply val_ret d22 353637900 1090054392054054 true 731435015185876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 29052455 (1090054392054054, 1) = (1902875917548364, 0) := by
    exact sj24_13_0
  unfold fullWord
  rw [run_forward d22 (by decide) true 736328255 353637900 29052455 0 1090054392054054 1 (1902875917548364, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj24_14_0 : run d22 false 250000000 (1000939886837804, 0) = (1631479636560929, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj24_14_1 : run d22 false 250000000 (1631479636560929, 0) = (467459891554679, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj24_14_2 : run d22 false 236328255 (467459891554679, 1) = (1246373353210897, 0) := by
  rw [← smallRun_eq d22 false 236328255 25]
  decide +kernel

private theorem tj24_14 : fullWord d22 736328255 (1000939886837804, 0) (false, 7744654310169576799) = (41874336513227, 1) := by
  have ht : val false 1768189500 1000939886837804 % d22 = 1000939886837804 := by
    apply val_ret d22 1768189500 1000939886837804 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 736328255 (1000939886837804, 0) = (1246373353210897, 0) := by
    exact (joinRun d22 false 736328255 500000000 236328255 (1000939886837804, 0) (467459891554679, 1) (1246373353210897, 0) (by decide) (by decide) (joinRun d22 false 500000000 250000000 250000000 (1000939886837804, 0) (1631479636560929, 0) (467459891554679, 1) (by decide) (by decide) sj24_14_0 sj24_14_1) sj24_14_2)
  unfold fullWord
  rw [run_forward d22 (by decide) false 736328255 1768189500 736328255 0 1000939886837804 0 (1246373353210897, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj24_15_0 : run d22 true 250000000 (1559527322527328, 0) = (128900526185453, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj24_15_1 : run d22 true 192464745 (128900526185453, 1) = (41874336513227, 1) := by
  rw [← smallRun_eq d22 true 192464745 25]
  decide +kernel

private theorem tj24_15 : fullWord d22 736328255 (41874336513227, 1) (true, 1237940010345796877563676464) = (2019283008225561, 1) := by
  have ht : val true 589396500 1559527322527328 % d22 = 1559527322527328 := by
    apply val_ret d22 589396500 1559527322527328 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 442464745 (1559527322527328, 0) = (41874336513227, 1) := by
    exact (joinRun d22 true 442464745 250000000 192464745 (1559527322527328, 0) (128900526185453, 1) (41874336513227, 1) (by decide) (by decide) sj24_15_0 sj24_15_1)
  unfold fullWord
  rw [run_backward d22 (by decide) true 736328255 589396500 442464745 0 1559527322527328 0 (41874336513227, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj24_16_0 : run d22 false 49533745 (306238319316423, 1) = (2019283008225561, 1) := by
  rw [← smallRun_eq d22 false 49533745 23]
  decide +kernel

private theorem tj24_16 : fullWord d22 736328255 (2019283008225561, 1) (false, 83637381699544802975) = (1781059086444977, 0) := by
  have ht : val false 196465500 306238319316423 % d22 = 306238319316423 := by
    apply val_ret d22 196465500 306238319316423 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 49533745 (306238319316423, 1) = (2019283008225561, 1) := by
    exact sj24_16_0
  unfold fullWord
  rw [run_backward d22 (by decide) false 736328255 196465500 49533745 0 306238319316423 1 (2019283008225561, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj24_17_0 : run d22 true 49533745 (984775584406328, 1) = (1781059086444977, 0) := by
  rw [← smallRun_eq d22 true 49533745 23]
  decide +kernel

private theorem tj24_17 : fullWord d22 736328255 (1781059086444977, 0) (true, 1237939857620400754202048128) = (1406893882191975, 0) := by
  have ht : val true 130977000 984775584406328 % d22 = 984775584406328 := by
    apply val_ret d22 130977000 984775584406328 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 49533745 (984775584406328, 1) = (1781059086444977, 0) := by
    exact sj24_17_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 736328255 130977000 49533745 0 984775584406328 1 (1781059086444977, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj24_18_0 : run d22 false 635665 (1406687595194925, 1) = (1406893882191975, 0) := by
  rw [← smallRun_eq d22 false 635665 17]
  decide +kernel

private theorem tj24_18 : fullWord d22 736328255 (1406893882191975, 0) (false, 284093315901811468799) = (611475486591374, 0) := by
  have ht : val false 1746360 1406687595194925 % d22 = 1406687595194925 := by
    apply val_ret d22 1746360 1406687595194925 false 1714030304211226 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 635665 (1406687595194925, 1) = (1406893882191975, 0) := by
    exact sj24_18_0
  unfold fullWord
  rw [run_backward d22 (by decide) false 736328255 1746360 635665 0 1406687595194925 1 (1406893882191975, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj24_19_0 : run d22 true 29615 (611475486591374, 0) = (1093087243875374, 1) := by
  rw [← smallRun_eq d22 true 29615 12]
  decide +kernel

private theorem tj24_19 : fullWord d22 736328255 (611475486591374, 0) (true, 1237939740653477411682740224) = (387102694663125, 1) := by
  have ht : val true 83160 611475486591374 % d22 = 611475486591374 := by
    apply val_ret d22 83160 611475486591374 true 1612949955967351 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 29615 (611475486591374, 0) = (1093087243875374, 1) := by
    exact sj24_19_0
  unfold fullWord
  rw [run_forward d22 (by decide) true 736328255 83160 29615 0 611475486591374 0 (1093087243875374, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj24_20_0 : run d22 false 2065 (21501586181250, 1) = (387102694663125, 1) := by
  rw [← smallRun_eq d22 false 2065 9]
  decide +kernel

private theorem tj24_20 : fullWord d22 736328255 (387102694663125, 1) (false, 186244810780170239999) = (1559171819204999, 1) := by
  have ht : val false 3960 21501586181250 % d22 = 21501586181250 := by
    apply val_ret d22 3960 21501586181250 false 54120778311601 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 2065 (21501586181250, 1) = (387102694663125, 1) := by
    exact sj24_20_0
  unfold fullWord
  rw [run_backward d22 (by decide) false 736328255 3960 2065 0 21501586181250 1 (387102694663125, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj24_21_0 : run d22 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
  rw [← smallRun_eq d22 true 5 0]
  decide +kernel

private theorem tj24_21 : fullWord d22 736328255 (1559171819204999, 1) (true, 1237939988194438103189684224) = (0, 0) := by
  have ht : val true 10 584689432201874 % d22 = 584689432201874 := by
    apply val_ret d22 10 584689432201874 true 1024 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
    exact sj24_21_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 736328255 10 5 0 584689432201874 0 (1559171819204999, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj24_22_0 : run d22 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d22 false 1 0]
  decide +kernel

private theorem tj24_22 : fullWord d22 736328255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d22 = 0 := by
    apply val_ret d22 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1 (0, 0) = (0, 0) := by
    exact sj24_22_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 736328255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c24 : wt ((2^736328345).descFactorial 22/d22)%2=0 := by
  have hf := falling22 (2^(736328345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 736328345-90+90=736328345 by decide] at hf
  rw [← fullEval d22 22 736328345 word22 (by decide) (by decide) (by dsimp only [word22]; decide) hf]
  rw [show 736328345-90=736328255 by decide]
  simp only [word22, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj24_0, tj24_1, tj24_2, tj24_3, tj24_4, tj24_5, tj24_6, tj24_7, tj24_8, tj24_9, tj24_10, tj24_11, tj24_12, tj24_13, tj24_14, tj24_15, tj24_16, tj24_17, tj24_18, tj24_19, tj24_20, tj24_21, tj24_22]

private theorem sj66_0_0 : run d22 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d22 false 1 0]
  decide +kernel

private theorem tj66_0 : fullWord d22 2022284255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d22 = 0 := by
    apply val_ret d22 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1 (0, 0) = (0, 0) := by
    exact sj66_0_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 2022284255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj66_1_0 : run d22 true 250000000 (0, 0) = (1060286469556875, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj66_1_1 : run d22 true 250000000 (1060286469556875, 0) = (306139762025625, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj66_1_2 : run d22 true 250000000 (306139762025625, 0) = (574816136895000, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj66_1_3 : run d22 true 250000000 (574816136895000, 1) = (722764633655625, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj66_1_4 : run d22 true 250000000 (722764633655625, 0) = (2082900355758750, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj66_1_5 : run d22 true 250000000 (2082900355758750, 1) = (517929848060625, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj66_1_6 : run d22 true 250000000 (517929848060625, 1) = (286868892750000, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj66_1_7 : run d22 true 250000000 (286868892750000, 0) = (1036137506126250, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj66_1_8 : run d22 true 22284255 (1036137506126250, 1) = (481318838138092, 1) := by
  rw [← smallRun_eq d22 true 22284255 22]
  decide +kernel

private theorem tj66_1 : fullWord d22 2022284255 (0, 0) (true, 1237940039285380274899123993) = (1927938457870226, 1) := by
  have ht : val true 3536379000 0 % d22 = 0 := by
    apply val_ret d22 3536379000 0 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 2022284255 (0, 0) = (481318838138092, 1) := by
    exact (joinRun d22 true 2022284255 2000000000 22284255 (0, 0) (1036137506126250, 1) (481318838138092, 1) (by decide) (by decide) (joinRun d22 true 2000000000 1750000000 250000000 (0, 0) (286868892750000, 0) (1036137506126250, 1) (by decide) (by decide) (joinRun d22 true 1750000000 1500000000 250000000 (0, 0) (517929848060625, 1) (286868892750000, 0) (by decide) (by decide) (joinRun d22 true 1500000000 1250000000 250000000 (0, 0) (2082900355758750, 1) (517929848060625, 1) (by decide) (by decide) (joinRun d22 true 1250000000 1000000000 250000000 (0, 0) (722764633655625, 0) (2082900355758750, 1) (by decide) (by decide) (joinRun d22 true 1000000000 750000000 250000000 (0, 0) (574816136895000, 1) (722764633655625, 0) (by decide) (by decide) (joinRun d22 true 750000000 500000000 250000000 (0, 0) (306139762025625, 0) (574816136895000, 1) (by decide) (by decide) (joinRun d22 true 500000000 250000000 250000000 (0, 0) (1060286469556875, 0) (306139762025625, 0) (by decide) (by decide) sj66_1_0 sj66_1_1) sj66_1_2) sj66_1_3) sj66_1_4) sj66_1_5) sj66_1_6) sj66_1_7) sj66_1_8)
  unfold fullWord
  rw [run_forward d22 (by decide) true 2022284255 3536379000 2022284255 0 0 0 (481318838138092, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj66_2_0 : run d22 false 250000000 (1927938457870226, 1) = (1234051067451476, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj66_2_1 : run d22 false 250000000 (1234051067451476, 0) = (1111482516786476, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj66_2_2 : run d22 false 250000000 (1111482516786476, 1) = (494925848091476, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj66_2_3 : run d22 false 250000000 (494925848091476, 0) = (1237920382275851, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj66_2_4 : run d22 false 250000000 (1237920382275851, 1) = (25480911347726, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj66_2_5 : run d22 false 250000000 (25480911347726, 0) = (1855984211130851, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj66_2_6 : run d22 false 250000000 (1855984211130851, 0) = (808825113173351, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj66_2_7 : run d22 false 250000000 (808825113173351, 1) = (558237501338351, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj66_2_8 : run d22 false 22284255 (558237501338351, 0) = (2111169518154643, 1) := by
  rw [← smallRun_eq d22 false 22284255 22]
  decide +kernel

private theorem tj66_2 : fullWord d22 2022284255 (1927938457870226, 1) (false, 25024) = (520252498684556, 0) := by
  have ht : val false 3536379000 1927938457870226 % d22 = 1927938457870226 := by
    apply val_ret d22 3536379000 1927938457870226 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 2022284255 (1927938457870226, 1) = (2111169518154643, 1) := by
    exact (joinRun d22 false 2022284255 2000000000 22284255 (1927938457870226, 1) (558237501338351, 0) (2111169518154643, 1) (by decide) (by decide) (joinRun d22 false 2000000000 1750000000 250000000 (1927938457870226, 1) (808825113173351, 1) (558237501338351, 0) (by decide) (by decide) (joinRun d22 false 1750000000 1500000000 250000000 (1927938457870226, 1) (1855984211130851, 0) (808825113173351, 1) (by decide) (by decide) (joinRun d22 false 1500000000 1250000000 250000000 (1927938457870226, 1) (25480911347726, 0) (1855984211130851, 0) (by decide) (by decide) (joinRun d22 false 1250000000 1000000000 250000000 (1927938457870226, 1) (1237920382275851, 1) (25480911347726, 0) (by decide) (by decide) (joinRun d22 false 1000000000 750000000 250000000 (1927938457870226, 1) (494925848091476, 0) (1237920382275851, 1) (by decide) (by decide) (joinRun d22 false 750000000 500000000 250000000 (1927938457870226, 1) (1111482516786476, 1) (494925848091476, 0) (by decide) (by decide) (joinRun d22 false 500000000 250000000 250000000 (1927938457870226, 1) (1234051067451476, 0) (1111482516786476, 1) (by decide) (by decide) sj66_2_0 sj66_2_1) sj66_2_2) sj66_2_3) sj66_2_4) sj66_2_5) sj66_2_6) sj66_2_7) sj66_2_8)
  unfold fullWord
  rw [run_forward d22 (by decide) false 2022284255 3536379000 2022284255 0 1927938457870226 1 (2111169518154643, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj66_3_0 : run d22 true 73347745 (1707751104461675, 1) = (520252498684556, 0) := by
  rw [← smallRun_eq d22 true 73347745 24]
  decide +kernel

private theorem tj66_3 : fullWord d22 2022284255 (520252498684556, 0) (true, 1237940039285380274897434459) = (2013242376203409, 0) := by
  have ht : val true 130977000 1707751104461675 % d22 = 1707751104461675 := by
    apply val_ret d22 130977000 1707751104461675 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 73347745 (1707751104461675, 1) = (520252498684556, 0) := by
    exact sj66_3_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 2022284255 130977000 73347745 0 1707751104461675 1 (520252498684556, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj66_4_0 : run d22 false 250000000 (903897768214662, 1) = (2002487839185912, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj66_4_1 : run d22 false 85301745 (2002487839185912, 1) = (2013242376203409, 0) := by
  rw [← smallRun_eq d22 false 85301745 24]
  decide +kernel

private theorem tj66_4 : fullWord d22 2022284255 (2013242376203409, 0) (false, 79721795) = (1718249846772833, 0) := by
  have ht : val false 1178793000 903897768214662 % d22 = 903897768214662 := by
    apply val_ret d22 1178793000 903897768214662 false 1429240834271251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 335301745 (903897768214662, 1) = (2013242376203409, 0) := by
    exact (joinRun d22 false 335301745 250000000 85301745 (903897768214662, 1) (2002487839185912, 1) (2013242376203409, 0) (by decide) (by decide) sj66_4_0 sj66_4_1)
  unfold fullWord
  rw [run_backward d22 (by decide) false 2022284255 1178793000 335301745 0 903897768214662 1 (2013242376203409, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj66_5_0 : run d22 true 57629255 (1718249846772833, 0) = (1011543657294311, 0) := by
  rw [← smallRun_eq d22 true 57629255 23]
  decide +kernel

private theorem tj66_5 : fullWord d22 2022284255 (1718249846772833, 0) (true, 1237940039285380272106956538) = (103524863463702, 0) := by
  have ht : val true 196465500 1718249846772833 % d22 = 1718249846772833 := by
    apply val_ret d22 196465500 1718249846772833 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 57629255 (1718249846772833, 0) = (1011543657294311, 0) := by
    exact sj66_5_0
  unfold fullWord
  rw [run_forward d22 (by decide) true 2022284255 196465500 57629255 0 1718249846772833 0 (1011543657294311, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj66_6_0 : run d22 false 57629255 (103524863463702, 0) = (1270973597544036, 1) := by
  rw [← smallRun_eq d22 false 57629255 23]
  decide +kernel

private theorem tj66_6 : fullWord d22 2022284255 (103524863463702, 0) (false, 75289668849) = (93628948536288, 0) := by
  have ht : val false 196465500 103524863463702 % d22 = 103524863463702 := by
    apply val_ret d22 196465500 103524863463702 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 57629255 (103524863463702, 0) = (1270973597544036, 1) := by
    exact sj66_6_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 2022284255 196465500 57629255 0 103524863463702 0 (1270973597544036, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj66_7_0 : run d22 true 250000000 (2118569747508751, 1) = (376673009285626, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj66_7_1 : run d22 true 250000000 (376673009285626, 0) = (904428370530001, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj66_7_2 : run d22 true 250000000 (904428370530001, 1) = (695712617439376, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj66_7_3 : run d22 true 250000000 (695712617439376, 1) = (402931761180001, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj66_7_4 : run d22 true 250000000 (402931761180001, 0) = (1570874032912501, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj66_7_5 : run d22 true 250000000 (1570874032912501, 1) = (787734023165626, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj66_7_6 : run d22 true 14094745 (787734023165626, 1) = (93628948536288, 0) := by
  rw [← smallRun_eq d22 true 14094745 21]
  decide +kernel

private theorem tj66_7 : fullWord d22 2022284255 (93628948536288, 0) (true, 1237940039285378675180735494) = (1296978480295343, 0) := by
  have ht : val true 1768189500 2118569747508751 % d22 = 2118569747508751 := by
    apply val_ret d22 1768189500 2118569747508751 true 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 1514094745 (2118569747508751, 1) = (93628948536288, 0) := by
    exact (joinRun d22 true 1514094745 1500000000 14094745 (2118569747508751, 1) (787734023165626, 1) (93628948536288, 0) (by decide) (by decide) (joinRun d22 true 1500000000 1250000000 250000000 (2118569747508751, 1) (1570874032912501, 1) (787734023165626, 1) (by decide) (by decide) (joinRun d22 true 1250000000 1000000000 250000000 (2118569747508751, 1) (402931761180001, 0) (1570874032912501, 1) (by decide) (by decide) (joinRun d22 true 1000000000 750000000 250000000 (2118569747508751, 1) (695712617439376, 1) (402931761180001, 0) (by decide) (by decide) (joinRun d22 true 750000000 500000000 250000000 (2118569747508751, 1) (904428370530001, 1) (695712617439376, 1) (by decide) (by decide) (joinRun d22 true 500000000 250000000 250000000 (2118569747508751, 1) (376673009285626, 0) (904428370530001, 1) (by decide) (by decide) sj66_7_0 sj66_7_1) sj66_7_2) sj66_7_3) sj66_7_4) sj66_7_5) sj66_7_6)
  unfold fullWord
  rw [run_backward d22 (by decide) true 2022284255 1768189500 1514094745 0 2118569747508751 1 (93628948536288, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj66_8_0 : run d22 false 250000000 (674278794495274, 0) = (1017395097709024, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj66_8_1 : run d22 false 250000000 (1017395097709024, 1) = (1599942934149649, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj66_8_2 : run d22 false 250000000 (1599942934149649, 0) = (1863733624183399, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj66_8_3 : run d22 false 250000000 (1863733624183399, 0) = (1290095979287149, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj66_8_4 : run d22 false 250000000 (1290095979287149, 0) = (293616762999649, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj66_8_5 : run d22 false 250000000 (293616762999649, 0) = (897121674129649, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj66_8_6 : run d22 false 14094745 (897121674129649, 0) = (1296978480295343, 0) := by
  rw [← smallRun_eq d22 false 14094745 21]
  decide +kernel

private theorem tj66_8 : fullWord d22 2022284255 (1296978480295343, 0) (false, 27188611869880) = (220344114491006, 0) := by
  have ht : val false 1768189500 674278794495274 % d22 = 674278794495274 := by
    apply val_ret d22 1768189500 674278794495274 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1514094745 (674278794495274, 0) = (1296978480295343, 0) := by
    exact (joinRun d22 false 1514094745 1500000000 14094745 (674278794495274, 0) (897121674129649, 0) (1296978480295343, 0) (by decide) (by decide) (joinRun d22 false 1500000000 1250000000 250000000 (674278794495274, 0) (293616762999649, 0) (897121674129649, 0) (by decide) (by decide) (joinRun d22 false 1250000000 1000000000 250000000 (674278794495274, 0) (1290095979287149, 0) (293616762999649, 0) (by decide) (by decide) (joinRun d22 false 1000000000 750000000 250000000 (674278794495274, 0) (1863733624183399, 0) (1290095979287149, 0) (by decide) (by decide) (joinRun d22 false 750000000 500000000 250000000 (674278794495274, 0) (1599942934149649, 0) (1863733624183399, 0) (by decide) (by decide) (joinRun d22 false 500000000 250000000 250000000 (674278794495274, 0) (1017395097709024, 1) (1599942934149649, 0) (by decide) (by decide) sj66_8_0 sj66_8_1) sj66_8_2) sj66_8_3) sj66_8_4) sj66_8_5) sj66_8_6)
  unfold fullWord
  rw [run_backward d22 (by decide) false 2022284255 1768189500 1514094745 0 674278794495274 0 (1296978480295343, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj66_9_0 : run d22 true 250000000 (889757137837775, 0) = (713713767388400, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj66_9_1 : run d22 true 85301745 (713713767388400, 1) = (220344114491006, 0) := by
  rw [← smallRun_eq d22 true 85301745 24]
  decide +kernel

private theorem tj66_9 : fullWord d22 2022284255 (220344114491006, 0) (true, 1237940039285007173899321693) = (375513467664543, 1) := by
  have ht : val true 589396500 889757137837775 % d22 = 889757137837775 := by
    apply val_ret d22 589396500 889757137837775 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 335301745 (889757137837775, 0) = (220344114491006, 0) := by
    exact (joinRun d22 true 335301745 250000000 85301745 (889757137837775, 0) (713713767388400, 1) (220344114491006, 0) (by decide) (by decide) sj66_9_0 sj66_9_1)
  unfold fullWord
  rw [run_backward d22 (by decide) true 2022284255 589396500 335301745 0 889757137837775 0 (220344114491006, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj66_10_0 : run d22 false 250000000 (1113356556161499, 1) = (1285616910767124, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj66_10_1 : run d22 false 85301745 (1285616910767124, 1) = (375513467664543, 1) := by
  rw [← smallRun_eq d22 false 85301745 24]
  decide +kernel

private theorem tj66_10 : fullWord d22 2022284255 (375513467664543, 1) (false, 4154823851430524) = (29817581797925, 0) := by
  have ht : val false 589396500 1113356556161499 % d22 = 1113356556161499 := by
    apply val_ret d22 589396500 1113356556161499 false 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 335301745 (1113356556161499, 1) = (375513467664543, 1) := by
    exact (joinRun d22 false 335301745 250000000 85301745 (1113356556161499, 1) (1285616910767124, 1) (375513467664543, 1) (by decide) (by decide) sj66_10_0 sj66_10_1)
  unfold fullWord
  rw [run_backward d22 (by decide) false 2022284255 589396500 335301745 0 1113356556161499 1 (375513467664543, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj66_11_0 : run d22 true 57629255 (29817581797925, 0) = (464306030174492, 1) := by
  rw [← smallRun_eq d22 true 57629255 23]
  decide +kernel

private theorem tj66_11 : fullWord d22 2022284255 (29817581797925, 0) (true, 1237940039247779739812264479) = (122923647151812, 1) := by
  have ht : val true 196465500 29817581797925 % d22 = 29817581797925 := by
    apply val_ret d22 196465500 29817581797925 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 57629255 (29817581797925, 0) = (464306030174492, 1) := by
    exact sj66_11_0
  unfold fullWord
  rw [run_forward d22 (by decide) true 2022284255 196465500 57629255 0 29817581797925 0 (464306030174492, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj66_12_0 : run d22 false 57629255 (122923647151812, 1) = (560415796623891, 1) := by
  rw [← smallRun_eq d22 false 57629255 23]
  decide +kernel

private theorem tj66_12 : fullWord d22 2022284255 (122923647151812, 1) (false, 276019109275035345) = (895157914653429, 1) := by
  have ht : val false 196465500 122923647151812 % d22 = 122923647151812 := by
    apply val_ret d22 196465500 122923647151812 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 57629255 (122923647151812, 1) = (560415796623891, 1) := by
    exact sj66_12_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 2022284255 196465500 57629255 0 122923647151812 1 (560415796623891, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj66_13_0 : run d22 true 99543145 (733497053144614, 1) = (895157914653429, 1) := by
  rw [← smallRun_eq d22 true 99543145 24]
  decide +kernel

private theorem tj66_13 : fullWord d22 2022284255 (895157914653429, 1) (true, 1237940037650399577652540768) = (1975422273840929, 1) := by
  have ht : val true 353637900 733497053144614 % d22 = 733497053144614 := by
    apply val_ret d22 353637900 733497053144614 true 731435015185876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 99543145 (733497053144614, 1) = (895157914653429, 1) := by
    exact sj66_13_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 2022284255 353637900 99543145 0 733497053144614 1 (895157914653429, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj66_14_0 : run d22 false 250000000 (1636166308012147, 0) = (1484227688934022, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj66_14_1 : run d22 false 250000000 (1484227688934022, 1) = (486754887299647, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj66_14_2 : run d22 false 250000000 (486754887299647, 0) = (139834887678397, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj66_14_3 : run d22 false 250000000 (139834887678397, 1) = (466505232558397, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj66_14_4 : run d22 false 250000000 (466505232558397, 0) = (1395086281895272, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj66_14_5 : run d22 false 250000000 (1395086281895272, 1) = (775358193595897, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj66_14_6 : run d22 false 14094745 (775358193595897, 1) = (1975422273840929, 1) := by
  rw [← smallRun_eq d22 false 14094745 21]
  decide +kernel

private theorem tj66_14 : fullWord d22 2022284255 (1975422273840929, 1) (false, 7744654310169576799) = (431667291314477, 1) := by
  have ht : val false 1768189500 1636166308012147 % d22 = 1636166308012147 := by
    apply val_ret d22 1768189500 1636166308012147 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1514094745 (1636166308012147, 0) = (1975422273840929, 1) := by
    exact (joinRun d22 false 1514094745 1500000000 14094745 (1636166308012147, 0) (775358193595897, 1) (1975422273840929, 1) (by decide) (by decide) (joinRun d22 false 1500000000 1250000000 250000000 (1636166308012147, 0) (1395086281895272, 1) (775358193595897, 1) (by decide) (by decide) (joinRun d22 false 1250000000 1000000000 250000000 (1636166308012147, 0) (466505232558397, 0) (1395086281895272, 1) (by decide) (by decide) (joinRun d22 false 1000000000 750000000 250000000 (1636166308012147, 0) (139834887678397, 1) (466505232558397, 0) (by decide) (by decide) (joinRun d22 false 750000000 500000000 250000000 (1636166308012147, 0) (486754887299647, 0) (139834887678397, 1) (by decide) (by decide) (joinRun d22 false 500000000 250000000 250000000 (1636166308012147, 0) (1484227688934022, 1) (486754887299647, 0) (by decide) (by decide) sj66_14_0 sj66_14_1) sj66_14_2) sj66_14_3) sj66_14_4) sj66_14_5) sj66_14_6)
  unfold fullWord
  rw [run_backward d22 (by decide) false 2022284255 1768189500 1514094745 0 1636166308012147 0 (1975422273840929, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj66_15_0 : run d22 true 250000000 (1949320277328578, 1) = (518693480986703, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj66_15_1 : run d22 true 85301745 (518693480986703, 0) = (431667291314477, 1) := by
  rw [← smallRun_eq d22 true 85301745 24]
  decide +kernel

private theorem tj66_15 : fullWord d22 2022284255 (431667291314477, 1) (true, 1237940010345796877563676464) = (265214711619936, 0) := by
  have ht : val true 589396500 1949320277328578 % d22 = 1949320277328578 := by
    apply val_ret d22 589396500 1949320277328578 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 335301745 (1949320277328578, 1) = (431667291314477, 1) := by
    exact (joinRun d22 true 335301745 250000000 85301745 (1949320277328578, 1) (518693480986703, 0) (431667291314477, 1) (by decide) (by decide) sj66_15_0 sj66_15_1)
  unfold fullWord
  rw [run_backward d22 (by decide) true 2022284255 589396500 335301745 0 1949320277328578 1 (431667291314477, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj66_16_0 : run d22 false 57629255 (265214711619936, 0) = (1280720706319548, 1) := by
  rw [← smallRun_eq d22 false 57629255 23]
  decide +kernel

private theorem tj66_16 : fullWord d22 2022284255 (265214711619936, 0) (false, 83637381699544802975) = (611680222041227, 1) := by
  have ht : val false 196465500 265214711619936 % d22 = 265214711619936 := by
    apply val_ret d22 196465500 265214711619936 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 57629255 (265214711619936, 0) = (1280720706319548, 1) := by
    exact sj66_16_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 2022284255 196465500 57629255 0 265214711619936 0 (1280720706319548, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj66_17_0 : run d22 true 73347745 (789879107005703, 0) = (611680222041227, 1) := by
  rw [← smallRun_eq d22 true 73347745 24]
  decide +kernel

private theorem tj66_17 : fullWord d22 2022284255 (611680222041227, 1) (true, 1237939857620400754202048128) = (1211997404791350, 0) := by
  have ht : val true 130977000 789879107005703 % d22 = 789879107005703 := by
    apply val_ret d22 130977000 789879107005703 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 73347745 (789879107005703, 0) = (611680222041227, 1) := by
    exact sj66_17_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 2022284255 130977000 73347745 0 789879107005703 0 (611680222041227, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj66_18_0 : run d22 false 625 (821998162993050, 0) = (1211997404791350, 0) := by
  rw [← smallRun_eq d22 false 625 7]
  decide +kernel

private theorem tj66_18 : fullWord d22 2022284255 (1211997404791350, 0) (false, 284093315901811468799) = (26786054389499, 1) := by
  have ht : val false 1746360 821998162993050 % d22 = 821998162993050 := by
    apply val_ret d22 1746360 821998162993050 false 1714030304211226 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 625 (821998162993050, 0) = (1211997404791350, 0) := by
    exact sj66_18_0
  unfold fullWord
  rw [run_backward d22 (by decide) false 2022284255 1746360 625 0 821998162993050 0 (1211997404791350, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj66_19_0 : run d22 true 625 (313501334272874, 1) = (26786054389499, 1) := by
  rw [← smallRun_eq d22 true 625 7]
  decide +kernel

private theorem tj66_19 : fullWord d22 2022284255 (26786054389499, 1) (true, 1237939740653477411682740224) = (1751378036467500, 0) := by
  have ht : val true 83160 313501334272874 % d22 = 313501334272874 := by
    apply val_ret d22 83160 313501334272874 true 1612949955967351 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 625 (313501334272874, 1) = (26786054389499, 1) := by
    exact sj66_19_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 2022284255 83160 625 0 313501334272874 1 (26786054389499, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj66_20_0 : run d22 false 625 (21501586181250, 1) = (1751378036467500, 0) := by
  rw [← smallRun_eq d22 false 625 7]
  decide +kernel

private theorem tj66_20 : fullWord d22 2022284255 (1751378036467500, 0) (false, 186244810780170239999) = (1559171819204999, 1) := by
  have ht : val false 3960 21501586181250 % d22 = 21501586181250 := by
    apply val_ret d22 3960 21501586181250 false 54120778311601 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 625 (21501586181250, 1) = (1751378036467500, 0) := by
    exact sj66_20_0
  unfold fullWord
  rw [run_backward d22 (by decide) false 2022284255 3960 625 0 21501586181250 1 (1751378036467500, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj66_21_0 : run d22 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
  rw [← smallRun_eq d22 true 5 0]
  decide +kernel

private theorem tj66_21 : fullWord d22 2022284255 (1559171819204999, 1) (true, 1237939988194438103189684224) = (0, 0) := by
  have ht : val true 10 584689432201874 % d22 = 584689432201874 := by
    apply val_ret d22 10 584689432201874 true 1024 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
    exact sj66_21_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 2022284255 10 5 0 584689432201874 0 (1559171819204999, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj66_22_0 : run d22 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d22 false 1 0]
  decide +kernel

private theorem tj66_22 : fullWord d22 2022284255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d22 = 0 := by
    apply val_ret d22 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1 (0, 0) = (0, 0) := by
    exact sj66_22_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 2022284255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c66 : wt ((2^2022284345).descFactorial 22/d22)%2=0 := by
  have hf := falling22 (2^(2022284345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 2022284345-90+90=2022284345 by decide] at hf
  rw [← fullEval d22 22 2022284345 word22 (by decide) (by decide) (by dsimp only [word22]; decide) hf]
  rw [show 2022284345-90=2022284255 by decide]
  simp only [word22, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj66_0, tj66_1, tj66_2, tj66_3, tj66_4, tj66_5, tj66_6, tj66_7, tj66_8, tj66_9, tj66_10, tj66_11, tj66_12, tj66_13, tj66_14, tj66_15, tj66_16, tj66_17, tj66_18, tj66_19, tj66_20, tj66_21, tj66_22]

private theorem sj87_0_0 : run d22 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d22 false 1 0]
  decide +kernel

private theorem tj87_0 : fullWord d22 2665262255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d22 = 0 := by
    apply val_ret d22 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1 (0, 0) = (0, 0) := by
    exact sj87_0_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 2665262255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj87_1_0 : run d22 true 250000000 (0, 0) = (1060286469556875, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj87_1_1 : run d22 true 250000000 (1060286469556875, 0) = (306139762025625, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj87_1_2 : run d22 true 250000000 (306139762025625, 0) = (574816136895000, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj87_1_3 : run d22 true 250000000 (574816136895000, 1) = (722764633655625, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj87_1_4 : run d22 true 250000000 (722764633655625, 0) = (2082900355758750, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj87_1_5 : run d22 true 250000000 (2082900355758750, 1) = (517929848060625, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj87_1_6 : run d22 true 250000000 (517929848060625, 1) = (286868892750000, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj87_1_7 : run d22 true 250000000 (286868892750000, 0) = (1036137506126250, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj87_1_8 : run d22 true 250000000 (1036137506126250, 1) = (1601265442651875, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj87_1_9 : run d22 true 250000000 (1601265442651875, 0) = (195580324128750, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj87_1_10 : run d22 true 165262255 (195580324128750, 0) = (91525883336842, 1) := by
  rw [← smallRun_eq d22 true 165262255 25]
  decide +kernel

private theorem tj87_1 : fullWord d22 2665262255 (0, 0) (true, 1237940039285380274899123993) = (1538145503068976, 1) := by
  have ht : val true 3536379000 0 % d22 = 0 := by
    apply val_ret d22 3536379000 0 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 2665262255 (0, 0) = (91525883336842, 1) := by
    exact (joinRun d22 true 2665262255 2500000000 165262255 (0, 0) (195580324128750, 0) (91525883336842, 1) (by decide) (by decide) (joinRun d22 true 2500000000 2250000000 250000000 (0, 0) (1601265442651875, 0) (195580324128750, 0) (by decide) (by decide) (joinRun d22 true 2250000000 2000000000 250000000 (0, 0) (1036137506126250, 1) (1601265442651875, 0) (by decide) (by decide) (joinRun d22 true 2000000000 1750000000 250000000 (0, 0) (286868892750000, 0) (1036137506126250, 1) (by decide) (by decide) (joinRun d22 true 1750000000 1500000000 250000000 (0, 0) (517929848060625, 1) (286868892750000, 0) (by decide) (by decide) (joinRun d22 true 1500000000 1250000000 250000000 (0, 0) (2082900355758750, 1) (517929848060625, 1) (by decide) (by decide) (joinRun d22 true 1250000000 1000000000 250000000 (0, 0) (722764633655625, 0) (2082900355758750, 1) (by decide) (by decide) (joinRun d22 true 1000000000 750000000 250000000 (0, 0) (574816136895000, 1) (722764633655625, 0) (by decide) (by decide) (joinRun d22 true 750000000 500000000 250000000 (0, 0) (306139762025625, 0) (574816136895000, 1) (by decide) (by decide) (joinRun d22 true 500000000 250000000 250000000 (0, 0) (1060286469556875, 0) (306139762025625, 0) (by decide) (by decide) sj87_1_0 sj87_1_1) sj87_1_2) sj87_1_3) sj87_1_4) sj87_1_5) sj87_1_6) sj87_1_7) sj87_1_8) sj87_1_9) sj87_1_10)
  unfold fullWord
  rw [run_forward d22 (by decide) true 2665262255 3536379000 2665262255 0 0 0 (91525883336842, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj87_2_0 : run d22 false 250000000 (1538145503068976, 1) = (844258112650226, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj87_2_1 : run d22 false 250000000 (844258112650226, 1) = (721689561985226, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj87_2_2 : run d22 false 250000000 (721689561985226, 0) = (105132893290226, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj87_2_3 : run d22 false 250000000 (105132893290226, 1) = (848127427474601, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj87_2_4 : run d22 false 250000000 (848127427474601, 0) = (1779549207953351, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj87_2_5 : run d22 false 250000000 (1779549207953351, 0) = (1466191256329601, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj87_2_6 : run d22 false 250000000 (1466191256329601, 0) = (419032158372101, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj87_2_7 : run d22 false 250000000 (419032158372101, 0) = (168444546537101, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj87_2_8 : run d22 false 250000000 (168444546537101, 0) = (313905798255851, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj87_2_9 : run d22 false 250000000 (313905798255851, 1) = (1445910483970226, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj87_2_10 : run d22 false 165262255 (1445910483970226, 0) = (746894176350268, 1) := by
  rw [← smallRun_eq d22 false 165262255 25]
  decide +kernel

private theorem tj87_2 : fullWord d22 2665262255 (1538145503068976, 1) (false, 25024) = (1299838408287056, 1) := by
  have ht : val false 3536379000 1538145503068976 % d22 = 1538145503068976 := by
    apply val_ret d22 3536379000 1538145503068976 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 2665262255 (1538145503068976, 1) = (746894176350268, 1) := by
    exact (joinRun d22 false 2665262255 2500000000 165262255 (1538145503068976, 1) (1445910483970226, 0) (746894176350268, 1) (by decide) (by decide) (joinRun d22 false 2500000000 2250000000 250000000 (1538145503068976, 1) (313905798255851, 1) (1445910483970226, 0) (by decide) (by decide) (joinRun d22 false 2250000000 2000000000 250000000 (1538145503068976, 1) (168444546537101, 0) (313905798255851, 1) (by decide) (by decide) (joinRun d22 false 2000000000 1750000000 250000000 (1538145503068976, 1) (419032158372101, 0) (168444546537101, 0) (by decide) (by decide) (joinRun d22 false 1750000000 1500000000 250000000 (1538145503068976, 1) (1466191256329601, 0) (419032158372101, 0) (by decide) (by decide) (joinRun d22 false 1500000000 1250000000 250000000 (1538145503068976, 1) (1779549207953351, 0) (1466191256329601, 0) (by decide) (by decide) (joinRun d22 false 1250000000 1000000000 250000000 (1538145503068976, 1) (848127427474601, 0) (1779549207953351, 0) (by decide) (by decide) (joinRun d22 false 1000000000 750000000 250000000 (1538145503068976, 1) (105132893290226, 1) (848127427474601, 0) (by decide) (by decide) (joinRun d22 false 750000000 500000000 250000000 (1538145503068976, 1) (721689561985226, 0) (105132893290226, 1) (by decide) (by decide) (joinRun d22 false 500000000 250000000 250000000 (1538145503068976, 1) (844258112650226, 1) (721689561985226, 0) (by decide) (by decide) sj87_2_0 sj87_2_1) sj87_2_2) sj87_2_3) sj87_2_4) sj87_2_5) sj87_2_6) sj87_2_7) sj87_2_8) sj87_2_9) sj87_2_10)
  unfold fullWord
  rw [run_forward d22 (by decide) false 2665262255 3536379000 2665262255 0 1538145503068976 1 (746894176350268, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj87_3_0 : run d22 true 45722255 (1299838408287056, 1) = (538372240057925, 0) := by
  rw [← smallRun_eq d22 true 45722255 23]
  decide +kernel

private theorem tj87_3 : fullWord d22 2665262255 (1299838408287056, 1) (true, 1237940039285380274897434459) = (843863511799659, 0) := by
  have ht : val true 130977000 1299838408287056 % d22 = 1299838408287056 := by
    apply val_ret d22 130977000 1299838408287056 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 45722255 (1299838408287056, 1) = (538372240057925, 0) := by
    exact sj87_3_0
  unfold fullWord
  rw [run_forward d22 (by decide) true 2665262255 130977000 45722255 0 1299838408287056 1 (538372240057925, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj87_4_0 : run d22 false 250000000 (843863511799659, 0) = (1476310944827784, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj87_4_1 : run d22 false 57676255 (1476310944827784, 1) = (319208336012787, 0) := by
  rw [← smallRun_eq d22 false 57676255 23]
  decide +kernel

private theorem tj87_4 : fullWord d22 2665262255 (843863511799659, 0) (false, 79721795) = (1133560414570958, 0) := by
  have ht : val false 1178793000 843863511799659 % d22 = 843863511799659 := by
    apply val_ret d22 1178793000 843863511799659 false 1429240834271251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 307676255 (843863511799659, 0) = (319208336012787, 0) := by
    exact (joinRun d22 false 307676255 250000000 57676255 (843863511799659, 0) (1476310944827784, 1) (319208336012787, 0) (by decide) (by decide) sj87_4_0 sj87_4_1)
  unfold fullWord
  rw [run_forward d22 (by decide) false 2665262255 1178793000 307676255 0 843863511799659 0 (319208336012787, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj87_5_0 : run d22 true 85254745 (1206440134694936, 0) = (1133560414570958, 0) := by
  rw [← smallRun_eq d22 true 85254745 24]
  decide +kernel

private theorem tj87_5 : fullWord d22 2665262255 (1133560414570958, 0) (true, 1237940039285380272106956538) = (298421340864327, 1) := by
  have ht : val true 196465500 1206440134694936 % d22 = 1206440134694936 := by
    apply val_ret d22 196465500 1206440134694936 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 85254745 (1206440134694936, 0) = (1133560414570958, 0) := by
    exact sj87_5_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 2665262255 196465500 85254745 0 1206440134694936 0 (1133560414570958, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj87_6_0 : run d22 false 85254745 (1465870074944661, 1) = (298421340864327, 1) := by
  rw [← smallRun_eq d22 false 85254745 24]
  decide +kernel

private theorem tj87_6 : fullWord d22 2665262255 (298421340864327, 1) (false, 75289668849) = (288525425936913, 1) := by
  have ht : val false 196465500 1465870074944661 % d22 = 1465870074944661 := by
    apply val_ret d22 196465500 1465870074944661 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 85254745 (1465870074944661, 1) = (298421340864327, 1) := by
    exact sj87_6_0
  unfold fullWord
  rw [run_backward d22 (by decide) false 2665262255 196465500 85254745 0 1465870074944661 1 (298421340864327, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj87_7_0 : run d22 true 250000000 (1533880315306876, 0) = (1935844828490626, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj87_7_1 : run d22 true 250000000 (1935844828490626, 1) = (319738938328126, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj87_7_2 : run d22 true 250000000 (319738938328126, 0) = (111023185237501, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj87_7_3 : run d22 true 121116745 (111023185237501, 1) = (288525425936913, 1) := by
  rw [← smallRun_eq d22 true 121116745 24]
  decide +kernel

private theorem tj87_7 : fullWord d22 2665262255 (288525425936913, 1) (true, 1237940039285378675180735494) = (712289048093468, 0) := by
  have ht : val true 1768189500 1533880315306876 % d22 = 1533880315306876 := by
    apply val_ret d22 1768189500 1533880315306876 true 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 871116745 (1533880315306876, 0) = (288525425936913, 1) := by
    exact (joinRun d22 true 871116745 750000000 121116745 (1533880315306876, 0) (111023185237501, 1) (288525425936913, 1) (by decide) (by decide) (joinRun d22 true 750000000 500000000 250000000 (1533880315306876, 0) (319738938328126, 0) (111023185237501, 1) (by decide) (by decide) (joinRun d22 true 500000000 250000000 250000000 (1533880315306876, 0) (1935844828490626, 1) (319738938328126, 0) (by decide) (by decide) sj87_7_0 sj87_7_1) sj87_7_2) sj87_7_3)
  unfold fullWord
  rw [run_backward d22 (by decide) true 2665262255 1768189500 871116745 0 1533880315306876 0 (288525425936913, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj87_8_0 : run d22 false 250000000 (1648761181498399, 1) = (1991877484712149, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj87_8_1 : run d22 false 250000000 (1991877484712149, 1) = (430564069745899, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj87_8_2 : run d22 false 250000000 (430564069745899, 0) = (694354759779649, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj87_8_3 : run d22 false 121116745 (694354759779649, 1) = (712289048093468, 0) := by
  rw [← smallRun_eq d22 false 121116745 24]
  decide +kernel

private theorem tj87_8 : fullWord d22 2665262255 (712289048093468, 0) (false, 27188611869880) = (1194826501494131, 1) := by
  have ht : val false 1768189500 1648761181498399 % d22 = 1648761181498399 := by
    apply val_ret d22 1768189500 1648761181498399 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 871116745 (1648761181498399, 1) = (712289048093468, 0) := by
    exact (joinRun d22 false 871116745 750000000 121116745 (1648761181498399, 1) (694354759779649, 1) (712289048093468, 0) (by decide) (by decide) (joinRun d22 false 750000000 500000000 250000000 (1648761181498399, 1) (430564069745899, 0) (694354759779649, 1) (by decide) (by decide) (joinRun d22 false 500000000 250000000 250000000 (1648761181498399, 1) (1991877484712149, 1) (430564069745899, 0) (by decide) (by decide) sj87_8_0 sj87_8_1) sj87_8_2) sj87_8_3)
  unfold fullWord
  rw [run_backward d22 (by decide) false 2665262255 1768189500 871116745 0 1648761181498399 1 (712289048093468, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj87_9_0 : run d22 true 250000000 (1194826501494131, 1) = (1633008953433506, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj87_9_1 : run d22 true 57676255 (1633008953433506, 0) = (1669343047440275, 1) := by
  rw [← smallRun_eq d22 true 57676255 23]
  decide +kernel

private theorem tj87_9 : fullWord d22 2665262255 (1194826501494131, 1) (true, 1237940039285007173899321693) = (1155099377267043, 0) := by
  have ht : val true 589396500 1194826501494131 % d22 = 1194826501494131 := by
    apply val_ret d22 589396500 1194826501494131 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 307676255 (1194826501494131, 1) = (1669343047440275, 1) := by
    exact (joinRun d22 true 307676255 250000000 57676255 (1194826501494131, 1) (1633008953433506, 0) (1669343047440275, 1) (by decide) (by decide) sj87_9_0 sj87_9_1)
  unfold fullWord
  rw [run_forward d22 (by decide) true 2665262255 589396500 307676255 0 1194826501494131 1 (1669343047440275, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj87_10_0 : run d22 false 250000000 (1155099377267043, 0) = (2009685049385793, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj87_10_1 : run d22 false 57676255 (2009685049385793, 1) = (723563601360249, 0) := by
  rw [← smallRun_eq d22 false 57676255 23]
  decide +kernel

private theorem tj87_10 : fullWord d22 2665262255 (1155099377267043, 0) (false, 4154823851430524) = (1783885878403550, 0) := by
  have ht : val false 589396500 1155099377267043 % d22 = 1155099377267043 := by
    apply val_ret d22 589396500 1155099377267043 false 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 307676255 (1155099377267043, 0) = (723563601360249, 0) := by
    exact (joinRun d22 false 307676255 250000000 57676255 (1155099377267043, 0) (2009685049385793, 1) (723563601360249, 0) (by decide) (by decide) sj87_10_0 sj87_10_1)
  unfold fullWord
  rw [run_forward d22 (by decide) false 2665262255 589396500 307676255 0 1155099377267043 0 (723563601360249, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj87_11_0 : run d22 true 85254745 (1243891939776992, 0) = (1783885878403550, 0) := by
  rw [← smallRun_eq d22 true 85254745 24]
  decide +kernel

private theorem tj87_11 : fullWord d22 2665262255 (1783885878403550, 0) (true, 1237940039247779739812264479) = (902509556754312, 0) := by
  have ht : val true 196465500 1243891939776992 % d22 = 1243891939776992 := by
    apply val_ret d22 196465500 1243891939776992 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 85254745 (1243891939776992, 0) = (1783885878403550, 0) := by
    exact sj87_11_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 2665262255 196465500 85254745 0 1243891939776992 0 (1783885878403550, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj87_12_0 : run d22 false 85254745 (1534898183627016, 1) = (902509556754312, 0) := by
  rw [← smallRun_eq d22 false 85254745 24]
  decide +kernel

private theorem tj87_12 : fullWord d22 2665262255 (902509556754312, 0) (false, 276019109275035345) = (1869640301656554, 1) := by
  have ht : val false 196465500 1534898183627016 % d22 = 1534898183627016 := by
    apply val_ret d22 196465500 1534898183627016 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 85254745 (1534898183627016, 1) = (902509556754312, 0) := by
    exact sj87_12_0
  unfold fullWord
  rw [run_backward d22 (by decide) false 2665262255 196465500 85254745 0 1534898183627016 1 (902509556754312, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj87_13_0 : run d22 true 163840945 (148807620942739, 1) = (1869640301656554, 1) := by
  rw [← smallRun_eq d22 true 163840945 25]
  decide +kernel

private theorem tj87_13 : fullWord d22 2665262255 (1869640301656554, 1) (true, 1237940037650399577652540768) = (1390732841639054, 0) := by
  have ht : val true 353637900 148807620942739 % d22 = 148807620942739 := by
    apply val_ret d22 353637900 148807620942739 true 731435015185876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 163840945 (148807620942739, 1) = (1869640301656554, 1) := by
    exact sj87_13_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 2665262255 353637900 163840945 0 148807620942739 1 (1869640301656554, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj87_14_0 : run d22 false 250000000 (1831062785412772, 1) = (1679124166334647, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj87_14_1 : run d22 false 250000000 (1679124166334647, 0) = (681651364700272, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj87_14_2 : run d22 false 250000000 (681651364700272, 1) = (334731365079022, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj87_14_3 : run d22 false 121116745 (334731365079022, 1) = (1390732841639054, 0) := by
  rw [← smallRun_eq d22 false 121116745 24]
  decide +kernel

private theorem tj87_14 : fullWord d22 2665262255 (1390732841639054, 0) (false, 7744654310169576799) = (626563768715102, 1) := by
  have ht : val false 1768189500 1831062785412772 % d22 = 1831062785412772 := by
    apply val_ret d22 1768189500 1831062785412772 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 871116745 (1831062785412772, 1) = (1390732841639054, 0) := by
    exact (joinRun d22 false 871116745 750000000 121116745 (1831062785412772, 1) (334731365079022, 1) (1390732841639054, 0) (by decide) (by decide) (joinRun d22 false 750000000 500000000 250000000 (1831062785412772, 1) (681651364700272, 1) (334731365079022, 1) (by decide) (by decide) (joinRun d22 false 500000000 250000000 250000000 (1831062785412772, 1) (1679124166334647, 0) (681651364700272, 1) (by decide) (by decide) sj87_14_0 sj87_14_1) sj87_14_2) sj87_14_3)
  unfold fullWord
  rw [run_backward d22 (by decide) false 2665262255 1768189500 871116745 0 1831062785412772 1 (1390732841639054, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj87_15_0 : run d22 true 250000000 (626563768715102, 1) = (1116467720140727, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj87_15_1 : run d22 true 57676255 (1116467720140727, 1) = (355503322328, 0) := by
  rw [← smallRun_eq d22 true 57676255 23]
  decide +kernel

private theorem tj87_15 : fullWord d22 2665262255 (626563768715102, 1) (true, 1237940010345796877563676464) = (460111189020561, 1) := by
  have ht : val true 589396500 626563768715102 % d22 = 626563768715102 := by
    apply val_ret d22 589396500 626563768715102 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 307676255 (626563768715102, 1) = (355503322328, 0) := by
    exact (joinRun d22 true 307676255 250000000 57676255 (626563768715102, 1) (1116467720140727, 1) (355503322328, 0) (by decide) (by decide) sj87_15_0 sj87_15_1)
  unfold fullWord
  rw [run_forward d22 (by decide) true 2665262255 589396500 307676255 0 626563768715102 1 (355503322328, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj87_16_0 : run d22 false 85254745 (696031274117673, 1) = (460111189020561, 1) := by
  rw [← smallRun_eq d22 false 85254745 24]
  decide +kernel

private theorem tj87_16 : fullWord d22 2665262255 (460111189020561, 1) (false, 83637381699544802975) = (26990789839352, 1) := by
  have ht : val false 196465500 696031274117673 % d22 = 696031274117673 := by
    apply val_ret d22 196465500 696031274117673 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 85254745 (696031274117673, 1) = (460111189020561, 1) := by
    exact sj87_16_0
  unfold fullWord
  rw [run_backward d22 (by decide) false 2665262255 196465500 85254745 0 696031274117673 1 (460111189020561, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj87_17_0 : run d22 true 45722255 (26990789839352, 1) = (1764361494008828, 0) := by
  rw [← smallRun_eq d22 true 45722255 23]
  decide +kernel

private theorem tj87_17 : fullWord d22 2665262255 (26990789839352, 1) (true, 1237939857620400754202048128) = (42618540387600, 0) := by
  have ht : val true 130977000 26990789839352 % d22 = 26990789839352 := by
    apply val_ret d22 130977000 26990789839352 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 45722255 (26990789839352, 1) = (1764361494008828, 0) := by
    exact sj87_17_0
  unfold fullWord
  rw [run_forward d22 (by decide) true 2665262255 130977000 45722255 0 26990789839352 1 (1764361494008828, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj87_18_0 : run d22 false 316895 (42618540387600, 0) = (1601584072595550, 0) := by
  rw [← smallRun_eq d22 false 316895 16]
  decide +kernel

private theorem tj87_18 : fullWord d22 2665262255 (42618540387600, 0) (false, 284093315901811468799) = (806371963991999, 1) := by
  have ht : val false 1746360 42618540387600 % d22 = 42618540387600 := by
    apply val_ret d22 1746360 42618540387600 false 1714030304211226 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 316895 (42618540387600, 0) = (1601584072595550, 0) := by
    exact sj87_18_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 2665262255 1746360 316895 0 42618540387600 0 (1601584072595550, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj87_19_0 : run d22 true 15745 (2067569630878499, 0) = (806371963991999, 1) := by
  rw [← smallRun_eq d22 true 15745 11]
  decide +kernel

private theorem tj87_19 : fullWord d22 2665262255 (806371963991999, 1) (true, 1237939740653477411682740224) = (1361585081666250, 1) := by
  have ht : val true 83160 2067569630878499 % d22 = 2067569630878499 := by
    apply val_ret d22 83160 2067569630878499 true 1612949955967351 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 15745 (2067569630878499, 0) = (806371963991999, 1) := by
    exact sj87_19_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 2665262255 83160 15745 0 2067569630878499 0 (806371963991999, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj87_20_0 : run d22 false 95 (1361585081666250, 1) = (21501586181250, 1) := by
  rw [← smallRun_eq d22 false 95 4]
  decide +kernel

private theorem tj87_20 : fullWord d22 2665262255 (1361585081666250, 1) (false, 186244810780170239999) = (1559171819204999, 1) := by
  have ht : val false 3960 1361585081666250 % d22 = 1361585081666250 := by
    apply val_ret d22 3960 1361585081666250 false 54120778311601 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 95 (1361585081666250, 1) = (21501586181250, 1) := by
    exact sj87_20_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 2665262255 3960 95 0 1361585081666250 1 (21501586181250, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj87_21_0 : run d22 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
  rw [← smallRun_eq d22 true 5 0]
  decide +kernel

private theorem tj87_21 : fullWord d22 2665262255 (1559171819204999, 1) (true, 1237939988194438103189684224) = (0, 0) := by
  have ht : val true 10 584689432201874 % d22 = 584689432201874 := by
    apply val_ret d22 10 584689432201874 true 1024 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
    exact sj87_21_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 2665262255 10 5 0 584689432201874 0 (1559171819204999, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj87_22_0 : run d22 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d22 false 1 0]
  decide +kernel

private theorem tj87_22 : fullWord d22 2665262255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d22 = 0 := by
    apply val_ret d22 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1 (0, 0) = (0, 0) := by
    exact sj87_22_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 2665262255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c87 : wt ((2^2665262345).descFactorial 22/d22)%2=0 := by
  have hf := falling22 (2^(2665262345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 2665262345-90+90=2665262345 by decide] at hf
  rw [← fullEval d22 22 2665262345 word22 (by decide) (by decide) (by dsimp only [word22]; decide) hf]
  rw [show 2665262345-90=2665262255 by decide]
  simp only [word22, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj87_0, tj87_1, tj87_2, tj87_3, tj87_4, tj87_5, tj87_6, tj87_7, tj87_8, tj87_9, tj87_10, tj87_11, tj87_12, tj87_13, tj87_14, tj87_15, tj87_16, tj87_17, tj87_18, tj87_19, tj87_20, tj87_21, tj87_22]

private theorem sj108_0_0 : run d22 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d22 false 1 0]
  decide +kernel

private theorem tj108_0 : fullWord d22 3308240255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d22 = 0 := by
    apply val_ret d22 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1 (0, 0) = (0, 0) := by
    exact sj108_0_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 3308240255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj108_1_0 : run d22 true 250000000 (0, 0) = (1060286469556875, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj108_1_1 : run d22 true 250000000 (1060286469556875, 0) = (306139762025625, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj108_1_2 : run d22 true 250000000 (306139762025625, 0) = (574816136895000, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj108_1_3 : run d22 true 250000000 (574816136895000, 1) = (722764633655625, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj108_1_4 : run d22 true 250000000 (722764633655625, 0) = (2082900355758750, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj108_1_5 : run d22 true 250000000 (2082900355758750, 1) = (517929848060625, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj108_1_6 : run d22 true 250000000 (517929848060625, 1) = (286868892750000, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj108_1_7 : run d22 true 250000000 (286868892750000, 0) = (1036137506126250, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj108_1_8 : run d22 true 250000000 (1036137506126250, 1) = (1601265442651875, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj108_1_9 : run d22 true 250000000 (1601265442651875, 0) = (195580324128750, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj108_1_10 : run d22 true 250000000 (195580324128750, 0) = (492388359560625, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj108_1_11 : run d22 true 250000000 (492388359560625, 0) = (368734704463125, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj108_1_12 : run d22 true 250000000 (368734704463125, 1) = (1192772812295625, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj108_1_13 : run d22 true 58240255 (1192772812295625, 1) = (1845594179942467, 1) := by
  rw [← smallRun_eq d22 true 58240255 23]
  decide +kernel

private theorem tj108_1 : fullWord d22 3308240255 (0, 0) (true, 1237940039285380274899123993) = (1148352548267726, 1) := by
  have ht : val true 3536379000 0 % d22 = 0 := by
    apply val_ret d22 3536379000 0 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 3308240255 (0, 0) = (1845594179942467, 1) := by
    exact (joinRun d22 true 3308240255 3250000000 58240255 (0, 0) (1192772812295625, 1) (1845594179942467, 1) (by decide) (by decide) (joinRun d22 true 3250000000 3000000000 250000000 (0, 0) (368734704463125, 1) (1192772812295625, 1) (by decide) (by decide) (joinRun d22 true 3000000000 2750000000 250000000 (0, 0) (492388359560625, 0) (368734704463125, 1) (by decide) (by decide) (joinRun d22 true 2750000000 2500000000 250000000 (0, 0) (195580324128750, 0) (492388359560625, 0) (by decide) (by decide) (joinRun d22 true 2500000000 2250000000 250000000 (0, 0) (1601265442651875, 0) (195580324128750, 0) (by decide) (by decide) (joinRun d22 true 2250000000 2000000000 250000000 (0, 0) (1036137506126250, 1) (1601265442651875, 0) (by decide) (by decide) (joinRun d22 true 2000000000 1750000000 250000000 (0, 0) (286868892750000, 0) (1036137506126250, 1) (by decide) (by decide) (joinRun d22 true 1750000000 1500000000 250000000 (0, 0) (517929848060625, 1) (286868892750000, 0) (by decide) (by decide) (joinRun d22 true 1500000000 1250000000 250000000 (0, 0) (2082900355758750, 1) (517929848060625, 1) (by decide) (by decide) (joinRun d22 true 1250000000 1000000000 250000000 (0, 0) (722764633655625, 0) (2082900355758750, 1) (by decide) (by decide) (joinRun d22 true 1000000000 750000000 250000000 (0, 0) (574816136895000, 1) (722764633655625, 0) (by decide) (by decide) (joinRun d22 true 750000000 500000000 250000000 (0, 0) (306139762025625, 0) (574816136895000, 1) (by decide) (by decide) (joinRun d22 true 500000000 250000000 250000000 (0, 0) (1060286469556875, 0) (306139762025625, 0) (by decide) (by decide) sj108_1_0 sj108_1_1) sj108_1_2) sj108_1_3) sj108_1_4) sj108_1_5) sj108_1_6) sj108_1_7) sj108_1_8) sj108_1_9) sj108_1_10) sj108_1_11) sj108_1_12) sj108_1_13)
  unfold fullWord
  rw [run_forward d22 (by decide) true 3308240255 3536379000 3308240255 0 0 0 (1845594179942467, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj108_2_0 : run d22 false 250000000 (1148352548267726, 1) = (454465157848976, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj108_2_1 : run d22 false 250000000 (454465157848976, 0) = (331896607183976, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj108_2_2 : run d22 false 250000000 (331896607183976, 0) = (1859201189895851, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj108_2_3 : run d22 false 250000000 (1859201189895851, 1) = (458334472673351, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj108_2_4 : run d22 false 250000000 (458334472673351, 1) = (1389756253152101, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj108_2_5 : run d22 false 250000000 (1389756253152101, 1) = (1076398301528351, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj108_2_6 : run d22 false 250000000 (1076398301528351, 0) = (29239203570851, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj108_2_7 : run d22 false 250000000 (29239203570851, 0) = (1922512843142726, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj108_2_8 : run d22 false 250000000 (1922512843142726, 1) = (2067974094861476, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj108_2_9 : run d22 false 250000000 (2067974094861476, 0) = (1056117529168976, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj108_2_10 : run d22 false 250000000 (1056117529168976, 0) = (258539670405851, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj108_2_11 : run d22 false 250000000 (258539670405851, 0) = (128299390393976, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj108_2_12 : run d22 false 250000000 (128299390393976, 1) = (1290631528888976, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj108_2_13 : run d22 false 58240255 (1290631528888976, 1) = (1526480085952768, 0) := by
  rw [← smallRun_eq d22 false 58240255 23]
  decide +kernel

private theorem tj108_2 : fullWord d22 3308240255 (1148352548267726, 1) (false, 25024) = (2079424317889556, 1) := by
  have ht : val false 3536379000 1148352548267726 % d22 = 1148352548267726 := by
    apply val_ret d22 3536379000 1148352548267726 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 3308240255 (1148352548267726, 1) = (1526480085952768, 0) := by
    exact (joinRun d22 false 3308240255 3250000000 58240255 (1148352548267726, 1) (1290631528888976, 1) (1526480085952768, 0) (by decide) (by decide) (joinRun d22 false 3250000000 3000000000 250000000 (1148352548267726, 1) (128299390393976, 1) (1290631528888976, 1) (by decide) (by decide) (joinRun d22 false 3000000000 2750000000 250000000 (1148352548267726, 1) (258539670405851, 0) (128299390393976, 1) (by decide) (by decide) (joinRun d22 false 2750000000 2500000000 250000000 (1148352548267726, 1) (1056117529168976, 0) (258539670405851, 0) (by decide) (by decide) (joinRun d22 false 2500000000 2250000000 250000000 (1148352548267726, 1) (2067974094861476, 0) (1056117529168976, 0) (by decide) (by decide) (joinRun d22 false 2250000000 2000000000 250000000 (1148352548267726, 1) (1922512843142726, 1) (2067974094861476, 0) (by decide) (by decide) (joinRun d22 false 2000000000 1750000000 250000000 (1148352548267726, 1) (29239203570851, 0) (1922512843142726, 1) (by decide) (by decide) (joinRun d22 false 1750000000 1500000000 250000000 (1148352548267726, 1) (1076398301528351, 0) (29239203570851, 0) (by decide) (by decide) (joinRun d22 false 1500000000 1250000000 250000000 (1148352548267726, 1) (1389756253152101, 1) (1076398301528351, 0) (by decide) (by decide) (joinRun d22 false 1250000000 1000000000 250000000 (1148352548267726, 1) (458334472673351, 1) (1389756253152101, 1) (by decide) (by decide) (joinRun d22 false 1000000000 750000000 250000000 (1148352548267726, 1) (1859201189895851, 1) (458334472673351, 1) (by decide) (by decide) (joinRun d22 false 750000000 500000000 250000000 (1148352548267726, 1) (331896607183976, 0) (1859201189895851, 1) (by decide) (by decide) (joinRun d22 false 500000000 250000000 250000000 (1148352548267726, 1) (454465157848976, 0) (331896607183976, 0) (by decide) (by decide) sj108_2_0 sj108_2_1) sj108_2_2) sj108_2_3) sj108_2_4) sj108_2_5) sj108_2_6) sj108_2_7) sj108_2_8) sj108_2_9) sj108_2_10) sj108_2_11) sj108_2_12) sj108_2_13)
  unfold fullWord
  rw [run_forward d22 (by decide) false 3308240255 3536379000 3308240255 0 1148352548267726 1 (1526480085952768, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj108_3_0 : run d22 true 97161745 (1512854627061050, 0) = (2079424317889556, 1) := by
  rw [← smallRun_eq d22 true 97161745 24]
  decide +kernel

private theorem tj108_3 : fullWord d22 3308240255 (2079424317889556, 1) (true, 1237940039285380274897434459) = (1818345898802784, 1) := by
  have ht : val true 130977000 1512854627061050 % d22 = 1512854627061050 := by
    apply val_ret d22 130977000 1512854627061050 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 97161745 (1512854627061050, 0) = (2079424317889556, 1) := by
    exact sj108_3_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 3308240255 130977000 97161745 0 1512854627061050 0 (2079424317889556, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj108_4_0 : run d22 false 250000000 (1818345898802784, 1) = (306932080424034, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj108_4_1 : run d22 false 250000000 (306932080424034, 0) = (479566647975909, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj108_4_2 : run d22 false 250000000 (479566647975909, 0) = (327399146507784, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj108_4_3 : run d22 false 200654255 (327399146507784, 0) = (1878380155217787, 0) := by
  rw [← smallRun_eq d22 false 200654255 25]
  decide +kernel

private theorem tj108_4 : fullWord d22 3308240255 (1818345898802784, 1) (false, 79721795) = (548870982369083, 1) := by
  have ht : val false 1178793000 1818345898802784 % d22 = 1818345898802784 := by
    apply val_ret d22 1178793000 1818345898802784 false 1429240834271251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 950654255 (1818345898802784, 1) = (1878380155217787, 0) := by
    exact (joinRun d22 false 950654255 750000000 200654255 (1818345898802784, 1) (327399146507784, 0) (1878380155217787, 0) (by decide) (by decide) (joinRun d22 false 750000000 500000000 250000000 (1818345898802784, 1) (479566647975909, 0) (327399146507784, 0) (by decide) (by decide) (joinRun d22 false 500000000 250000000 250000000 (1818345898802784, 1) (306932080424034, 0) (479566647975909, 0) (by decide) (by decide) sj108_4_0 sj108_4_1) sj108_4_2) sj108_4_3)
  unfold fullWord
  rw [run_forward d22 (by decide) false 3308240255 1178793000 950654255 0 1818345898802784 1 (1878380155217787, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj108_5_0 : run d22 true 164792255 (548870982369083, 1) = (1401336612095561, 1) := by
  rw [← smallRun_eq d22 true 164792255 25]
  decide +kernel

private theorem tj108_5 : fullWord d22 3308240255 (548870982369083, 1) (true, 1237940039285380272106956538) = (493317818264952, 1) := by
  have ht : val true 196465500 548870982369083 % d22 = 548870982369083 := by
    apply val_ret d22 196465500 548870982369083 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 164792255 (548870982369083, 1) = (1401336612095561, 1) := by
    exact sj108_5_0
  unfold fullWord
  rw [run_forward d22 (by decide) true 3308240255 196465500 164792255 0 548870982369083 1 (1401336612095561, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj108_6_0 : run d22 false 164792255 (493317818264952, 1) = (1660766552345286, 0) := by
  rw [← smallRun_eq d22 false 164792255 25]
  decide +kernel

private theorem tj108_6 : fullWord d22 3308240255 (493317818264952, 1) (false, 75289668849) = (483421903337538, 0) := by
  have ht : val false 196465500 493317818264952 % d22 = 493317818264952 := by
    apply val_ret d22 196465500 493317818264952 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 164792255 (493317818264952, 1) = (1660766552345286, 0) := by
    exact sj108_6_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 3308240255 196465500 164792255 0 493317818264952 1 (1660766552345286, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj108_7_0 : run d22 true 228138745 (949190883105001, 1) = (483421903337538, 0) := by
  rw [← smallRun_eq d22 true 228138745 25]
  decide +kernel

private theorem tj108_7 : fullWord d22 3308240255 (483421903337538, 0) (true, 1237940039285378675180735494) = (127599615891593, 1) := by
  have ht : val true 1768189500 949190883105001 % d22 = 949190883105001 := by
    apply val_ret d22 1768189500 949190883105001 true 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 228138745 (949190883105001, 1) = (483421903337538, 0) := by
    exact sj108_7_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 3308240255 1768189500 228138745 0 949190883105001 1 (483421903337538, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj108_8_0 : run d22 false 228138745 (479382317094649, 1) = (127599615891593, 1) := by
  rw [← smallRun_eq d22 false 228138745 25]
  decide +kernel

private theorem tj108_8 : fullWord d22 3308240255 (127599615891593, 1) (false, 27188611869880) = (25447637090381, 1) := by
  have ht : val false 1768189500 479382317094649 % d22 = 479382317094649 := by
    apply val_ret d22 1768189500 479382317094649 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 228138745 (479382317094649, 1) = (127599615891593, 1) := by
    exact sj108_8_0
  unfold fullWord
  rw [run_backward d22 (by decide) false 3308240255 1768189500 228138745 0 479382317094649 1 (127599615891593, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj108_9_0 : run d22 true 228138745 (305067705635900, 0) = (25447637090381, 1) := by
  rw [← smallRun_eq d22 true 228138745 25]
  decide +kernel

private theorem tj108_9 : fullWord d22 3308240255 (25447637090381, 1) (true, 1237940039285007173899321693) = (1934685286869543, 1) := by
  have ht : val true 589396500 305067705635900 % d22 = 305067705635900 := by
    apply val_ret d22 589396500 305067705635900 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 228138745 (305067705635900, 0) = (25447637090381, 1) := by
    exact sj108_9_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 3308240255 589396500 228138745 0 305067705635900 0 (25447637090381, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj108_10_0 : run d22 false 228138745 (333770646558999, 0) = (1934685286869543, 1) := by
  rw [← smallRun_eq d22 false 228138745 25]
  decide +kernel

private theorem tj108_10 : fullWord d22 3308240255 (1934685286869543, 1) (false, 4154823851430524) = (1394092923602300, 0) := by
  have ht : val false 589396500 333770646558999 % d22 = 333770646558999 := by
    apply val_ret d22 589396500 333770646558999 false 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 228138745 (333770646558999, 0) = (1934685286869543, 1) := by
    exact sj108_10_0
  unfold fullWord
  rw [run_backward d22 (by decide) false 3308240255 589396500 228138745 0 333770646558999 0 (1934685286869543, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj108_11_0 : run d22 true 164792255 (1394092923602300, 0) = (2023477849379492, 1) := by
  rw [← smallRun_eq d22 true 164792255 25]
  decide +kernel

private theorem tj108_11 : fullWord d22 3308240255 (1394092923602300, 0) (true, 1237940039247779739812264479) = (1682095466356812, 1) := by
  have ht : val true 196465500 1394092923602300 % d22 = 1394092923602300 := by
    apply val_ret d22 196465500 1394092923602300 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 164792255 (1394092923602300, 0) = (2023477849379492, 1) := by
    exact sj108_11_0
  unfold fullWord
  rw [run_forward d22 (by decide) true 3308240255 196465500 164792255 0 1394092923602300 0 (2023477849379492, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj108_12_0 : run d22 false 164792255 (1682095466356812, 1) = (365519319223266, 1) := by
  rw [← smallRun_eq d22 false 164792255 25]
  decide +kernel

private theorem tj108_12 : fullWord d22 3308240255 (1682095466356812, 1) (false, 276019109275035345) = (700261437252804, 1) := by
  have ht : val false 196465500 1682095466356812 % d22 = 1682095466356812 := by
    apply val_ret d22 196465500 1682095466356812 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 164792255 (1682095466356812, 1) = (365519319223266, 1) := by
    exact sj108_12_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 3308240255 196465500 164792255 0 1682095466356812 1 (365519319223266, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj108_13_0 : run d22 true 228138745 (1707979440147739, 0) = (700261437252804, 1) := by
  rw [← smallRun_eq d22 true 228138745 25]
  decide +kernel

private theorem tj108_13 : fullWord d22 3308240255 (700261437252804, 1) (true, 1237940037650399577652540768) = (806043409437179, 0) := by
  have ht : val true 353637900 1707979440147739 % d22 = 1707979440147739 := by
    apply val_ret d22 353637900 1707979440147739 true 731435015185876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 228138745 (1707979440147739, 0) = (700261437252804, 1) := by
    exact sj108_13_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 3308240255 353637900 228138745 0 1707979440147739 0 (700261437252804, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj108_14_0 : run d22 false 228138745 (2025959262813397, 1) = (806043409437179, 0) := by
  rw [← smallRun_eq d22 false 228138745 25]
  decide +kernel

private theorem tj108_14 : fullWord d22 3308240255 (806043409437179, 0) (false, 7744654310169576799) = (821460246115727, 0) := by
  have ht : val false 1768189500 2025959262813397 % d22 = 2025959262813397 := by
    apply val_ret d22 1768189500 2025959262813397 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 228138745 (2025959262813397, 1) = (806043409437179, 0) := by
    exact sj108_14_0
  unfold fullWord
  rw [run_backward d22 (by decide) false 3308240255 1768189500 228138745 0 2025959262813397 1 (806043409437179, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj108_15_0 : run d22 true 228138745 (195251980722953, 0) = (821460246115727, 0) := by
  rw [← smallRun_eq d22 true 228138745 25]
  decide +kernel

private theorem tj108_15 : fullWord d22 3308240255 (821460246115727, 0) (true, 1237940010345796877563676464) = (655007666421186, 1) := by
  have ht : val true 589396500 195251980722953 % d22 = 195251980722953 := by
    apply val_ret d22 589396500 195251980722953 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 228138745 (195251980722953, 0) = (821460246115727, 0) := by
    exact sj108_15_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 3308240255 589396500 228138745 0 195251980722953 0 (821460246115727, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj108_16_0 : run d22 false 164792255 (655007666421186, 1) = (111341841915798, 0) := by
  rw [← smallRun_eq d22 false 164792255 25]
  decide +kernel

private theorem tj108_16 : fullWord d22 3308240255 (655007666421186, 1) (false, 83637381699544802975) = (1586162609044352, 0) := by
  have ht : val false 196465500 655007666421186 % d22 = 655007666421186 := by
    apply val_ret d22 196465500 655007666421186 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 164792255 (655007666421186, 1) = (111341841915798, 0) := by
    exact sj108_16_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 3308240255 196465500 164792255 0 655007666421186 1 (111341841915798, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj108_17_0 : run d22 true 97161745 (594982629605078, 1) = (1586162609044352, 0) := by
  rw [← smallRun_eq d22 true 97161745 24]
  decide +kernel

private theorem tj108_17 : fullWord d22 3308240255 (1586162609044352, 0) (true, 1237939857620400754202048128) = (1017100927390725, 0) := by
  have ht : val true 130977000 594982629605078 % d22 = 594982629605078 := by
    apply val_ret d22 130977000 594982629605078 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 97161745 (594982629605078, 1) = (1586162609044352, 0) := by
    exact sj108_17_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 3308240255 130977000 97161745 0 594982629605078 1 (1586162609044352, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj108_18_0 : run d22 false 634415 (1017100927390725, 0) = (237308730791175, 0) := by
  rw [← smallRun_eq d22 false 634415 17]
  decide +kernel

private theorem tj108_18 : fullWord d22 3308240255 (1017100927390725, 0) (false, 284093315901811468799) = (1585957873594499, 1) := by
  have ht : val false 1746360 1017100927390725 % d22 = 1017100927390725 := by
    apply val_ret d22 1746360 1017100927390725 false 1714030304211226 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 634415 (1017100927390725, 0) = (237308730791175, 0) := by
    exact sj108_18_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 3308240255 1746360 634415 0 1017100927390725 0 (237308730791175, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj108_19_0 : run d22 true 30865 (1677776676077249, 0) = (1585957873594499, 1) := by
  rw [← smallRun_eq d22 true 30865 12]
  decide +kernel

private theorem tj108_19 : fullWord d22 3308240255 (1585957873594499, 1) (true, 1237939740653477411682740224) = (971792126865000, 0) := by
  have ht : val true 83160 1677776676077249 % d22 = 1677776676077249 := by
    apply val_ret d22 83160 1677776676077249 true 1612949955967351 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 30865 (1677776676077249, 0) = (1585957873594499, 1) := by
    exact sj108_19_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 3308240255 83160 30865 0 1677776676077249 0 (1585957873594499, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj108_20_0 : run d22 false 815 (971792126865000, 0) = (21501586181250, 1) := by
  rw [← smallRun_eq d22 false 815 7]
  decide +kernel

private theorem tj108_20 : fullWord d22 3308240255 (971792126865000, 0) (false, 186244810780170239999) = (1559171819204999, 1) := by
  have ht : val false 3960 971792126865000 % d22 = 971792126865000 := by
    apply val_ret d22 3960 971792126865000 false 54120778311601 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 815 (971792126865000, 0) = (21501586181250, 1) := by
    exact sj108_20_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 3308240255 3960 815 0 971792126865000 0 (21501586181250, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj108_21_0 : run d22 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
  rw [← smallRun_eq d22 true 5 0]
  decide +kernel

private theorem tj108_21 : fullWord d22 3308240255 (1559171819204999, 1) (true, 1237939988194438103189684224) = (0, 0) := by
  have ht : val true 10 584689432201874 % d22 = 584689432201874 := by
    apply val_ret d22 10 584689432201874 true 1024 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
    exact sj108_21_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 3308240255 10 5 0 584689432201874 0 (1559171819204999, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj108_22_0 : run d22 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d22 false 1 0]
  decide +kernel

private theorem tj108_22 : fullWord d22 3308240255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d22 = 0 := by
    apply val_ret d22 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1 (0, 0) = (0, 0) := by
    exact sj108_22_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 3308240255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c108 : wt ((2^3308240345).descFactorial 22/d22)%2=0 := by
  have hf := falling22 (2^(3308240345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 3308240345-90+90=3308240345 by decide] at hf
  rw [← fullEval d22 22 3308240345 word22 (by decide) (by decide) (by dsimp only [word22]; decide) hf]
  rw [show 3308240345-90=3308240255 by decide]
  simp only [word22, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj108_0, tj108_1, tj108_2, tj108_3, tj108_4, tj108_5, tj108_6, tj108_7, tj108_8, tj108_9, tj108_10, tj108_11, tj108_12, tj108_13, tj108_14, tj108_15, tj108_16, tj108_17, tj108_18, tj108_19, tj108_20, tj108_21, tj108_22]

private theorem sj150_0_0 : run d22 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d22 false 1 0]
  decide +kernel

private theorem tj150_0 : fullWord d22 4594196255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d22 = 0 := by
    apply val_ret d22 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1 (0, 0) = (0, 0) := by
    exact sj150_0_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 4594196255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj150_1_0 : run d22 true 250000000 (1066008270339967, 0) = (324499508190592, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj150_1_1 : run d22 true 250000000 (324499508190592, 1) = (621139213819342, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj150_1_2 : run d22 true 250000000 (621139213819342, 0) = (1409342262591217, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj150_1_3 : run d22 true 250000000 (1409342262591217, 1) = (1804684964940592, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj150_1_4 : run d22 true 250000000 (1804684964940592, 1) = (1234204642419967, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj150_1_5 : run d22 true 250000000 (1234204642419967, 0) = (1785777117011842, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj150_1_6 : run d22 true 250000000 (1785777117011842, 1) = (375112267262467, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj150_1_7 : run d22 true 250000000 (375112267262467, 0) = (1060278830985592, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj150_1_8 : run d22 true 250000000 (1060278830985592, 0) = (1012636938576217, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj150_1_9 : run d22 true 228561745 (1012636938576217, 0) = (0, 0) := by
  rw [← smallRun_eq d22 true 228561745 25]
  decide +kernel

private theorem tj150_1 : fullWord d22 4594196255 (0, 0) (true, 1237940039285380274899123993) = (368766638665226, 1) := by
  have ht : val true 3536379000 1066008270339967 % d22 = 1066008270339967 := by
    apply val_ret d22 3536379000 1066008270339967 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 2478561745 (1066008270339967, 0) = (0, 0) := by
    exact (joinRun d22 true 2478561745 2250000000 228561745 (1066008270339967, 0) (1012636938576217, 0) (0, 0) (by decide) (by decide) (joinRun d22 true 2250000000 2000000000 250000000 (1066008270339967, 0) (1060278830985592, 0) (1012636938576217, 0) (by decide) (by decide) (joinRun d22 true 2000000000 1750000000 250000000 (1066008270339967, 0) (375112267262467, 0) (1060278830985592, 0) (by decide) (by decide) (joinRun d22 true 1750000000 1500000000 250000000 (1066008270339967, 0) (1785777117011842, 1) (375112267262467, 0) (by decide) (by decide) (joinRun d22 true 1500000000 1250000000 250000000 (1066008270339967, 0) (1234204642419967, 0) (1785777117011842, 1) (by decide) (by decide) (joinRun d22 true 1250000000 1000000000 250000000 (1066008270339967, 0) (1804684964940592, 1) (1234204642419967, 0) (by decide) (by decide) (joinRun d22 true 1000000000 750000000 250000000 (1066008270339967, 0) (1409342262591217, 1) (1804684964940592, 1) (by decide) (by decide) (joinRun d22 true 750000000 500000000 250000000 (1066008270339967, 0) (621139213819342, 0) (1409342262591217, 1) (by decide) (by decide) (joinRun d22 true 500000000 250000000 250000000 (1066008270339967, 0) (324499508190592, 1) (621139213819342, 0) (by decide) (by decide) sj150_1_0 sj150_1_1) sj150_1_2) sj150_1_3) sj150_1_4) sj150_1_5) sj150_1_6) sj150_1_7) sj150_1_8) sj150_1_9)
  unfold fullWord
  rw [run_backward d22 (by decide) true 4594196255 3536379000 2478561745 0 1066008270339967 0 (0, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj150_2_0 : run d22 false 250000000 (941790653750893, 0) = (2124222287272768, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj150_2_1 : run d22 false 250000000 (2124222287272768, 0) = (471052711935268, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj150_2_2 : run d22 false 250000000 (471052711935268, 1) = (1244572603220893, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj150_2_3 : run d22 false 250000000 (1244572603220893, 0) = (210048801673393, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj150_2_4 : run d22 false 250000000 (210048801673393, 1) = (1476489617533393, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj150_2_5 : run d22 false 250000000 (1476489617533393, 1) = (2106487152341518, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj150_2_6 : run d22 false 250000000 (2106487152341518, 1) = (1353691835957143, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj150_2_7 : run d22 false 250000000 (1353691835957143, 1) = (1162071103123393, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj150_2_8 : run d22 false 250000000 (1162071103123393, 0) = (911438505049018, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj150_2_9 : run d22 false 228561745 (911438505049018, 1) = (368766638665226, 1) := by
  rw [← smallRun_eq d22 false 228561745 25]
  decide +kernel

private theorem tj150_2 : fullWord d22 4594196255 (368766638665226, 1) (false, 25024) = (1494734885687681, 1) := by
  have ht : val false 3536379000 941790653750893 % d22 = 941790653750893 := by
    apply val_ret d22 3536379000 941790653750893 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 2478561745 (941790653750893, 0) = (368766638665226, 1) := by
    exact (joinRun d22 false 2478561745 2250000000 228561745 (941790653750893, 0) (911438505049018, 1) (368766638665226, 1) (by decide) (by decide) (joinRun d22 false 2250000000 2000000000 250000000 (941790653750893, 0) (1162071103123393, 0) (911438505049018, 1) (by decide) (by decide) (joinRun d22 false 2000000000 1750000000 250000000 (941790653750893, 0) (1353691835957143, 1) (1162071103123393, 0) (by decide) (by decide) (joinRun d22 false 1750000000 1500000000 250000000 (941790653750893, 0) (2106487152341518, 1) (1353691835957143, 1) (by decide) (by decide) (joinRun d22 false 1500000000 1250000000 250000000 (941790653750893, 0) (1476489617533393, 1) (2106487152341518, 1) (by decide) (by decide) (joinRun d22 false 1250000000 1000000000 250000000 (941790653750893, 0) (210048801673393, 1) (1476489617533393, 1) (by decide) (by decide) (joinRun d22 false 1000000000 750000000 250000000 (941790653750893, 0) (1244572603220893, 0) (210048801673393, 1) (by decide) (by decide) (joinRun d22 false 750000000 500000000 250000000 (941790653750893, 0) (471052711935268, 1) (1244572603220893, 0) (by decide) (by decide) (joinRun d22 false 500000000 250000000 250000000 (941790653750893, 0) (2124222287272768, 0) (471052711935268, 1) (by decide) (by decide) sj150_2_0 sj150_2_1) sj150_2_2) sj150_2_3) sj150_2_4) sj150_2_5) sj150_2_6) sj150_2_7) sj150_2_8) sj150_2_9)
  unfold fullWord
  rw [run_backward d22 (by decide) false 4594196255 3536379000 2478561745 0 941790653750893 0 (368766638665226, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj150_3_0 : run d22 true 120975745 (1317958149660425, 1) = (1494734885687681, 1) := by
  rw [← smallRun_eq d22 true 120975745 24]
  decide +kernel

private theorem tj150_3 : fullWord d22 4594196255 (1494734885687681, 1) (true, 1237940039285380274897434459) = (1623449421402159, 0) := by
  have ht : val true 130977000 1317958149660425 % d22 = 1317958149660425 := by
    apply val_ret d22 130977000 1317958149660425 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 120975745 (1317958149660425, 1) = (1494734885687681, 1) := by
    exact sj150_3_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 4594196255 130977000 120975745 0 1317958149660425 1 (1494734885687681, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj150_4_0 : run d22 false 120975745 (709001290814037, 1) = (1623449421402159, 0) := by
  rw [← smallRun_eq d22 false 120975745 24]
  decide +kernel

private theorem tj150_4 : fullWord d22 4594196255 (1623449421402159, 0) (false, 79721795) = (1523353369372208, 0) := by
  have ht : val false 1178793000 709001290814037 % d22 = 709001290814037 := by
    apply val_ret d22 1178793000 709001290814037 false 1429240834271251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 120975745 (709001290814037, 1) = (1623449421402159, 0) := by
    exact sj150_4_0
  unfold fullWord
  rw [run_backward d22 (by decide) false 4594196255 1178793000 120975745 0 709001290814037 1 (1623449421402159, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj150_5_0 : run d22 true 120975745 (1791129566896811, 1) = (1523353369372208, 0) := by
  rw [← smallRun_eq d22 true 120975745 24]
  decide +kernel

private theorem tj150_5 : fullWord d22 4594196255 (1523353369372208, 0) (true, 1237940039285380272106956538) = (883110773066202, 1) := by
  have ht : val true 196465500 1791129566896811 % d22 = 1791129566896811 := by
    apply val_ret d22 196465500 1791129566896811 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 120975745 (1791129566896811, 1) = (1523353369372208, 0) := by
    exact sj150_5_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 4594196255 196465500 120975745 0 1791129566896811 1 (1523353369372208, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj150_6_0 : run d22 false 120975745 (2050559507146536, 0) = (883110773066202, 1) := by
  rw [← smallRun_eq d22 false 120975745 24]
  decide +kernel

private theorem tj150_6 : fullWord d22 4594196255 (883110773066202, 1) (false, 75289668849) = (873214858138788, 1) := by
  have ht : val false 196465500 2050559507146536 % d22 = 2050559507146536 := by
    apply val_ret d22 196465500 2050559507146536 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 120975745 (2050559507146536, 0) = (883110773066202, 1) := by
    exact sj150_6_0
  unfold fullWord
  rw [run_backward d22 (by decide) false 4594196255 196465500 120975745 0 2050559507146536 0 (883110773066202, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj150_7_0 : run d22 true 250000000 (873214858138788, 1) = (1158442815370038, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj150_7_1 : run d22 true 250000000 (1158442815370038, 0) = (1351611883309413, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj150_7_2 : run d22 true 250000000 (1351611883309413, 0) = (2070238126204413, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj150_7_3 : run d22 true 250000000 (2070238126204413, 1) = (559610852265663, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj150_7_4 : run d22 true 57817255 (559610852265663, 0) = (1923673270108126, 1) := by
  rw [← smallRun_eq d22 true 57817255 23]
  decide +kernel

private theorem tj150_7 : fullWord d22 4594196255 (873214858138788, 1) (true, 1237940039285378675180735494) = (1102082002894718, 1) := by
  have ht : val true 1768189500 873214858138788 % d22 = 873214858138788 := by
    apply val_ret d22 1768189500 873214858138788 true 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 1057817255 (873214858138788, 1) = (1923673270108126, 1) := by
    exact (joinRun d22 true 1057817255 1000000000 57817255 (873214858138788, 1) (559610852265663, 0) (1923673270108126, 1) (by decide) (by decide) (joinRun d22 true 1000000000 750000000 250000000 (873214858138788, 1) (2070238126204413, 1) (559610852265663, 0) (by decide) (by decide) (joinRun d22 true 750000000 500000000 250000000 (873214858138788, 1) (1351611883309413, 0) (2070238126204413, 1) (by decide) (by decide) (joinRun d22 true 500000000 250000000 250000000 (873214858138788, 1) (1158442815370038, 0) (1351611883309413, 0) (by decide) (by decide) sj150_7_0 sj150_7_1) sj150_7_2) sj150_7_3) sj150_7_4)
  unfold fullWord
  rw [run_forward d22 (by decide) true 4594196255 1768189500 1057817255 0 873214858138788 1 (1923673270108126, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj150_8_0 : run d22 false 250000000 (1102082002894718, 1) = (955641945374093, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj150_8_1 : run d22 false 250000000 (955641945374093, 0) = (1037339900978468, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj150_8_2 : run d22 false 250000000 (1037339900978468, 0) = (1014359314716593, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj150_8_3 : run d22 false 250000000 (1014359314716593, 0) = (402558219179093, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj150_8_4 : run d22 false 57817255 (402558219179093, 0) = (284485839694024, 1) := by
  rw [← smallRun_eq d22 false 57817255 23]
  decide +kernel

private theorem tj150_8 : fullWord d22 4594196255 (1102082002894718, 1) (false, 27188611869880) = (1974412411096631, 0) := by
  have ht : val false 1768189500 1102082002894718 % d22 = 1102082002894718 := by
    apply val_ret d22 1768189500 1102082002894718 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1057817255 (1102082002894718, 1) = (284485839694024, 1) := by
    exact (joinRun d22 false 1057817255 1000000000 57817255 (1102082002894718, 1) (402558219179093, 0) (284485839694024, 1) (by decide) (by decide) (joinRun d22 false 1000000000 750000000 250000000 (1102082002894718, 1) (1014359314716593, 0) (402558219179093, 0) (by decide) (by decide) (joinRun d22 false 750000000 500000000 250000000 (1102082002894718, 1) (1037339900978468, 0) (1014359314716593, 0) (by decide) (by decide) (joinRun d22 false 500000000 250000000 250000000 (1102082002894718, 1) (955641945374093, 0) (1037339900978468, 0) (by decide) (by decide) sj150_8_0 sj150_8_1) sj150_8_2) sj150_8_3) sj150_8_4)
  unfold fullWord
  rw [run_forward d22 (by decide) false 4594196255 1768189500 1057817255 0 1102082002894718 1 (284485839694024, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj150_9_0 : run d22 true 120975745 (1864239524840900, 0) = (1974412411096631, 0) := by
  rw [← smallRun_eq d22 true 120975745 24]
  decide +kernel

private theorem tj150_9 : fullWord d22 4594196255 (1974412411096631, 0) (true, 1237940039285007173899321693) = (1349995854667668, 1) := by
  have ht : val true 589396500 1864239524840900 % d22 = 1864239524840900 := by
    apply val_ret d22 589396500 1864239524840900 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 120975745 (1864239524840900, 0) = (1974412411096631, 0) := by
    exact sj150_9_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 4594196255 589396500 120975745 0 1864239524840900 0 (1974412411096631, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj150_10_0 : run d22 false 120975745 (1698045988363374, 1) = (1349995854667668, 1) := by
  rw [← smallRun_eq d22 false 120975745 24]
  decide +kernel

private theorem tj150_10 : fullWord d22 4594196255 (1349995854667668, 1) (false, 4154823851430524) = (614507013999800, 1) := by
  have ht : val false 589396500 1698045988363374 % d22 = 1698045988363374 := by
    apply val_ret d22 589396500 1698045988363374 false 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 120975745 (1698045988363374, 1) = (1349995854667668, 1) := by
    exact sj150_10_0
  unfold fullWord
  rw [run_backward d22 (by decide) false 4594196255 589396500 120975745 0 1698045988363374 1 (1349995854667668, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj150_11_0 : run d22 true 120975745 (1438788417177617, 0) = (614507013999800, 1) := by
  rw [← smallRun_eq d22 true 120975745 24]
  decide +kernel

private theorem tj150_11 : fullWord d22 4594196255 (614507013999800, 1) (true, 1237940039247779739812264479) = (1097406034154937, 1) := by
  have ht : val true 196465500 1438788417177617 % d22 = 1438788417177617 := by
    apply val_ret d22 196465500 1438788417177617 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 120975745 (1438788417177617, 0) = (614507013999800, 1) := by
    exact sj150_11_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 4594196255 196465500 120975745 0 1438788417177617 0 (614507013999800, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj150_12_0 : run d22 false 120975745 (170622841822641, 1) = (1097406034154937, 1) := by
  rw [← smallRun_eq d22 false 120975745 24]
  decide +kernel

private theorem tj150_12 : fullWord d22 4594196255 (1097406034154937, 1) (false, 276019109275035345) = (505364959852179, 1) := by
  have ht : val false 196465500 170622841822641 % d22 = 170622841822641 := by
    apply val_ret d22 196465500 170622841822641 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 120975745 (170622841822641, 1) = (1097406034154937, 1) := by
    exact sj150_12_0
  unfold fullWord
  rw [run_backward d22 (by decide) false 4594196255 196465500 120975745 0 170622841822641 1 (1097406034154937, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj150_13_0 : run d22 true 250000000 (505364959852179, 1) = (1764377615384679, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj150_13_1 : run d22 true 100541455 (1764377615384679, 0) = (538600575743989, 0) := by
  rw [← smallRun_eq d22 true 100541455 24]
  decide +kernel

private theorem tj150_13 : fullWord d22 4594196255 (505364959852179, 1) (true, 1237940037650399577652540768) = (1780525796440304, 1) := by
  have ht : val true 353637900 505364959852179 % d22 = 505364959852179 := by
    apply val_ret d22 353637900 505364959852179 true 731435015185876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 350541455 (505364959852179, 1) = (538600575743989, 0) := by
    exact (joinRun d22 true 350541455 250000000 100541455 (505364959852179, 1) (1764377615384679, 0) (538600575743989, 0) (by decide) (by decide) sj150_13_0 sj150_13_1)
  unfold fullWord
  rw [run_forward d22 (by decide) true 4594196255 353637900 350541455 0 505364959852179 1 (538600575743989, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj150_14_0 : run d22 false 250000000 (1780525796440304, 1) = (267204294756554, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj150_14_1 : run d22 false 250000000 (267204294756554, 1) = (1247045801157179, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj150_14_2 : run d22 false 250000000 (1247045801157179, 1) = (703190162065304, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj150_14_3 : run d22 false 250000000 (703190162065304, 0) = (2110451956011554, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj150_14_4 : run d22 false 57817255 (2110451956011554, 1) = (271890966207772, 0) := by
  rw [← smallRun_eq d22 false 57817255 23]
  decide +kernel

private theorem tj150_14 : fullWord d22 4594196255 (1780525796440304, 1) (false, 7744654310169576799) = (1211253200916977, 0) := by
  have ht : val false 1768189500 1780525796440304 % d22 = 1780525796440304 := by
    apply val_ret d22 1768189500 1780525796440304 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1057817255 (1780525796440304, 1) = (271890966207772, 0) := by
    exact (joinRun d22 false 1057817255 1000000000 57817255 (1780525796440304, 1) (2110451956011554, 1) (271890966207772, 0) (by decide) (by decide) (joinRun d22 false 1000000000 750000000 250000000 (1780525796440304, 1) (703190162065304, 0) (2110451956011554, 1) (by decide) (by decide) (joinRun d22 false 750000000 500000000 250000000 (1780525796440304, 1) (1247045801157179, 1) (703190162065304, 0) (by decide) (by decide) (joinRun d22 false 500000000 250000000 250000000 (1780525796440304, 1) (267204294756554, 1) (1247045801157179, 1) (by decide) (by decide) sj150_14_0 sj150_14_1) sj150_14_2) sj150_14_3) sj150_14_4)
  unfold fullWord
  rw [run_forward d22 (by decide) false 4594196255 1768189500 1057817255 0 1780525796440304 1 (271890966207772, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj150_15_0 : run d22 true 120975745 (585044935524203, 0) = (1211253200916977, 0) := by
  rw [← smallRun_eq d22 true 120975745 24]
  decide +kernel

private theorem tj150_15 : fullWord d22 4594196255 (1211253200916977, 0) (true, 1237940010345796877563676464) = (1044800621222436, 1) := by
  have ht : val true 589396500 585044935524203 % d22 = 585044935524203 := by
    apply val_ret d22 589396500 585044935524203 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 120975745 (585044935524203, 0) = (1211253200916977, 0) := by
    exact sj150_15_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 4594196255 589396500 120975745 0 585044935524203 0 (1211253200916977, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj150_16_0 : run d22 false 120975745 (1085824228918923, 1) = (1044800621222436, 1) := by
  rw [← smallRun_eq d22 false 120975745 24]
  decide +kernel

private theorem tj150_16 : fullWord d22 4594196255 (1044800621222436, 1) (false, 83637381699544802975) = (416783744640602, 0) := by
  have ht : val false 196465500 1085824228918923 % d22 = 1085824228918923 := by
    apply val_ret d22 196465500 1085824228918923 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 120975745 (1085824228918923, 1) = (1044800621222436, 1) := by
    exact sj150_16_0
  unfold fullWord
  rw [run_backward d22 (by decide) false 4594196255 196465500 120975745 0 1085824228918923 1 (1044800621222436, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj150_17_0 : run d22 true 120975745 (400086152204453, 0) = (416783744640602, 0) := by
  rw [← smallRun_eq d22 true 120975745 24]
  decide +kernel

private theorem tj150_17 : fullWord d22 4594196255 (416783744640602, 0) (true, 1237939857620400754202048128) = (822204449990100, 1) := by
  have ht : val true 130977000 400086152204453 % d22 = 400086152204453 := by
    apply val_ret d22 130977000 400086152204453 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 120975745 (400086152204453, 0) = (416783744640602, 0) := by
    exact sj150_17_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 4594196255 130977000 120975745 0 400086152204453 0 (416783744640602, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj150_18_0 : run d22 false 1269455 (822204449990100, 1) = (1796480549996175, 0) := by
  rw [← smallRun_eq d22 false 1269455 18]
  decide +kernel

private theorem tj150_18 : fullWord d22 4594196255 (822204449990100, 1) (false, 284093315901811468799) = (1001268441392624, 1) := by
  have ht : val false 1746360 822204449990100 % d22 = 822204449990100 := by
    apply val_ret d22 1746360 822204449990100 false 1714030304211226 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1269455 (822204449990100, 1) = (1796480549996175, 0) := by
    exact sj150_18_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 4594196255 1746360 1269455 0 822204449990100 1 (1796480549996175, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj150_19_0 : run d22 true 61105 (898190766474749, 1) = (1001268441392624, 1) := by
  rw [← smallRun_eq d22 true 61105 13]
  decide +kernel

private theorem tj150_19 : fullWord d22 4594196255 (1001268441392624, 1) (true, 1237939740653477411682740224) = (192206217262500, 1) := by
  have ht : val true 83160 898190766474749 % d22 = 898190766474749 := by
    apply val_ret d22 83160 898190766474749 true 1612949955967351 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 61105 (898190766474749, 1) = (1001268441392624, 1) := by
    exact sj150_19_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 4594196255 83160 61105 0 898190766474749 1 (1001268441392624, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj150_20_0 : run d22 false 2255 (192206217262500, 1) = (21501586181250, 1) := by
  rw [← smallRun_eq d22 false 2255 9]
  decide +kernel

private theorem tj150_20 : fullWord d22 4594196255 (192206217262500, 1) (false, 186244810780170239999) = (1559171819204999, 1) := by
  have ht : val false 3960 192206217262500 % d22 = 192206217262500 := by
    apply val_ret d22 3960 192206217262500 false 54120778311601 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 2255 (192206217262500, 1) = (21501586181250, 1) := by
    exact sj150_20_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 4594196255 3960 2255 0 192206217262500 1 (21501586181250, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj150_21_0 : run d22 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
  rw [← smallRun_eq d22 true 5 0]
  decide +kernel

private theorem tj150_21 : fullWord d22 4594196255 (1559171819204999, 1) (true, 1237939988194438103189684224) = (0, 0) := by
  have ht : val true 10 584689432201874 % d22 = 584689432201874 := by
    apply val_ret d22 10 584689432201874 true 1024 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
    exact sj150_21_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 4594196255 10 5 0 584689432201874 0 (1559171819204999, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj150_22_0 : run d22 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d22 false 1 0]
  decide +kernel

private theorem tj150_22 : fullWord d22 4594196255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d22 = 0 := by
    apply val_ret d22 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1 (0, 0) = (0, 0) := by
    exact sj150_22_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 4594196255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c150 : wt ((2^4594196345).descFactorial 22/d22)%2=0 := by
  have hf := falling22 (2^(4594196345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 4594196345-90+90=4594196345 by decide] at hf
  rw [← fullEval d22 22 4594196345 word22 (by decide) (by decide) (by dsimp only [word22]; decide) hf]
  rw [show 4594196345-90=4594196255 by decide]
  simp only [word22, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj150_0, tj150_1, tj150_2, tj150_3, tj150_4, tj150_5, tj150_6, tj150_7, tj150_8, tj150_9, tj150_10, tj150_11, tj150_12, tj150_13, tj150_14, tj150_15, tj150_16, tj150_17, tj150_18, tj150_19, tj150_20, tj150_21, tj150_22]

private theorem sj171_0_0 : run d22 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d22 false 1 0]
  decide +kernel

private theorem tj171_0 : fullWord d22 5237174255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d22 = 0 := by
    apply val_ret d22 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1 (0, 0) = (0, 0) := by
    exact sj171_0_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 5237174255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj171_1_0 : run d22 true 250000000 (676215315538717, 0) = (2078567804796217, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj171_1_1 : run d22 true 250000000 (2078567804796217, 1) = (231346259018092, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj171_1_2 : run d22 true 250000000 (231346259018092, 1) = (1019549307789967, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj171_1_3 : run d22 true 250000000 (1019549307789967, 1) = (1414892010139342, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj171_1_4 : run d22 true 250000000 (1414892010139342, 1) = (844411687618717, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj171_1_5 : run d22 true 250000000 (844411687618717, 0) = (1395984162210592, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj171_1_6 : run d22 true 250000000 (1395984162210592, 1) = (2129180563868092, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj171_1_7 : run d22 true 85583745 (2129180563868092, 1) = (0, 0) := by
  rw [← smallRun_eq d22 true 85583745 24]
  decide +kernel

private theorem tj171_1 : fullWord d22 5237174255 (0, 0) (true, 1237940039285380274899123993) = (2122834935270851, 1) := by
  have ht : val true 3536379000 676215315538717 % d22 = 676215315538717 := by
    apply val_ret d22 3536379000 676215315538717 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 1835583745 (676215315538717, 0) = (0, 0) := by
    exact (joinRun d22 true 1835583745 1750000000 85583745 (676215315538717, 0) (2129180563868092, 1) (0, 0) (by decide) (by decide) (joinRun d22 true 1750000000 1500000000 250000000 (676215315538717, 0) (1395984162210592, 1) (2129180563868092, 1) (by decide) (by decide) (joinRun d22 true 1500000000 1250000000 250000000 (676215315538717, 0) (844411687618717, 0) (1395984162210592, 1) (by decide) (by decide) (joinRun d22 true 1250000000 1000000000 250000000 (676215315538717, 0) (1414892010139342, 1) (844411687618717, 0) (by decide) (by decide) (joinRun d22 true 1000000000 750000000 250000000 (676215315538717, 0) (1019549307789967, 1) (1414892010139342, 1) (by decide) (by decide) (joinRun d22 true 750000000 500000000 250000000 (676215315538717, 0) (231346259018092, 1) (1019549307789967, 1) (by decide) (by decide) (joinRun d22 true 500000000 250000000 250000000 (676215315538717, 0) (2078567804796217, 1) (231346259018092, 1) (by decide) (by decide) sj171_1_0 sj171_1_1) sj171_1_2) sj171_1_3) sj171_1_4) sj171_1_5) sj171_1_6) sj171_1_7)
  unfold fullWord
  rw [run_backward d22 (by decide) true 5237174255 3536379000 1835583745 0 676215315538717 0 (0, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj171_2_0 : run d22 false 250000000 (1721376563353393, 1) = (759946945468393, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_2_1 : run d22 false 250000000 (759946945468393, 1) = (1250638621537768, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_2_2 : run d22 false 250000000 (1250638621537768, 1) = (2024158512823393, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_2_3 : run d22 false 250000000 (2024158512823393, 0) = (989634711275893, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_2_4 : run d22 false 250000000 (989634711275893, 1) = (112214275729018, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_2_5 : run d22 false 250000000 (112214275729018, 1) = (742211810537143, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_2_6 : run d22 false 250000000 (742211810537143, 1) = (2133277745559643, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_2_7 : run d22 false 85583745 (2133277745559643, 0) = (2122834935270851, 1) := by
  rw [← smallRun_eq d22 false 85583745 24]
  decide +kernel

private theorem tj171_2 : fullWord d22 5237174255 (2122834935270851, 1) (false, 25024) = (130459543883306, 0) := by
  have ht : val false 3536379000 1721376563353393 % d22 = 1721376563353393 := by
    apply val_ret d22 3536379000 1721376563353393 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1835583745 (1721376563353393, 1) = (2122834935270851, 1) := by
    exact (joinRun d22 false 1835583745 1750000000 85583745 (1721376563353393, 1) (2133277745559643, 0) (2122834935270851, 1) (by decide) (by decide) (joinRun d22 false 1750000000 1500000000 250000000 (1721376563353393, 1) (742211810537143, 1) (2133277745559643, 0) (by decide) (by decide) (joinRun d22 false 1500000000 1250000000 250000000 (1721376563353393, 1) (112214275729018, 1) (742211810537143, 1) (by decide) (by decide) (joinRun d22 false 1250000000 1000000000 250000000 (1721376563353393, 1) (989634711275893, 1) (112214275729018, 1) (by decide) (by decide) (joinRun d22 false 1000000000 750000000 250000000 (1721376563353393, 1) (2024158512823393, 0) (989634711275893, 1) (by decide) (by decide) (joinRun d22 false 750000000 500000000 250000000 (1721376563353393, 1) (1250638621537768, 1) (2024158512823393, 0) (by decide) (by decide) (joinRun d22 false 500000000 250000000 250000000 (1721376563353393, 1) (759946945468393, 1) (1250638621537768, 1) (by decide) (by decide) sj171_2_0 sj171_2_1) sj171_2_2) sj171_2_3) sj171_2_4) sj171_2_5) sj171_2_6) sj171_2_7)
  unfold fullWord
  rw [run_backward d22 (by decide) false 5237174255 3536379000 1835583745 0 1721376563353393 1 (2122834935270851, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj171_3_0 : run d22 true 1905745 (148579285256675, 0) = (130459543883306, 0) := by
  rw [← smallRun_eq d22 true 1905745 18]
  decide +kernel

private theorem tj171_3 : fullWord d22 5237174255 (130459543883306, 0) (true, 1237940039285380274897434459) = (454070556998409, 0) := by
  have ht : val true 130977000 148579285256675 % d22 = 148579285256675 := by
    apply val_ret d22 130977000 148579285256675 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 1905745 (148579285256675, 0) = (130459543883306, 0) := by
    exact sj171_3_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 5237174255 130977000 1905745 0 148579285256675 0 (130459543883306, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj171_4_0 : run d22 false 250000000 (454070556998409, 0) = (1086517990026534, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_4_1 : run d22 false 250000000 (1086517990026534, 1) = (1259152557578409, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_4_2 : run d22 false 22002255 (1259152557578409, 1) = (124311858612162, 0) := by
  rw [← smallRun_eq d22 false 22002255 22]
  decide +kernel

private theorem tj171_4 : fullWord d22 5237174255 (454070556998409, 0) (false, 79721795) = (938663937170333, 0) := by
  have ht : val false 1178793000 454070556998409 % d22 = 454070556998409 := by
    apply val_ret d22 1178793000 454070556998409 false 1429240834271251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 522002255 (454070556998409, 0) = (124311858612162, 0) := by
    exact (joinRun d22 false 522002255 500000000 22002255 (454070556998409, 0) (1259152557578409, 1) (124311858612162, 0) (by decide) (by decide) (joinRun d22 false 500000000 250000000 250000000 (454070556998409, 0) (1086517990026534, 1) (1259152557578409, 1) (by decide) (by decide) sj171_4_0 sj171_4_1) sj171_4_2)
  unfold fullWord
  rw [run_forward d22 (by decide) false 5237174255 1178793000 522002255 0 454070556998409 0 (124311858612162, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj171_5_0 : run d22 true 129071255 (938663937170333, 0) = (1986026044297436, 1) := by
  rw [← smallRun_eq d22 true 129071255 24]
  decide +kernel

private theorem tj171_5 : fullWord d22 5237174255 (938663937170333, 0) (true, 1237940039285380272106956538) = (1078007250466827, 1) := by
  have ht : val true 196465500 938663937170333 % d22 = 938663937170333 := by
    apply val_ret d22 196465500 938663937170333 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 129071255 (938663937170333, 0) = (1986026044297436, 1) := by
    exact sj171_5_0
  unfold fullWord
  rw [run_forward d22 (by decide) true 5237174255 196465500 129071255 0 938663937170333 0 (1986026044297436, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj171_6_0 : run d22 false 129071255 (1078007250466827, 1) = (101594733140286, 1) := by
  rw [← smallRun_eq d22 false 129071255 24]
  decide +kernel

private theorem tj171_6 : fullWord d22 5237174255 (1078007250466827, 1) (false, 75289668849) = (1068111335539413, 1) := by
  have ht : val false 196465500 1078007250466827 % d22 = 1078007250466827 := by
    apply val_ret d22 196465500 1078007250466827 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 129071255 (1078007250466827, 1) = (101594733140286, 1) := by
    exact sj171_6_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 5237174255 196465500 129071255 0 1078007250466827 1 (101594733140286, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj171_7_0 : run d22 true 250000000 (1068111335539413, 1) = (1353339292770663, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj171_7_1 : run d22 true 250000000 (1353339292770663, 0) = (1546508360710038, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj171_7_2 : run d22 true 250000000 (1546508360710038, 1) = (121273352198163, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj171_7_3 : run d22 true 250000000 (121273352198163, 0) = (754507329666288, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj171_7_4 : run d22 true 250000000 (754507329666288, 0) = (339908052671913, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj171_7_5 : run d22 true 250000000 (339908052671913, 1) = (866891075048163, 0) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj171_7_6 : run d22 true 200795255 (866891075048163, 0) = (1338983837906251, 0) := by
  rw [← smallRun_eq d22 true 200795255 25]
  decide +kernel

private theorem tj171_7 : fullWord d22 5237174255 (1068111335539413, 1) (true, 1237940039285378675180735494) = (517392570692843, 0) := by
  have ht : val true 1768189500 1068111335539413 % d22 = 1068111335539413 := by
    apply val_ret d22 1768189500 1068111335539413 true 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 1700795255 (1068111335539413, 1) = (1338983837906251, 0) := by
    exact (joinRun d22 true 1700795255 1500000000 200795255 (1068111335539413, 1) (866891075048163, 0) (1338983837906251, 0) (by decide) (by decide) (joinRun d22 true 1500000000 1250000000 250000000 (1068111335539413, 1) (339908052671913, 1) (866891075048163, 0) (by decide) (by decide) (joinRun d22 true 1250000000 1000000000 250000000 (1068111335539413, 1) (754507329666288, 0) (339908052671913, 1) (by decide) (by decide) (joinRun d22 true 1000000000 750000000 250000000 (1068111335539413, 1) (121273352198163, 0) (754507329666288, 0) (by decide) (by decide) (joinRun d22 true 750000000 500000000 250000000 (1068111335539413, 1) (1546508360710038, 1) (121273352198163, 0) (by decide) (by decide) (joinRun d22 true 500000000 250000000 250000000 (1068111335539413, 1) (1353339292770663, 0) (1546508360710038, 1) (by decide) (by decide) sj171_7_0 sj171_7_1) sj171_7_2) sj171_7_3) sj171_7_4) sj171_7_5) sj171_7_6)
  unfold fullWord
  rw [run_forward d22 (by decide) true 5237174255 1768189500 1700795255 0 1068111335539413 1 (1338983837906251, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj171_8_0 : run d22 false 250000000 (517392570692843, 0) = (370952513172218, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_8_1 : run d22 false 250000000 (370952513172218, 0) = (452650468776593, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_8_2 : run d22 false 250000000 (452650468776593, 1) = (429669882514718, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_8_3 : run d22 false 250000000 (429669882514718, 1) = (1961730038384093, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_8_4 : run d22 false 250000000 (1961730038384093, 1) = (477996333070343, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_8_5 : run d22 false 250000000 (477996333070343, 0) = (639324278715968, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_8_6 : run d22 false 200795255 (639324278715968, 0) = (1258968226697149, 0) := by
  rw [← smallRun_eq d22 false 200795255 25]
  decide +kernel

private theorem tj171_8 : fullWord d22 5237174255 (517392570692843, 0) (false, 27188611869880) = (805033546692881, 0) := by
  have ht : val false 1768189500 517392570692843 % d22 = 517392570692843 := by
    apply val_ret d22 1768189500 517392570692843 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1700795255 (517392570692843, 0) = (1258968226697149, 0) := by
    exact (joinRun d22 false 1700795255 1500000000 200795255 (517392570692843, 0) (639324278715968, 0) (1258968226697149, 0) (by decide) (by decide) (joinRun d22 false 1500000000 1250000000 250000000 (517392570692843, 0) (477996333070343, 0) (639324278715968, 0) (by decide) (by decide) (joinRun d22 false 1250000000 1000000000 250000000 (517392570692843, 0) (1961730038384093, 1) (477996333070343, 0) (by decide) (by decide) (joinRun d22 false 1000000000 750000000 250000000 (517392570692843, 0) (429669882514718, 1) (1961730038384093, 1) (by decide) (by decide) (joinRun d22 false 750000000 500000000 250000000 (517392570692843, 0) (452650468776593, 1) (429669882514718, 1) (by decide) (by decide) (joinRun d22 false 500000000 250000000 250000000 (517392570692843, 0) (370952513172218, 0) (452650468776593, 1) (by decide) (by decide) sj171_8_0 sj171_8_1) sj171_8_2) sj171_8_3) sj171_8_4) sj171_8_5) sj171_8_6)
  unfold fullWord
  rw [run_forward d22 (by decide) false 5237174255 1768189500 1700795255 0 517392570692843 0 (1258968226697149, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj171_9_0 : run d22 true 250000000 (805033546692881, 0) = (1243215998632256, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj171_9_1 : run d22 true 250000000 (1243215998632256, 1) = (1213463908854131, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj171_9_2 : run d22 true 22002255 (1213463908854131, 1) = (499964183036525, 1) := by
  rw [← smallRun_eq d22 true 22002255 22]
  decide +kernel

private theorem tj171_9 : fullWord d22 5237174255 (805033546692881, 0) (true, 1237940039285007173899321693) = (2129581764270168, 1) := by
  have ht : val true 589396500 805033546692881 % d22 = 805033546692881 := by
    apply val_ret d22 589396500 805033546692881 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 522002255 (805033546692881, 0) = (499964183036525, 1) := by
    exact (joinRun d22 true 522002255 500000000 22002255 (805033546692881, 0) (1213463908854131, 1) (499964183036525, 1) (by decide) (by decide) (joinRun d22 true 500000000 250000000 250000000 (805033546692881, 0) (1243215998632256, 1) (1213463908854131, 1) (by decide) (by decide) sj171_9_0 sj171_9_1) sj171_9_2)
  unfold fullWord
  rw [run_forward d22 (by decide) true 5237174255 589396500 522002255 0 805033546692881 0 (499964183036525, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj171_10_0 : run d22 false 250000000 (2129581764270168, 1) = (840306184982043, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_10_1 : run d22 false 250000000 (840306184982043, 0) = (1929611820257043, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_10_2 : run d22 false 22002255 (1929611820257043, 1) = (1308253033562124, 0) := by
  rw [← smallRun_eq d22 false 22002255 22]
  decide +kernel

private theorem tj171_10 : fullWord d22 5237174255 (2129581764270168, 1) (false, 4154823851430524) = (224714059198550, 0) := by
  have ht : val false 589396500 2129581764270168 % d22 = 2129581764270168 := by
    apply val_ret d22 589396500 2129581764270168 false 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 522002255 (2129581764270168, 1) = (1308253033562124, 0) := by
    exact (joinRun d22 false 522002255 500000000 22002255 (2129581764270168, 1) (1929611820257043, 1) (1308253033562124, 0) (by decide) (by decide) (joinRun d22 false 500000000 250000000 250000000 (2129581764270168, 1) (840306184982043, 0) (1929611820257043, 1) (by decide) (by decide) sj171_10_0 sj171_10_1) sj171_10_2)
  unfold fullWord
  rw [run_forward d22 (by decide) false 5237174255 589396500 522002255 0 2129581764270168 1 (1308253033562124, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj171_11_0 : run d22 true 129071255 (224714059198550, 0) = (74513075373242, 1) := by
  rw [← smallRun_eq d22 true 129071255 24]
  decide +kernel

private theorem tj171_11 : fullWord d22 5237174255 (224714059198550, 0) (true, 1237940039247779739812264479) = (1876991943757437, 0) := by
  have ht : val true 196465500 224714059198550 % d22 = 224714059198550 := by
    apply val_ret d22 196465500 224714059198550 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 129071255 (224714059198550, 0) = (74513075373242, 1) := by
    exact sj171_11_0
  unfold fullWord
  rw [run_forward d22 (by decide) true 5237174255 196465500 129071255 0 224714059198550 0 (74513075373242, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj171_12_0 : run d22 false 129071255 (1876991943757437, 0) = (1145105228825766, 0) := by
  rw [← smallRun_eq d22 false 129071255 24]
  decide +kernel

private theorem tj171_12 : fullWord d22 5237174255 (1876991943757437, 0) (false, 276019109275035345) = (1479847346855304, 0) := by
  have ht : val false 196465500 1876991943757437 % d22 = 1876991943757437 := by
    apply val_ret d22 196465500 1876991943757437 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 129071255 (1876991943757437, 0) = (1145105228825766, 0) := by
    exact sj171_12_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 5237174255 196465500 129071255 0 1876991943757437 0 (1145105228825766, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj171_13_0 : run d22 true 250000000 (1479847346855304, 0) = (594998750980929, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj171_13_1 : run d22 true 36243655 (594998750980929, 1) = (2097772394948989, 1) := by
  rw [← smallRun_eq d22 true 36243655 23]
  decide +kernel

private theorem tj171_13 : fullWord d22 5237174255 (1479847346855304, 0) (true, 1237940037650399577652540768) = (1195836364238429, 0) := by
  have ht : val true 353637900 1479847346855304 % d22 = 1479847346855304 := by
    apply val_ret d22 353637900 1479847346855304 true 731435015185876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 286243655 (1479847346855304, 0) = (2097772394948989, 1) := by
    exact (joinRun d22 true 286243655 250000000 36243655 (1479847346855304, 0) (594998750980929, 1) (2097772394948989, 1) (by decide) (by decide) sj171_13_0 sj171_13_1)
  unfold fullWord
  rw [run_forward d22 (by decide) true 5237174255 353637900 286243655 0 1479847346855304 0 (2097772394948989, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj171_14_0 : run d22 false 250000000 (1195836364238429, 0) = (1826376113961554, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_14_1 : run d22 false 250000000 (1826376113961554, 1) = (662356368955304, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_14_2 : run d22 false 250000000 (662356368955304, 1) = (118500729863429, 0) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_14_3 : run d22 false 250000000 (118500729863429, 0) = (1525762523809679, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_14_4 : run d22 false 250000000 (1525762523809679, 1) = (59659111292804, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_14_5 : run d22 false 250000000 (59659111292804, 1) = (254155808172179, 1) := by
  rw [← smallRun_eq d22 false 250000000 25]
  decide +kernel

private theorem sj171_14_6 : run d22 false 200795255 (254155808172179, 1) = (466787443608397, 1) := by
  rw [← smallRun_eq d22 false 200795255 25]
  decide +kernel

private theorem tj171_14 : fullWord d22 5237174255 (1195836364238429, 0) (false, 7744654310169576799) = (1406149678317602, 1) := by
  have ht : val false 1768189500 1195836364238429 % d22 = 1195836364238429 := by
    apply val_ret d22 1768189500 1195836364238429 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1700795255 (1195836364238429, 0) = (466787443608397, 1) := by
    exact (joinRun d22 false 1700795255 1500000000 200795255 (1195836364238429, 0) (254155808172179, 1) (466787443608397, 1) (by decide) (by decide) (joinRun d22 false 1500000000 1250000000 250000000 (1195836364238429, 0) (59659111292804, 1) (254155808172179, 1) (by decide) (by decide) (joinRun d22 false 1250000000 1000000000 250000000 (1195836364238429, 0) (1525762523809679, 1) (59659111292804, 1) (by decide) (by decide) (joinRun d22 false 1000000000 750000000 250000000 (1195836364238429, 0) (118500729863429, 0) (1525762523809679, 1) (by decide) (by decide) (joinRun d22 false 750000000 500000000 250000000 (1195836364238429, 0) (662356368955304, 1) (118500729863429, 0) (by decide) (by decide) (joinRun d22 false 500000000 250000000 250000000 (1195836364238429, 0) (1826376113961554, 1) (662356368955304, 1) (by decide) (by decide) sj171_14_0 sj171_14_1) sj171_14_2) sj171_14_3) sj171_14_4) sj171_14_5) sj171_14_6)
  unfold fullWord
  rw [run_forward d22 (by decide) false 5237174255 1768189500 1700795255 0 1195836364238429 0 (466787443608397, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj171_15_0 : run d22 true 250000000 (1406149678317602, 1) = (1896053629743227, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj171_15_1 : run d22 true 250000000 (1896053629743227, 1) = (1374275263478852, 1) := by
  rw [← smallRun_eq d22 true 250000000 25]
  decide +kernel

private theorem sj171_15_2 : run d22 true 22002255 (1374275263478852, 1) = (779941412924828, 0) := by
  rw [← smallRun_eq d22 true 22002255 22]
  decide +kernel

private theorem tj171_15 : fullWord d22 5237174255 (1406149678317602, 1) (true, 1237940010345796877563676464) = (1239697098623061, 1) := by
  have ht : val true 589396500 1406149678317602 % d22 = 1406149678317602 := by
    apply val_ret d22 589396500 1406149678317602 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 522002255 (1406149678317602, 1) = (779941412924828, 0) := by
    exact (joinRun d22 true 522002255 500000000 22002255 (1406149678317602, 1) (1374275263478852, 1) (779941412924828, 0) (by decide) (by decide) (joinRun d22 true 500000000 250000000 250000000 (1406149678317602, 1) (1896053629743227, 1) (1374275263478852, 1) (by decide) (by decide) sj171_15_0 sj171_15_1) sj171_15_2)
  unfold fullWord
  rw [run_forward d22 (by decide) true 5237174255 589396500 522002255 0 1406149678317602 1 (779941412924828, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj171_16_0 : run d22 false 129071255 (1239697098623061, 1) = (501134796717048, 1) := by
  rw [← smallRun_eq d22 false 129071255 24]
  decide +kernel

private theorem tj171_16 : fullWord d22 5237174255 (1239697098623061, 1) (false, 83637381699544802975) = (1975955563845602, 1) := by
  have ht : val false 196465500 1239697098623061 % d22 = 1239697098623061 := by
    apply val_ret d22 196465500 1239697098623061 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 129071255 (1239697098623061, 1) = (501134796717048, 1) := by
    exact sj171_16_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 5237174255 196465500 129071255 0 1239697098623061 1 (501134796717048, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj171_17_0 : run d22 true 1905745 (1374568539207578, 1) = (1975955563845602, 1) := by
  rw [← smallRun_eq d22 true 1905745 18]
  decide +kernel

private theorem tj171_17 : fullWord d22 5237174255 (1975955563845602, 1) (true, 1237939857620400754202048128) = (1796686836993225, 0) := by
  have ht : val true 130977000 1374568539207578 % d22 = 1374568539207578 := by
    apply val_ret d22 130977000 1374568539207578 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 1905745 (1374568539207578, 1) = (1975955563845602, 1) := by
    exact sj171_17_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 5237174255 130977000 1905745 0 1374568539207578 1 (1975955563845602, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj171_18_0 : run d22 false 1586975 (1796686836993225, 0) = (432205208191800, 1) := by
  rw [← smallRun_eq d22 false 1586975 18]
  decide +kernel

private theorem tj171_18 : fullWord d22 5237174255 (1796686836993225, 0) (false, 284093315901811468799) = (1780854350995124, 1) := by
  have ht : val false 1746360 1796686836993225 % d22 = 1796686836993225 := by
    apply val_ret d22 1746360 1796686836993225 false 1714030304211226 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1586975 (1796686836993225, 0) = (432205208191800, 1) := by
    exact sj171_18_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 5237174255 1746360 1586975 0 1796686836993225 0 (432205208191800, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj171_19_0 : run d22 true 76225 (508397811673499, 1) = (1780854350995124, 1) := by
  rw [← smallRun_eq d22 true 76225 14]
  decide +kernel

private theorem tj171_19 : fullWord d22 5237174255 (1780854350995124, 1) (true, 1237939740653477411682740224) = (1946274513868125, 1) := by
  have ht : val true 83160 508397811673499 % d22 = 508397811673499 := by
    apply val_ret d22 83160 508397811673499 true 1612949955967351 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 76225 (508397811673499, 1) = (1780854350995124, 1) := by
    exact sj171_19_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 5237174255 83160 76225 0 508397811673499 1 (1780854350995124, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj171_20_0 : run d22 false 2975 (1946274513868125, 1) = (21501586181250, 1) := by
  rw [← smallRun_eq d22 false 2975 9]
  decide +kernel

private theorem tj171_20 : fullWord d22 5237174255 (1946274513868125, 1) (false, 186244810780170239999) = (1559171819204999, 1) := by
  have ht : val false 3960 1946274513868125 % d22 = 1946274513868125 := by
    apply val_ret d22 3960 1946274513868125 false 54120778311601 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 2975 (1946274513868125, 1) = (21501586181250, 1) := by
    exact sj171_20_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 5237174255 3960 2975 0 1946274513868125 1 (21501586181250, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj171_21_0 : run d22 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
  rw [← smallRun_eq d22 true 5 0]
  decide +kernel

private theorem tj171_21 : fullWord d22 5237174255 (1559171819204999, 1) (true, 1237939988194438103189684224) = (0, 0) := by
  have ht : val true 10 584689432201874 % d22 = 584689432201874 := by
    apply val_ret d22 10 584689432201874 true 1024 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
    exact sj171_21_0
  unfold fullWord
  rw [run_backward d22 (by decide) true 5237174255 10 5 0 584689432201874 0 (1559171819204999, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj171_22_0 : run d22 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d22 false 1 0]
  decide +kernel

private theorem tj171_22 : fullWord d22 5237174255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d22 = 0 := by
    apply val_ret d22 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d22 false 1 (0, 0) = (0, 0) := by
    exact sj171_22_0
  unfold fullWord
  rw [run_forward d22 (by decide) false 5237174255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c171 : wt ((2^5237174345).descFactorial 22/d22)%2=0 := by
  have hf := falling22 (2^(5237174345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 5237174345-90+90=5237174345 by decide] at hf
  rw [← fullEval d22 22 5237174345 word22 (by decide) (by decide) (by dsimp only [word22]; decide) hf]
  rw [show 5237174345-90=5237174255 by decide]
  simp only [word22, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj171_0, tj171_1, tj171_2, tj171_3, tj171_4, tj171_5, tj171_6, tj171_7, tj171_8, tj171_9, tj171_10, tj171_11, tj171_12, tj171_13, tj171_14, tj171_15, tj171_16, tj171_17, tj171_18, tj171_19, tj171_20, tj171_21, tj171_22]

theorem finite_22 (r : ℕ) (hr : r ∈ ([93350345, 736328345, 2022284345, 2665262345, 3308240345, 4594196345, 5237174345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 22 / d22)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c3
  · exact c24
  · exact c66
  · exact c87
  · exact c108
  · exact c150
  · exact c171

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


private theorem sj45_0_0 : run d23 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d23 false 1 0]
  decide +kernel

private theorem tj45_0 : fullWord d23 1379306255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d23 = 0 := by
    apply val_ret d23 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 1 (0, 0) = (0, 0) := by
    exact sj45_0_0
  unfold fullWord
  rw [run_forward d23 (by decide) false 1379306255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_1_0 : run d23 true 250000000 (0, 0) = (7491870223777500, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj45_1_1 : run d23 true 250000000 (7491870223777500, 1) = (8881584767653125, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj45_1_2 : run d23 true 250000000 (8881584767653125, 1) = (9150261142522500, 0) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj45_1_3 : run d23 true 250000000 (9150261142522500, 0) = (28592960901945000, 0) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj45_1_4 : run d23 true 250000000 (28592960901945000, 0) = (42816264132489375, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj45_1_5 : run d23 true 129306255 (42816264132489375, 1) = (45892198072483717, 0) := by
  rw [← smallRun_eq d23 true 129306255 24]
  decide +kernel

private theorem tj45_1 : fullWord d23 1379306255 (0, 0) (true, 1237940039285380274899123971) = (32331788932367704, 0) := by
  have ht : val true 3536379000 0 % d23 = 0 := by
    apply val_ret d23 3536379000 0 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 1379306255 (0, 0) = (45892198072483717, 0) := by
    exact (joinRun d23 true 1379306255 1250000000 129306255 (0, 0) (42816264132489375, 1) (45892198072483717, 0) (by decide) (by decide) (joinRun d23 true 1250000000 1000000000 250000000 (0, 0) (28592960901945000, 0) (42816264132489375, 1) (by decide) (by decide) (joinRun d23 true 1000000000 750000000 250000000 (0, 0) (9150261142522500, 0) (28592960901945000, 0) (by decide) (by decide) (joinRun d23 true 750000000 500000000 250000000 (0, 0) (8881584767653125, 1) (9150261142522500, 0) (by decide) (by decide) (joinRun d23 true 500000000 250000000 250000000 (0, 0) (7491870223777500, 1) (8881584767653125, 1) (by decide) (by decide) sj45_1_0 sj45_1_1) sj45_1_2) sj45_1_3) sj45_1_4) sj45_1_5)
  unfold fullWord
  rw [run_forward d23 (by decide) true 1379306255 3536379000 1379306255 0 0 0 (45892198072483717, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_2_0 : run d23 false 250000000 (32331788932367704, 0) = (31894072977173329, 0) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj45_2_1 : run d23 false 250000000 (31894072977173329, 0) = (11917090718278954, 0) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj45_2_2 : run d23 false 250000000 (11917090718278954, 0) = (18252821310898954, 1) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj45_2_3 : run d23 false 250000000 (18252821310898954, 1) = (13597087664942704, 0) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj45_2_4 : run d23 false 250000000 (13597087664942704, 0) = (25338887335883329, 0) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj45_2_5 : run d23 false 129306255 (25338887335883329, 0) = (25044349192024097, 1) := by
  rw [← smallRun_eq d23 false 129306255 24]
  decide +kernel

private theorem tj45_2 : fullWord d23 1379306255 (32331788932367704, 0) (false, 30106) = (38792748069398334, 1) := by
  have ht : val false 3536379000 32331788932367704 % d23 = 32331788932367704 := by
    apply val_ret d23 3536379000 32331788932367704 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 1379306255 (32331788932367704, 0) = (25044349192024097, 1) := by
    exact (joinRun d23 false 1379306255 1250000000 129306255 (32331788932367704, 0) (25338887335883329, 0) (25044349192024097, 1) (by decide) (by decide) (joinRun d23 false 1250000000 1000000000 250000000 (32331788932367704, 0) (13597087664942704, 0) (25338887335883329, 0) (by decide) (by decide) (joinRun d23 false 1000000000 750000000 250000000 (32331788932367704, 0) (18252821310898954, 1) (13597087664942704, 0) (by decide) (by decide) (joinRun d23 false 750000000 500000000 250000000 (32331788932367704, 0) (11917090718278954, 0) (18252821310898954, 1) (by decide) (by decide) (joinRun d23 false 500000000 250000000 250000000 (32331788932367704, 0) (31894072977173329, 0) (11917090718278954, 0) (by decide) (by decide) sj45_2_0 sj45_2_1) sj45_2_2) sj45_2_3) sj45_2_4) sj45_2_5)
  unfold fullWord
  rw [run_forward d23 (by decide) false 1379306255 3536379000 1379306255 0 32331788932367704 0 (25044349192024097, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_3_0 : run d23 true 35245345 (25034960614483279, 1) = (38792748069398334, 1) := by
  rw [← smallRun_eq d23 true 35245345 23]
  decide +kernel

private theorem tj45_3 : fullWord d23 1379306255 (38792748069398334, 1) (true, 1237940039285380274896883909) = (19607262537836280, 1) := by
  have ht : val true 707275800 25034960614483279 % d23 = 25034960614483279 := by
    apply val_ret d23 707275800 25034960614483279 true 29585285269414876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 35245345 (25034960614483279, 1) = (38792748069398334, 1) := by
    exact sj45_3_0
  unfold fullWord
  rw [run_backward d23 (by decide) true 1379306255 707275800 35245345 0 25034960614483279 1 (38792748069398334, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_4_0 : run d23 false 35245345 (28233900444465915, 1) = (19607262537836280, 1) := by
  rw [← smallRun_eq d23 false 35245345 23]
  decide +kernel

private theorem tj45_4 : fullWord d23 1379306255 (19607262537836280, 1) (false, 116896625) = (22327444544705960, 1) := by
  have ht : val false 235758600 28233900444465915 % d23 = 28233900444465915 := by
    apply val_ret d23 235758600 28233900444465915 false 42734300944710376 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 35245345 (28233900444465915, 1) = (19607262537836280, 1) := by
    exact sj45_4_0
  unfold fullWord
  rw [run_backward d23 (by decide) false 1379306255 235758600 35245345 0 28233900444465915 1 (19607262537836280, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_5_0 : run d23 true 250000000 (28095843810122372, 0) = (7386087698977997, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj45_5_1 : run d23 true 250000000 (7386087698977997, 1) = (12096974360104247, 0) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj45_5_2 : run d23 true 250000000 (12096974360104247, 0) = (1159213381914872, 0) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj45_5_3 : run d23 true 228279745 (1159213381914872, 0) = (22327444544705960, 1) := by
  rw [← smallRun_eq d23 true 228279745 25]
  decide +kernel

private theorem tj45_5 : fullWord d23 1379306255 (22327444544705960, 1) (true, 1237940039285380270353077026) = (43573859310521979, 0) := by
  have ht : val true 1178793000 28095843810122372 % d23 = 28095843810122372 := by
    apply val_ret d23 1178793000 28095843810122372 true 16436269594119376 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 978279745 (28095843810122372, 0) = (22327444544705960, 1) := by
    exact (joinRun d23 true 978279745 750000000 228279745 (28095843810122372, 0) (1159213381914872, 0) (22327444544705960, 1) (by decide) (by decide) (joinRun d23 true 750000000 500000000 250000000 (28095843810122372, 0) (12096974360104247, 0) (1159213381914872, 0) (by decide) (by decide) (joinRun d23 true 500000000 250000000 250000000 (28095843810122372, 0) (7386087698977997, 1) (12096974360104247, 0) (by decide) (by decide) sj45_5_0 sj45_5_1) sj45_5_2) sj45_5_3)
  unfold fullWord
  rw [run_backward d23 (by decide) true 1379306255 1178793000 978279745 0 28095843810122372 0 (22327444544705960, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_6_0 : run d23 false 192417745 (6692312927957922, 1) = (43573859310521979, 0) := by
  rw [← smallRun_eq d23 false 192417745 25]
  decide +kernel

private theorem tj45_6 : fullWord d23 1379306255 (43573859310521979, 0) (false, 136717357941) = (8340491731968594, 0) := by
  have ht : val false 196465500 6692312927957922 % d23 = 6692312927957922 := by
    apply val_ret d23 196465500 6692312927957922 false 35128497759980626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 192417745 (6692312927957922, 1) = (43573859310521979, 0) := by
    exact sj45_6_0
  unfold fullWord
  rw [run_backward d23 (by decide) false 1379306255 196465500 192417745 0 6692312927957922 1 (43573859310521979, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_7_0 : run d23 true 35245345 (34769955073134334, 0) = (8340491731968594, 0) := by
  rw [← smallRun_eq d23 true 35245345 23]
  decide +kernel

private theorem tj45_7 : fullWord d23 1379306255 (8340491731968594, 0) (true, 1237940039285377018808020794) = (14828859804546985, 1) := by
  have ht : val true 353637900 34769955073134334 % d23 = 34769955073134334 := by
    apply val_ret d23 353637900 34769955073134334 true 30745492534882126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 35245345 (34769955073134334, 0) = (8340491731968594, 0) := by
    exact sj45_7_0
  unfold fullWord
  rw [run_backward d23 (by decide) true 1379306255 353637900 35245345 0 34769955073134334 0 (8340491731968594, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_8_0 : run d23 false 35245345 (4543931996064605, 0) = (14828859804546985, 1) := by
  rw [← smallRun_eq d23 false 35245345 23]
  decide +kernel

private theorem tj45_8 : fullWord d23 1379306255 (14828859804546985, 1) (false, 62382416421940) = (24308866446162210, 0) := by
  have ht : val false 353637900 4543931996064605 % d23 = 4543931996064605 := by
    apply val_ret d23 353637900 4543931996064605 false 30745492534882126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 35245345 (4543931996064605, 0) = (14828859804546985, 1) := by
    exact sj45_8_0
  unfold fullWord
  rw [run_backward d23 (by decide) false 1379306255 353637900 35245345 0 4543931996064605 0 (14828859804546985, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_9_0 : run d23 true 250000000 (24308866446162210, 0) = (23681007660741585, 0) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj45_9_1 : run d23 true 250000000 (23681007660741585, 0) = (28285484301887835, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj45_9_2 : run d23 true 250000000 (28285484301887835, 1) = (8045104370976585, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj45_9_3 : run d23 true 250000000 (8045104370976585, 1) = (23123805267494085, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj45_9_4 : run d23 true 250000000 (23123805267494085, 1) = (17739674262122835, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj45_9_5 : run d23 true 129306255 (17739674262122835, 1) = (11002372766221747, 1) := by
  rw [← smallRun_eq d23 true 129306255 24]
  decide +kernel

private theorem tj45_9 : fullWord d23 1379306255 (24308866446162210, 0) (true, 1237940039284409024438184311) = (9755385799108014, 0) := by
  have ht : val true 1768189500 24308866446162210 % d23 = 24308866446162210 := by
    apply val_ret d23 1768189500 24308866446162210 true 40607254291353751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 1379306255 (24308866446162210, 0) = (11002372766221747, 1) := by
    exact (joinRun d23 true 1379306255 1250000000 129306255 (24308866446162210, 0) (17739674262122835, 1) (11002372766221747, 1) (by decide) (by decide) (joinRun d23 true 1250000000 1000000000 250000000 (24308866446162210, 0) (23123805267494085, 1) (17739674262122835, 1) (by decide) (by decide) (joinRun d23 true 1000000000 750000000 250000000 (24308866446162210, 0) (8045104370976585, 1) (23123805267494085, 1) (by decide) (by decide) (joinRun d23 true 750000000 500000000 250000000 (24308866446162210, 0) (28285484301887835, 1) (8045104370976585, 1) (by decide) (by decide) (joinRun d23 true 500000000 250000000 250000000 (24308866446162210, 0) (23681007660741585, 0) (28285484301887835, 1) (by decide) (by decide) sj45_9_0 sj45_9_1) sj45_9_2) sj45_9_3) sj45_9_4) sj45_9_5)
  unfold fullWord
  rw [run_forward d23 (by decide) true 1379306255 1768189500 1379306255 0 24308866446162210 0 (11002372766221747, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_10_0 : run d23 false 192417745 (48388191272144802, 1) = (9755385799108014, 0) := by
  rw [← smallRun_eq d23 false 192417745 25]
  decide +kernel

private theorem tj45_10 : fullWord d23 1379306255 (9755385799108014, 0) (false, 12363045847086206) = (17884649264861729, 0) := by
  have ht : val false 196465500 48388191272144802 % d23 = 48388191272144802 := by
    apply val_ret d23 196465500 48388191272144802 false 35128497759980626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 192417745 (48388191272144802, 1) = (9755385799108014, 0) := by
    exact sj45_10_0
  unfold fullWord
  rw [run_backward d23 (by decide) false 1379306255 196465500 192417745 0 48388191272144802 1 (9755385799108014, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_11_0 : run d23 true 35245345 (917210901901514, 0) = (17884649264861729, 0) := by
  rw [← smallRun_eq d23 true 35245345 23]
  decide +kernel

private theorem tj45_11 : fullWord d23 1379306255 (17884649264861729, 0) (true, 1237940039156373615080792929) = (28701408457691190, 1) := by
  have ht : val true 117879300 917210901901514 % d23 = 917210901901514 := by
    apply val_ret d23 117879300 917210901901514 true 37320000372529876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 35245345 (917210901901514, 0) = (17884649264861729, 0) := by
    exact sj45_11_0
  unfold fullWord
  rw [run_backward d23 (by decide) true 1379306255 117879300 35245345 0 917210901901514 0 (17884649264861729, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_12_0 : run d23 false 35245345 (32248425773919420, 0) = (28701408457691190, 1) := by
  rw [← smallRun_eq d23 false 35245345 23]
  decide +kernel

private theorem tj45_12 : fullWord d23 1379306255 (28701408457691190, 1) (false, 1103230881185949735) = (1504077793124190, 1) := by
  have ht : val false 39293100 32248425773919420 % d23 = 32248425773919420 := by
    apply val_ret d23 39293100 32248425773919420 false 39511502985079126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 35245345 (32248425773919420, 0) = (28701408457691190, 1) := by
    exact sj45_12_0
  unfold fullWord
  rw [run_backward d23 (by decide) false 1379306255 39293100 35245345 0 32248425773919420 0 (28701408457691190, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_13_0 : run d23 true 250000000 (1504077793124190, 1) = (34293734501957940, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj45_13_1 : run d23 true 250000000 (34293734501957940, 1) = (21039840086967315, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj45_13_2 : run d23 true 250000000 (21039840086967315, 1) = (22891905346716690, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj45_13_3 : run d23 true 250000000 (22891905346716690, 1) = (40386591489049815, 0) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj45_13_4 : run d23 true 250000000 (40386591489049815, 0) = (25949079862407315, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj45_13_5 : run d23 true 129306255 (25949079862407315, 1) = (14715373976503387, 0) := by
  rw [← smallRun_eq d23 true 129306255 24]
  decide +kernel

private theorem tj45_13 : fullWord d23 1379306255 (1504077793124190, 1) (true, 1237940031577979173601763156) = (21456140108991094, 1) := by
  have ht : val true 1768189500 1504077793124190 % d23 = 1504077793124190 := by
    apply val_ret d23 1768189500 1504077793124190 true 40607254291353751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 1379306255 (1504077793124190, 1) = (14715373976503387, 0) := by
    exact (joinRun d23 true 1379306255 1250000000 129306255 (1504077793124190, 1) (25949079862407315, 1) (14715373976503387, 0) (by decide) (by decide) (joinRun d23 true 1250000000 1000000000 250000000 (1504077793124190, 1) (40386591489049815, 0) (25949079862407315, 1) (by decide) (by decide) (joinRun d23 true 1000000000 750000000 250000000 (1504077793124190, 1) (22891905346716690, 1) (40386591489049815, 0) (by decide) (by decide) (joinRun d23 true 750000000 500000000 250000000 (1504077793124190, 1) (21039840086967315, 1) (22891905346716690, 1) (by decide) (by decide) (joinRun d23 true 500000000 250000000 250000000 (1504077793124190, 1) (34293734501957940, 1) (21039840086967315, 1) (by decide) (by decide) sj45_13_0 sj45_13_1) sj45_13_2) sj45_13_3) sj45_13_4) sj45_13_5)
  unfold fullWord
  rw [run_forward d23 (by decide) true 1379306255 1768189500 1379306255 0 1504077793124190 1 (14715373976503387, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_14_0 : run d23 false 250000000 (21456140108991094, 1) = (37265626465136719, 1) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj45_14_1 : run d23 false 250000000 (37265626465136719, 1) = (10513238188862344, 1) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj45_14_2 : run d23 false 250000000 (10513238188862344, 1) = (19721950784623594, 1) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj45_14_3 : run d23 false 250000000 (19721950784623594, 1) = (32777751178241719, 1) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj45_14_4 : run d23 false 250000000 (32777751178241719, 1) = (2319655205651719, 0) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj45_14_5 : run d23 false 129306255 (2319655205651719, 0) = (28181559689567492, 1) := by
  rw [← smallRun_eq d23 false 129306255 24]
  decide +kernel

private theorem tj45_14 : fullWord d23 1379306255 (21456140108991094, 1) (false, 43714229649594412831) = (44675792097095289, 0) := by
  have ht : val false 1768189500 21456140108991094 % d23 = 21456140108991094 := by
    apply val_ret d23 1768189500 21456140108991094 false 40607254291353751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 1379306255 (21456140108991094, 1) = (28181559689567492, 1) := by
    exact (joinRun d23 false 1379306255 1250000000 129306255 (21456140108991094, 1) (2319655205651719, 0) (28181559689567492, 1) (by decide) (by decide) (joinRun d23 false 1250000000 1000000000 250000000 (21456140108991094, 1) (32777751178241719, 1) (2319655205651719, 0) (by decide) (by decide) (joinRun d23 false 1000000000 750000000 250000000 (21456140108991094, 1) (19721950784623594, 1) (32777751178241719, 1) (by decide) (by decide) (joinRun d23 false 750000000 500000000 250000000 (21456140108991094, 1) (10513238188862344, 1) (19721950784623594, 1) (by decide) (by decide) (joinRun d23 false 500000000 250000000 250000000 (21456140108991094, 1) (37265626465136719, 1) (10513238188862344, 1) (by decide) (by decide) sj45_14_0 sj45_14_1) sj45_14_2) sj45_14_3) sj45_14_4) sj45_14_5)
  unfold fullWord
  rw [run_forward d23 (by decide) false 1379306255 1768189500 1379306255 0 21456140108991094 1 (28181559689567492, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_15_0 : run d23 true 35245345 (6492128800391344, 0) = (44675792097095289, 0) := by
  rw [← smallRun_eq d23 true 35245345 23]
  decide +kernel

private theorem tj45_15 : fullWord d23 1379306255 (44675792097095289, 0) (true, 1237939839963402053832986864) = (35594724104845170, 1) := by
  have ht : val true 353637900 6492128800391344 % d23 = 6492128800391344 := by
    apply val_ret d23 353637900 6492128800391344 true 30745492534882126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 35245345 (6492128800391344, 0) = (44675792097095289, 0) := by
    exact sj45_15_0
  unfold fullWord
  rw [run_backward d23 (by decide) true 1379306255 353637900 35245345 0 6492128800391344 0 (44675792097095289, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_16_0 : run d23 false 35245345 (12576895322464560, 1) = (35594724104845170, 1) := by
  rw [← smallRun_eq d23 false 35245345 23]
  decide +kernel

private theorem tj45_16 : fullWord d23 1379306255 (35594724104845170, 1) (false, 720308216440924653695) = (16800258512673260, 1) := by
  have ht : val false 117879300 12576895322464560 % d23 = 12576895322464560 := by
    apply val_ret d23 117879300 12576895322464560 false 37320000372529876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 35245345 (12576895322464560, 1) = (35594724104845170, 1) := by
    exact sj45_16_0
  unfold fullWord
  rw [run_backward d23 (by decide) false 1379306255 117879300 35245345 0 12576895322464560 1 (35594724104845170, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_17_0 : run d23 true 192417745 (48818546231620022, 1) = (16800258512673260, 1) := by
  rw [← smallRun_eq d23 true 192417745 25]
  decide +kernel

private theorem tj45_17 : fullWord d23 1379306255 (16800258512673260, 1) (true, 1237938017598003364216382656) = (21082330155391209, 0) := by
  have ht : val true 392931000 48818546231620022 % d23 = 48818546231620022 := by
    apply val_ret d23 392931000 48818546231620022 true 38351295719611876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 192417745 (48818546231620022, 1) = (16800258512673260, 1) := by
    exact sj45_17_0
  unfold fullWord
  rw [run_backward d23 (by decide) true 1379306255 392931000 192417745 0 48818546231620022 1 (16800258512673260, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_18_0 : run d23 false 69536255 (21082330155391209, 0) = (4103684413333812, 1) := by
  rw [← smallRun_eq d23 false 69536255 24]
  decide +kernel

private theorem tj45_18 : fullWord d23 1379306255 (21082330155391209, 0) (false, 4280722865357147142911) = (9028898513294174, 0) := by
  have ht : val false 130977000 21082330155391209 % d23 = 21082330155391209 := by
    apply val_ret d23 130977000 21082330155391209 false 12783765239870626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 69536255 (21082330155391209, 0) = (4103684413333812, 1) := by
    exact sj45_18_0
  unfold fullWord
  rw [run_forward d23 (by decide) false 1379306255 130977000 69536255 0 21082330155391209 0 (4103684413333812, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_19_0 : run d23 true 318145 (34072004736992024, 0) = (9028898513294174, 0) := by
  rw [← smallRun_eq d23 true 318145 16]
  decide +kernel

private theorem tj45_19 : fullWord d23 1379306255 (9028898513294174, 0) (true, 1237933490600527571830426624) = (44429102822837250, 0) := by
  have ht : val true 1746360 34072004736992024 % d23 = 34072004736992024 := by
    apply val_ret d23 1746360 34072004736992024 true 31728087823907476 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 318145 (34072004736992024, 0) = (9028898513294174, 0) := by
    exact sj45_19_0
  unfold fullWord
  rw [run_backward d23 (by decide) true 1379306255 1746360 318145 0 34072004736992024 0 (9028898513294174, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_20_0 : run d23 false 14495 (44429102822837250, 0) = (33857836008908625, 1) := by
  rw [← smallRun_eq d23 false 14495 11]
  decide +kernel

private theorem tj45_20 : fullWord d23 1379306255 (44429102822837250, 0) (false, 6756146673770930687999) = (1618357542243749, 1) := by
  have ht : val false 83160 44429102822837250 % d23 = 44429102822837250 := by
    apply val_ret d23 83160 44429102822837250 false 27339284972849851 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 14495 (44429102822837250, 0) = (33857836008908625, 1) := by
    exact sj45_20_0
  unfold fullWord
  rw [run_forward d23 (by decide) false 1379306255 83160 14495 0 44429102822837250 0 (33857836008908625, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_21_0 : run d23 true 1345 (8687099541841874, 0) = (1618357542243749, 1) := by
  rw [← smallRun_eq d23 true 1345 8]
  decide +kernel

private theorem tj45_21 : fullWord d23 1379306255 (1618357542243749, 1) (true, 1237935890808600939444404224) = (36445641273916875, 0) := by
  have ht : val true 3960 8687099541841874 % d23 = 8687099541841874 := by
    apply val_ret d23 3960 8687099541841874 true 47219068309262851 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 1345 (8687099541841874, 0) = (1618357542243749, 1) := by
    exact sj45_21_0
  unfold fullWord
  rw [run_backward d23 (by decide) true 1379306255 3960 1345 0 8687099541841874 0 (1618357542243749, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_22_0 : run d23 false 3 (10719306257034375, 1) = (36445641273916875, 0) := by
  rw [← smallRun_eq d23 false 3 0]
  decide +kernel

private theorem tj45_22 : fullWord d23 1379306255 (36445641273916875, 0) (false, 1124000727777607680000) = (0, 0) := by
  have ht : val false 11 10719306257034375 % d23 = 10719306257034375 := by
    apply val_ret d23 11 10719306257034375 false 2048 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 3 (10719306257034375, 1) = (36445641273916875, 0) := by
    exact sj45_22_0
  unfold fullWord
  rw [run_backward d23 (by decide) false 1379306255 11 3 0 10719306257034375 1 (36445641273916875, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj45_23_0 : run d23 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d23 false 1 0]
  decide +kernel

private theorem tj45_23 : fullWord d23 1379306255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d23 = 0 := by
    apply val_ret d23 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 1 (0, 0) = (0, 0) := by
    exact sj45_23_0
  unfold fullWord
  rw [run_forward d23 (by decide) false 1379306255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c45 : wt ((2^1379306345).descFactorial 23/d23)%2=0 := by
  have hf := falling23 (2^(1379306345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 1379306345-90+90=1379306345 by decide] at hf
  rw [← fullEval d23 23 1379306345 word23 (by decide) (by decide) (by dsimp only [word23]; decide) hf]
  rw [show 1379306345-90=1379306255 by decide]
  simp only [word23, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj45_0, tj45_1, tj45_2, tj45_3, tj45_4, tj45_5, tj45_6, tj45_7, tj45_8, tj45_9, tj45_10, tj45_11, tj45_12, tj45_13, tj45_14, tj45_15, tj45_16, tj45_17, tj45_18, tj45_19, tj45_20, tj45_21, tj45_22, tj45_23]

private theorem sj129_0_0 : run d23 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d23 false 1 0]
  decide +kernel

private theorem tj129_0 : fullWord d23 3951218255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d23 = 0 := by
    apply val_ret d23 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 1 (0, 0) = (0, 0) := by
    exact sj129_0_0
  unfold fullWord
  rw [run_forward d23 (by decide) false 3951218255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_1_0 : run d23 true 250000000 (12175107482175592, 1) = (39303794988315592, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj129_1_1 : run d23 true 250000000 (39303794988315592, 1) = (9586377174248092, 0) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj129_1_2 : run d23 true 250000000 (9586377174248092, 0) = (29669331485681842, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj129_1_3 : run d23 true 250000000 (29669331485681842, 1) = (40783980445065592, 0) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj129_1_4 : run d23 true 250000000 (40783980445065592, 0) = (8055581351441842, 0) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj129_1_5 : run d23 true 250000000 (8055581351441842, 0) = (32189627591509342, 0) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj129_1_6 : run d23 true 250000000 (32189627591509342, 0) = (22203517736132467, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj129_1_7 : run d23 true 250000000 (22203517736132467, 1) = (44327296813924342, 0) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj129_1_8 : run d23 true 250000000 (44327296813924342, 0) = (1402429893377467, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj129_1_9 : run d23 true 250000000 (1402429893377467, 1) = (49190471368521217, 0) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj129_1_10 : run d23 true 250000000 (49190471368521217, 0) = (12608448358254967, 0) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj129_1_11 : run d23 true 250000000 (12608448358254967, 0) = (365676836663092, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj129_1_12 : run d23 true 121539745 (365676836663092, 1) = (0, 0) := by
  rw [← smallRun_eq d23 true 121539745 24]
  decide +kernel

private theorem tj129_1 : fullWord d23 3951218255 (0, 0) (true, 1237940039285380274899123971) = (5046282096280204, 0) := by
  have ht : val true 3536379000 12175107482175592 % d23 = 12175107482175592 := by
    apply val_ret d23 3536379000 12175107482175592 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 3121539745 (12175107482175592, 1) = (0, 0) := by
    exact (joinRun d23 true 3121539745 3000000000 121539745 (12175107482175592, 1) (365676836663092, 1) (0, 0) (by decide) (by decide) (joinRun d23 true 3000000000 2750000000 250000000 (12175107482175592, 1) (12608448358254967, 0) (365676836663092, 1) (by decide) (by decide) (joinRun d23 true 2750000000 2500000000 250000000 (12175107482175592, 1) (49190471368521217, 0) (12608448358254967, 0) (by decide) (by decide) (joinRun d23 true 2500000000 2250000000 250000000 (12175107482175592, 1) (1402429893377467, 1) (49190471368521217, 0) (by decide) (by decide) (joinRun d23 true 2250000000 2000000000 250000000 (12175107482175592, 1) (44327296813924342, 0) (1402429893377467, 1) (by decide) (by decide) (joinRun d23 true 2000000000 1750000000 250000000 (12175107482175592, 1) (22203517736132467, 1) (44327296813924342, 0) (by decide) (by decide) (joinRun d23 true 1750000000 1500000000 250000000 (12175107482175592, 1) (32189627591509342, 0) (22203517736132467, 1) (by decide) (by decide) (joinRun d23 true 1500000000 1250000000 250000000 (12175107482175592, 1) (8055581351441842, 0) (32189627591509342, 0) (by decide) (by decide) (joinRun d23 true 1250000000 1000000000 250000000 (12175107482175592, 1) (40783980445065592, 0) (8055581351441842, 0) (by decide) (by decide) (joinRun d23 true 1000000000 750000000 250000000 (12175107482175592, 1) (29669331485681842, 1) (40783980445065592, 0) (by decide) (by decide) (joinRun d23 true 750000000 500000000 250000000 (12175107482175592, 1) (9586377174248092, 0) (29669331485681842, 1) (by decide) (by decide) (joinRun d23 true 500000000 250000000 250000000 (12175107482175592, 1) (39303794988315592, 1) (9586377174248092, 0) (by decide) (by decide) sj129_1_0 sj129_1_1) sj129_1_2) sj129_1_3) sj129_1_4) sj129_1_5) sj129_1_6) sj129_1_7) sj129_1_8) sj129_1_9) sj129_1_10) sj129_1_11) sj129_1_12)
  unfold fullWord
  rw [run_backward d23 (by decide) true 3951218255 3536379000 3121539745 0 12175107482175592 1 (0, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_2_0 : run d23 false 250000000 (30306554081840972, 0) = (39226733477021597, 1) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj129_2_1 : run d23 false 250000000 (39226733477021597, 1) = (16040461618003472, 1) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj129_2_2 : run d23 false 250000000 (16040461618003472, 1) = (12336681944749097, 0) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj129_2_3 : run d23 false 250000000 (12336681944749097, 0) = (6892341194329097, 0) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj129_2_4 : run d23 false 250000000 (6892341194329097, 0) = (16421626602829097, 1) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj129_2_5 : run d23 false 250000000 (16421626602829097, 1) = (22067919707870972, 0) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj129_2_6 : run d23 false 250000000 (22067919707870972, 0) = (20191832314869722, 1) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj129_2_7 : run d23 false 250000000 (20191832314869722, 1) = (30652882197009722, 1) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj129_2_8 : run d23 false 250000000 (30652882197009722, 1) = (35738093734755347, 1) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj129_2_9 : run d23 false 250000000 (35738093734755347, 1) = (24947785272875972, 0) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj129_2_10 : run d23 false 250000000 (24947785272875972, 0) = (23751260495034722, 0) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj129_2_11 : run d23 false 250000000 (23751260495034722, 0) = (41921635484765972, 1) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj129_2_12 : run d23 false 121539745 (41921635484765972, 1) = (5046282096280204, 0) := by
  rw [← smallRun_eq d23 false 121539745 24]
  decide +kernel

private theorem tj129_2 : fullWord d23 3951218255 (5046282096280204, 0) (false, 30106) = (41911091707808334, 1) := by
  have ht : val false 3536379000 30306554081840972 % d23 = 30306554081840972 := by
    apply val_ret d23 3536379000 30306554081840972 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 3121539745 (30306554081840972, 0) = (5046282096280204, 0) := by
    exact (joinRun d23 false 3121539745 3000000000 121539745 (30306554081840972, 0) (41921635484765972, 1) (5046282096280204, 0) (by decide) (by decide) (joinRun d23 false 3000000000 2750000000 250000000 (30306554081840972, 0) (23751260495034722, 0) (41921635484765972, 1) (by decide) (by decide) (joinRun d23 false 2750000000 2500000000 250000000 (30306554081840972, 0) (24947785272875972, 0) (23751260495034722, 0) (by decide) (by decide) (joinRun d23 false 2500000000 2250000000 250000000 (30306554081840972, 0) (35738093734755347, 1) (24947785272875972, 0) (by decide) (by decide) (joinRun d23 false 2250000000 2000000000 250000000 (30306554081840972, 0) (30652882197009722, 1) (35738093734755347, 1) (by decide) (by decide) (joinRun d23 false 2000000000 1750000000 250000000 (30306554081840972, 0) (20191832314869722, 1) (30652882197009722, 1) (by decide) (by decide) (joinRun d23 false 1750000000 1500000000 250000000 (30306554081840972, 0) (22067919707870972, 0) (20191832314869722, 1) (by decide) (by decide) (joinRun d23 false 1500000000 1250000000 250000000 (30306554081840972, 0) (16421626602829097, 1) (22067919707870972, 0) (by decide) (by decide) (joinRun d23 false 1250000000 1000000000 250000000 (30306554081840972, 0) (6892341194329097, 0) (16421626602829097, 1) (by decide) (by decide) (joinRun d23 false 1000000000 750000000 250000000 (30306554081840972, 0) (12336681944749097, 0) (6892341194329097, 0) (by decide) (by decide) (joinRun d23 false 750000000 500000000 250000000 (30306554081840972, 0) (16040461618003472, 1) (12336681944749097, 0) (by decide) (by decide) (joinRun d23 false 500000000 250000000 250000000 (30306554081840972, 0) (39226733477021597, 1) (16040461618003472, 1) (by decide) (by decide) sj129_2_0 sj129_2_1) sj129_2_2) sj129_2_3) sj129_2_4) sj129_2_5) sj129_2_6) sj129_2_7) sj129_2_8) sj129_2_9) sj129_2_10) sj129_2_11) sj129_2_12)
  unfold fullWord
  rw [run_backward d23 (by decide) false 3951218255 3536379000 3121539745 0 30306554081840972 0 (5046282096280204, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_3_0 : run d23 true 250000000 (26789028911088904, 1) = (40467602470502029, 0) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj129_3_1 : run d23 true 42436545 (40467602470502029, 0) = (41911091707808334, 1) := by
  rw [← smallRun_eq d23 true 42436545 23]
  decide +kernel

private theorem tj129_3 : fullWord d23 3951218255 (41911091707808334, 1) (true, 1237940039285380274896883909) = (4210440823186905, 1) := by
  have ht : val true 707275800 26789028911088904 % d23 = 26789028911088904 := by
    apply val_ret d23 707275800 26789028911088904 true 29585285269414876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 292436545 (26789028911088904, 1) = (41911091707808334, 1) := by
    exact (joinRun d23 true 292436545 250000000 42436545 (26789028911088904, 1) (40467602470502029, 0) (41911091707808334, 1) (by decide) (by decide) sj129_3_0 sj129_3_1)
  unfold fullWord
  rw [run_backward d23 (by decide) true 3951218255 707275800 292436545 0 26789028911088904 1 (41911091707808334, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_4_0 : run d23 false 179080655 (4210440823186905, 1) = (13031975207217165, 0) := by
  rw [← smallRun_eq d23 false 179080655 25]
  decide +kernel

private theorem tj129_4 : fullWord d23 3951218255 (4210440823186905, 1) (false, 116896625) = (24276409318712210, 0) := by
  have ht : val false 235758600 4210440823186905 % d23 = 4210440823186905 := by
    apply val_ret d23 235758600 4210440823186905 false 42734300944710376 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 179080655 (4210440823186905, 1) = (13031975207217165, 0) := by
    exact sj129_4_0
  unfold fullWord
  rw [run_forward d23 (by decide) false 3951218255 235758600 179080655 0 4210440823186905 1 (13031975207217165, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_5_0 : run d23 true 250000000 (41738597228166122, 0) = (12453396111394247, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj129_5_1 : run d23 true 250000000 (12453396111394247, 1) = (40746756537996122, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj129_5_2 : run d23 true 250000000 (40746756537996122, 1) = (1938799291517372, 0) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj129_5_3 : run d23 true 13953745 (1938799291517372, 0) = (24276409318712210, 0) := by
  rw [← smallRun_eq d23 true 13953745 21]
  decide +kernel

private theorem tj129_5 : fullWord d23 3951218255 (24276409318712210, 0) (true, 1237940039285380270353077026) = (44353445220124479, 0) := by
  have ht : val true 1178793000 41738597228166122 % d23 = 41738597228166122 := by
    apply val_ret d23 1178793000 41738597228166122 true 16436269594119376 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 763953745 (41738597228166122, 0) = (24276409318712210, 0) := by
    exact (joinRun d23 true 763953745 750000000 13953745 (41738597228166122, 0) (1938799291517372, 0) (24276409318712210, 0) (by decide) (by decide) (joinRun d23 true 750000000 500000000 250000000 (41738597228166122, 0) (40746756537996122, 1) (1938799291517372, 0) (by decide) (by decide) (joinRun d23 true 500000000 250000000 250000000 (41738597228166122, 0) (12453396111394247, 1) (40746756537996122, 1) (by decide) (by decide) sj129_5_0 sj129_5_1) sj129_5_2) sj129_5_3)
  unfold fullWord
  rw [run_backward d23 (by decide) true 3951218255 1178793000 763953745 0 41738597228166122 0 (24276409318712210, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_6_0 : run d23 false 21908255 (44353445220124479, 0) = (1040315083339797, 1) := by
  rw [← smallRun_eq d23 false 21908255 22]
  decide +kernel

private theorem tj129_6 : fullWord d23 3951218255 (44353445220124479, 0) (false, 136717357941) = (30558690155639844, 0) := by
  have ht : val false 196465500 44353445220124479 % d23 = 44353445220124479 := by
    apply val_ret d23 196465500 44353445220124479 false 35128497759980626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 21908255 (44353445220124479, 0) = (1040315083339797, 1) := by
    exact sj129_6_0
  unfold fullWord
  rw [run_forward d23 (by decide) false 3951218255 196465500 21908255 0 44353445220124479 0 (1040315083339797, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_7_0 : run d23 true 250000000 (28143474841513084, 0) = (15790751523564334, 0) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj129_7_1 : run d23 true 42436545 (15790751523564334, 0) = (30558690155639844, 0) := by
  rw [← smallRun_eq d23 true 42436545 23]
  decide +kernel

private theorem tj129_7 : fullWord d23 3951218255 (30558690155639844, 0) (true, 1237940039285377018808020794) = (1770795818705110, 1) := by
  have ht : val true 353637900 28143474841513084 % d23 = 28143474841513084 := by
    apply val_ret d23 353637900 28143474841513084 true 30745492534882126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 292436545 (28143474841513084, 0) = (30558690155639844, 0) := by
    exact (joinRun d23 true 292436545 250000000 42436545 (28143474841513084, 0) (15790751523564334, 0) (30558690155639844, 0) (by decide) (by decide) sj129_7_0 sj129_7_1)
  unfold fullWord
  rw [run_backward d23 (by decide) true 3951218255 353637900 292436545 0 28143474841513084 0 (30558690155639844, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_8_0 : run d23 false 250000000 (23448890303925230, 1) = (14948787317096480, 0) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj129_8_1 : run d23 false 42436545 (14948787317096480, 0) = (1770795818705110, 1) := by
  rw [← smallRun_eq d23 false 42436545 23]
  decide +kernel

private theorem tj129_8 : fullWord d23 3951218255 (1770795818705110, 1) (false, 62382416421940) = (28206795994174710, 0) := by
  have ht : val false 353637900 23448890303925230 % d23 = 23448890303925230 := by
    apply val_ret d23 353637900 23448890303925230 false 30745492534882126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 292436545 (23448890303925230, 1) = (1770795818705110, 1) := by
    exact (joinRun d23 false 292436545 250000000 42436545 (23448890303925230, 1) (14948787317096480, 0) (1770795818705110, 1) (by decide) (by decide) sj129_8_0 sj129_8_1)
  unfold fullWord
  rw [run_backward d23 (by decide) false 3951218255 353637900 292436545 0 23448890303925230 1 (1770795818705110, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_9_0 : run d23 true 250000000 (28206795994174710, 0) = (3996463443278460, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj129_9_1 : run d23 true 164839255 (3996463443278460, 1) = (35559328918700497, 0) := by
  rw [← smallRun_eq d23 true 164839255 25]
  decide +kernel

private theorem tj129_9 : fullWord d23 3951218255 (28206795994174710, 0) (true, 1237940039284409024438184311) = (40743925705807389, 0) := by
  have ht : val true 1768189500 28206795994174710 % d23 = 28206795994174710 := by
    apply val_ret d23 1768189500 28206795994174710 true 40607254291353751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 414839255 (28206795994174710, 0) = (35559328918700497, 0) := by
    exact (joinRun d23 true 414839255 250000000 164839255 (28206795994174710, 0) (3996463443278460, 1) (35559328918700497, 0) (by decide) (by decide) sj129_9_0 sj129_9_1)
  unfold fullWord
  rw [run_forward d23 (by decide) true 3951218255 1768189500 414839255 0 28206795994174710 0 (35559328918700497, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_10_0 : run d23 false 21908255 (40743925705807389, 0) = (27534268190277927, 0) := by
  rw [← smallRun_eq d23 false 21908255 22]
  decide +kernel

private theorem tj129_10 : fullWord d23 3951218255 (40743925705807389, 0) (false, 12363045847086206) = (42051812462539229, 1) := by
  have ht : val false 196465500 40743925705807389 % d23 = 40743925705807389 := by
    apply val_ret d23 196465500 40743925705807389 false 35128497759980626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 21908255 (40743925705807389, 0) = (27534268190277927, 0) := by
    exact sj129_10_0
  unfold fullWord
  rw [run_forward d23 (by decide) false 3951218255 196465500 21908255 0 40743925705807389 0 (27534268190277927, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_11_0 : run d23 true 56677945 (23330305802973389, 0) = (42051812462539229, 1) := by
  rw [← smallRun_eq d23 true 56677945 23]
  decide +kernel

private theorem tj129_11 : fullWord d23 3951218255 (42051812462539229, 1) (true, 1237940039156373615080792929) = (1805694576404940, 0) := by
  have ht : val true 117879300 23330305802973389 % d23 = 23330305802973389 := by
    apply val_ret d23 117879300 23330305802973389 true 37320000372529876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 56677945 (23330305802973389, 0) = (42051812462539229, 1) := by
    exact sj129_11_0
  unfold fullWord
  rw [run_backward d23 (by decide) true 3951218255 117879300 56677945 0 23330305802973389 0 (42051812462539229, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_12_0 : run d23 false 21908255 (1805694576404940, 0) = (25427049064897545, 0) := by
  rw [← smallRun_eq d23 false 21908255 22]
  decide +kernel

private theorem tj129_12 : fullWord d23 3951218255 (1805694576404940, 0) (false, 1103230881185949735) = (1114284838322940, 0) := by
  have ht : val false 39293100 1805694576404940 % d23 = 1805694576404940 := by
    apply val_ret d23 39293100 1805694576404940 false 39511502985079126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 21908255 (1805694576404940, 0) = (25427049064897545, 0) := by
    exact sj129_12_0
  unfold fullWord
  rw [run_forward d23 (by decide) false 3951218255 39293100 21908255 0 1805694576404940 0 (25427049064897545, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_13_0 : run d23 true 250000000 (1114284838322940, 0) = (1746022776053565, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj129_13_1 : run d23 true 164839255 (1746022776053565, 1) = (42390673767392137, 0) := by
  rw [← smallRun_eq d23 true 164839255 25]
  decide +kernel

private theorem tj129_13 : fullWord d23 3951218255 (1114284838322940, 0) (true, 1237940031577979173601763156) = (46987578648472969, 0) := by
  have ht : val true 1768189500 1114284838322940 % d23 = 1114284838322940 := by
    apply val_ret d23 1768189500 1114284838322940 true 40607254291353751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 414839255 (1114284838322940, 0) = (42390673767392137, 0) := by
    exact (joinRun d23 true 414839255 250000000 164839255 (1114284838322940, 0) (1746022776053565, 1) (42390673767392137, 0) (by decide) (by decide) sj129_13_0 sj129_13_1)
  unfold fullWord
  rw [run_forward d23 (by decide) true 3951218255 1768189500 414839255 0 1114284838322940 0 (42390673767392137, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_14_0 : run d23 false 250000000 (46987578648472969, 0) = (24207562479294844, 0) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj129_14_1 : run d23 false 164839255 (24207562479294844, 0) = (7522533085101242, 1) := by
  rw [← smallRun_eq d23 false 164839255 25]
  decide +kernel

private theorem tj129_14 : fullWord d23 3951218255 (46987578648472969, 0) (false, 43714229649594412831) = (6865875481374039, 0) := by
  have ht : val false 1768189500 46987578648472969 % d23 = 46987578648472969 := by
    apply val_ret d23 1768189500 46987578648472969 false 40607254291353751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 414839255 (46987578648472969, 0) = (7522533085101242, 1) := by
    exact (joinRun d23 false 414839255 250000000 164839255 (46987578648472969, 0) (24207562479294844, 0) (7522533085101242, 1) (by decide) (by decide) sj129_14_0 sj129_14_1)
  unfold fullWord
  rw [run_forward d23 (by decide) false 3951218255 1768189500 414839255 0 46987578648472969 0 (7522533085101242, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_15_0 : run d23 true 250000000 (13703298464214469, 0) = (34910072550253219, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj129_15_1 : run d23 true 42436545 (34910072550253219, 1) = (6865875481374039, 0) := by
  rw [← smallRun_eq d23 true 42436545 23]
  decide +kernel

private theorem tj129_15 : fullWord d23 3951218255 (6865875481374039, 0) (true, 1237939839963402053832986864) = (10647974997565170, 1) := by
  have ht : val true 353637900 13703298464214469 % d23 = 13703298464214469 := by
    apply val_ret d23 353637900 13703298464214469 true 30745492534882126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 292436545 (13703298464214469, 0) = (6865875481374039, 0) := by
    exact (joinRun d23 true 292436545 250000000 42436545 (13703298464214469, 0) (34910072550253219, 1) (6865875481374039, 0) (by decide) (by decide) sj129_15_0 sj129_15_1)
  unfold fullWord
  rw [run_backward d23 (by decide) true 3951218255 353637900 292436545 0 13703298464214469 0 (6865875481374039, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_16_0 : run d23 false 56677945 (3806553839436435, 1) = (10647974997565170, 1) := by
  rw [← smallRun_eq d23 false 56677945 23]
  decide +kernel

private theorem tj129_16 : fullWord d23 3951218255 (10647974997565170, 1) (false, 720308216440924653695) = (44475558303562010, 0) := by
  have ht : val false 117879300 3806553839436435 % d23 = 3806553839436435 := by
    apply val_ret d23 117879300 3806553839436435 false 37320000372529876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 56677945 (3806553839436435, 1) = (10647974997565170, 1) := by
    exact sj129_16_0
  unfold fullWord
  rw [run_backward d23 (by decide) false 3951218255 117879300 56677945 0 3806553839436435 1 (10647974997565170, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_17_0 : run d23 true 21908255 (44475558303562010, 0) = (16270834505715647, 0) := by
  rw [← smallRun_eq d23 true 21908255 22]
  decide +kernel

private theorem tj129_17 : fullWord d23 3951218255 (44475558303562010, 0) (true, 1237938017598003364216382656) = (16404814697776209, 1) := by
  have ht : val true 392931000 44475558303562010 % d23 = 44475558303562010 := by
    apply val_ret d23 392931000 44475558303562010 true 38351295719611876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 21908255 (44475558303562010, 0) = (16270834505715647, 0) := by
    exact sj129_17_0
  unfold fullWord
  rw [run_forward d23 (by decide) true 3951218255 392931000 21908255 0 44475558303562010 0 (16270834505715647, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_18_0 : run d23 false 21908255 (16404814697776209, 1) = (24372918062998812, 0) := by
  rw [← smallRun_eq d23 false 21908255 22]
  decide +kernel

private theorem tj129_18 : fullWord d23 3951218255 (16404814697776209, 1) (false, 4280722865357147142911) = (22866548408738549, 1) := by
  have ht : val false 130977000 16404814697776209 % d23 = 16404814697776209 := by
    apply val_ret d23 130977000 16404814697776209 false 12783765239870626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 21908255 (16404814697776209, 1) = (24372918062998812, 0) := by
    exact sj129_18_0
  unfold fullWord
  rw [run_forward d23 (by decide) false 3951218255 130977000 21908255 0 16404814697776209 1 (24372918062998812, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_19_0 : run d23 true 951935 (22866548408738549, 1) = (26081249163566399, 0) := by
  rw [← smallRun_eq d23 true 951935 17]
  decide +kernel

private theorem tj129_19 : fullWord d23 3951218255 (22866548408738549, 1) (true, 1237933490600527571830426624) = (21431318489563500, 0) := by
  have ht : val true 1746360 22866548408738549 % d23 = 22866548408738549 := by
    apply val_ret d23 1746360 22866548408738549 true 31728087823907476 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 951935 (22866548408738549, 1) = (26081249163566399, 0) := by
    exact sj129_19_0
  unfold fullWord
  rw [run_forward d23 (by decide) true 3951218255 1746360 951935 0 22866548408738549 1 (26081249163566399, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_20_0 : run d23 false 45985 (36001697260315500, 1) = (21431318489563500, 0) := by
  rw [← smallRun_eq d23 false 45985 13]
  decide +kernel

private theorem tj129_20 : fullWord d23 3951218255 (21431318489563500, 0) (false, 6756146673770930687999) = (10193802547871249, 0) := by
  have ht : val false 83160 36001697260315500 % d23 = 36001697260315500 := by
    apply val_ret d23 83160 36001697260315500 false 27339284972849851 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 45985 (36001697260315500, 1) = (21431318489563500, 0) := by
    exact sj129_20_0
  unfold fullWord
  rw [run_backward d23 (by decide) false 3951218255 83160 45985 0 36001697260315500 1 (21431318489563500, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_21_0 : run d23 true 1535 (10193802547871249, 0) = (23694128301689999, 0) := by
  rw [← smallRun_eq d23 true 1535 8]
  decide +kernel

private theorem tj129_21 : fullWord d23 3951218255 (10193802547871249, 0) (true, 1237935890808600939444404224) = (47164947530951250, 1) := by
  have ht : val true 3960 10193802547871249 % d23 = 10193802547871249 := by
    apply val_ret d23 3960 10193802547871249 true 47219068309262851 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 1535 (10193802547871249, 0) = (23694128301689999, 0) := by
    exact sj129_21_0
  unfold fullWord
  rw [run_forward d23 (by decide) true 3951218255 3960 1535 0 10193802547871249 0 (23694128301689999, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_22_0 : run d23 false 5 (10719306257034375, 1) = (47164947530951250, 1) := by
  rw [← smallRun_eq d23 false 5 0]
  decide +kernel

private theorem tj129_22 : fullWord d23 3951218255 (47164947530951250, 1) (false, 1124000727777607680000) = (0, 0) := by
  have ht : val false 11 10719306257034375 % d23 = 10719306257034375 := by
    apply val_ret d23 11 10719306257034375 false 2048 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 5 (10719306257034375, 1) = (47164947530951250, 1) := by
    exact sj129_22_0
  unfold fullWord
  rw [run_backward d23 (by decide) false 3951218255 11 5 0 10719306257034375 1 (47164947530951250, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj129_23_0 : run d23 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d23 false 1 0]
  decide +kernel

private theorem tj129_23 : fullWord d23 3951218255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d23 = 0 := by
    apply val_ret d23 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 1 (0, 0) = (0, 0) := by
    exact sj129_23_0
  unfold fullWord
  rw [run_forward d23 (by decide) false 3951218255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c129 : wt ((2^3951218345).descFactorial 23/d23)%2=0 := by
  have hf := falling23 (2^(3951218345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 3951218345-90+90=3951218345 by decide] at hf
  rw [← fullEval d23 23 3951218345 word23 (by decide) (by decide) (by dsimp only [word23]; decide) hf]
  rw [show 3951218345-90=3951218255 by decide]
  simp only [word23, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj129_0, tj129_1, tj129_2, tj129_3, tj129_4, tj129_5, tj129_6, tj129_7, tj129_8, tj129_9, tj129_10, tj129_11, tj129_12, tj129_13, tj129_14, tj129_15, tj129_16, tj129_17, tj129_18, tj129_19, tj129_20, tj129_21, tj129_22, tj129_23]

private theorem sj213_0_0 : run d23 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d23 false 1 0]
  decide +kernel

private theorem tj213_0 : fullWord d23 6523130255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d23 = 0 := by
    apply val_ret d23 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 1 (0, 0) = (0, 0) := by
    exact sj213_0_0
  unfold fullWord
  rw [run_forward d23 (by decide) false 6523130255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_1_0 : run d23 true 250000000 (38486131931259967, 1) = (42032345671924342, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj213_1_1 : run d23 true 250000000 (42032345671924342, 1) = (40185124126146217, 0) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj213_1_2 : run d23 true 49627745 (40185124126146217, 0) = (0, 0) := by
  rw [← smallRun_eq d23 true 49627745 23]
  decide +kernel

private theorem tj213_1 : fullWord d23 6523130255 (0, 0) (true, 1237940039285380274899123971) = (20638000288330204, 1) := by
  have ht : val true 3536379000 38486131931259967 % d23 = 38486131931259967 := by
    apply val_ret d23 3536379000 38486131931259967 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 549627745 (38486131931259967, 1) = (0, 0) := by
    exact (joinRun d23 true 549627745 500000000 49627745 (38486131931259967, 1) (40185124126146217, 0) (0, 0) (by decide) (by decide) (joinRun d23 true 500000000 250000000 250000000 (38486131931259967, 1) (42032345671924342, 1) (40185124126146217, 0) (by decide) (by decide) sj213_1_0 sj213_1_1) sj213_1_2)
  unfold fullWord
  rw [run_backward d23 (by decide) true 6523130255 3536379000 549627745 0 38486131931259967 1 (0, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_2_0 : run d23 false 250000000 (26993313966030347, 1) = (33769632109804097, 1) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj213_2_1 : run d23 false 250000000 (33769632109804097, 1) = (4151776496565347, 1) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj213_2_2 : run d23 false 49627745 (4151776496565347, 1) = (20638000288330204, 1) := by
  rw [← smallRun_eq d23 false 49627745 23]
  decide +kernel

private theorem tj213_2 : fullWord d23 6523130255 (20638000288330204, 1) (false, 30106) = (10727655323708334, 1) := by
  have ht : val false 3536379000 26993313966030347 % d23 = 26993313966030347 := by
    apply val_ret d23 3536379000 26993313966030347 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 549627745 (26993313966030347, 1) = (20638000288330204, 1) := by
    exact (joinRun d23 false 549627745 500000000 49627745 (26993313966030347, 1) (4151776496565347, 1) (20638000288330204, 1) (by decide) (by decide) (joinRun d23 false 500000000 250000000 250000000 (26993313966030347, 1) (33769632109804097, 1) (4151776496565347, 1) (by decide) (by decide) sj213_2_0 sj213_2_1) sj213_2_2)
  unfold fullWord
  rw [run_backward d23 (by decide) false 6523130255 3536379000 549627745 0 26993313966030347 1 (20638000288330204, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_3_0 : run d23 true 250000000 (15679929699253279, 1) = (25070780755852654, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj213_3_1 : run d23 true 250000000 (25070780755852654, 1) = (36195720675393904, 0) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj213_3_2 : run d23 true 49627745 (36195720675393904, 0) = (10727655323708334, 1) := by
  rw [← smallRun_eq d23 true 49627745 23]
  decide +kernel

private theorem tj213_3 : fullWord d23 6523130255 (10727655323708334, 1) (true, 1237940039285380274896883909) = (35978566639488780, 0) := by
  have ht : val true 707275800 15679929699253279 % d23 = 15679929699253279 := by
    apply val_ret d23 707275800 15679929699253279 true 29585285269414876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 549627745 (15679929699253279, 1) = (10727655323708334, 1) := by
    exact (joinRun d23 true 549627745 500000000 49627745 (15679929699253279, 1) (36195720675393904, 0) (10727655323708334, 1) (by decide) (by decide) (joinRun d23 true 500000000 250000000 250000000 (15679929699253279, 1) (25070780755852654, 1) (36195720675393904, 0) (by decide) (by decide) sj213_3_0 sj213_3_1) sj213_3_2)
  unfold fullWord
  rw [run_backward d23 (by decide) true 6523130255 707275800 549627745 0 15679929699253279 1 (10727655323708334, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_4_0 : run d23 false 78110545 (21412523735444040, 1) = (35978566639488780, 0) := by
  rw [← smallRun_eq d23 false 78110545 24]
  decide +kernel

private theorem tj213_4 : fullWord d23 6523130255 (35978566639488780, 0) (false, 116896625) = (21937651589904710, 0) := by
  have ht : val false 235758600 21412523735444040 % d23 = 21412523735444040 := by
    apply val_ret d23 235758600 21412523735444040 false 42734300944710376 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 78110545 (21412523735444040, 1) = (35978566639488780, 0) := by
    exact sj213_4_0
  unfold fullWord
  rw [run_backward d23 (by decide) false 6523130255 235758600 78110545 0 21412523735444040 1 (35978566639488780, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_5_0 : run d23 true 250000000 (1784819361037997, 0) = (4657537015369247, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj213_5_1 : run d23 true 250000000 (4657537015369247, 1) = (30807036190564247, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj213_5_2 : run d23 true 49627745 (30807036190564247, 1) = (21937651589904710, 0) := by
  rw [← smallRun_eq d23 true 49627745 23]
  decide +kernel

private theorem tj213_5 : fullWord d23 6523130255 (21937651589904710, 0) (true, 1237940039285380270353077026) = (27982141118471979, 0) := by
  have ht : val true 1178793000 1784819361037997 % d23 = 1784819361037997 := by
    apply val_ret d23 1178793000 1784819361037997 true 16436269594119376 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 549627745 (1784819361037997, 0) = (21937651589904710, 0) := by
    exact (joinRun d23 true 549627745 500000000 49627745 (1784819361037997, 0) (30807036190564247, 1) (21937651589904710, 0) (by decide) (by decide) (joinRun d23 true 500000000 250000000 250000000 (1784819361037997, 0) (4657537015369247, 1) (30807036190564247, 1) (by decide) (by decide) sj213_5_0 sj213_5_1) sj213_5_2)
  unfold fullWord
  rw [run_backward d23 (by decide) true 6523130255 1178793000 549627745 0 1784819361037997 0 (21937651589904710, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_6_0 : run d23 false 156696745 (31833958512638547, 0) = (27982141118471979, 0) := by
  rw [← smallRun_eq d23 false 156696745 25]
  decide +kernel

private theorem tj213_6 : fullWord d23 6523130255 (27982141118471979, 0) (false, 136717357941) = (1324218545546094, 0) := by
  have ht : val false 196465500 31833958512638547 % d23 = 31833958512638547 := by
    apply val_ret d23 196465500 31833958512638547 false 35128497759980626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 156696745 (31833958512638547, 0) = (27982141118471979, 0) := by
    exact sj213_6_0
  unfold fullWord
  rw [run_backward d23 (by decide) false 6523130255 196465500 156696745 0 31833958512638547 0 (27982141118471979, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_7_0 : run d23 true 157648055 (1324218545546094, 0) = (17229272107078084, 1) := by
  rw [← smallRun_eq d23 true 157648055 25]
  decide +kernel

private theorem tj213_7 : fullWord d23 6523130255 (1324218545546094, 0) (true, 1237940039285377018808020794) = (20870650603966360, 1) := by
  have ht : val true 353637900 1324218545546094 % d23 = 1324218545546094 := by
    apply val_ret d23 353637900 1324218545546094 true 30745492534882126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 157648055 (1324218545546094, 0) = (17229272107078084, 1) := by
    exact sj213_7_0
  unfold fullWord
  rw [run_forward d23 (by decide) true 6523130255 353637900 157648055 0 1324218545546094 0 (17229272107078084, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_8_0 : run d23 false 157648055 (20870650603966360, 1) = (23059097349123980, 0) := by
  rw [← smallRun_eq d23 false 157648055 25]
  decide +kernel

private theorem tj213_8 : fullWord d23 6523130255 (20870650603966360, 1) (false, 62382416421940) = (4234529273897835, 0) := by
  have ht : val false 353637900 20870650603966360 % d23 = 20870650603966360 := by
    apply val_ret d23 353637900 20870650603966360 false 30745492534882126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 157648055 (20870650603966360, 1) = (23059097349123980, 0) := by
    exact sj213_8_0
  unfold fullWord
  rw [run_forward d23 (by decide) false 6523130255 353637900 157648055 0 20870650603966360 1 (23059097349123980, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_9_0 : run d23 true 250000000 (42965395059924247, 1) = (20233764258924247, 0) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj213_9_1 : run d23 true 250000000 (20233764258924247, 0) = (41327021947242997, 0) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj213_9_2 : run d23 true 49627745 (41327021947242997, 0) = (4234529273897835, 0) := by
  rw [← smallRun_eq d23 true 49627745 23]
  decide +kernel

private theorem tj213_9 : fullWord d23 6523130255 (4234529273897835, 0) (true, 1237940039284409024438184311) = (3128905567486764, 0) := by
  have ht : val true 1768189500 42965395059924247 % d23 = 42965395059924247 := by
    apply val_ret d23 1768189500 42965395059924247 true 40607254291353751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 549627745 (42965395059924247, 1) = (4234529273897835, 0) := by
    exact (joinRun d23 true 549627745 500000000 49627745 (42965395059924247, 1) (41327021947242997, 0) (4234529273897835, 0) (by decide) (by decide) (joinRun d23 true 500000000 250000000 250000000 (42965395059924247, 1) (20233764258924247, 0) (41327021947242997, 0) (by decide) (by decide) sj213_9_0 sj213_9_1) sj213_9_2)
  unfold fullWord
  rw [run_backward d23 (by decide) true 6523130255 1768189500 549627745 0 42965395059924247 1 (4234529273897835, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_10_0 : run d23 false 156696745 (2392622605597302, 1) = (3128905567486764, 0) := by
  rw [← smallRun_eq d23 false 156696745 25]
  decide +kernel

private theorem tj213_10 : fullWord d23 6523130255 (3128905567486764, 0) (false, 12363045847086206) = (49068085648961729, 1) := by
  have ht : val false 196465500 2392622605597302 % d23 = 2392622605597302 := by
    apply val_ret d23 196465500 2392622605597302 false 35128497759980626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 156696745 (2392622605597302, 1) = (3128905567486764, 0) := by
    exact sj213_10_0
  unfold fullWord
  rw [run_backward d23 (by decide) false 6523130255 196465500 156696745 0 2392622605597302 1 (3128905567486764, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_11_0 : run d23 true 78110545 (45743400704045264, 0) = (49068085648961729, 1) := by
  rw [← smallRun_eq d23 true 78110545 24]
  decide +kernel

private theorem tj213_11 : fullWord d23 6523130255 (49068085648961729, 1) (true, 1237940039156373615080792929) = (24218789477476815, 0) := by
  have ht : val true 117879300 45743400704045264 % d23 = 45743400704045264 := by
    apply val_ret d23 117879300 45743400704045264 true 37320000372529876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 78110545 (45743400704045264, 0) = (49068085648961729, 1) := by
    exact sj213_11_0
  unfold fullWord
  rw [run_backward d23 (by decide) true 6523130255 117879300 78110545 0 45743400704045264 0 (49068085648961729, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_12_0 : run d23 false 475655 (24218789477476815, 0) = (29324978612910045, 1) := by
  rw [← smallRun_eq d23 false 475655 16]
  decide +kernel

private theorem tj213_12 : fullWord d23 6523130255 (24218789477476815, 0) (false, 1103230881185949735) = (43601716911659190, 1) := by
  have ht : val false 39293100 24218789477476815 % d23 = 24218789477476815 := by
    apply val_ret d23 39293100 24218789477476815 false 39511502985079126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 475655 (24218789477476815, 0) = (29324978612910045, 1) := by
    exact sj213_12_0
  unfold fullWord
  rw [run_forward d23 (by decide) false 6523130255 39293100 475655 0 24218789477476815 0 (29324978612910045, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_13_0 : run d23 true 250000000 (12181719770295262, 0) = (30740841517849012, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj213_13_1 : run d23 true 250000000 (30740841517849012, 1) = (20397923305044637, 1) := by
  rw [← smallRun_eq d23 true 250000000 25]
  decide +kernel

private theorem sj213_13_2 : run d23 true 49627745 (20397923305044637, 1) = (43601716911659190, 1) := by
  rw [← smallRun_eq d23 true 49627745 23]
  decide +kernel

private theorem tj213_13 : fullWord d23 6523130255 (43601716911659190, 1) (true, 1237940031577979173601763156) = (38217237165444844, 0) := by
  have ht : val true 1768189500 12181719770295262 % d23 = 12181719770295262 := by
    apply val_ret d23 1768189500 12181719770295262 true 40607254291353751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 549627745 (12181719770295262, 0) = (43601716911659190, 1) := by
    exact (joinRun d23 true 549627745 500000000 49627745 (12181719770295262, 0) (20397923305044637, 1) (43601716911659190, 1) (by decide) (by decide) (joinRun d23 true 500000000 250000000 250000000 (12181719770295262, 0) (30740841517849012, 1) (20397923305044637, 1) (by decide) (by decide) sj213_13_0 sj213_13_1) sj213_13_2)
  unfold fullWord
  rw [run_backward d23 (by decide) true 6523130255 1768189500 549627745 0 12181719770295262 0 (43601716911659190, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_14_0 : run d23 false 250000000 (23309147754551867, 1) = (2940776832456242, 1) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj213_14_1 : run d23 false 250000000 (2940776832456242, 1) = (14037953060451242, 1) := by
  rw [← smallRun_eq d23 false 250000000 25]
  decide +kernel

private theorem sj213_14_2 : run d23 false 49627745 (14037953060451242, 1) = (38217237165444844, 0) := by
  rw [← smallRun_eq d23 false 49627745 23]
  decide +kernel

private theorem tj213_14 : fullWord d23 6523130255 (38217237165444844, 0) (false, 43714229649594412831) = (16220906396604039, 0) := by
  have ht : val false 1768189500 23309147754551867 % d23 = 23309147754551867 := by
    apply val_ret d23 1768189500 23309147754551867 false 40607254291353751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 549627745 (23309147754551867, 1) = (38217237165444844, 0) := by
    exact (joinRun d23 false 549627745 500000000 49627745 (23309147754551867, 1) (14037953060451242, 1) (38217237165444844, 0) (by decide) (by decide) (joinRun d23 false 500000000 250000000 250000000 (23309147754551867, 1) (2940776832456242, 1) (14037953060451242, 1) (by decide) (by decide) sj213_14_0 sj213_14_1) sj213_14_2)
  unfold fullWord
  rw [run_backward d23 (by decide) false 6523130255 1768189500 549627745 0 23309147754551867 1 (38217237165444844, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_15_0 : run d23 true 157648055 (16220906396604039, 0) = (44496941893513219, 0) := by
  rw [← smallRun_eq d23 true 157648055 25]
  decide +kernel

private theorem tj213_15 : fullWord d23 6523130255 (16220906396604039, 0) (true, 1237939839963402053832986864) = (30722312169829545, 0) := by
  have ht : val true 353637900 16220906396604039 % d23 = 16220906396604039 := by
    apply val_ret d23 353637900 16220906396604039 true 30745492534882126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 157648055 (16220906396604039, 0) = (44496941893513219, 0) := by
    exact sj213_15_0
  unfold fullWord
  rw [run_forward d23 (by decide) true 6523130255 353637900 157648055 0 16220906396604039 0 (44496941893513219, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_16_0 : run d23 false 78110545 (40057298635952685, 1) = (30722312169829545, 0) := by
  rw [← smallRun_eq d23 false 78110545 24]
  decide +kernel

private theorem tj213_16 : fullWord d23 6523130255 (30722312169829545, 0) (false, 720308216440924653695) = (5691159300837635, 0) := by
  have ht : val false 117879300 40057298635952685 % d23 = 40057298635952685 := by
    apply val_ret d23 117879300 40057298635952685 false 37320000372529876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 78110545 (40057298635952685, 1) = (30722312169829545, 0) := by
    exact sj213_16_0
  unfold fullWord
  rw [run_backward d23 (by decide) false 6523130255 117879300 78110545 0 40057298635952685 1 (30722312169829545, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_17_0 : run d23 true 236234255 (5691159300837635, 0) = (20168764053728147, 1) := by
  rw [← smallRun_eq d23 true 236234255 25]
  decide +kernel

private theorem tj213_17 : fullWord d23 6523130255 (5691159300837635, 0) (true, 1237938017598003364216382656) = (9583437988754334, 0) := by
  have ht : val true 392931000 5691159300837635 % d23 = 5691159300837635 := by
    apply val_ret d23 392931000 5691159300837635 true 38351295719611876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 236234255 (5691159300837635, 0) = (20168764053728147, 1) := by
    exact sj213_17_0
  unfold fullWord
  rw [run_forward d23 (by decide) true 6523130255 392931000 236234255 0 5691159300837635 0 (20168764053728147, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_18_0 : run d23 false 25719745 (40354429209850062, 0) = (9583437988754334, 0) := by
  rw [← smallRun_eq d23 false 25719745 22]
  decide +kernel

private theorem tj213_18 : fullWord d23 6523130255 (9583437988754334, 0) (false, 4280722865357147142911) = (19553308292927924, 0) := by
  have ht : val false 130977000 40354429209850062 % d23 = 40354429209850062 := by
    apply val_ret d23 130977000 40354429209850062 false 12783765239870626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 25719745 (40354429209850062, 0) = (9583437988754334, 0) := by
    exact sj213_18_0
  unfold fullWord
  rw [run_backward d23 (by decide) false 6523130255 130977000 25719745 0 40354429209850062 0 (9583437988754334, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_19_0 : run d23 true 1270705 (48104551109837024, 1) = (19553308292927924, 0) := by
  rw [← smallRun_eq d23 true 1270705 18]
  decide +kernel

private theorem tj213_19 : fullWord d23 6523130255 (19553308292927924, 0) (true, 1237933490600527571830426624) = (19872146670358500, 0) := by
  have ht : val true 1746360 48104551109837024 % d23 = 48104551109837024 := by
    apply val_ret d23 1746360 48104551109837024 true 31728087823907476 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 1270705 (48104551109837024, 1) = (19553308292927924, 0) := by
    exact sj213_19_0
  unfold fullWord
  rw [run_backward d23 (by decide) true 6523130255 1746360 1270705 0 48104551109837024 1 (19553308292927924, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_20_0 : run d23 false 59855 (19872146670358500, 0) = (20994668500467375, 1) := by
  rw [← smallRun_eq d23 false 59855 13]
  decide +kernel

private theorem tj213_20 : fullWord d23 6523130255 (19872146670358500, 0) (false, 6756146673770930687999) = (48783305073194999, 1) := by
  have ht : val false 83160 19872146670358500 % d23 = 19872146670358500 := by
    apply val_ret d23 83160 19872146670358500 false 27339284972849851 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 59855 (19872146670358500, 0) = (20994668500467375, 1) := by
    exact sj213_20_0
  unfold fullWord
  rw [run_forward d23 (by decide) false 6523130255 83160 59855 0 19872146670358500 0 (20994668500467375, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_21_0 : run d23 true 3505 (34413434558724374, 0) = (48783305073194999, 1) := by
  rw [← smallRun_eq d23 true 3505 9]
  decide +kernel

private theorem tj213_21 : fullWord d23 6523130255 (48783305073194999, 1) (true, 1237935890808600939444404224) = (40733363776730625, 1) := by
  have ht : val true 3960 34413434558724374 % d23 = 34413434558724374 := by
    apply val_ret d23 3960 34413434558724374 true 47219068309262851 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 true 3505 (34413434558724374, 0) = (48783305073194999, 1) := by
    exact sj213_21_0
  unfold fullWord
  rw [run_backward d23 (by decide) true 6523130255 3960 3505 0 34413434558724374 0 (48783305073194999, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_22_0 : run d23 false 7 (10719306257034375, 1) = (40733363776730625, 1) := by
  rw [← smallRun_eq d23 false 7 0]
  decide +kernel

private theorem tj213_22 : fullWord d23 6523130255 (40733363776730625, 1) (false, 1124000727777607680000) = (0, 0) := by
  have ht : val false 11 10719306257034375 % d23 = 10719306257034375 := by
    apply val_ret d23 11 10719306257034375 false 2048 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 7 (10719306257034375, 1) = (40733363776730625, 1) := by
    exact sj213_22_0
  unfold fullWord
  rw [run_backward d23 (by decide) false 6523130255 11 7 0 10719306257034375 1 (40733363776730625, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj213_23_0 : run d23 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d23 false 1 0]
  decide +kernel

private theorem tj213_23 : fullWord d23 6523130255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d23 = 0 := by
    apply val_ret d23 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d23 false 1 (0, 0) = (0, 0) := by
    exact sj213_23_0
  unfold fullWord
  rw [run_forward d23 (by decide) false 6523130255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c213 : wt ((2^6523130345).descFactorial 23/d23)%2=0 := by
  have hf := falling23 (2^(6523130345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 6523130345-90+90=6523130345 by decide] at hf
  rw [← fullEval d23 23 6523130345 word23 (by decide) (by decide) (by dsimp only [word23]; decide) hf]
  rw [show 6523130345-90=6523130255 by decide]
  simp only [word23, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj213_0, tj213_1, tj213_2, tj213_3, tj213_4, tj213_5, tj213_6, tj213_7, tj213_8, tj213_9, tj213_10, tj213_11, tj213_12, tj213_13, tj213_14, tj213_15, tj213_16, tj213_17, tj213_18, tj213_19, tj213_20, tj213_21, tj213_22, tj213_23]

theorem finite_23 (r : ℕ) (hr : r ∈ ([1379306345, 3951218345, 6523130345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 23 / d23)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact c45
  · exact c129
  · exact c213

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


private theorem sj192_0_0 : run d24 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d24 false 1 0]
  decide +kernel

private theorem tj192_0 : fullWord d24 5880152255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d24 = 0 := by
    apply val_ret d24 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 1 (0, 0) = (0, 0) := by
    exact sj192_0_0
  unfold fullWord
  rw [run_forward d24 (by decide) false 5880152255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_1_0 : run d24 true 250000000 (0, 0) = (106109487788493750, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_1 : run d24 true 250000000 (106109487788493750, 1) = (107499202332369375, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_2 : run d24 true 250000000 (107499202332369375, 0) = (9150261142522500, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_3 : run d24 true 250000000 (9150261142522500, 0) = (127210578466661250, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_4 : run d24 true 250000000 (127210578466661250, 0) = (92125072914847500, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_5 : run d24 true 250000000 (92125072914847500, 0) = (120574159926845625, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_6 : run d24 true 250000000 (120574159926845625, 0) = (116055376468721250, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_7 : run d24 true 250000000 (116055376468721250, 1) = (41769501282856875, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_8 : run d24 true 250000000 (41769501282856875, 0) = (95931160504554375, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_9 : run d24 true 250000000 (95931160504554375, 0) = (139546561665575625, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_10 : run d24 true 250000000 (139546561665575625, 0) = (69095948404580625, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_11 : run d24 true 250000000 (69095948404580625, 1) = (4656457207276875, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_12 : run d24 true 250000000 (4656457207276875, 1) = (18343662823550625, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_13 : run d24 true 250000000 (18343662823550625, 1) = (143204394605745000, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_14 : run d24 true 250000000 (143204394605745000, 1) = (78065574648311250, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_15 : run d24 true 250000000 (78065574648311250, 0) = (95945072845936875, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_16 : run d24 true 250000000 (95945072845936875, 1) = (146838584541371250, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_17 : run d24 true 250000000 (146838584541371250, 0) = (133558369515821250, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_18 : run d24 true 250000000 (133558369515821250, 1) = (64077752607433125, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_19 : run d24 true 250000000 (64077752607433125, 1) = (4002189055837500, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_20 : run d24 true 250000000 (4002189055837500, 1) = (19752327246526875, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_21 : run d24 true 250000000 (19752327246526875, 1) = (17815471054445625, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_22 : run d24 true 250000000 (17815471054445625, 0) = (112567438756245000, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_1_23 : run d24 true 130152255 (112567438756245000, 0) = (73177704908571217, 1) := by
  rw [← smallRun_eq d24 true 130152255 24]
  decide +kernel

private theorem tj192_1 : fullWord d24 5880152255 (0, 0) (true, 1237940039285380274899123948) = (33890960751572681, 0) := by
  have ht : val true 10609137000 0 % d24 = 0 := by
    apply val_ret d24 10609137000 0 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 5880152255 (0, 0) = (73177704908571217, 1) := by
    exact (joinRun d24 true 5880152255 5750000000 130152255 (0, 0) (112567438756245000, 0) (73177704908571217, 1) (by decide) (by decide) (joinRun d24 true 5750000000 5500000000 250000000 (0, 0) (17815471054445625, 0) (112567438756245000, 0) (by decide) (by decide) (joinRun d24 true 5500000000 5250000000 250000000 (0, 0) (19752327246526875, 1) (17815471054445625, 0) (by decide) (by decide) (joinRun d24 true 5250000000 5000000000 250000000 (0, 0) (4002189055837500, 1) (19752327246526875, 1) (by decide) (by decide) (joinRun d24 true 5000000000 4750000000 250000000 (0, 0) (64077752607433125, 1) (4002189055837500, 1) (by decide) (by decide) (joinRun d24 true 4750000000 4500000000 250000000 (0, 0) (133558369515821250, 1) (64077752607433125, 1) (by decide) (by decide) (joinRun d24 true 4500000000 4250000000 250000000 (0, 0) (146838584541371250, 0) (133558369515821250, 1) (by decide) (by decide) (joinRun d24 true 4250000000 4000000000 250000000 (0, 0) (95945072845936875, 1) (146838584541371250, 0) (by decide) (by decide) (joinRun d24 true 4000000000 3750000000 250000000 (0, 0) (78065574648311250, 0) (95945072845936875, 1) (by decide) (by decide) (joinRun d24 true 3750000000 3500000000 250000000 (0, 0) (143204394605745000, 1) (78065574648311250, 0) (by decide) (by decide) (joinRun d24 true 3500000000 3250000000 250000000 (0, 0) (18343662823550625, 1) (143204394605745000, 1) (by decide) (by decide) (joinRun d24 true 3250000000 3000000000 250000000 (0, 0) (4656457207276875, 1) (18343662823550625, 1) (by decide) (by decide) (joinRun d24 true 3000000000 2750000000 250000000 (0, 0) (69095948404580625, 1) (4656457207276875, 1) (by decide) (by decide) (joinRun d24 true 2750000000 2500000000 250000000 (0, 0) (139546561665575625, 0) (69095948404580625, 1) (by decide) (by decide) (joinRun d24 true 2500000000 2250000000 250000000 (0, 0) (95931160504554375, 0) (139546561665575625, 0) (by decide) (by decide) (joinRun d24 true 2250000000 2000000000 250000000 (0, 0) (41769501282856875, 0) (95931160504554375, 0) (by decide) (by decide) (joinRun d24 true 2000000000 1750000000 250000000 (0, 0) (116055376468721250, 1) (41769501282856875, 0) (by decide) (by decide) (joinRun d24 true 1750000000 1500000000 250000000 (0, 0) (120574159926845625, 0) (116055376468721250, 1) (by decide) (by decide) (joinRun d24 true 1500000000 1250000000 250000000 (0, 0) (92125072914847500, 0) (120574159926845625, 0) (by decide) (by decide) (joinRun d24 true 1250000000 1000000000 250000000 (0, 0) (127210578466661250, 0) (92125072914847500, 0) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (0, 0) (9150261142522500, 0) (127210578466661250, 0) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (0, 0) (107499202332369375, 0) (9150261142522500, 0) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (0, 0) (106109487788493750, 1) (107499202332369375, 0) (by decide) (by decide) sj192_1_0 sj192_1_1) sj192_1_2) sj192_1_3) sj192_1_4) sj192_1_5) sj192_1_6) sj192_1_7) sj192_1_8) sj192_1_9) sj192_1_10) sj192_1_11) sj192_1_12) sj192_1_13) sj192_1_14) sj192_1_15) sj192_1_16) sj192_1_17) sj192_1_18) sj192_1_19) sj192_1_20) sj192_1_21) sj192_1_22) sj192_1_23)
  unfold fullWord
  rw [run_forward d24 (by decide) true 5880152255 10609137000 5880152255 0 0 0 (73177704908571217, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_2_0 : run d24 false 250000000 (33890960751572681, 0) = (137698331080982681, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_1 : run d24 false 250000000 (137698331080982681, 0) = (77182469307321431, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_2 : run d24 false 250000000 (77182469307321431, 1) = (100921117043421431, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_3 : run d24 false 250000000 (100921117043421431, 0) = (15683562921323306, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_4 : run d24 false 250000000 (15683562921323306, 0) = (109766887308456431, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_5 : run d24 false 250000000 (109766887308456431, 0) = (42670082113208306, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_6 : run d24 false 250000000 (42670082113208306, 0) = (71315417266890806, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_7 : run d24 false 250000000 (71315417266890806, 1) = (112382885852365181, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_8 : run d24 false 250000000 (112382885852365181, 0) = (59227393692141431, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_9 : run d24 false 250000000 (59227393692141431, 1) = (52867807414969556, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_10 : run d24 false 250000000 (52867807414969556, 1) = (103029705503978306, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_11 : run d24 false 250000000 (103029705503978306, 0) = (52723487166775181, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_12 : run d24 false 250000000 (52723487166775181, 0) = (23235688207028306, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_13 : run d24 false 250000000 (23235688207028306, 1) = (51338068068415181, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_14 : run d24 false 250000000 (51338068068415181, 0) = (12886216424130806, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_15 : run d24 false 250000000 (12886216424130806, 0) = (107410767573531431, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_16 : run d24 false 250000000 (107410767573531431, 1) = (63055079014680806, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_17 : run d24 false 250000000 (63055079014680806, 1) = (103359477921499556, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_18 : run d24 false 250000000 (103359477921499556, 0) = (42947652554728931, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_19 : run d24 false 250000000 (42947652554728931, 0) = (74713251354244556, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_20 : run d24 false 250000000 (74713251354244556, 0) = (80491141949768306, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_21 : run d24 false 250000000 (80491141949768306, 1) = (145716925658100806, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_22 : run d24 false 250000000 (145716925658100806, 0) = (25929249372529556, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_2_23 : run d24 false 130152255 (25929249372529556, 0) = (122531353826996083, 0) := by
  rw [← smallRun_eq d24 false 130152255 24]
  decide +kernel

private theorem tj192_2 : fullWord d24 5880152255 (33890960751572681, 0) (false, 35925) = (38691663908325517, 1) := by
  have ht : val false 10609137000 33890960751572681 % d24 = 33890960751572681 := by
    apply val_ret d24 10609137000 33890960751572681 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 5880152255 (33890960751572681, 0) = (122531353826996083, 0) := by
    exact (joinRun d24 false 5880152255 5750000000 130152255 (33890960751572681, 0) (25929249372529556, 0) (122531353826996083, 0) (by decide) (by decide) (joinRun d24 false 5750000000 5500000000 250000000 (33890960751572681, 0) (145716925658100806, 0) (25929249372529556, 0) (by decide) (by decide) (joinRun d24 false 5500000000 5250000000 250000000 (33890960751572681, 0) (80491141949768306, 1) (145716925658100806, 0) (by decide) (by decide) (joinRun d24 false 5250000000 5000000000 250000000 (33890960751572681, 0) (74713251354244556, 0) (80491141949768306, 1) (by decide) (by decide) (joinRun d24 false 5000000000 4750000000 250000000 (33890960751572681, 0) (42947652554728931, 0) (74713251354244556, 0) (by decide) (by decide) (joinRun d24 false 4750000000 4500000000 250000000 (33890960751572681, 0) (103359477921499556, 0) (42947652554728931, 0) (by decide) (by decide) (joinRun d24 false 4500000000 4250000000 250000000 (33890960751572681, 0) (63055079014680806, 1) (103359477921499556, 0) (by decide) (by decide) (joinRun d24 false 4250000000 4000000000 250000000 (33890960751572681, 0) (107410767573531431, 1) (63055079014680806, 1) (by decide) (by decide) (joinRun d24 false 4000000000 3750000000 250000000 (33890960751572681, 0) (12886216424130806, 0) (107410767573531431, 1) (by decide) (by decide) (joinRun d24 false 3750000000 3500000000 250000000 (33890960751572681, 0) (51338068068415181, 0) (12886216424130806, 0) (by decide) (by decide) (joinRun d24 false 3500000000 3250000000 250000000 (33890960751572681, 0) (23235688207028306, 1) (51338068068415181, 0) (by decide) (by decide) (joinRun d24 false 3250000000 3000000000 250000000 (33890960751572681, 0) (52723487166775181, 0) (23235688207028306, 1) (by decide) (by decide) (joinRun d24 false 3000000000 2750000000 250000000 (33890960751572681, 0) (103029705503978306, 0) (52723487166775181, 0) (by decide) (by decide) (joinRun d24 false 2750000000 2500000000 250000000 (33890960751572681, 0) (52867807414969556, 1) (103029705503978306, 0) (by decide) (by decide) (joinRun d24 false 2500000000 2250000000 250000000 (33890960751572681, 0) (59227393692141431, 1) (52867807414969556, 1) (by decide) (by decide) (joinRun d24 false 2250000000 2000000000 250000000 (33890960751572681, 0) (112382885852365181, 0) (59227393692141431, 1) (by decide) (by decide) (joinRun d24 false 2000000000 1750000000 250000000 (33890960751572681, 0) (71315417266890806, 1) (112382885852365181, 0) (by decide) (by decide) (joinRun d24 false 1750000000 1500000000 250000000 (33890960751572681, 0) (42670082113208306, 0) (71315417266890806, 1) (by decide) (by decide) (joinRun d24 false 1500000000 1250000000 250000000 (33890960751572681, 0) (109766887308456431, 0) (42670082113208306, 0) (by decide) (by decide) (joinRun d24 false 1250000000 1000000000 250000000 (33890960751572681, 0) (15683562921323306, 0) (109766887308456431, 0) (by decide) (by decide) (joinRun d24 false 1000000000 750000000 250000000 (33890960751572681, 0) (100921117043421431, 0) (15683562921323306, 0) (by decide) (by decide) (joinRun d24 false 750000000 500000000 250000000 (33890960751572681, 0) (77182469307321431, 1) (100921117043421431, 0) (by decide) (by decide) (joinRun d24 false 500000000 250000000 250000000 (33890960751572681, 0) (137698331080982681, 0) (77182469307321431, 1) (by decide) (by decide) sj192_2_0 sj192_2_1) sj192_2_2) sj192_2_3) sj192_2_4) sj192_2_5) sj192_2_6) sj192_2_7) sj192_2_8) sj192_2_9) sj192_2_10) sj192_2_11) sj192_2_12) sj192_2_13) sj192_2_14) sj192_2_15) sj192_2_16) sj192_2_17) sj192_2_18) sj192_2_19) sj192_2_20) sj192_2_21) sj192_2_22) sj192_2_23)
  unfold fullWord
  rw [run_forward d24 (by decide) false 5880152255 10609137000 5880152255 0 33890960751572681 0 (122531353826996083, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_3_0 : run d24 true 250000000 (38691663908325517, 1) = (127280029299036142, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_1 : run d24 true 250000000 (127280029299036142, 1) = (13869624771458017, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_2 : run d24 true 250000000 (13869624771458017, 0) = (54194523686981767, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_3 : run d24 true 250000000 (54194523686981767, 1) = (101012958803745517, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_4 : run d24 true 250000000 (101012958803745517, 0) = (101007760110713017, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_5 : run d24 true 250000000 (101007760110713017, 1) = (47225811781826767, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_6 : run d24 true 250000000 (47225811781826767, 0) = (103548878812868017, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_7 : run d24 true 250000000 (103548878812868017, 1) = (135616286543818642, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_8 : run d24 true 250000000 (135616286543818642, 0) = (75302024105361142, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_9 : run d24 true 250000000 (75302024105361142, 1) = (1876452270306142, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_10 : run d24 true 250000000 (1876452270306142, 0) = (73723063549716142, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_11 : run d24 true 250000000 (73723063549716142, 1) = (119926611147396142, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_12 : run d24 true 250000000 (119926611147396142, 1) = (15405042570531142, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_13 : run d24 true 250000000 (15405042570531142, 1) = (1266420122423017, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_14 : run d24 true 250000000 (1266420122423017, 1) = (24643671289665517, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_15 : run d24 true 250000000 (24643671289665517, 1) = (39632906141066767, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_16 : run d24 true 250000000 (39632906141066767, 1) = (90428086123956142, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_17 : run d24 true 250000000 (90428086123956142, 0) = (119240079373343017, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_18 : run d24 true 250000000 (119240079373343017, 0) = (117345328541179267, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_19 : run d24 true 250000000 (117345328541179267, 0) = (35684848361618017, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_20 : run d24 true 250000000 (35684848361618017, 0) = (142962964479263017, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_21 : run d24 true 250000000 (142962964479263017, 1) = (135653179197274267, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_22 : run d24 true 250000000 (135653179197274267, 1) = (60182155919466142, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_3_23 : run d24 true 130152255 (60182155919466142, 0) = (27077881168182798, 0) := by
  rw [← smallRun_eq d24 true 130152255 24]
  decide +kernel

private theorem tj192_3 : fullWord d24 5880152255 (38691663908325517, 1) (true, 1237940039285380274896191448) = (112770646679234575, 1) := by
  have ht : val true 10609137000 38691663908325517 % d24 = 38691663908325517 := by
    apply val_ret d24 10609137000 38691663908325517 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 5880152255 (38691663908325517, 1) = (27077881168182798, 0) := by
    exact (joinRun d24 true 5880152255 5750000000 130152255 (38691663908325517, 1) (60182155919466142, 0) (27077881168182798, 0) (by decide) (by decide) (joinRun d24 true 5750000000 5500000000 250000000 (38691663908325517, 1) (135653179197274267, 1) (60182155919466142, 0) (by decide) (by decide) (joinRun d24 true 5500000000 5250000000 250000000 (38691663908325517, 1) (142962964479263017, 1) (135653179197274267, 1) (by decide) (by decide) (joinRun d24 true 5250000000 5000000000 250000000 (38691663908325517, 1) (35684848361618017, 0) (142962964479263017, 1) (by decide) (by decide) (joinRun d24 true 5000000000 4750000000 250000000 (38691663908325517, 1) (117345328541179267, 0) (35684848361618017, 0) (by decide) (by decide) (joinRun d24 true 4750000000 4500000000 250000000 (38691663908325517, 1) (119240079373343017, 0) (117345328541179267, 0) (by decide) (by decide) (joinRun d24 true 4500000000 4250000000 250000000 (38691663908325517, 1) (90428086123956142, 0) (119240079373343017, 0) (by decide) (by decide) (joinRun d24 true 4250000000 4000000000 250000000 (38691663908325517, 1) (39632906141066767, 1) (90428086123956142, 0) (by decide) (by decide) (joinRun d24 true 4000000000 3750000000 250000000 (38691663908325517, 1) (24643671289665517, 1) (39632906141066767, 1) (by decide) (by decide) (joinRun d24 true 3750000000 3500000000 250000000 (38691663908325517, 1) (1266420122423017, 1) (24643671289665517, 1) (by decide) (by decide) (joinRun d24 true 3500000000 3250000000 250000000 (38691663908325517, 1) (15405042570531142, 1) (1266420122423017, 1) (by decide) (by decide) (joinRun d24 true 3250000000 3000000000 250000000 (38691663908325517, 1) (119926611147396142, 1) (15405042570531142, 1) (by decide) (by decide) (joinRun d24 true 3000000000 2750000000 250000000 (38691663908325517, 1) (73723063549716142, 1) (119926611147396142, 1) (by decide) (by decide) (joinRun d24 true 2750000000 2500000000 250000000 (38691663908325517, 1) (1876452270306142, 0) (73723063549716142, 1) (by decide) (by decide) (joinRun d24 true 2500000000 2250000000 250000000 (38691663908325517, 1) (75302024105361142, 1) (1876452270306142, 0) (by decide) (by decide) (joinRun d24 true 2250000000 2000000000 250000000 (38691663908325517, 1) (135616286543818642, 0) (75302024105361142, 1) (by decide) (by decide) (joinRun d24 true 2000000000 1750000000 250000000 (38691663908325517, 1) (103548878812868017, 1) (135616286543818642, 0) (by decide) (by decide) (joinRun d24 true 1750000000 1500000000 250000000 (38691663908325517, 1) (47225811781826767, 0) (103548878812868017, 1) (by decide) (by decide) (joinRun d24 true 1500000000 1250000000 250000000 (38691663908325517, 1) (101007760110713017, 1) (47225811781826767, 0) (by decide) (by decide) (joinRun d24 true 1250000000 1000000000 250000000 (38691663908325517, 1) (101012958803745517, 0) (101007760110713017, 1) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (38691663908325517, 1) (54194523686981767, 1) (101012958803745517, 0) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (38691663908325517, 1) (13869624771458017, 0) (54194523686981767, 1) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (38691663908325517, 1) (127280029299036142, 1) (13869624771458017, 0) (by decide) (by decide) sj192_3_0 sj192_3_1) sj192_3_2) sj192_3_3) sj192_3_4) sj192_3_5) sj192_3_6) sj192_3_7) sj192_3_8) sj192_3_9) sj192_3_10) sj192_3_11) sj192_3_12) sj192_3_13) sj192_3_14) sj192_3_15) sj192_3_16) sj192_3_17) sj192_3_18) sj192_3_19) sj192_3_20) sj192_3_21) sj192_3_22) sj192_3_23)
  unfold fullWord
  rw [run_forward d24 (by decide) true 5880152255 10609137000 5880152255 0 38691663908325517 1 (27077881168182798, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_4_0 : run d24 false 60964465 (22502002708178600, 0) = (112770646679234575, 1) := by
  rw [← smallRun_eq d24 false 60964465 23]
  decide +kernel

private theorem tj192_4 : fullWord d24 5880152255 (112770646679234575, 1) (false, 168423870) = (89979932537534645, 1) := by
  have ht : val false 424365480 22502002708178600 % d24 = 22502002708178600 := by
    apply val_ret d24 424365480 22502002708178600 false 17751171161648926 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 60964465 (22502002708178600, 0) = (112770646679234575, 1) := by
    exact sj192_4_0
  unfold fullWord
  rw [run_backward d24 (by decide) false 5880152255 424365480 60964465 0 22502002708178600 0 (112770646679234575, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_5_0 : run d24 true 250000000 (89979932537534645, 1) = (26036657010091520, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_5_1 : run d24 true 250000000 (26036657010091520, 0) = (108542193394248395, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_5_2 : run d24 true 250000000 (108542193394248395, 1) = (90426636094209020, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_5_3 : run d24 true 250000000 (90426636094209020, 1) = (17794853326227770, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_5_4 : run d24 true 164980255 (17794853326227770, 1) = (147387840455471327, 0) := by
  rw [← smallRun_eq d24 true 164980255 25]
  decide +kernel

private theorem tj192_5 : fullWord d24 5880152255 (89979932537534645, 1) (true, 1237940039285380267664454628) = (58601881492779876, 0) := by
  have ht : val true 1178793000 89979932537534645 % d24 = 89979932537534645 := by
    apply val_ret d24 1178793000 89979932537534645 true 115053887158835626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 1164980255 (89979932537534645, 1) = (147387840455471327, 0) := by
    exact (joinRun d24 true 1164980255 1000000000 164980255 (89979932537534645, 1) (17794853326227770, 1) (147387840455471327, 0) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (89979932537534645, 1) (90426636094209020, 1) (17794853326227770, 1) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (89979932537534645, 1) (108542193394248395, 1) (90426636094209020, 1) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (89979932537534645, 1) (26036657010091520, 0) (108542193394248395, 1) (by decide) (by decide) sj192_5_0 sj192_5_1) sj192_5_2) sj192_5_3) sj192_5_4)
  unfold fullWord
  rw [run_forward d24 (by decide) true 5880152255 1178793000 1164980255 0 89979932537534645 1 (147387840455471327, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_6_0 : run d24 false 250000000 (48667366996750218, 1) = (28102372045789593, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_6_1 : run d24 false 250000000 (28102372045789593, 0) = (122041160594532093, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_6_2 : run d24 false 250000000 (122041160594532093, 1) = (81960600341997093, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_6_3 : run d24 false 250000000 (81960600341997093, 1) = (106601044425417093, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_6_4 : run d24 false 192605745 (106601044425417093, 1) = (58601881492779876, 0) := by
  rw [← smallRun_eq d24 false 192605745 25]
  decide +kernel

private theorem tj192_6 : fullWord d24 5880152255 (58601881492779876, 0) (false, 241276443495) = (131668884578572452, 0) := by
  have ht : val false 3536379000 48667366996750218 % d24 = 48667366996750218 := by
    apply val_ret d24 3536379000 48667366996750218 false 49308808782358126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 1192605745 (48667366996750218, 1) = (58601881492779876, 0) := by
    exact (joinRun d24 false 1192605745 1000000000 192605745 (48667366996750218, 1) (106601044425417093, 1) (58601881492779876, 0) (by decide) (by decide) (joinRun d24 false 1000000000 750000000 250000000 (48667366996750218, 1) (81960600341997093, 1) (106601044425417093, 1) (by decide) (by decide) (joinRun d24 false 750000000 500000000 250000000 (48667366996750218, 1) (122041160594532093, 1) (81960600341997093, 1) (by decide) (by decide) (joinRun d24 false 500000000 250000000 250000000 (48667366996750218, 1) (28102372045789593, 0) (122041160594532093, 1) (by decide) (by decide) sj192_6_0 sj192_6_1) sj192_6_2) sj192_6_3) sj192_6_4)
  unfold fullWord
  rw [run_backward d24 (by decide) false 5880152255 3536379000 1192605745 0 48667366996750218 1 (58601881492779876, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_7_0 : run d24 true 182211745 (117645977771861503, 0) = (131668884578572452, 0) := by
  rw [← smallRun_eq d24 true 182211745 25]
  decide +kernel

private theorem tj192_7 : fullWord d24 5880152255 (131668884578572452, 0) (true, 1237940039285373874308788128) = (12631822480077425, 0) := by
  have ht : val true 757795500 117645977771861503 % d24 = 117645977771861503 := by
    apply val_ret d24 757795500 117645977771861503 true 12430792130006251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 182211745 (117645977771861503, 0) = (131668884578572452, 0) := by
    exact sj192_7_0
  unfold fullWord
  rw [run_backward d24 (by decide) true 5880152255 757795500 182211745 0 117645977771861503 0 (131668884578572452, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_8_0 : run d24 false 60964465 (141897228656179900, 1) = (12631822480077425, 0) := by
  rw [← smallRun_eq d24 false 60964465 23]
  decide +kernel

private theorem tj192_8 : fullWord d24 5880152255 (12631822480077425, 0) (false, 137272511800830) = (114356098951764055, 0) := by
  have ht : val false 212182740 141897228656179900 % d24 = 141897228656179900 := by
    apply val_ret d24 212182740 141897228656179900 false 74137244263357276 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 60964465 (141897228656179900, 1) = (12631822480077425, 0) := by
    exact sj192_8_0
  unfold fullWord
  rw [run_backward d24 (by decide) false 5880152255 212182740 60964465 0 141897228656179900 1 (12631822480077425, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_9_0 : run d24 true 250000000 (143096260421094582, 1) = (39308896885668957, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_9_1 : run d24 true 250000000 (39308896885668957, 0) = (76079168219343957, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_9_2 : run d24 true 250000000 (76079168219343957, 0) = (87381867424957707, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_9_3 : run d24 true 250000000 (87381867424957707, 0) = (129625251220125207, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_9_4 : run d24 true 250000000 (129625251220125207, 0) = (88464689809035207, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_9_5 : run d24 true 250000000 (88464689809035207, 1) = (51541059605891457, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_9_6 : run d24 true 250000000 (51541059605891457, 1) = (114203388894255207, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_9_7 : run d24 true 250000000 (114203388894255207, 1) = (143614734292944582, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_9_8 : run d24 true 250000000 (143614734292944582, 1) = (10729285034823957, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_9_9 : run d24 true 250000000 (10729285034823957, 0) = (40964668523814582, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_9_10 : run d24 true 250000000 (40964668523814582, 1) = (95399874033753957, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_9_11 : run d24 true 250000000 (95399874033753957, 1) = (95099399099310207, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_9_12 : run d24 true 250000000 (95099399099310207, 0) = (11050864000712082, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_9_13 : run d24 true 250000000 (11050864000712082, 0) = (2335401901247082, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_9_14 : run d24 true 250000000 (2335401901247082, 0) = (24499302948350832, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_9_15 : run d24 true 250000000 (24499302948350832, 1) = (117893371031972082, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_9_16 : run d24 true 250000000 (117893371031972082, 0) = (131643384169712082, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_9_17 : run d24 true 250000000 (131643384169712082, 1) = (54930268587174582, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_9_18 : run d24 true 228984745 (54930268587174582, 1) = (114356098951764055, 0) := by
  rw [← smallRun_eq d24 true 228984745 25]
  decide +kernel

private theorem tj192_9 : fullWord d24 5880152255 (114356098951764055, 0) (true, 1237940039282974228860479668) = (47424471338090911, 1) := by
  have ht : val true 5304568500 143096260421094582 % d24 = 143096260421094582 := by
    apply val_ret d24 5304568500 143096260421094582 true 139224871856070001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 4728984745 (143096260421094582, 1) = (114356098951764055, 0) := by
    exact (joinRun d24 true 4728984745 4500000000 228984745 (143096260421094582, 1) (54930268587174582, 1) (114356098951764055, 0) (by decide) (by decide) (joinRun d24 true 4500000000 4250000000 250000000 (143096260421094582, 1) (131643384169712082, 1) (54930268587174582, 1) (by decide) (by decide) (joinRun d24 true 4250000000 4000000000 250000000 (143096260421094582, 1) (117893371031972082, 0) (131643384169712082, 1) (by decide) (by decide) (joinRun d24 true 4000000000 3750000000 250000000 (143096260421094582, 1) (24499302948350832, 1) (117893371031972082, 0) (by decide) (by decide) (joinRun d24 true 3750000000 3500000000 250000000 (143096260421094582, 1) (2335401901247082, 0) (24499302948350832, 1) (by decide) (by decide) (joinRun d24 true 3500000000 3250000000 250000000 (143096260421094582, 1) (11050864000712082, 0) (2335401901247082, 0) (by decide) (by decide) (joinRun d24 true 3250000000 3000000000 250000000 (143096260421094582, 1) (95099399099310207, 0) (11050864000712082, 0) (by decide) (by decide) (joinRun d24 true 3000000000 2750000000 250000000 (143096260421094582, 1) (95399874033753957, 1) (95099399099310207, 0) (by decide) (by decide) (joinRun d24 true 2750000000 2500000000 250000000 (143096260421094582, 1) (40964668523814582, 1) (95399874033753957, 1) (by decide) (by decide) (joinRun d24 true 2500000000 2250000000 250000000 (143096260421094582, 1) (10729285034823957, 0) (40964668523814582, 1) (by decide) (by decide) (joinRun d24 true 2250000000 2000000000 250000000 (143096260421094582, 1) (143614734292944582, 1) (10729285034823957, 0) (by decide) (by decide) (joinRun d24 true 2000000000 1750000000 250000000 (143096260421094582, 1) (114203388894255207, 1) (143614734292944582, 1) (by decide) (by decide) (joinRun d24 true 1750000000 1500000000 250000000 (143096260421094582, 1) (51541059605891457, 1) (114203388894255207, 1) (by decide) (by decide) (joinRun d24 true 1500000000 1250000000 250000000 (143096260421094582, 1) (88464689809035207, 1) (51541059605891457, 1) (by decide) (by decide) (joinRun d24 true 1250000000 1000000000 250000000 (143096260421094582, 1) (129625251220125207, 0) (88464689809035207, 1) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (143096260421094582, 1) (87381867424957707, 0) (129625251220125207, 0) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (143096260421094582, 1) (76079168219343957, 0) (87381867424957707, 0) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (143096260421094582, 1) (39308896885668957, 0) (76079168219343957, 0) (by decide) (by decide) sj192_9_0 sj192_9_1) sj192_9_2) sj192_9_3) sj192_9_4) sj192_9_5) sj192_9_6) sj192_9_7) sj192_9_8) sj192_9_9) sj192_9_10) sj192_9_11) sj192_9_12) sj192_9_13) sj192_9_14) sj192_9_15) sj192_9_16) sj192_9_17) sj192_9_18)
  unfold fullWord
  rw [run_backward d24 (by decide) true 5880152255 5304568500 4728984745 0 143096260421094582 1 (114356098951764055, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_10_0 : run d24 false 250000000 (59418344526891473, 0) = (114641592144870848, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_10_1 : run d24 false 250000000 (114641592144870848, 1) = (6890447738395223, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_10_2 : run d24 false 250000000 (6890447738395223, 1) = (83979004588954598, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_10_3 : run d24 false 250000000 (83979004588954598, 1) = (77954459316274598, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_10_4 : run d24 false 250000000 (77954459316274598, 0) = (12279356296553348, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_10_5 : run d24 false 250000000 (12279356296553348, 1) = (49248126712885223, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_10_6 : run d24 false 250000000 (49248126712885223, 1) = (109102203585165848, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_10_7 : run d24 false 250000000 (109102203585165848, 0) = (8662442306488973, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_10_8 : run d24 false 250000000 (8662442306488973, 1) = (87777350610424598, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_10_9 : run d24 false 250000000 (87777350610424598, 0) = (53634875381378348, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_10_10 : run d24 false 250000000 (53634875381378348, 0) = (84986962834369598, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_10_11 : run d24 false 250000000 (84986962834369598, 0) = (37431422927123348, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_10_12 : run d24 false 250000000 (37431422927123348, 1) = (45207388043108348, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_10_13 : run d24 false 250000000 (45207388043108348, 1) = (119236705487745848, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_10_14 : run d24 false 250000000 (119236705487745848, 1) = (54758184750118973, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_10_15 : run d24 false 250000000 (54758184750118973, 1) = (80079476814002723, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_10_16 : run d24 false 250000000 (80079476814002723, 1) = (43480939971064598, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_10_17 : run d24 false 250000000 (43480939971064598, 0) = (94368791924382098, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_10_18 : run d24 false 228984745 (94368791924382098, 0) = (47424471338090911, 1) := by
  rw [← smallRun_eq d24 false 228984745 25]
  decide +kernel

private theorem tj192_10 : fullWord d24 5880152255 (47424471338090911, 1) (false, 34701806448704205) = (132630646562464907, 0) := by
  have ht : val false 5304568500 59418344526891473 % d24 = 59418344526891473 := by
    apply val_ret d24 5304568500 59418344526891473 false 139224871856070001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 4728984745 (59418344526891473, 0) = (47424471338090911, 1) := by
    exact (joinRun d24 false 4728984745 4500000000 228984745 (59418344526891473, 0) (94368791924382098, 0) (47424471338090911, 1) (by decide) (by decide) (joinRun d24 false 4500000000 4250000000 250000000 (59418344526891473, 0) (43480939971064598, 0) (94368791924382098, 0) (by decide) (by decide) (joinRun d24 false 4250000000 4000000000 250000000 (59418344526891473, 0) (80079476814002723, 1) (43480939971064598, 0) (by decide) (by decide) (joinRun d24 false 4000000000 3750000000 250000000 (59418344526891473, 0) (54758184750118973, 1) (80079476814002723, 1) (by decide) (by decide) (joinRun d24 false 3750000000 3500000000 250000000 (59418344526891473, 0) (119236705487745848, 1) (54758184750118973, 1) (by decide) (by decide) (joinRun d24 false 3500000000 3250000000 250000000 (59418344526891473, 0) (45207388043108348, 1) (119236705487745848, 1) (by decide) (by decide) (joinRun d24 false 3250000000 3000000000 250000000 (59418344526891473, 0) (37431422927123348, 1) (45207388043108348, 1) (by decide) (by decide) (joinRun d24 false 3000000000 2750000000 250000000 (59418344526891473, 0) (84986962834369598, 0) (37431422927123348, 1) (by decide) (by decide) (joinRun d24 false 2750000000 2500000000 250000000 (59418344526891473, 0) (53634875381378348, 0) (84986962834369598, 0) (by decide) (by decide) (joinRun d24 false 2500000000 2250000000 250000000 (59418344526891473, 0) (87777350610424598, 0) (53634875381378348, 0) (by decide) (by decide) (joinRun d24 false 2250000000 2000000000 250000000 (59418344526891473, 0) (8662442306488973, 1) (87777350610424598, 0) (by decide) (by decide) (joinRun d24 false 2000000000 1750000000 250000000 (59418344526891473, 0) (109102203585165848, 0) (8662442306488973, 1) (by decide) (by decide) (joinRun d24 false 1750000000 1500000000 250000000 (59418344526891473, 0) (49248126712885223, 1) (109102203585165848, 0) (by decide) (by decide) (joinRun d24 false 1500000000 1250000000 250000000 (59418344526891473, 0) (12279356296553348, 1) (49248126712885223, 1) (by decide) (by decide) (joinRun d24 false 1250000000 1000000000 250000000 (59418344526891473, 0) (77954459316274598, 0) (12279356296553348, 1) (by decide) (by decide) (joinRun d24 false 1000000000 750000000 250000000 (59418344526891473, 0) (83979004588954598, 1) (77954459316274598, 0) (by decide) (by decide) (joinRun d24 false 750000000 500000000 250000000 (59418344526891473, 0) (6890447738395223, 1) (83979004588954598, 1) (by decide) (by decide) (joinRun d24 false 500000000 250000000 250000000 (59418344526891473, 0) (114641592144870848, 1) (6890447738395223, 1) (by decide) (by decide) sj192_10_0 sj192_10_1) sj192_10_2) sj192_10_3) sj192_10_4) sj192_10_5) sj192_10_6) sj192_10_7) sj192_10_8) sj192_10_9) sj192_10_10) sj192_10_11) sj192_10_12) sj192_10_13) sj192_10_14) sj192_10_15) sj192_10_16) sj192_10_17) sj192_10_18)
  unfold fullWord
  rw [run_backward d24 (by decide) false 5880152255 5304568500 4728984745 0 59418344526891473 0 (47424471338090911, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_11_0 : run d24 true 250000000 (13126175676379193, 1) = (6415117302180443, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_11_1 : run d24 true 250000000 (6415117302180443, 1) = (60997641051326693, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_11_2 : run d24 true 250000000 (60997641051326693, 1) = (131674896654566693, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_11_3 : run d24 true 250000000 (131674896654566693, 0) = (25412393558263568, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_11_4 : run d24 true 192605745 (25412393558263568, 1) = (132630646562464907, 0) := by
  rw [← smallRun_eq d24 true 192605745 25]
  decide +kernel

private theorem tj192_11 : fullWord d24 5880152255 (132630646562464907, 0) (true, 1237940038872023560597810168) = (101477325229023900, 1) := by
  have ht : val true 1768189500 13126175676379193 % d24 = 13126175676379193 := by
    apply val_ret d24 1768189500 13126175676379193 true 89916063073711876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 1192605745 (13126175676379193, 1) = (132630646562464907, 0) := by
    exact (joinRun d24 true 1192605745 1000000000 192605745 (13126175676379193, 1) (25412393558263568, 1) (132630646562464907, 0) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (13126175676379193, 1) (131674896654566693, 0) (25412393558263568, 1) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (13126175676379193, 1) (60997641051326693, 1) (131674896654566693, 0) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (13126175676379193, 1) (6415117302180443, 1) (60997641051326693, 1) (by decide) (by decide) sj192_11_0 sj192_11_1) sj192_11_2) sj192_11_3) sj192_11_4)
  unfold fullWord
  rw [run_backward d24 (by decide) true 5880152255 1768189500 1192605745 0 13126175676379193 1 (132630646562464907, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_12_0 : run d24 false 60964465 (33955462886057700, 0) = (101477325229023900, 1) := by
  rw [← smallRun_eq d24 false 60964465 23]
  decide +kernel

private theorem tj192_12 : fullWord d24 5880152255 (101477325229023900, 1) (false, 4070384057007569520) = (28771559058231195, 1) := by
  have ht : val false 70727580 33955462886057700 % d24 = 33955462886057700 := by
    apply val_ret d24 70727580 33955462886057700 false 18911378427116176 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 60964465 (33955462886057700, 0) = (101477325229023900, 1) := by
    exact sj192_12_0
  unfold fullWord
  rw [run_backward d24 (by decide) false 5880152255 70727580 60964465 0 33955462886057700 0 (101477325229023900, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_13_0 : run d24 true 250000000 (85330098982161727, 0) = (140310596866217977, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_13_1 : run d24 true 250000000 (140310596866217977, 1) = (109746774429357352, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_13_2 : run d24 true 250000000 (109746774429357352, 1) = (1901964887856727, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_13_3 : run d24 true 250000000 (1901964887856727, 1) = (42582542848874227, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_13_4 : run d24 true 250000000 (42582542848874227, 0) = (90426582730424227, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_13_5 : run d24 true 250000000 (90426582730424227, 1) = (125316806754422977, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_13_6 : run d24 true 250000000 (125316806754422977, 0) = (19552189572944227, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_13_7 : run d24 true 250000000 (19552189572944227, 1) = (147784173407686102, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_13_8 : run d24 true 250000000 (147784173407686102, 0) = (143318934827727352, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_13_9 : run d24 true 250000000 (143318934827727352, 0) = (131970630628489852, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_13_10 : run d24 true 250000000 (131970630628489852, 1) = (146401066947325477, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_13_11 : run d24 true 250000000 (146401066947325477, 1) = (75650260514487352, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_13_12 : run d24 true 250000000 (75650260514487352, 1) = (52474849899124852, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_13_13 : run d24 true 250000000 (52474849899124852, 0) = (67680416236748602, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_13_14 : run d24 true 250000000 (67680416236748602, 0) = (58084484003704852, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_13_15 : run d24 true 250000000 (58084484003704852, 0) = (76023379790886727, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_13_16 : run d24 true 250000000 (76023379790886727, 0) = (90411055696401727, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_13_17 : run d24 true 250000000 (90411055696401727, 1) = (31341543207257977, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_13_18 : run d24 true 228984745 (31341543207257977, 1) = (28771559058231195, 1) := by
  rw [← smallRun_eq d24 true 228984745 25]
  decide +kernel

private theorem tj192_13 : fullWord d24 5880152255 (28771559058231195, 1) (true, 1237940006203668906324919228) = (143169325742435951, 0) := by
  have ht : val true 5304568500 85330098982161727 % d24 = 85330098982161727 := by
    apply val_ret d24 5304568500 85330098982161727 true 139224871856070001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 4728984745 (85330098982161727, 0) = (28771559058231195, 1) := by
    exact (joinRun d24 true 4728984745 4500000000 228984745 (85330098982161727, 0) (31341543207257977, 1) (28771559058231195, 1) (by decide) (by decide) (joinRun d24 true 4500000000 4250000000 250000000 (85330098982161727, 0) (90411055696401727, 1) (31341543207257977, 1) (by decide) (by decide) (joinRun d24 true 4250000000 4000000000 250000000 (85330098982161727, 0) (76023379790886727, 0) (90411055696401727, 1) (by decide) (by decide) (joinRun d24 true 4000000000 3750000000 250000000 (85330098982161727, 0) (58084484003704852, 0) (76023379790886727, 0) (by decide) (by decide) (joinRun d24 true 3750000000 3500000000 250000000 (85330098982161727, 0) (67680416236748602, 0) (58084484003704852, 0) (by decide) (by decide) (joinRun d24 true 3500000000 3250000000 250000000 (85330098982161727, 0) (52474849899124852, 0) (67680416236748602, 0) (by decide) (by decide) (joinRun d24 true 3250000000 3000000000 250000000 (85330098982161727, 0) (75650260514487352, 1) (52474849899124852, 0) (by decide) (by decide) (joinRun d24 true 3000000000 2750000000 250000000 (85330098982161727, 0) (146401066947325477, 1) (75650260514487352, 1) (by decide) (by decide) (joinRun d24 true 2750000000 2500000000 250000000 (85330098982161727, 0) (131970630628489852, 1) (146401066947325477, 1) (by decide) (by decide) (joinRun d24 true 2500000000 2250000000 250000000 (85330098982161727, 0) (143318934827727352, 0) (131970630628489852, 1) (by decide) (by decide) (joinRun d24 true 2250000000 2000000000 250000000 (85330098982161727, 0) (147784173407686102, 0) (143318934827727352, 0) (by decide) (by decide) (joinRun d24 true 2000000000 1750000000 250000000 (85330098982161727, 0) (19552189572944227, 1) (147784173407686102, 0) (by decide) (by decide) (joinRun d24 true 1750000000 1500000000 250000000 (85330098982161727, 0) (125316806754422977, 0) (19552189572944227, 1) (by decide) (by decide) (joinRun d24 true 1500000000 1250000000 250000000 (85330098982161727, 0) (90426582730424227, 1) (125316806754422977, 0) (by decide) (by decide) (joinRun d24 true 1250000000 1000000000 250000000 (85330098982161727, 0) (42582542848874227, 0) (90426582730424227, 1) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (85330098982161727, 0) (1901964887856727, 1) (42582542848874227, 0) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (85330098982161727, 0) (109746774429357352, 1) (1901964887856727, 1) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (85330098982161727, 0) (140310596866217977, 1) (109746774429357352, 1) (by decide) (by decide) sj192_13_0 sj192_13_1) sj192_13_2) sj192_13_3) sj192_13_4) sj192_13_5) sj192_13_6) sj192_13_7) sj192_13_8) sj192_13_9) sj192_13_10) sj192_13_11) sj192_13_12) sj192_13_13) sj192_13_14) sj192_13_15) sj192_13_16) sj192_13_17) sj192_13_18)
  unfold fullWord
  rw [run_backward d24 (by decide) true 5880152255 5304568500 4728984745 0 85330098982161727 0 (28771559058231195, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_14_0 : run d24 false 182211745 (115381864872954568, 0) = (143169325742435951, 0) := by
  rw [← smallRun_eq d24 false 182211745 25]
  decide +kernel

private theorem tj192_14 : fullWord d24 5880152255 (143169325742435951, 0) (false, 220984454979433717395) = (39010452524064502, 1) := by
  have ht : val false 757795500 115381864872954568 % d24 = 115381864872954568 := by
    apply val_ret d24 757795500 115381864872954568 false 12430792130006251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 182211745 (115381864872954568, 0) = (143169325742435951, 0) := by
    exact sj192_14_0
  unfold fullWord
  rw [run_backward d24 (by decide) false 5880152255 757795500 182211745 0 115381864872954568 0 (143169325742435951, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_15_0 : run d24 true 250000000 (31488688882097778, 1) = (113834356409029653, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_15_1 : run d24 true 250000000 (113834356409029653, 1) = (107034713604019653, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_15_2 : run d24 true 250000000 (107034713604019653, 1) = (36955867812435903, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_15_3 : run d24 true 250000000 (36955867812435903, 0) = (111386834588535903, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_15_4 : run d24 true 250000000 (111386834588535903, 1) = (146101109205377778, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_15_5 : run d24 true 250000000 (146101109205377778, 0) = (116434650856095903, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_15_6 : run d24 true 250000000 (116434650856095903, 0) = (56397033992805903, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_15_7 : run d24 true 250000000 (56397033992805903, 0) = (39708054539980278, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_15_8 : run d24 true 250000000 (39708054539980278, 1) = (106368901957890903, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_15_9 : run d24 true 250000000 (106368901957890903, 1) = (7129503485610903, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_15_10 : run d24 true 250000000 (7129503485610903, 0) = (112209637652063403, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_15_11 : run d24 true 250000000 (112209637652063403, 0) = (31034819966597778, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_15_12 : run d24 true 250000000 (31034819966597778, 1) = (33433165008499653, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_15_13 : run d24 true 250000000 (33433165008499653, 1) = (66992415695907153, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_15_14 : run d24 true 250000000 (66992415695907153, 0) = (32809030562880903, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_15_15 : run d24 true 250000000 (32809030562880903, 1) = (93187204618139028, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_15_16 : run d24 true 250000000 (93187204618139028, 1) = (79506148745224653, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_15_17 : run d24 true 250000000 (79506148745224653, 0) = (23170541490794028, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_15_18 : run d24 true 228984745 (23170541490794028, 1) = (39010452524064502, 1) := by
  rw [← smallRun_eq d24 true 228984745 25]
  decide +kernel

private theorem tj192_15 : fullWord d24 5880152255 (39010452524064502, 1) (true, 1237938834536120113161491728) = (24241739038512250, 0) := by
  have ht : val true 5304568500 31488688882097778 % d24 = 31488688882097778 := by
    apply val_ret d24 5304568500 31488688882097778 true 139224871856070001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 4728984745 (31488688882097778, 1) = (39010452524064502, 1) := by
    exact (joinRun d24 true 4728984745 4500000000 228984745 (31488688882097778, 1) (23170541490794028, 1) (39010452524064502, 1) (by decide) (by decide) (joinRun d24 true 4500000000 4250000000 250000000 (31488688882097778, 1) (79506148745224653, 0) (23170541490794028, 1) (by decide) (by decide) (joinRun d24 true 4250000000 4000000000 250000000 (31488688882097778, 1) (93187204618139028, 1) (79506148745224653, 0) (by decide) (by decide) (joinRun d24 true 4000000000 3750000000 250000000 (31488688882097778, 1) (32809030562880903, 1) (93187204618139028, 1) (by decide) (by decide) (joinRun d24 true 3750000000 3500000000 250000000 (31488688882097778, 1) (66992415695907153, 0) (32809030562880903, 1) (by decide) (by decide) (joinRun d24 true 3500000000 3250000000 250000000 (31488688882097778, 1) (33433165008499653, 1) (66992415695907153, 0) (by decide) (by decide) (joinRun d24 true 3250000000 3000000000 250000000 (31488688882097778, 1) (31034819966597778, 1) (33433165008499653, 1) (by decide) (by decide) (joinRun d24 true 3000000000 2750000000 250000000 (31488688882097778, 1) (112209637652063403, 0) (31034819966597778, 1) (by decide) (by decide) (joinRun d24 true 2750000000 2500000000 250000000 (31488688882097778, 1) (7129503485610903, 0) (112209637652063403, 0) (by decide) (by decide) (joinRun d24 true 2500000000 2250000000 250000000 (31488688882097778, 1) (106368901957890903, 1) (7129503485610903, 0) (by decide) (by decide) (joinRun d24 true 2250000000 2000000000 250000000 (31488688882097778, 1) (39708054539980278, 1) (106368901957890903, 1) (by decide) (by decide) (joinRun d24 true 2000000000 1750000000 250000000 (31488688882097778, 1) (56397033992805903, 0) (39708054539980278, 1) (by decide) (by decide) (joinRun d24 true 1750000000 1500000000 250000000 (31488688882097778, 1) (116434650856095903, 0) (56397033992805903, 0) (by decide) (by decide) (joinRun d24 true 1500000000 1250000000 250000000 (31488688882097778, 1) (146101109205377778, 0) (116434650856095903, 0) (by decide) (by decide) (joinRun d24 true 1250000000 1000000000 250000000 (31488688882097778, 1) (111386834588535903, 1) (146101109205377778, 0) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (31488688882097778, 1) (36955867812435903, 0) (111386834588535903, 1) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (31488688882097778, 1) (107034713604019653, 1) (36955867812435903, 0) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (31488688882097778, 1) (113834356409029653, 1) (107034713604019653, 1) (by decide) (by decide) sj192_15_0 sj192_15_1) sj192_15_2) sj192_15_3) sj192_15_4) sj192_15_5) sj192_15_6) sj192_15_7) sj192_15_8) sj192_15_9) sj192_15_10) sj192_15_11) sj192_15_12) sj192_15_13) sj192_15_14) sj192_15_15) sj192_15_16) sj192_15_17) sj192_15_18)
  unfold fullWord
  rw [run_backward d24 (by decide) true 5880152255 5304568500 4728984745 0 31488688882097778 1 (39010452524064502, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_16_0 : run d24 false 60964465 (35741315413016750, 0) = (24241739038512250, 0) := by
  rw [← smallRun_eq d24 false 60964465 23]
  decide +kernel

private theorem tj192_16 : fullWord d24 5880152255 (24241739038512250, 0) (false, 5304713715525445812975) = (116668702090379975, 0) := by
  have ht : val false 212182740 35741315413016750 % d24 = 35741315413016750 := by
    apply val_ret d24 212182740 35741315413016750 false 74137244263357276 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 60964465 (35741315413016750, 0) = (24241739038512250, 0) := by
    exact sj192_16_0
  unfold fullWord
  rw [run_backward d24 (by decide) false 5880152255 212182740 60964465 0 35741315413016750 0 (24241739038512250, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_17_0 : run d24 true 250000000 (8432755455533267, 1) = (143625496696487642, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_17_1 : run d24 true 250000000 (143625496696487642, 0) = (92574035739968267, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_17_2 : run d24 true 250000000 (92574035739968267, 0) = (118189918569882017, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_17_3 : run d24 true 250000000 (118189918569882017, 1) = (138513466555144517, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_17_4 : run d24 true 192605745 (138513466555144517, 0) = (116668702090379975, 0) := by
  rw [← smallRun_eq d24 true 192605745 25]
  decide +kernel

private theorem tj192_17 : fullWord d24 5880152255 (116668702090379975, 0) (true, 1237921450509025222949347648) = (123671646162074331, 1) := by
  have ht : val true 3536379000 8432755455533267 % d24 = 8432755455533267 := by
    apply val_ret d24 3536379000 8432755455533267 true 49308808782358126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 1192605745 (8432755455533267, 1) = (116668702090379975, 0) := by
    exact (joinRun d24 true 1192605745 1000000000 192605745 (8432755455533267, 1) (138513466555144517, 0) (116668702090379975, 0) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (8432755455533267, 1) (118189918569882017, 1) (138513466555144517, 0) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (8432755455533267, 1) (92574035739968267, 0) (118189918569882017, 1) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (8432755455533267, 1) (143625496696487642, 0) (92574035739968267, 0) (by decide) (by decide) sj192_17_0 sj192_17_1) sj192_17_2) sj192_17_3) sj192_17_4)
  unfold fullWord
  rw [run_backward d24 (by decide) true 5880152255 3536379000 1192605745 0 8432755455533267 1 (116668702090379975, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_18_0 : run d24 false 250000000 (123671646162074331, 1) = (11645628111726831, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_18_1 : run d24 false 250000000 (11645628111726831, 0) = (25406065357364331, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_18_2 : run d24 false 250000000 (25406065357364331, 1) = (6339161400081831, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_18_3 : run d24 false 250000000 (6339161400081831, 0) = (22612767414846831, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj192_18_4 : run d24 false 164980255 (22612767414846831, 0) = (1152280230064533, 1) := by
  rw [← smallRun_eq d24 false 164980255 25]
  decide +kernel

private theorem tj192_18 : fullWord d24 5880152255 (123671646162074331, 1) (false, 50779532534302850198975) = (5139811164038867, 0) := by
  have ht : val false 1178793000 123671646162074331 % d24 = 123671646162074331 := by
    apply val_ret d24 1178793000 123671646162074331 false 115053887158835626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 1164980255 (123671646162074331, 1) = (1152280230064533, 1) := by
    exact (joinRun d24 false 1164980255 1000000000 164980255 (123671646162074331, 1) (22612767414846831, 0) (1152280230064533, 1) (by decide) (by decide) (joinRun d24 false 1000000000 750000000 250000000 (123671646162074331, 1) (6339161400081831, 0) (22612767414846831, 0) (by decide) (by decide) (joinRun d24 false 750000000 500000000 250000000 (123671646162074331, 1) (25406065357364331, 1) (6339161400081831, 0) (by decide) (by decide) (joinRun d24 false 500000000 250000000 250000000 (123671646162074331, 1) (11645628111726831, 0) (25406065357364331, 1) (by decide) (by decide) sj192_18_0 sj192_18_1) sj192_18_2) sj192_18_3) sj192_18_4)
  unfold fullWord
  rw [run_forward d24 (by decide) false 5880152255 1178793000 1164980255 0 123671646162074331 1 (1152280230064533, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_19_0 : run d24 true 250000000 (5139811164038867, 0) = (105338780281126367, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj192_19_1 : run d24 true 129118255 (105338780281126367, 1) = (42982396252645598, 1) := by
  rw [← smallRun_eq d24 true 129118255 24]
  decide +kernel

private theorem tj192_19 : fullWord d24 5880152255 (5139811164038867, 0) (true, 1237835033974624357446139648) = (75122828878035600, 1) := by
  have ht : val true 392931000 5139811164038867 % d24 = 5139811164038867 := by
    apply val_ret d24 392931000 5139811164038867 true 38351295719611876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 379118255 (5139811164038867, 0) = (42982396252645598, 1) := by
    exact (joinRun d24 true 379118255 250000000 129118255 (5139811164038867, 0) (105338780281126367, 1) (42982396252645598, 1) (by decide) (by decide) sj192_19_0 sj192_19_1)
  unfold fullWord
  rw [run_forward d24 (by decide) true 5880152255 392931000 379118255 0 5139811164038867 0 (42982396252645598, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_20_0 : run d24 false 1904495 (75122828878035600, 1) = (74029137030533925, 0) := by
  rw [← smallRun_eq d24 false 1904495 18]
  decide +kernel

private theorem tj192_20 : fullWord d24 5880152255 (75122828878035600, 1) (false, 157375898285941510732799) = (15818666478709499, 0) := by
  have ht : val false 5239080 75122828878035600 % d24 = 75122828878035600 := by
    apply val_ret d24 5239080 75122828878035600 false 95184263471722426 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 1904495 (75122828878035600, 1) = (74029137030533925, 0) := by
    exact sj192_20_0
  unfold fullWord
  rw [run_forward d24 (by decide) false 5880152255 5239080 1904495 0 75122828878035600 1 (74029137030533925, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_21_0 : run d24 true 91345 (76782065642659124, 1) = (15818666478709499, 0) := by
  rw [← smallRun_eq d24 true 91345 14]
  decide +kernel

private theorem tj192_21 : fullWord d24 5880152255 (15818666478709499, 0) (true, 1237780499435104208038580224) = (132142815389536875, 0) := by
  have ht : val true 249480 76782065642659124 % d24 = 76782065642659124 := by
    apply val_ret d24 249480 76782065642659124 true 131326663700907676 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 91345 (76782065642659124, 1) = (15818666478709499, 0) := by
    exact sj192_21_0
  unfold fullWord
  rw [run_backward d24 (by decide) true 5880152255 249480 91345 0 76782065642659124 1 (15818666478709499, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_22_0 : run d24 false 3695 (132142815389536875, 0) = (106768869488820000, 1) := by
  rw [← smallRun_eq d24 false 3695 9]
  decide +kernel

private theorem tj192_22 : fullWord d24 5880152255 (132142815389536875, 0) (false, 96538966652493066239999) = (49308808782358124, 1) := by
  have ht : val false 3960 132142815389536875 % d24 = 132142815389536875 := by
    apply val_ret d24 3960 132142815389536875 false 145836685873979101 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 3695 (132142815389536875, 0) = (106768869488820000, 1) := by
    exact sj192_22_0
  unfold fullWord
  rw [run_forward d24 (by decide) false 5880152255 3960 3695 0 132142815389536875 0 (106768869488820000, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_23_0 : run d24 true 1 (98617617564716249, 0) = (49308808782358124, 1) := by
  rw [← smallRun_eq d24 true 1 0]
  decide +kernel

private theorem tj192_23 : fullWord d24 5880152255 (49308808782358124, 1) (true, 1237914187268641389922484224) = (0, 0) := by
  have ht : val true 2 98617617564716249 % d24 = 98617617564716249 := by
    apply val_ret d24 2 98617617564716249 true 4 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 1 (98617617564716249, 0) = (49308808782358124, 1) := by
    exact sj192_23_0
  unfold fullWord
  rw [run_backward d24 (by decide) true 5880152255 2 1 0 98617617564716249 0 (49308808782358124, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj192_24_0 : run d24 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d24 false 1 0]
  decide +kernel

private theorem tj192_24 : fullWord d24 5880152255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d24 = 0 := by
    apply val_ret d24 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 1 (0, 0) = (0, 0) := by
    exact sj192_24_0
  unfold fullWord
  rw [run_forward d24 (by decide) false 5880152255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c192 : wt ((2^5880152345).descFactorial 24/d24)%2=0 := by
  have hf := falling24 (2^(5880152345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 5880152345-90+90=5880152345 by decide] at hf
  rw [← fullEval d24 24 5880152345 word24 (by decide) (by decide) (by dsimp only [word24]; decide) hf]
  rw [show 5880152345-90=5880152255 by decide]
  simp only [word24, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj192_0, tj192_1, tj192_2, tj192_3, tj192_4, tj192_5, tj192_6, tj192_7, tj192_8, tj192_9, tj192_10, tj192_11, tj192_12, tj192_13, tj192_14, tj192_15, tj192_16, tj192_17, tj192_18, tj192_19, tj192_20, tj192_21, tj192_22, tj192_23, tj192_24]

private theorem sj423_0_0 : run d24 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d24 false 1 0]
  decide +kernel

private theorem tj423_0 : fullWord d24 12952910255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d24 = 0 := by
    apply val_ret d24 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 1 (0, 0) = (0, 0) := by
    exact sj423_0_0
  unfold fullWord
  rw [run_forward d24 (by decide) false 12952910255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_1_0 : run d24 true 250000000 (122486513690929342, 0) = (78867779900642467, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_1 : run d24 true 250000000 (78867779900642467, 1) = (83452142109084967, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_2 : run d24 true 250000000 (83452142109084967, 1) = (9205201358616217, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_3 : run d24 true 250000000 (9205201358616217, 0) = (82491826608799342, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_4 : run d24 true 250000000 (82491826608799342, 1) = (137661738822857467, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_5 : run d24 true 250000000 (137661738822857467, 1) = (80329057509463717, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_6 : run d24 true 250000000 (80329057509463717, 0) = (23178000123135592, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_7 : run d24 true 250000000 (23178000123135592, 1) = (101042171737506217, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_8 : run d24 true 250000000 (101042171737506217, 1) = (77412056079621217, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_9 : run d24 true 250000000 (77412056079621217, 1) = (84466733778034342, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_10 : run d24 true 250000000 (84466733778034342, 1) = (122919854567008717, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_11 : run d24 true 250000000 (122919854567008717, 0) = (39929661748989967, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_12 : run d24 true 250000000 (39929661748989967, 1) = (11460029194721842, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_13 : run d24 true 250000000 (11460029194721842, 0) = (35593017023438092, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_14 : run d24 true 250000000 (35593017023438092, 0) = (119439909885058717, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_15 : run d24 true 250000000 (119439909885058717, 0) = (40354560970206217, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_16 : run d24 true 250000000 (40354560970206217, 1) = (110889056958178717, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_17 : run d24 true 250000000 (110889056958178717, 0) = (85366970692266217, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_18 : run d24 true 250000000 (85366970692266217, 0) = (93139689767231842, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_19 : run d24 true 250000000 (93139689767231842, 0) = (107951640329156842, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_20 : run d24 true 250000000 (107951640329156842, 1) = (88667093923671217, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_21 : run d24 true 250000000 (88667093923671217, 0) = (52124537297064967, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_22 : run d24 true 250000000 (52124537297064967, 0) = (73465121989133092, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_23 : run d24 true 250000000 (73465121989133092, 0) = (135115749851094967, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_24 : run d24 true 250000000 (135115749851094967, 0) = (110628553128576217, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_25 : run d24 true 250000000 (110628553128576217, 0) = (101316415922721217, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_26 : run d24 true 250000000 (101316415922721217, 0) = (2712553684603717, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_27 : run d24 true 250000000 (2712553684603717, 0) = (19132197811959967, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_28 : run d24 true 250000000 (19132197811959967, 1) = (126445810703211217, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_29 : run d24 true 250000000 (126445810703211217, 1) = (24641961546840592, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_30 : run d24 true 250000000 (24641961546840592, 1) = (9393977037803092, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_31 : run d24 true 250000000 (9393977037803092, 1) = (11165593562372467, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_32 : run d24 true 250000000 (11165593562372467, 1) = (48033711105518092, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_1_33 : run d24 true 15363745 (48033711105518092, 1) = (0, 0) := by
  rw [← smallRun_eq d24 true 15363745 21]
  decide +kernel

private theorem tj423_1 : fullWord d24 12952910255 (0, 0) (true, 1237940039285380274899123948) = (83199769533930806, 1) := by
  have ht : val true 10609137000 122486513690929342 % d24 = 122486513690929342 := by
    apply val_ret d24 10609137000 122486513690929342 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 8265363745 (122486513690929342, 0) = (0, 0) := by
    exact (joinRun d24 true 8265363745 8250000000 15363745 (122486513690929342, 0) (48033711105518092, 1) (0, 0) (by decide) (by decide) (joinRun d24 true 8250000000 8000000000 250000000 (122486513690929342, 0) (11165593562372467, 1) (48033711105518092, 1) (by decide) (by decide) (joinRun d24 true 8000000000 7750000000 250000000 (122486513690929342, 0) (9393977037803092, 1) (11165593562372467, 1) (by decide) (by decide) (joinRun d24 true 7750000000 7500000000 250000000 (122486513690929342, 0) (24641961546840592, 1) (9393977037803092, 1) (by decide) (by decide) (joinRun d24 true 7500000000 7250000000 250000000 (122486513690929342, 0) (126445810703211217, 1) (24641961546840592, 1) (by decide) (by decide) (joinRun d24 true 7250000000 7000000000 250000000 (122486513690929342, 0) (19132197811959967, 1) (126445810703211217, 1) (by decide) (by decide) (joinRun d24 true 7000000000 6750000000 250000000 (122486513690929342, 0) (2712553684603717, 0) (19132197811959967, 1) (by decide) (by decide) (joinRun d24 true 6750000000 6500000000 250000000 (122486513690929342, 0) (101316415922721217, 0) (2712553684603717, 0) (by decide) (by decide) (joinRun d24 true 6500000000 6250000000 250000000 (122486513690929342, 0) (110628553128576217, 0) (101316415922721217, 0) (by decide) (by decide) (joinRun d24 true 6250000000 6000000000 250000000 (122486513690929342, 0) (135115749851094967, 0) (110628553128576217, 0) (by decide) (by decide) (joinRun d24 true 6000000000 5750000000 250000000 (122486513690929342, 0) (73465121989133092, 0) (135115749851094967, 0) (by decide) (by decide) (joinRun d24 true 5750000000 5500000000 250000000 (122486513690929342, 0) (52124537297064967, 0) (73465121989133092, 0) (by decide) (by decide) (joinRun d24 true 5500000000 5250000000 250000000 (122486513690929342, 0) (88667093923671217, 0) (52124537297064967, 0) (by decide) (by decide) (joinRun d24 true 5250000000 5000000000 250000000 (122486513690929342, 0) (107951640329156842, 1) (88667093923671217, 0) (by decide) (by decide) (joinRun d24 true 5000000000 4750000000 250000000 (122486513690929342, 0) (93139689767231842, 0) (107951640329156842, 1) (by decide) (by decide) (joinRun d24 true 4750000000 4500000000 250000000 (122486513690929342, 0) (85366970692266217, 0) (93139689767231842, 0) (by decide) (by decide) (joinRun d24 true 4500000000 4250000000 250000000 (122486513690929342, 0) (110889056958178717, 0) (85366970692266217, 0) (by decide) (by decide) (joinRun d24 true 4250000000 4000000000 250000000 (122486513690929342, 0) (40354560970206217, 1) (110889056958178717, 0) (by decide) (by decide) (joinRun d24 true 4000000000 3750000000 250000000 (122486513690929342, 0) (119439909885058717, 0) (40354560970206217, 1) (by decide) (by decide) (joinRun d24 true 3750000000 3500000000 250000000 (122486513690929342, 0) (35593017023438092, 0) (119439909885058717, 0) (by decide) (by decide) (joinRun d24 true 3500000000 3250000000 250000000 (122486513690929342, 0) (11460029194721842, 0) (35593017023438092, 0) (by decide) (by decide) (joinRun d24 true 3250000000 3000000000 250000000 (122486513690929342, 0) (39929661748989967, 1) (11460029194721842, 0) (by decide) (by decide) (joinRun d24 true 3000000000 2750000000 250000000 (122486513690929342, 0) (122919854567008717, 0) (39929661748989967, 1) (by decide) (by decide) (joinRun d24 true 2750000000 2500000000 250000000 (122486513690929342, 0) (84466733778034342, 1) (122919854567008717, 0) (by decide) (by decide) (joinRun d24 true 2500000000 2250000000 250000000 (122486513690929342, 0) (77412056079621217, 1) (84466733778034342, 1) (by decide) (by decide) (joinRun d24 true 2250000000 2000000000 250000000 (122486513690929342, 0) (101042171737506217, 1) (77412056079621217, 1) (by decide) (by decide) (joinRun d24 true 2000000000 1750000000 250000000 (122486513690929342, 0) (23178000123135592, 1) (101042171737506217, 1) (by decide) (by decide) (joinRun d24 true 1750000000 1500000000 250000000 (122486513690929342, 0) (80329057509463717, 0) (23178000123135592, 1) (by decide) (by decide) (joinRun d24 true 1500000000 1250000000 250000000 (122486513690929342, 0) (137661738822857467, 1) (80329057509463717, 0) (by decide) (by decide) (joinRun d24 true 1250000000 1000000000 250000000 (122486513690929342, 0) (82491826608799342, 1) (137661738822857467, 1) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (122486513690929342, 0) (9205201358616217, 0) (82491826608799342, 1) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (122486513690929342, 0) (83452142109084967, 1) (9205201358616217, 0) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (122486513690929342, 0) (78867779900642467, 1) (83452142109084967, 1) (by decide) (by decide) sj423_1_0 sj423_1_1) sj423_1_2) sj423_1_3) sj423_1_4) sj423_1_5) sj423_1_6) sj423_1_7) sj423_1_8) sj423_1_9) sj423_1_10) sj423_1_11) sj423_1_12) sj423_1_13) sj423_1_14) sj423_1_15) sj423_1_16) sj423_1_17) sj423_1_18) sj423_1_19) sj423_1_20) sj423_1_21) sj423_1_22) sj423_1_23) sj423_1_24) sj423_1_25) sj423_1_26) sj423_1_27) sj423_1_28) sj423_1_29) sj423_1_30) sj423_1_31) sj423_1_32) sj423_1_33)
  unfold fullWord
  rw [run_backward d24 (by decide) true 12952910255 10609137000 8265363745 0 122486513690929342 0 (0, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_2_0 : run d24 false 250000000 (23913736262279833, 0) = (90621980963626708, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_1 : run d24 false 250000000 (90621980963626708, 1) = (133504278422981083, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_2 : run d24 false 250000000 (133504278422981083, 0) = (83801632359684208, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_3 : run d24 false 250000000 (83801632359684208, 0) = (84271438215076708, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_4 : run d24 false 250000000 (84271438215076708, 1) = (4016430974021083, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_5 : run d24 false 250000000 (4016430974021083, 1) = (33422198437366708, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_6 : run d24 false 250000000 (33422198437366708, 1) = (124019517627993583, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_7 : run d24 false 250000000 (124019517627993583, 0) = (2953228968530458, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_8 : run d24 false 250000000 (2953228968530458, 1) = (6990342780284833, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_9 : run d24 false 250000000 (6990342780284833, 0) = (74054907412473583, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_10 : run d24 false 250000000 (74054907412473583, 1) = (7391602525647958, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_11 : run d24 false 250000000 (7391602525647958, 1) = (52026233594574208, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_12 : run d24 false 250000000 (52026233594574208, 1) = (45411232497618583, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_13 : run d24 false 250000000 (45411232497618583, 0) = (96006662598562333, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_14 : run d24 false 250000000 (96006662598562333, 1) = (131386325456249833, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_15 : run d24 false 250000000 (131386325456249833, 0) = (129564085343555458, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_16 : run d24 false 250000000 (129564085343555458, 1) = (14573240557966708, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_17 : run d24 false 250000000 (14573240557966708, 1) = (139173066492699208, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_18 : run d24 false 250000000 (139173066492699208, 0) = (111379287858326083, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_19 : run d24 false 250000000 (111379287858326083, 0) = (43214181787492333, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_20 : run d24 false 250000000 (43214181787492333, 1) = (50015342362224208, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_21 : run d24 false 250000000 (50015342362224208, 1) = (80451852456963583, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_22 : run d24 false 250000000 (80451852456963583, 0) = (97671142133405458, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_23 : run d24 false 250000000 (97671142133405458, 1) = (126910182837802333, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_24 : run d24 false 250000000 (126910182837802333, 1) = (42502921543319833, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_25 : run d24 false 250000000 (42502921543319833, 1) = (11617264274081083, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_26 : run d24 false 250000000 (11617264274081083, 0) = (133184499711001708, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_27 : run d24 false 250000000 (133184499711001708, 1) = (31086222188634208, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_28 : run d24 false 250000000 (31086222188634208, 1) = (120915786129729208, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_29 : run d24 false 250000000 (120915786129729208, 1) = (112070738685144208, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_30 : run d24 false 250000000 (112070738685144208, 1) = (95063403031209208, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_31 : run d24 false 250000000 (95063403031209208, 0) = (120490654651707958, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_32 : run d24 false 250000000 (120490654651707958, 1) = (9274464324989833, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_2_33 : run d24 false 15363745 (9274464324989833, 0) = (83199769533930806, 1) := by
  rw [← smallRun_eq d24 false 15363745 21]
  decide +kernel

private theorem tj423_2 : fullWord d24 12952910255 (83199769533930806, 1) (false, 35925) = (88000472690683642, 1) := by
  have ht : val false 10609137000 23913736262279833 % d24 = 23913736262279833 := by
    apply val_ret d24 10609137000 23913736262279833 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 8265363745 (23913736262279833, 0) = (83199769533930806, 1) := by
    exact (joinRun d24 false 8265363745 8250000000 15363745 (23913736262279833, 0) (9274464324989833, 0) (83199769533930806, 1) (by decide) (by decide) (joinRun d24 false 8250000000 8000000000 250000000 (23913736262279833, 0) (120490654651707958, 1) (9274464324989833, 0) (by decide) (by decide) (joinRun d24 false 8000000000 7750000000 250000000 (23913736262279833, 0) (95063403031209208, 0) (120490654651707958, 1) (by decide) (by decide) (joinRun d24 false 7750000000 7500000000 250000000 (23913736262279833, 0) (112070738685144208, 1) (95063403031209208, 0) (by decide) (by decide) (joinRun d24 false 7500000000 7250000000 250000000 (23913736262279833, 0) (120915786129729208, 1) (112070738685144208, 1) (by decide) (by decide) (joinRun d24 false 7250000000 7000000000 250000000 (23913736262279833, 0) (31086222188634208, 1) (120915786129729208, 1) (by decide) (by decide) (joinRun d24 false 7000000000 6750000000 250000000 (23913736262279833, 0) (133184499711001708, 1) (31086222188634208, 1) (by decide) (by decide) (joinRun d24 false 6750000000 6500000000 250000000 (23913736262279833, 0) (11617264274081083, 0) (133184499711001708, 1) (by decide) (by decide) (joinRun d24 false 6500000000 6250000000 250000000 (23913736262279833, 0) (42502921543319833, 1) (11617264274081083, 0) (by decide) (by decide) (joinRun d24 false 6250000000 6000000000 250000000 (23913736262279833, 0) (126910182837802333, 1) (42502921543319833, 1) (by decide) (by decide) (joinRun d24 false 6000000000 5750000000 250000000 (23913736262279833, 0) (97671142133405458, 1) (126910182837802333, 1) (by decide) (by decide) (joinRun d24 false 5750000000 5500000000 250000000 (23913736262279833, 0) (80451852456963583, 0) (97671142133405458, 1) (by decide) (by decide) (joinRun d24 false 5500000000 5250000000 250000000 (23913736262279833, 0) (50015342362224208, 1) (80451852456963583, 0) (by decide) (by decide) (joinRun d24 false 5250000000 5000000000 250000000 (23913736262279833, 0) (43214181787492333, 1) (50015342362224208, 1) (by decide) (by decide) (joinRun d24 false 5000000000 4750000000 250000000 (23913736262279833, 0) (111379287858326083, 0) (43214181787492333, 1) (by decide) (by decide) (joinRun d24 false 4750000000 4500000000 250000000 (23913736262279833, 0) (139173066492699208, 0) (111379287858326083, 0) (by decide) (by decide) (joinRun d24 false 4500000000 4250000000 250000000 (23913736262279833, 0) (14573240557966708, 1) (139173066492699208, 0) (by decide) (by decide) (joinRun d24 false 4250000000 4000000000 250000000 (23913736262279833, 0) (129564085343555458, 1) (14573240557966708, 1) (by decide) (by decide) (joinRun d24 false 4000000000 3750000000 250000000 (23913736262279833, 0) (131386325456249833, 0) (129564085343555458, 1) (by decide) (by decide) (joinRun d24 false 3750000000 3500000000 250000000 (23913736262279833, 0) (96006662598562333, 1) (131386325456249833, 0) (by decide) (by decide) (joinRun d24 false 3500000000 3250000000 250000000 (23913736262279833, 0) (45411232497618583, 0) (96006662598562333, 1) (by decide) (by decide) (joinRun d24 false 3250000000 3000000000 250000000 (23913736262279833, 0) (52026233594574208, 1) (45411232497618583, 0) (by decide) (by decide) (joinRun d24 false 3000000000 2750000000 250000000 (23913736262279833, 0) (7391602525647958, 1) (52026233594574208, 1) (by decide) (by decide) (joinRun d24 false 2750000000 2500000000 250000000 (23913736262279833, 0) (74054907412473583, 1) (7391602525647958, 1) (by decide) (by decide) (joinRun d24 false 2500000000 2250000000 250000000 (23913736262279833, 0) (6990342780284833, 0) (74054907412473583, 1) (by decide) (by decide) (joinRun d24 false 2250000000 2000000000 250000000 (23913736262279833, 0) (2953228968530458, 1) (6990342780284833, 0) (by decide) (by decide) (joinRun d24 false 2000000000 1750000000 250000000 (23913736262279833, 0) (124019517627993583, 0) (2953228968530458, 1) (by decide) (by decide) (joinRun d24 false 1750000000 1500000000 250000000 (23913736262279833, 0) (33422198437366708, 1) (124019517627993583, 0) (by decide) (by decide) (joinRun d24 false 1500000000 1250000000 250000000 (23913736262279833, 0) (4016430974021083, 1) (33422198437366708, 1) (by decide) (by decide) (joinRun d24 false 1250000000 1000000000 250000000 (23913736262279833, 0) (84271438215076708, 1) (4016430974021083, 1) (by decide) (by decide) (joinRun d24 false 1000000000 750000000 250000000 (23913736262279833, 0) (83801632359684208, 0) (84271438215076708, 1) (by decide) (by decide) (joinRun d24 false 750000000 500000000 250000000 (23913736262279833, 0) (133504278422981083, 0) (83801632359684208, 0) (by decide) (by decide) (joinRun d24 false 500000000 250000000 250000000 (23913736262279833, 0) (90621980963626708, 1) (133504278422981083, 0) (by decide) (by decide) sj423_2_0 sj423_2_1) sj423_2_2) sj423_2_3) sj423_2_4) sj423_2_5) sj423_2_6) sj423_2_7) sj423_2_8) sj423_2_9) sj423_2_10) sj423_2_11) sj423_2_12) sj423_2_13) sj423_2_14) sj423_2_15) sj423_2_16) sj423_2_17) sj423_2_18) sj423_2_19) sj423_2_20) sj423_2_21) sj423_2_22) sj423_2_23) sj423_2_24) sj423_2_25) sj423_2_26) sj423_2_27) sj423_2_28) sj423_2_29) sj423_2_30) sj423_2_31) sj423_2_32) sj423_2_33)
  unfold fullWord
  rw [run_backward d24 (by decide) false 12952910255 10609137000 8265363745 0 23913736262279833 0 (83199769533930806, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_3_0 : run d24 true 250000000 (76386689950540923, 0) = (118582013824149048, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_1 : run d24 true 250000000 (118582013824149048, 0) = (45559166095927173, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_2 : run d24 true 250000000 (45559166095927173, 0) = (60915853889860923, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_3 : run d24 true 250000000 (60915853889860923, 0) = (58427720909808423, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_4 : run d24 true 250000000 (58427720909808423, 0) = (62866791260131548, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_5 : run d24 true 250000000 (62866791260131548, 1) = (1432811334674673, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_6 : run d24 true 250000000 (1432811334674673, 0) = (140080042236009048, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_7 : run d24 true 250000000 (140080042236009048, 1) = (91924492816139673, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_8 : run d24 true 250000000 (91924492816139673, 1) = (49102765376384673, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_9 : run d24 true 250000000 (49102765376384673, 1) = (13291392070957173, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_10 : run d24 true 250000000 (13291392070957173, 0) = (39810721202485923, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_11 : run d24 true 250000000 (39810721202485923, 1) = (102980358261125298, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_12 : run d24 true 250000000 (102980358261125298, 1) = (134658247229881548, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_13 : run d24 true 250000000 (134658247229881548, 1) = (73199196282445923, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_14 : run d24 true 250000000 (73199196282445923, 1) = (78782171434561548, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_15 : run d24 true 250000000 (78782171434561548, 0) = (43618196535789048, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_16 : run d24 true 250000000 (43618196535789048, 0) = (102139684965802173, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_17 : run d24 true 250000000 (102139684965802173, 0) = (41918957931820923, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_18 : run d24 true 250000000 (41918957931820923, 1) = (69527670952865298, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_19 : run d24 true 250000000 (69527670952865298, 0) = (50861527702344048, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_20 : run d24 true 250000000 (50861527702344048, 0) = (140133265162235298, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_21 : run d24 true 250000000 (140133265162235298, 0) = (133017834444620298, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_22 : run d24 true 250000000 (133017834444620298, 0) = (6715578053292798, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_23 : run d24 true 250000000 (6715578053292798, 0) = (100481884447664673, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_24 : run d24 true 250000000 (100481884447664673, 0) = (144414272327450298, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_25 : run d24 true 250000000 (144414272327450298, 0) = (6239416761436548, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_26 : run d24 true 250000000 (6239416761436548, 1) = (121294966410462798, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_27 : run d24 true 250000000 (121294966410462798, 1) = (141508285374205923, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_28 : run d24 true 250000000 (141508285374205923, 0) = (35834360567364048, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_29 : run d24 true 250000000 (35834360567364048, 0) = (142360517073494673, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_30 : run d24 true 250000000 (142360517073494673, 1) = (62081927559652173, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_31 : run d24 true 250000000 (62081927559652173, 1) = (135686315501345298, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_32 : run d24 true 250000000 (135686315501345298, 1) = (94402146642273423, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_3_33 : run d24 true 15363745 (94402146642273423, 1) = (88000472690683642, 1) := by
  rw [← smallRun_eq d24 true 15363745 21]
  decide +kernel

private theorem tj423_3 : fullWord d24 12952910255 (88000472690683642, 1) (true, 1237940039285380274896191448) = (14153029114518325, 1) := by
  have ht : val true 10609137000 76386689950540923 % d24 = 76386689950540923 := by
    apply val_ret d24 10609137000 76386689950540923 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 8265363745 (76386689950540923, 0) = (88000472690683642, 1) := by
    exact (joinRun d24 true 8265363745 8250000000 15363745 (76386689950540923, 0) (94402146642273423, 1) (88000472690683642, 1) (by decide) (by decide) (joinRun d24 true 8250000000 8000000000 250000000 (76386689950540923, 0) (135686315501345298, 1) (94402146642273423, 1) (by decide) (by decide) (joinRun d24 true 8000000000 7750000000 250000000 (76386689950540923, 0) (62081927559652173, 1) (135686315501345298, 1) (by decide) (by decide) (joinRun d24 true 7750000000 7500000000 250000000 (76386689950540923, 0) (142360517073494673, 1) (62081927559652173, 1) (by decide) (by decide) (joinRun d24 true 7500000000 7250000000 250000000 (76386689950540923, 0) (35834360567364048, 0) (142360517073494673, 1) (by decide) (by decide) (joinRun d24 true 7250000000 7000000000 250000000 (76386689950540923, 0) (141508285374205923, 0) (35834360567364048, 0) (by decide) (by decide) (joinRun d24 true 7000000000 6750000000 250000000 (76386689950540923, 0) (121294966410462798, 1) (141508285374205923, 0) (by decide) (by decide) (joinRun d24 true 6750000000 6500000000 250000000 (76386689950540923, 0) (6239416761436548, 1) (121294966410462798, 1) (by decide) (by decide) (joinRun d24 true 6500000000 6250000000 250000000 (76386689950540923, 0) (144414272327450298, 0) (6239416761436548, 1) (by decide) (by decide) (joinRun d24 true 6250000000 6000000000 250000000 (76386689950540923, 0) (100481884447664673, 0) (144414272327450298, 0) (by decide) (by decide) (joinRun d24 true 6000000000 5750000000 250000000 (76386689950540923, 0) (6715578053292798, 0) (100481884447664673, 0) (by decide) (by decide) (joinRun d24 true 5750000000 5500000000 250000000 (76386689950540923, 0) (133017834444620298, 0) (6715578053292798, 0) (by decide) (by decide) (joinRun d24 true 5500000000 5250000000 250000000 (76386689950540923, 0) (140133265162235298, 0) (133017834444620298, 0) (by decide) (by decide) (joinRun d24 true 5250000000 5000000000 250000000 (76386689950540923, 0) (50861527702344048, 0) (140133265162235298, 0) (by decide) (by decide) (joinRun d24 true 5000000000 4750000000 250000000 (76386689950540923, 0) (69527670952865298, 0) (50861527702344048, 0) (by decide) (by decide) (joinRun d24 true 4750000000 4500000000 250000000 (76386689950540923, 0) (41918957931820923, 1) (69527670952865298, 0) (by decide) (by decide) (joinRun d24 true 4500000000 4250000000 250000000 (76386689950540923, 0) (102139684965802173, 0) (41918957931820923, 1) (by decide) (by decide) (joinRun d24 true 4250000000 4000000000 250000000 (76386689950540923, 0) (43618196535789048, 0) (102139684965802173, 0) (by decide) (by decide) (joinRun d24 true 4000000000 3750000000 250000000 (76386689950540923, 0) (78782171434561548, 0) (43618196535789048, 0) (by decide) (by decide) (joinRun d24 true 3750000000 3500000000 250000000 (76386689950540923, 0) (73199196282445923, 1) (78782171434561548, 0) (by decide) (by decide) (joinRun d24 true 3500000000 3250000000 250000000 (76386689950540923, 0) (134658247229881548, 1) (73199196282445923, 1) (by decide) (by decide) (joinRun d24 true 3250000000 3000000000 250000000 (76386689950540923, 0) (102980358261125298, 1) (134658247229881548, 1) (by decide) (by decide) (joinRun d24 true 3000000000 2750000000 250000000 (76386689950540923, 0) (39810721202485923, 1) (102980358261125298, 1) (by decide) (by decide) (joinRun d24 true 2750000000 2500000000 250000000 (76386689950540923, 0) (13291392070957173, 0) (39810721202485923, 1) (by decide) (by decide) (joinRun d24 true 2500000000 2250000000 250000000 (76386689950540923, 0) (49102765376384673, 1) (13291392070957173, 0) (by decide) (by decide) (joinRun d24 true 2250000000 2000000000 250000000 (76386689950540923, 0) (91924492816139673, 1) (49102765376384673, 1) (by decide) (by decide) (joinRun d24 true 2000000000 1750000000 250000000 (76386689950540923, 0) (140080042236009048, 1) (91924492816139673, 1) (by decide) (by decide) (joinRun d24 true 1750000000 1500000000 250000000 (76386689950540923, 0) (1432811334674673, 0) (140080042236009048, 1) (by decide) (by decide) (joinRun d24 true 1500000000 1250000000 250000000 (76386689950540923, 0) (62866791260131548, 1) (1432811334674673, 0) (by decide) (by decide) (joinRun d24 true 1250000000 1000000000 250000000 (76386689950540923, 0) (58427720909808423, 0) (62866791260131548, 1) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (76386689950540923, 0) (60915853889860923, 0) (58427720909808423, 0) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (76386689950540923, 0) (45559166095927173, 0) (60915853889860923, 0) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (76386689950540923, 0) (118582013824149048, 0) (45559166095927173, 0) (by decide) (by decide) sj423_3_0 sj423_3_1) sj423_3_2) sj423_3_3) sj423_3_4) sj423_3_5) sj423_3_6) sj423_3_7) sj423_3_8) sj423_3_9) sj423_3_10) sj423_3_11) sj423_3_12) sj423_3_13) sj423_3_14) sj423_3_15) sj423_3_16) sj423_3_17) sj423_3_18) sj423_3_19) sj423_3_20) sj423_3_21) sj423_3_22) sj423_3_23) sj423_3_24) sj423_3_25) sj423_3_26) sj423_3_27) sj423_3_28) sj423_3_29) sj423_3_30) sj423_3_31) sj423_3_32) sj423_3_33)
  unfold fullWord
  rw [run_backward d24 (by decide) true 12952910255 10609137000 8265363745 0 76386689950540923 0 (88000472690683642, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_4_0 : run d24 false 221945855 (14153029114518325, 1) = (22502002708178600, 1) := by
  rw [← smallRun_eq d24 false 221945855 25]
  decide +kernel

private theorem tj423_4 : fullWord d24 12952910255 (14153029114518325, 1) (false, 168423870) = (89979932537534645, 0) := by
  have ht : val false 424365480 14153029114518325 % d24 = 14153029114518325 := by
    apply val_ret d24 424365480 14153029114518325 false 17751171161648926 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 221945855 (14153029114518325, 1) = (22502002708178600, 1) := by
    exact sj423_4_0
  unfold fullWord
  rw [run_forward d24 (by decide) false 12952910255 424365480 221945855 0 14153029114518325 1 (22502002708178600, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_5_0 : run d24 true 250000000 (89979932537534645, 0) = (26036657010091520, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_5_1 : run d24 true 250000000 (26036657010091520, 1) = (108542193394248395, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_5_2 : run d24 true 250000000 (108542193394248395, 0) = (90426636094209020, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_5_3 : run d24 true 250000000 (90426636094209020, 0) = (17794853326227770, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_5_4 : run d24 true 164980255 (17794853326227770, 0) = (147387840455471327, 1) := by
  rw [← smallRun_eq d24 true 164980255 25]
  decide +kernel

private theorem tj423_5 : fullWord d24 12952910255 (89979932537534645, 0) (true, 1237940039285380267664454628) = (58601881492779876, 1) := by
  have ht : val true 1178793000 89979932537534645 % d24 = 89979932537534645 := by
    apply val_ret d24 1178793000 89979932537534645 true 115053887158835626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 1164980255 (89979932537534645, 0) = (147387840455471327, 1) := by
    exact (joinRun d24 true 1164980255 1000000000 164980255 (89979932537534645, 0) (17794853326227770, 0) (147387840455471327, 1) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (89979932537534645, 0) (90426636094209020, 0) (17794853326227770, 0) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (89979932537534645, 0) (108542193394248395, 0) (90426636094209020, 0) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (89979932537534645, 0) (26036657010091520, 1) (108542193394248395, 0) (by decide) (by decide) sj423_5_0 sj423_5_1) sj423_5_2) sj423_5_3) sj423_5_4)
  unfold fullWord
  rw [run_forward d24 (by decide) true 12952910255 1178793000 1164980255 0 89979932537534645 0 (147387840455471327, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_6_0 : run d24 false 250000000 (48667366996750218, 0) = (28102372045789593, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_6_1 : run d24 false 250000000 (28102372045789593, 1) = (122041160594532093, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_6_2 : run d24 false 250000000 (122041160594532093, 0) = (81960600341997093, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_6_3 : run d24 false 250000000 (81960600341997093, 0) = (106601044425417093, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_6_4 : run d24 false 192605745 (106601044425417093, 0) = (58601881492779876, 1) := by
  rw [← smallRun_eq d24 false 192605745 25]
  decide +kernel

private theorem tj423_6 : fullWord d24 12952910255 (58601881492779876, 1) (false, 241276443495) = (131668884578572452, 1) := by
  have ht : val false 3536379000 48667366996750218 % d24 = 48667366996750218 := by
    apply val_ret d24 3536379000 48667366996750218 false 49308808782358126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 1192605745 (48667366996750218, 0) = (58601881492779876, 1) := by
    exact (joinRun d24 false 1192605745 1000000000 192605745 (48667366996750218, 0) (106601044425417093, 0) (58601881492779876, 1) (by decide) (by decide) (joinRun d24 false 1000000000 750000000 250000000 (48667366996750218, 0) (81960600341997093, 0) (106601044425417093, 0) (by decide) (by decide) (joinRun d24 false 750000000 500000000 250000000 (48667366996750218, 0) (122041160594532093, 0) (81960600341997093, 0) (by decide) (by decide) (joinRun d24 false 500000000 250000000 250000000 (48667366996750218, 0) (28102372045789593, 1) (122041160594532093, 0) (by decide) (by decide) sj423_6_0 sj423_6_1) sj423_6_2) sj423_6_3) sj423_6_4)
  unfold fullWord
  rw [run_backward d24 (by decide) false 12952910255 3536379000 1192605745 0 48667366996750218 0 (58601881492779876, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_7_0 : run d24 true 250000000 (19028360207145253, 0) = (132694986139620253, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_7_1 : run d24 true 250000000 (132694986139620253, 0) = (79134383777574628, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_7_2 : run d24 true 187408745 (79134383777574628, 0) = (131668884578572452, 1) := by
  rw [← smallRun_eq d24 true 187408745 25]
  decide +kernel

private theorem tj423_7 : fullWord d24 12952910255 (131668884578572452, 1) (true, 1237940039285373874308788128) = (61940631262435550, 0) := by
  have ht : val true 757795500 19028360207145253 % d24 = 19028360207145253 := by
    apply val_ret d24 757795500 19028360207145253 true 12430792130006251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 687408745 (19028360207145253, 0) = (131668884578572452, 1) := by
    exact (joinRun d24 true 687408745 500000000 187408745 (19028360207145253, 0) (79134383777574628, 0) (131668884578572452, 1) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (19028360207145253, 0) (132694986139620253, 0) (79134383777574628, 0) (by decide) (by decide) sj423_7_0 sj423_7_1) sj423_7_2)
  unfold fullWord
  rw [run_backward d24 (by decide) true 12952910255 757795500 687408745 0 19028360207145253 0 (131668884578572452, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_8_0 : run d24 false 202419625 (43279611091463650, 0) = (61940631262435550, 0) := by
  rw [← smallRun_eq d24 false 202419625 25]
  decide +kernel

private theorem tj423_8 : fullWord d24 12952910255 (61940631262435550, 0) (false, 137272511800830) = (15738481387047805, 0) := by
  have ht : val false 212182740 43279611091463650 % d24 = 43279611091463650 := by
    apply val_ret d24 212182740 43279611091463650 false 74137244263357276 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 202419625 (43279611091463650, 0) = (61940631262435550, 0) := by
    exact sj423_8_0
  unfold fullWord
  rw [run_backward d24 (by decide) false 12952910255 212182740 202419625 0 43279611091463650 0 (61940631262435550, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_9_0 : run d24 true 250000000 (15738481387047805, 0) = (128502310261104055, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_9_1 : run d24 true 250000000 (128502310261104055, 0) = (27448324668427180, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_9_2 : run d24 true 250000000 (27448324668427180, 0) = (111954165706177180, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_9_3 : run d24 true 250000000 (111954165706177180, 0) = (28460711614739680, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_9_4 : run d24 true 250000000 (28460711614739680, 0) = (27499566790608430, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_9_5 : run d24 true 250000000 (27499566790608430, 1) = (100086712568011555, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_9_6 : run d24 true 250000000 (100086712568011555, 0) = (492359780191555, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_9_7 : run d24 true 250000000 (492359780191555, 0) = (60695252778447805, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_9_8 : run d24 true 250000000 (60695252778447805, 1) = (126817186423096555, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_9_9 : run d24 true 93773255 (126817186423096555, 0) = (44478642856378332, 1) := by
  rw [← smallRun_eq d24 true 93773255 24]
  decide +kernel

private theorem tj423_9 : fullWord d24 12952910255 (15738481387047805, 0) (true, 1237940039282974228860479668) = (96733280120449036, 0) := by
  have ht : val true 5304568500 15738481387047805 % d24 = 15738481387047805 := by
    apply val_ret d24 5304568500 15738481387047805 true 139224871856070001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 2343773255 (15738481387047805, 0) = (44478642856378332, 1) := by
    exact (joinRun d24 true 2343773255 2250000000 93773255 (15738481387047805, 0) (126817186423096555, 0) (44478642856378332, 1) (by decide) (by decide) (joinRun d24 true 2250000000 2000000000 250000000 (15738481387047805, 0) (60695252778447805, 1) (126817186423096555, 0) (by decide) (by decide) (joinRun d24 true 2000000000 1750000000 250000000 (15738481387047805, 0) (492359780191555, 0) (60695252778447805, 1) (by decide) (by decide) (joinRun d24 true 1750000000 1500000000 250000000 (15738481387047805, 0) (100086712568011555, 0) (492359780191555, 0) (by decide) (by decide) (joinRun d24 true 1500000000 1250000000 250000000 (15738481387047805, 0) (27499566790608430, 1) (100086712568011555, 0) (by decide) (by decide) (joinRun d24 true 1250000000 1000000000 250000000 (15738481387047805, 0) (28460711614739680, 0) (27499566790608430, 1) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (15738481387047805, 0) (111954165706177180, 0) (28460711614739680, 0) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (15738481387047805, 0) (27448324668427180, 0) (111954165706177180, 0) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (15738481387047805, 0) (128502310261104055, 0) (27448324668427180, 0) (by decide) (by decide) sj423_9_0 sj423_9_1) sj423_9_2) sj423_9_3) sj423_9_4) sj423_9_5) sj423_9_6) sj423_9_7) sj423_9_8) sj423_9_9)
  unfold fullWord
  rw [run_forward d24 (by decide) true 12952910255 5304568500 2343773255 0 15738481387047805 0 (44478642856378332, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_10_0 : run d24 false 250000000 (96733280120449036, 0) = (65942962640659036, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_10_1 : run d24 false 250000000 (65942962640659036, 0) = (6804937784233411, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_10_2 : run d24 false 250000000 (6804937784233411, 1) = (97263421048640911, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_10_3 : run d24 false 250000000 (97263421048640911, 1) = (123989226745237786, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_10_4 : run d24 false 250000000 (123989226745237786, 1) = (50188852953202786, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_10_5 : run d24 false 250000000 (50188852953202786, 1) = (64467627211584661, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_10_6 : run d24 false 250000000 (64467627211584661, 0) = (55493879823986536, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_10_7 : run d24 false 250000000 (55493879823986536, 1) = (59317090502884036, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_10_8 : run d24 false 250000000 (59317090502884036, 1) = (38531804639550286, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_10_9 : run d24 false 93773255 (38531804639550286, 0) = (59418344526891473, 1) := by
  rw [← smallRun_eq d24 false 93773255 24]
  decide +kernel

private theorem tj423_10 : fullWord d24 12952910255 (96733280120449036, 0) (false, 34701806448704205) = (132630646562464907, 1) := by
  have ht : val false 5304568500 96733280120449036 % d24 = 96733280120449036 := by
    apply val_ret d24 5304568500 96733280120449036 false 139224871856070001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 2343773255 (96733280120449036, 0) = (59418344526891473, 1) := by
    exact (joinRun d24 false 2343773255 2250000000 93773255 (96733280120449036, 0) (38531804639550286, 0) (59418344526891473, 1) (by decide) (by decide) (joinRun d24 false 2250000000 2000000000 250000000 (96733280120449036, 0) (59317090502884036, 1) (38531804639550286, 0) (by decide) (by decide) (joinRun d24 false 2000000000 1750000000 250000000 (96733280120449036, 0) (55493879823986536, 1) (59317090502884036, 1) (by decide) (by decide) (joinRun d24 false 1750000000 1500000000 250000000 (96733280120449036, 0) (64467627211584661, 0) (55493879823986536, 1) (by decide) (by decide) (joinRun d24 false 1500000000 1250000000 250000000 (96733280120449036, 0) (50188852953202786, 1) (64467627211584661, 0) (by decide) (by decide) (joinRun d24 false 1250000000 1000000000 250000000 (96733280120449036, 0) (123989226745237786, 1) (50188852953202786, 1) (by decide) (by decide) (joinRun d24 false 1000000000 750000000 250000000 (96733280120449036, 0) (97263421048640911, 1) (123989226745237786, 1) (by decide) (by decide) (joinRun d24 false 750000000 500000000 250000000 (96733280120449036, 0) (6804937784233411, 1) (97263421048640911, 1) (by decide) (by decide) (joinRun d24 false 500000000 250000000 250000000 (96733280120449036, 0) (65942962640659036, 0) (6804937784233411, 1) (by decide) (by decide) sj423_10_0 sj423_10_1) sj423_10_2) sj423_10_3) sj423_10_4) sj423_10_5) sj423_10_6) sj423_10_7) sj423_10_8) sj423_10_9)
  unfold fullWord
  rw [run_forward d24 (by decide) false 12952910255 5304568500 2343773255 0 96733280120449036 0 (59418344526891473, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_11_0 : run d24 true 250000000 (13126175676379193, 0) = (6415117302180443, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_11_1 : run d24 true 250000000 (6415117302180443, 0) = (60997641051326693, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_11_2 : run d24 true 250000000 (60997641051326693, 0) = (131674896654566693, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_11_3 : run d24 true 250000000 (131674896654566693, 1) = (25412393558263568, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_11_4 : run d24 true 192605745 (25412393558263568, 0) = (132630646562464907, 1) := by
  rw [← smallRun_eq d24 true 192605745 25]
  decide +kernel

private theorem tj423_11 : fullWord d24 12952910255 (132630646562464907, 1) (true, 1237940038872023560597810168) = (101477325229023900, 0) := by
  have ht : val true 1768189500 13126175676379193 % d24 = 13126175676379193 := by
    apply val_ret d24 1768189500 13126175676379193 true 89916063073711876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 1192605745 (13126175676379193, 0) = (132630646562464907, 1) := by
    exact (joinRun d24 true 1192605745 1000000000 192605745 (13126175676379193, 0) (25412393558263568, 0) (132630646562464907, 1) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (13126175676379193, 0) (131674896654566693, 1) (25412393558263568, 0) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (13126175676379193, 0) (60997641051326693, 0) (131674896654566693, 1) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (13126175676379193, 0) (6415117302180443, 0) (60997641051326693, 0) (by decide) (by decide) sj423_11_0 sj423_11_1) sj423_11_2) sj423_11_3) sj423_11_4)
  unfold fullWord
  rw [run_backward d24 (by decide) true 12952910255 1768189500 1192605745 0 13126175676379193 0 (132630646562464907, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_12_0 : run d24 false 60964465 (33955462886057700, 1) = (101477325229023900, 0) := by
  rw [← smallRun_eq d24 false 60964465 23]
  decide +kernel

private theorem tj423_12 : fullWord d24 12952910255 (101477325229023900, 0) (false, 4070384057007569520) = (28771559058231195, 0) := by
  have ht : val false 70727580 33955462886057700 % d24 = 33955462886057700 := by
    apply val_ret d24 70727580 33955462886057700 false 18911378427116176 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 60964465 (33955462886057700, 1) = (101477325229023900, 0) := by
    exact sj423_12_0
  unfold fullWord
  rw [run_backward d24 (by decide) false 12952910255 70727580 60964465 0 33955462886057700 1 (101477325229023900, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_13_0 : run d24 true 250000000 (28771559058231195, 0) = (123398164400614320, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_13_1 : run d24 true 250000000 (123398164400614320, 0) = (92596138778946195, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_13_2 : run d24 true 250000000 (92596138778946195, 0) = (121361133028249320, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_13_3 : run d24 true 250000000 (121361133028249320, 0) = (70626763089861195, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_13_4 : run d24 true 250000000 (70626763089861195, 1) = (109923234666923070, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_13_5 : run d24 true 250000000 (109923234666923070, 1) = (147716810478851820, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_13_6 : run d24 true 250000000 (147716810478851820, 0) = (59598003347235570, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_13_7 : run d24 true 250000000 (59598003347235570, 0) = (7148661416824320, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_13_8 : run d24 true 250000000 (7148661416824320, 1) = (55136380412978070, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_13_9 : run d24 true 93773255 (55136380412978070, 0) = (134638907764519852, 0) := by
  rw [← smallRun_eq d24 true 93773255 24]
  decide +kernel

private theorem tj423_13 : fullWord d24 12952910255 (28771559058231195, 0) (true, 1237940006203668906324919228) = (44551708177719701, 1) := by
  have ht : val true 5304568500 28771559058231195 % d24 = 28771559058231195 := by
    apply val_ret d24 5304568500 28771559058231195 true 139224871856070001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 2343773255 (28771559058231195, 0) = (134638907764519852, 0) := by
    exact (joinRun d24 true 2343773255 2250000000 93773255 (28771559058231195, 0) (55136380412978070, 0) (134638907764519852, 0) (by decide) (by decide) (joinRun d24 true 2250000000 2000000000 250000000 (28771559058231195, 0) (7148661416824320, 1) (55136380412978070, 0) (by decide) (by decide) (joinRun d24 true 2000000000 1750000000 250000000 (28771559058231195, 0) (59598003347235570, 0) (7148661416824320, 1) (by decide) (by decide) (joinRun d24 true 1750000000 1500000000 250000000 (28771559058231195, 0) (147716810478851820, 0) (59598003347235570, 0) (by decide) (by decide) (joinRun d24 true 1500000000 1250000000 250000000 (28771559058231195, 0) (109923234666923070, 1) (147716810478851820, 0) (by decide) (by decide) (joinRun d24 true 1250000000 1000000000 250000000 (28771559058231195, 0) (70626763089861195, 1) (109923234666923070, 1) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (28771559058231195, 0) (121361133028249320, 0) (70626763089861195, 1) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (28771559058231195, 0) (92596138778946195, 0) (121361133028249320, 0) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (28771559058231195, 0) (123398164400614320, 0) (92596138778946195, 0) (by decide) (by decide) sj423_13_0 sj423_13_1) sj423_13_2) sj423_13_3) sj423_13_4) sj423_13_5) sj423_13_6) sj423_13_7) sj423_13_8) sj423_13_9)
  unfold fullWord
  rw [run_forward d24 (by decide) true 12952910255 5304568500 2343773255 0 28771559058231195 0 (134638907764519852, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_14_0 : run d24 false 250000000 (16764247308238318, 0) = (54048719010360193, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_14_1 : run d24 false 250000000 (54048719010360193, 1) = (30762635204182693, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_14_2 : run d24 false 187408745 (30762635204182693, 1) = (44551708177719701, 1) := by
  rw [← smallRun_eq d24 false 187408745 25]
  decide +kernel

private theorem tj423_14 : fullWord d24 12952910255 (44551708177719701, 1) (false, 220984454979433717395) = (88319261306422627, 1) := by
  have ht : val false 757795500 16764247308238318 % d24 = 16764247308238318 := by
    apply val_ret d24 757795500 16764247308238318 false 12430792130006251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 687408745 (16764247308238318, 0) = (44551708177719701, 1) := by
    exact (joinRun d24 false 687408745 500000000 187408745 (16764247308238318, 0) (30762635204182693, 1) (44551708177719701, 1) (by decide) (by decide) (joinRun d24 false 500000000 250000000 250000000 (16764247308238318, 0) (54048719010360193, 1) (30762635204182693, 1) (by decide) (by decide) sj423_14_0 sj423_14_1) sj423_14_2)
  unfold fullWord
  rw [run_backward d24 (by decide) false 12952910255 757795500 687408745 0 16764247308238318 0 (44551708177719701, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_15_0 : run d24 true 250000000 (88319261306422627, 1) = (30754431032214502, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_15_1 : run d24 true 250000000 (30754431032214502, 0) = (130892982055865752, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_15_2 : run d24 true 250000000 (130892982055865752, 0) = (6302972928648877, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_15_3 : run d24 true 250000000 (6302972928648877, 0) = (54420878491869502, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_15_4 : run d24 true 250000000 (54420878491869502, 0) = (54293793970445752, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_15_5 : run d24 true 250000000 (54293793970445752, 1) = (22232135710055752, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_15_6 : run d24 true 250000000 (22232135710055752, 0) = (22119340112133877, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_15_7 : run d24 true 250000000 (22119340112133877, 0) = (56543711951381377, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_15_8 : run d24 true 250000000 (56543711951381377, 1) = (13150247235647002, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_15_9 : run d24 true 93773255 (13150247235647002, 0) = (80797497664455903, 0) := by
  rw [← smallRun_eq d24 true 93773255 24]
  decide +kernel

private theorem tj423_15 : fullWord d24 12952910255 (88319261306422627, 1) (true, 1237938834536120113161491728) = (73550547820870375, 1) := by
  have ht : val true 5304568500 88319261306422627 % d24 = 88319261306422627 := by
    apply val_ret d24 5304568500 88319261306422627 true 139224871856070001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 2343773255 (88319261306422627, 1) = (80797497664455903, 0) := by
    exact (joinRun d24 true 2343773255 2250000000 93773255 (88319261306422627, 1) (13150247235647002, 0) (80797497664455903, 0) (by decide) (by decide) (joinRun d24 true 2250000000 2000000000 250000000 (88319261306422627, 1) (56543711951381377, 1) (13150247235647002, 0) (by decide) (by decide) (joinRun d24 true 2000000000 1750000000 250000000 (88319261306422627, 1) (22119340112133877, 0) (56543711951381377, 1) (by decide) (by decide) (joinRun d24 true 1750000000 1500000000 250000000 (88319261306422627, 1) (22232135710055752, 0) (22119340112133877, 0) (by decide) (by decide) (joinRun d24 true 1500000000 1250000000 250000000 (88319261306422627, 1) (54293793970445752, 1) (22232135710055752, 0) (by decide) (by decide) (joinRun d24 true 1250000000 1000000000 250000000 (88319261306422627, 1) (54420878491869502, 0) (54293793970445752, 1) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (88319261306422627, 1) (6302972928648877, 0) (54420878491869502, 0) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (88319261306422627, 1) (130892982055865752, 0) (6302972928648877, 0) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (88319261306422627, 1) (30754431032214502, 0) (130892982055865752, 0) (by decide) (by decide) sj423_15_0 sj423_15_1) sj423_15_2) sj423_15_3) sj423_15_4) sj423_15_5) sj423_15_6) sj423_15_7) sj423_15_8) sj423_15_9)
  unfold fullWord
  rw [run_forward d24 (by decide) true 12952910255 5304568500 2343773255 0 88319261306422627 1 (80797497664455903, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_16_0 : run d24 false 202419625 (35741315413016750, 0) = (73550547820870375, 1) := by
  rw [← smallRun_eq d24 false 202419625 25]
  decide +kernel

private theorem tj423_16 : fullWord d24 12952910255 (73550547820870375, 1) (false, 5304713715525445812975) = (116668702090379975, 0) := by
  have ht : val false 212182740 35741315413016750 % d24 = 35741315413016750 := by
    apply val_ret d24 212182740 35741315413016750 false 74137244263357276 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 202419625 (35741315413016750, 0) = (73550547820870375, 1) := by
    exact sj423_16_0
  unfold fullWord
  rw [run_backward d24 (by decide) false 12952910255 212182740 202419625 0 35741315413016750 0 (73550547820870375, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_17_0 : run d24 true 250000000 (8432755455533267, 1) = (143625496696487642, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_17_1 : run d24 true 250000000 (143625496696487642, 0) = (92574035739968267, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_17_2 : run d24 true 250000000 (92574035739968267, 0) = (118189918569882017, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_17_3 : run d24 true 250000000 (118189918569882017, 1) = (138513466555144517, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_17_4 : run d24 true 192605745 (138513466555144517, 0) = (116668702090379975, 0) := by
  rw [← smallRun_eq d24 true 192605745 25]
  decide +kernel

private theorem tj423_17 : fullWord d24 12952910255 (116668702090379975, 0) (true, 1237921450509025222949347648) = (123671646162074331, 1) := by
  have ht : val true 3536379000 8432755455533267 % d24 = 8432755455533267 := by
    apply val_ret d24 3536379000 8432755455533267 true 49308808782358126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 1192605745 (8432755455533267, 1) = (116668702090379975, 0) := by
    exact (joinRun d24 true 1192605745 1000000000 192605745 (8432755455533267, 1) (138513466555144517, 0) (116668702090379975, 0) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (8432755455533267, 1) (118189918569882017, 1) (138513466555144517, 0) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (8432755455533267, 1) (92574035739968267, 0) (118189918569882017, 1) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (8432755455533267, 1) (143625496696487642, 0) (92574035739968267, 0) (by decide) (by decide) sj423_17_0 sj423_17_1) sj423_17_2) sj423_17_3) sj423_17_4)
  unfold fullWord
  rw [run_backward d24 (by decide) true 12952910255 3536379000 1192605745 0 8432755455533267 1 (116668702090379975, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_18_0 : run d24 false 250000000 (123671646162074331, 1) = (11645628111726831, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_18_1 : run d24 false 250000000 (11645628111726831, 0) = (25406065357364331, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_18_2 : run d24 false 250000000 (25406065357364331, 1) = (6339161400081831, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_18_3 : run d24 false 250000000 (6339161400081831, 0) = (22612767414846831, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj423_18_4 : run d24 false 164980255 (22612767414846831, 0) = (1152280230064533, 1) := by
  rw [← smallRun_eq d24 false 164980255 25]
  decide +kernel

private theorem tj423_18 : fullWord d24 12952910255 (123671646162074331, 1) (false, 50779532534302850198975) = (5139811164038867, 0) := by
  have ht : val false 1178793000 123671646162074331 % d24 = 123671646162074331 := by
    apply val_ret d24 1178793000 123671646162074331 false 115053887158835626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 1164980255 (123671646162074331, 1) = (1152280230064533, 1) := by
    exact (joinRun d24 false 1164980255 1000000000 164980255 (123671646162074331, 1) (22612767414846831, 0) (1152280230064533, 1) (by decide) (by decide) (joinRun d24 false 1000000000 750000000 250000000 (123671646162074331, 1) (6339161400081831, 0) (22612767414846831, 0) (by decide) (by decide) (joinRun d24 false 750000000 500000000 250000000 (123671646162074331, 1) (25406065357364331, 1) (6339161400081831, 0) (by decide) (by decide) (joinRun d24 false 500000000 250000000 250000000 (123671646162074331, 1) (11645628111726831, 0) (25406065357364331, 1) (by decide) (by decide) sj423_18_0 sj423_18_1) sj423_18_2) sj423_18_3) sj423_18_4)
  unfold fullWord
  rw [run_forward d24 (by decide) false 12952910255 1178793000 1164980255 0 123671646162074331 1 (1152280230064533, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_19_0 : run d24 true 250000000 (5139811164038867, 0) = (105338780281126367, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj423_19_1 : run d24 true 129118255 (105338780281126367, 1) = (42982396252645598, 1) := by
  rw [← smallRun_eq d24 true 129118255 24]
  decide +kernel

private theorem tj423_19 : fullWord d24 12952910255 (5139811164038867, 0) (true, 1237835033974624357446139648) = (75122828878035600, 1) := by
  have ht : val true 392931000 5139811164038867 % d24 = 5139811164038867 := by
    apply val_ret d24 392931000 5139811164038867 true 38351295719611876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 379118255 (5139811164038867, 0) = (42982396252645598, 1) := by
    exact (joinRun d24 true 379118255 250000000 129118255 (5139811164038867, 0) (105338780281126367, 1) (42982396252645598, 1) (by decide) (by decide) sj423_19_0 sj423_19_1)
  unfold fullWord
  rw [run_forward d24 (by decide) true 12952910255 392931000 379118255 0 5139811164038867 0 (42982396252645598, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_20_0 : run d24 false 1904495 (75122828878035600, 1) = (74029137030533925, 0) := by
  rw [← smallRun_eq d24 false 1904495 18]
  decide +kernel

private theorem tj423_20 : fullWord d24 12952910255 (75122828878035600, 1) (false, 157375898285941510732799) = (15818666478709499, 0) := by
  have ht : val false 5239080 75122828878035600 % d24 = 75122828878035600 := by
    apply val_ret d24 5239080 75122828878035600 false 95184263471722426 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 1904495 (75122828878035600, 1) = (74029137030533925, 0) := by
    exact sj423_20_0
  unfold fullWord
  rw [run_forward d24 (by decide) false 12952910255 5239080 1904495 0 75122828878035600 1 (74029137030533925, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_21_0 : run d24 true 91345 (76782065642659124, 1) = (15818666478709499, 0) := by
  rw [← smallRun_eq d24 true 91345 14]
  decide +kernel

private theorem tj423_21 : fullWord d24 12952910255 (15818666478709499, 0) (true, 1237780499435104208038580224) = (132142815389536875, 0) := by
  have ht : val true 249480 76782065642659124 % d24 = 76782065642659124 := by
    apply val_ret d24 249480 76782065642659124 true 131326663700907676 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 91345 (76782065642659124, 1) = (15818666478709499, 0) := by
    exact sj423_21_0
  unfold fullWord
  rw [run_backward d24 (by decide) true 12952910255 249480 91345 0 76782065642659124 1 (15818666478709499, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_22_0 : run d24 false 3695 (132142815389536875, 0) = (106768869488820000, 1) := by
  rw [← smallRun_eq d24 false 3695 9]
  decide +kernel

private theorem tj423_22 : fullWord d24 12952910255 (132142815389536875, 0) (false, 96538966652493066239999) = (49308808782358124, 1) := by
  have ht : val false 3960 132142815389536875 % d24 = 132142815389536875 := by
    apply val_ret d24 3960 132142815389536875 false 145836685873979101 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 3695 (132142815389536875, 0) = (106768869488820000, 1) := by
    exact sj423_22_0
  unfold fullWord
  rw [run_forward d24 (by decide) false 12952910255 3960 3695 0 132142815389536875 0 (106768869488820000, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_23_0 : run d24 true 1 (98617617564716249, 0) = (49308808782358124, 1) := by
  rw [← smallRun_eq d24 true 1 0]
  decide +kernel

private theorem tj423_23 : fullWord d24 12952910255 (49308808782358124, 1) (true, 1237914187268641389922484224) = (0, 0) := by
  have ht : val true 2 98617617564716249 % d24 = 98617617564716249 := by
    apply val_ret d24 2 98617617564716249 true 4 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 1 (98617617564716249, 0) = (49308808782358124, 1) := by
    exact sj423_23_0
  unfold fullWord
  rw [run_backward d24 (by decide) true 12952910255 2 1 0 98617617564716249 0 (49308808782358124, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj423_24_0 : run d24 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d24 false 1 0]
  decide +kernel

private theorem tj423_24 : fullWord d24 12952910255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d24 = 0 := by
    apply val_ret d24 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 1 (0, 0) = (0, 0) := by
    exact sj423_24_0
  unfold fullWord
  rw [run_forward d24 (by decide) false 12952910255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c423 : wt ((2^12952910345).descFactorial 24/d24)%2=0 := by
  have hf := falling24 (2^(12952910345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 12952910345-90+90=12952910345 by decide] at hf
  rw [← fullEval d24 24 12952910345 word24 (by decide) (by decide) (by dsimp only [word24]; decide) hf]
  rw [show 12952910345-90=12952910255 by decide]
  simp only [word24, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj423_0, tj423_1, tj423_2, tj423_3, tj423_4, tj423_5, tj423_6, tj423_7, tj423_8, tj423_9, tj423_10, tj423_11, tj423_12, tj423_13, tj423_14, tj423_15, tj423_16, tj423_17, tj423_18, tj423_19, tj423_20, tj423_21, tj423_22, tj423_23, tj423_24]

private theorem sj654_0_0 : run d24 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d24 false 1 0]
  decide +kernel

private theorem tj654_0 : fullWord d24 20025668255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d24 = 0 := by
    apply val_ret d24 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 1 (0, 0) = (0, 0) := by
    exact sj654_0_0
  unfold fullWord
  rw [run_forward d24 (by decide) false 20025668255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_1_0 : run d24 true 250000000 (23868896126213092, 1) = (128176588683000592, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_1_1 : run d24 true 250000000 (128176588683000592, 1) = (132760950891443092, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_1_2 : run d24 true 250000000 (132760950891443092, 1) = (58514010140974342, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_1_3 : run d24 true 250000000 (58514010140974342, 0) = (131800635391157467, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_1_4 : run d24 true 192605745 (131800635391157467, 1) = (0, 0) := by
  rw [← smallRun_eq d24 true 192605745 25]
  decide +kernel

private theorem tj654_1 : fullWord d24 20025668255 (0, 0) (true, 1237940039285380274899123948) = (132508578316288931, 0) := by
  have ht : val true 10609137000 23868896126213092 % d24 = 23868896126213092 := by
    apply val_ret d24 10609137000 23868896126213092 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 1192605745 (23868896126213092, 1) = (0, 0) := by
    exact (joinRun d24 true 1192605745 1000000000 192605745 (23868896126213092, 1) (131800635391157467, 1) (0, 0) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (23868896126213092, 1) (58514010140974342, 0) (131800635391157467, 1) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (23868896126213092, 1) (132760950891443092, 1) (58514010140974342, 0) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (23868896126213092, 1) (128176588683000592, 1) (132760950891443092, 1) (by decide) (by decide) sj654_1_0 sj654_1_1) sj654_1_2) sj654_1_3) sj654_1_4)
  unfold fullWord
  rw [run_backward d24 (by decide) true 20025668255 10609137000 1192605745 0 23868896126213092 1 (0, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_2_0 : run d24 false 250000000 (73222545044637958, 0) = (139930789745984833, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj654_2_1 : run d24 false 250000000 (139930789745984833, 0) = (34886660858264833, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj654_2_2 : run d24 false 250000000 (34886660858264833, 0) = (133110441142042333, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj654_2_3 : run d24 false 250000000 (133110441142042333, 0) = (133580246997434833, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj654_2_4 : run d24 false 192605745 (133580246997434833, 0) = (132508578316288931, 0) := by
  rw [← smallRun_eq d24 false 192605745 25]
  decide +kernel

private theorem tj654_2 : fullWord d24 20025668255 (132508578316288931, 0) (false, 35925) = (137309281473041767, 1) := by
  have ht : val false 10609137000 73222545044637958 % d24 = 73222545044637958 := by
    apply val_ret d24 10609137000 73222545044637958 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 1192605745 (73222545044637958, 0) = (132508578316288931, 0) := by
    exact (joinRun d24 false 1192605745 1000000000 192605745 (73222545044637958, 0) (133580246997434833, 0) (132508578316288931, 0) (by decide) (by decide) (joinRun d24 false 1000000000 750000000 250000000 (73222545044637958, 0) (133110441142042333, 0) (133580246997434833, 0) (by decide) (by decide) (joinRun d24 false 750000000 500000000 250000000 (73222545044637958, 0) (34886660858264833, 0) (133110441142042333, 0) (by decide) (by decide) (joinRun d24 false 500000000 250000000 250000000 (73222545044637958, 0) (139930789745984833, 0) (34886660858264833, 0) (by decide) (by decide) sj654_2_0 sj654_2_1) sj654_2_2) sj654_2_3) sj654_2_4)
  unfold fullWord
  rw [run_backward d24 (by decide) false 20025668255 10609137000 1192605745 0 73222545044637958 0 (132508578316288931, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_3_0 : run d24 true 250000000 (125695498732899048, 0) = (19964396259432798, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_3_1 : run d24 true 250000000 (19964396259432798, 0) = (94867974878285298, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_3_2 : run d24 true 250000000 (94867974878285298, 1) = (110224662672219048, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_3_3 : run d24 true 250000000 (110224662672219048, 0) = (107736529692166548, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_3_4 : run d24 true 192605745 (107736529692166548, 0) = (137309281473041767, 1) := by
  rw [← smallRun_eq d24 true 192605745 25]
  decide +kernel

private theorem tj654_3 : fullWord d24 20025668255 (137309281473041767, 1) (true, 1237940039285380274896191448) = (63461837896876450, 0) := by
  have ht : val true 10609137000 125695498732899048 % d24 = 125695498732899048 := by
    apply val_ret d24 10609137000 125695498732899048 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 1192605745 (125695498732899048, 0) = (137309281473041767, 1) := by
    exact (joinRun d24 true 1192605745 1000000000 192605745 (125695498732899048, 0) (107736529692166548, 0) (137309281473041767, 1) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (125695498732899048, 0) (110224662672219048, 0) (107736529692166548, 0) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (125695498732899048, 0) (94867974878285298, 1) (110224662672219048, 0) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (125695498732899048, 0) (19964396259432798, 0) (94867974878285298, 1) (by decide) (by decide) sj654_3_0 sj654_3_1) sj654_3_2) sj654_3_3) sj654_3_4)
  unfold fullWord
  rw [run_backward d24 (by decide) true 20025668255 10609137000 1192605745 0 125695498732899048 0 (137309281473041767, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_4_0 : run d24 false 250000000 (22502002708178600, 1) = (23467005260380475, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj654_4_1 : run d24 false 93874785 (23467005260380475, 1) = (63461837896876450, 0) := by
  rw [← smallRun_eq d24 false 93874785 24]
  decide +kernel

private theorem tj654_4 : fullWord d24 20025668255 (63461837896876450, 0) (false, 168423870) = (89979932537534645, 0) := by
  have ht : val false 424365480 22502002708178600 % d24 = 22502002708178600 := by
    apply val_ret d24 424365480 22502002708178600 false 17751171161648926 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 343874785 (22502002708178600, 1) = (63461837896876450, 0) := by
    exact (joinRun d24 false 343874785 250000000 93874785 (22502002708178600, 1) (23467005260380475, 1) (63461837896876450, 0) (by decide) (by decide) sj654_4_0 sj654_4_1)
  unfold fullWord
  rw [run_backward d24 (by decide) false 20025668255 424365480 343874785 0 22502002708178600 1 (63461837896876450, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_5_0 : run d24 true 250000000 (89979932537534645, 0) = (26036657010091520, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_5_1 : run d24 true 250000000 (26036657010091520, 1) = (108542193394248395, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_5_2 : run d24 true 250000000 (108542193394248395, 0) = (90426636094209020, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_5_3 : run d24 true 250000000 (90426636094209020, 0) = (17794853326227770, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_5_4 : run d24 true 164980255 (17794853326227770, 0) = (147387840455471327, 1) := by
  rw [← smallRun_eq d24 true 164980255 25]
  decide +kernel

private theorem tj654_5 : fullWord d24 20025668255 (89979932537534645, 0) (true, 1237940039285380267664454628) = (58601881492779876, 1) := by
  have ht : val true 1178793000 89979932537534645 % d24 = 89979932537534645 := by
    apply val_ret d24 1178793000 89979932537534645 true 115053887158835626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 1164980255 (89979932537534645, 0) = (147387840455471327, 1) := by
    exact (joinRun d24 true 1164980255 1000000000 164980255 (89979932537534645, 0) (17794853326227770, 0) (147387840455471327, 1) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (89979932537534645, 0) (90426636094209020, 0) (17794853326227770, 0) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (89979932537534645, 0) (108542193394248395, 0) (90426636094209020, 0) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (89979932537534645, 0) (26036657010091520, 1) (108542193394248395, 0) (by decide) (by decide) sj654_5_0 sj654_5_1) sj654_5_2) sj654_5_3) sj654_5_4)
  unfold fullWord
  rw [run_forward d24 (by decide) true 20025668255 1178793000 1164980255 0 89979932537534645 0 (147387840455471327, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_6_0 : run d24 false 250000000 (48667366996750218, 0) = (28102372045789593, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj654_6_1 : run d24 false 250000000 (28102372045789593, 1) = (122041160594532093, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj654_6_2 : run d24 false 250000000 (122041160594532093, 0) = (81960600341997093, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj654_6_3 : run d24 false 250000000 (81960600341997093, 0) = (106601044425417093, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj654_6_4 : run d24 false 192605745 (106601044425417093, 0) = (58601881492779876, 1) := by
  rw [← smallRun_eq d24 false 192605745 25]
  decide +kernel

private theorem tj654_6 : fullWord d24 20025668255 (58601881492779876, 1) (false, 241276443495) = (131668884578572452, 1) := by
  have ht : val false 3536379000 48667366996750218 % d24 = 48667366996750218 := by
    apply val_ret d24 3536379000 48667366996750218 false 49308808782358126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 1192605745 (48667366996750218, 0) = (58601881492779876, 1) := by
    exact (joinRun d24 false 1192605745 1000000000 192605745 (48667366996750218, 0) (106601044425417093, 0) (58601881492779876, 1) (by decide) (by decide) (joinRun d24 false 1000000000 750000000 250000000 (48667366996750218, 0) (81960600341997093, 0) (106601044425417093, 0) (by decide) (by decide) (joinRun d24 false 750000000 500000000 250000000 (48667366996750218, 0) (122041160594532093, 0) (81960600341997093, 0) (by decide) (by decide) (joinRun d24 false 500000000 250000000 250000000 (48667366996750218, 0) (28102372045789593, 1) (122041160594532093, 0) (by decide) (by decide) sj654_6_0 sj654_6_1) sj654_6_2) sj654_6_3) sj654_6_4)
  unfold fullWord
  rw [run_backward d24 (by decide) false 20025668255 3536379000 1192605745 0 48667366996750218 0 (58601881492779876, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_7_0 : run d24 true 250000000 (131668884578572452, 1) = (2408287057998702, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_7_1 : run d24 true 72985255 (2408287057998702, 1) = (68337168989503378, 0) := by
  rw [← smallRun_eq d24 true 72985255 24]
  decide +kernel

private theorem tj654_7 : fullWord d24 20025668255 (131668884578572452, 1) (true, 1237940039285373874308788128) = (111249440044793675, 1) := by
  have ht : val true 757795500 131668884578572452 % d24 = 131668884578572452 := by
    apply val_ret d24 757795500 131668884578572452 true 12430792130006251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 322985255 (131668884578572452, 1) = (68337168989503378, 0) := by
    exact (joinRun d24 true 322985255 250000000 72985255 (131668884578572452, 1) (2408287057998702, 1) (68337168989503378, 0) (by decide) (by decide) sj654_7_0 sj654_7_1)
  unfold fullWord
  rw [run_forward d24 (by decide) true 20025668255 757795500 322985255 0 131668884578572452 1 (68337168989503378, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_8_0 : run d24 false 80490695 (111249440044793675, 1) = (92588419873821775, 1) := by
  rw [← smallRun_eq d24 false 80490695 24]
  decide +kernel

private theorem tj654_8 : fullWord d24 20025668255 (111249440044793675, 1) (false, 137272511800830) = (65047290169405930, 1) := by
  have ht : val false 212182740 111249440044793675 % d24 = 111249440044793675 := by
    apply val_ret d24 212182740 111249440044793675 false 74137244263357276 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 80490695 (111249440044793675, 1) = (92588419873821775, 1) := by
    exact sj654_8_0
  unfold fullWord
  rw [run_forward d24 (by decide) false 20025668255 212182740 80490695 0 111249440044793675 1 (92588419873821775, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_9_0 : run d24 true 250000000 (93787451638736457, 1) = (137926514450385207, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_9_1 : run d24 true 250000000 (137926514450385207, 1) = (26770359436985832, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_9_2 : run d24 true 250000000 (26770359436985832, 0) = (38073058642599582, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_9_3 : run d24 true 250000000 (38073058642599582, 0) = (80316442437767082, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_9_4 : run d24 true 192605745 (80316442437767082, 1) = (65047290169405930, 1) := by
  rw [← smallRun_eq d24 true 192605745 25]
  decide +kernel

private theorem tj654_9 : fullWord d24 20025668255 (65047290169405930, 1) (true, 1237940039282974228860479668) = (146042088902807161, 1) := by
  have ht : val true 5304568500 93787451638736457 % d24 = 93787451638736457 := by
    apply val_ret d24 5304568500 93787451638736457 true 139224871856070001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 1192605745 (93787451638736457, 1) = (65047290169405930, 1) := by
    exact (joinRun d24 true 1192605745 1000000000 192605745 (93787451638736457, 1) (80316442437767082, 1) (65047290169405930, 1) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (93787451638736457, 1) (38073058642599582, 0) (80316442437767082, 1) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (93787451638736457, 1) (26770359436985832, 0) (38073058642599582, 0) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (93787451638736457, 1) (137926514450385207, 1) (26770359436985832, 0) (by decide) (by decide) sj654_9_0 sj654_9_1) sj654_9_2) sj654_9_3) sj654_9_4)
  unfold fullWord
  rw [run_backward d24 (by decide) true 20025668255 5304568500 1192605745 0 93787451638736457 1 (65047290169405930, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_10_0 : run d24 false 250000000 (59418344526891473, 1) = (114641592144870848, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj654_10_1 : run d24 false 250000000 (114641592144870848, 0) = (6890447738395223, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj654_10_2 : run d24 false 250000000 (6890447738395223, 0) = (83979004588954598, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj654_10_3 : run d24 false 250000000 (83979004588954598, 0) = (77954459316274598, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj654_10_4 : run d24 false 192605745 (77954459316274598, 1) = (146042088902807161, 1) := by
  rw [← smallRun_eq d24 false 192605745 25]
  decide +kernel

private theorem tj654_10 : fullWord d24 20025668255 (146042088902807161, 1) (false, 34701806448704205) = (132630646562464907, 1) := by
  have ht : val false 5304568500 59418344526891473 % d24 = 59418344526891473 := by
    apply val_ret d24 5304568500 59418344526891473 false 139224871856070001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 1192605745 (59418344526891473, 1) = (146042088902807161, 1) := by
    exact (joinRun d24 false 1192605745 1000000000 192605745 (59418344526891473, 1) (77954459316274598, 1) (146042088902807161, 1) (by decide) (by decide) (joinRun d24 false 1000000000 750000000 250000000 (59418344526891473, 1) (83979004588954598, 0) (77954459316274598, 1) (by decide) (by decide) (joinRun d24 false 750000000 500000000 250000000 (59418344526891473, 1) (6890447738395223, 0) (83979004588954598, 0) (by decide) (by decide) (joinRun d24 false 500000000 250000000 250000000 (59418344526891473, 1) (114641592144870848, 0) (6890447738395223, 0) (by decide) (by decide) sj654_10_0 sj654_10_1) sj654_10_2) sj654_10_3) sj654_10_4)
  unfold fullWord
  rw [run_backward d24 (by decide) false 20025668255 5304568500 1192605745 0 59418344526891473 1 (146042088902807161, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_11_0 : run d24 true 250000000 (13126175676379193, 0) = (6415117302180443, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_11_1 : run d24 true 250000000 (6415117302180443, 0) = (60997641051326693, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_11_2 : run d24 true 250000000 (60997641051326693, 0) = (131674896654566693, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_11_3 : run d24 true 250000000 (131674896654566693, 1) = (25412393558263568, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_11_4 : run d24 true 192605745 (25412393558263568, 0) = (132630646562464907, 1) := by
  rw [← smallRun_eq d24 true 192605745 25]
  decide +kernel

private theorem tj654_11 : fullWord d24 20025668255 (132630646562464907, 1) (true, 1237940038872023560597810168) = (101477325229023900, 0) := by
  have ht : val true 1768189500 13126175676379193 % d24 = 13126175676379193 := by
    apply val_ret d24 1768189500 13126175676379193 true 89916063073711876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 1192605745 (13126175676379193, 0) = (132630646562464907, 1) := by
    exact (joinRun d24 true 1192605745 1000000000 192605745 (13126175676379193, 0) (25412393558263568, 0) (132630646562464907, 1) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (13126175676379193, 0) (131674896654566693, 1) (25412393558263568, 0) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (13126175676379193, 0) (60997641051326693, 0) (131674896654566693, 1) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (13126175676379193, 0) (6415117302180443, 0) (60997641051326693, 0) (by decide) (by decide) sj654_11_0 sj654_11_1) sj654_11_2) sj654_11_3) sj654_11_4)
  unfold fullWord
  rw [run_backward d24 (by decide) true 20025668255 1768189500 1192605745 0 13126175676379193 0 (132630646562464907, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_12_0 : run d24 false 60964465 (33955462886057700, 1) = (101477325229023900, 0) := by
  rw [← smallRun_eq d24 false 60964465 23]
  decide +kernel

private theorem tj654_12 : fullWord d24 20025668255 (101477325229023900, 0) (false, 4070384057007569520) = (28771559058231195, 0) := by
  have ht : val false 70727580 33955462886057700 % d24 = 33955462886057700 := by
    apply val_ret d24 70727580 33955462886057700 false 18911378427116176 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 60964465 (33955462886057700, 1) = (101477325229023900, 0) := by
    exact sj654_12_0
  unfold fullWord
  rw [run_backward d24 (by decide) false 20025668255 70727580 60964465 0 33955462886057700 1 (101477325229023900, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_13_0 : run d24 true 250000000 (36021290199803602, 1) = (91001788083859852, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_13_1 : run d24 true 250000000 (91001788083859852, 1) = (60437965646999227, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_13_2 : run d24 true 250000000 (60437965646999227, 0) = (100519582452572977, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_13_3 : run d24 true 250000000 (100519582452572977, 0) = (141200160413590477, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_13_4 : run d24 true 192605745 (141200160413590477, 0) = (28771559058231195, 0) := by
  rw [← smallRun_eq d24 true 192605745 25]
  decide +kernel

private theorem tj654_13 : fullWord d24 20025668255 (28771559058231195, 0) (true, 1237940006203668906324919228) = (93860516960077826, 0) := by
  have ht : val true 5304568500 36021290199803602 % d24 = 36021290199803602 := by
    apply val_ret d24 5304568500 36021290199803602 true 139224871856070001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 1192605745 (36021290199803602, 1) = (28771559058231195, 0) := by
    exact (joinRun d24 true 1192605745 1000000000 192605745 (36021290199803602, 1) (141200160413590477, 0) (28771559058231195, 0) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (36021290199803602, 1) (100519582452572977, 0) (141200160413590477, 0) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (36021290199803602, 1) (60437965646999227, 0) (100519582452572977, 0) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (36021290199803602, 1) (91001788083859852, 1) (60437965646999227, 0) (by decide) (by decide) sj654_13_0 sj654_13_1) sj654_13_2) sj654_13_3) sj654_13_4)
  unfold fullWord
  rw [run_backward d24 (by decide) true 20025668255 5304568500 1192605745 0 36021290199803602 1 (28771559058231195, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_14_0 : run d24 false 250000000 (93860516960077826, 0) = (22248748200585326, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj654_14_1 : run d24 false 72985255 (22248748200585326, 0) = (66073056090596443, 1) := by
  rw [← smallRun_eq d24 false 72985255 24]
  decide +kernel

private theorem tj654_14 : fullWord d24 20025668255 (93860516960077826, 0) (false, 220984454979433717395) = (137628070088780752, 0) := by
  have ht : val false 757795500 93860516960077826 % d24 = 93860516960077826 := by
    apply val_ret d24 757795500 93860516960077826 false 12430792130006251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 322985255 (93860516960077826, 0) = (66073056090596443, 1) := by
    exact (joinRun d24 false 322985255 250000000 72985255 (93860516960077826, 0) (22248748200585326, 0) (66073056090596443, 1) (by decide) (by decide) sj654_14_0 sj654_14_1)
  unfold fullWord
  rw [run_forward d24 (by decide) false 20025668255 757795500 322985255 0 93860516960077826 0 (66073056090596443, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_15_0 : run d24 true 250000000 (130106306446814028, 0) = (64525547626671528, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_15_1 : run d24 true 250000000 (64525547626671528, 0) = (57725904821661528, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_15_2 : run d24 true 250000000 (57725904821661528, 0) = (135573485377152153, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_15_3 : run d24 true 250000000 (135573485377152153, 0) = (62078025806177778, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_15_4 : run d24 true 192605745 (62078025806177778, 1) = (137628070088780752, 0) := by
  rw [← smallRun_eq d24 true 192605745 25]
  decide +kernel

private theorem tj654_15 : fullWord d24 20025668255 (137628070088780752, 0) (true, 1237938834536120113161491728) = (122859356603228500, 1) := by
  have ht : val true 5304568500 130106306446814028 % d24 = 130106306446814028 := by
    apply val_ret d24 5304568500 130106306446814028 true 139224871856070001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 1192605745 (130106306446814028, 0) = (137628070088780752, 0) := by
    exact (joinRun d24 true 1192605745 1000000000 192605745 (130106306446814028, 0) (62078025806177778, 1) (137628070088780752, 0) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (130106306446814028, 0) (135573485377152153, 0) (62078025806177778, 1) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (130106306446814028, 0) (57725904821661528, 0) (135573485377152153, 0) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (130106306446814028, 0) (64525547626671528, 0) (57725904821661528, 0) (by decide) (by decide) sj654_15_0 sj654_15_1) sj654_15_2) sj654_15_3) sj654_15_4)
  unfold fullWord
  rw [run_backward d24 (by decide) true 20025668255 5304568500 1192605745 0 130106306446814028 0 (137628070088780752, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_16_0 : run d24 false 80490695 (122859356603228500, 1) = (35741315413016750, 0) := by
  rw [← smallRun_eq d24 false 80490695 24]
  decide +kernel

private theorem tj654_16 : fullWord d24 20025668255 (122859356603228500, 1) (false, 5304713715525445812975) = (116668702090379975, 0) := by
  have ht : val false 212182740 122859356603228500 % d24 = 122859356603228500 := by
    apply val_ret d24 212182740 122859356603228500 false 74137244263357276 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 80490695 (122859356603228500, 1) = (35741315413016750, 0) := by
    exact sj654_16_0
  unfold fullWord
  rw [run_forward d24 (by decide) false 20025668255 212182740 80490695 0 122859356603228500 1 (35741315413016750, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_17_0 : run d24 true 250000000 (8432755455533267, 1) = (143625496696487642, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_17_1 : run d24 true 250000000 (143625496696487642, 0) = (92574035739968267, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_17_2 : run d24 true 250000000 (92574035739968267, 0) = (118189918569882017, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_17_3 : run d24 true 250000000 (118189918569882017, 1) = (138513466555144517, 0) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_17_4 : run d24 true 192605745 (138513466555144517, 0) = (116668702090379975, 0) := by
  rw [← smallRun_eq d24 true 192605745 25]
  decide +kernel

private theorem tj654_17 : fullWord d24 20025668255 (116668702090379975, 0) (true, 1237921450509025222949347648) = (123671646162074331, 1) := by
  have ht : val true 3536379000 8432755455533267 % d24 = 8432755455533267 := by
    apply val_ret d24 3536379000 8432755455533267 true 49308808782358126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 1192605745 (8432755455533267, 1) = (116668702090379975, 0) := by
    exact (joinRun d24 true 1192605745 1000000000 192605745 (8432755455533267, 1) (138513466555144517, 0) (116668702090379975, 0) (by decide) (by decide) (joinRun d24 true 1000000000 750000000 250000000 (8432755455533267, 1) (118189918569882017, 1) (138513466555144517, 0) (by decide) (by decide) (joinRun d24 true 750000000 500000000 250000000 (8432755455533267, 1) (92574035739968267, 0) (118189918569882017, 1) (by decide) (by decide) (joinRun d24 true 500000000 250000000 250000000 (8432755455533267, 1) (143625496696487642, 0) (92574035739968267, 0) (by decide) (by decide) sj654_17_0 sj654_17_1) sj654_17_2) sj654_17_3) sj654_17_4)
  unfold fullWord
  rw [run_backward d24 (by decide) true 20025668255 3536379000 1192605745 0 8432755455533267 1 (116668702090379975, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_18_0 : run d24 false 250000000 (123671646162074331, 1) = (11645628111726831, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj654_18_1 : run d24 false 250000000 (11645628111726831, 0) = (25406065357364331, 1) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj654_18_2 : run d24 false 250000000 (25406065357364331, 1) = (6339161400081831, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj654_18_3 : run d24 false 250000000 (6339161400081831, 0) = (22612767414846831, 0) := by
  rw [← smallRun_eq d24 false 250000000 25]
  decide +kernel

private theorem sj654_18_4 : run d24 false 164980255 (22612767414846831, 0) = (1152280230064533, 1) := by
  rw [← smallRun_eq d24 false 164980255 25]
  decide +kernel

private theorem tj654_18 : fullWord d24 20025668255 (123671646162074331, 1) (false, 50779532534302850198975) = (5139811164038867, 0) := by
  have ht : val false 1178793000 123671646162074331 % d24 = 123671646162074331 := by
    apply val_ret d24 1178793000 123671646162074331 false 115053887158835626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 1164980255 (123671646162074331, 1) = (1152280230064533, 1) := by
    exact (joinRun d24 false 1164980255 1000000000 164980255 (123671646162074331, 1) (22612767414846831, 0) (1152280230064533, 1) (by decide) (by decide) (joinRun d24 false 1000000000 750000000 250000000 (123671646162074331, 1) (6339161400081831, 0) (22612767414846831, 0) (by decide) (by decide) (joinRun d24 false 750000000 500000000 250000000 (123671646162074331, 1) (25406065357364331, 1) (6339161400081831, 0) (by decide) (by decide) (joinRun d24 false 500000000 250000000 250000000 (123671646162074331, 1) (11645628111726831, 0) (25406065357364331, 1) (by decide) (by decide) sj654_18_0 sj654_18_1) sj654_18_2) sj654_18_3) sj654_18_4)
  unfold fullWord
  rw [run_forward d24 (by decide) false 20025668255 1178793000 1164980255 0 123671646162074331 1 (1152280230064533, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_19_0 : run d24 true 250000000 (5139811164038867, 0) = (105338780281126367, 1) := by
  rw [← smallRun_eq d24 true 250000000 25]
  decide +kernel

private theorem sj654_19_1 : run d24 true 129118255 (105338780281126367, 1) = (42982396252645598, 1) := by
  rw [← smallRun_eq d24 true 129118255 24]
  decide +kernel

private theorem tj654_19 : fullWord d24 20025668255 (5139811164038867, 0) (true, 1237835033974624357446139648) = (75122828878035600, 1) := by
  have ht : val true 392931000 5139811164038867 % d24 = 5139811164038867 := by
    apply val_ret d24 392931000 5139811164038867 true 38351295719611876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 379118255 (5139811164038867, 0) = (42982396252645598, 1) := by
    exact (joinRun d24 true 379118255 250000000 129118255 (5139811164038867, 0) (105338780281126367, 1) (42982396252645598, 1) (by decide) (by decide) sj654_19_0 sj654_19_1)
  unfold fullWord
  rw [run_forward d24 (by decide) true 20025668255 392931000 379118255 0 5139811164038867 0 (42982396252645598, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_20_0 : run d24 false 1904495 (75122828878035600, 1) = (74029137030533925, 0) := by
  rw [← smallRun_eq d24 false 1904495 18]
  decide +kernel

private theorem tj654_20 : fullWord d24 20025668255 (75122828878035600, 1) (false, 157375898285941510732799) = (15818666478709499, 0) := by
  have ht : val false 5239080 75122828878035600 % d24 = 75122828878035600 := by
    apply val_ret d24 5239080 75122828878035600 false 95184263471722426 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 1904495 (75122828878035600, 1) = (74029137030533925, 0) := by
    exact sj654_20_0
  unfold fullWord
  rw [run_forward d24 (by decide) false 20025668255 5239080 1904495 0 75122828878035600 1 (74029137030533925, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_21_0 : run d24 true 91345 (76782065642659124, 1) = (15818666478709499, 0) := by
  rw [← smallRun_eq d24 true 91345 14]
  decide +kernel

private theorem tj654_21 : fullWord d24 20025668255 (15818666478709499, 0) (true, 1237780499435104208038580224) = (132142815389536875, 0) := by
  have ht : val true 249480 76782065642659124 % d24 = 76782065642659124 := by
    apply val_ret d24 249480 76782065642659124 true 131326663700907676 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 91345 (76782065642659124, 1) = (15818666478709499, 0) := by
    exact sj654_21_0
  unfold fullWord
  rw [run_backward d24 (by decide) true 20025668255 249480 91345 0 76782065642659124 1 (15818666478709499, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_22_0 : run d24 false 3695 (132142815389536875, 0) = (106768869488820000, 1) := by
  rw [← smallRun_eq d24 false 3695 9]
  decide +kernel

private theorem tj654_22 : fullWord d24 20025668255 (132142815389536875, 0) (false, 96538966652493066239999) = (49308808782358124, 1) := by
  have ht : val false 3960 132142815389536875 % d24 = 132142815389536875 := by
    apply val_ret d24 3960 132142815389536875 false 145836685873979101 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 3695 (132142815389536875, 0) = (106768869488820000, 1) := by
    exact sj654_22_0
  unfold fullWord
  rw [run_forward d24 (by decide) false 20025668255 3960 3695 0 132142815389536875 0 (106768869488820000, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_23_0 : run d24 true 1 (98617617564716249, 0) = (49308808782358124, 1) := by
  rw [← smallRun_eq d24 true 1 0]
  decide +kernel

private theorem tj654_23 : fullWord d24 20025668255 (49308808782358124, 1) (true, 1237914187268641389922484224) = (0, 0) := by
  have ht : val true 2 98617617564716249 % d24 = 98617617564716249 := by
    apply val_ret d24 2 98617617564716249 true 4 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 true 1 (98617617564716249, 0) = (49308808782358124, 1) := by
    exact sj654_23_0
  unfold fullWord
  rw [run_backward d24 (by decide) true 20025668255 2 1 0 98617617564716249 0 (49308808782358124, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj654_24_0 : run d24 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq d24 false 1 0]
  decide +kernel

private theorem tj654_24 : fullWord d24 20025668255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % d24 = 0 := by
    apply val_ret d24 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run d24 false 1 (0, 0) = (0, 0) := by
    exact sj654_24_0
  unfold fullWord
  rw [run_forward d24 (by decide) false 20025668255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c654 : wt ((2^20025668345).descFactorial 24/d24)%2=0 := by
  have hf := falling24 (2^(20025668345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 20025668345-90+90=20025668345 by decide] at hf
  rw [← fullEval d24 24 20025668345 word24 (by decide) (by decide) (by dsimp only [word24]; decide) hf]
  rw [show 20025668345-90=20025668255 by decide]
  simp only [word24, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj654_0, tj654_1, tj654_2, tj654_3, tj654_4, tj654_5, tj654_6, tj654_7, tj654_8, tj654_9, tj654_10, tj654_11, tj654_12, tj654_13, tj654_14, tj654_15, tj654_16, tj654_17, tj654_18, tj654_19, tj654_20, tj654_21, tj654_22, tj654_23, tj654_24]

theorem finite_24 (r : ℕ) (hr : r ∈ ([5880152345, 12952910345, 20025668345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 24 / d24)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact c192
  · exact c423
  · exact c654

end ClassThree


theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
  exact ⟨ClassThree.finite_22, ClassThree.finite_23, ClassThree.finite_24⟩
