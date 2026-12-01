import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1

/- Binary parity by exact remainder cycles and high-to-low long division. -/
namespace ClassSeven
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


private theorem sj28_0_0 : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq 2143861251406875 false 1 0]
  decide +kernel

private theorem tj28_0 : fullWord 2143861251406875 858800255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % 2143861251406875 = 0 := by
    apply val_ret 2143861251406875 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
    exact sj28_0_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 858800255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj28_1_0 : run 2143861251406875 true 250000000 (0, 0) = (1060286469556875, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj28_1_1 : run 2143861251406875 true 250000000 (1060286469556875, 0) = (306139762025625, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj28_1_2 : run 2143861251406875 true 250000000 (306139762025625, 0) = (574816136895000, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj28_1_3 : run 2143861251406875 true 108800255 (574816136895000, 1) = (1084569839616217, 1) := by
  rw [← smallRun_eq 2143861251406875 true 108800255 24]
  decide +kernel

private theorem tj28_1 : fullWord 2143861251406875 858800255 (0, 0) (true, 1237940039285380274899123993) = (387328207941476, 0) := by
  have ht : val true 3536379000 0 % 2143861251406875 = 0 := by
    apply val_ret 2143861251406875 3536379000 0 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 858800255 (0, 0) = (1084569839616217, 1) := by
    exact (joinRun 2143861251406875 true 858800255 750000000 108800255 (0, 0) (574816136895000, 1) (1084569839616217, 1) (by decide) (by decide) (joinRun 2143861251406875 true 750000000 500000000 250000000 (0, 0) (306139762025625, 0) (574816136895000, 1) (by decide) (by decide) (joinRun 2143861251406875 true 500000000 250000000 250000000 (0, 0) (1060286469556875, 0) (306139762025625, 0) (by decide) (by decide) sj28_1_0 sj28_1_1) sj28_1_2) sj28_1_3)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 858800255 3536379000 858800255 0 0 0 (1084569839616217, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj28_2_0 : run 2143861251406875 false 250000000 (387328207941476, 0) = (1531036175871476, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj28_2_1 : run 2143861251406875 false 250000000 (1531036175871476, 1) = (795935839090226, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj28_2_2 : run 2143861251406875 false 250000000 (795935839090226, 1) = (1098176849569601, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj28_2_3 : run 2143861251406875 false 108800255 (1098176849569601, 0) = (2129731087430893, 0) := by
  rw [← smallRun_eq 2143861251406875 false 108800255 24]
  decide +kernel

private theorem tj28_2 : fullWord 2143861251406875 858800255 (387328207941476, 0) (false, 25024) = (538814067960806, 0) := by
  have ht : val false 3536379000 387328207941476 % 2143861251406875 = 387328207941476 := by
    apply val_ret 2143861251406875 3536379000 387328207941476 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 858800255 (387328207941476, 0) = (2129731087430893, 0) := by
    exact (joinRun 2143861251406875 false 858800255 750000000 108800255 (387328207941476, 0) (1098176849569601, 0) (2129731087430893, 0) (by decide) (by decide) (joinRun 2143861251406875 false 750000000 500000000 250000000 (387328207941476, 0) (795935839090226, 1) (1098176849569601, 0) (by decide) (by decide) (joinRun 2143861251406875 false 500000000 250000000 250000000 (387328207941476, 0) (1531036175871476, 1) (795935839090226, 1) (by decide) (by decide) sj28_2_0 sj28_2_1) sj28_2_2) sj28_2_3)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 858800255 3536379000 858800255 0 387328207941476 0 (2129731087430893, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj28_3_0 : run 2143861251406875 true 72938255 (538814067960806, 0) = (1884086012586050, 1) := by
  rw [← smallRun_eq 2143861251406875 true 72938255 24]
  decide +kernel

private theorem tj28_3 : fullWord 2143861251406875 858800255 (538814067960806, 0) (true, 1237940039285380274897434459) = (45716032920909, 1) := by
  have ht : val true 130977000 538814067960806 % 2143861251406875 = 538814067960806 := by
    apply val_ret 2143861251406875 130977000 538814067960806 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 72938255 (538814067960806, 0) = (1884086012586050, 1) := by
    exact sj28_3_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 858800255 130977000 72938255 0 538814067960806 0 (1884086012586050, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj28_4_0 : run 2143861251406875 false 250000000 (45716032920909, 1) = (984429359007159, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj28_4_1 : run 2143861251406875 false 250000000 (984429359007159, 1) = (1769595712675284, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj28_4_2 : run 2143861251406875 false 250000000 (1769595712675284, 1) = (698630532032784, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj28_4_3 : run 2143861251406875 false 108800255 (698630532032784, 0) = (1757729954922162, 1) := by
  rw [← smallRun_eq 2143861251406875 false 108800255 24]
  decide +kernel

private theorem tj28_4 : fullWord 2143861251406875 858800255 (45716032920909, 1) (false, 79721795) = (428220782073458, 0) := by
  have ht : val false 1178793000 45716032920909 % 2143861251406875 = 45716032920909 := by
    apply val_ret 2143861251406875 1178793000 45716032920909 false 1429240834271251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 858800255 (45716032920909, 1) = (1757729954922162, 1) := by
    exact (joinRun 2143861251406875 false 858800255 750000000 108800255 (45716032920909, 1) (698630532032784, 0) (1757729954922162, 1) (by decide) (by decide) (joinRun 2143861251406875 false 750000000 500000000 250000000 (45716032920909, 1) (1769595712675284, 1) (698630532032784, 0) (by decide) (by decide) (joinRun 2143861251406875 false 500000000 250000000 250000000 (45716032920909, 1) (984429359007159, 1) (1769595712675284, 1) (by decide) (by decide) sj28_4_0 sj28_4_1) sj28_4_2) sj28_4_3)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 858800255 1178793000 858800255 0 45716032920909 1 (1757729954922162, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj28_5_0 : run 2143861251406875 true 72938255 (428220782073458, 0) = (1577671520219936, 1) := by
  rw [← smallRun_eq 2143861251406875 true 72938255 24]
  decide +kernel

private theorem tj28_5 : fullWord 2143861251406875 858800255 (428220782073458, 0) (true, 1237940039285380272106956538) = (669652726389327, 0) := by
  have ht : val true 196465500 428220782073458 % 2143861251406875 = 428220782073458 := by
    apply val_ret 2143861251406875 196465500 428220782073458 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 72938255 (428220782073458, 0) = (1577671520219936, 1) := by
    exact sj28_5_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 858800255 196465500 72938255 0 428220782073458 0 (1577671520219936, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj28_6_0 : run 2143861251406875 false 72938255 (669652726389327, 0) = (1428746936392161, 1) := by
  rw [← smallRun_eq 2143861251406875 false 72938255 24]
  decide +kernel

private theorem tj28_6 : fullWord 2143861251406875 858800255 (669652726389327, 0) (false, 75289668849) = (251402287384413, 1) := by
  have ht : val false 196465500 669652726389327 % 2143861251406875 = 669652726389327 := by
    apply val_ret 2143861251406875 196465500 669652726389327 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 72938255 (669652726389327, 0) = (1428746936392161, 1) := by
    exact sj28_6_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 858800255 196465500 72938255 0 669652726389327 0 (1428746936392161, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj28_7_0 : run 2143861251406875 true 250000000 (251402287384413, 1) = (1149162030731913, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj28_7_1 : run 2143861251406875 true 250000000 (1149162030731913, 0) = (423533419496913, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj28_7_2 : run 2143861251406875 true 250000000 (423533419496913, 1) = (1448425555450038, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj28_7_3 : run 2143861251406875 true 108800255 (1448425555450038, 0) = (113920265673751, 0) := by
  rw [← smallRun_eq 2143861251406875 true 108800255 24]
  decide +kernel

private theorem tj28_7 : fullWord 2143861251406875 858800255 (251402287384413, 1) (true, 1237940039285378675180735494) = (1436190249867218, 0) := by
  have ht : val true 1768189500 251402287384413 % 2143861251406875 = 251402287384413 := by
    apply val_ret 2143861251406875 1768189500 251402287384413 true 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 858800255 (251402287384413, 1) = (113920265673751, 0) := by
    exact (joinRun 2143861251406875 true 858800255 750000000 108800255 (251402287384413, 1) (1448425555450038, 0) (113920265673751, 0) (by decide) (by decide) (joinRun 2143861251406875 true 750000000 500000000 250000000 (251402287384413, 1) (423533419496913, 1) (1448425555450038, 0) (by decide) (by decide) (joinRun 2143861251406875 true 500000000 250000000 250000000 (251402287384413, 1) (1149162030731913, 0) (423533419496913, 1) (by decide) (by decide) sj28_7_0 sj28_7_1) sj28_7_2) sj28_7_3)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 858800255 1768189500 858800255 0 251402287384413 1 (113920265673751, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj28_8_0 : run 2143861251406875 false 250000000 (1436190249867218, 0) = (64686620114093, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj28_8_1 : run 2143861251406875 false 250000000 (64686620114093, 1) = (1983979934067218, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj28_8_2 : run 2143861251406875 false 250000000 (1983979934067218, 1) = (1348467561689093, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj28_8_3 : run 2143861251406875 false 108800255 (1348467561689093, 0) = (238081916503399, 0) := by
  rw [← smallRun_eq 2143861251406875 false 108800255 24]
  decide +kernel

private theorem tj28_8 : fullWord 2143861251406875 858800255 (1436190249867218, 0) (false, 27188611869880) = (1928008487906006, 1) := by
  have ht : val false 1768189500 1436190249867218 % 2143861251406875 = 1436190249867218 := by
    apply val_ret 2143861251406875 1768189500 1436190249867218 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 858800255 (1436190249867218, 0) = (238081916503399, 0) := by
    exact (joinRun 2143861251406875 false 858800255 750000000 108800255 (1436190249867218, 0) (1348467561689093, 0) (238081916503399, 0) (by decide) (by decide) (joinRun 2143861251406875 false 750000000 500000000 250000000 (1436190249867218, 0) (1983979934067218, 1) (1348467561689093, 0) (by decide) (by decide) (joinRun 2143861251406875 false 500000000 250000000 250000000 (1436190249867218, 0) (64686620114093, 1) (1983979934067218, 1) (by decide) (by decide) sj28_8_0 sj28_8_1) sj28_8_2) sj28_8_3)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 858800255 1768189500 858800255 0 1436190249867218 0 (238081916503399, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj28_9_0 : run 2143861251406875 true 250000000 (1214584600172150, 1) = (1038541229722775, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj28_9_1 : run 2143861251406875 true 69992745 (1038541229722775, 0) = (1928008487906006, 1) := by
  rw [← smallRun_eq 2143861251406875 true 69992745 24]
  decide +kernel

private theorem tj28_9 : fullWord 2143861251406875 858800255 (1928008487906006, 1) (true, 1237940039285007173899321693) = (700340929998918, 0) := by
  have ht : val true 589396500 1214584600172150 % 2143861251406875 = 1214584600172150 := by
    apply val_ret 2143861251406875 589396500 1214584600172150 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 319992745 (1214584600172150, 1) = (1928008487906006, 1) := by
    exact (joinRun 2143861251406875 true 319992745 250000000 69992745 (1214584600172150, 1) (1038541229722775, 0) (1928008487906006, 1) (by decide) (by decide) sj28_9_0 sj28_9_1)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 858800255 589396500 319992745 0 1214584600172150 1 (1928008487906006, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj28_10_0 : run 2143861251406875 false 250000000 (1206164402542749, 0) = (1990956543264624, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj28_10_1 : run 2143861251406875 false 69992745 (1990956543264624, 1) = (700340929998918, 0) := by
  rw [← smallRun_eq 2143861251406875 false 69992745 24]
  decide +kernel

private theorem tj28_10 : fullWord 2143861251406875 858800255 (700340929998918, 0) (false, 4154823851430524) = (122625428179175, 1) := by
  have ht : val false 589396500 1206164402542749 % 2143861251406875 = 1206164402542749 := by
    apply val_ret 2143861251406875 589396500 1206164402542749 false 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 319992745 (1206164402542749, 0) = (700340929998918, 0) := by
    exact (joinRun 2143861251406875 false 319992745 250000000 69992745 (1206164402542749, 0) (1990956543264624, 1) (700340929998918, 0) (by decide) (by decide) sj28_10_0 sj28_10_1)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 858800255 589396500 319992745 0 1206164402542749 0 (700340929998918, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj28_11_0 : run 2143861251406875 true 72938255 (122625428179175, 1) = (1401665278625117, 0) := by
  rw [← smallRun_eq 2143861251406875 true 72938255 24]
  decide +kernel

private theorem tj28_11 : fullWord 2143861251406875 858800255 (122625428179175, 1) (true, 1237940039247779739812264479) = (1060282895602437, 0) := by
  have ht : val true 196465500 122625428179175 % 2143861251406875 = 122625428179175 := by
    apply val_ret 2143861251406875 196465500 122625428179175 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 72938255 (122625428179175, 1) = (1401665278625117, 0) := by
    exact sj28_11_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 858800255 196465500 72938255 0 122625428179175 1 (1401665278625117, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj28_12_0 : run 2143861251406875 false 72938255 (1060282895602437, 0) = (1961814276980766, 1) := by
  rw [← smallRun_eq 2143861251406875 false 72938255 24]
  decide +kernel

private theorem tj28_12 : fullWord 2143861251406875 858800255 (1060282895602437, 0) (false, 276019109275035345) = (152695143603429, 0) := by
  have ht : val false 196465500 1060282895602437 % 2143861251406875 = 1060282895602437 := by
    apply val_ret 2143861251406875 196465500 1060282895602437 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 72938255 (1060282895602437, 0) = (1961814276980766, 1) := by
    exact sj28_12_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 858800255 196465500 72938255 0 1060282895602437 0 (1961814276980766, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj28_13_0 : run 2143861251406875 true 151524455 (152695143603429, 0) = (770620191697114, 1) := by
  rw [← smallRun_eq 2143861251406875 true 151524455 25]
  decide +kernel

private theorem tj28_13 : fullWord 2143861251406875 858800255 (152695143603429, 0) (true, 1237940037650399577652540768) = (2012545412393429, 0) := by
  have ht : val true 353637900 152695143603429 % 2143861251406875 = 152695143603429 := by
    apply val_ret 2143861251406875 353637900 152695143603429 true 731435015185876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 151524455 (152695143603429, 0) = (770620191697114, 1) := by
    exact sj28_13_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 858800255 353637900 151524455 0 152695143603429 0 (770620191697114, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj28_14_0 : run 2143861251406875 false 250000000 (2012545412393429, 0) = (2030553376000304, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj28_14_1 : run 2143861251406875 false 250000000 (2030553376000304, 0) = (1785331310168429, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj28_14_2 : run 2143861251406875 false 250000000 (1785331310168429, 0) = (935209778018429, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj28_14_3 : run 2143861251406875 false 108800255 (935209778018429, 1) = (1079319229724647, 0) := by
  rw [← smallRun_eq 2143861251406875 false 108800255 24]
  decide +kernel

private theorem tj28_14 : fullWord 2143861251406875 858800255 (2012545412393429, 0) (false, 7744654310169576799) = (2018681464433852, 1) := by
  have ht : val false 1768189500 2012545412393429 % 2143861251406875 = 2012545412393429 := by
    apply val_ret 2143861251406875 1768189500 2012545412393429 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 858800255 (2012545412393429, 0) = (1079319229724647, 0) := by
    exact (joinRun 2143861251406875 false 858800255 750000000 108800255 (2012545412393429, 0) (935209778018429, 1) (1079319229724647, 0) (by decide) (by decide) (joinRun 2143861251406875 false 750000000 500000000 250000000 (2012545412393429, 0) (1785331310168429, 0) (935209778018429, 1) (by decide) (by decide) (joinRun 2143861251406875 false 500000000 250000000 250000000 (2012545412393429, 0) (2030553376000304, 0) (1785331310168429, 0) (by decide) (by decide) sj28_14_0 sj28_14_1) sj28_14_2) sj28_14_3)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 858800255 1768189500 858800255 0 2012545412393429 0 (1079319229724647, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj28_15_0 : run 2143861251406875 true 250000000 (473675519866703, 0) = (880644081873578, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj28_15_1 : run 2143861251406875 true 69992745 (880644081873578, 1) = (2018681464433852, 1) := by
  rw [← smallRun_eq 2143861251406875 true 69992745 24]
  decide +kernel

private theorem tj28_15 : fullWord 2143861251406875 858800255 (2018681464433852, 1) (true, 1237940010345796877563676464) = (933431205564936, 0) := by
  have ht : val true 589396500 473675519866703 % 2143861251406875 = 473675519866703 := by
    apply val_ret 2143861251406875 589396500 473675519866703 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 319992745 (473675519866703, 0) = (2018681464433852, 1) := by
    exact (joinRun 2143861251406875 true 319992745 250000000 69992745 (473675519866703, 0) (880644081873578, 1) (2018681464433852, 1) (by decide) (by decide) sj28_15_0 sj28_15_1)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 858800255 589396500 319992745 0 473675519866703 0 (2018681464433852, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj28_16_0 : run 2143861251406875 false 72938255 (933431205564936, 0) = (1113666582833298, 1) := by
  rw [← smallRun_eq 2143861251406875 false 72938255 24]
  decide +kernel

private theorem tj28_16 : fullWord 2143861251406875 858800255 (933431205564936, 0) (false, 83637381699544802975) = (444626098554977, 0) := by
  have ht : val false 196465500 933431205564936 % 2143861251406875 = 933431205564936 := by
    apply val_ret 2143861251406875 196465500 933431205564936 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 72938255 (933431205564936, 0) = (1113666582833298, 1) := by
    exact sj28_16_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 858800255 196465500 72938255 0 933431205564936 0 (1113666582833298, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj28_17_0 : run 2143861251406875 true 72938255 (444626098554977, 0) = (455770860033203, 0) := by
  rw [← smallRun_eq 2143861251406875 true 72938255 24]
  decide +kernel

private theorem tj28_17 : fullWord 2143861251406875 858800255 (444626098554977, 0) (true, 1237939857620400754202048128) = (877889157818850, 1) := by
  have ht : val true 130977000 444626098554977 % 2143861251406875 = 444626098554977 := by
    apply val_ret 2143861251406875 130977000 444626098554977 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 72938255 (444626098554977, 0) = (455770860033203, 0) := by
    exact sj28_17_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 858800255 130977000 72938255 0 444626098554977 0 (455770860033203, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj28_18_0 : run 2143861251406875 false 408865 (432205208191800, 1) = (877889157818850, 1) := by
  rw [← smallRun_eq 2143861251406875 false 408865 16]
  decide +kernel

private theorem tj28_18 : fullWord 2143861251406875 858800255 (877889157818850, 1) (false, 284093315901811468799) = (1780854350995124, 1) := by
  have ht : val false 1746360 432205208191800 % 2143861251406875 = 432205208191800 := by
    apply val_ret 2143861251406875 1746360 432205208191800 false 1714030304211226 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 408865 (432205208191800, 1) = (877889157818850, 1) := by
    exact sj28_18_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 858800255 1746360 408865 0 432205208191800 1 (877889157818850, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj28_19_0 : run 2143861251406875 true 76225 (508397811673499, 1) = (1780854350995124, 1) := by
  rw [← smallRun_eq 2143861251406875 true 76225 14]
  decide +kernel

private theorem tj28_19 : fullWord 2143861251406875 858800255 (1780854350995124, 1) (true, 1237939740653477411682740224) = (1946274513868125, 1) := by
  have ht : val true 83160 508397811673499 % 2143861251406875 = 508397811673499 := by
    apply val_ret 2143861251406875 83160 508397811673499 true 1612949955967351 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 76225 (508397811673499, 1) = (1780854350995124, 1) := by
    exact sj28_19_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 858800255 83160 76225 0 508397811673499 1 (1780854350995124, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj28_20_0 : run 2143861251406875 false 2975 (1946274513868125, 1) = (21501586181250, 1) := by
  rw [← smallRun_eq 2143861251406875 false 2975 9]
  decide +kernel

private theorem tj28_20 : fullWord 2143861251406875 858800255 (1946274513868125, 1) (false, 186244810780170239999) = (1559171819204999, 1) := by
  have ht : val false 3960 1946274513868125 % 2143861251406875 = 1946274513868125 := by
    apply val_ret 2143861251406875 3960 1946274513868125 false 54120778311601 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 2975 (1946274513868125, 1) = (21501586181250, 1) := by
    exact sj28_20_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 858800255 3960 2975 0 1946274513868125 1 (21501586181250, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj28_21_0 : run 2143861251406875 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
  rw [← smallRun_eq 2143861251406875 true 5 0]
  decide +kernel

private theorem tj28_21 : fullWord 2143861251406875 858800255 (1559171819204999, 1) (true, 1237939988194438103189684224) = (0, 0) := by
  have ht : val true 10 584689432201874 % 2143861251406875 = 584689432201874 := by
    apply val_ret 2143861251406875 10 584689432201874 true 1024 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
    exact sj28_21_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 858800255 10 5 0 584689432201874 0 (1559171819204999, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj28_22_0 : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq 2143861251406875 false 1 0]
  decide +kernel

private theorem tj28_22 : fullWord 2143861251406875 858800255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % 2143861251406875 = 0 := by
    apply val_ret 2143861251406875 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
    exact sj28_22_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 858800255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c28 : wt ((2^858800345).descFactorial 22/2143861251406875)%2=0 := by
  have hf := falling22 (2^(858800345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 858800345-90+90=858800345 by decide] at hf
  rw [← fullEval 2143861251406875 22 858800345 word22 (by decide) (by decide) (by dsimp only [word22]; decide) hf]
  rw [show 858800345-90=858800255 by decide]
  simp only [word22, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj28_0, tj28_1, tj28_2, tj28_3, tj28_4, tj28_5, tj28_6, tj28_7, tj28_8, tj28_9, tj28_10, tj28_11, tj28_12, tj28_13, tj28_14, tj28_15, tj28_16, tj28_17, tj28_18, tj28_19, tj28_20, tj28_21, tj28_22]

private theorem sj49_0_0 : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq 2143861251406875 false 1 0]
  decide +kernel

private theorem tj49_0 : fullWord 2143861251406875 1501778255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % 2143861251406875 = 0 := by
    apply val_ret 2143861251406875 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
    exact sj49_0_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 1501778255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj49_1_0 : run 2143861251406875 true 250000000 (0, 0) = (1060286469556875, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj49_1_1 : run 2143861251406875 true 250000000 (1060286469556875, 0) = (306139762025625, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj49_1_2 : run 2143861251406875 true 250000000 (306139762025625, 0) = (574816136895000, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj49_1_3 : run 2143861251406875 true 250000000 (574816136895000, 1) = (722764633655625, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj49_1_4 : run 2143861251406875 true 250000000 (722764633655625, 0) = (2082900355758750, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj49_1_5 : run 2143861251406875 true 250000000 (2082900355758750, 1) = (517929848060625, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj49_1_6 : run 2143861251406875 true 1778255 (517929848060625, 1) = (694776884814967, 0) := by
  rw [← smallRun_eq 2143861251406875 true 1778255 18]
  decide +kernel

private theorem tj49_1 : fullWord 2143861251406875 1501778255 (0, 0) (true, 1237940039285380274899123993) = (2141396504547101, 0) := by
  have ht : val true 3536379000 0 % 2143861251406875 = 0 := by
    apply val_ret 2143861251406875 3536379000 0 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 1501778255 (0, 0) = (694776884814967, 0) := by
    exact (joinRun 2143861251406875 true 1501778255 1500000000 1778255 (0, 0) (517929848060625, 1) (694776884814967, 0) (by decide) (by decide) (joinRun 2143861251406875 true 1500000000 1250000000 250000000 (0, 0) (2082900355758750, 1) (517929848060625, 1) (by decide) (by decide) (joinRun 2143861251406875 true 1250000000 1000000000 250000000 (0, 0) (722764633655625, 0) (2082900355758750, 1) (by decide) (by decide) (joinRun 2143861251406875 true 1000000000 750000000 250000000 (0, 0) (574816136895000, 1) (722764633655625, 0) (by decide) (by decide) (joinRun 2143861251406875 true 750000000 500000000 250000000 (0, 0) (306139762025625, 0) (574816136895000, 1) (by decide) (by decide) (joinRun 2143861251406875 true 500000000 250000000 250000000 (0, 0) (1060286469556875, 0) (306139762025625, 0) (by decide) (by decide) sj49_1_0 sj49_1_1) sj49_1_2) sj49_1_3) sj49_1_4) sj49_1_5) sj49_1_6)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 1501778255 3536379000 1501778255 0 0 0 (694776884814967, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj49_2_0 : run 2143861251406875 false 250000000 (2141396504547101, 0) = (1141243221070226, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj49_2_1 : run 2143861251406875 false 250000000 (1141243221070226, 1) = (406142884288976, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj49_2_2 : run 2143861251406875 false 250000000 (406142884288976, 0) = (708383894768351, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj49_2_3 : run 2143861251406875 false 250000000 (708383894768351, 0) = (1145112535894601, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj49_2_4 : run 2143861251406875 false 250000000 (1145112535894601, 1) = (1464002530257101, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj49_2_5 : run 2143861251406875 false 250000000 (1464002530257101, 0) = (2069442257807726, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj49_2_6 : run 2143861251406875 false 1778255 (2069442257807726, 0) = (765455745626518, 1) := by
  rw [← smallRun_eq 2143861251406875 false 1778255 18]
  decide +kernel

private theorem tj49_2 : fullWord 2143861251406875 1501778255 (2141396504547101, 0) (false, 25024) = (1318399977563306, 1) := by
  have ht : val false 3536379000 2141396504547101 % 2143861251406875 = 2141396504547101 := by
    apply val_ret 2143861251406875 3536379000 2141396504547101 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1501778255 (2141396504547101, 0) = (765455745626518, 1) := by
    exact (joinRun 2143861251406875 false 1501778255 1500000000 1778255 (2141396504547101, 0) (2069442257807726, 0) (765455745626518, 1) (by decide) (by decide) (joinRun 2143861251406875 false 1500000000 1250000000 250000000 (2141396504547101, 0) (1464002530257101, 0) (2069442257807726, 0) (by decide) (by decide) (joinRun 2143861251406875 false 1250000000 1000000000 250000000 (2141396504547101, 0) (1145112535894601, 1) (1464002530257101, 0) (by decide) (by decide) (joinRun 2143861251406875 false 1000000000 750000000 250000000 (2141396504547101, 0) (708383894768351, 0) (1145112535894601, 1) (by decide) (by decide) (joinRun 2143861251406875 false 750000000 500000000 250000000 (2141396504547101, 0) (406142884288976, 0) (708383894768351, 0) (by decide) (by decide) (joinRun 2143861251406875 false 500000000 250000000 250000000 (2141396504547101, 0) (1141243221070226, 1) (406142884288976, 0) (by decide) (by decide) sj49_2_0 sj49_2_1) sj49_2_2) sj49_2_3) sj49_2_4) sj49_2_5) sj49_2_6)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 1501778255 3536379000 1501778255 0 2141396504547101 0 (765455745626518, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj49_3_0 : run 2143861251406875 true 69945745 (714707148182300, 1) = (1318399977563306, 1) := by
  rw [← smallRun_eq 2143861251406875 true 69945745 24]
  decide +kernel

private theorem tj49_3 : fullWord 2143861251406875 1501778255 (1318399977563306, 1) (true, 1237940039285380274897434459) = (1020198419924034, 1) := by
  have ht : val true 130977000 714707148182300 % 2143861251406875 = 714707148182300 := by
    apply val_ret 2143861251406875 130977000 714707148182300 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 69945745 (714707148182300, 1) = (1318399977563306, 1) := by
    exact sj49_3_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 1501778255 130977000 69945745 0 714707148182300 1 (1318399977563306, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj49_4_0 : run 2143861251406875 false 250000000 (1173040522720287, 0) = (1046567021459037, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj49_4_1 : run 2143861251406875 false 250000000 (1046567021459037, 1) = (1122365135010912, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj49_4_2 : run 2143861251406875 false 250000000 (1122365135010912, 0) = (1501116934508412, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj49_4_3 : run 2143861251406875 false 105807745 (1501116934508412, 0) = (1020198419924034, 1) := by
  rw [← smallRun_eq 2143861251406875 false 105807745 24]
  decide +kernel

private theorem tj49_4 : fullWord 2143861251406875 1501778255 (1020198419924034, 1) (false, 79721795) = (1987392601278458, 0) := by
  have ht : val false 1178793000 1173040522720287 % 2143861251406875 = 1173040522720287 := by
    apply val_ret 2143861251406875 1178793000 1173040522720287 false 1429240834271251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 855807745 (1173040522720287, 0) = (1020198419924034, 1) := by
    exact (joinRun 2143861251406875 false 855807745 750000000 105807745 (1173040522720287, 0) (1501116934508412, 0) (1020198419924034, 1) (by decide) (by decide) (joinRun 2143861251406875 false 750000000 500000000 250000000 (1173040522720287, 0) (1122365135010912, 0) (1501116934508412, 0) (by decide) (by decide) (joinRun 2143861251406875 false 500000000 250000000 250000000 (1173040522720287, 0) (1046567021459037, 1) (1122365135010912, 0) (by decide) (by decide) sj49_4_0 sj49_4_1) sj49_4_2) sj49_4_3)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 1501778255 1178793000 855807745 0 1173040522720287 0 (1020198419924034, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj49_5_0 : run 2143861251406875 true 69945745 (1772567997620561, 0) = (1987392601278458, 0) := by
  rw [← smallRun_eq 2143861251406875 true 69945745 24]
  decide +kernel

private theorem tj49_5 : fullWord 2143861251406875 1501778255 (1987392601278458, 0) (true, 1237940039285380272106956538) = (864549203789952, 1) := by
  have ht : val true 196465500 1772567997620561 % 2143861251406875 = 1772567997620561 := by
    apply val_ret 2143861251406875 196465500 1772567997620561 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 69945745 (1772567997620561, 0) = (1987392601278458, 0) := by
    exact sj49_5_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 1501778255 196465500 69945745 0 1772567997620561 0 (1987392601278458, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj49_6_0 : run 2143861251406875 false 69945745 (1623643413792786, 0) = (864549203789952, 1) := by
  rw [← smallRun_eq 2143861251406875 false 69945745 24]
  decide +kernel

private theorem tj49_6 : fullWord 2143861251406875 1501778255 (864549203789952, 1) (false, 75289668849) = (446298764785038, 1) := by
  have ht : val false 196465500 1623643413792786 % 2143861251406875 = 1623643413792786 := by
    apply val_ret 2143861251406875 196465500 1623643413792786 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 69945745 (1623643413792786, 0) = (864549203789952, 1) := by
    exact sj49_6_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 1501778255 196465500 69945745 0 1623643413792786 0 (864549203789952, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj49_7_0 : run 2143861251406875 true 250000000 (446298764785038, 1) = (1344058508132538, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj49_7_1 : run 2143861251406875 true 250000000 (1344058508132538, 0) = (618429896897538, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj49_7_2 : run 2143861251406875 true 250000000 (618429896897538, 0) = (1643322032850663, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj49_7_3 : run 2143861251406875 true 250000000 (1643322032850663, 1) = (745226545028163, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj49_7_4 : run 2143861251406875 true 250000000 (745226545028163, 1) = (1555690840266288, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj49_7_5 : run 2143861251406875 true 250000000 (1555690840266288, 1) = (245078504293788, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj49_7_6 : run 2143861251406875 true 1778255 (245078504293788, 0) = (1673092084878751, 0) := by
  rw [← smallRun_eq 2143861251406875 true 1778255 18]
  decide +kernel

private theorem tj49_7 : fullWord 2143861251406875 1501778255 (446298764785038, 1) (true, 1237940039285378675180735494) = (851500817665343, 0) := by
  have ht : val true 1768189500 446298764785038 % 2143861251406875 = 446298764785038 := by
    apply val_ret 2143861251406875 1768189500 446298764785038 true 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 1501778255 (446298764785038, 1) = (1673092084878751, 0) := by
    exact (joinRun 2143861251406875 true 1501778255 1500000000 1778255 (446298764785038, 1) (245078504293788, 0) (1673092084878751, 0) (by decide) (by decide) (joinRun 2143861251406875 true 1500000000 1250000000 250000000 (446298764785038, 1) (1555690840266288, 1) (245078504293788, 0) (by decide) (by decide) (joinRun 2143861251406875 true 1250000000 1000000000 250000000 (446298764785038, 1) (745226545028163, 1) (1555690840266288, 1) (by decide) (by decide) (joinRun 2143861251406875 true 1000000000 750000000 250000000 (446298764785038, 1) (1643322032850663, 1) (745226545028163, 1) (by decide) (by decide) (joinRun 2143861251406875 true 750000000 500000000 250000000 (446298764785038, 1) (618429896897538, 0) (1643322032850663, 1) (by decide) (by decide) (joinRun 2143861251406875 true 500000000 250000000 250000000 (446298764785038, 1) (1344058508132538, 0) (618429896897538, 0) (by decide) (by decide) sj49_7_0 sj49_7_1) sj49_7_2) sj49_7_3) sj49_7_4) sj49_7_5) sj49_7_6)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 1501778255 1768189500 1501778255 0 446298764785038 1 (1673092084878751, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj49_8_0 : run 2143861251406875 false 250000000 (851500817665343, 0) = (1623858439319093, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj49_8_1 : run 2143861251406875 false 250000000 (1623858439319093, 1) = (1399290501865343, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj49_8_2 : run 2143861251406875 false 250000000 (1399290501865343, 1) = (763778129487218, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj49_8_3 : run 2143861251406875 false 250000000 (763778129487218, 0) = (1070774713124093, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj49_8_4 : run 2143861251406875 false 250000000 (1070774713124093, 0) = (1424636366159093, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj49_8_5 : run 2143861251406875 false 250000000 (1424636366159093, 0) = (973432525688468, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj49_8_6 : run 2143861251406875 false 1778255 (973432525688468, 1) = (1212564303506524, 1) := by
  rw [← smallRun_eq 2143861251406875 false 1778255 18]
  decide +kernel

private theorem tj49_8 : fullWord 2143861251406875 1501778255 (851500817665343, 0) (false, 27188611869880) = (758629623502256, 0) := by
  have ht : val false 1768189500 851500817665343 % 2143861251406875 = 851500817665343 := by
    apply val_ret 2143861251406875 1768189500 851500817665343 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1501778255 (851500817665343, 0) = (1212564303506524, 1) := by
    exact (joinRun 2143861251406875 false 1501778255 1500000000 1778255 (851500817665343, 0) (973432525688468, 1) (1212564303506524, 1) (by decide) (by decide) (joinRun 2143861251406875 false 1500000000 1250000000 250000000 (851500817665343, 0) (1424636366159093, 0) (973432525688468, 1) (by decide) (by decide) (joinRun 2143861251406875 false 1250000000 1000000000 250000000 (851500817665343, 0) (1070774713124093, 0) (1424636366159093, 0) (by decide) (by decide) (joinRun 2143861251406875 false 1000000000 750000000 250000000 (851500817665343, 0) (763778129487218, 0) (1070774713124093, 0) (by decide) (by decide) (joinRun 2143861251406875 false 750000000 500000000 250000000 (851500817665343, 0) (1399290501865343, 1) (763778129487218, 0) (by decide) (by decide) (joinRun 2143861251406875 false 500000000 250000000 250000000 (851500817665343, 0) (1623858439319093, 1) (1399290501865343, 1) (by decide) (by decide) sj49_8_0 sj49_8_1) sj49_8_2) sj49_8_3) sj49_8_4) sj49_8_5) sj49_8_6)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 1501778255 1768189500 1501778255 0 851500817665343 0 (1212564303506524, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj49_9_0 : run 2143861251406875 true 250000000 (758629623502256, 0) = (890546182383506, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj49_9_1 : run 2143861251406875 true 72985255 (890546182383506, 1) = (1994170509774650, 0) := by
  rw [← smallRun_eq 2143861251406875 true 72985255 24]
  decide +kernel

private theorem tj49_9 : fullWord 2143861251406875 1501778255 (758629623502256, 0) (true, 1237940039285007173899321693) = (1479926839601418, 1) := by
  have ht : val true 589396500 758629623502256 % 2143861251406875 = 758629623502256 := by
    apply val_ret 2143861251406875 589396500 758629623502256 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 322985255 (758629623502256, 0) = (1994170509774650, 0) := by
    exact (joinRun 2143861251406875 true 322985255 250000000 72985255 (758629623502256, 0) (890546182383506, 1) (1994170509774650, 0) (by decide) (by decide) sj49_9_0 sj49_9_1)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 1501778255 589396500 322985255 0 758629623502256 0 (1994170509774650, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj49_10_0 : run 2143861251406875 false 250000000 (1479926839601418, 1) = (190651260313293, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj49_10_1 : run 2143861251406875 false 72985255 (190651260313293, 1) = (816371447741499, 0) := by
  rw [← smallRun_eq 2143861251406875 false 72985255 24]
  decide +kernel

private theorem tj49_10 : fullWord 2143861251406875 1501778255 (1479926839601418, 1) (false, 4154823851430524) = (1876693724784800, 0) := by
  have ht : val false 589396500 1479926839601418 % 2143861251406875 = 1479926839601418 := by
    apply val_ret 2143861251406875 589396500 1479926839601418 false 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 322985255 (1479926839601418, 1) = (816371447741499, 0) := by
    exact (joinRun 2143861251406875 false 322985255 250000000 72985255 (1479926839601418, 1) (190651260313293, 1) (816371447741499, 0) (by decide) (by decide) sj49_10_0 sj49_10_1)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 1501778255 589396500 322985255 0 1479926839601418 1 (816371447741499, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj49_11_0 : run 2143861251406875 true 69945745 (37389936820742, 1) = (1876693724784800, 0) := by
  rw [← smallRun_eq 2143861251406875 true 69945745 24]
  decide +kernel

private theorem tj49_11 : fullWord 2143861251406875 1501778255 (1876693724784800, 0) (true, 1237940039247779739812264479) = (1839868805204937, 0) := by
  have ht : val true 196465500 37389936820742 % 2143861251406875 = 37389936820742 := by
    apply val_ret 2143861251406875 196465500 37389936820742 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 69945745 (37389936820742, 1) = (1876693724784800, 0) := by
    exact sj49_11_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 1501778255 196465500 69945745 0 37389936820742 1 (1876693724784800, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj49_12_0 : run 2143861251406875 false 69945745 (792435412577016, 0) = (1839868805204937, 0) := by
  rw [← smallRun_eq 2143861251406875 false 69945745 24]
  decide +kernel

private theorem tj49_12 : fullWord 2143861251406875 1501778255 (1839868805204937, 0) (false, 276019109275035345) = (1127177530606554, 1) := by
  have ht : val false 196465500 792435412577016 % 2143861251406875 = 792435412577016 := by
    apply val_ret 2143861251406875 196465500 792435412577016 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 69945745 (792435412577016, 0) = (1839868805204937, 0) := by
    exact sj49_12_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 1501778255 196465500 69945745 0 792435412577016 0 (1839868805204937, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj49_13_0 : run 2143861251406875 true 87226655 (1127177530606554, 1) = (185930759495239, 1) := by
  rw [← smallRun_eq 2143861251406875 true 87226655 24]
  decide +kernel

private theorem tj49_13 : fullWord 2143861251406875 1501778255 (1127177530606554, 1) (true, 1237940037650399577652540768) = (1427855980191554, 0) := by
  have ht : val true 353637900 1127177530606554 % 2143861251406875 = 1127177530606554 := by
    apply val_ret 2143861251406875 353637900 1127177530606554 true 731435015185876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 87226655 (1127177530606554, 1) = (185930759495239, 1) := by
    exact sj49_13_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 1501778255 353637900 87226655 0 1127177530606554 1 (185930759495239, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj49_14_0 : run 2143861251406875 false 250000000 (1427855980191554, 0) = (1445863943798429, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj49_14_1 : run 2143861251406875 false 250000000 (1445863943798429, 1) = (1200641877966554, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj49_14_2 : run 2143861251406875 false 250000000 (1200641877966554, 0) = (350520345816554, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj49_14_3 : run 2143861251406875 false 250000000 (350520345816554, 1) = (1145250353646554, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj49_14_4 : run 2143861251406875 false 250000000 (1145250353646554, 0) = (597944620304054, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj49_14_5 : run 2143861251406875 false 250000000 (597944620304054, 1) = (486175424125304, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj49_14_6 : run 2143861251406875 false 1778255 (486175424125304, 0) = (1274215707125272, 0) := by
  rw [← smallRun_eq 2143861251406875 false 1778255 18]
  decide +kernel

private theorem tj49_14 : fullWord 2143861251406875 1501778255 (1427855980191554, 0) (false, 7744654310169576799) = (69716690427602, 1) := by
  have ht : val false 1768189500 1427855980191554 % 2143861251406875 = 1427855980191554 := by
    apply val_ret 2143861251406875 1768189500 1427855980191554 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1501778255 (1427855980191554, 0) = (1274215707125272, 0) := by
    exact (joinRun 2143861251406875 false 1501778255 1500000000 1778255 (1427855980191554, 0) (486175424125304, 0) (1274215707125272, 0) (by decide) (by decide) (joinRun 2143861251406875 false 1500000000 1250000000 250000000 (1427855980191554, 0) (597944620304054, 1) (486175424125304, 0) (by decide) (by decide) (joinRun 2143861251406875 false 1250000000 1000000000 250000000 (1427855980191554, 0) (1145250353646554, 0) (597944620304054, 1) (by decide) (by decide) (joinRun 2143861251406875 false 1000000000 750000000 250000000 (1427855980191554, 0) (350520345816554, 1) (1145250353646554, 0) (by decide) (by decide) (joinRun 2143861251406875 false 750000000 500000000 250000000 (1427855980191554, 0) (1200641877966554, 0) (350520345816554, 1) (by decide) (by decide) (joinRun 2143861251406875 false 500000000 250000000 250000000 (1427855980191554, 0) (1445863943798429, 1) (1200641877966554, 0) (by decide) (by decide) sj49_14_0 sj49_14_1) sj49_14_2) sj49_14_3) sj49_14_4) sj49_14_5) sj49_14_6)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 1501778255 1768189500 1501778255 0 1427855980191554 0 (1274215707125272, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj49_15_0 : run 2143861251406875 true 250000000 (69716690427602, 1) = (1172152427969477, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj49_15_1 : run 2143861251406875 true 72985255 (1172152427969477, 0) = (668571997267328, 1) := by
  rw [← smallRun_eq 2143861251406875 true 72985255 24]
  decide +kernel

private theorem tj49_15 : fullWord 2143861251406875 1501778255 (69716690427602, 1) (true, 1237940010345796877563676464) = (1128327682965561, 0) := by
  have ht : val true 589396500 69716690427602 % 2143861251406875 = 69716690427602 := by
    apply val_ret 2143861251406875 589396500 69716690427602 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 322985255 (69716690427602, 1) = (668571997267328, 1) := by
    exact (joinRun 2143861251406875 true 322985255 250000000 72985255 (69716690427602, 1) (1172152427969477, 0) (668571997267328, 1) (by decide) (by decide) sj49_15_0 sj49_15_1)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 1501778255 589396500 322985255 0 69716690427602 1 (668571997267328, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj49_16_0 : run 2143861251406875 false 69945745 (528977150631423, 0) = (1128327682965561, 0) := by
  rw [← smallRun_eq 2143861251406875 false 69945745 24]
  decide +kernel

private theorem tj49_16 : fullWord 2143861251406875 1501778255 (1128327682965561, 0) (false, 83637381699544802975) = (2003797917759977, 1) := by
  have ht : val false 196465500 528977150631423 % 2143861251406875 = 528977150631423 := by
    apply val_ret 2143861251406875 196465500 528977150631423 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 69945745 (528977150631423, 0) = (1128327682965561, 0) := by
    exact sj49_16_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 1501778255 196465500 69945745 0 528977150631423 0 (1128327682965561, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj49_17_0 : run 2143861251406875 true 69945745 (1430253247036328, 0) = (2003797917759977, 1) := by
  rw [← smallRun_eq 2143861251406875 true 69945745 24]
  decide +kernel

private theorem tj49_17 : fullWord 2143861251406875 1501778255 (2003797917759977, 1) (true, 1237939857620400754202048128) = (1852371544821975, 1) := by
  have ht : val true 130977000 1430253247036328 % 2143861251406875 = 1430253247036328 := by
    apply val_ret 2143861251406875 130977000 1430253247036328 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 69945745 (1430253247036328, 0) = (2003797917759977, 1) := by
    exact sj49_17_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 1501778255 130977000 69945745 0 1430253247036328 0 (2003797917759977, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj49_18_0 : run 2143861251406875 false 91345 (1211791117794300, 1) = (1852371544821975, 1) := by
  rw [← smallRun_eq 2143861251406875 false 91345 14]
  decide +kernel

private theorem tj49_18 : fullWord 2143861251406875 1501778255 (1852371544821975, 1) (false, 284093315901811468799) = (416579009190749, 1) := by
  have ht : val false 1746360 1211791117794300 % 2143861251406875 = 1211791117794300 := by
    apply val_ret 2143861251406875 1746360 1211791117794300 false 1714030304211226 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 91345 (1211791117794300, 1) = (1852371544821975, 1) := by
    exact sj49_18_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 1501778255 1746360 91345 0 1211791117794300 1 (1852371544821975, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj49_19_0 : run 2143861251406875 true 74975 (416579009190749, 1) = (118604856872249, 1) := by
  rw [← smallRun_eq 2143861251406875 true 74975 14]
  decide +kernel

private theorem tj49_19 : fullWord 2143861251406875 1501778255 (416579009190749, 1) (true, 1237939740653477411682740224) = (1556481559066875, 1) := by
  have ht : val true 83160 416579009190749 % 2143861251406875 = 416579009190749 := by
    apply val_ret 2143861251406875 83160 416579009190749 true 1612949955967351 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 74975 (416579009190749, 1) = (118604856872249, 1) := by
    exact sj49_19_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 1501778255 83160 74975 0 416579009190749 1 (118604856872249, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj49_20_0 : run 2143861251406875 false 3695 (1556481559066875, 1) = (21501586181250, 1) := by
  rw [← smallRun_eq 2143861251406875 false 3695 9]
  decide +kernel

private theorem tj49_20 : fullWord 2143861251406875 1501778255 (1556481559066875, 1) (false, 186244810780170239999) = (1559171819204999, 1) := by
  have ht : val false 3960 1556481559066875 % 2143861251406875 = 1556481559066875 := by
    apply val_ret 2143861251406875 3960 1556481559066875 false 54120778311601 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 3695 (1556481559066875, 1) = (21501586181250, 1) := by
    exact sj49_20_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 1501778255 3960 3695 0 1556481559066875 1 (21501586181250, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj49_21_0 : run 2143861251406875 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
  rw [← smallRun_eq 2143861251406875 true 5 0]
  decide +kernel

private theorem tj49_21 : fullWord 2143861251406875 1501778255 (1559171819204999, 1) (true, 1237939988194438103189684224) = (0, 0) := by
  have ht : val true 10 584689432201874 % 2143861251406875 = 584689432201874 := by
    apply val_ret 2143861251406875 10 584689432201874 true 1024 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
    exact sj49_21_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 1501778255 10 5 0 584689432201874 0 (1559171819204999, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj49_22_0 : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq 2143861251406875 false 1 0]
  decide +kernel

private theorem tj49_22 : fullWord 2143861251406875 1501778255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % 2143861251406875 = 0 := by
    apply val_ret 2143861251406875 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
    exact sj49_22_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 1501778255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c49 : wt ((2^1501778345).descFactorial 22/2143861251406875)%2=0 := by
  have hf := falling22 (2^(1501778345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 1501778345-90+90=1501778345 by decide] at hf
  rw [← fullEval 2143861251406875 22 1501778345 word22 (by decide) (by decide) (by dsimp only [word22]; decide) hf]
  rw [show 1501778345-90=1501778255 by decide]
  simp only [word22, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj49_0, tj49_1, tj49_2, tj49_3, tj49_4, tj49_5, tj49_6, tj49_7, tj49_8, tj49_9, tj49_10, tj49_11, tj49_12, tj49_13, tj49_14, tj49_15, tj49_16, tj49_17, tj49_18, tj49_19, tj49_20, tj49_21, tj49_22]

private theorem sj112_0_0 : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq 2143861251406875 false 1 0]
  decide +kernel

private theorem tj112_0 : fullWord 2143861251406875 3430712255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % 2143861251406875 = 0 := by
    apply val_ret 2143861251406875 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
    exact sj112_0_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 3430712255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj112_1_0 : run 2143861251406875 true 250000000 (0, 0) = (1060286469556875, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj112_1_1 : run 2143861251406875 true 250000000 (1060286469556875, 0) = (306139762025625, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj112_1_2 : run 2143861251406875 true 250000000 (306139762025625, 0) = (574816136895000, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj112_1_3 : run 2143861251406875 true 250000000 (574816136895000, 1) = (722764633655625, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj112_1_4 : run 2143861251406875 true 250000000 (722764633655625, 0) = (2082900355758750, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj112_1_5 : run 2143861251406875 true 250000000 (2082900355758750, 1) = (517929848060625, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj112_1_6 : run 2143861251406875 true 250000000 (517929848060625, 1) = (286868892750000, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj112_1_7 : run 2143861251406875 true 250000000 (286868892750000, 0) = (1036137506126250, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj112_1_8 : run 2143861251406875 true 250000000 (1036137506126250, 1) = (1601265442651875, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj112_1_9 : run 2143861251406875 true 250000000 (1601265442651875, 0) = (195580324128750, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj112_1_10 : run 2143861251406875 true 250000000 (195580324128750, 0) = (492388359560625, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj112_1_11 : run 2143861251406875 true 250000000 (492388359560625, 0) = (368734704463125, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj112_1_12 : run 2143861251406875 true 250000000 (368734704463125, 1) = (1192772812295625, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj112_1_13 : run 2143861251406875 true 180712255 (1192772812295625, 1) = (1669259271818092, 1) := by
  rw [← smallRun_eq 2143861251406875 true 180712255 25]
  decide +kernel

private theorem tj112_1 : fullWord 2143861251406875 3430712255 (0, 0) (true, 1237940039285380274899123993) = (972017640143351, 0) := by
  have ht : val true 3536379000 0 % 2143861251406875 = 0 := by
    apply val_ret 2143861251406875 3536379000 0 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 3430712255 (0, 0) = (1669259271818092, 1) := by
    exact (joinRun 2143861251406875 true 3430712255 3250000000 180712255 (0, 0) (1192772812295625, 1) (1669259271818092, 1) (by decide) (by decide) (joinRun 2143861251406875 true 3250000000 3000000000 250000000 (0, 0) (368734704463125, 1) (1192772812295625, 1) (by decide) (by decide) (joinRun 2143861251406875 true 3000000000 2750000000 250000000 (0, 0) (492388359560625, 0) (368734704463125, 1) (by decide) (by decide) (joinRun 2143861251406875 true 2750000000 2500000000 250000000 (0, 0) (195580324128750, 0) (492388359560625, 0) (by decide) (by decide) (joinRun 2143861251406875 true 2500000000 2250000000 250000000 (0, 0) (1601265442651875, 0) (195580324128750, 0) (by decide) (by decide) (joinRun 2143861251406875 true 2250000000 2000000000 250000000 (0, 0) (1036137506126250, 1) (1601265442651875, 0) (by decide) (by decide) (joinRun 2143861251406875 true 2000000000 1750000000 250000000 (0, 0) (286868892750000, 0) (1036137506126250, 1) (by decide) (by decide) (joinRun 2143861251406875 true 1750000000 1500000000 250000000 (0, 0) (517929848060625, 1) (286868892750000, 0) (by decide) (by decide) (joinRun 2143861251406875 true 1500000000 1250000000 250000000 (0, 0) (2082900355758750, 1) (517929848060625, 1) (by decide) (by decide) (joinRun 2143861251406875 true 1250000000 1000000000 250000000 (0, 0) (722764633655625, 0) (2082900355758750, 1) (by decide) (by decide) (joinRun 2143861251406875 true 1000000000 750000000 250000000 (0, 0) (574816136895000, 1) (722764633655625, 0) (by decide) (by decide) (joinRun 2143861251406875 true 750000000 500000000 250000000 (0, 0) (306139762025625, 0) (574816136895000, 1) (by decide) (by decide) (joinRun 2143861251406875 true 500000000 250000000 250000000 (0, 0) (1060286469556875, 0) (306139762025625, 0) (by decide) (by decide) sj112_1_0 sj112_1_1) sj112_1_2) sj112_1_3) sj112_1_4) sj112_1_5) sj112_1_6) sj112_1_7) sj112_1_8) sj112_1_9) sj112_1_10) sj112_1_11) sj112_1_12) sj112_1_13)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 3430712255 3536379000 3430712255 0 0 0 (1669259271818092, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj112_2_0 : run 2143861251406875 false 250000000 (972017640143351, 0) = (2115725608073351, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj112_2_1 : run 2143861251406875 false 250000000 (2115725608073351, 0) = (1380625271292101, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj112_2_2 : run 2143861251406875 false 250000000 (1380625271292101, 0) = (1682866281771476, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj112_2_3 : run 2143861251406875 false 250000000 (1682866281771476, 1) = (2119594922897726, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj112_2_4 : run 2143861251406875 false 250000000 (2119594922897726, 0) = (294623665853351, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj112_2_5 : run 2143861251406875 false 250000000 (294623665853351, 1) = (900063393403976, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj112_2_6 : run 2143861251406875 false 250000000 (900063393403976, 1) = (1690499653795226, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj112_2_7 : run 2143861251406875 false 250000000 (1690499653795226, 1) = (827380255843976, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj112_2_8 : run 2143861251406875 false 250000000 (827380255843976, 0) = (1891639186737101, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj112_2_9 : run 2143861251406875 false 250000000 (1891639186737101, 0) = (573516727986476, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj112_2_10 : run 2143861251406875 false 250000000 (573516727986476, 0) = (1307268334513976, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj112_2_11 : run 2143861251406875 false 250000000 (1307268334513976, 1) = (2095825733676476, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj112_2_12 : run 2143861251406875 false 250000000 (2095825733676476, 1) = (808030727706476, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj112_2_13 : run 2143861251406875 false 180712255 (808030727706476, 0) = (960352223027143, 0) := by
  rw [← smallRun_eq 2143861251406875 false 180712255 25]
  decide +kernel

private theorem tj112_2 : fullWord 2143861251406875 3430712255 (972017640143351, 0) (false, 25024) = (1513296454963931, 0) := by
  have ht : val false 3536379000 972017640143351 % 2143861251406875 = 972017640143351 := by
    apply val_ret 2143861251406875 3536379000 972017640143351 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 3430712255 (972017640143351, 0) = (960352223027143, 0) := by
    exact (joinRun 2143861251406875 false 3430712255 3250000000 180712255 (972017640143351, 0) (808030727706476, 0) (960352223027143, 0) (by decide) (by decide) (joinRun 2143861251406875 false 3250000000 3000000000 250000000 (972017640143351, 0) (2095825733676476, 1) (808030727706476, 0) (by decide) (by decide) (joinRun 2143861251406875 false 3000000000 2750000000 250000000 (972017640143351, 0) (1307268334513976, 1) (2095825733676476, 1) (by decide) (by decide) (joinRun 2143861251406875 false 2750000000 2500000000 250000000 (972017640143351, 0) (573516727986476, 0) (1307268334513976, 1) (by decide) (by decide) (joinRun 2143861251406875 false 2500000000 2250000000 250000000 (972017640143351, 0) (1891639186737101, 0) (573516727986476, 0) (by decide) (by decide) (joinRun 2143861251406875 false 2250000000 2000000000 250000000 (972017640143351, 0) (827380255843976, 0) (1891639186737101, 0) (by decide) (by decide) (joinRun 2143861251406875 false 2000000000 1750000000 250000000 (972017640143351, 0) (1690499653795226, 1) (827380255843976, 0) (by decide) (by decide) (joinRun 2143861251406875 false 1750000000 1500000000 250000000 (972017640143351, 0) (900063393403976, 1) (1690499653795226, 1) (by decide) (by decide) (joinRun 2143861251406875 false 1500000000 1250000000 250000000 (972017640143351, 0) (294623665853351, 1) (900063393403976, 1) (by decide) (by decide) (joinRun 2143861251406875 false 1250000000 1000000000 250000000 (972017640143351, 0) (2119594922897726, 0) (294623665853351, 1) (by decide) (by decide) (joinRun 2143861251406875 false 1000000000 750000000 250000000 (972017640143351, 0) (1682866281771476, 1) (2119594922897726, 0) (by decide) (by decide) (joinRun 2143861251406875 false 750000000 500000000 250000000 (972017640143351, 0) (1380625271292101, 0) (1682866281771476, 1) (by decide) (by decide) (joinRun 2143861251406875 false 500000000 250000000 250000000 (972017640143351, 0) (2115725608073351, 0) (1380625271292101, 0) (by decide) (by decide) sj112_2_0 sj112_2_1) sj112_2_2) sj112_2_3) sj112_2_4) sj112_2_5) sj112_2_6) sj112_2_7) sj112_2_8) sj112_2_9) sj112_2_10) sj112_2_11) sj112_2_12) sj112_2_13)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 3430712255 3536379000 3430712255 0 972017640143351 0 (960352223027143, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj112_3_0 : run 2143861251406875 true 25310255 (1513296454963931, 0) = (1494293057784800, 0) := by
  rw [← smallRun_eq 2143861251406875 true 25310255 22]
  decide +kernel

private theorem tj112_3 : fullWord 2143861251406875 3430712255 (1513296454963931, 0) (true, 1237940039285380274897434459) = (1799784329526534, 1) := by
  have ht : val true 130977000 1513296454963931 % 2143861251406875 = 1513296454963931 := by
    apply val_ret 2143861251406875 130977000 1513296454963931 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 25310255 (1513296454963931, 0) = (1494293057784800, 0) := by
    exact sj112_3_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 3430712255 130977000 25310255 0 1513296454963931 0 (1494293057784800, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj112_4_0 : run 2143861251406875 false 250000000 (1799784329526534, 1) = (594636404205909, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj112_4_1 : run 2143861251406875 false 250000000 (594636404205909, 0) = (1379802757874034, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj112_4_2 : run 2143861251406875 false 250000000 (1379802757874034, 1) = (308837577231534, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj112_4_3 : run 2143861251406875 false 250000000 (308837577231534, 1) = (597255894829659, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj112_4_4 : run 2143861251406875 false 73126255 (597255894829659, 1) = (1562833477521537, 1) := by
  rw [← smallRun_eq 2143861251406875 false 73126255 24]
  decide +kernel

private theorem tj112_4 : fullWord 2143861251406875 3430712255 (1799784329526534, 1) (false, 79721795) = (233324304672833, 1) := by
  have ht : val false 1178793000 1799784329526534 % 2143861251406875 = 1799784329526534 := by
    apply val_ret 2143861251406875 1178793000 1799784329526534 false 1429240834271251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1073126255 (1799784329526534, 1) = (1562833477521537, 1) := by
    exact (joinRun 2143861251406875 false 1073126255 1000000000 73126255 (1799784329526534, 1) (597255894829659, 1) (1562833477521537, 1) (by decide) (by decide) (joinRun 2143861251406875 false 1000000000 750000000 250000000 (1799784329526534, 1) (308837577231534, 1) (597255894829659, 1) (by decide) (by decide) (joinRun 2143861251406875 false 750000000 500000000 250000000 (1799784329526534, 1) (1379802757874034, 1) (308837577231534, 1) (by decide) (by decide) (joinRun 2143861251406875 false 500000000 250000000 250000000 (1799784329526534, 1) (594636404205909, 0) (1379802757874034, 1) (by decide) (by decide) sj112_4_0 sj112_4_1) sj112_4_2) sj112_4_3) sj112_4_4)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 3430712255 1178793000 1073126255 0 1799784329526534 1 (1562833477521537, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj112_5_0 : run 2143861251406875 true 105666745 (213396178415561, 1) = (233324304672833, 1) := by
  rw [← smallRun_eq 2143861251406875 true 105666745 24]
  decide +kernel

private theorem tj112_5 : fullWord 2143861251406875 3430712255 (233324304672833, 1) (true, 1237940039285380272106956538) = (1449238635991827, 1) := by
  have ht : val true 196465500 213396178415561 % 2143861251406875 = 213396178415561 := by
    apply val_ret 2143861251406875 196465500 213396178415561 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 105666745 (213396178415561, 1) = (233324304672833, 1) := by
    exact sj112_5_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 3430712255 196465500 105666745 0 213396178415561 1 (233324304672833, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj112_6_0 : run 2143861251406875 false 105666745 (64471594587786, 1) = (1449238635991827, 1) := by
  rw [← smallRun_eq 2143861251406875 false 105666745 24]
  decide +kernel

private theorem tj112_6 : fullWord 2143861251406875 3430712255 (1449238635991827, 1) (false, 75289668849) = (1030988196986913, 0) := by
  have ht : val false 196465500 64471594587786 % 2143861251406875 = 64471594587786 := by
    apply val_ret 2143861251406875 196465500 64471594587786 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 105666745 (64471594587786, 1) = (1449238635991827, 1) := by
    exact sj112_6_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 3430712255 196465500 105666745 0 64471594587786 1 (1449238635991827, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj112_7_0 : run 2143861251406875 true 105666745 (2062885039680001, 0) = (1030988196986913, 0) := by
  rw [← smallRun_eq 2143861251406875 true 105666745 24]
  decide +kernel

private theorem tj112_7 : fullWord 2143861251406875 3430712255 (1030988196986913, 0) (true, 1237940039285378675180735494) = (1241293772466593, 1) := by
  have ht : val true 1768189500 2062885039680001 % 2143861251406875 = 2062885039680001 := by
    apply val_ret 2143861251406875 1768189500 2062885039680001 true 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 105666745 (2062885039680001, 0) = (1030988196986913, 0) := by
    exact sj112_7_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 3430712255 1768189500 105666745 0 2062885039680001 0 (1030988196986913, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj112_8_0 : run 2143861251406875 false 105666745 (1992150213109024, 1) = (1241293772466593, 1) := by
  rw [← smallRun_eq 2143861251406875 false 105666745 24]
  decide +kernel

private theorem tj112_8 : fullWord 2143861251406875 3430712255 (1241293772466593, 1) (false, 27188611869880) = (1538215533104756, 1) := by
  have ht : val false 1768189500 1992150213109024 % 2143861251406875 = 1992150213109024 := by
    apply val_ret 2143861251406875 1768189500 1992150213109024 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 105666745 (1992150213109024, 1) = (1241293772466593, 1) := by
    exact sj112_8_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 3430712255 1768189500 105666745 0 1992150213109024 1 (1241293772466593, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj112_9_0 : run 2143861251406875 true 105666745 (45205735768400, 0) = (1538215533104756, 1) := by
  rw [← smallRun_eq 2143861251406875 true 105666745 24]
  decide +kernel

private theorem tj112_9 : fullWord 2143861251406875 3430712255 (1538215533104756, 1) (true, 1237940039285007173899321693) = (1674823317002043, 1) := by
  have ht : val true 589396500 45205735768400 % 2143861251406875 = 45205735768400 := by
    apply val_ret 2143861251406875 589396500 45205735768400 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 105666745 (45205735768400, 0) = (1538215533104756, 1) := by
    exact sj112_9_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 3430712255 589396500 105666745 0 45205735768400 0 (1538215533104756, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj112_10_0 : run 2143861251406875 false 105666745 (1790853834744624, 1) = (1674823317002043, 1) := by
  rw [← smallRun_eq 2143861251406875 false 105666745 24]
  decide +kernel

private theorem tj112_10 : fullWord 2143861251406875 3430712255 (1674823317002043, 1) (false, 4154823851430524) = (707314860381050, 0) := by
  have ht : val false 589396500 1790853834744624 % 2143861251406875 = 1790853834744624 := by
    apply val_ret 2143861251406875 589396500 1790853834744624 false 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 105666745 (1790853834744624, 1) = (1674823317002043, 1) := by
    exact sj112_10_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 3430712255 589396500 105666745 0 1790853834744624 1 (1674823317002043, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj112_11_0 : run 2143861251406875 true 105666745 (232286414221367, 0) = (707314860381050, 0) := by
  rw [← smallRun_eq 2143861251406875 true 105666745 24]
  decide +kernel

private theorem tj112_11 : fullWord 2143861251406875 3430712255 (707314860381050, 0) (true, 1237940039247779739812264479) = (2034765282605562, 1) := by
  have ht : val true 196465500 232286414221367 % 2143861251406875 = 232286414221367 := by
    apply val_ret 2143861251406875 196465500 232286414221367 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 105666745 (232286414221367, 0) = (707314860381050, 0) := by
    exact sj112_11_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 3430712255 196465500 105666745 0 232286414221367 0 (707314860381050, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj112_12_0 : run 2143861251406875 false 105666745 (1572021322179516, 0) = (2034765282605562, 1) := by
  rw [← smallRun_eq 2143861251406875 false 105666745 24]
  decide +kernel

private theorem tj112_12 : fullWord 2143861251406875 3430712255 (2034765282605562, 1) (false, 276019109275035345) = (1906763440209054, 0) := by
  have ht : val false 196465500 1572021322179516 % 2143861251406875 = 1572021322179516 := by
    apply val_ret 2143861251406875 196465500 1572021322179516 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 105666745 (1572021322179516, 0) = (2034765282605562, 1) := by
    exact sj112_12_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 3430712255 196465500 105666745 0 1572021322179516 0 (2034765282605562, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj112_13_0 : run 2143861251406875 true 105666745 (575723714296489, 1) = (1906763440209054, 0) := by
  rw [← smallRun_eq 2143861251406875 true 105666745 24]
  decide +kernel

private theorem tj112_13 : fullWord 2143861251406875 3430712255 (1906763440209054, 0) (true, 1237940037650399577652540768) = (1817648934992804, 0) := by
  have ht : val true 353637900 575723714296489 % 2143861251406875 = 575723714296489 := by
    apply val_ret 2143861251406875 353637900 575723714296489 true 731435015185876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 105666745 (575723714296489, 1) = (1906763440209054, 0) := by
    exact sj112_13_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 3430712255 353637900 105666745 0 575723714296489 1 (1906763440209054, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj112_14_0 : run 2143861251406875 false 105666745 (1858905139327147, 0) = (1817648934992804, 0) := by
  rw [← smallRun_eq 2143861251406875 false 105666745 24]
  decide +kernel

private theorem tj112_14 : fullWord 2143861251406875 3430712255 (1817648934992804, 0) (false, 7744654310169576799) = (654406122629477, 0) := by
  have ht : val false 1768189500 1858905139327147 % 2143861251406875 = 1858905139327147 := by
    apply val_ret 2143861251406875 1768189500 1858905139327147 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 105666745 (1858905139327147, 0) = (1817648934992804, 0) := by
    exact sj112_14_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 3430712255 1768189500 105666745 0 1858905139327147 0 (1817648934992804, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj112_15_0 : run 2143861251406875 true 105666745 (1253261429469203, 1) = (654406122629477, 0) := by
  rw [← smallRun_eq 2143861251406875 true 105666745 24]
  decide +kernel

private theorem tj112_15 : fullWord 2143861251406875 3430712255 (654406122629477, 0) (true, 1237940010345796877563676464) = (1713017115167436, 1) := by
  have ht : val true 589396500 1253261429469203 % 2143861251406875 = 1253261429469203 := by
    apply val_ret 2143861251406875 589396500 1253261429469203 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 105666745 (1253261429469203, 1) = (654406122629477, 0) := by
    exact sj112_15_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 3430712255 589396500 105666745 0 1253261429469203 1 (654406122629477, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj112_16_0 : run 2143861251406875 false 105666745 (918770105432673, 0) = (1713017115167436, 1) := by
  rw [← smallRun_eq 2143861251406875 false 105666745 24]
  decide +kernel

private theorem tj112_16 : fullWord 2143861251406875 3430712255 (1713017115167436, 1) (false, 83637381699544802975) = (249729621154352, 1) := by
  have ht : val false 196465500 918770105432673 % 2143861251406875 = 918770105432673 := by
    apply val_ret 2143861251406875 196465500 918770105432673 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 105666745 (918770105432673, 0) = (1713017115167436, 1) := by
    exact sj112_16_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 3430712255 196465500 105666745 0 918770105432673 0 (1713017115167436, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj112_17_0 : run 2143861251406875 true 25310255 (249729621154352, 1) = (65977905231953, 0) := by
  rw [← smallRun_eq 2143861251406875 true 25310255 22]
  decide +kernel

private theorem tj112_17 : fullWord 2143861251406875 3430712255 (249729621154352, 1) (true, 1237939857620400754202048128) = (488096203017600, 1) := by
  have ht : val true 130977000 249729621154352 % 2143861251406875 = 249729621154352 := by
    apply val_ret 2143861251406875 130977000 249729621154352 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 25310255 (249729621154352, 1) = (65977905231953, 0) := by
    exact sj112_17_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 3430712255 130977000 25310255 0 249729621154352 1 (65977905231953, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj112_18_0 : run 2143861251406875 false 861215 (488096203017600, 1) = (1406687595194925, 1) := by
  rw [← smallRun_eq 2143861251406875 false 861215 17]
  decide +kernel

private theorem tj112_18 : fullWord 2143861251406875 3430712255 (488096203017600, 1) (false, 284093315901811468799) = (611475486591374, 0) := by
  have ht : val false 1746360 488096203017600 % 2143861251406875 = 488096203017600 := by
    apply val_ret 2143861251406875 1746360 488096203017600 false 1714030304211226 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 861215 (488096203017600, 1) = (1406687595194925, 1) := by
    exact sj112_18_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 3430712255 1746360 861215 0 488096203017600 1 (1406687595194925, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj112_19_0 : run 2143861251406875 true 29615 (611475486591374, 0) = (1093087243875374, 1) := by
  rw [← smallRun_eq 2143861251406875 true 29615 12]
  decide +kernel

private theorem tj112_19 : fullWord 2143861251406875 3430712255 (611475486591374, 0) (true, 1237939740653477411682740224) = (387102694663125, 1) := by
  have ht : val true 83160 611475486591374 % 2143861251406875 = 611475486591374 := by
    apply val_ret 2143861251406875 83160 611475486591374 true 1612949955967351 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 29615 (611475486591374, 0) = (1093087243875374, 1) := by
    exact sj112_19_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 3430712255 83160 29615 0 611475486591374 0 (1093087243875374, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj112_20_0 : run 2143861251406875 false 2065 (21501586181250, 1) = (387102694663125, 1) := by
  rw [← smallRun_eq 2143861251406875 false 2065 9]
  decide +kernel

private theorem tj112_20 : fullWord 2143861251406875 3430712255 (387102694663125, 1) (false, 186244810780170239999) = (1559171819204999, 1) := by
  have ht : val false 3960 21501586181250 % 2143861251406875 = 21501586181250 := by
    apply val_ret 2143861251406875 3960 21501586181250 false 54120778311601 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 2065 (21501586181250, 1) = (387102694663125, 1) := by
    exact sj112_20_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 3430712255 3960 2065 0 21501586181250 1 (387102694663125, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj112_21_0 : run 2143861251406875 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
  rw [← smallRun_eq 2143861251406875 true 5 0]
  decide +kernel

private theorem tj112_21 : fullWord 2143861251406875 3430712255 (1559171819204999, 1) (true, 1237939988194438103189684224) = (0, 0) := by
  have ht : val true 10 584689432201874 % 2143861251406875 = 584689432201874 := by
    apply val_ret 2143861251406875 10 584689432201874 true 1024 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
    exact sj112_21_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 3430712255 10 5 0 584689432201874 0 (1559171819204999, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj112_22_0 : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq 2143861251406875 false 1 0]
  decide +kernel

private theorem tj112_22 : fullWord 2143861251406875 3430712255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % 2143861251406875 = 0 := by
    apply val_ret 2143861251406875 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
    exact sj112_22_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 3430712255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c112 : wt ((2^3430712345).descFactorial 22/2143861251406875)%2=0 := by
  have hf := falling22 (2^(3430712345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 3430712345-90+90=3430712345 by decide] at hf
  rw [← fullEval 2143861251406875 22 3430712345 word22 (by decide) (by decide) (by dsimp only [word22]; decide) hf]
  rw [show 3430712345-90=3430712255 by decide]
  simp only [word22, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj112_0, tj112_1, tj112_2, tj112_3, tj112_4, tj112_5, tj112_6, tj112_7, tj112_8, tj112_9, tj112_10, tj112_11, tj112_12, tj112_13, tj112_14, tj112_15, tj112_16, tj112_17, tj112_18, tj112_19, tj112_20, tj112_21, tj112_22]

private theorem sj133_0_0 : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq 2143861251406875 false 1 0]
  decide +kernel

private theorem tj133_0 : fullWord 2143861251406875 4073690255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % 2143861251406875 = 0 := by
    apply val_ret 2143861251406875 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
    exact sj133_0_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 4073690255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj133_1_0 : run 2143861251406875 true 250000000 (1279466317016842, 1) = (231691661809342, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj133_1_1 : run 2143861251406875 true 250000000 (231691661809342, 0) = (2059660832728717, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj133_1_2 : run 2143861251406875 true 250000000 (2059660832728717, 1) = (1622800309268092, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj133_1_3 : run 2143861251406875 true 250000000 (1622800309268092, 0) = (1711877118559342, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj133_1_4 : run 2143861251406875 true 250000000 (1711877118559342, 1) = (528865009922467, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj133_1_5 : run 2143861251406875 true 250000000 (528865009922467, 1) = (1999235163688717, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj133_1_6 : run 2143861251406875 true 250000000 (1999235163688717, 0) = (282304420881217, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj133_1_7 : run 2143861251406875 true 250000000 (282304420881217, 0) = (354939198488092, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj133_1_8 : run 2143861251406875 true 250000000 (354939198488092, 0) = (1226094985253092, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj133_1_9 : run 2143861251406875 true 250000000 (1226094985253092, 0) = (1542923036387467, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj133_1_10 : run 2143861251406875 true 250000000 (1542923036387467, 1) = (794009513921842, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj133_1_11 : run 2143861251406875 true 249067745 (794009513921842, 1) = (0, 0) := by
  rw [← smallRun_eq 2143861251406875 true 249067745 25]
  decide +kernel

private theorem tj133_1 : fullWord 2143861251406875 4073690255 (0, 0) (true, 1237940039285380274899123993) = (582224685342101, 1) := by
  have ht : val true 3536379000 1279466317016842 % 2143861251406875 = 1279466317016842 := by
    apply val_ret 2143861251406875 3536379000 1279466317016842 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 2999067745 (1279466317016842, 1) = (0, 0) := by
    exact (joinRun 2143861251406875 true 2999067745 2750000000 249067745 (1279466317016842, 1) (794009513921842, 1) (0, 0) (by decide) (by decide) (joinRun 2143861251406875 true 2750000000 2500000000 250000000 (1279466317016842, 1) (1542923036387467, 1) (794009513921842, 1) (by decide) (by decide) (joinRun 2143861251406875 true 2500000000 2250000000 250000000 (1279466317016842, 1) (1226094985253092, 0) (1542923036387467, 1) (by decide) (by decide) (joinRun 2143861251406875 true 2250000000 2000000000 250000000 (1279466317016842, 1) (354939198488092, 0) (1226094985253092, 0) (by decide) (by decide) (joinRun 2143861251406875 true 2000000000 1750000000 250000000 (1279466317016842, 1) (282304420881217, 0) (354939198488092, 0) (by decide) (by decide) (joinRun 2143861251406875 true 1750000000 1500000000 250000000 (1279466317016842, 1) (1999235163688717, 0) (282304420881217, 0) (by decide) (by decide) (joinRun 2143861251406875 true 1500000000 1250000000 250000000 (1279466317016842, 1) (528865009922467, 1) (1999235163688717, 0) (by decide) (by decide) (joinRun 2143861251406875 true 1250000000 1000000000 250000000 (1279466317016842, 1) (1711877118559342, 1) (528865009922467, 1) (by decide) (by decide) (joinRun 2143861251406875 true 1000000000 750000000 250000000 (1279466317016842, 1) (1622800309268092, 0) (1711877118559342, 1) (by decide) (by decide) (joinRun 2143861251406875 true 750000000 500000000 250000000 (1279466317016842, 1) (2059660832728717, 1) (1622800309268092, 0) (by decide) (by decide) (joinRun 2143861251406875 true 500000000 250000000 250000000 (1279466317016842, 1) (231691661809342, 0) (2059660832728717, 1) (by decide) (by decide) sj133_1_0 sj133_1_1) sj133_1_2) sj133_1_3) sj133_1_4) sj133_1_5) sj133_1_6) sj133_1_7) sj133_1_8) sj133_1_9) sj133_1_10) sj133_1_11)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 4073690255 3536379000 2999067745 0 1279466317016842 1 (0, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj133_2_0 : run 2143861251406875 false 250000000 (1739938132629643, 0) = (472242621686518, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj133_2_1 : run 2143861251406875 false 250000000 (472242621686518, 1) = (350402511639643, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj133_2_2 : run 2143861251406875 false 250000000 (350402511639643, 0) = (2042720082099643, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj133_2_3 : run 2143861251406875 false 250000000 (2042720082099643, 0) = (701930387494018, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj133_2_4 : run 2143861251406875 false 250000000 (701930387494018, 1) = (1355839417237768, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj133_2_5 : run 2143861251406875 false 250000000 (1355839417237768, 1) = (760773379813393, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj133_2_6 : run 2143861251406875 false 250000000 (760773379813393, 1) = (1845573421777768, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj133_2_7 : run 2143861251406875 false 250000000 (1845573421777768, 0) = (1041420902827768, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj133_2_8 : run 2143861251406875 false 250000000 (1041420902827768, 0) = (1709585983927768, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj133_2_9 : run 2143861251406875 false 250000000 (1709585983927768, 0) = (33355898411518, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj133_2_10 : run 2143861251406875 false 250000000 (33355898411518, 0) = (1655484888988393, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj133_2_11 : run 2143861251406875 false 249067745 (1655484888988393, 1) = (582224685342101, 1) := by
  rw [← smallRun_eq 2143861251406875 false 249067745 25]
  decide +kernel

private theorem tj133_2 : fullWord 2143861251406875 4073690255 (582224685342101, 1) (false, 25024) = (149021113159556, 1) := by
  have ht : val false 3536379000 1739938132629643 % 2143861251406875 = 1739938132629643 := by
    apply val_ret 2143861251406875 3536379000 1739938132629643 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 2999067745 (1739938132629643, 0) = (582224685342101, 1) := by
    exact (joinRun 2143861251406875 false 2999067745 2750000000 249067745 (1739938132629643, 0) (1655484888988393, 1) (582224685342101, 1) (by decide) (by decide) (joinRun 2143861251406875 false 2750000000 2500000000 250000000 (1739938132629643, 0) (33355898411518, 0) (1655484888988393, 1) (by decide) (by decide) (joinRun 2143861251406875 false 2500000000 2250000000 250000000 (1739938132629643, 0) (1709585983927768, 0) (33355898411518, 0) (by decide) (by decide) (joinRun 2143861251406875 false 2250000000 2000000000 250000000 (1739938132629643, 0) (1041420902827768, 0) (1709585983927768, 0) (by decide) (by decide) (joinRun 2143861251406875 false 2000000000 1750000000 250000000 (1739938132629643, 0) (1845573421777768, 0) (1041420902827768, 0) (by decide) (by decide) (joinRun 2143861251406875 false 1750000000 1500000000 250000000 (1739938132629643, 0) (760773379813393, 1) (1845573421777768, 0) (by decide) (by decide) (joinRun 2143861251406875 false 1500000000 1250000000 250000000 (1739938132629643, 0) (1355839417237768, 1) (760773379813393, 1) (by decide) (by decide) (joinRun 2143861251406875 false 1250000000 1000000000 250000000 (1739938132629643, 0) (701930387494018, 1) (1355839417237768, 1) (by decide) (by decide) (joinRun 2143861251406875 false 1000000000 750000000 250000000 (1739938132629643, 0) (2042720082099643, 0) (701930387494018, 1) (by decide) (by decide) (joinRun 2143861251406875 false 750000000 500000000 250000000 (1739938132629643, 0) (350402511639643, 0) (2042720082099643, 0) (by decide) (by decide) (joinRun 2143861251406875 false 500000000 250000000 250000000 (1739938132629643, 0) (472242621686518, 1) (350402511639643, 0) (by decide) (by decide) sj133_2_0 sj133_2_1) sj133_2_2) sj133_2_3) sj133_2_4) sj133_2_5) sj133_2_6) sj133_2_7) sj133_2_8) sj133_2_9) sj133_2_10) sj133_2_11)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 4073690255 3536379000 2999067745 0 1739938132629643 0 (582224685342101, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj133_3_0 : run 2143861251406875 true 117573745 (324914193381050, 1) = (149021113159556, 1) := by
  rw [← smallRun_eq 2143861251406875 true 117573745 24]
  decide +kernel

private theorem tj133_3 : fullWord 2143861251406875 4073690255 (149021113159556, 1) (true, 1237940039285380274897434459) = (630405465122784, 1) := by
  have ht : val true 130977000 324914193381050 % 2143861251406875 = 324914193381050 := by
    apply val_ret 2143861251406875 130977000 324914193381050 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 117573745 (324914193381050, 1) = (149021113159556, 1) := by
    exact sj133_3_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 4073690255 130977000 117573745 0 324914193381050 1 (149021113159556, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj133_4_0 : run 2143861251406875 false 250000000 (978144045319662, 1) = (851670544058412, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj133_4_1 : run 2143861251406875 false 250000000 (851670544058412, 1) = (927468657610287, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj133_4_2 : run 2143861251406875 false 141481745 (927468657610287, 1) = (630405465122784, 1) := by
  rw [← smallRun_eq 2143861251406875 false 141481745 25]
  decide +kernel

private theorem tj133_4 : fullWord 2143861251406875 4073690255 (630405465122784, 1) (false, 79721795) = (1792496123877833, 0) := by
  have ht : val false 1178793000 978144045319662 % 2143861251406875 = 978144045319662 := by
    apply val_ret 2143861251406875 1178793000 978144045319662 false 1429240834271251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 641481745 (978144045319662, 1) = (630405465122784, 1) := by
    exact (joinRun 2143861251406875 false 641481745 500000000 141481745 (978144045319662, 1) (927468657610287, 1) (630405465122784, 1) (by decide) (by decide) (joinRun 2143861251406875 false 500000000 250000000 250000000 (978144045319662, 1) (851670544058412, 1) (927468657610287, 1) (by decide) (by decide) sj133_4_0 sj133_4_1) sj133_4_2)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 4073690255 1178793000 641481745 0 978144045319662 1 (630405465122784, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj133_5_0 : run 2143861251406875 true 144380255 (1792496123877833, 0) = (408292655816186, 1) := by
  rw [← smallRun_eq 2143861251406875 true 144380255 25]
  decide +kernel

private theorem tj133_5 : fullWord 2143861251406875 4073690255 (1792496123877833, 0) (true, 1237940039285380272106956538) = (1644135113392452, 1) := by
  have ht : val true 196465500 1792496123877833 % 2143861251406875 = 1792496123877833 := by
    apply val_ret 2143861251406875 196465500 1792496123877833 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 144380255 (1792496123877833, 0) = (408292655816186, 1) := by
    exact sj133_5_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 4073690255 196465500 144380255 0 1792496123877833 0 (408292655816186, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj133_6_0 : run 2143861251406875 false 144380255 (1644135113392452, 1) = (259368071988411, 1) := by
  rw [← smallRun_eq 2143861251406875 false 144380255 25]
  decide +kernel

private theorem tj133_6 : fullWord 2143861251406875 4073690255 (1644135113392452, 1) (false, 75289668849) = (1225884674387538, 1) := by
  have ht : val false 196465500 1644135113392452 % 2143861251406875 = 1644135113392452 := by
    apply val_ret 2143861251406875 196465500 1644135113392452 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 144380255 (1644135113392452, 1) = (259368071988411, 1) := by
    exact sj133_6_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 4073690255 196465500 144380255 0 1644135113392452 1 (259368071988411, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj133_7_0 : run 2143861251406875 true 250000000 (1225884674387538, 1) = (2123644417735038, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj133_7_1 : run 2143861251406875 true 250000000 (2123644417735038, 0) = (1398015806500038, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj133_7_2 : run 2143861251406875 true 37311255 (1398015806500038, 0) = (1478195607478126, 0) := by
  rw [← smallRun_eq 2143861251406875 true 37311255 23]
  decide +kernel

private theorem tj133_7 : fullWord 2143861251406875 4073690255 (1225884674387538, 1) (true, 1237940039285378675180735494) = (656604340264718, 1) := by
  have ht : val true 1768189500 1225884674387538 % 2143861251406875 = 1225884674387538 := by
    apply val_ret 2143861251406875 1768189500 1225884674387538 true 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 537311255 (1225884674387538, 1) = (1478195607478126, 0) := by
    exact (joinRun 2143861251406875 true 537311255 500000000 37311255 (1225884674387538, 1) (1398015806500038, 0) (1478195607478126, 0) (by decide) (by decide) (joinRun 2143861251406875 true 500000000 250000000 250000000 (1225884674387538, 1) (2123644417735038, 0) (1398015806500038, 0) (by decide) (by decide) sj133_7_0 sj133_7_1) sj133_7_2)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 4073690255 1768189500 537311255 0 1225884674387538 1 (1478195607478126, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj133_8_0 : run 2143861251406875 false 250000000 (656604340264718, 1) = (1428961961918468, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj133_8_1 : run 2143861251406875 false 250000000 (1428961961918468, 0) = (1204394024464718, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj133_8_2 : run 2143861251406875 false 37311255 (1204394024464718, 1) = (822771348705274, 1) := by
  rw [← smallRun_eq 2143861251406875 false 37311255 23]
  decide +kernel

private theorem tj133_8 : fullWord 2143861251406875 4073690255 (656604340264718, 1) (false, 27188611869880) = (368836668701006, 1) := by
  have ht : val false 1768189500 656604340264718 % 2143861251406875 = 656604340264718 := by
    apply val_ret 2143861251406875 1768189500 656604340264718 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 537311255 (656604340264718, 1) = (822771348705274, 1) := by
    exact (joinRun 2143861251406875 false 537311255 500000000 37311255 (656604340264718, 1) (1204394024464718, 1) (822771348705274, 1) (by decide) (by decide) (joinRun 2143861251406875 false 500000000 250000000 250000000 (656604340264718, 1) (1428961961918468, 0) (1204394024464718, 1) (by decide) (by decide) sj133_8_0 sj133_8_1) sj133_8_2)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 4073690255 1768189500 537311255 0 656604340264718 1 (822771348705274, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj133_9_0 : run 2143861251406875 true 250000000 (368836668701006, 1) = (500753227582256, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj133_9_1 : run 2143861251406875 true 250000000 (500753227582256, 1) = (2002330603094756, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj133_9_2 : run 2143861251406875 true 37311255 (2002330603094756, 0) = (824791645370900, 0) := by
  rw [← smallRun_eq 2143861251406875 true 37311255 23]
  decide +kernel

private theorem tj133_9 : fullWord 2143861251406875 4073690255 (368836668701006, 1) (true, 1237940039285007173899321693) = (310547975197668, 0) := by
  have ht : val true 589396500 368836668701006 % 2143861251406875 = 368836668701006 := by
    apply val_ret 2143861251406875 589396500 368836668701006 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 537311255 (368836668701006, 1) = (824791645370900, 0) := by
    exact (joinRun 2143861251406875 true 537311255 500000000 37311255 (368836668701006, 1) (2002330603094756, 0) (824791645370900, 0) (by decide) (by decide) (joinRun 2143861251406875 true 500000000 250000000 250000000 (368836668701006, 1) (500753227582256, 1) (2002330603094756, 0) (by decide) (by decide) sj133_9_0 sj133_9_1) sj133_9_2)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 4073690255 589396500 537311255 0 368836668701006 1 (824791645370900, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj133_10_0 : run 2143861251406875 false 250000000 (310547975197668, 0) = (1165133647316418, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj133_10_1 : run 2143861251406875 false 250000000 (1165133647316418, 0) = (110578031184543, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj133_10_2 : run 2143861251406875 false 37311255 (110578031184543, 0) = (1401060879943374, 1) := by
  rw [← smallRun_eq 2143861251406875 false 37311255 23]
  decide +kernel

private theorem tj133_10 : fullWord 2143861251406875 4073690255 (310547975197668, 0) (false, 4154823851430524) = (317521905579800, 0) := by
  have ht : val false 589396500 310547975197668 % 2143861251406875 = 310547975197668 := by
    apply val_ret 2143861251406875 589396500 310547975197668 false 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 537311255 (310547975197668, 0) = (1401060879943374, 1) := by
    exact (joinRun 2143861251406875 false 537311255 500000000 37311255 (310547975197668, 0) (110578031184543, 0) (1401060879943374, 1) (by decide) (by decide) (joinRun 2143861251406875 false 500000000 250000000 250000000 (310547975197668, 0) (1165133647316418, 0) (110578031184543, 0) (by decide) (by decide) sj133_10_0 sj133_10_1) sj133_10_2)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 4073690255 589396500 537311255 0 310547975197668 0 (1401060879943374, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj133_11_0 : run 2143861251406875 true 144380255 (317521905579800, 0) = (1011872323823867, 1) := by
  rw [← smallRun_eq 2143861251406875 true 144380255 25]
  decide +kernel

private theorem tj133_11 : fullWord 2143861251406875 4073690255 (317521905579800, 0) (true, 1237940039247779739812264479) = (670489940801187, 1) := by
  have ht : val true 196465500 317521905579800 % 2143861251406875 = 317521905579800 := by
    apply val_ret 2143861251406875 196465500 317521905579800 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 144380255 (317521905579800, 0) = (1011872323823867, 1) := by
    exact sj133_11_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 4073690255 196465500 144380255 0 317521905579800 0 (1011872323823867, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj133_12_0 : run 2143861251406875 false 144380255 (670489940801187, 1) = (402642457775766, 1) := by
  rw [← smallRun_eq 2143861251406875 false 144380255 25]
  decide +kernel

private theorem tj133_12 : fullWord 2143861251406875 4073690255 (670489940801187, 1) (false, 276019109275035345) = (737384575805304, 0) := by
  have ht : val false 196465500 670489940801187 % 2143861251406875 = 670489940801187 := by
    apply val_ret 2143861251406875 196465500 670489940801187 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 144380255 (670489940801187, 1) = (402642457775766, 1) := by
    exact sj133_12_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 4073690255 196465500 144380255 0 670489940801187 1 (402642457775766, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj133_13_0 : run 2143861251406875 true 169964545 (2134895533501489, 0) = (737384575805304, 0) := by
  rw [← smallRun_eq 2143861251406875 true 169964545 25]
  decide +kernel

private theorem tj133_13 : fullWord 2143861251406875 4073690255 (737384575805304, 0) (true, 1237940037650399577652540768) = (1232959502790929, 1) := by
  have ht : val true 353637900 2134895533501489 % 2143861251406875 = 2134895533501489 := by
    apply val_ret 2143861251406875 353637900 2134895533501489 true 731435015185876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 169964545 (2134895533501489, 0) = (737384575805304, 0) := by
    exact sj133_13_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 4073690255 353637900 169964545 0 2134895533501489 0 (737384575805304, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj133_14_0 : run 2143861251406875 false 250000000 (1232959502790929, 1) = (1250967466397804, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj133_14_1 : run 2143861251406875 false 250000000 (1250967466397804, 1) = (1005745400565929, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj133_14_2 : run 2143861251406875 false 37311255 (1005745400565929, 0) = (2053801616727772, 0) := by
  rw [← smallRun_eq 2143861251406875 false 37311255 23]
  decide +kernel

private theorem tj133_14 : fullWord 2143861251406875 4073690255 (1232959502790929, 1) (false, 7744654310169576799) = (849302600030102, 1) := by
  have ht : val false 1768189500 1232959502790929 % 2143861251406875 = 1232959502790929 := by
    apply val_ret 2143861251406875 1768189500 1232959502790929 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 537311255 (1232959502790929, 1) = (2053801616727772, 0) := by
    exact (joinRun 2143861251406875 false 537311255 500000000 37311255 (1232959502790929, 1) (1005745400565929, 0) (2053801616727772, 0) (by decide) (by decide) (joinRun 2143861251406875 false 500000000 250000000 250000000 (1232959502790929, 1) (1250967466397804, 1) (1005745400565929, 0) (by decide) (by decide) sj133_14_0 sj133_14_1) sj133_14_2)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 4073690255 1768189500 537311255 0 1232959502790929 1 (2053801616727772, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj133_15_0 : run 2143861251406875 true 250000000 (849302600030102, 1) = (1951738337571977, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj133_15_1 : run 2143861251406875 true 250000000 (1951738337571977, 0) = (511162292133227, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj133_15_2 : run 2143861251406875 true 37311255 (511162292133227, 0) = (1448157906869828, 1) := by
  rw [← smallRun_eq 2143861251406875 true 37311255 23]
  decide +kernel

private theorem tj133_15 : fullWord 2143861251406875 4073690255 (849302600030102, 1) (true, 1237940010345796877563676464) = (1907913592568061, 0) := by
  have ht : val true 589396500 849302600030102 % 2143861251406875 = 849302600030102 := by
    apply val_ret 2143861251406875 589396500 849302600030102 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 537311255 (849302600030102, 1) = (1448157906869828, 1) := by
    exact (joinRun 2143861251406875 true 537311255 500000000 37311255 (849302600030102, 1) (511162292133227, 0) (1448157906869828, 1) (by decide) (by decide) (joinRun 2143861251406875 true 500000000 250000000 250000000 (849302600030102, 1) (1951738337571977, 0) (511162292133227, 0) (by decide) (by decide) sj133_15_0 sj133_15_1) sj133_15_2)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 4073690255 589396500 537311255 0 849302600030102 1 (1448157906869828, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj133_16_0 : run 2143861251406875 false 144380255 (1907913592568061, 0) = (334080673230798, 1) := by
  rw [← smallRun_eq 2143861251406875 false 144380255 25]
  decide +kernel

private theorem tj133_16 : fullWord 2143861251406875 4073690255 (1907913592568061, 0) (false, 83637381699544802975) = (1808901440359352, 1) := by
  have ht : val false 196465500 1907913592568061 % 2143861251406875 = 1907913592568061 := by
    apply val_ret 2143861251406875 196465500 1907913592568061 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 144380255 (1907913592568061, 0) = (334080673230798, 1) := by
    exact sj133_16_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 4073690255 196465500 144380255 0 1907913592568061 0 (334080673230798, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj133_17_0 : run 2143861251406875 true 117573745 (1040460292235078, 0) = (1808901440359352, 1) := by
  rw [← smallRun_eq 2143861251406875 true 117573745 24]
  decide +kernel

private theorem tj133_17 : fullWord 2143861251406875 4073690255 (1808901440359352, 1) (true, 1237939857620400754202048128) = (1462578590020725, 1) := by
  have ht : val true 130977000 1040460292235078 % 2143861251406875 = 1040460292235078 := by
    apply val_ret 2143861251406875 130977000 1040460292235078 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 117573745 (1040460292235078, 0) = (1808901440359352, 1) := by
    exact sj133_17_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 4073690255 130977000 117573745 0 1040460292235078 0 (1808901440359352, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj133_18_0 : run 2143861251406875 false 1178735 (1462578590020725, 1) = (42412253390550, 0) := by
  rw [← smallRun_eq 2143861251406875 false 1178735 18]
  decide +kernel

private theorem tj133_18 : fullWord 2143861251406875 4073690255 (1462578590020725, 1) (false, 284093315901811468799) = (1391061396193874, 1) := by
  have ht : val false 1746360 1462578590020725 % 2143861251406875 = 1462578590020725 := by
    apply val_ret 2143861251406875 1746360 1462578590020725 false 1714030304211226 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1178735 (1462578590020725, 1) = (42412253390550, 0) := by
    exact sj133_18_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 4073690255 1746360 1178735 0 1462578590020725 1 (42412253390550, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj133_19_0 : run 2143861251406875 true 14495 (1391061396193874, 1) = (703294289074124, 1) := by
  rw [← smallRun_eq 2143861251406875 true 14495 11]
  decide +kernel

private theorem tj133_19 : fullWord 2143861251406875 4073690255 (1391061396193874, 1) (true, 1237939740653477411682740224) = (2141170991268750, 1) := by
  have ht : val true 83160 1391061396193874 % 2143861251406875 = 1391061396193874 := by
    apply val_ret 2143861251406875 83160 1391061396193874 true 1612949955967351 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 14495 (1391061396193874, 1) = (703294289074124, 1) := by
    exact sj133_19_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 4073690255 83160 14495 0 1391061396193874 1 (703294289074124, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj133_20_0 : run 2143861251406875 false 1345 (21501586181250, 1) = (2141170991268750, 1) := by
  rw [← smallRun_eq 2143861251406875 false 1345 8]
  decide +kernel

private theorem tj133_20 : fullWord 2143861251406875 4073690255 (2141170991268750, 1) (false, 186244810780170239999) = (1559171819204999, 1) := by
  have ht : val false 3960 21501586181250 % 2143861251406875 = 21501586181250 := by
    apply val_ret 2143861251406875 3960 21501586181250 false 54120778311601 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1345 (21501586181250, 1) = (2141170991268750, 1) := by
    exact sj133_20_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 4073690255 3960 1345 0 21501586181250 1 (2141170991268750, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj133_21_0 : run 2143861251406875 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
  rw [← smallRun_eq 2143861251406875 true 5 0]
  decide +kernel

private theorem tj133_21 : fullWord 2143861251406875 4073690255 (1559171819204999, 1) (true, 1237939988194438103189684224) = (0, 0) := by
  have ht : val true 10 584689432201874 % 2143861251406875 = 584689432201874 := by
    apply val_ret 2143861251406875 10 584689432201874 true 1024 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
    exact sj133_21_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 4073690255 10 5 0 584689432201874 0 (1559171819204999, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj133_22_0 : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq 2143861251406875 false 1 0]
  decide +kernel

private theorem tj133_22 : fullWord 2143861251406875 4073690255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % 2143861251406875 = 0 := by
    apply val_ret 2143861251406875 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
    exact sj133_22_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 4073690255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c133 : wt ((2^4073690345).descFactorial 22/2143861251406875)%2=0 := by
  have hf := falling22 (2^(4073690345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 4073690345-90+90=4073690345 by decide] at hf
  rw [← fullEval 2143861251406875 22 4073690345 word22 (by decide) (by decide) (by dsimp only [word22]; decide) hf]
  rw [show 4073690345-90=4073690255 by decide]
  simp only [word22, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj133_0, tj133_1, tj133_2, tj133_3, tj133_4, tj133_5, tj133_6, tj133_7, tj133_8, tj133_9, tj133_10, tj133_11, tj133_12, tj133_13, tj133_14, tj133_15, tj133_16, tj133_17, tj133_18, tj133_19, tj133_20, tj133_21, tj133_22]

private theorem sj154_0_0 : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq 2143861251406875 false 1 0]
  decide +kernel

private theorem tj154_0 : fullWord 2143861251406875 4716668255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % 2143861251406875 = 0 := by
    apply val_ret 2143861251406875 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
    exact sj154_0_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 4716668255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj154_1_0 : run 2143861251406875 true 250000000 (889673362215592, 0) = (1985759958414967, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj154_1_1 : run 2143861251406875 true 250000000 (1985759958414967, 1) = (1669867877927467, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj154_1_2 : run 2143861251406875 true 250000000 (1669867877927467, 1) = (1233007354466842, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj154_1_3 : run 2143861251406875 true 250000000 (1233007354466842, 1) = (1322084163758092, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj154_1_4 : run 2143861251406875 true 250000000 (1322084163758092, 0) = (139072055121217, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj154_1_5 : run 2143861251406875 true 250000000 (139072055121217, 1) = (1609442208887467, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj154_1_6 : run 2143861251406875 true 250000000 (1609442208887467, 1) = (2036372717486842, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj154_1_7 : run 2143861251406875 true 250000000 (2036372717486842, 0) = (2109007495093717, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj154_1_8 : run 2143861251406875 true 250000000 (2109007495093717, 1) = (836302030451842, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj154_1_9 : run 2143861251406875 true 106089745 (836302030451842, 1) = (0, 0) := by
  rw [← smallRun_eq 2143861251406875 true 106089745 24]
  decide +kernel

private theorem tj154_1 : fullWord 2143861251406875 4716668255 (0, 0) (true, 1237940039285380274899123993) = (192431730540851, 0) := by
  have ht : val true 3536379000 889673362215592 % 2143861251406875 = 889673362215592 := by
    apply val_ret 2143861251406875 3536379000 889673362215592 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 2356089745 (889673362215592, 0) = (0, 0) := by
    exact (joinRun 2143861251406875 true 2356089745 2250000000 106089745 (889673362215592, 0) (836302030451842, 1) (0, 0) (by decide) (by decide) (joinRun 2143861251406875 true 2250000000 2000000000 250000000 (889673362215592, 0) (2109007495093717, 1) (836302030451842, 1) (by decide) (by decide) (joinRun 2143861251406875 true 2000000000 1750000000 250000000 (889673362215592, 0) (2036372717486842, 0) (2109007495093717, 1) (by decide) (by decide) (joinRun 2143861251406875 true 1750000000 1500000000 250000000 (889673362215592, 0) (1609442208887467, 1) (2036372717486842, 0) (by decide) (by decide) (joinRun 2143861251406875 true 1500000000 1250000000 250000000 (889673362215592, 0) (139072055121217, 1) (1609442208887467, 1) (by decide) (by decide) (joinRun 2143861251406875 true 1250000000 1000000000 250000000 (889673362215592, 0) (1322084163758092, 0) (139072055121217, 1) (by decide) (by decide) (joinRun 2143861251406875 true 1000000000 750000000 250000000 (889673362215592, 0) (1233007354466842, 1) (1322084163758092, 0) (by decide) (by decide) (joinRun 2143861251406875 true 750000000 500000000 250000000 (889673362215592, 0) (1669867877927467, 1) (1233007354466842, 1) (by decide) (by decide) (joinRun 2143861251406875 true 500000000 250000000 250000000 (889673362215592, 0) (1985759958414967, 1) (1669867877927467, 1) (by decide) (by decide) sj154_1_0 sj154_1_1) sj154_1_2) sj154_1_3) sj154_1_4) sj154_1_5) sj154_1_6) sj154_1_7) sj154_1_8) sj154_1_9)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 4716668255 3536379000 2356089745 0 889673362215592 0 (0, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj154_2_0 : run 2143861251406875 false 250000000 (375662790825268, 1) = (1251828531289018, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj154_2_1 : run 2143861251406875 false 250000000 (1251828531289018, 1) = (1129988421242143, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj154_2_2 : run 2143861251406875 false 250000000 (1129988421242143, 0) = (678444740295268, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj154_2_3 : run 2143861251406875 false 250000000 (678444740295268, 1) = (1481516297096518, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj154_2_4 : run 2143861251406875 false 250000000 (1481516297096518, 1) = (2135425326840268, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj154_2_5 : run 2143861251406875 false 250000000 (2135425326840268, 1) = (1540359289415893, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj154_2_6 : run 2143861251406875 false 250000000 (1540359289415893, 1) = (481298079973393, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj154_2_7 : run 2143861251406875 false 250000000 (481298079973393, 1) = (1821006812430268, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj154_2_8 : run 2143861251406875 false 250000000 (1821006812430268, 0) = (345310642123393, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj154_2_9 : run 2143861251406875 false 106089745 (345310642123393, 0) = (192431730540851, 0) := by
  rw [← smallRun_eq 2143861251406875 false 106089745 24]
  decide +kernel

private theorem tj154_2 : fullWord 2143861251406875 4716668255 (192431730540851, 0) (false, 25024) = (928607022762056, 0) := by
  have ht : val false 3536379000 375662790825268 % 2143861251406875 = 375662790825268 := by
    apply val_ret 2143861251406875 3536379000 375662790825268 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 2356089745 (375662790825268, 1) = (192431730540851, 0) := by
    exact (joinRun 2143861251406875 false 2356089745 2250000000 106089745 (375662790825268, 1) (345310642123393, 0) (192431730540851, 0) (by decide) (by decide) (joinRun 2143861251406875 false 2250000000 2000000000 250000000 (375662790825268, 1) (1821006812430268, 0) (345310642123393, 0) (by decide) (by decide) (joinRun 2143861251406875 false 2000000000 1750000000 250000000 (375662790825268, 1) (481298079973393, 1) (1821006812430268, 0) (by decide) (by decide) (joinRun 2143861251406875 false 1750000000 1500000000 250000000 (375662790825268, 1) (1540359289415893, 1) (481298079973393, 1) (by decide) (by decide) (joinRun 2143861251406875 false 1500000000 1250000000 250000000 (375662790825268, 1) (2135425326840268, 1) (1540359289415893, 1) (by decide) (by decide) (joinRun 2143861251406875 false 1250000000 1000000000 250000000 (375662790825268, 1) (1481516297096518, 1) (2135425326840268, 1) (by decide) (by decide) (joinRun 2143861251406875 false 1000000000 750000000 250000000 (375662790825268, 1) (678444740295268, 1) (1481516297096518, 1) (by decide) (by decide) (joinRun 2143861251406875 false 750000000 500000000 250000000 (375662790825268, 1) (1129988421242143, 0) (678444740295268, 1) (by decide) (by decide) (joinRun 2143861251406875 false 500000000 250000000 250000000 (375662790825268, 1) (1251828531289018, 1) (1129988421242143, 0) (by decide) (by decide) sj154_2_0 sj154_2_1) sj154_2_2) sj154_2_3) sj154_2_4) sj154_2_5) sj154_2_6) sj154_2_7) sj154_2_8) sj154_2_9)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 4716668255 3536379000 2356089745 0 375662790825268 1 (192431730540851, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj154_3_0 : run 2143861251406875 true 1496255 (928607022762056, 0) = (1299396580384175, 0) := by
  rw [← smallRun_eq 2143861251406875 true 1496255 18]
  decide +kernel

private theorem tj154_3 : fullWord 2143861251406875 4716668255 (928607022762056, 0) (true, 1237940039285380274897434459) = (1604887852125909, 1) := by
  have ht : val true 130977000 928607022762056 % 2143861251406875 = 928607022762056 := by
    apply val_ret 2143861251406875 130977000 928607022762056 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 1496255 (928607022762056, 0) = (1299396580384175, 0) := by
    exact sj154_3_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 4716668255 130977000 1496255 0 928607022762056 0 (1299396580384175, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj154_4_0 : run 2143861251406875 false 1496255 (1604887852125909, 1) = (393454613117787, 0) := by
  rw [← smallRun_eq 2143861251406875 false 1496255 18]
  decide +kernel

private theorem tj154_4 : fullWord 2143861251406875 4716668255 (1604887852125909, 1) (false, 79721795) = (1207806691675958, 1) := by
  have ht : val false 1178793000 1604887852125909 % 2143861251406875 = 1604887852125909 := by
    apply val_ret 2143861251406875 1178793000 1604887852125909 false 1429240834271251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1496255 (1604887852125909, 1) = (393454613117787, 0) := by
    exact sj154_4_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 4716668255 1178793000 1496255 0 1604887852125909 1 (393454613117787, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj154_5_0 : run 2143861251406875 true 1496255 (1207806691675958, 1) = (603189133216811, 0) := by
  rw [← smallRun_eq 2143861251406875 true 1496255 18]
  decide +kernel

private theorem tj154_5 : fullWord 2143861251406875 4716668255 (1207806691675958, 1) (true, 1237940039285380272106956538) = (1839031590793077, 0) := by
  have ht : val true 196465500 1207806691675958 % 2143861251406875 = 1207806691675958 := by
    apply val_ret 2143861251406875 196465500 1207806691675958 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 1496255 (1207806691675958, 1) = (603189133216811, 0) := by
    exact sj154_5_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 4716668255 196465500 1496255 0 1207806691675958 1 (603189133216811, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj154_6_0 : run 2143861251406875 false 1496255 (1839031590793077, 0) = (454264549389036, 0) := by
  rw [← smallRun_eq 2143861251406875 false 1496255 18]
  decide +kernel

private theorem tj154_6 : fullWord 2143861251406875 4716668255 (1839031590793077, 0) (false, 75289668849) = (1420781151788163, 0) := by
  have ht : val false 196465500 1839031590793077 % 2143861251406875 = 1839031590793077 := by
    apply val_ret 2143861251406875 196465500 1839031590793077 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1496255 (1839031590793077, 0) = (454264549389036, 0) := by
    exact sj154_6_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 4716668255 196465500 1496255 0 1839031590793077 0 (454264549389036, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj154_7_0 : run 2143861251406875 true 250000000 (1420781151788163, 0) = (174679643728788, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj154_7_1 : run 2143861251406875 true 250000000 (174679643728788, 0) = (1592912283900663, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj154_7_2 : run 2143861251406875 true 250000000 (1592912283900663, 1) = (473943168446913, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj154_7_3 : run 2143861251406875 true 250000000 (473943168446913, 0) = (1719708932031288, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj154_7_4 : run 2143861251406875 true 180289255 (1719708932031288, 1) = (893506175276251, 0) := by
  rw [← smallRun_eq 2143861251406875 true 180289255 25]
  decide +kernel

private theorem tj154_7 : fullWord 2143861251406875 4716668255 (1420781151788163, 0) (true, 1237940039285378675180735494) = (71914908062843, 1) := by
  have ht : val true 1768189500 1420781151788163 % 2143861251406875 = 1420781151788163 := by
    apply val_ret 2143861251406875 1768189500 1420781151788163 true 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 1180289255 (1420781151788163, 0) = (893506175276251, 0) := by
    exact (joinRun 2143861251406875 true 1180289255 1000000000 180289255 (1420781151788163, 0) (1719708932031288, 1) (893506175276251, 0) (by decide) (by decide) (joinRun 2143861251406875 true 1000000000 750000000 250000000 (1420781151788163, 0) (473943168446913, 0) (1719708932031288, 1) (by decide) (by decide) (joinRun 2143861251406875 true 750000000 500000000 250000000 (1420781151788163, 0) (1592912283900663, 1) (473943168446913, 0) (by decide) (by decide) (joinRun 2143861251406875 true 500000000 250000000 250000000 (1420781151788163, 0) (174679643728788, 0) (1592912283900663, 1) (by decide) (by decide) sj154_7_0 sj154_7_1) sj154_7_2) sj154_7_3) sj154_7_4)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 4716668255 1768189500 1180289255 0 1420781151788163 0 (893506175276251, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj154_8_0 : run 2143861251406875 false 250000000 (71914908062843, 1) = (844272529716593, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj154_8_1 : run 2143861251406875 false 250000000 (844272529716593, 1) = (619704592262843, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj154_8_2 : run 2143861251406875 false 250000000 (619704592262843, 0) = (2128053471291593, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj154_8_3 : run 2143861251406875 false 250000000 (2128053471291593, 0) = (291188803521593, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj154_8_4 : run 2143861251406875 false 180289255 (291188803521593, 0) = (1797253735708399, 0) := by
  rw [← smallRun_eq 2143861251406875 false 180289255 25]
  decide +kernel

private theorem tj154_8 : fullWord 2143861251406875 4716668255 (71914908062843, 1) (false, 27188611869880) = (1343319055704131, 0) := by
  have ht : val false 1768189500 71914908062843 % 2143861251406875 = 71914908062843 := by
    apply val_ret 2143861251406875 1768189500 71914908062843 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1180289255 (71914908062843, 1) = (1797253735708399, 0) := by
    exact (joinRun 2143861251406875 false 1180289255 1000000000 180289255 (71914908062843, 1) (291188803521593, 0) (1797253735708399, 0) (by decide) (by decide) (joinRun 2143861251406875 false 1000000000 750000000 250000000 (71914908062843, 1) (2128053471291593, 0) (291188803521593, 0) (by decide) (by decide) (joinRun 2143861251406875 false 750000000 500000000 250000000 (71914908062843, 1) (619704592262843, 0) (2128053471291593, 0) (by decide) (by decide) (joinRun 2143861251406875 false 500000000 250000000 250000000 (71914908062843, 1) (844272529716593, 1) (619704592262843, 0) (by decide) (by decide) sj154_8_0 sj154_8_1) sj154_8_2) sj154_8_3) sj154_8_4)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 4716668255 1768189500 1180289255 0 71914908062843 1 (1797253735708399, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj154_9_0 : run 2143861251406875 true 1496255 (1343319055704131, 0) = (1604377554973400, 0) := by
  rw [← smallRun_eq 2143861251406875 true 1496255 18]
  decide +kernel

private theorem tj154_9 : fullWord 2143861251406875 4716668255 (1343319055704131, 0) (true, 1237940039285007173899321693) = (1090133884800168, 1) := by
  have ht : val true 589396500 1343319055704131 % 2143861251406875 = 1343319055704131 := by
    apply val_ret 2143861251406875 589396500 1343319055704131 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 1496255 (1343319055704131, 0) = (1604377554973400, 0) := by
    exact sj154_9_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 4716668255 589396500 1496255 0 1343319055704131 0 (1604377554973400, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj154_10_0 : run 2143861251406875 false 1496255 (1090133884800168, 1) = (1011267925142124, 0) := by
  rw [← smallRun_eq 2143861251406875 false 1496255 18]
  decide +kernel

private theorem tj154_10 : fullWord 2143861251406875 4716668255 (1090133884800168, 1) (false, 4154823851430524) = (2071590202185425, 1) := by
  have ht : val false 589396500 1090133884800168 % 2143861251406875 = 1090133884800168 := by
    apply val_ret 2143861251406875 589396500 1090133884800168 false 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1496255 (1090133884800168, 1) = (1011267925142124, 0) := by
    exact sj154_10_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 4716668255 589396500 1496255 0 1090133884800168 1 (1011267925142124, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj154_11_0 : run 2143861251406875 true 1496255 (2071590202185425, 1) = (1791458233426367, 1) := by
  rw [← smallRun_eq 2143861251406875 true 1496255 18]
  decide +kernel

private theorem tj154_11 : fullWord 2143861251406875 4716668255 (2071590202185425, 1) (true, 1237940039247779739812264479) = (1450075850403687, 1) := by
  have ht : val true 196465500 2071590202185425 % 2143861251406875 = 2071590202185425 := by
    apply val_ret 2143861251406875 196465500 2071590202185425 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 1496255 (2071590202185425, 1) = (1791458233426367, 1) := by
    exact sj154_11_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 4716668255 196465500 1496255 0 2071590202185425 1 (1791458233426367, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj154_12_0 : run 2143861251406875 false 1496255 (1450075850403687, 1) = (1377124844778891, 0) := by
  rw [← smallRun_eq 2143861251406875 false 1496255 18]
  decide +kernel

private theorem tj154_12 : fullWord 2143861251406875 4716668255 (1450075850403687, 1) (false, 276019109275035345) = (1711866962808429, 0) := by
  have ht : val false 196465500 1450075850403687 % 2143861251406875 = 1450075850403687 := by
    apply val_ret 2143861251406875 196465500 1450075850403687 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1496255 (1450075850403687, 1) = (1377124844778891, 0) := by
    exact sj154_12_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 4716668255 196465500 1496255 0 1450075850403687 1 (1377124844778891, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj154_13_0 : run 2143861251406875 true 234262345 (1550206101299614, 1) = (1711866962808429, 0) := by
  rw [← smallRun_eq 2143861251406875 true 234262345 25]
  decide +kernel

private theorem tj154_13 : fullWord 2143861251406875 4716668255 (1711866962808429, 0) (true, 1237940037650399577652540768) = (648270070589054, 1) := by
  have ht : val true 353637900 1550206101299614 % 2143861251406875 = 1550206101299614 := by
    apply val_ret 2143861251406875 353637900 1550206101299614 true 731435015185876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 234262345 (1550206101299614, 1) = (1711866962808429, 0) := by
    exact sj154_13_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 4716668255 353637900 234262345 0 1550206101299614 1 (1711866962808429, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj154_14_0 : run 2143861251406875 false 250000000 (648270070589054, 1) = (666278034195929, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj154_14_1 : run 2143861251406875 false 250000000 (666278034195929, 0) = (421055968364054, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj154_14_2 : run 2143861251406875 false 250000000 (421055968364054, 1) = (1714795687620929, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj154_14_3 : run 2143861251406875 false 250000000 (1714795687620929, 0) = (365664444044054, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj154_14_4 : run 2143861251406875 false 180289255 (365664444044054, 1) = (104836842721522, 0) := by
  rw [← smallRun_eq 2143861251406875 false 180289255 25]
  decide +kernel

private theorem tj154_14 : fullWord 2143861251406875 4716668255 (648270070589054, 1) (false, 7744654310169576799) = (1044199077430727, 0) := by
  have ht : val false 1768189500 648270070589054 % 2143861251406875 = 648270070589054 := by
    apply val_ret 2143861251406875 1768189500 648270070589054 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1180289255 (648270070589054, 1) = (104836842721522, 0) := by
    exact (joinRun 2143861251406875 false 1180289255 1000000000 180289255 (648270070589054, 1) (365664444044054, 1) (104836842721522, 0) (by decide) (by decide) (joinRun 2143861251406875 false 1000000000 750000000 250000000 (648270070589054, 1) (1714795687620929, 0) (365664444044054, 1) (by decide) (by decide) (joinRun 2143861251406875 false 750000000 500000000 250000000 (648270070589054, 1) (421055968364054, 1) (1714795687620929, 0) (by decide) (by decide) (joinRun 2143861251406875 false 500000000 250000000 250000000 (648270070589054, 1) (666278034195929, 0) (421055968364054, 1) (by decide) (by decide) sj154_14_0 sj154_14_1) sj154_14_2) sj154_14_3) sj154_14_4)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 4716668255 1768189500 1180289255 0 648270070589054 1 (104836842721522, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj154_15_0 : run 2143861251406875 true 1496255 (1044199077430727, 0) = (1643054384270453, 1) := by
  rw [← smallRun_eq 2143861251406875 true 1496255 18]
  decide +kernel

private theorem tj154_15 : fullWord 2143861251406875 4716668255 (1044199077430727, 0) (true, 1237940010345796877563676464) = (2102810069968686, 0) := by
  have ht : val true 589396500 1044199077430727 % 2143861251406875 = 1044199077430727 := by
    apply val_ret 2143861251406875 589396500 1044199077430727 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 1496255 (1044199077430727, 0) = (1643054384270453, 1) := by
    exact sj154_15_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 4716668255 589396500 1496255 0 1044199077430727 0 (1643054384270453, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj154_16_0 : run 2143861251406875 false 1496255 (2102810069968686, 0) = (1893252492435798, 1) := by
  rw [← smallRun_eq 2143861251406875 false 1496255 18]
  decide +kernel

private theorem tj154_16 : fullWord 2143861251406875 4716668255 (2102810069968686, 0) (false, 83637381699544802975) = (1224212008157477, 1) := by
  have ht : val false 196465500 2102810069968686 % 2143861251406875 = 2102810069968686 := by
    apply val_ret 2143861251406875 196465500 2102810069968686 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1496255 (2102810069968686, 0) = (1893252492435798, 1) := by
    exact sj154_16_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 4716668255 196465500 1496255 0 2102810069968686 0 (1893252492435798, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj154_17_0 : run 2143861251406875 true 1496255 (1224212008157477, 1) = (2014942679238203, 1) := by
  rw [← smallRun_eq 2143861251406875 true 1496255 18]
  decide +kernel

private theorem tj154_17 : fullWord 2143861251406875 4716668255 (1224212008157477, 1) (true, 1237939857620400754202048128) = (293199725616975, 0) := by
  have ht : val true 130977000 1224212008157477 % 2143861251406875 = 1224212008157477 := by
    apply val_ret 2143861251406875 130977000 1224212008157477 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 1496255 (1224212008157477, 1) = (2014942679238203, 1) := by
    exact sj154_17_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 4716668255 130977000 1496255 0 1224212008157477 1 (2014942679238203, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj154_18_0 : run 2143861251406875 false 1496255 (293199725616975, 0) = (821998162993050, 0) := by
  rw [← smallRun_eq 2143861251406875 false 1496255 18]
  decide +kernel

private theorem tj154_18 : fullWord 2143861251406875 4716668255 (293199725616975, 0) (false, 284093315901811468799) = (26786054389499, 1) := by
  have ht : val false 1746360 293199725616975 % 2143861251406875 = 293199725616975 := by
    apply val_ret 2143861251406875 1746360 293199725616975 false 1714030304211226 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1496255 (293199725616975, 0) = (821998162993050, 0) := by
    exact sj154_18_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 4716668255 1746360 1496255 0 293199725616975 0 (821998162993050, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj154_19_0 : run 2143861251406875 true 625 (313501334272874, 1) = (26786054389499, 1) := by
  rw [← smallRun_eq 2143861251406875 true 625 7]
  decide +kernel

private theorem tj154_19 : fullWord 2143861251406875 4716668255 (26786054389499, 1) (true, 1237939740653477411682740224) = (1751378036467500, 0) := by
  have ht : val true 83160 313501334272874 % 2143861251406875 = 313501334272874 := by
    apply val_ret 2143861251406875 83160 313501334272874 true 1612949955967351 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 625 (313501334272874, 1) = (26786054389499, 1) := by
    exact sj154_19_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 4716668255 83160 625 0 313501334272874 1 (26786054389499, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj154_20_0 : run 2143861251406875 false 625 (21501586181250, 1) = (1751378036467500, 0) := by
  rw [← smallRun_eq 2143861251406875 false 625 7]
  decide +kernel

private theorem tj154_20 : fullWord 2143861251406875 4716668255 (1751378036467500, 0) (false, 186244810780170239999) = (1559171819204999, 1) := by
  have ht : val false 3960 21501586181250 % 2143861251406875 = 21501586181250 := by
    apply val_ret 2143861251406875 3960 21501586181250 false 54120778311601 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 625 (21501586181250, 1) = (1751378036467500, 0) := by
    exact sj154_20_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 4716668255 3960 625 0 21501586181250 1 (1751378036467500, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj154_21_0 : run 2143861251406875 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
  rw [← smallRun_eq 2143861251406875 true 5 0]
  decide +kernel

private theorem tj154_21 : fullWord 2143861251406875 4716668255 (1559171819204999, 1) (true, 1237939988194438103189684224) = (0, 0) := by
  have ht : val true 10 584689432201874 % 2143861251406875 = 584689432201874 := by
    apply val_ret 2143861251406875 10 584689432201874 true 1024 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
    exact sj154_21_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 4716668255 10 5 0 584689432201874 0 (1559171819204999, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj154_22_0 : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq 2143861251406875 false 1 0]
  decide +kernel

private theorem tj154_22 : fullWord 2143861251406875 4716668255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % 2143861251406875 = 0 := by
    apply val_ret 2143861251406875 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
    exact sj154_22_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 4716668255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c154 : wt ((2^4716668345).descFactorial 22/2143861251406875)%2=0 := by
  have hf := falling22 (2^(4716668345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 4716668345-90+90=4716668345 by decide] at hf
  rw [← fullEval 2143861251406875 22 4716668345 word22 (by decide) (by decide) (by dsimp only [word22]; decide) hf]
  rw [show 4716668345-90=4716668255 by decide]
  simp only [word22, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj154_0, tj154_1, tj154_2, tj154_3, tj154_4, tj154_5, tj154_6, tj154_7, tj154_8, tj154_9, tj154_10, tj154_11, tj154_12, tj154_13, tj154_14, tj154_15, tj154_16, tj154_17, tj154_18, tj154_19, tj154_20, tj154_21, tj154_22]

private theorem sj196_0_0 : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq 2143861251406875 false 1 0]
  decide +kernel

private theorem tj196_0 : fullWord 2143861251406875 6002624255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % 2143861251406875 = 0 := by
    apply val_ret 2143861251406875 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
    exact sj196_0_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 6002624255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj196_1_0 : run 2143861251406875 true 250000000 (110087452613092, 1) = (1206174048812467, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj196_1_1 : run 2143861251406875 true 250000000 (1206174048812467, 0) = (890281968324967, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj196_1_2 : run 2143861251406875 true 250000000 (890281968324967, 0) = (453421444864342, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj196_1_3 : run 2143861251406875 true 250000000 (453421444864342, 0) = (542498254155592, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj196_1_4 : run 2143861251406875 true 70133745 (542498254155592, 1) = (0, 0) := by
  rw [← smallRun_eq 2143861251406875 true 70133745 24]
  decide +kernel

private theorem tj196_1 : fullWord 2143861251406875 6002624255 (0, 0) (true, 1237940039285380274899123993) = (1556707072345226, 0) := by
  have ht : val true 3536379000 110087452613092 % 2143861251406875 = 110087452613092 := by
    apply val_ret 2143861251406875 3536379000 110087452613092 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 1070133745 (110087452613092, 1) = (0, 0) := by
    exact (joinRun 2143861251406875 true 1070133745 1000000000 70133745 (110087452613092, 1) (542498254155592, 1) (0, 0) (by decide) (by decide) (joinRun 2143861251406875 true 1000000000 750000000 250000000 (110087452613092, 1) (453421444864342, 0) (542498254155592, 1) (by decide) (by decide) (joinRun 2143861251406875 true 750000000 500000000 250000000 (110087452613092, 1) (890281968324967, 0) (453421444864342, 0) (by decide) (by decide) (joinRun 2143861251406875 true 500000000 250000000 250000000 (110087452613092, 1) (1206174048812467, 0) (890281968324967, 0) (by decide) (by decide) sj196_1_0 sj196_1_1) sj196_1_2) sj196_1_3) sj196_1_4)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 6002624255 3536379000 1070133745 0 110087452613092 1 (0, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj196_2_0 : run 2143861251406875 false 250000000 (1934834610030268, 1) = (667139099087143, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj196_2_1 : run 2143861251406875 false 250000000 (667139099087143, 0) = (545298989040268, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj196_2_2 : run 2143861251406875 false 250000000 (545298989040268, 0) = (93755308093393, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj196_2_3 : run 2143861251406875 false 250000000 (93755308093393, 1) = (896826864894643, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj196_2_4 : run 2143861251406875 false 70133745 (896826864894643, 1) = (1556707072345226, 0) := by
  rw [← smallRun_eq 2143861251406875 false 70133745 24]
  decide +kernel

private theorem tj196_2 : fullWord 2143861251406875 6002624255 (1556707072345226, 0) (false, 25024) = (343917590560181, 0) := by
  have ht : val false 3536379000 1934834610030268 % 2143861251406875 = 1934834610030268 := by
    apply val_ret 2143861251406875 3536379000 1934834610030268 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1070133745 (1934834610030268, 1) = (1556707072345226, 0) := by
    exact (joinRun 2143861251406875 false 1070133745 1000000000 70133745 (1934834610030268, 1) (896826864894643, 1) (1556707072345226, 0) (by decide) (by decide) (joinRun 2143861251406875 false 1000000000 750000000 250000000 (1934834610030268, 1) (93755308093393, 1) (896826864894643, 1) (by decide) (by decide) (joinRun 2143861251406875 false 750000000 500000000 250000000 (1934834610030268, 1) (545298989040268, 0) (93755308093393, 1) (by decide) (by decide) (joinRun 2143861251406875 false 500000000 250000000 250000000 (1934834610030268, 1) (667139099087143, 0) (545298989040268, 0) (by decide) (by decide) sj196_2_0 sj196_2_1) sj196_2_2) sj196_2_3) sj196_2_4)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 6002624255 3536379000 1070133745 0 1934834610030268 1 (1556707072345226, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj196_3_0 : run 2143861251406875 true 22317745 (1104500102983550, 1) = (343917590560181, 0) := by
  rw [← smallRun_eq 2143861251406875 true 22317745 22]
  decide +kernel

private theorem tj196_3 : fullWord 2143861251406875 6002624255 (343917590560181, 0) (true, 1237940039285380274897434459) = (1409991374725284, 1) := by
  have ht : val true 130977000 1104500102983550 % 2143861251406875 = 1104500102983550 := by
    apply val_ret 2143861251406875 130977000 1104500102983550 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 22317745 (1104500102983550, 1) = (343917590560181, 0) := by
    exact sj196_3_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 6002624255 130977000 22317745 0 1104500102983550 1 (343917590560181, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj196_4_0 : run 2143861251406875 false 250000000 (1367937000120912, 0) = (1241463498859662, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj196_4_1 : run 2143861251406875 false 250000000 (1241463498859662, 0) = (1317261612411537, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj196_4_2 : run 2143861251406875 false 250000000 (1317261612411537, 0) = (1696013411909037, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj196_4_3 : run 2143861251406875 false 250000000 (1696013411909037, 0) = (1007678124537162, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj196_4_4 : run 2143861251406875 false 70133745 (1007678124537162, 0) = (1409991374725284, 1) := by
  rw [← smallRun_eq 2143861251406875 false 70133745 24]
  decide +kernel

private theorem tj196_4 : fullWord 2143861251406875 6002624255 (1409991374725284, 1) (false, 79721795) = (38427827272208, 1) := by
  have ht : val false 1178793000 1367937000120912 % 2143861251406875 = 1367937000120912 := by
    apply val_ret 2143861251406875 1178793000 1367937000120912 false 1429240834271251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1070133745 (1367937000120912, 0) = (1409991374725284, 1) := by
    exact (joinRun 2143861251406875 false 1070133745 1000000000 70133745 (1367937000120912, 0) (1007678124537162, 0) (1409991374725284, 1) (by decide) (by decide) (joinRun 2143861251406875 false 1000000000 750000000 250000000 (1367937000120912, 0) (1696013411909037, 0) (1007678124537162, 0) (by decide) (by decide) (joinRun 2143861251406875 false 750000000 500000000 250000000 (1367937000120912, 0) (1317261612411537, 0) (1696013411909037, 0) (by decide) (by decide) (joinRun 2143861251406875 false 500000000 250000000 250000000 (1367937000120912, 0) (1241463498859662, 0) (1317261612411537, 0) (by decide) (by decide) sj196_4_0 sj196_4_1) sj196_4_2) sj196_4_3) sj196_4_4)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 6002624255 1178793000 1070133745 0 1367937000120912 0 (1409991374725284, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj196_5_0 : run 2143861251406875 true 108659255 (38427827272208, 1) = (992982088018061, 0) := by
  rw [← smallRun_eq 2143861251406875 true 108659255 24]
  decide +kernel

private theorem tj196_5 : fullWord 2143861251406875 6002624255 (38427827272208, 1) (true, 1237940039285380272106956538) = (84963294187452, 1) := by
  have ht : val true 196465500 38427827272208 % 2143861251406875 = 38427827272208 := by
    apply val_ret 2143861251406875 196465500 38427827272208 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 108659255 (38427827272208, 1) = (992982088018061, 0) := by
    exact sj196_5_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 6002624255 196465500 108659255 0 38427827272208 1 (992982088018061, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj196_6_0 : run 2143861251406875 false 108659255 (84963294187452, 1) = (844057504190286, 0) := by
  rw [← smallRun_eq 2143861251406875 false 108659255 24]
  decide +kernel

private theorem tj196_6 : fullWord 2143861251406875 6002624255 (84963294187452, 1) (false, 75289668849) = (1810574106589413, 1) := by
  have ht : val false 196465500 84963294187452 % 2143861251406875 = 84963294187452 := by
    apply val_ret 2143861251406875 196465500 84963294187452 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 108659255 (84963294187452, 1) = (844057504190286, 0) := by
    exact sj196_6_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 6002624255 196465500 108659255 0 84963294187452 1 (844057504190286, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj196_7_0 : run 2143861251406875 true 250000000 (1867988562279376, 1) = (1044889503230626, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj196_7_1 : run 2143861251406875 true 250000000 (1044889503230626, 1) = (1266378971416876, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj196_7_2 : run 2143861251406875 true 250000000 (1266378971416876, 0) = (445131432210001, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj196_7_3 : run 2143861251406875 true 250000000 (445131432210001, 1) = (1071148255125001, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj196_7_4 : run 2143861251406875 true 70133745 (1071148255125001, 1) = (1810574106589413, 1) := by
  rw [← smallRun_eq 2143861251406875 true 70133745 24]
  decide +kernel

private theorem tj196_7 : fullWord 2143861251406875 6002624255 (1810574106589413, 1) (true, 1237940039285378675180735494) = (1046397295065968, 1) := by
  have ht : val true 1768189500 1867988562279376 % 2143861251406875 = 1867988562279376 := by
    apply val_ret 2143861251406875 1768189500 1867988562279376 true 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 1070133745 (1867988562279376, 1) = (1810574106589413, 1) := by
    exact (joinRun 2143861251406875 true 1070133745 1000000000 70133745 (1867988562279376, 1) (1071148255125001, 1) (1810574106589413, 1) (by decide) (by decide) (joinRun 2143861251406875 true 1000000000 750000000 250000000 (1867988562279376, 1) (445131432210001, 1) (1071148255125001, 1) (by decide) (by decide) (joinRun 2143861251406875 true 750000000 500000000 250000000 (1867988562279376, 1) (1266378971416876, 0) (445131432210001, 1) (by decide) (by decide) (joinRun 2143861251406875 true 500000000 250000000 250000000 (1867988562279376, 1) (1044889503230626, 1) (1266378971416876, 0) (by decide) (by decide) sj196_7_0 sj196_7_1) sj196_7_2) sj196_7_3) sj196_7_4)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 6002624255 1768189500 1070133745 0 1867988562279376 1 (1810574106589413, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj196_8_0 : run 2143861251406875 false 250000000 (1602357258307774, 0) = (1639207668463399, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj196_8_1 : run 2143861251406875 false 250000000 (1639207668463399, 1) = (1609223718787774, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj196_8_2 : run 2143861251406875 false 250000000 (1609223718787774, 1) = (647950836589024, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj196_8_3 : run 2143861251406875 false 250000000 (647950836589024, 0) = (1911908550041524, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj196_8_4 : run 2143861251406875 false 70133745 (1911908550041524, 1) = (1046397295065968, 1) := by
  rw [← smallRun_eq 2143861251406875 false 70133745 24]
  decide +kernel

private theorem tj196_8 : fullWord 2143861251406875 6002624255 (1046397295065968, 1) (false, 27188611869880) = (1148422578303506, 0) := by
  have ht : val false 1768189500 1602357258307774 % 2143861251406875 = 1602357258307774 := by
    apply val_ret 2143861251406875 1768189500 1602357258307774 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1070133745 (1602357258307774, 0) = (1046397295065968, 1) := by
    exact (joinRun 2143861251406875 false 1070133745 1000000000 70133745 (1602357258307774, 0) (1911908550041524, 1) (1046397295065968, 1) (by decide) (by decide) (joinRun 2143861251406875 false 1000000000 750000000 250000000 (1602357258307774, 0) (647950836589024, 0) (1911908550041524, 1) (by decide) (by decide) (joinRun 2143861251406875 false 750000000 500000000 250000000 (1602357258307774, 0) (1609223718787774, 1) (647950836589024, 0) (by decide) (by decide) (joinRun 2143861251406875 false 500000000 250000000 250000000 (1602357258307774, 0) (1639207668463399, 1) (1609223718787774, 1) (by decide) (by decide) sj196_8_0 sj196_8_1) sj196_8_2) sj196_8_3) sj196_8_4)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 6002624255 1768189500 1070133745 0 1602357258307774 0 (1046397295065968, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj196_9_0 : run 2143861251406875 true 108659255 (1148422578303506, 0) = (1019688122771525, 1) := by
  rw [← smallRun_eq 2143861251406875 true 108659255 24]
  decide +kernel

private theorem tj196_9 : fullWord 2143861251406875 6002624255 (1148422578303506, 0) (true, 1237940039285007173899321693) = (505444452598293, 0) := by
  have ht : val true 589396500 1148422578303506 % 2143861251406875 = 1148422578303506 := by
    apply val_ret 2143861251406875 589396500 1148422578303506 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 108659255 (1148422578303506, 0) = (1019688122771525, 1) := by
    exact sj196_9_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 6002624255 589396500 108659255 0 1148422578303506 0 (1019688122771525, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj196_10_0 : run 2143861251406875 false 108659255 (505444452598293, 0) = (231682015539624, 0) := by
  rw [← smallRun_eq 2143861251406875 false 108659255 24]
  decide +kernel

private theorem tj196_10 : fullWord 2143861251406875 6002624255 (505444452598293, 0) (false, 4154823851430524) = (1292004292582925, 0) := by
  have ht : val false 589396500 505444452598293 % 2143861251406875 = 505444452598293 := by
    apply val_ret 2143861251406875 589396500 505444452598293 false 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 108659255 (505444452598293, 0) = (231682015539624, 0) := by
    exact sj196_10_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 6002624255 589396500 108659255 0 505444452598293 0 (231682015539624, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj196_11_0 : run 2143861251406875 true 108659255 (1292004292582925, 0) = (1206768801224492, 0) := by
  rw [← smallRun_eq 2143861251406875 true 108659255 24]
  decide +kernel

private theorem tj196_11 : fullWord 2143861251406875 6002624255 (1292004292582925, 0) (true, 1237940039247779739812264479) = (865386418201812, 0) := by
  have ht : val true 196465500 1292004292582925 % 2143861251406875 = 1292004292582925 := by
    apply val_ret 2143861251406875 196465500 1292004292582925 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 108659255 (1292004292582925, 0) = (1206768801224492, 0) := by
    exact sj196_11_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 6002624255 196465500 108659255 0 1292004292582925 0 (1206768801224492, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj196_12_0 : run 2143861251406875 false 108659255 (865386418201812, 0) = (1182228367378266, 1) := by
  rw [← smallRun_eq 2143861251406875 false 108659255 24]
  decide +kernel

private theorem tj196_12 : fullWord 2143861251406875 6002624255 (865386418201812, 0) (false, 276019109275035345) = (1516970485407804, 0) := by
  have ht : val false 196465500 865386418201812 % 2143861251406875 = 865386418201812 := by
    apply val_ret 2143861251406875 196465500 865386418201812 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 108659255 (865386418201812, 0) = (1182228367378266, 1) := by
    exact sj196_12_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 6002624255 196465500 108659255 0 865386418201812 0 (1182228367378266, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj196_13_0 : run 2143861251406875 true 250000000 (1516970485407804, 0) = (19590103417179, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj196_13_1 : run 2143861251406875 true 94417855 (19590103417179, 1) = (380827236895864, 1) := by
  rw [← smallRun_eq 2143861251406875 true 94417855 24]
  decide +kernel

private theorem tj196_13 : fullWord 2143861251406875 6002624255 (1516970485407804, 0) (true, 1237940037650399577652540768) = (1622752457592179, 0) := by
  have ht : val true 353637900 1516970485407804 % 2143861251406875 = 1516970485407804 := by
    apply val_ret 2143861251406875 353637900 1516970485407804 true 731435015185876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 344417855 (1516970485407804, 0) = (380827236895864, 1) := by
    exact (joinRun 2143861251406875 true 344417855 250000000 94417855 (1516970485407804, 0) (19590103417179, 1) (380827236895864, 1) (by decide) (by decide) sj196_13_0 sj196_13_1)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 6002624255 353637900 344417855 0 1516970485407804 0 (380827236895864, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj196_14_0 : run 2143861251406875 false 250000000 (494629797522772, 1) = (955222964560897, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj196_14_1 : run 2143861251406875 false 250000000 (955222964560897, 0) = (1182813735159022, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj196_14_2 : run 2143861251406875 false 250000000 (1182813735159022, 0) = (1142159628595897, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj196_14_3 : run 2143861251406875 false 250000000 (1142159628595897, 0) = (2081361759592147, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj196_14_4 : run 2143861251406875 false 70133745 (2081361759592147, 0) = (1622752457592179, 0) := by
  rw [← smallRun_eq 2143861251406875 false 70133745 24]
  decide +kernel

private theorem tj196_14 : fullWord 2143861251406875 6002624255 (1622752457592179, 0) (false, 7744654310169576799) = (1433992032231977, 1) := by
  have ht : val false 1768189500 494629797522772 % 2143861251406875 = 494629797522772 := by
    apply val_ret 2143861251406875 1768189500 494629797522772 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1070133745 (494629797522772, 1) = (1622752457592179, 0) := by
    exact (joinRun 2143861251406875 false 1070133745 1000000000 70133745 (494629797522772, 1) (2081361759592147, 0) (1622752457592179, 0) (by decide) (by decide) (joinRun 2143861251406875 false 1000000000 750000000 250000000 (494629797522772, 1) (1142159628595897, 0) (2081361759592147, 0) (by decide) (by decide) (joinRun 2143861251406875 false 750000000 500000000 250000000 (494629797522772, 1) (1182813735159022, 0) (1142159628595897, 0) (by decide) (by decide) (joinRun 2143861251406875 false 500000000 250000000 250000000 (494629797522772, 1) (955222964560897, 0) (1182813735159022, 0) (by decide) (by decide) sj196_14_0 sj196_14_1) sj196_14_2) sj196_14_3) sj196_14_4)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 6002624255 1768189500 1070133745 0 494629797522772 1 (1622752457592179, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj196_15_0 : run 2143861251406875 true 108659255 (1433992032231977, 1) = (2032847339071703, 1) := by
  rw [← smallRun_eq 2143861251406875 true 108659255 24]
  decide +kernel

private theorem tj196_15 : fullWord 2143861251406875 6002624255 (1433992032231977, 1) (true, 1237940010345796877563676464) = (348741773363061, 0) := by
  have ht : val true 589396500 1433992032231977 % 2143861251406875 = 1433992032231977 := by
    apply val_ret 2143861251406875 589396500 1433992032231977 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 108659255 (1433992032231977, 1) = (2032847339071703, 1) := by
    exact sj196_15_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 6002624255 589396500 108659255 0 1433992032231977 1 (2032847339071703, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj196_16_0 : run 2143861251406875 false 108659255 (348741773363061, 0) = (723873628032048, 0) := by
  rw [← smallRun_eq 2143861251406875 false 108659255 24]
  decide +kernel

private theorem tj196_16 : fullWord 2143861251406875 6002624255 (348741773363061, 0) (false, 83637381699544802975) = (54833143753727, 0) := by
  have ht : val false 196465500 348741773363061 % 2143861251406875 = 348741773363061 := by
    apply val_ret 2143861251406875 196465500 348741773363061 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 108659255 (348741773363061, 0) = (723873628032048, 0) := by
    exact sj196_16_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 6002624255 196465500 108659255 0 348741773363061 0 (723873628032048, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj196_17_0 : run 2143861251406875 true 22317745 (1820046201837578, 0) = (54833143753727, 0) := by
  rw [← smallRun_eq 2143861251406875 true 22317745 22]
  decide +kernel

private theorem tj196_17 : fullWord 2143861251406875 6002624255 (54833143753727, 0) (true, 1237939857620400754202048128) = (98303248216350, 1) := by
  have ht : val true 130977000 1820046201837578 % 2143861251406875 = 1820046201837578 := by
    apply val_ret 2143861251406875 130977000 1820046201837578 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 22317745 (1820046201837578, 0) = (54833143753727, 0) := by
    exact sj196_17_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 6002624255 130977000 22317745 0 1820046201837578 0 (54833143753727, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj196_18_0 : run 2143861251406875 false 1361425 (237308730791175, 0) = (98303248216350, 1) := by
  rw [← smallRun_eq 2143861251406875 false 1361425 18]
  decide +kernel

private theorem tj196_18 : fullWord 2143861251406875 6002624255 (98303248216350, 1) (false, 284093315901811468799) = (1585957873594499, 1) := by
  have ht : val false 1746360 237308730791175 % 2143861251406875 = 237308730791175 := by
    apply val_ret 2143861251406875 1746360 237308730791175 false 1714030304211226 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1361425 (237308730791175, 0) = (98303248216350, 1) := by
    exact sj196_18_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 6002624255 1746360 1361425 0 237308730791175 0 (98303248216350, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj196_19_0 : run 2143861251406875 true 30865 (1677776676077249, 0) = (1585957873594499, 1) := by
  rw [← smallRun_eq 2143861251406875 true 30865 12]
  decide +kernel

private theorem tj196_19 : fullWord 2143861251406875 6002624255 (1585957873594499, 1) (true, 1237939740653477411682740224) = (971792126865000, 0) := by
  have ht : val true 83160 1677776676077249 % 2143861251406875 = 1677776676077249 := by
    apply val_ret 2143861251406875 83160 1677776676077249 true 1612949955967351 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 30865 (1677776676077249, 0) = (1585957873594499, 1) := by
    exact sj196_19_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 6002624255 83160 30865 0 1677776676077249 0 (1585957873594499, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj196_20_0 : run 2143861251406875 false 815 (971792126865000, 0) = (21501586181250, 1) := by
  rw [← smallRun_eq 2143861251406875 false 815 7]
  decide +kernel

private theorem tj196_20 : fullWord 2143861251406875 6002624255 (971792126865000, 0) (false, 186244810780170239999) = (1559171819204999, 1) := by
  have ht : val false 3960 971792126865000 % 2143861251406875 = 971792126865000 := by
    apply val_ret 2143861251406875 3960 971792126865000 false 54120778311601 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 815 (971792126865000, 0) = (21501586181250, 1) := by
    exact sj196_20_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 6002624255 3960 815 0 971792126865000 0 (21501586181250, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj196_21_0 : run 2143861251406875 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
  rw [← smallRun_eq 2143861251406875 true 5 0]
  decide +kernel

private theorem tj196_21 : fullWord 2143861251406875 6002624255 (1559171819204999, 1) (true, 1237939988194438103189684224) = (0, 0) := by
  have ht : val true 10 584689432201874 % 2143861251406875 = 584689432201874 := by
    apply val_ret 2143861251406875 10 584689432201874 true 1024 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
    exact sj196_21_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 6002624255 10 5 0 584689432201874 0 (1559171819204999, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj196_22_0 : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq 2143861251406875 false 1 0]
  decide +kernel

private theorem tj196_22 : fullWord 2143861251406875 6002624255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % 2143861251406875 = 0 := by
    apply val_ret 2143861251406875 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
    exact sj196_22_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 6002624255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c196 : wt ((2^6002624345).descFactorial 22/2143861251406875)%2=0 := by
  have hf := falling22 (2^(6002624345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 6002624345-90+90=6002624345 by decide] at hf
  rw [← fullEval 2143861251406875 22 6002624345 word22 (by decide) (by decide) (by dsimp only [word22]; decide) hf]
  rw [show 6002624345-90=6002624255 by decide]
  simp only [word22, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj196_0, tj196_1, tj196_2, tj196_3, tj196_4, tj196_5, tj196_6, tj196_7, tj196_8, tj196_9, tj196_10, tj196_11, tj196_12, tj196_13, tj196_14, tj196_15, tj196_16, tj196_17, tj196_18, tj196_19, tj196_20, tj196_21, tj196_22]

private theorem sj217_0_0 : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq 2143861251406875 false 1 0]
  decide +kernel

private theorem tj217_0 : fullWord 2143861251406875 6645602255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % 2143861251406875 = 0 := by
    apply val_ret 2143861251406875 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
    exact sj217_0_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 6645602255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj217_1_0 : run 2143861251406875 true 250000000 (1864155749218717, 0) = (816381094011217, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj217_1_1 : run 2143861251406875 true 177155745 (816381094011217, 1) = (0, 0) := by
  rw [← smallRun_eq 2143861251406875 true 177155745 25]
  decide +kernel

private theorem tj217_1 : fullWord 2143861251406875 6645602255 (0, 0) (true, 1237940039285380274899123993) = (1166914117543976, 0) := by
  have ht : val true 3536379000 1864155749218717 % 2143861251406875 = 1864155749218717 := by
    apply val_ret 2143861251406875 3536379000 1864155749218717 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 427155745 (1864155749218717, 0) = (0, 0) := by
    exact (joinRun 2143861251406875 true 427155745 250000000 177155745 (1864155749218717, 0) (816381094011217, 1) (0, 0) (by decide) (by decide) sj217_1_0 sj217_1_1)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 6645602255 3536379000 427155745 0 1864155749218717 0 (0, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj217_2_0 : run 2143861251406875 false 250000000 (570559268225893, 1) = (1446725008689643, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj217_2_1 : run 2143861251406875 false 177155745 (1446725008689643, 0) = (1166914117543976, 0) := by
  rw [← smallRun_eq 2143861251406875 false 177155745 25]
  decide +kernel

private theorem tj217_2 : fullWord 2143861251406875 6645602255 (1166914117543976, 0) (false, 25024) = (1123503500162681, 1) := by
  have ht : val false 3536379000 570559268225893 % 2143861251406875 = 570559268225893 := by
    apply val_ret 2143861251406875 3536379000 570559268225893 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 427155745 (570559268225893, 1) = (1166914117543976, 0) := by
    exact (joinRun 2143861251406875 false 427155745 250000000 177155745 (570559268225893, 1) (1446725008689643, 0) (1166914117543976, 0) (by decide) (by decide) sj217_2_0 sj217_2_1)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 6645602255 3536379000 427155745 0 570559268225893 1 (1166914117543976, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj217_3_0 : run 2143861251406875 true 96752255 (1123503500162681, 1) = (2078982489986675, 0) := by
  rw [← smallRun_eq 2143861251406875 true 96752255 24]
  decide +kernel

private theorem tj217_3 : fullWord 2143861251406875 6645602255 (1123503500162681, 1) (true, 1237940039285380274897434459) = (240612510321534, 1) := by
  have ht : val true 130977000 1123503500162681 % 2143861251406875 = 1123503500162681 := by
    apply val_ret 2143861251406875 130977000 1123503500162681 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 96752255 (1123503500162681, 1) = (2078982489986675, 0) := by
    exact sj217_3_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 6645602255 130977000 96752255 0 1123503500162681 1 (2078982489986675, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj217_4_0 : run 2143861251406875 false 250000000 (783247567919037, 0) = (656774066657787, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj217_4_1 : run 2143861251406875 false 177155745 (656774066657787, 0) = (240612510321534, 1) := by
  rw [← smallRun_eq 2143861251406875 false 177155745 25]
  decide +kernel

private theorem tj217_4 : fullWord 2143861251406875 6645602255 (240612510321534, 1) (false, 79721795) = (1597599646477208, 0) := by
  have ht : val false 1178793000 783247567919037 % 2143861251406875 = 783247567919037 := by
    apply val_ret 2143861251406875 1178793000 783247567919037 false 1429240834271251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 427155745 (783247567919037, 0) = (240612510321534, 1) := by
    exact (joinRun 2143861251406875 false 427155745 250000000 177155745 (783247567919037, 0) (656774066657787, 0) (240612510321534, 1) (by decide) (by decide) sj217_4_0 sj217_4_1)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 6645602255 1178793000 427155745 0 783247567919037 0 (240612510321534, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj217_5_0 : run 2143861251406875 true 34224745 (1187878565418686, 0) = (1597599646477208, 0) := by
  rw [← smallRun_eq 2143861251406875 true 34224745 23]
  decide +kernel

private theorem tj217_5 : fullWord 2143861251406875 6645602255 (1597599646477208, 0) (true, 1237940039285380272106956538) = (279859771588077, 1) := by
  have ht : val true 196465500 1187878565418686 % 2143861251406875 = 1187878565418686 := by
    apply val_ret 2143861251406875 196465500 1187878565418686 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 34224745 (1187878565418686, 0) = (1597599646477208, 0) := by
    exact sj217_5_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 6645602255 196465500 34224745 0 1187878565418686 0 (1597599646477208, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj217_6_0 : run 2143861251406875 false 34224745 (1038953981590911, 0) = (279859771588077, 1) := by
  rw [← smallRun_eq 2143861251406875 false 34224745 23]
  decide +kernel

private theorem tj217_6 : fullWord 2143861251406875 6645602255 (279859771588077, 1) (false, 75289668849) = (2005470583990038, 0) := by
  have ht : val false 196465500 1038953981590911 % 2143861251406875 = 1038953981590911 := by
    apply val_ret 2143861251406875 196465500 1038953981590911 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 34224745 (1038953981590911, 0) = (279859771588077, 1) := by
    exact sj217_6_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 6645602255 196465500 34224745 0 1038953981590911 0 (279859771588077, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj217_7_0 : run 2143861251406875 true 250000000 (1283299130077501, 0) = (460200071028751, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj217_7_1 : run 2143861251406875 true 177155745 (460200071028751, 1) = (2005470583990038, 0) := by
  rw [← smallRun_eq 2143861251406875 true 177155745 25]
  decide +kernel

private theorem tj217_7 : fullWord 2143861251406875 6645602255 (2005470583990038, 0) (true, 1237940039285378675180735494) = (461707862864093, 1) := by
  have ht : val true 1768189500 1283299130077501 % 2143861251406875 = 1283299130077501 := by
    apply val_ret 2143861251406875 1768189500 1283299130077501 true 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 427155745 (1283299130077501, 0) = (2005470583990038, 0) := by
    exact (joinRun 2143861251406875 true 427155745 250000000 177155745 (1283299130077501, 0) (460200071028751, 1) (2005470583990038, 0) (by decide) (by decide) sj217_7_0 sj217_7_1)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 6645602255 1768189500 427155745 0 1283299130077501 0 (2005470583990038, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj217_8_0 : run 2143861251406875 false 250000000 (432978393904024, 1) = (469828804059649, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj217_8_1 : run 2143861251406875 false 177155745 (469828804059649, 0) = (461707862864093, 1) := by
  rw [← smallRun_eq 2143861251406875 false 177155745 25]
  decide +kernel

private theorem tj217_8 : fullWord 2143861251406875 6645602255 (461707862864093, 1) (false, 27188611869880) = (2122904965306631, 1) := by
  have ht : val false 1768189500 432978393904024 % 2143861251406875 = 432978393904024 := by
    apply val_ret 2143861251406875 1768189500 432978393904024 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 427155745 (432978393904024, 1) = (461707862864093, 1) := by
    exact (joinRun 2143861251406875 false 427155745 250000000 177155745 (432978393904024, 1) (469828804059649, 0) (461707862864093, 1) (by decide) (by decide) sj217_8_0 sj217_8_1)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 6645602255 1768189500 427155745 0 432978393904024 1 (461707862864093, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj217_9_0 : run 2143861251406875 true 250000000 (1799274032374025, 1) = (1623230661924650, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj217_9_1 : run 2143861251406875 true 177155745 (1623230661924650, 0) = (2122904965306631, 1) := by
  rw [← smallRun_eq 2143861251406875 true 177155745 25]
  decide +kernel

private theorem tj217_9 : fullWord 2143861251406875 6645602255 (2122904965306631, 1) (true, 1237940039285007173899321693) = (1285030362200793, 0) := by
  have ht : val true 589396500 1799274032374025 % 2143861251406875 = 1799274032374025 := by
    apply val_ret 2143861251406875 589396500 1799274032374025 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 427155745 (1799274032374025, 1) = (2122904965306631, 1) := by
    exact (joinRun 2143861251406875 true 427155745 250000000 177155745 (1799274032374025, 1) (1623230661924650, 0) (2122904965306631, 1) (by decide) (by decide) sj217_9_0 sj217_9_1)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 6645602255 589396500 427155745 0 1799274032374025 1 (2122904965306631, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj217_10_0 : run 2143861251406875 false 250000000 (1985750312145249, 0) = (626681201460249, 1) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj217_10_1 : run 2143861251406875 false 177155745 (626681201460249, 1) = (1285030362200793, 0) := by
  rw [← smallRun_eq 2143861251406875 false 177155745 25]
  decide +kernel

private theorem tj217_10 : fullWord 2143861251406875 6645602255 (1285030362200793, 0) (false, 4154823851430524) = (902211337781675, 0) := by
  have ht : val false 589396500 1985750312145249 % 2143861251406875 = 1985750312145249 := by
    apply val_ret 2143861251406875 589396500 1985750312145249 false 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 427155745 (1985750312145249, 0) = (1285030362200793, 0) := by
    exact (joinRun 2143861251406875 false 427155745 250000000 177155745 (1985750312145249, 0) (626681201460249, 1) (1285030362200793, 0) (by decide) (by decide) sj217_10_0 sj217_10_1)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 6645602255 589396500 427155745 0 1985750312145249 0 (1285030362200793, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj217_11_0 : run 2143861251406875 true 34224745 (1986354710826992, 0) = (902211337781675, 0) := by
  rw [← smallRun_eq 2143861251406875 true 34224745 23]
  decide +kernel

private theorem tj217_11 : fullWord 2143861251406875 6645602255 (902211337781675, 0) (true, 1237940039247779739812264479) = (1644972327804312, 1) := by
  have ht : val true 196465500 1986354710826992 % 2143861251406875 = 1986354710826992 := by
    apply val_ret 2143861251406875 196465500 1986354710826992 true 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 34224745 (1986354710826992, 0) = (902211337781675, 0) := by
    exact sj217_11_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 6645602255 196465500 34224745 0 1986354710826992 0 (902211337781675, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj217_12_0 : run 2143861251406875 false 34224745 (12849502974516, 1) = (1644972327804312, 1) := by
  rw [← smallRun_eq 2143861251406875 false 34224745 23]
  decide +kernel

private theorem tj217_12 : fullWord 2143861251406875 6645602255 (1644972327804312, 1) (false, 276019109275035345) = (347591621004054, 1) := by
  have ht : val false 196465500 12849502974516 % 2143861251406875 = 12849502974516 := by
    apply val_ret 2143861251406875 196465500 12849502974516 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 34224745 (12849502974516, 1) = (1644972327804312, 1) := by
    exact sj217_12_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 6645602255 196465500 34224745 0 12849502974516 1 (1644972327804312, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj217_13_0 : run 2143861251406875 true 250000000 (347591621004054, 1) = (994072490420304, 0) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj217_13_1 : run 2143861251406875 true 30120055 (994072490420304, 0) = (1939999056100864, 0) := by
  rw [← smallRun_eq 2143861251406875 true 30120055 22]
  decide +kernel

private theorem tj217_13 : fullWord 2143861251406875 6645602255 (347591621004054, 1) (true, 1237940037650399577652540768) = (1038063025390304, 0) := by
  have ht : val true 353637900 347591621004054 % 2143861251406875 = 347591621004054 := by
    apply val_ret 2143861251406875 353637900 347591621004054 true 731435015185876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 280120055 (347591621004054, 1) = (1939999056100864, 0) := by
    exact (joinRun 2143861251406875 true 280120055 250000000 30120055 (347591621004054, 1) (994072490420304, 0) (1939999056100864, 0) (by decide) (by decide) sj217_13_0 sj217_13_1)
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 6645602255 353637900 280120055 0 347591621004054 1 (1939999056100864, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj217_14_0 : run 2143861251406875 false 250000000 (689526274923397, 1) = (1150119441961522, 0) := by
  rw [← smallRun_eq 2143861251406875 false 250000000 25]
  decide +kernel

private theorem sj217_14_1 : run 2143861251406875 false 177155745 (1150119441961522, 0) = (1038063025390304, 0) := by
  rw [← smallRun_eq 2143861251406875 false 177155745 25]
  decide +kernel

private theorem tj217_14 : fullWord 2143861251406875 6645602255 (1038063025390304, 0) (false, 7744654310169576799) = (1628888509632602, 0) := by
  have ht : val false 1768189500 689526274923397 % 2143861251406875 = 689526274923397 := by
    apply val_ret 2143861251406875 1768189500 689526274923397 false 2017751766030001 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 427155745 (689526274923397, 1) = (1038063025390304, 0) := by
    exact (joinRun 2143861251406875 false 427155745 250000000 177155745 (689526274923397, 1) (1150119441961522, 0) (1038063025390304, 0) (by decide) (by decide) sj217_14_0 sj217_14_1)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 6645602255 1768189500 427155745 0 689526274923397 1 (1038063025390304, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj217_15_0 : run 2143861251406875 true 250000000 (83882565065453, 0) = (490851127072328, 1) := by
  rw [← smallRun_eq 2143861251406875 true 250000000 25]
  decide +kernel

private theorem sj217_15_1 : run 2143861251406875 true 177155745 (490851127072328, 1) = (1628888509632602, 0) := by
  rw [← smallRun_eq 2143861251406875 true 177155745 25]
  decide +kernel

private theorem tj217_15 : fullWord 2143861251406875 6645602255 (1628888509632602, 0) (true, 1237940010345796877563676464) = (543638250763686, 1) := by
  have ht : val true 589396500 83882565065453 % 2143861251406875 = 83882565065453 := by
    apply val_ret 2143861251406875 589396500 83882565065453 true 588510931758751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 427155745 (83882565065453, 0) = (1628888509632602, 0) := by
    exact (joinRun 2143861251406875 true 427155745 250000000 177155745 (83882565065453, 0) (490851127072328, 1) (1628888509632602, 0) (by decide) (by decide) sj217_15_0 sj217_15_1)
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 6645602255 589396500 427155745 0 83882565065453 0 (1628888509632602, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj217_16_0 : run 2143861251406875 false 34224745 (139184195830173, 0) = (543638250763686, 1) := by
  rw [← smallRun_eq 2143861251406875 false 34224745 23]
  decide +kernel

private theorem tj217_16 : fullWord 2143861251406875 6645602255 (543638250763686, 1) (false, 83637381699544802975) = (1614004962958727, 0) := by
  have ht : val false 196465500 139184195830173 % 2143861251406875 = 139184195830173 := by
    apply val_ret 2143861251406875 196465500 139184195830173 false 826717737470626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 34224745 (139184195830173, 0) = (543638250763686, 1) := by
    exact sj217_16_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 6645602255 196465500 34224745 0 139184195830173 0 (543638250763686, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj217_17_0 : run 2143861251406875 true 96752255 (1614004962958727, 0) = (650667337433828, 1) := by
  rw [← smallRun_eq 2143861251406875 true 96752255 24]
  decide +kernel

private theorem tj217_17 : fullWord 2143861251406875 6645602255 (1614004962958727, 0) (true, 1237939857620400754202048128) = (1072785635219475, 0) := by
  have ht : val true 130977000 1614004962958727 % 2143861251406875 = 1614004962958727 := by
    apply val_ret 2143861251406875 130977000 1614004962958727 true 2064458982836251 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 96752255 (1614004962958727, 0) = (650667337433828, 1) := by
    exact sj217_17_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) true 6645602255 130977000 96752255 0 1614004962958727 0 (650667337433828, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj217_18_0 : run 2143861251406875 false 1043905 (1016894640393675, 0) = (1072785635219475, 0) := by
  rw [← smallRun_eq 2143861251406875 false 1043905 17]
  decide +kernel

private theorem tj217_18 : fullWord 2143861251406875 6645602255 (1072785635219475, 0) (false, 284093315901811468799) = (221682531790124, 0) := by
  have ht : val false 1746360 1016894640393675 % 2143861251406875 = 1016894640393675 := by
    apply val_ret 2143861251406875 1746360 1016894640393675 false 1714030304211226 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1043905 (1016894640393675, 0) = (1072785635219475, 0) := by
    exact sj217_18_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) false 6645602255 1746360 1043905 0 1016894640393675 0 (1072785635219475, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj217_19_0 : run 2143861251406875 true 45985 (1287983721275999, 0) = (221682531790124, 0) := by
  rw [← smallRun_eq 2143861251406875 true 45985 13]
  decide +kernel

private theorem tj217_19 : fullWord 2143861251406875 6645602255 (221682531790124, 0) (true, 1237939740653477411682740224) = (581999172063750, 1) := by
  have ht : val true 83160 1287983721275999 % 2143861251406875 = 1287983721275999 := by
    apply val_ret 2143861251406875 83160 1287983721275999 true 1612949955967351 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 45985 (1287983721275999, 0) = (221682531790124, 0) := by
    exact sj217_19_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 6645602255 83160 45985 0 1287983721275999 0 (221682531790124, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj217_20_0 : run 2143861251406875 false 1535 (581999172063750, 1) = (21501586181250, 1) := by
  rw [← smallRun_eq 2143861251406875 false 1535 8]
  decide +kernel

private theorem tj217_20 : fullWord 2143861251406875 6645602255 (581999172063750, 1) (false, 186244810780170239999) = (1559171819204999, 1) := by
  have ht : val false 3960 581999172063750 % 2143861251406875 = 581999172063750 := by
    apply val_ret 2143861251406875 3960 581999172063750 false 54120778311601 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1535 (581999172063750, 1) = (21501586181250, 1) := by
    exact sj217_20_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 6645602255 3960 1535 0 581999172063750 1 (21501586181250, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj217_21_0 : run 2143861251406875 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
  rw [← smallRun_eq 2143861251406875 true 5 0]
  decide +kernel

private theorem tj217_21 : fullWord 2143861251406875 6645602255 (1559171819204999, 1) (true, 1237939988194438103189684224) = (0, 0) := by
  have ht : val true 10 584689432201874 % 2143861251406875 = 584689432201874 := by
    apply val_ret 2143861251406875 10 584689432201874 true 1024 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 true 5 (584689432201874, 0) = (1559171819204999, 1) := by
    exact sj217_21_0
  unfold fullWord
  rw [run_backward 2143861251406875 (by decide) true 6645602255 10 5 0 584689432201874 0 (1559171819204999, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj217_22_0 : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq 2143861251406875 false 1 0]
  decide +kernel

private theorem tj217_22 : fullWord 2143861251406875 6645602255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % 2143861251406875 = 0 := by
    apply val_ret 2143861251406875 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 2143861251406875 false 1 (0, 0) = (0, 0) := by
    exact sj217_22_0
  unfold fullWord
  rw [run_forward 2143861251406875 (by decide) false 6645602255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c217 : wt ((2^6645602345).descFactorial 22/2143861251406875)%2=0 := by
  have hf := falling22 (2^(6645602345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 6645602345-90+90=6645602345 by decide] at hf
  rw [← fullEval 2143861251406875 22 6645602345 word22 (by decide) (by decide) (by dsimp only [word22]; decide) hf]
  rw [show 6645602345-90=6645602255 by decide]
  simp only [word22, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj217_0, tj217_1, tj217_2, tj217_3, tj217_4, tj217_5, tj217_6, tj217_7, tj217_8, tj217_9, tj217_10, tj217_11, tj217_12, tj217_13, tj217_14, tj217_15, tj217_16, tj217_17, tj217_18, tj217_19, tj217_20, tj217_21, tj217_22]

theorem finite_22 (r : ℕ) (hr : r ∈ ([858800345, 1501778345, 3430712345, 4073690345, 4716668345, 6002624345, 6645602345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c28
  · exact c49
  · exact c112
  · exact c133
  · exact c154
  · exact c196
  · exact c217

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


private theorem sj7_0_0 : run 49308808782358125 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq 49308808782358125 false 1 0]
  decide +kernel

private theorem tj7_0 : fullWord 49308808782358125 215822255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % 49308808782358125 = 0 := by
    apply val_ret 49308808782358125 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 1 (0, 0) = (0, 0) := by
    exact sj7_0_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 215822255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_1_0 : run 49308808782358125 true 215822255 (0, 0) = (18625252805672467, 0) := by
  rw [← smallRun_eq 49308808782358125 true 215822255 25]
  decide +kernel

private theorem tj7_1 : fullWord 49308808782358125 215822255 (0, 0) (true, 1237940039285380274899123971) = (43654346190880204, 1) := by
  have ht : val true 3536379000 0 % 49308808782358125 = 0 := by
    apply val_ret 49308808782358125 3536379000 0 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 215822255 (0, 0) = (18625252805672467, 0) := by
    exact sj7_1_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) true 215822255 3536379000 215822255 0 0 0 (18625252805672467, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_2_0 : run 49308808782358125 false 215822255 (43654346190880204, 1) = (24654556237222847, 0) := by
  rw [← smallRun_eq 49308808782358125 false 215822255 25]
  decide +kernel

private theorem tj7_2 : fullWord 49308808782358125 215822255 (43654346190880204, 1) (false, 30106) = (14820481349121459, 0) := by
  have ht : val false 3536379000 43654346190880204 % 49308808782358125 = 43654346190880204 := by
    apply val_ret 49308808782358125 3536379000 43654346190880204 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 215822255 (43654346190880204, 1) = (24654556237222847, 0) := by
    exact sj7_2_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 215822255 3536379000 215822255 0 43654346190880204 1 (24654556237222847, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_3_0 : run 49308808782358125 true 215822255 (14820481349121459, 0) = (41953831009785154, 1) := by
  rw [← smallRun_eq 49308808782358125 true 215822255 25]
  decide +kernel

private theorem tj7_3 : fullWord 49308808782358125 215822255 (14820481349121459, 0) (true, 1237940039285380274896883909) = (25806826676103780, 1) := by
  have ht : val true 707275800 14820481349121459 % 49308808782358125 = 14820481349121459 := by
    apply val_ret 49308808782358125 707275800 14820481349121459 true 29585285269414876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 215822255 (14820481349121459, 0) = (41953831009785154, 1) := by
    exact sj7_3_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) true 215822255 707275800 215822255 0 14820481349121459 0 (41953831009785154, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_4_0 : run 49308808782358125 false 215822255 (25806826676103780, 1) = (25208364652437165, 1) := by
  rw [← smallRun_eq 49308808782358125 false 215822255 25]
  decide +kernel

private theorem tj7_4 : fullWord 49308808782358125 215822255 (25806826676103780, 1) (false, 116896625) = (42884382518152835, 1) := by
  have ht : val false 235758600 25806826676103780 % 49308808782358125 = 25806826676103780 := by
    apply val_ret 49308808782358125 235758600 25806826676103780 false 42734300944710376 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 215822255 (25806826676103780, 1) = (25208364652437165, 1) := by
    exact sj7_4_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 215822255 235758600 215822255 0 25806826676103780 1 (25208364652437165, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_5_0 : run 49308808782358125 true 215822255 (42884382518152835, 1) = (12021524816889872, 0) := by
  rw [← smallRun_eq 49308808782358125 true 215822255 25]
  decide +kernel

private theorem tj7_5 : fullWord 49308808782358125 215822255 (42884382518152835, 1) (true, 1237940039285380270353077026) = (31787262820103229, 1) := by
  have ht : val true 1178793000 42884382518152835 % 49308808782358125 = 42884382518152835 := by
    apply val_ret 49308808782358125 1178793000 42884382518152835 true 16436269594119376 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 215822255 (42884382518152835, 1) = (12021524816889872, 0) := by
    exact sj7_5_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) true 215822255 1178793000 215822255 0 42884382518152835 1 (12021524816889872, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_6_0 : run 49308808782358125 false 177108745 (47991804567614172, 1) = (31787262820103229, 1) := by
  rw [← smallRun_eq 49308808782358125 false 177108745 25]
  decide +kernel

private theorem tj7_6 : fullWord 49308808782358125 215822255 (31787262820103229, 1) (false, 136717357941) = (21769787103335469, 0) := by
  have ht : val false 196465500 47991804567614172 % 49308808782358125 = 47991804567614172 := by
    apply val_ret 49308808782358125 196465500 47991804567614172 false 35128497759980626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 177108745 (47991804567614172, 1) = (31787262820103229, 1) := by
    exact sj7_6_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) false 215822255 196465500 177108745 0 47991804567614172 1 (31787262820103229, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_7_0 : run 49308808782358125 true 215822255 (21769787103335469, 0) = (25006569633826834, 1) := by
  rw [← smallRun_eq 49308808782358125 true 215822255 25]
  decide +kernel

private theorem tj7_7 : fullWord 49308808782358125 215822255 (21769787103335469, 0) (true, 1237940039285377018808020794) = (43654976890563235, 1) := by
  have ht : val true 353637900 21769787103335469 % 49308808782358125 = 21769787103335469 := by
    apply val_ret 49308808782358125 353637900 21769787103335469 true 30745492534882126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 215822255 (21769787103335469, 0) = (25006569633826834, 1) := by
    exact sj7_7_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) true 215822255 353637900 215822255 0 21769787103335469 0 (25006569633826834, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_8_0 : run 49308808782358125 false 215822255 (43654976890563235, 1) = (31059133707187730, 0) := by
  rw [← smallRun_eq 49308808782358125 false 215822255 25]
  decide +kernel

private theorem tj7_8 : fullWord 49308808782358125 215822255 (43654976890563235, 1) (false, 62382416421940) = (33673178146030335, 0) := by
  have ht : val false 353637900 43654976890563235 % 49308808782358125 = 43654976890563235 := by
    apply val_ret 49308808782358125 353637900 43654976890563235 false 30745492534882126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 215822255 (43654976890563235, 1) = (31059133707187730, 0) := by
    exact sj7_8_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 215822255 353637900 215822255 0 43654976890563235 1 (31059133707187730, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_9_0 : run 49308808782358125 true 215822255 (33673178146030335, 0) = (44506005309852997, 1) := by
  rw [← smallRun_eq 49308808782358125 true 215822255 25]
  decide +kernel

private theorem tj7_9 : fullWord 49308808782358125 215822255 (33673178146030335, 0) (true, 1237940039284409024438184311) = (36827434588518639, 0) := by
  have ht : val true 1768189500 33673178146030335 % 49308808782358125 = 33673178146030335 := by
    apply val_ret 49308808782358125 1768189500 33673178146030335 true 40607254291353751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 215822255 (33673178146030335, 0) = (44506005309852997, 1) := by
    exact sj7_9_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) true 215822255 1768189500 215822255 0 33673178146030335 0 (44506005309852997, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_10_0 : run 49308808782358125 false 177108745 (37047072444356052, 1) = (36827434588518639, 0) := by
  rw [← smallRun_eq 49308808782358125 false 177108745 25]
  decide +kernel

private theorem tj7_10 : fullWord 49308808782358125 215822255 (36827434588518639, 0) (false, 12363045847086206) = (36557587956769229, 0) := by
  have ht : val false 196465500 37047072444356052 % 49308808782358125 = 37047072444356052 := by
    apply val_ret 49308808782358125 196465500 37047072444356052 false 35128497759980626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 177108745 (37047072444356052, 1) = (36827434588518639, 0) := by
    exact sj7_10_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) false 215822255 196465500 177108745 0 37047072444356052 1 (36827434588518639, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_11_0 : run 49308808782358125 true 19936345 (8388242535592139, 1) = (36557587956769229, 0) := by
  rw [← smallRun_eq 49308808782358125 true 19936345 22]
  decide +kernel

private theorem tj7_11 : fullWord 49308808782358125 215822255 (36557587956769229, 0) (true, 1237940039156373615080792929) = (36172440091381815, 1) := by
  have ht : val true 117879300 8388242535592139 % 49308808782358125 = 8388242535592139 := by
    apply val_ret 49308808782358125 117879300 8388242535592139 true 37320000372529876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 19936345 (8388242535592139, 1) = (36557587956769229, 0) := by
    exact sj7_11_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 215822255 117879300 19936345 0 8388242535592139 1 (36557587956769229, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_12_0 : run 49308808782358125 false 19936345 (28034949548210670, 1) = (36172440091381815, 1) := by
  rw [← smallRun_eq 49308808782358125 false 19936345 22]
  decide +kernel

private theorem tj7_12 : fullWord 49308808782358125 215822255 (36172440091381815, 1) (false, 1103230881185949735) = (35880104092739190, 0) := by
  have ht : val false 39293100 28034949548210670 % 49308808782358125 = 28034949548210670 := by
    apply val_ret 49308808782358125 39293100 28034949548210670 false 39511502985079126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 19936345 (28034949548210670, 1) = (36172440091381815, 1) := by
    exact sj7_12_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) false 215822255 39293100 19936345 0 28034949548210670 1 (36172440091381815, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_13_0 : run 49308808782358125 true 215822255 (35880104092739190, 0) = (5360343061273387, 0) := by
  rw [← smallRun_eq 49308808782358125 true 215822255 25]
  decide +kernel

private theorem tj7_13 : fullWord 49308808782358125 215822255 (35880104092739190, 0) (true, 1237940031577979173601763156) = (37827444210643594, 0) := by
  have ht : val true 1768189500 35880104092739190 % 49308808782358125 = 35880104092739190 := by
    apply val_ret 49308808782358125 1768189500 35880104092739190 true 40607254291353751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 215822255 (35880104092739190, 0) = (5360343061273387, 0) := by
    exact sj7_13_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) true 215822255 1768189500 215822255 0 35880104092739190 0 (5360343061273387, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_14_0 : run 49308808782358125 false 215822255 (37827444210643594, 0) = (11800974803276867, 0) := by
  rw [← smallRun_eq 49308808782358125 false 215822255 25]
  decide +kernel

private theorem tj7_14 : fullWord 49308808782358125 215822255 (37827444210643594, 0) (false, 43714229649594412831) = (17575900953770289, 0) := by
  have ht : val false 1768189500 37827444210643594 % 49308808782358125 = 37827444210643594 := by
    apply val_ret 49308808782358125 1768189500 37827444210643594 false 40607254291353751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 215822255 (37827444210643594, 0) = (11800974803276867, 0) := by
    exact sj7_14_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 215822255 1768189500 215822255 0 37827444210643594 0 (11800974803276867, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_15_0 : run 49308808782358125 true 215822255 (17575900953770289, 0) = (34418009776509469, 1) := by
  rw [← smallRun_eq 49308808782358125 true 215822255 25]
  decide +kernel

private theorem tj7_15 : fullWord 49308808782358125 215822255 (17575900953770289, 0) (true, 1237939839963402053832986864) = (37794270064080795, 0) := by
  have ht : val true 353637900 17575900953770289 % 49308808782358125 = 17575900953770289 := by
    apply val_ret 49308808782358125 353637900 17575900953770289 true 30745492534882126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 215822255 (17575900953770289, 0) = (34418009776509469, 1) := by
    exact sj7_15_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) true 215822255 353637900 215822255 0 17575900953770289 0 (34418009776509469, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_16_0 : run 49308808782358125 false 19936345 (14859968343443310, 1) = (37794270064080795, 0) := by
  rw [← smallRun_eq 49308808782358125 false 19936345 22]
  decide +kernel

private theorem tj7_16 : fullWord 49308808782358125 215822255 (37794270064080795, 0) (false, 720308216440924653695) = (23371054036465760, 1) := by
  have ht : val false 117879300 14859968343443310 % 49308808782358125 = 14859968343443310 := by
    apply val_ret 49308808782358125 117879300 14859968343443310 false 37320000372529876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 19936345 (14859968343443310, 1) = (37794270064080795, 0) := by
    exact sj7_16_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) false 215822255 117879300 19936345 0 14859968343443310 1 (37794270064080795, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_17_0 : run 49308808782358125 true 215822255 (23371054036465760, 1) = (43584183695717522, 1) := by
  rw [← smallRun_eq 49308808782358125 true 215822255 25]
  decide +kernel

private theorem tj7_17 : fullWord 49308808782358125 215822255 (23371054036465760, 1) (true, 1237938017598003364216382656) = (37286580133557459, 0) := by
  have ht : val true 392931000 23371054036465760 % 49308808782358125 = 23371054036465760 := by
    apply val_ret 49308808782358125 392931000 23371054036465760 true 38351295719611876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 215822255 (23371054036465760, 1) = (43584183695717522, 1) := by
    exact sj7_17_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) true 215822255 392931000 215822255 0 23371054036465760 1 (43584183695717522, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_18_0 : run 49308808782358125 false 46131745 (43222191663030687, 1) = (37286580133557459, 0) := by
  rw [← smallRun_eq 49308808782358125 false 46131745 23]
  decide +kernel

private theorem tj7_18 : fullWord 49308808782358125 215822255 (37286580133557459, 0) (false, 4280722865357147142911) = (37428099505956674, 0) := by
  have ht : val false 130977000 43222191663030687 % 49308808782358125 = 43222191663030687 := by
    apply val_ret 49308808782358125 130977000 43222191663030687 false 12783765239870626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 46131745 (43222191663030687, 1) = (37286580133557459, 0) := by
    exact sj7_18_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) false 215822255 130977000 46131745 0 43222191663030687 1 (37286580133557459, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_19_0 : run 49308808782358125 true 726385 (49273929974240774, 1) = (37428099505956674, 0) := by
  rw [← smallRun_eq 49308808782358125 true 726385 17]
  decide +kernel

private theorem tj7_19 : fullWord 49308808782358125 215822255 (37428099505956674, 0) (true, 1237933490600527571830426624) = (42480138048831000, 0) := by
  have ht : val true 1746360 49273929974240774 % 49308808782358125 = 49273929974240774 := by
    apply val_ret 49308808782358125 1746360 49273929974240774 true 31728087823907476 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 726385 (49273929974240774, 1) = (37428099505956674, 0) := by
    exact sj7_19_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 215822255 1746360 726385 0 49273929974240774 1 (37428099505956674, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_20_0 : run 49308808782358125 false 61105 (31713974757501750, 0) = (42480138048831000, 0) := by
  rw [← smallRun_eq 49308808782358125 false 61105 13]
  decide +kernel

private theorem tj7_20 : fullWord 49308808782358125 215822255 (42480138048831000, 0) (false, 6756146673770930687999) = (42351721318974374, 1) := by
  have ht : val false 83160 31713974757501750 % 49308808782358125 = 31713974757501750 := by
    apply val_ret 49308808782358125 83160 31713974757501750 false 27339284972849851 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 61105 (31713974757501750, 0) = (42480138048831000, 0) := by
    exact sj7_20_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) false 215822255 83160 61105 0 31713974757501750 0 (42480138048831000, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_21_0 : run 49308808782358125 true 2255 (42351721318974374, 1) = (2255515787621249, 0) := by
  rw [← smallRun_eq 49308808782358125 true 2255 9]
  decide +kernel

private theorem tj7_21 : fullWord 49308808782358125 215822255 (42351721318974374, 1) (true, 1237935890808600939444404224) = (10719306257034375, 0) := by
  have ht : val true 3960 42351721318974374 % 49308808782358125 = 42351721318974374 := by
    apply val_ret 49308808782358125 3960 42351721318974374 true 47219068309262851 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 2255 (42351721318974374, 1) = (2255515787621249, 0) := by
    exact sj7_21_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) true 215822255 3960 2255 0 42351721318974374 1 (2255515787621249, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_22_0 : run 49308808782358125 false 11 (10719306257034375, 0) = (10719306257034375, 1) := by
  rw [← smallRun_eq 49308808782358125 false 11 1]
  decide +kernel

private theorem tj7_22 : fullWord 49308808782358125 215822255 (10719306257034375, 0) (false, 1124000727777607680000) = (0, 0) := by
  have ht : val false 11 10719306257034375 % 49308808782358125 = 10719306257034375 := by
    apply val_ret 49308808782358125 11 10719306257034375 false 2048 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 11 (10719306257034375, 0) = (10719306257034375, 1) := by
    exact sj7_22_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 215822255 11 11 0 10719306257034375 0 (10719306257034375, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj7_23_0 : run 49308808782358125 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq 49308808782358125 false 1 0]
  decide +kernel

private theorem tj7_23 : fullWord 49308808782358125 215822255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % 49308808782358125 = 0 := by
    apply val_ret 49308808782358125 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 1 (0, 0) = (0, 0) := by
    exact sj7_23_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 215822255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c7 : wt ((2^215822345).descFactorial 23/49308808782358125)%2=0 := by
  have hf := falling23 (2^(215822345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 215822345-90+90=215822345 by decide] at hf
  rw [← fullEval 49308808782358125 23 215822345 word23 (by decide) (by decide) (by dsimp only [word23]; decide) hf]
  rw [show 215822345-90=215822255 by decide]
  simp only [word23, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj7_0, tj7_1, tj7_2, tj7_3, tj7_4, tj7_5, tj7_6, tj7_7, tj7_8, tj7_9, tj7_10, tj7_11, tj7_12, tj7_13, tj7_14, tj7_15, tj7_16, tj7_17, tj7_18, tj7_19, tj7_20, tj7_21, tj7_22, tj7_23]

private theorem sj70_0_0 : run 49308808782358125 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq 49308808782358125 false 1 0]
  decide +kernel

private theorem tj70_0 : fullWord 49308808782358125 2144756255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % 49308808782358125 = 0 := by
    apply val_ret 49308808782358125 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 1 (0, 0) = (0, 0) := by
    exact sj70_0_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 2144756255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_1_0 : run 49308808782358125 true 250000000 (0, 0) = (7491870223777500, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj70_1_1 : run 49308808782358125 true 250000000 (7491870223777500, 1) = (8881584767653125, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj70_1_2 : run 49308808782358125 true 250000000 (8881584767653125, 1) = (9150261142522500, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj70_1_3 : run 49308808782358125 true 250000000 (9150261142522500, 0) = (28592960901945000, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj70_1_4 : run 49308808782358125 true 250000000 (28592960901945000, 0) = (42816264132489375, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj70_1_5 : run 49308808782358125 true 250000000 (42816264132489375, 1) = (21956542362129375, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj70_1_6 : run 49308808782358125 true 250000000 (21956542362129375, 0) = (17437758904005000, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj70_1_7 : run 49308808782358125 true 250000000 (17437758904005000, 0) = (41769501282856875, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj70_1_8 : run 49308808782358125 true 144756255 (41769501282856875, 0) = (43182208958151217, 0) := by
  rw [← smallRun_eq 49308808782358125 true 144756255 25]
  decide +kernel

private theorem tj70_1 : fullWord 49308808782358125 2144756255 (0, 0) (true, 1237940039285380274899123971) = (25334077315221454, 0) := by
  have ht : val true 3536379000 0 % 49308808782358125 = 0 := by
    apply val_ret 49308808782358125 3536379000 0 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 2144756255 (0, 0) = (43182208958151217, 0) := by
    exact (joinRun 49308808782358125 true 2144756255 2000000000 144756255 (0, 0) (41769501282856875, 0) (43182208958151217, 0) (by decide) (by decide) (joinRun 49308808782358125 true 2000000000 1750000000 250000000 (0, 0) (17437758904005000, 0) (41769501282856875, 0) (by decide) (by decide) (joinRun 49308808782358125 true 1750000000 1500000000 250000000 (0, 0) (21956542362129375, 0) (17437758904005000, 0) (by decide) (by decide) (joinRun 49308808782358125 true 1500000000 1250000000 250000000 (0, 0) (42816264132489375, 1) (21956542362129375, 0) (by decide) (by decide) (joinRun 49308808782358125 true 1250000000 1000000000 250000000 (0, 0) (28592960901945000, 0) (42816264132489375, 1) (by decide) (by decide) (joinRun 49308808782358125 true 1000000000 750000000 250000000 (0, 0) (9150261142522500, 0) (28592960901945000, 0) (by decide) (by decide) (joinRun 49308808782358125 true 750000000 500000000 250000000 (0, 0) (8881584767653125, 1) (9150261142522500, 0) (by decide) (by decide) (joinRun 49308808782358125 true 500000000 250000000 250000000 (0, 0) (7491870223777500, 1) (8881584767653125, 1) (by decide) (by decide) sj70_1_0 sj70_1_1) sj70_1_2) sj70_1_3) sj70_1_4) sj70_1_5) sj70_1_6) sj70_1_7) sj70_1_8)
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) true 2144756255 3536379000 2144756255 0 0 0 (43182208958151217, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_2_0 : run 49308808782358125 false 250000000 (25334077315221454, 0) = (18158511712748329, 1) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj70_2_1 : run 49308808782358125 false 250000000 (18158511712748329, 1) = (6144442673365204, 1) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj70_2_2 : run 49308808782358125 false 250000000 (6144442673365204, 1) = (43413028464855829, 0) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj70_2_3 : run 49308808782358125 false 250000000 (43413028464855829, 0) = (47026473931468954, 1) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj70_2_4 : run 49308808782358125 false 250000000 (47026473931468954, 1) = (13134655536748954, 1) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj70_2_5 : run 49308808782358125 false 250000000 (13134655536748954, 1) = (31018556422403329, 0) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj70_2_6 : run 49308808782358125 false 250000000 (31018556422403329, 0) = (36892333699628329, 0) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj70_2_7 : run 49308808782358125 false 250000000 (36892333699628329, 0) = (21689166058806454, 0) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj70_2_8 : run 49308808782358125 false 144756255 (21689166058806454, 0) = (26993313966030347, 0) := by
  rw [← smallRun_eq 49308808782358125 false 144756255 25]
  decide +kernel

private theorem tj70_2 : fullWord 49308808782358125 2144756255 (25334077315221454, 0) (false, 30106) = (10727655323708334, 0) := by
  have ht : val false 3536379000 25334077315221454 % 49308808782358125 = 25334077315221454 := by
    apply val_ret 49308808782358125 3536379000 25334077315221454 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 2144756255 (25334077315221454, 0) = (26993313966030347, 0) := by
    exact (joinRun 49308808782358125 false 2144756255 2000000000 144756255 (25334077315221454, 0) (21689166058806454, 0) (26993313966030347, 0) (by decide) (by decide) (joinRun 49308808782358125 false 2000000000 1750000000 250000000 (25334077315221454, 0) (36892333699628329, 0) (21689166058806454, 0) (by decide) (by decide) (joinRun 49308808782358125 false 1750000000 1500000000 250000000 (25334077315221454, 0) (31018556422403329, 0) (36892333699628329, 0) (by decide) (by decide) (joinRun 49308808782358125 false 1500000000 1250000000 250000000 (25334077315221454, 0) (13134655536748954, 1) (31018556422403329, 0) (by decide) (by decide) (joinRun 49308808782358125 false 1250000000 1000000000 250000000 (25334077315221454, 0) (47026473931468954, 1) (13134655536748954, 1) (by decide) (by decide) (joinRun 49308808782358125 false 1000000000 750000000 250000000 (25334077315221454, 0) (43413028464855829, 0) (47026473931468954, 1) (by decide) (by decide) (joinRun 49308808782358125 false 750000000 500000000 250000000 (25334077315221454, 0) (6144442673365204, 1) (43413028464855829, 0) (by decide) (by decide) (joinRun 49308808782358125 false 500000000 250000000 250000000 (25334077315221454, 0) (18158511712748329, 1) (6144442673365204, 1) (by decide) (by decide) sj70_2_0 sj70_2_1) sj70_2_2) sj70_2_3) sj70_2_4) sj70_2_5) sj70_2_6) sj70_2_7) sj70_2_8)
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 2144756255 3536379000 2144756255 0 25334077315221454 0 (26993313966030347, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_3_0 : run 49308808782358125 true 250000000 (6287775645470779, 0) = (22722742242407029, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj70_3_1 : run 49308808782358125 true 250000000 (22722742242407029, 1) = (47935913242622029, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj70_3_2 : run 49308808782358125 true 184346945 (47935913242622029, 1) = (10727655323708334, 0) := by
  rw [← smallRun_eq 49308808782358125 true 184346945 25]
  decide +kernel

private theorem tj70_3 : fullWord 49308808782358125 2144756255 (10727655323708334, 0) (true, 1237940039285380274896883909) = (26586412585706280, 1) := by
  have ht : val true 707275800 6287775645470779 % 49308808782358125 = 6287775645470779 := by
    apply val_ret 49308808782358125 707275800 6287775645470779 true 29585285269414876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 684346945 (6287775645470779, 0) = (10727655323708334, 0) := by
    exact (joinRun 49308808782358125 true 684346945 500000000 184346945 (6287775645470779, 0) (47935913242622029, 1) (10727655323708334, 0) (by decide) (by decide) (joinRun 49308808782358125 true 500000000 250000000 250000000 (6287775645470779, 0) (22722742242407029, 1) (47935913242622029, 1) (by decide) (by decide) sj70_3_0 sj70_3_1) sj70_3_2)
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 2144756255 707275800 684346945 0 6287775645470779 0 (10727655323708334, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_4_0 : run 49308808782358125 false 212829745 (44892908869900290, 1) = (26586412585706280, 1) := by
  rw [← smallRun_eq 49308808782358125 false 212829745 25]
  decide +kernel

private theorem tj70_4 : fullWord 49308808782358125 2144756255 (26586412585706280, 1) (false, 116896625) = (45418036724360960, 1) := by
  have ht : val false 235758600 44892908869900290 % 49308808782358125 = 44892908869900290 := by
    apply val_ret 49308808782358125 235758600 44892908869900290 false 42734300944710376 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 212829745 (44892908869900290, 1) = (26586412585706280, 1) := by
    exact sj70_4_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) false 2144756255 235758600 212829745 0 44892908869900290 1 (26586412585706280, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_5_0 : run 49308808782358125 true 212829745 (27613243008939872, 0) = (45418036724360960, 1) := by
  rw [← smallRun_eq 49308808782358125 true 212829745 25]
  decide +kernel

private theorem tj70_5 : fullWord 49308808782358125 2144756255 (45418036724360960, 1) (true, 1237940039285380270353077026) = (4501755984015729, 1) := by
  have ht : val true 1178793000 27613243008939872 % 49308808782358125 = 27613243008939872 := by
    apply val_ret 49308808782358125 1178793000 27613243008939872 true 16436269594119376 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 212829745 (27613243008939872, 0) = (45418036724360960, 1) := by
    exact sj70_5_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 2144756255 1178793000 212829745 0 27613243008939872 0 (45418036724360960, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_6_0 : run 49308808782358125 false 180101255 (4501755984015729, 1) = (27137881485747297, 0) := by
  rw [← smallRun_eq 49308808782358125 false 180101255 25]
  decide +kernel

private theorem tj70_6 : fullWord 49308808782358125 2144756255 (4501755984015729, 1) (false, 136717357941) = (45936950301012969, 0) := by
  have ht : val false 196465500 4501755984015729 % 49308808782358125 = 4501755984015729 := by
    apply val_ret 49308808782358125 196465500 4501755984015729 false 35128497759980626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 180101255 (4501755984015729, 1) = (27137881485747297, 0) := by
    exact sj70_6_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 2144756255 196465500 180101255 0 4501755984015729 1 (27137881485747297, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_7_0 : run 49308808782358125 true 22928855 (45936950301012969, 0) = (12533195080186834, 1) := by
  rw [← smallRun_eq 49308808782358125 true 22928855 22]
  decide +kernel

private theorem tj70_7 : fullWord 49308808782358125 2144756255 (45936950301012969, 0) (true, 1237940039285377018808020794) = (16174573577075110, 1) := by
  have ht : val true 353637900 45936950301012969 % 49308808782358125 = 45936950301012969 := by
    apply val_ret 49308808782358125 353637900 45936950301012969 true 30745492534882126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 22928855 (45936950301012969, 0) = (12533195080186834, 1) := by
    exact sj70_7_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) true 2144756255 353637900 22928855 0 45936950301012969 0 (12533195080186834, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_8_0 : run 49308808782358125 false 22928855 (16174573577075110, 1) = (25407135862569605, 1) := by
  rw [← smallRun_eq 49308808782358125 false 22928855 22]
  decide +kernel

private theorem tj70_8 : fullWord 49308808782358125 2144756255 (16174573577075110, 1) (false, 62382416421940) = (6582567787343460, 1) := by
  have ht : val false 353637900 16174573577075110 % 49308808782358125 = 16174573577075110 := by
    apply val_ret 49308808782358125 353637900 16174573577075110 false 30745492534882126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 22928855 (16174573577075110, 1) = (25407135862569605, 1) := by
    exact sj70_8_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 2144756255 353637900 22928855 0 16174573577075110 1 (25407135862569605, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_9_0 : run 49308808782358125 true 250000000 (38269318033032997, 0) = (43714149393380497, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj70_9_1 : run 49308808782358125 true 250000000 (43714149393380497, 1) = (22542713839677997, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj70_9_2 : run 49308808782358125 true 250000000 (22542713839677997, 1) = (35267048478999247, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj70_9_3 : run 49308808782358125 true 250000000 (35267048478999247, 1) = (15534910472422372, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj70_9_4 : run 49308808782358125 true 250000000 (15534910472422372, 1) = (23542196060915497, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj70_9_5 : run 49308808782358125 true 141622745 (23542196060915497, 0) = (6582567787343460, 1) := by
  rw [← smallRun_eq 49308808782358125 true 141622745 25]
  decide +kernel

private theorem tj70_9 : fullWord 49308808782358125 2144756255 (6582567787343460, 1) (true, 1237940039284409024438184311) = (47741637322953639, 0) := by
  have ht : val true 1768189500 38269318033032997 % 49308808782358125 = 38269318033032997 := by
    apply val_ret 49308808782358125 1768189500 38269318033032997 true 40607254291353751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 1391622745 (38269318033032997, 0) = (6582567787343460, 1) := by
    exact (joinRun 49308808782358125 true 1391622745 1250000000 141622745 (38269318033032997, 0) (23542196060915497, 0) (6582567787343460, 1) (by decide) (by decide) (joinRun 49308808782358125 true 1250000000 1000000000 250000000 (38269318033032997, 0) (15534910472422372, 1) (23542196060915497, 0) (by decide) (by decide) (joinRun 49308808782358125 true 1000000000 750000000 250000000 (38269318033032997, 0) (35267048478999247, 1) (15534910472422372, 1) (by decide) (by decide) (joinRun 49308808782358125 true 750000000 500000000 250000000 (38269318033032997, 0) (22542713839677997, 1) (35267048478999247, 1) (by decide) (by decide) (joinRun 49308808782358125 true 500000000 250000000 250000000 (38269318033032997, 0) (43714149393380497, 1) (22542713839677997, 1) (by decide) (by decide) sj70_9_0 sj70_9_1) sj70_9_2) sj70_9_3) sj70_9_4) sj70_9_5)
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 2144756255 1768189500 1391622745 0 38269318033032997 0 (6582567787343460, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_10_0 : run 49308808782358125 false 180101255 (47741637322953639, 0) = (42309277334172927, 0) := by
  rw [← smallRun_eq 49308808782358125 false 180101255 25]
  decide +kernel

private theorem tj70_10 : fullWord 49308808782358125 2144756255 (47741637322953639, 0) (false, 12363045847086206) = (39675931595179229, 1) := by
  have ht : val false 196465500 47741637322953639 % 49308808782358125 = 47741637322953639 := by
    apply val_ret 49308808782358125 196465500 47741637322953639 false 35128497759980626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 180101255 (47741637322953639, 0) = (42309277334172927, 0) := by
    exact sj70_10_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 2144756255 196465500 180101255 0 47741637322953639 0 (42309277334172927, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_11_0 : run 49308808782358125 true 22928855 (39675931595179229, 1) = (12870861515806514, 1) := by
  rw [← smallRun_eq 49308808782358125 true 22928855 22]
  decide +kernel

private theorem tj70_11 : fullWord 49308808782358125 2144756255 (39675931595179229, 1) (true, 1237940039156373615080792929) = (40655059071596190, 1) := by
  have ht : val true 117879300 39675931595179229 % 49308808782358125 = 39675931595179229 := by
    apply val_ret 49308808782358125 117879300 39675931595179229 true 37320000372529876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 22928855 (39675931595179229, 1) = (12870861515806514, 1) := by
    exact sj70_11_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) true 2144756255 117879300 22928855 0 39675931595179229 1 (12870861515806514, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_12_0 : run 49308808782358125 false 22928855 (40655059071596190, 1) = (48109286720475045, 1) := by
  rw [← smallRun_eq 49308808782358125 false 22928855 22]
  decide +kernel

private theorem tj70_12 : fullWord 49308808782358125 2144756255 (40655059071596190, 1) (false, 1103230881185949735) = (13077216236866065, 0) := by
  have ht : val false 39293100 40655059071596190 % 49308808782358125 = 40655059071596190 := by
    apply val_ret 49308808782358125 39293100 40655059071596190 false 39511502985079126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 22928855 (40655059071596190, 1) = (48109286720475045, 1) := by
    exact sj70_12_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 2144756255 39293100 22928855 0 40655059071596190 1 (48109286720475045, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_13_0 : run 49308808782358125 true 250000000 (12181719770295262, 0) = (30740841517849012, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj70_13_1 : run 49308808782358125 true 250000000 (30740841517849012, 1) = (20397923305044637, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj70_13_2 : run 49308808782358125 true 250000000 (20397923305044637, 1) = (1875286338000262, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj70_13_3 : run 49308808782358125 true 250000000 (1875286338000262, 1) = (1294986701345887, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj70_13_4 : run 49308808782358125 true 250000000 (1294986701345887, 1) = (14374869052204012, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj70_13_5 : run 49308808782358125 true 141622745 (14374869052204012, 1) = (13077216236866065, 0) := by
  rw [← smallRun_eq 49308808782358125 true 141622745 25]
  decide +kernel

private theorem tj70_13 : fullWord 49308808782358125 2144756255 (13077216236866065, 0) (true, 1237940031577979173601763156) = (38217237165444844, 0) := by
  have ht : val true 1768189500 12181719770295262 % 49308808782358125 = 12181719770295262 := by
    apply val_ret 49308808782358125 1768189500 12181719770295262 true 40607254291353751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 1391622745 (12181719770295262, 0) = (13077216236866065, 0) := by
    exact (joinRun 49308808782358125 true 1391622745 1250000000 141622745 (12181719770295262, 0) (14374869052204012, 1) (13077216236866065, 0) (by decide) (by decide) (joinRun 49308808782358125 true 1250000000 1000000000 250000000 (12181719770295262, 0) (1294986701345887, 1) (14374869052204012, 1) (by decide) (by decide) (joinRun 49308808782358125 true 1000000000 750000000 250000000 (12181719770295262, 0) (1875286338000262, 1) (1294986701345887, 1) (by decide) (by decide) (joinRun 49308808782358125 true 750000000 500000000 250000000 (12181719770295262, 0) (20397923305044637, 1) (1875286338000262, 1) (by decide) (by decide) (joinRun 49308808782358125 true 500000000 250000000 250000000 (12181719770295262, 0) (30740841517849012, 1) (20397923305044637, 1) (by decide) (by decide) sj70_13_0 sj70_13_1) sj70_13_2) sj70_13_3) sj70_13_4) sj70_13_5)
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 2144756255 1768189500 1391622745 0 12181719770295262 0 (13077216236866065, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_14_0 : run 49308808782358125 false 250000000 (20961109241106242, 0) = (14680969399684367, 0) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj70_14_1 : run 49308808782358125 false 250000000 (14680969399684367, 0) = (4645799006668742, 0) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj70_14_2 : run 49308808782358125 false 250000000 (4645799006668742, 0) = (25309893940740617, 1) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj70_14_3 : run 49308808782358125 false 250000000 (25309893940740617, 1) = (38422474943064992, 0) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj70_14_4 : run 49308808782358125 false 250000000 (38422474943064992, 0) = (27796429363898117, 0) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj70_14_5 : run 49308808782358125 false 141622745 (27796429363898117, 0) = (38217237165444844, 0) := by
  rw [← smallRun_eq 49308808782358125 false 141622745 25]
  decide +kernel

private theorem tj70_14 : fullWord 49308808782358125 2144756255 (38217237165444844, 0) (false, 43714229649594412831) = (13872867883158414, 1) := by
  have ht : val false 1768189500 20961109241106242 % 49308808782358125 = 20961109241106242 := by
    apply val_ret 49308808782358125 1768189500 20961109241106242 false 40607254291353751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 1391622745 (20961109241106242, 0) = (38217237165444844, 0) := by
    exact (joinRun 49308808782358125 false 1391622745 1250000000 141622745 (20961109241106242, 0) (27796429363898117, 0) (38217237165444844, 0) (by decide) (by decide) (joinRun 49308808782358125 false 1250000000 1000000000 250000000 (20961109241106242, 0) (38422474943064992, 0) (27796429363898117, 0) (by decide) (by decide) (joinRun 49308808782358125 false 1000000000 750000000 250000000 (20961109241106242, 0) (25309893940740617, 1) (38422474943064992, 0) (by decide) (by decide) (joinRun 49308808782358125 false 750000000 500000000 250000000 (20961109241106242, 0) (4645799006668742, 0) (25309893940740617, 1) (by decide) (by decide) (joinRun 49308808782358125 false 500000000 250000000 250000000 (20961109241106242, 0) (14680969399684367, 0) (4645799006668742, 0) (by decide) (by decide) sj70_14_0 sj70_14_1) sj70_14_2) sj70_14_3) sj70_14_4) sj70_14_5)
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) false 2144756255 1768189500 1391622745 0 20961109241106242 0 (38217237165444844, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_15_0 : run 49308808782358125 true 22928855 (13872867883158414, 1) = (9276364191828844, 1) := by
  rw [← smallRun_eq 49308808782358125 true 22928855 22]
  decide +kernel

private theorem tj70_15 : fullWord 49308808782358125 2144756255 (13872867883158414, 1) (true, 1237939839963402053832986864) = (44810543250503295, 1) := by
  have ht : val true 353637900 13872867883158414 % 49308808782358125 = 13872867883158414 := by
    apply val_ret 49308808782358125 353637900 13872867883158414 true 30745492534882126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 22928855 (13872867883158414, 1) = (9276364191828844, 1) := by
    exact sj70_15_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) true 2144756255 353637900 22928855 0 13872867883158414 1 (9276364191828844, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_16_0 : run 49308808782358125 false 22928855 (44810543250503295, 1) = (25969067555278935, 1) := by
  rw [← smallRun_eq 49308808782358125 false 22928855 22]
  decide +kernel

private theorem tj70_16 : fullWord 49308808782358125 2144756255 (44810543250503295, 1) (false, 720308216440924653695) = (40911737002522010, 0) := by
  have ht : val false 117879300 44810543250503295 % 49308808782358125 = 44810543250503295 := by
    apply val_ret 49308808782358125 117879300 44810543250503295 false 37320000372529876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 22928855 (44810543250503295, 1) = (25969067555278935, 1) := by
    exact sj70_16_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 2144756255 117879300 22928855 0 44810543250503295 1 (25969067555278935, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_17_0 : run 49308808782358125 true 212829745 (27212879594065022, 0) = (40911737002522010, 0) := by
  rw [← smallRun_eq 49308808782358125 true 212829745 25]
  decide +kernel

private theorem tj70_17 : fullWord 49308808782358125 2144756255 (40911737002522010, 0) (true, 1237938017598003364216382656) = (16627553529091209, 1) := by
  have ht : val true 392931000 27212879594065022 % 49308808782358125 = 27212879594065022 := by
    apply val_ret 49308808782358125 392931000 27212879594065022 true 38351295719611876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 212829745 (27212879594065022, 0) = (40911737002522010, 0) := by
    exact sj70_17_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 2144756255 392931000 212829745 0 27212879594065022 0 (40911737002522010, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_18_0 : run 49308808782358125 false 49124255 (16627553529091209, 1) = (26266198129176312, 0) := by
  rw [← smallRun_eq 49308808782358125 false 49124255 23]
  decide +kernel

private theorem tj70_18 : fullWord 49308808782358125 2144756255 (16627553529091209, 1) (false, 4280722865357147142911) = (5465077212254174, 1) := by
  have ht : val false 130977000 16627553529091209 % 49308808782358125 = 16627553529091209 := by
    apply val_ret 49308808782358125 130977000 16627553529091209 false 12783765239870626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 49124255 (16627553529091209, 1) = (26266198129176312, 0) := by
    exact sj70_18_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 2144756255 130977000 49124255 0 16627553529091209 1 (26266198129176312, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_19_0 : run 49308808782358125 true 226175 (5465077212254174, 1) = (48104551109837024, 1) := by
  rw [← smallRun_eq 49308808782358125 true 226175 15]
  decide +kernel

private theorem tj70_19 : fullWord 49308808782358125 2144756255 (5465077212254174, 1) (true, 1237933490600527571830426624) = (19872146670358500, 0) := by
  have ht : val true 1746360 5465077212254174 % 49308808782358125 = 5465077212254174 := by
    apply val_ret 49308808782358125 1746360 5465077212254174 true 31728087823907476 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 226175 (5465077212254174, 1) = (48104551109837024, 1) := by
    exact sj70_19_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) true 2144756255 1746360 226175 0 5465077212254174 1 (48104551109837024, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_20_0 : run 49308808782358125 false 59855 (19872146670358500, 0) = (20994668500467375, 1) := by
  rw [← smallRun_eq 49308808782358125 false 59855 13]
  decide +kernel

private theorem tj70_20 : fullWord 49308808782358125 2144756255 (19872146670358500, 0) (false, 6756146673770930687999) = (48783305073194999, 1) := by
  have ht : val false 83160 19872146670358500 % 49308808782358125 = 19872146670358500 := by
    apply val_ret 49308808782358125 83160 19872146670358500 false 27339284972849851 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 59855 (19872146670358500, 0) = (20994668500467375, 1) := by
    exact sj70_20_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 2144756255 83160 59855 0 19872146670358500 0 (20994668500467375, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_21_0 : run 49308808782358125 true 3505 (34413434558724374, 0) = (48783305073194999, 1) := by
  rw [← smallRun_eq 49308808782358125 true 3505 9]
  decide +kernel

private theorem tj70_21 : fullWord 49308808782358125 2144756255 (48783305073194999, 1) (true, 1237935890808600939444404224) = (40733363776730625, 1) := by
  have ht : val true 3960 34413434558724374 % 49308808782358125 = 34413434558724374 := by
    apply val_ret 49308808782358125 3960 34413434558724374 true 47219068309262851 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 3505 (34413434558724374, 0) = (48783305073194999, 1) := by
    exact sj70_21_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 2144756255 3960 3505 0 34413434558724374 0 (48783305073194999, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_22_0 : run 49308808782358125 false 7 (10719306257034375, 1) = (40733363776730625, 1) := by
  rw [← smallRun_eq 49308808782358125 false 7 0]
  decide +kernel

private theorem tj70_22 : fullWord 49308808782358125 2144756255 (40733363776730625, 1) (false, 1124000727777607680000) = (0, 0) := by
  have ht : val false 11 10719306257034375 % 49308808782358125 = 10719306257034375 := by
    apply val_ret 49308808782358125 11 10719306257034375 false 2048 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 7 (10719306257034375, 1) = (40733363776730625, 1) := by
    exact sj70_22_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) false 2144756255 11 7 0 10719306257034375 1 (40733363776730625, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj70_23_0 : run 49308808782358125 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq 49308808782358125 false 1 0]
  decide +kernel

private theorem tj70_23 : fullWord 49308808782358125 2144756255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % 49308808782358125 = 0 := by
    apply val_ret 49308808782358125 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 1 (0, 0) = (0, 0) := by
    exact sj70_23_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 2144756255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c70 : wt ((2^2144756345).descFactorial 23/49308808782358125)%2=0 := by
  have hf := falling23 (2^(2144756345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 2144756345-90+90=2144756345 by decide] at hf
  rw [← fullEval 49308808782358125 23 2144756345 word23 (by decide) (by decide) (by dsimp only [word23]; decide) hf]
  rw [show 2144756345-90=2144756255 by decide]
  simp only [word23, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj70_0, tj70_1, tj70_2, tj70_3, tj70_4, tj70_5, tj70_6, tj70_7, tj70_8, tj70_9, tj70_10, tj70_11, tj70_12, tj70_13, tj70_14, tj70_15, tj70_16, tj70_17, tj70_18, tj70_19, tj70_20, tj70_21, tj70_22, tj70_23]

private theorem sj91_0_0 : run 49308808782358125 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq 49308808782358125 false 1 0]
  decide +kernel

private theorem tj91_0 : fullWord 49308808782358125 2787734255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % 49308808782358125 = 0 := by
    apply val_ret 49308808782358125 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 1 (0, 0) = (0, 0) := by
    exact sj91_0_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 2787734255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_1_0 : run 49308808782358125 true 250000000 (0, 0) = (7491870223777500, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj91_1_1 : run 49308808782358125 true 250000000 (7491870223777500, 1) = (8881584767653125, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj91_1_2 : run 49308808782358125 true 250000000 (8881584767653125, 1) = (9150261142522500, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj91_1_3 : run 49308808782358125 true 250000000 (9150261142522500, 0) = (28592960901945000, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj91_1_4 : run 49308808782358125 true 250000000 (28592960901945000, 0) = (42816264132489375, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj91_1_5 : run 49308808782358125 true 250000000 (42816264132489375, 1) = (21956542362129375, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj91_1_6 : run 49308808782358125 true 250000000 (21956542362129375, 0) = (17437758904005000, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj91_1_7 : run 49308808782358125 true 250000000 (17437758904005000, 0) = (41769501282856875, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj91_1_8 : run 49308808782358125 true 250000000 (41769501282856875, 0) = (46622351722196250, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj91_1_9 : run 49308808782358125 true 250000000 (46622351722196250, 0) = (40928944100859375, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj91_1_10 : run 49308808782358125 true 250000000 (40928944100859375, 1) = (19787139622222500, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj91_1_11 : run 49308808782358125 true 37734255 (19787139622222500, 1) = (49223999757570592, 1) := by
  rw [← smallRun_eq 49308808782358125 true 37734255 23]
  decide +kernel

private theorem tj91_1 : fullWord 49308808782358125 2787734255 (0, 0) (true, 1237940039285380274899123971) = (27088145611827079, 0) := by
  have ht : val true 3536379000 0 % 49308808782358125 = 0 := by
    apply val_ret 49308808782358125 3536379000 0 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 2787734255 (0, 0) = (49223999757570592, 1) := by
    exact (joinRun 49308808782358125 true 2787734255 2750000000 37734255 (0, 0) (19787139622222500, 1) (49223999757570592, 1) (by decide) (by decide) (joinRun 49308808782358125 true 2750000000 2500000000 250000000 (0, 0) (40928944100859375, 1) (19787139622222500, 1) (by decide) (by decide) (joinRun 49308808782358125 true 2500000000 2250000000 250000000 (0, 0) (46622351722196250, 0) (40928944100859375, 1) (by decide) (by decide) (joinRun 49308808782358125 true 2250000000 2000000000 250000000 (0, 0) (41769501282856875, 0) (46622351722196250, 0) (by decide) (by decide) (joinRun 49308808782358125 true 2000000000 1750000000 250000000 (0, 0) (17437758904005000, 0) (41769501282856875, 0) (by decide) (by decide) (joinRun 49308808782358125 true 1750000000 1500000000 250000000 (0, 0) (21956542362129375, 0) (17437758904005000, 0) (by decide) (by decide) (joinRun 49308808782358125 true 1500000000 1250000000 250000000 (0, 0) (42816264132489375, 1) (21956542362129375, 0) (by decide) (by decide) (joinRun 49308808782358125 true 1250000000 1000000000 250000000 (0, 0) (28592960901945000, 0) (42816264132489375, 1) (by decide) (by decide) (joinRun 49308808782358125 true 1000000000 750000000 250000000 (0, 0) (9150261142522500, 0) (28592960901945000, 0) (by decide) (by decide) (joinRun 49308808782358125 true 750000000 500000000 250000000 (0, 0) (8881584767653125, 1) (9150261142522500, 0) (by decide) (by decide) (joinRun 49308808782358125 true 500000000 250000000 250000000 (0, 0) (7491870223777500, 1) (8881584767653125, 1) (by decide) (by decide) sj91_1_0 sj91_1_1) sj91_1_2) sj91_1_3) sj91_1_4) sj91_1_5) sj91_1_6) sj91_1_7) sj91_1_8) sj91_1_9) sj91_1_10) sj91_1_11)
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) true 2787734255 3536379000 2787734255 0 0 0 (49223999757570592, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_2_0 : run 49308808782358125 false 250000000 (27088145611827079, 0) = (41351192523422704, 1) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj91_2_1 : run 49308808782358125 false 250000000 (41351192523422704, 1) = (44344152243887704, 1) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj91_2_2 : run 49308808782358125 false 250000000 (44344152243887704, 1) = (28016206750206454, 1) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj91_2_3 : run 49308808782358125 false 250000000 (28016206750206454, 1) = (18766484708378329, 1) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj91_2_4 : run 49308808782358125 false 250000000 (18766484708378329, 1) = (44902781353050829, 1) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj91_2_5 : run 49308808782358125 false 250000000 (44902781353050829, 1) = (45635792227450204, 1) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj91_2_6 : run 49308808782358125 false 250000000 (45635792227450204, 1) = (56899470910204, 1) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj91_2_7 : run 49308808782358125 false 250000000 (56899470910204, 1) = (27730956858225829, 0) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj91_2_8 : run 49308808782358125 false 250000000 (27730956858225829, 0) = (1355372425707079, 1) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj91_2_9 : run 49308808782358125 false 250000000 (1355372425707079, 1) = (18099155066023954, 0) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj91_2_10 : run 49308808782358125 false 250000000 (18099155066023954, 0) = (23022436150084579, 1) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj91_2_11 : run 49308808782358125 false 37734255 (23022436150084579, 1) = (34204483629853472, 0) := by
  rw [← smallRun_eq 49308808782358125 false 37734255 23]
  decide +kernel

private theorem tj91_2 : fullWord 49308808782358125 2787734255 (27088145611827079, 0) (false, 30106) = (35089714998786459, 1) := by
  have ht : val false 3536379000 27088145611827079 % 49308808782358125 = 27088145611827079 := by
    apply val_ret 49308808782358125 3536379000 27088145611827079 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 2787734255 (27088145611827079, 0) = (34204483629853472, 0) := by
    exact (joinRun 49308808782358125 false 2787734255 2750000000 37734255 (27088145611827079, 0) (23022436150084579, 1) (34204483629853472, 0) (by decide) (by decide) (joinRun 49308808782358125 false 2750000000 2500000000 250000000 (27088145611827079, 0) (18099155066023954, 0) (23022436150084579, 1) (by decide) (by decide) (joinRun 49308808782358125 false 2500000000 2250000000 250000000 (27088145611827079, 0) (1355372425707079, 1) (18099155066023954, 0) (by decide) (by decide) (joinRun 49308808782358125 false 2250000000 2000000000 250000000 (27088145611827079, 0) (27730956858225829, 0) (1355372425707079, 1) (by decide) (by decide) (joinRun 49308808782358125 false 2000000000 1750000000 250000000 (27088145611827079, 0) (56899470910204, 1) (27730956858225829, 0) (by decide) (by decide) (joinRun 49308808782358125 false 1750000000 1500000000 250000000 (27088145611827079, 0) (45635792227450204, 1) (56899470910204, 1) (by decide) (by decide) (joinRun 49308808782358125 false 1500000000 1250000000 250000000 (27088145611827079, 0) (44902781353050829, 1) (45635792227450204, 1) (by decide) (by decide) (joinRun 49308808782358125 false 1250000000 1000000000 250000000 (27088145611827079, 0) (18766484708378329, 1) (44902781353050829, 1) (by decide) (by decide) (joinRun 49308808782358125 false 1000000000 750000000 250000000 (27088145611827079, 0) (28016206750206454, 1) (18766484708378329, 1) (by decide) (by decide) (joinRun 49308808782358125 false 750000000 500000000 250000000 (27088145611827079, 0) (44344152243887704, 1) (28016206750206454, 1) (by decide) (by decide) (joinRun 49308808782358125 false 500000000 250000000 250000000 (27088145611827079, 0) (41351192523422704, 1) (44344152243887704, 1) (by decide) (by decide) sj91_2_0 sj91_2_1) sj91_2_2) sj91_2_3) sj91_2_4) sj91_2_5) sj91_2_6) sj91_2_7) sj91_2_8) sj91_2_9) sj91_2_10) sj91_2_11)
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 2787734255 3536379000 2787734255 0 27088145611827079 0 (34204483629853472, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_3_0 : run 49308808782358125 true 41368945 (47995621809204529, 1) = (35089714998786459, 1) := by
  rw [← smallRun_eq 49308808782358125 true 41368945 23]
  decide +kernel

private theorem tj91_3 : fullWord 49308808782358125 2787734255 (35089714998786459, 1) (true, 1237940039285380274896883909) = (27560894972709405, 0) := by
  have ht : val true 707275800 47995621809204529 % 49308808782358125 = 47995621809204529 := by
    apply val_ret 49308808782358125 707275800 47995621809204529 true 29585285269414876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 41368945 (47995621809204529, 1) = (35089714998786459, 1) := by
    exact sj91_3_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 2787734255 707275800 41368945 0 47995621809204529 1 (35089714998786459, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_4_0 : run 49308808782358125 false 41368945 (48595941940512165, 1) = (27560894972709405, 0) := by
  rw [← smallRun_eq 49308808782358125 false 41368945 23]
  decide +kernel

private theorem tj91_4 : fullWord 49308808782358125 2787734255 (27560894972709405, 0) (false, 116896625) = (1956122264021585, 1) := by
  have ht : val false 235758600 48595941940512165 % 49308808782358125 = 48595941940512165 := by
    apply val_ret 49308808782358125 235758600 48595941940512165 false 42734300944710376 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 41368945 (48595941940512165, 1) = (27560894972709405, 0) := by
    exact sj91_4_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) false 2787734255 235758600 41368945 0 48595941940512165 1 (27560894972709405, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_5_0 : run 49308808782358125 true 250000000 (1956122264021585, 1) = (48129877042972835, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj91_5_1 : run 49308808782358125 true 180148255 (48129877042972835, 1) = (10657249475085497, 1) := by
  rw [← smallRun_eq 49308808782358125 true 180148255 25]
  decide +kernel

private theorem tj91_5 : fullWord 49308808782358125 2787734255 (1956122264021585, 1) (true, 1237940039285380270353077026) = (21847542472671354, 1) := by
  have ht : val true 1178793000 1956122264021585 % 49308808782358125 = 1956122264021585 := by
    apply val_ret 49308808782358125 1178793000 1956122264021585 true 16436269594119376 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 430148255 (1956122264021585, 1) = (10657249475085497, 1) := by
    exact (joinRun 49308808782358125 true 430148255 250000000 180148255 (1956122264021585, 1) (48129877042972835, 1) (10657249475085497, 1) (by decide) (by decide) sj91_5_0 sj91_5_1)
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) true 2787734255 1178793000 430148255 0 1956122264021585 1 (10657249475085497, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_6_0 : run 49308808782358125 false 37217255 (21847542472671354, 1) = (5894165449079172, 0) := by
  rw [← smallRun_eq 49308808782358125 false 37217255 23]
  decide +kernel

private theorem tj91_6 : fullWord 49308808782358125 2787734255 (21847542472671354, 1) (false, 136717357941) = (46131846778413594, 1) := by
  have ht : val false 196465500 21847542472671354 % 49308808782358125 = 21847542472671354 := by
    apply val_ret 49308808782358125 196465500 21847542472671354 false 35128497759980626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 37217255 (21847542472671354, 1) = (5894165449079172, 0) := by
    exact sj91_6_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 2787734255 196465500 37217255 0 21847542472671354 1 (5894165449079172, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_7_0 : run 49308808782358125 true 41368945 (44106424419088084, 0) = (46131846778413594, 1) := by
  rw [← smallRun_eq 49308808782358125 true 41368945 23]
  decide +kernel

private theorem tj91_7 : fullWord 49308808782358125 2787734255 (46131846778413594, 1) (true, 1237940039285377018808020794) = (34884635407535110, 1) := by
  have ht : val true 353637900 44106424419088084 % 49308808782358125 = 44106424419088084 := by
    apply val_ret 49308808782358125 353637900 44106424419088084 true 30745492534882126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 41368945 (44106424419088084, 0) = (46131846778413594, 1) := by
    exact sj91_7_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 2787734255 353637900 41368945 0 44106424419088084 0 (46131846778413594, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_8_0 : run 49308808782358125 false 41368945 (34957063255200230, 1) = (34884635407535110, 1) := by
  rw [← smallRun_eq 49308808782358125 false 41368945 23]
  decide +kernel

private theorem tj91_8 : fullWord 49308808782358125 2787734255 (34884635407535110, 1) (false, 62382416421940) = (26851801437008460, 1) := by
  have ht : val false 353637900 34957063255200230 % 49308808782358125 = 34957063255200230 := by
    apply val_ret 49308808782358125 353637900 34957063255200230 false 30745492534882126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 41368945 (34957063255200230, 1) = (34884635407535110, 1) := by
    exact sj91_8_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) false 2787734255 353637900 41368945 0 34957063255200230 1 (34884635407535110, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_9_0 : run 49308808782358125 true 250000000 (36905042691228622, 1) = (3760371526252372, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj91_9_1 : run 49308808782358125 true 250000000 (3760371526252372, 1) = (14746854743652997, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj91_9_2 : run 49308808782358125 true 248644745 (14746854743652997, 0) = (26851801437008460, 1) := by
  rw [← smallRun_eq 49308808782358125 true 248644745 25]
  decide +kernel

private theorem tj91_9 : fullWord 49308808782358125 2787734255 (26851801437008460, 1) (true, 1237940039284409024438184311) = (37801916975521764, 0) := by
  have ht : val true 1768189500 36905042691228622 % 49308808782358125 = 36905042691228622 := by
    apply val_ret 49308808782358125 1768189500 36905042691228622 true 40607254291353751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 748644745 (36905042691228622, 1) = (26851801437008460, 1) := by
    exact (joinRun 49308808782358125 true 748644745 500000000 248644745 (36905042691228622, 1) (14746854743652997, 0) (26851801437008460, 1) (by decide) (by decide) (joinRun 49308808782358125 true 500000000 250000000 250000000 (36905042691228622, 1) (3760371526252372, 1) (14746854743652997, 0) (by decide) (by decide) sj91_9_0 sj91_9_1) sj91_9_2)
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 2787734255 1768189500 748644745 0 36905042691228622 1 (26851801437008460, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_10_0 : run 49308808782358125 false 37217255 (37801916975521764, 0) = (46207206882185427, 0) := by
  rw [← smallRun_eq 49308808782358125 false 37217255 23]
  decide +kernel

private theorem tj91_10 : fullWord 49308808782358125 2787734255 (37801916975521764, 0) (false, 12363045847086206) = (32854554886157354, 1) := by
  have ht : val false 196465500 37801916975521764 % 49308808782358125 = 37801916975521764 := by
    apply val_ret 49308808782358125 196465500 37801916975521764 false 35128497759980626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 37217255 (37801916975521764, 0) = (46207206882185427, 0) := by
    exact sj91_10_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 2787734255 196465500 37217255 0 37801916975521764 0 (46207206882185427, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_11_0 : run 49308808782358125 true 41368945 (30801337436664014, 0) = (32854554886157354, 1) := by
  rw [← smallRun_eq 49308808782358125 true 41368945 23]
  decide +kernel

private theorem tj91_11 : fullWord 49308808782358125 2787734255 (32854554886157354, 1) (true, 1237940039156373615080792929) = (9276726210095565, 0) := by
  have ht : val true 117879300 30801337436664014 % 49308808782358125 = 30801337436664014 := by
    apply val_ret 49308808782358125 117879300 30801337436664014 true 37320000372529876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 41368945 (30801337436664014, 0) = (32854554886157354, 1) := by
    exact sj91_11_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 2787734255 117879300 41368945 0 30801337436664014 0 (32854554886157354, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_12_0 : run 49308808782358125 false 37217255 (9276726210095565, 0) = (36220601599036920, 0) := by
  rw [← smallRun_eq 49308808782358125 false 37217255 23]
  decide +kernel

private theorem tj91_12 : fullWord 49308808782358125 2787734255 (9276726210095565, 0) (false, 1103230881185949735) = (46209617394972315, 1) := by
  have ht : val false 39293100 9276726210095565 % 49308808782358125 = 9276726210095565 := by
    apply val_ret 49308808782358125 39293100 9276726210095565 false 39511502985079126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 37217255 (9276726210095565, 0) = (36220601599036920, 0) := by
    exact sj91_12_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 2787734255 39293100 37217255 0 9276726210095565 0 (36220601599036920, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_13_0 : run 49308808782358125 true 250000000 (37323365354975887, 1) = (34443874588460887, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj91_13_1 : run 49308808782358125 true 250000000 (34443874588460887, 0) = (9093927615808387, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj91_13_2 : run 49308808782358125 true 248644745 (9093927615808387, 0) = (46209617394972315, 1) := by
  rw [← smallRun_eq 49308808782358125 true 248644745 25]
  decide +kernel

private theorem tj91_13 : fullWord 49308808782358125 2787734255 (46209617394972315, 1) (true, 1237940031577979173601763156) = (31200963979022344, 1) := by
  have ht : val true 1768189500 37323365354975887 % 49308808782358125 = 37323365354975887 := by
    apply val_ret 49308808782358125 1768189500 37323365354975887 true 40607254291353751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 748644745 (37323365354975887, 1) = (46209617394972315, 1) := by
    exact (joinRun 49308808782358125 true 748644745 500000000 248644745 (37323365354975887, 1) (9093927615808387, 0) (46209617394972315, 1) (by decide) (by decide) (joinRun 49308808782358125 true 500000000 250000000 250000000 (37323365354975887, 1) (34443874588460887, 0) (9093927615808387, 0) (by decide) (by decide) sj91_13_0 sj91_13_1) sj91_13_2)
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 2787734255 1768189500 748644745 0 37323365354975887 1 (46209617394972315, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_14_0 : run 49308808782358125 false 250000000 (44738479483982492, 0) = (27739033385526242, 1) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj91_14_1 : run 49308808782358125 false 250000000 (27739033385526242, 1) = (34854753003765617, 1) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj91_14_2 : run 49308808782358125 false 248644745 (34854753003765617, 1) = (31200963979022344, 1) := by
  rw [← smallRun_eq 49308808782358125 false 248644745 25]
  decide +kernel

private theorem tj91_14 : fullWord 49308808782358125 2787734255 (31200963979022344, 1) (false, 43714229649594412831) = (46225683131662164, 1) := by
  have ht : val false 1768189500 44738479483982492 % 49308808782358125 = 44738479483982492 := by
    apply val_ret 49308808782358125 1768189500 44738479483982492 false 40607254291353751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 748644745 (44738479483982492, 0) = (31200963979022344, 1) := by
    exact (joinRun 49308808782358125 false 748644745 500000000 248644745 (44738479483982492, 0) (34854753003765617, 1) (31200963979022344, 1) (by decide) (by decide) (joinRun 49308808782358125 false 500000000 250000000 250000000 (44738479483982492, 0) (27739033385526242, 1) (34854753003765617, 1) (by decide) (by decide) sj91_14_0 sj91_14_1) sj91_14_2)
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) false 2787734255 1768189500 748644745 0 44738479483982492 0 (31200963979022344, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_15_0 : run 49308808782358125 true 41368945 (30909873183298219, 1) = (46225683131662164, 1) := by
  rw [← smallRun_eq 49308808782358125 true 41368945 23]
  decide +kernel

private theorem tj91_15 : fullWord 49308808782358125 2787734255 (46225683131662164, 1) (true, 1237939839963402053832986864) = (19279104711021420, 0) := by
  have ht : val true 353637900 30909873183298219 % 49308808782358125 = 30909873183298219 := by
    apply val_ret 49308808782358125 353637900 30909873183298219 true 30745492534882126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 41368945 (30909873183298219, 1) = (46225683131662164, 1) := by
    exact sj91_15_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 2787734255 353637900 41368945 0 30909873183298219 1 (46225683131662164, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_16_0 : run 49308808782358125 false 41368945 (40391406882925185, 1) = (19279104711021420, 0) := by
  rw [← smallRun_eq 49308808782358125 false 41368945 23]
  decide +kernel

private theorem tj91_16 : fullWord 49308808782358125 2787734255 (19279104711021420, 0) (false, 720308216440924653695) = (40327047570320135, 1) := by
  have ht : val false 117879300 40391406882925185 % 49308808782358125 = 40391406882925185 := by
    apply val_ret 49308808782358125 117879300 40391406882925185 false 37320000372529876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 41368945 (40391406882925185, 1) = (19279104711021420, 0) := by
    exact sj91_16_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) false 2787734255 117879300 41368945 0 40391406882925185 1 (19279104711021420, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_17_0 : run 49308808782358125 true 250000000 (23899639478254397, 1) = (736749137121272, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj91_17_1 : run 49308808782358125 true 105713745 (736749137121272, 0) = (40327047570320135, 1) := by
  rw [← smallRun_eq 49308808782358125 true 105713745 24]
  decide +kernel

private theorem tj91_17 : fullWord 49308808782358125 2787734255 (40327047570320135, 1) (true, 1237938017598003364216382656) = (34752925927349334, 1) := by
  have ht : val true 392931000 23899639478254397 % 49308808782358125 = 23899639478254397 := by
    apply val_ret 49308808782358125 392931000 23899639478254397 true 38351295719611876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 355713745 (23899639478254397, 1) = (40327047570320135, 1) := by
    exact (joinRun 49308808782358125 true 355713745 250000000 105713745 (23899639478254397, 1) (736749137121272, 0) (40327047570320135, 1) (by decide) (by decide) sj91_17_0 sj91_17_1)
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 2787734255 392931000 355713745 0 23899639478254397 1 (40327047570320135, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_18_0 : run 49308808782358125 false 93759745 (39908951547220062, 0) = (34752925927349334, 1) := by
  rw [← smallRun_eq 49308808782358125 false 93759745 24]
  decide +kernel

private theorem tj91_18 : fullWord 49308808782358125 2787734255 (34752925927349334, 1) (false, 4280722865357147142911) = (6244663121856674, 0) := by
  have ht : val false 130977000 39908951547220062 % 49308808782358125 = 39908951547220062 := by
    apply val_ret 49308808782358125 130977000 39908951547220062 false 12783765239870626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 93759745 (39908951547220062, 0) = (34752925927349334, 1) := by
    exact sj91_18_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) false 2787734255 130977000 93759745 0 39908951547220062 0 (34752925927349334, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_19_0 : run 49308808782358125 true 543695 (6244663121856674, 0) = (26276145640967024, 1) := by
  rw [← smallRun_eq 49308808782358125 true 543695 17]
  decide +kernel

private theorem tj91_19 : fullWord 49308808782358125 2787734255 (6244663121856674, 0) (true, 1237933490600527571830426624) = (8763047458522875, 0) := by
  have ht : val true 1746360 6244663121856674 % 49308808782358125 = 6244663121856674 := by
    apply val_ret 49308808782358125 1746360 6244663121856674 true 31728087823907476 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 543695 (6244663121856674, 0) = (26276145640967024, 1) := by
    exact sj91_19_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) true 2787734255 1746360 543695 0 6244663121856674 0 (26276145640967024, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_20_0 : run 49308808782358125 false 44735 (8763047458522875, 0) = (1699917237805500, 0) := by
  rw [← smallRun_eq 49308808782358125 false 44735 13]
  decide +kernel

private theorem tj91_20 : fullWord 49308808782358125 2787734255 (8763047458522875, 0) (false, 6756146673770930687999) = (20913108804905624, 1) := by
  have ht : val false 83160 8763047458522875 % 49308808782358125 = 8763047458522875 := by
    apply val_ret 49308808782358125 83160 8763047458522875 false 27339284972849851 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 44735 (8763047458522875, 0) = (1699917237805500, 0) := by
    exact sj91_20_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 2787734255 83160 44735 0 8763047458522875 0 (1699917237805500, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_21_0 : run 49308808782358125 true 2785 (47276602067165624, 1) = (20913108804905624, 1) := by
  rw [← smallRun_eq 49308808782358125 true 2785 9]
  decide +kernel

private theorem tj91_21 : fullWord 49308808782358125 2787734255 (20913108804905624, 1) (true, 1237935890808600939444404224) = (42877225028137500, 0) := by
  have ht : val true 3960 47276602067165624 % 49308808782358125 = 47276602067165624 := by
    apply val_ret 49308808782358125 3960 47276602067165624 true 47219068309262851 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 2785 (47276602067165624, 1) = (20913108804905624, 1) := by
    exact sj91_21_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 2787734255 3960 2785 0 47276602067165624 1 (20913108804905624, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_22_0 : run 49308808782358125 false 9 (42877225028137500, 0) = (10719306257034375, 1) := by
  rw [← smallRun_eq 49308808782358125 false 9 1]
  decide +kernel

private theorem tj91_22 : fullWord 49308808782358125 2787734255 (42877225028137500, 0) (false, 1124000727777607680000) = (0, 0) := by
  have ht : val false 11 42877225028137500 % 49308808782358125 = 42877225028137500 := by
    apply val_ret 49308808782358125 11 42877225028137500 false 2048 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 9 (42877225028137500, 0) = (10719306257034375, 1) := by
    exact sj91_22_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 2787734255 11 9 0 42877225028137500 0 (10719306257034375, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj91_23_0 : run 49308808782358125 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq 49308808782358125 false 1 0]
  decide +kernel

private theorem tj91_23 : fullWord 49308808782358125 2787734255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % 49308808782358125 = 0 := by
    apply val_ret 49308808782358125 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 1 (0, 0) = (0, 0) := by
    exact sj91_23_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 2787734255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c91 : wt ((2^2787734345).descFactorial 23/49308808782358125)%2=0 := by
  have hf := falling23 (2^(2787734345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 2787734345-90+90=2787734345 by decide] at hf
  rw [← fullEval 49308808782358125 23 2787734345 word23 (by decide) (by decide) (by dsimp only [word23]; decide) hf]
  rw [show 2787734345-90=2787734255 by decide]
  simp only [word23, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj91_0, tj91_1, tj91_2, tj91_3, tj91_4, tj91_5, tj91_6, tj91_7, tj91_8, tj91_9, tj91_10, tj91_11, tj91_12, tj91_13, tj91_14, tj91_15, tj91_16, tj91_17, tj91_18, tj91_19, tj91_20, tj91_21, tj91_22, tj91_23]

private theorem sj175_0_0 : run 49308808782358125 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq 49308808782358125 false 1 0]
  decide +kernel

private theorem tj175_0 : fullWord 49308808782358125 5359646255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % 49308808782358125 = 0 := by
    apply val_ret 49308808782358125 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 1 (0, 0) = (0, 0) := by
    exact sj175_0_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 5359646255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_1_0 : run 49308808782358125 true 250000000 (17650770418669342, 1) = (31610024523309967, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_1_1 : run 49308808782358125 true 250000000 (31610024523309967, 1) = (39869577448449967, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_1_2 : run 49308808782358125 true 250000000 (39869577448449967, 1) = (33001133170768717, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_1_3 : run 49308808782358125 true 250000000 (33001133170768717, 0) = (26658626225839342, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_1_4 : run 49308808782358125 true 250000000 (26658626225839342, 0) = (19044030362981842, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_1_5 : run 49308808782358125 true 250000000 (19044030362981842, 1) = (26945984270968717, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_1_6 : run 49308808782358125 true 213111745 (26945984270968717, 0) = (0, 0) := by
  rw [← smallRun_eq 49308808782358125 true 213111745 25]
  decide +kernel

private theorem tj175_1 : fullWord 49308808782358125 5359646255 (0, 0) (true, 1237940039285380274899123971) = (8378083781367079, 1) := by
  have ht : val true 3536379000 17650770418669342 % 49308808782358125 = 17650770418669342 := by
    apply val_ret 49308808782358125 3536379000 17650770418669342 true 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 1713111745 (17650770418669342, 1) = (0, 0) := by
    exact (joinRun 49308808782358125 true 1713111745 1500000000 213111745 (17650770418669342, 1) (26945984270968717, 0) (0, 0) (by decide) (by decide) (joinRun 49308808782358125 true 1500000000 1250000000 250000000 (17650770418669342, 1) (19044030362981842, 1) (26945984270968717, 0) (by decide) (by decide) (joinRun 49308808782358125 true 1250000000 1000000000 250000000 (17650770418669342, 1) (26658626225839342, 0) (19044030362981842, 1) (by decide) (by decide) (joinRun 49308808782358125 true 1000000000 750000000 250000000 (17650770418669342, 1) (33001133170768717, 0) (26658626225839342, 0) (by decide) (by decide) (joinRun 49308808782358125 true 750000000 500000000 250000000 (17650770418669342, 1) (39869577448449967, 1) (33001133170768717, 0) (by decide) (by decide) (joinRun 49308808782358125 true 500000000 250000000 250000000 (17650770418669342, 1) (31610024523309967, 1) (39869577448449967, 1) (by decide) (by decide) sj175_1_0 sj175_1_1) sj175_1_2) sj175_1_3) sj175_1_4) sj175_1_5) sj175_1_6)
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 5359646255 3536379000 1713111745 0 17650770418669342 1 (0, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_2_0 : run 49308808782358125 false 250000000 (37322827268263472, 0) = (33379839155002847, 1) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj175_2_1 : run 49308808782358125 false 250000000 (33379839155002847, 1) = (20912873553019097, 0) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj175_2_2 : run 49308808782358125 false 250000000 (20912873553019097, 0) = (58203868509722, 0) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj175_2_3 : run 49308808782358125 false 250000000 (58203868509722, 0) = (41778810649040972, 0) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj175_2_4 : run 49308808782358125 false 250000000 (41778810649040972, 0) = (44876512303320347, 1) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj175_2_5 : run 49308808782358125 false 250000000 (44876512303320347, 1) = (31228054145700347, 0) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj175_2_6 : run 49308808782358125 false 213111745 (31228054145700347, 0) = (8378083781367079, 1) := by
  rw [← smallRun_eq 49308808782358125 false 213111745 25]
  decide +kernel

private theorem tj175_2 : fullWord 49308808782358125 5359646255 (8378083781367079, 1) (false, 30106) = (29632613631568959, 1) := by
  have ht : val false 3536379000 37322827268263472 % 49308808782358125 = 37322827268263472 := by
    apply val_ret 49308808782358125 3536379000 37322827268263472 false 1 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 1713111745 (37322827268263472, 0) = (8378083781367079, 1) := by
    exact (joinRun 49308808782358125 false 1713111745 1500000000 213111745 (37322827268263472, 0) (31228054145700347, 0) (8378083781367079, 1) (by decide) (by decide) (joinRun 49308808782358125 false 1500000000 1250000000 250000000 (37322827268263472, 0) (44876512303320347, 1) (31228054145700347, 0) (by decide) (by decide) (joinRun 49308808782358125 false 1250000000 1000000000 250000000 (37322827268263472, 0) (41778810649040972, 0) (44876512303320347, 1) (by decide) (by decide) (joinRun 49308808782358125 false 1000000000 750000000 250000000 (37322827268263472, 0) (58203868509722, 0) (41778810649040972, 0) (by decide) (by decide) (joinRun 49308808782358125 false 750000000 500000000 250000000 (37322827268263472, 0) (20912873553019097, 0) (58203868509722, 0) (by decide) (by decide) (joinRun 49308808782358125 false 500000000 250000000 250000000 (37322827268263472, 0) (33379839155002847, 1) (20912873553019097, 0) (by decide) (by decide) sj175_2_0 sj175_2_1) sj175_2_2) sj175_2_3) sj175_2_4) sj175_2_5) sj175_2_6)
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) false 5359646255 3536379000 1713111745 0 37322827268263472 0 (8378083781367079, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_3_0 : run 49308808782358125 true 250000000 (26167216340334529, 1) = (6156541663353904, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_3_1 : run 49308808782358125 true 48560145 (6156541663353904, 0) = (29632613631568959, 1) := by
  rw [← smallRun_eq 49308808782358125 true 48560145 23]
  decide +kernel

private theorem tj175_3 : fullWord 49308808782358125 5359646255 (29632613631568959, 1) (true, 1237940039285380274896883909) = (16451795760873780, 0) := by
  have ht : val true 707275800 26167216340334529 % 49308808782358125 = 26167216340334529 := by
    apply val_ret 49308808782358125 707275800 26167216340334529 true 29585285269414876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 298560145 (26167216340334529, 1) = (29632613631568959, 1) := by
    exact (joinRun 49308808782358125 true 298560145 250000000 48560145 (26167216340334529, 1) (6156541663353904, 0) (29632613631568959, 1) (by decide) (by decide) sj175_3_0 sj175_3_1)
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 5359646255 707275800 298560145 0 26167216340334529 1 (29632613631568959, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_4_0 : run 49308808782358125 false 172957055 (16451795760873780, 0) = (20530849194822165, 0) := by
  rw [← smallRun_eq 49308808782358125 false 172957055 25]
  decide +kernel

private theorem tj175_4 : fullWord 49308808782358125 5359646255 (16451795760873780, 0) (false, 116896625) = (1761225786620960, 1) := by
  have ht : val false 235758600 16451795760873780 % 49308808782358125 = 16451795760873780 := by
    apply val_ret 49308808782358125 235758600 16451795760873780 false 42734300944710376 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 172957055 (16451795760873780, 0) = (20530849194822165, 0) := by
    exact sj175_4_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 5359646255 235758600 172957055 0 16451795760873780 0 (20530849194822165, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_5_0 : run 49308808782358125 true 250000000 (1761225786620960, 1) = (7201616788841585, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_5_1 : run 49308808782358125 true 250000000 (7201616788841585, 0) = (46404186614051585, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_5_2 : run 49308808782358125 true 144474255 (46404186614051585, 1) = (39307031652977372, 0) := by
  rw [← smallRun_eq 49308808782358125 true 144474255 25]
  decide +kernel

private theorem tj175_5 : fullWord 49308808782358125 5359646255 (1761225786620960, 1) (true, 1237940039285380270353077026) = (33346434639308229, 1) := by
  have ht : val true 1178793000 1761225786620960 % 49308808782358125 = 1761225786620960 := by
    apply val_ret 49308808782358125 1178793000 1761225786620960 true 16436269594119376 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 644474255 (1761225786620960, 1) = (39307031652977372, 0) := by
    exact (joinRun 49308808782358125 true 644474255 500000000 144474255 (1761225786620960, 1) (46404186614051585, 1) (39307031652977372, 0) (by decide) (by decide) (joinRun 49308808782358125 true 500000000 250000000 250000000 (1761225786620960, 1) (7201616788841585, 0) (46404186614051585, 1) (by decide) (by decide) sj175_5_0 sj175_5_1) sj175_5_2)
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) true 5359646255 1178793000 644474255 0 1761225786620960 1 (39307031652977372, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_6_0 : run 49308808782358125 false 141387745 (43119392632598547, 0) = (33346434639308229, 1) := by
  rw [← smallRun_eq 49308808782358125 false 141387745 25]
  decide +kernel

private theorem tj175_6 : fullWord 49308808782358125 5359646255 (33346434639308229, 1) (false, 136717357941) = (42623710185202344, 1) := by
  have ht : val false 196465500 43119392632598547 % 49308808782358125 = 43119392632598547 := by
    apply val_ret 49308808782358125 196465500 43119392632598547 false 35128497759980626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 141387745 (43119392632598547, 0) = (33346434639308229, 1) := by
    exact sj175_6_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) false 5359646255 196465500 141387745 0 43119392632598547 0 (33346434639308229, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_7_0 : run 49308808782358125 true 250000000 (11753609170584334, 1) = (49015960528051834, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_7_1 : run 49308808782358125 true 48560145 (49015960528051834, 0) = (42623710185202344, 1) := by
  rw [← smallRun_eq 49308808782358125 true 48560145 23]
  decide +kernel

private theorem tj175_7 : fullWord 49308808782358125 5359646255 (42623710185202344, 1) (true, 1237940039285377018808020794) = (17538848918879485, 0) := by
  have ht : val true 353637900 11753609170584334 % 49308808782358125 = 11753609170584334 := by
    apply val_ret 49308808782358125 353637900 11753609170584334 true 30745492534882126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 298560145 (11753609170584334, 1) = (42623710185202344, 1) := by
    exact (joinRun 49308808782358125 true 298560145 250000000 48560145 (11753609170584334, 1) (49015960528051834, 0) (42623710185202344, 1) (by decide) (by decide) sj175_7_0 sj175_7_1)
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 5359646255 353637900 298560145 0 11753609170584334 1 (42623710185202344, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_8_0 : run 49308808782358125 false 250000000 (10984796534923355, 1) = (48424577506813355, 1) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj175_8_1 : run 49308808782358125 false 48560145 (48424577506813355, 1) = (17538848918879485, 0) := by
  rw [← smallRun_eq 49308808782358125 false 48560145 23]
  decide +kernel

private theorem tj175_8 : fullWord 49308808782358125 5359646255 (17538848918879485, 0) (false, 62382416421940) = (7167257219545335, 0) := by
  have ht : val false 353637900 10984796534923355 % 49308808782358125 = 10984796534923355 := by
    apply val_ret 49308808782358125 353637900 10984796534923355 false 30745492534882126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 298560145 (10984796534923355, 1) = (17538848918879485, 0) := by
    exact (joinRun 49308808782358125 false 298560145 250000000 48560145 (10984796534923355, 1) (48424577506813355, 1) (17538848918879485, 0) (by decide) (by decide) sj175_8_0 sj175_8_1)
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) false 5359646255 353637900 298560145 0 10984796534923355 1 (17538848918879485, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_9_0 : run 49308808782358125 true 250000000 (22872496318383622, 1) = (15454160170289872, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_9_1 : run 49308808782358125 true 250000000 (15454160170289872, 0) = (5002030873621747, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_9_2 : run 49308808782358125 true 250000000 (5002030873621747, 1) = (575475501687997, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_9_3 : run 49308808782358125 true 250000000 (575475501687997, 1) = (28008285026062372, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_9_4 : run 49308808782358125 true 250000000 (28008285026062372, 0) = (29583986860334872, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_9_5 : run 49308808782358125 true 250000000 (29583986860334872, 1) = (48153910383791122, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_9_6 : run 49308808782358125 true 213111745 (48153910383791122, 0) = (7167257219545335, 0) := by
  rw [← smallRun_eq 49308808782358125 true 213111745 25]
  decide +kernel

private theorem tj175_9 : fullWord 49308808782358125 5359646255 (7167257219545335, 0) (true, 1237940039284409024438184311) = (13050064345642389, 1) := by
  have ht : val true 1768189500 22872496318383622 % 49308808782358125 = 22872496318383622 := by
    apply val_ret 49308808782358125 1768189500 22872496318383622 true 40607254291353751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 1713111745 (22872496318383622, 1) = (7167257219545335, 0) := by
    exact (joinRun 49308808782358125 true 1713111745 1500000000 213111745 (22872496318383622, 1) (48153910383791122, 0) (7167257219545335, 0) (by decide) (by decide) (joinRun 49308808782358125 true 1500000000 1250000000 250000000 (22872496318383622, 1) (29583986860334872, 1) (48153910383791122, 0) (by decide) (by decide) (joinRun 49308808782358125 true 1250000000 1000000000 250000000 (22872496318383622, 1) (28008285026062372, 0) (29583986860334872, 1) (by decide) (by decide) (joinRun 49308808782358125 true 1000000000 750000000 250000000 (22872496318383622, 1) (575475501687997, 1) (28008285026062372, 0) (by decide) (by decide) (joinRun 49308808782358125 true 750000000 500000000 250000000 (22872496318383622, 1) (5002030873621747, 1) (575475501687997, 1) (by decide) (by decide) (joinRun 49308808782358125 true 500000000 250000000 250000000 (22872496318383622, 1) (15454160170289872, 0) (5002030873621747, 1) (by decide) (by decide) sj175_9_0 sj175_9_1) sj175_9_2) sj175_9_3) sj175_9_4) sj175_9_5) sj175_9_6)
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 5359646255 1768189500 1713111745 0 22872496318383622 1 (7167257219545335, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_10_0 : run 49308808782358125 false 141387745 (42504173811573552, 1) = (13050064345642389, 1) := by
  rw [← smallRun_eq 49308808782358125 false 141387745 25]
  decide +kernel

private theorem tj175_10 : fullWord 49308808782358125 5359646255 (13050064345642389, 1) (false, 12363045847086206) = (27007660564138604, 1) := by
  have ht : val false 196465500 42504173811573552 % 49308808782358125 = 42504173811573552 := by
    apply val_ret 49308808782358125 196465500 42504173811573552 false 35128497759980626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 141387745 (42504173811573552, 1) = (13050064345642389, 1) := by
    exact sj175_10_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) false 5359646255 196465500 141387745 0 42504173811573552 1 (13050064345642389, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_11_0 : run 49308808782358125 true 62801545 (3905623555377764, 1) = (27007660564138604, 1) := by
  rw [← smallRun_eq 49308808782358125 true 62801545 23]
  decide +kernel

private theorem tj175_11 : fullWord 49308808782358125 5359646255 (27007660564138604, 1) (true, 1237940039156373615080792929) = (31689821111167440, 0) := by
  have ht : val true 117879300 3905623555377764 % 49308808782358125 = 3905623555377764 := by
    apply val_ret 49308808782358125 117879300 3905623555377764 true 37320000372529876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 62801545 (3905623555377764, 1) = (27007660564138604, 1) := by
    exact sj175_11_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 5359646255 117879300 62801545 0 3905623555377764 1 (27007660564138604, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_12_0 : run 49308808782358125 false 15784655 (31689821111167440, 0) = (31543086141421920, 1) := by
  rw [← smallRun_eq 49308808782358125 false 15784655 21]
  decide +kernel

private theorem tj175_12 : fullWord 49308808782358125 5359646255 (31689821111167440, 0) (false, 1103230881185949735) = (5086460663440440, 0) := by
  have ht : val false 39293100 31689821111167440 % 49308808782358125 = 31689821111167440 := by
    apply val_ret 49308808782358125 39293100 31689821111167440 false 39511502985079126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 15784655 (31689821111167440, 0) = (31543086141421920, 1) := by
    exact sj175_12_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 5359646255 39293100 15784655 0 31689821111167440 0 (31543086141421920, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_13_0 : run 49308808782358125 true 250000000 (13545995112099637, 0) = (21385810602619012, 1) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_13_1 : run 49308808782358125 true 250000000 (21385810602619012, 1) = (28193782401069637, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_13_2 : run 49308808782358125 true 250000000 (28193782401069637, 0) = (11815006685432137, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_13_3 : run 49308808782358125 true 250000000 (11815006685432137, 0) = (17666290802998387, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_13_4 : run 49308808782358125 true 250000000 (17666290802998387, 0) = (732115634160262, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_13_5 : run 49308808782358125 true 250000000 (732115634160262, 0) = (24193211007665887, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_13_6 : run 49308808782358125 true 213111745 (24193211007665887, 0) = (5086460663440440, 0) := by
  rw [← smallRun_eq 49308808782358125 true 213111745 25]
  decide +kernel

private theorem tj175_13 : fullWord 49308808782358125 5359646255 (5086460663440440, 0) (true, 1237940031577979173601763156) = (48156957512876719, 0) := by
  have ht : val true 1768189500 13545995112099637 % 49308808782358125 = 13545995112099637 := by
    apply val_ret 49308808782358125 1768189500 13545995112099637 true 40607254291353751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 1713111745 (13545995112099637, 0) = (5086460663440440, 0) := by
    exact (joinRun 49308808782358125 true 1713111745 1500000000 213111745 (13545995112099637, 0) (24193211007665887, 0) (5086460663440440, 0) (by decide) (by decide) (joinRun 49308808782358125 true 1500000000 1250000000 250000000 (13545995112099637, 0) (732115634160262, 0) (24193211007665887, 0) (by decide) (by decide) (joinRun 49308808782358125 true 1250000000 1000000000 250000000 (13545995112099637, 0) (17666290802998387, 0) (732115634160262, 0) (by decide) (by decide) (joinRun 49308808782358125 true 1000000000 750000000 250000000 (13545995112099637, 0) (11815006685432137, 0) (17666290802998387, 0) (by decide) (by decide) (joinRun 49308808782358125 true 750000000 500000000 250000000 (13545995112099637, 0) (28193782401069637, 0) (11815006685432137, 0) (by decide) (by decide) (joinRun 49308808782358125 true 500000000 250000000 250000000 (13545995112099637, 0) (21385810602619012, 1) (28193782401069637, 0) (by decide) (by decide) sj175_13_0 sj175_13_1) sj175_13_2) sj175_13_3) sj175_13_4) sj175_13_5) sj175_13_6)
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 5359646255 1768189500 1713111745 0 13545995112099637 0 (5086460663440440, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_14_0 : run 49308808782358125 false 250000000 (496979114040617, 0) = (7080006781059992, 0) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj175_14_1 : run 49308808782358125 false 250000000 (7080006781059992, 0) = (35634338913368117, 0) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj175_14_2 : run 49308808782358125 false 250000000 (35634338913368117, 0) = (24140515076336867, 0) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj175_14_3 : run 49308808782358125 false 250000000 (24140515076336867, 0) = (39396957330068117, 0) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj175_14_4 : run 49308808782358125 false 250000000 (39396957330068117, 0) = (35202495505121867, 0) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj175_14_5 : run 49308808782358125 false 250000000 (35202495505121867, 0) = (11213900108820617, 1) := by
  rw [← smallRun_eq 49308808782358125 false 250000000 25]
  decide +kernel

private theorem sj175_14_6 : run 49308808782358125 false 213111745 (11213900108820617, 1) = (48156957512876719, 0) := by
  rw [← smallRun_eq 49308808782358125 false 213111745 25]
  decide +kernel

private theorem tj175_14 : fullWord 49308808782358125 5359646255 (48156957512876719, 0) (false, 43714229649594412831) = (12703489018754664, 1) := by
  have ht : val false 1768189500 496979114040617 % 49308808782358125 = 496979114040617 := by
    apply val_ret 49308808782358125 1768189500 496979114040617 false 40607254291353751 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 1713111745 (496979114040617, 0) = (48156957512876719, 0) := by
    exact (joinRun 49308808782358125 false 1713111745 1500000000 213111745 (496979114040617, 0) (11213900108820617, 1) (48156957512876719, 0) (by decide) (by decide) (joinRun 49308808782358125 false 1500000000 1250000000 250000000 (496979114040617, 0) (35202495505121867, 0) (11213900108820617, 1) (by decide) (by decide) (joinRun 49308808782358125 false 1250000000 1000000000 250000000 (496979114040617, 0) (39396957330068117, 0) (35202495505121867, 0) (by decide) (by decide) (joinRun 49308808782358125 false 1000000000 750000000 250000000 (496979114040617, 0) (24140515076336867, 0) (39396957330068117, 0) (by decide) (by decide) (joinRun 49308808782358125 false 750000000 500000000 250000000 (496979114040617, 0) (35634338913368117, 0) (24140515076336867, 0) (by decide) (by decide) (joinRun 49308808782358125 false 500000000 250000000 250000000 (496979114040617, 0) (7080006781059992, 0) (35634338913368117, 0) (by decide) (by decide) sj175_14_0 sj175_14_1) sj175_14_2) sj175_14_3) sj175_14_4) sj175_14_5) sj175_14_6)
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) false 5359646255 1768189500 1713111745 0 496979114040617 0 (48156957512876719, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_15_0 : run 49308808782358125 true 250000000 (25257875338680094, 1) = (24107239231475719, 0) := by
  rw [← smallRun_eq 49308808782358125 true 250000000 25]
  decide +kernel

private theorem sj175_15_1 : run 49308808782358125 true 48560145 (24107239231475719, 0) = (12703489018754664, 1) := by
  rw [← smallRun_eq 49308808782358125 true 48560145 23]
  decide +kernel

private theorem tj175_15 : fullWord 49308808782358125 5359646255 (12703489018754664, 1) (true, 1237939839963402053832986864) = (41497303134692670, 0) := by
  have ht : val true 353637900 25257875338680094 % 49308808782358125 = 25257875338680094 := by
    apply val_ret 49308808782358125 353637900 25257875338680094 true 30745492534882126 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 298560145 (25257875338680094, 1) = (12703489018754664, 1) := by
    exact (joinRun 49308808782358125 true 298560145 250000000 48560145 (25257875338680094, 1) (24107239231475719, 0) (12703489018754664, 1) (by decide) (by decide) sj175_15_0 sj175_15_1)
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 5359646255 353637900 298560145 0 25257875338680094 1 (12703489018754664, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_16_0 : run 49308808782358125 false 62801545 (46628094159745185, 0) = (41497303134692670, 0) := by
  rw [← smallRun_eq 49308808782358125 false 62801545 23]
  decide +kernel

private theorem tj175_16 : fullWord 49308808782358125 5359646255 (41497303134692670, 0) (false, 720308216440924653695) = (29412844835885135, 1) := by
  have ht : val false 117879300 46628094159745185 % 49308808782358125 = 46628094159745185 := by
    apply val_ret 49308808782358125 117879300 46628094159745185 false 37320000372529876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 62801545 (46628094159745185, 0) = (41497303134692670, 0) := by
    exact sj175_16_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) false 5359646255 117879300 62801545 0 46628094159745185 0 (41497303134692670, 0) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_17_0 : run 49308808782358125 true 141387745 (34229152780487522, 0) = (29412844835885135, 1) := by
  rw [← smallRun_eq 49308808782358125 true 141387745 25]
  decide +kernel

private theorem tj175_17 : fullWord 49308808782358125 5359646255 (29412844835885135, 1) (true, 1237938017598003364216382656) = (4349075452851834, 1) := by
  have ht : val true 392931000 34229152780487522 % 49308808782358125 = 34229152780487522 := by
    apply val_ret 49308808782358125 392931000 34229152780487522 true 38351295719611876 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 141387745 (34229152780487522, 0) = (29412844835885135, 1) := by
    exact sj175_17_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 5359646255 392931000 141387745 0 34229152780487522 0 (29412844835885135, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_18_0 : run 49308808782358125 false 120566255 (4349075452851834, 1) = (34451850180002562, 1) := by
  rw [← smallRun_eq 49308808782358125 false 120566255 24]
  decide +kernel

private theorem tj175_18 : fullWord 49308808782358125 5359646255 (4349075452851834, 1) (false, 4280722865357147142911) = (15794590514487299, 1) := by
  have ht : val false 130977000 4349075452851834 % 49308808782358125 = 4349075452851834 := by
    apply val_ret 49308808782358125 130977000 4349075452851834 false 12783765239870626 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 120566255 (4349075452851834, 1) = (34451850180002562, 1) := by
    exact sj175_18_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 5359646255 130977000 120566255 0 4349075452851834 1 (34451850180002562, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_19_0 : run 49308808782358125 true 1678945 (24716973821762024, 1) = (15794590514487299, 1) := by
  rw [← smallRun_eq 49308808782358125 true 1678945 18]
  decide +kernel

private theorem tj175_19 : fullWord 49308808782358125 5359646255 (15794590514487299, 1) (true, 1237933490600527571830426624) = (11491598142131625, 1) := by
  have ht : val true 1746360 24716973821762024 % 49308808782358125 = 24716973821762024 := by
    apply val_ret 49308808782358125 1746360 24716973821762024 true 31728087823907476 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 1678945 (24716973821762024, 1) = (15794590514487299, 1) := by
    exact sj175_19_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) true 5359646255 1746360 1678945 0 24716973821762024 1 (15794590514487299, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_20_0 : run 49308808782358125 false 15745 (14563084746246750, 1) = (11491598142131625, 1) := by
  rw [← smallRun_eq 49308808782358125 false 15745 11]
  decide +kernel

private theorem tj175_20 : fullWord 49308808782358125 5359646255 (11491598142131625, 1) (false, 6756146673770930687999) = (23056970056312499, 1) := by
  have ht : val false 83160 14563084746246750 % 49308808782358125 = 14563084746246750 := by
    apply val_ret 49308808782358125 83160 14563084746246750 false 27339284972849851 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 15745 (14563084746246750, 1) = (11491598142131625, 1) := by
    exact sj175_20_0
  unfold fullWord
  rw [run_backward 49308808782358125 (by decide) false 5359646255 83160 15745 0 14563084746246750 1 (11491598142131625, 1) (by decide) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_21_0 : run 49308808782358125 true 95 (23056970056312499, 1) = (30125712055910624, 0) := by
  rw [← smallRun_eq 49308808782358125 true 95 4]
  decide +kernel

private theorem tj175_21 : fullWord 49308808782358125 5359646255 (23056970056312499, 1) (true, 1237935890808600939444404224) = (23582473765475625, 0) := by
  have ht : val true 3960 23056970056312499 % 49308808782358125 = 23056970056312499 := by
    apply val_ret 49308808782358125 3960 23056970056312499 true 47219068309262851 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 true 95 (23056970056312499, 1) = (30125712055910624, 0) := by
    exact sj175_21_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) true 5359646255 3960 95 0 23056970056312499 1 (30125712055910624, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_22_0 : run 49308808782358125 false 7 (23582473765475625, 0) = (10719306257034375, 1) := by
  rw [← smallRun_eq 49308808782358125 false 7 0]
  decide +kernel

private theorem tj175_22 : fullWord 49308808782358125 5359646255 (23582473765475625, 0) (false, 1124000727777607680000) = (0, 0) := by
  have ht : val false 11 23582473765475625 % 49308808782358125 = 23582473765475625 := by
    apply val_ret 49308808782358125 11 23582473765475625 false 2048 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 7 (23582473765475625, 0) = (10719306257034375, 1) := by
    exact sj175_22_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 5359646255 11 7 0 23582473765475625 0 (10719306257034375, 1) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem sj175_23_0 : run 49308808782358125 false 1 (0, 0) = (0, 0) := by
  rw [← smallRun_eq 49308808782358125 false 1 0]
  decide +kernel

private theorem tj175_23 : fullWord 49308808782358125 5359646255 (0, 0) (false, 0) = (0, 0) := by
  have ht : val false 1 0 % 49308808782358125 = 0 := by
    apply val_ret 49308808782358125 1 0 false 2 _ (by decide) (by decide)
    rw [← modPow_eq]; decide +kernel
  have hgap : run 49308808782358125 false 1 (0, 0) = (0, 0) := by
    exact sj175_23_0
  unfold fullWord
  rw [run_forward 49308808782358125 (by decide) false 5359646255 1 1 0 0 0 (0, 0) (by decide) ht (by decide) (by simpa only [smallRun_eq] using hgap)]
  decide +kernel

private theorem c175 : wt ((2^5359646345).descFactorial 23/49308808782358125)%2=0 := by
  have hf := falling23 (2^(5359646345-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, show 5359646345-90+90=5359646345 by decide] at hf
  rw [← fullEval 49308808782358125 23 5359646345 word23 (by decide) (by decide) (by dsimp only [word23]; decide) hf]
  rw [show 5359646345-90=5359646255 by decide]
  simp only [word23, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tj175_0, tj175_1, tj175_2, tj175_3, tj175_4, tj175_5, tj175_6, tj175_7, tj175_8, tj175_9, tj175_10, tj175_11, tj175_12, tj175_13, tj175_14, tj175_15, tj175_16, tj175_17, tj175_18, tj175_19, tj175_20, tj175_21, tj175_22, tj175_23]

theorem finite_23 (r : ℕ) (hr : r ∈ ([215822345, 2144756345, 2787734345, 5359646345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact c7
  · exact c70
  · exact c91
  · exact c175

end ClassSeven

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
  exact ⟨ClassSeven.finite_22, ClassSeven.finite_23⟩
