import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1


/- High-to-low division certificates for column 21. The falling-factorial word follows the merged column-20 reduction by volskew90. -/
namespace PascalColumn21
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


private def word21 : List (Bool × ℕ) :=
  [(false, 0), (false, 2432902008176640000), (true, 28140540110657503232), (false, 13803759753640703999), (true, 24022556902268114432), (false, 8037811822645051775), (true, 33293508629471496032), (false, 1206647803780373359), (true, 36582154504257712592), (false, 63030812099294895), (true, 36883345847553591782), (false, 1307535010540394), (true, 36893352562236203702), (false, 11310276995380), (true, 36893487391307918732), (false, 40171771629), (true, 36893488145746822412), (false, 53327945), (true, 36893488147417846382), (false, 20614), (true, 36893488147419103022), (false, 0)]

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem falling21 (x B : ℕ) (hx : 0 < x) (hB : B = 36893488147419103232) :
    word21.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 21 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 36893488147419103022) 20614) 36893488147417846382) 53327945) 36893488145746822412) 40171771629) 36893487391307918732) 11310276995380) 36893352562236203702) 1307535010540394) 36883345847553591782) 63030812099294895) 36582154504257712592) 1206647803780373359) 33293508629471496032) 8037811822645051775) 24022556902268114432) 13803759753640703999) 28140540110657503232) 2432902008176640000) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 36893488147419103232) :
            y.succ * 36893488147419103232 - j = y * 36893488147419103232 + (36893488147419103232 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 36893488147419103232).descFactorial j = r)
            (hj : j ≤ 36893488147419103232) :
            (y.succ * 36893488147419103232).descFactorial (j+1) = (y * 36893488147419103232 + (36893488147419103232 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 36893488147419103232).descFactorial 0 = 1 := rfl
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
        rw [f21]
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring


private def bitsParity : ℕ → ℕ → ℕ
  | 0, n => wt n % 2
  | h + 1, n =>
    let w := 8 * 2^h
    bitsParity h ((n >>> w) ^^^ (n &&& ((1 <<< w) - 1)))

private theorem bitsParity_spec (h n : ℕ) : bitsParity h n = wt n % 2 := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    rw [bitsParity, ih, xorParity, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    have hjoin := count_ones_append (n / 2^(8 * 2^h)) (8 * 2^h) (n % 2^(8 * 2^h))
      (Nat.mod_lt _ (by positivity))
    rw [Nat.div_add_mod'] at hjoin
    exact congrArg (· % 2) hjoin.symm

private def directStep (e level : ℕ) (st : ℕ × ℕ) (s : Bool × ℕ) : ℕ × ℕ :=
  let fill := if s.1 then (1 <<< e) - 1 else 0
  let v := (((st.1 <<< e) + fill) <<< 65) + s.2
  (v % 194896477400625, (st.2 + bitsParity level (v / 194896477400625)) % 2)

private theorem directStep_spec (e level n : ℕ) (s : Bool × ℕ)
    (hs : s.2 < 2^65) :
    directStep e level (n % 194896477400625, wt (n / 194896477400625) % 2) s =
      let v := (n * 2^e + (if s.1 then 2^e - 1 else 0)) * 2^65 + s.2
      (v % 194896477400625, wt (v / 194896477400625) % 2) := by
  let fill : ℕ := if s.1 then 2^e - 1 else 0
  let c := fill * 2^65 + s.2
  have hfill : fill < 2^e := by
    dsimp [fill]
    cases s.1 <;> simp
  have hc : c < 2^(e+65) := by
    dsimp [c]
    rw [pow_add]
    nlinarith only [Nat.mul_le_mul_right (2^65) (Nat.succ_le_of_lt hfill), hs]
  have hj (x : ℕ) : x * 2^(e+65) + c =
      (x * 2^e + fill) * 2^65 + s.2 := by
    dsimp [c]
    rw [pow_add]
    ring
  have hx := stepPlain_spec 194896477400625 (e+65) c n (by decide) hc
  simp only [stepPlain, hj] at hx
  simpa only [directStep, Nat.shiftLeft_eq, one_mul, bitsParity_spec, fill] using hx

private theorem directFold_spec (e level : ℕ) :
    ∀ (ls : List (Bool × ℕ)) (n : ℕ), (∀ s ∈ ls, s.2 < 2^65) →
    ls.foldl (directStep e level) (n % 194896477400625, wt (n / 194896477400625) % 2) =
      let m := ls.foldl (fun acc s =>
        (acc * 2^e + (if s.1 then 2^e - 1 else 0)) * 2^65 + s.2) n
      (m % 194896477400625, wt (m / 194896477400625) % 2)
  | [], _, _ => rfl
  | s :: ls, n, hlt => by
    simp only [List.foldl_cons]
    rw [directStep_spec e level n s (hlt s (by simp))]
    exact directFold_spec e level ls _ (fun x hx => hlt x (by simp [hx]))

private theorem directEval_eq (r level : ℕ) (hr : 65 ≤ r) :
    (word21.reverse.foldl (directStep (r - 65) level) (0,0)).2 =
    wt ((2 ^ r).descFactorial 21 / 194896477400625) % 2 := by
  have hf := directFold_spec (r - 65) level word21.reverse 0
    (by intro s hs; rw [List.mem_reverse] at hs; revert s hs; decide)
  have hh : (0 % 194896477400625, wt (0 / 194896477400625) % 2) = (0, 0) := by rfl
  simp only [hh, List.foldl_reverse] at hf
  have hfall := falling21 (2^(r-65)) (2^65) (by positivity) (by decide)
  rw [← pow_add, Nat.sub_add_cancel hr] at hfall
  have he := congrArg Prod.snd hf
  rw [List.foldl_reverse]
  simpa only [hfall] using he

private theorem tr0_0 : directStep 1496280 18 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem tr0_1 : directStep 1496280 18 (0, 0) (true, 36893488147419103022) = (62500745607122, 0) := by decide +kernel

private theorem tr0_2 : directStep 1496280 18 (62500745607122, 0) (false, 20614) = (162226921571618, 0) := by decide +kernel

private theorem tr0_3 : directStep 1496280 18 (162226921571618, 0) (true, 36893488147417846382) = (74275777647408, 0) := by decide +kernel

private theorem tr0_4 : directStep 1496280 18 (74275777647408, 0) (false, 53327945) = (104012831129651, 1) := by decide +kernel

private theorem tr0_5 : directStep 1496280 18 (104012831129651, 1) (true, 36893488145746822412) = (60406004036394, 0) := by decide +kernel

private theorem tr0_6 : directStep 1496280 18 (60406004036394, 0) (false, 40171771629) = (25722045410562, 1) := by decide +kernel

private theorem tr0_7 : directStep 1496280 18 (25722045410562, 1) (true, 36893487391307918732) = (27388429482791, 1) := by decide +kernel

private theorem tr0_8 : directStep 1496280 18 (27388429482791, 1) (false, 11310276995380) = (99442285770242, 1) := by decide +kernel

private theorem tr0_9 : directStep 1496280 18 (99442285770242, 1) (true, 36893352562236203702) = (125043740032146, 1) := by decide +kernel

private theorem tr0_10 : directStep 1496280 18 (125043740032146, 1) (false, 1307535010540394) = (149924270179241, 1) := by decide +kernel

private theorem tr0_11 : directStep 1496280 18 (149924270179241, 1) (true, 36883345847553591782) = (180832036420269, 0) := by decide +kernel

private theorem tr0_12 : directStep 1496280 18 (180832036420269, 0) (false, 63030812099294895) = (182169345350328, 1) := by decide +kernel

private theorem tr0_13 : directStep 1496280 18 (182169345350328, 1) (true, 36582154504257712592) = (121138327665338, 1) := by decide +kernel

private theorem tr0_14 : directStep 1496280 18 (121138327665338, 1) (false, 1206647803780373359) = (79967365191575, 1) := by decide +kernel

private theorem tr0_15 : directStep 1496280 18 (79967365191575, 1) (true, 33293508629471496032) = (79091668379907, 1) := by decide +kernel

private theorem tr0_16 : directStep 1496280 18 (79091668379907, 1) (false, 8037811822645051775) = (156586360526774, 1) := by decide +kernel

private theorem tr0_17 : directStep 1496280 18 (156586360526774, 1) (true, 24022556902268114432) = (73376703468000, 0) := by decide +kernel

private theorem tr0_18 : directStep 1496280 18 (73376703468000, 0) (false, 13803759753640703999) = (8525008012499, 1) := by decide +kernel

private theorem tr0_19 : directStep 1496280 18 (8525008012499, 1) (true, 28140540110657503232) = (176334908124375, 0) := by decide +kernel

private theorem tr0_20 : directStep 1496280 18 (176334908124375, 0) (false, 2432902008176640000) = (0, 0) := by decide +kernel

private theorem tr0_21 : directStep 1496280 18 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem cer0 : wt ((2 ^ 1496345).descFactorial 21 / 194896477400625) % 2 = 0 := by
  rw [← directEval_eq 1496345 18 (by decide)]
  rw [show 1496345 - 65 = 1496280 by decide]
  simp only [word21, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tr0_0, tr0_1, tr0_2, tr0_3, tr0_4, tr0_5, tr0_6, tr0_7, tr0_8, tr0_9, tr0_10, tr0_11, tr0_12, tr0_13, tr0_14, tr0_15, tr0_16, tr0_17, tr0_18, tr0_19, tr0_20, tr0_21]

private theorem tr1_0 : directStep 32114280 22 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem tr1_1 : directStep 32114280 22 (0, 0) (true, 36893488147419103022) = (164589376626497, 1) := by decide +kernel

private theorem tr1_2 : directStep 32114280 22 (164589376626497, 1) (false, 20614) = (69419075190368, 1) := by decide +kernel

private theorem tr1_3 : directStep 32114280 22 (69419075190368, 1) (true, 36893488147417846382) = (167083624028658, 0) := by decide +kernel

private theorem tr1_4 : directStep 32114280 22 (167083624028658, 0) (false, 53327945) = (122574400405901, 1) := by decide +kernel

private theorem tr1_5 : directStep 32114280 22 (122574400405901, 1) (true, 36893488145746822412) = (153213850417644, 1) := by decide +kernel

private theorem tr1_6 : directStep 32114280 22 (153213850417644, 1) (false, 40171771629) = (16441260772437, 0) := by decide +kernel

private theorem tr1_7 : directStep 32114280 22 (16441260772437, 0) (true, 36893487391307918732) = (110915491225916, 0) := by decide +kernel

private theorem tr1_8 : directStep 32114280 22 (110915491225916, 0) (false, 11310276995380) = (136565424322742, 1) := by decide +kernel

private theorem tr1_9 : directStep 32114280 22 (136565424322742, 1) (true, 36893352562236203702) = (60078247565271, 0) := by decide +kernel

private theorem tr1_10 : directStep 32114280 22 (60078247565271, 0) (false, 1307535010540394) = (75677993074241, 1) := by decide +kernel

private theorem tr1_11 : directStep 32114280 22 (75677993074241, 1) (true, 36883345847553591782) = (171551251782144, 1) := by decide +kernel

private theorem tr1_12 : directStep 32114280 22 (171551251782144, 1) (false, 63030812099294895) = (191450129988453, 1) := by decide +kernel

private theorem tr1_13 : directStep 32114280 22 (191450129988453, 1) (true, 36582154504257712592) = (130419112303463, 1) := by decide +kernel

private theorem tr1_14 : directStep 32114280 22 (130419112303463, 1) (false, 1206647803780373359) = (135652073020325, 0) := by decide +kernel

private theorem tr1_15 : directStep 32114280 22 (135652073020325, 0) (true, 33293508629471496032) = (51249314465532, 0) := by decide +kernel

private theorem tr1_16 : directStep 32114280 22 (51249314465532, 0) (false, 8037811822645051775) = (17374590954899, 1) := by decide +kernel

private theorem tr1_17 : directStep 32114280 22 (17374590954899, 1) (true, 24022556902268114432) = (184746119125500, 0) := by decide +kernel

private theorem tr1_18 : directStep 32114280 22 (184746119125500, 0) (false, 13803759753640703999) = (8525008012499, 1) := by decide +kernel

private theorem tr1_19 : directStep 32114280 22 (8525008012499, 1) (true, 28140540110657503232) = (176334908124375, 0) := by decide +kernel

private theorem tr1_20 : directStep 32114280 22 (176334908124375, 0) (false, 2432902008176640000) = (0, 0) := by decide +kernel

private theorem tr1_21 : directStep 32114280 22 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem cer1 : wt ((2 ^ 32114345).descFactorial 21 / 194896477400625) % 2 = 0 := by
  rw [← directEval_eq 32114345 22 (by decide)]
  rw [show 32114345 - 65 = 32114280 by decide]
  simp only [word21, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tr1_0, tr1_1, tr1_2, tr1_3, tr1_4, tr1_5, tr1_6, tr1_7, tr1_8, tr1_9, tr1_10, tr1_11, tr1_12, tr1_13, tr1_14, tr1_15, tr1_16, tr1_17, tr1_18, tr1_19, tr1_20, tr1_21]

private theorem tr2_0 : directStep 62732280 23 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem tr2_1 : directStep 62732280 23 (0, 0) (true, 36893488147419103022) = (71781530245247, 1) := by decide +kernel

private theorem tr2_2 : directStep 62732280 23 (71781530245247, 1) (false, 20614) = (171507706209743, 0) := by decide +kernel

private theorem tr2_3 : directStep 62732280 23 (171507706209743, 0) (true, 36893488147417846382) = (64994993009283, 0) := by decide +kernel

private theorem tr2_4 : directStep 62732280 23 (64994993009283, 0) (false, 53327945) = (141135969682151, 1) := by decide +kernel

private theorem tr2_5 : directStep 62732280 23 (141135969682151, 1) (true, 36893488145746822412) = (51125219398269, 1) := by decide +kernel

private theorem tr2_6 : directStep 62732280 23 (51125219398269, 1) (false, 40171771629) = (7160476134312, 0) := by decide +kernel

private theorem tr2_7 : directStep 62732280 23 (7160476134312, 0) (true, 36893487391307918732) = (194442552969041, 1) := by decide +kernel

private theorem tr2_8 : directStep 62732280 23 (194442552969041, 1) (false, 11310276995380) = (173688562875242, 1) := by decide +kernel

private theorem tr2_9 : directStep 62732280 23 (173688562875242, 1) (true, 36893352562236203702) = (190009232499021, 1) := by decide +kernel

private theorem tr2_10 : directStep 62732280 23 (190009232499021, 1) (false, 1307535010540394) = (1431715969241, 0) := by decide +kernel

private theorem tr2_11 : directStep 62732280 23 (1431715969241, 0) (true, 36883345847553591782) = (162270467144019, 0) := by decide +kernel

private theorem tr2_12 : directStep 62732280 23 (162270467144019, 0) (false, 63030812099294895) = (5834437225953, 0) := by decide +kernel

private theorem tr2_13 : directStep 62732280 23 (5834437225953, 0) (true, 36582154504257712592) = (139699896941588, 1) := by decide +kernel

private theorem tr2_14 : directStep 62732280 23 (139699896941588, 1) (false, 1206647803780373359) = (191336780849075, 1) := by decide +kernel

private theorem tr2_15 : directStep 62732280 23 (191336780849075, 1) (true, 33293508629471496032) = (23406960551157, 0) := by decide +kernel

private theorem tr2_16 : directStep 62732280 23 (23406960551157, 0) (false, 8037811822645051775) = (73059298783649, 1) := by decide +kernel

private theorem tr2_17 : directStep 62732280 23 (73059298783649, 1) (true, 24022556902268114432) = (101219057382375, 1) := by decide +kernel

private theorem tr2_18 : directStep 62732280 23 (101219057382375, 1) (false, 13803759753640703999) = (8525008012499, 1) := by decide +kernel

private theorem tr2_19 : directStep 62732280 23 (8525008012499, 1) (true, 28140540110657503232) = (176334908124375, 0) := by decide +kernel

private theorem tr2_20 : directStep 62732280 23 (176334908124375, 0) (false, 2432902008176640000) = (0, 0) := by decide +kernel

private theorem tr2_21 : directStep 62732280 23 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem cer2 : wt ((2 ^ 62732345).descFactorial 21 / 194896477400625) % 2 = 0 := by
  rw [← directEval_eq 62732345 23 (by decide)]
  rw [show 62732345 - 65 = 62732280 by decide]
  simp only [word21, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tr2_0, tr2_1, tr2_2, tr2_3, tr2_4, tr2_5, tr2_6, tr2_7, tr2_8, tr2_9, tr2_10, tr2_11, tr2_12, tr2_13, tr2_14, tr2_15, tr2_16, tr2_17, tr2_18, tr2_19, tr2_20, tr2_21]

private theorem tr5_0 : directStep 154586280 25 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem tr5_1 : directStep 154586280 25 (0, 0) (true, 36893488147419103022) = (183150945902747, 0) := by decide +kernel

private theorem tr5_2 : directStep 154586280 25 (183150945902747, 0) (false, 20614) = (87980644466618, 1) := by decide +kernel

private theorem tr5_3 : directStep 154586280 25 (87980644466618, 1) (true, 36893488147417846382) = (148522054752408, 0) := by decide +kernel

private theorem tr5_4 : directStep 154586280 25 (148522054752408, 0) (false, 53327945) = (1924200110276, 1) := by decide +kernel

private theorem tr5_5 : directStep 154586280 25 (1924200110276, 1) (true, 36893488145746822412) = (134652281141394, 0) := by decide +kernel

private theorem tr5_6 : directStep 154586280 25 (134652281141394, 0) (false, 40171771629) = (174214599620562, 0) := by decide +kernel

private theorem tr5_7 : directStep 154586280 25 (174214599620562, 0) (true, 36893487391307918732) = (55230783397166, 1) := by decide +kernel

private theorem tr5_8 : directStep 154586280 25 (55230783397166, 1) (false, 11310276995380) = (90161501132117, 0) := by decide +kernel

private theorem tr5_9 : directStep 154586280 25 (90161501132117, 0) (true, 36893352562236203702) = (190009232499021, 0) := by decide +kernel

private theorem tr5_10 : directStep 154586280 25 (190009232499021, 0) (false, 1307535010540394) = (168485839455491, 0) := by decide +kernel

private theorem tr5_11 : directStep 154586280 25 (168485839455491, 0) (true, 36883345847553591782) = (134428113229644, 1) := by decide +kernel

private theorem tr5_12 : directStep 154586280 25 (134428113229644, 1) (false, 63030812099294895) = (33676791140328, 0) := by decide +kernel

private theorem tr5_13 : directStep 154586280 25 (33676791140328, 0) (true, 36582154504257712592) = (167542250855963, 0) := by decide +kernel

private theorem tr5_14 : directStep 154586280 25 (167542250855963, 0) (false, 1206647803780373359) = (163494426934700, 0) := by decide +kernel

private theorem tr5_15 : directStep 154586280 25 (163494426934700, 0) (true, 33293508629471496032) = (134776376208657, 1) := by decide +kernel

private theorem tr5_16 : directStep 154586280 25 (134776376208657, 1) (false, 8037811822645051775) = (45216944869274, 1) := by decide +kernel

private theorem tr5_17 : directStep 154586280 25 (45216944869274, 1) (true, 24022556902268114432) = (45534349553625, 0) := by decide +kernel

private theorem tr5_18 : directStep 154586280 25 (45534349553625, 0) (false, 13803759753640703999) = (8525008012499, 1) := by decide +kernel

private theorem tr5_19 : directStep 154586280 25 (8525008012499, 1) (true, 28140540110657503232) = (176334908124375, 0) := by decide +kernel

private theorem tr5_20 : directStep 154586280 25 (176334908124375, 0) (false, 2432902008176640000) = (0, 0) := by decide +kernel

private theorem tr5_21 : directStep 154586280 25 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem cer5 : wt ((2 ^ 154586345).descFactorial 21 / 194896477400625) % 2 = 0 := by
  rw [← directEval_eq 154586345 25 (by decide)]
  rw [show 154586345 - 65 = 154586280 by decide]
  simp only [word21, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tr5_0, tr5_1, tr5_2, tr5_3, tr5_4, tr5_5, tr5_6, tr5_7, tr5_8, tr5_9, tr5_10, tr5_11, tr5_12, tr5_13, tr5_14, tr5_15, tr5_16, tr5_17, tr5_18, tr5_19, tr5_20, tr5_21]

private theorem tr9_0 : directStep 277058280 26 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem tr9_1 : directStep 277058280 26 (0, 0) (true, 36893488147419103022) = (6816037778372, 1) := by decide +kernel

private theorem tr9_2 : directStep 277058280 26 (6816037778372, 1) (false, 20614) = (106542213742868, 1) := by decide +kernel

private theorem tr9_3 : directStep 277058280 26 (106542213742868, 1) (true, 36893488147417846382) = (129960485476158, 1) := by decide +kernel

private theorem tr9_4 : directStep 277058280 26 (129960485476158, 1) (false, 53327945) = (76170477215276, 0) := by decide +kernel

private theorem tr9_5 : directStep 277058280 26 (76170477215276, 0) (true, 36893488145746822412) = (116090711865144, 1) := by decide +kernel

private theorem tr9_6 : directStep 277058280 26 (116090711865144, 1) (false, 40171771629) = (137091461068062, 0) := by decide +kernel

private theorem tr9_7 : directStep 277058280 26 (137091461068062, 0) (true, 36893487391307918732) = (194442552969041, 0) := by decide +kernel

private theorem tr9_8 : directStep 277058280 26 (194442552969041, 0) (false, 11310276995380) = (43757577941492, 0) := by decide +kernel

private theorem tr9_9 : directStep 277058280 26 (43757577941492, 0) (true, 36893352562236203702) = (125043740032146, 1) := by decide +kernel

private theorem tr9_10 : directStep 277058280 26 (125043740032146, 1) (false, 1307535010540394) = (66397208436116, 1) := by decide +kernel

private theorem tr9_11 : directStep 277058280 26 (66397208436116, 1) (true, 36883345847553591782) = (97304974677144, 0) := by decide +kernel

private theorem tr9_12 : directStep 277058280 26 (97304974677144, 0) (false, 63030812099294895) = (70799929692828, 0) := by decide +kernel

private theorem tr9_13 : directStep 277058280 26 (70799929692828, 0) (true, 36582154504257712592) = (9768912007838, 1) := by decide +kernel

private theorem tr9_14 : directStep 277058280 26 (9768912007838, 1) (false, 1206647803780373359) = (191336780849075, 1) := by decide +kernel

private theorem tr9_15 : directStep 277058280 26 (191336780849075, 1) (true, 33293508629471496032) = (23406960551157, 0) := by decide +kernel

private theorem tr9_16 : directStep 277058280 26 (23406960551157, 0) (false, 8037811822645051775) = (73059298783649, 1) := by decide +kernel

private theorem tr9_17 : directStep 277058280 26 (73059298783649, 1) (true, 24022556902268114432) = (101219057382375, 1) := by decide +kernel

private theorem tr9_18 : directStep 277058280 26 (101219057382375, 1) (false, 13803759753640703999) = (8525008012499, 1) := by decide +kernel

private theorem tr9_19 : directStep 277058280 26 (8525008012499, 1) (true, 28140540110657503232) = (176334908124375, 0) := by decide +kernel

private theorem tr9_20 : directStep 277058280 26 (176334908124375, 0) (false, 2432902008176640000) = (0, 0) := by decide +kernel

private theorem tr9_21 : directStep 277058280 26 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem cer9 : wt ((2 ^ 277058345).descFactorial 21 / 194896477400625) % 2 = 0 := by
  rw [← directEval_eq 277058345 26 (by decide)]
  rw [show 277058345 - 65 = 277058280 by decide]
  simp only [word21, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tr9_0, tr9_1, tr9_2, tr9_3, tr9_4, tr9_5, tr9_6, tr9_7, tr9_8, tr9_9, tr9_10, tr9_11, tr9_12, tr9_13, tr9_14, tr9_15, tr9_16, tr9_17, tr9_18, tr9_19, tr9_20, tr9_21]

private theorem tr14_0 : directStep 430148280 26 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem tr14_1 : directStep 430148280 26 (0, 0) (true, 36893488147419103022) = (127466238073997, 0) := by decide +kernel

private theorem tr14_2 : directStep 430148280 26 (127466238073997, 0) (false, 20614) = (32295936637868, 0) := by decide +kernel

private theorem tr14_3 : directStep 430148280 26 (32295936637868, 0) (true, 36893488147417846382) = (9310285180533, 1) := by decide +kernel

private theorem tr14_4 : directStep 430148280 26 (9310285180533, 1) (false, 53327945) = (168978323596526, 1) := by decide +kernel

private theorem tr14_5 : directStep 430148280 26 (168978323596526, 1) (true, 36893488145746822412) = (190336988970144, 0) := by decide +kernel

private theorem tr14_6 : directStep 430148280 26 (190336988970144, 0) (false, 40171771629) = (90687537877437, 1) := by decide +kernel

private theorem tr14_7 : directStep 430148280 26 (90687537877437, 1) (true, 36893487391307918732) = (27388429482791, 0) := by decide +kernel

private theorem tr14_8 : directStep 430148280 26 (27388429482791, 0) (false, 11310276995380) = (34476793303367, 1) := by decide +kernel

private theorem tr14_9 : directStep 430148280 26 (34476793303367, 1) (true, 36893352562236203702) = (190009232499021, 1) := by decide +kernel

private theorem tr14_10 : directStep 430148280 26 (190009232499021, 1) (false, 1307535010540394) = (84958777712366, 0) := by decide +kernel

private theorem tr14_11 : directStep 430148280 26 (84958777712366, 0) (true, 36883345847553591782) = (50901051486519, 1) := by decide +kernel

private theorem tr14_12 : directStep 430148280 26 (50901051486519, 1) (false, 63030812099294895) = (117203852883453, 1) := by decide +kernel

private theorem tr14_13 : directStep 430148280 26 (117203852883453, 1) (true, 36582154504257712592) = (56172835198463, 0) := by decide +kernel

private theorem tr14_14 : directStep 430148280 26 (56172835198463, 0) (false, 1206647803780373359) = (79967365191575, 1) := by decide +kernel

private theorem tr14_15 : directStep 430148280 26 (79967365191575, 1) (true, 33293508629471496032) = (79091668379907, 1) := by decide +kernel

private theorem tr14_16 : directStep 430148280 26 (79091668379907, 1) (false, 8037811822645051775) = (156586360526774, 1) := by decide +kernel

private theorem tr14_17 : directStep 430148280 26 (156586360526774, 1) (true, 24022556902268114432) = (73376703468000, 0) := by decide +kernel

private theorem tr14_18 : directStep 430148280 26 (73376703468000, 0) (false, 13803759753640703999) = (8525008012499, 1) := by decide +kernel

private theorem tr14_19 : directStep 430148280 26 (8525008012499, 1) (true, 28140540110657503232) = (176334908124375, 0) := by decide +kernel

private theorem tr14_20 : directStep 430148280 26 (176334908124375, 0) (false, 2432902008176640000) = (0, 0) := by decide +kernel

private theorem tr14_21 : directStep 430148280 26 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem cer14 : wt ((2 ^ 430148345).descFactorial 21 / 194896477400625) % 2 = 0 := by
  rw [← directEval_eq 430148345 26 (by decide)]
  rw [show 430148345 - 65 = 430148280 by decide]
  simp only [word21, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tr14_0, tr14_1, tr14_2, tr14_3, tr14_4, tr14_5, tr14_6, tr14_7, tr14_8, tr14_9, tr14_10, tr14_11, tr14_12, tr14_13, tr14_14, tr14_15, tr14_16, tr14_17, tr14_18, tr14_19, tr14_20, tr14_21]

private theorem tr15_0 : directStep 460766280 26 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem tr15_1 : directStep 460766280 26 (0, 0) (true, 36893488147419103022) = (34658391692747, 1) := by decide +kernel

private theorem tr15_2 : directStep 460766280 26 (34658391692747, 1) (false, 20614) = (134384567657243, 1) := by decide +kernel

private theorem tr15_3 : directStep 460766280 26 (134384567657243, 1) (true, 36893488147417846382) = (102118131561783, 1) := by decide +kernel

private theorem tr15_4 : directStep 460766280 26 (102118131561783, 1) (false, 53327945) = (187539892872776, 0) := by decide +kernel

private theorem tr15_5 : directStep 460766280 26 (187539892872776, 0) (true, 36893488145746822412) = (88248357950769, 0) := by decide +kernel

private theorem tr15_6 : directStep 460766280 26 (88248357950769, 0) (false, 40171771629) = (81406753239312, 1) := by decide +kernel

private theorem tr15_7 : directStep 460766280 26 (81406753239312, 1) (true, 36893487391307918732) = (110915491225916, 1) := by decide +kernel

private theorem tr15_8 : directStep 460766280 26 (110915491225916, 1) (false, 11310276995380) = (71599931855867, 1) := by decide +kernel

private theorem tr15_9 : directStep 460766280 26 (71599931855867, 1) (true, 36893352562236203702) = (125043740032146, 0) := by decide +kernel

private theorem tr15_10 : directStep 460766280 26 (125043740032146, 0) (false, 1307535010540394) = (10712500607366, 1) := by decide +kernel

private theorem tr15_11 : directStep 460766280 26 (10712500607366, 1) (true, 36883345847553591782) = (41620266848394, 0) := by decide +kernel

private theorem tr15_12 : directStep 460766280 26 (41620266848394, 0) (false, 63030812099294895) = (126484637521578, 0) := by decide +kernel

private theorem tr15_13 : directStep 460766280 26 (126484637521578, 0) (true, 36582154504257712592) = (65453619836588, 1) := by decide +kernel

private theorem tr15_14 : directStep 460766280 26 (65453619836588, 1) (false, 1206647803780373359) = (135652073020325, 0) := by decide +kernel

private theorem tr15_15 : directStep 460766280 26 (135652073020325, 0) (true, 33293508629471496032) = (51249314465532, 0) := by decide +kernel

private theorem tr15_16 : directStep 460766280 26 (51249314465532, 0) (false, 8037811822645051775) = (17374590954899, 1) := by decide +kernel

private theorem tr15_17 : directStep 460766280 26 (17374590954899, 1) (true, 24022556902268114432) = (184746119125500, 0) := by decide +kernel

private theorem tr15_18 : directStep 460766280 26 (184746119125500, 0) (false, 13803759753640703999) = (8525008012499, 1) := by decide +kernel

private theorem tr15_19 : directStep 460766280 26 (8525008012499, 1) (true, 28140540110657503232) = (176334908124375, 0) := by decide +kernel

private theorem tr15_20 : directStep 460766280 26 (176334908124375, 0) (false, 2432902008176640000) = (0, 0) := by decide +kernel

private theorem tr15_21 : directStep 460766280 26 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem cer15 : wt ((2 ^ 460766345).descFactorial 21 / 194896477400625) % 2 = 0 := by
  rw [← directEval_eq 460766345 26 (by decide)]
  rw [show 460766345 - 65 = 460766280 by decide]
  simp only [word21, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tr15_0, tr15_1, tr15_2, tr15_3, tr15_4, tr15_5, tr15_6, tr15_7, tr15_8, tr15_9, tr15_10, tr15_11, tr15_12, tr15_13, tr15_14, tr15_15, tr15_16, tr15_17, tr15_18, tr15_19, tr15_20, tr15_21]

private theorem tr18_0 : directStep 552620280 27 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem tr18_1 : directStep 552620280 27 (0, 0) (true, 36893488147419103022) = (146027807350247, 0) := by decide +kernel

private theorem tr18_2 : directStep 552620280 27 (146027807350247, 0) (false, 20614) = (50857505914118, 1) := by decide +kernel

private theorem tr18_3 : directStep 552620280 27 (50857505914118, 1) (true, 36893488147417846382) = (185645193304908, 0) := by decide +kernel

private theorem tr18_4 : directStep 552620280 27 (185645193304908, 0) (false, 53327945) = (48328123300901, 1) := by decide +kernel

private theorem tr18_5 : directStep 552620280 27 (48328123300901, 1) (true, 36893488145746822412) = (171775419693894, 0) := by decide +kernel

private theorem tr18_6 : directStep 552620280 27 (171775419693894, 0) (false, 40171771629) = (53564399324937, 1) := by decide +kernel

private theorem tr18_7 : directStep 552620280 27 (53564399324937, 1) (true, 36893487391307918732) = (166600199054666, 1) := by decide +kernel

private theorem tr18_8 : directStep 552620280 27 (166600199054666, 1) (false, 11310276995380) = (182969347513367, 1) := by decide +kernel

private theorem tr18_9 : directStep 552620280 27 (182969347513367, 1) (true, 36893352562236203702) = (125043740032146, 1) := by decide +kernel

private theorem tr18_10 : directStep 552620280 27 (125043740032146, 1) (false, 1307535010540394) = (177766624093616, 1) := by decide +kernel

private theorem tr18_11 : directStep 552620280 27 (177766624093616, 1) (true, 36883345847553591782) = (13777912934019, 0) := by decide +kernel

private theorem tr18_12 : directStep 552620280 27 (13777912934019, 0) (false, 63030812099294895) = (154326991435953, 0) := by decide +kernel

private theorem tr18_13 : directStep 552620280 27 (154326991435953, 0) (true, 36582154504257712592) = (93295973750963, 1) := by decide +kernel

private theorem tr18_14 : directStep 552620280 27 (93295973750963, 1) (false, 1206647803780373359) = (107809719105950, 1) := by decide +kernel

private theorem tr18_15 : directStep 552620280 27 (107809719105950, 1) (true, 33293508629471496032) = (162618730123032, 0) := by decide +kernel

private theorem tr18_16 : directStep 552620280 27 (162618730123032, 0) (false, 8037811822645051775) = (184428714441149, 1) := by decide +kernel

private theorem tr18_17 : directStep 552620280 27 (184428714441149, 1) (true, 24022556902268114432) = (129061411296750, 0) := by decide +kernel

private theorem tr18_18 : directStep 552620280 27 (129061411296750, 0) (false, 13803759753640703999) = (8525008012499, 1) := by decide +kernel

private theorem tr18_19 : directStep 552620280 27 (8525008012499, 1) (true, 28140540110657503232) = (176334908124375, 0) := by decide +kernel

private theorem tr18_20 : directStep 552620280 27 (176334908124375, 0) (false, 2432902008176640000) = (0, 0) := by decide +kernel

private theorem tr18_21 : directStep 552620280 27 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem cer18 : wt ((2 ^ 552620345).descFactorial 21 / 194896477400625) % 2 = 0 := by
  rw [← directEval_eq 552620345 27 (by decide)]
  rw [show 552620345 - 65 = 552620280 by decide]
  simp only [word21, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tr18_0, tr18_1, tr18_2, tr18_3, tr18_4, tr18_5, tr18_6, tr18_7, tr18_8, tr18_9, tr18_10, tr18_11, tr18_12, tr18_13, tr18_14, tr18_15, tr18_16, tr18_17, tr18_18, tr18_19, tr18_20, tr18_21]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem cert21 (r : ℕ)
    (hr : r ∈ ([1496345, 32114345, 62732345, 154586345, 277058345, 430148345, 460766345, 552620345] : List ℕ)) :
    (Nat.digits 2 ((2 ^ r).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cer0
  · exact cer1
  · exact cer2
  · exact cer5
  · exact cer9
  · exact cer14
  · exact cer15
  · exact cer18



end PascalColumn21

namespace PascalCertI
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
private def R22_6 : RowInfo := ⟨2143861251406875,185204345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,570479153844202,1,982481208596842,[]⟩,⟨3536379000,873450873882863,0,2027642456411518,[]⟩,⟨130977000,295609327880568,0,1986174643605425,[]⟩,⟨1178793000,39732515991917,0,1349375430844662,[]⟩,⟨196465500,1543482714817404,0,1679760151239311,[]⟩,⟨196465500,911159098846326,1,1632924198430911,[]⟩,⟨1768189500,3484912285850686,0,420186158731876,[]⟩,⟨1768189500,2222598879502013,1,1565234119755274,[]⟩,⟨589396500,4259163528540337,0,499964183036525,[]⟩,⟨589396500,3512087048978350,1,695721247445874,[]⟩,⟨196465500,2528920315282374,0,1605842540663867,[]⟩,⟨196465500,4184758265943109,0,1757637014942016,[]⟩,⟨353637900,3616736300709359,0,566442929658364,[]⟩,⟨1768189500,1587235784402705,0,1998116908899022,[]⟩,⟨589396500,3091925983362373,1,1086207305982953,[]⟩,⟨196465500,2726847555458704,0,2032464262007673,[]⟩,⟨130977000,1143246529521450,0,149504966975078,[]⟩,⟨1746360,3561708701990249,1,432205208191800,[]⟩,⟨83160,3892549027736251,0,508397811673499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_6_0 : Correct (atWord R22_6 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_6_1 : Correct (atWord R22_6 1) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_6_2 : Correct (atWord R22_6 2) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_6_3 : Correct (atWord R22_6 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_6_4 : Correct (atWord R22_6 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_6_5 : Correct (atWord R22_6 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_6_6 : Correct (atWord R22_6 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_6_7 : Correct (atWord R22_6 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_6_8 : Correct (atWord R22_6 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_6_9 : Correct (atWord R22_6 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_6_10 : Correct (atWord R22_6 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_6_11 : Correct (atWord R22_6 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_6_12 : Correct (atWord R22_6 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_6_13 : Correct (atWord R22_6 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_6_14 : Correct (atWord R22_6 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_6_15 : Correct (atWord R22_6 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_6_16 : Correct (atWord R22_6 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_6_17 : Correct (atWord R22_6 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_6_18 : Correct (atWord R22_6 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_6_19 : Correct (atWord R22_6 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_6_20 : Correct (atWord R22_6 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_6_21 : Correct (atWord R22_6 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_6_22 : Correct (atWord R22_6 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_6 : wt ((2^185204345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 185204345 (R22_6.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_6_0 (.step W22_6_1 (.step W22_6_2 (.step W22_6_3 (.step W22_6_4 (.step W22_6_5 (.step W22_6_6 (.step W22_6_7 (.step W22_6_8 (.step W22_6_9 (.step W22_6_10 (.step W22_6_11 (.step W22_6_12 (.step W22_6_13 (.step W22_6_14 (.step W22_6_15 (.step W22_6_16 (.step W22_6_17 (.step W22_6_18 (.step W22_6_19 (.step W22_6_20 (.step W22_6_21 (.step W22_6_22 (.nil _))))))))))))))))))))))))
private def R22_17 : RowInfo := ⟨2143861251406875,522002345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2816429036270453,4,2105456149809967,[1060286469556875,306139762025625]⟩,⟨3536379000,3119400756309113,6,1006756146217768,[714327127716476,591758577051476]⟩,⟨130977000,2337381948268069,1,863199702392300,[]⟩,⟨1178793000,448087040069417,7,1553552692883412,[1801138407162159,1973772974714034]⟩,⟨196465500,3585255335204904,1,556785210026186,[]⟩,⟨196465500,706981836807576,1,1530835567411536,[]⟩,⟨1768189500,1034785141385686,5,1338983837906251,[638718875635038,831887943574413]⟩,⟨1768189500,3039307927657012,2,1973588643832774,[370952513172218,452650468776593]⟩,⟨589396500,2829922694269086,3,1929205017307775,[1957836415767881,1928084325989756]⟩,⟨589396500,1878668952668351,7,2022873450697749,[125685767846418,1214991403121418]⟩,⟨196465500,2324743053243624,1,1503753909644492,[]⟩,⟨196465500,101213025168109,1,1859725645961391,[]⟩,⟨353637900,3820913562748108,1,668531560677739,[]⟩,⟨1768189500,2812299356635205,4,466787443608397,[397135279690304,1376976786090929]⟩,⟨589396500,2479394197246123,4,779941412924828,[1896053629743227,1374275263478852]⟩,⟨196465500,3951911127691205,0,501134796717048,[]⟩,⟨130977000,3593373673986450,0,1374568539207578,[]⟩,⟨1746360,3561708701990249,1,432205208191800,[]⟩,⟨83160,3892549027736251,0,508397811673499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_17_0 : Correct (atWord R22_17 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_17_1 : Correct (atWord R22_17 1) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_17_2 : Correct (atWord R22_17 2) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_17_3 : Correct (atWord R22_17 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_17_4 : Correct (atWord R22_17 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_17_5 : Correct (atWord R22_17 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_17_6 : Correct (atWord R22_17 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_17_7 : Correct (atWord R22_17 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_17_8 : Correct (atWord R22_17 8) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_17_9 : Correct (atWord R22_17 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_17_10 : Correct (atWord R22_17 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_17_11 : Correct (atWord R22_17 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_17_12 : Correct (atWord R22_17 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_17_13 : Correct (atWord R22_17 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_17_14 : Correct (atWord R22_17 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_17_15 : Correct (atWord R22_17 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_17_16 : Correct (atWord R22_17 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_17_17 : Correct (atWord R22_17 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_17_18 : Correct (atWord R22_17 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_17_19 : Correct (atWord R22_17 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_17_20 : Correct (atWord R22_17 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_17_21 : Correct (atWord R22_17 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_17_22 : Correct (atWord R22_17 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_17 : wt ((2^522002345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 522002345 (R22_17.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_17_0 (.step W22_17_1 (.step W22_17_2 (.step W22_17_3 (.step W22_17_4 (.step W22_17_5 (.step W22_17_6 (.step W22_17_7 (.step W22_17_8 (.step W22_17_9 (.step W22_17_10 (.step W22_17_11 (.step W22_17_12 (.step W22_17_13 (.step W22_17_14 (.step W22_17_15 (.step W22_17_16 (.step W22_17_17 (.step W22_17_18 (.step W22_17_19 (.step W22_17_20 (.step W22_17_21 (.step W22_17_22 (.nil _))))))))))))))))))))))))
private def R22_24 : RowInfo := ⟨2143861251406875,736328345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1127326232131703,4,1260904747740592,[1060286469556875,306139762025625]⟩,⟨3536379000,2209883861772862,4,551997698949643,[2013636977053976,1891068426388976]⟩,⟨130977000,128555204394319,1,1902647581862300,[]⟩,⟨1178793000,1487534919539417,3,2073276632618412,[696725035225284,869359602777159]⟩,⟨196465500,3715186320138654,1,621750702493061,[]⟩,⟨196465500,3695394490283826,0,881180642742786,[]⟩,⟨1768189500,644992186584436,1,1144087360505626,[2132925202373163,182233018905663]⟩,⟨1768189500,830481183783262,6,869175271895899,[176056035771593,257753991375968]⟩,⟨589396500,1920405799732836,2,1474446570039650,[1298403199590275]⟩,⟨589396500,1618806982800851,2,1892942465763999,[2065202820369624]⟩,⟨196465500,1415226158707374,0,1048995462376367,[]⟩,⟨196465500,2180108784108109,1,755312274024516,[]⟩,⟨353637900,2001879773675608,1,1902875917548364,[]⟩,⟨1768189500,83748673026455,6,1246373353210897,[1631479636560929,467459891554679]⟩,⟨589396500,4038566016451123,1,1559527322527328,[128900526185453]⟩,⟨196465500,3562118172889954,0,306238319316423,[]⟩,⟨130977000,2813787764383950,1,984775584406328,[]⟩,⟨1746360,1222950973182748,1,1406687595194925,[]⟩,⟨83160,774205389326251,1,1093087243875374,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_24_0 : Correct (atWord R22_24 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_24_1 : Correct (atWord R22_24 1) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_24_2 : Correct (atWord R22_24 2) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_24_3 : Correct (atWord R22_24 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_24_4 : Correct (atWord R22_24 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_24_5 : Correct (atWord R22_24 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_24_6 : Correct (atWord R22_24 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_24_7 : Correct (atWord R22_24 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_24_8 : Correct (atWord R22_24 8) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_24_9 : Correct (atWord R22_24 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_24_10 : Correct (atWord R22_24 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_24_11 : Correct (atWord R22_24 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_24_12 : Correct (atWord R22_24 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_24_13 : Correct (atWord R22_24 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_24_14 : Correct (atWord R22_24 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_24_15 : Correct (atWord R22_24 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_24_16 : Correct (atWord R22_24 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_24_17 : Correct (atWord R22_24 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_24_18 : Correct (atWord R22_24 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_24_19 : Correct (atWord R22_24 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_24_20 : Correct (atWord R22_24 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_24_21 : Correct (atWord R22_24 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_24_22 : Correct (atWord R22_24 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_24 : wt ((2^736328345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 736328345 (R22_24.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_24_0 (.step W22_24_1 (.step W22_24_2 (.step W22_24_3 (.step W22_24_4 (.step W22_24_5 (.step W22_24_6 (.step W22_24_7 (.step W22_24_8 (.step W22_24_9 (.step W22_24_10 (.step W22_24_11 (.step W22_24_12 (.step W22_24_13 (.step W22_24_14 (.step W22_24_15 (.step W22_24_16 (.step W22_24_17 (.step W22_24_18 (.step W22_24_19 (.step W22_24_20 (.step W22_24_21 (.step W22_24_22 (.nil _))))))))))))))))))))))))
private def R22_28 : RowInfo := ⟨2143861251406875,858800345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,774656415882952,4,1084569839616217,[1060286469556875,306139762025625,574816136895000]⟩,⟨3536379000,1077628135921612,5,2129731087430893,[1531036175871476,795935839090226,1098176849569601]⟩,⟨130977000,91432065841819,1,1884086012586050,[]⟩,⟨1178793000,856441564146916,12,1757729954922162,[984429359007159,1769595712675284,698630532032784]⟩,⟨196465500,1339305452778654,1,1577671520219936,[]⟩,⟨196465500,502804574768827,1,1428746936392161,[]⟩,⟨1768189500,2872380499734436,7,113920265673751,[1149162030731913,423533419496913,1448425555450038]⟩,⟨1768189500,3856016975812013,5,238081916503399,[64686620114093,1983979934067218,1348467561689093]⟩,⟨589396500,1400681859997836,3,1214584600172150,[1038541229722775]⟩,⟨589396500,245250856358351,3,1206164402542749,[1990956543264624]⟩,⟨196465500,2120565791204874,1,1401665278625117,[]⟩,⟨196465500,305390287206858,1,1961814276980766,[]⟩,⟨353637900,4025090824786858,1,770620191697114,[]⟩,⟨1768189500,4037362928867705,12,1079319229724647,[2030553376000304,1785331310168429,935209778018429]⟩,⟨589396500,1866862411129872,1,473675519866703,[880644081873578]⟩,⟨196465500,889252197109954,1,1113666582833298,[]⟩,⟨130977000,1755778315637701,0,455770860033203,[]⟩,⟨1746360,3561708701990249,0,432205208191800,[]⟩,⟨83160,3892549027736251,0,508397811673499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_28_0 : Correct (atWord R22_28 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_28_1 : Correct (atWord R22_28 1) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_28_2 : Correct (atWord R22_28 2) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_28_3 : Correct (atWord R22_28 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_28_4 : Correct (atWord R22_28 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_28_5 : Correct (atWord R22_28 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_28_6 : Correct (atWord R22_28 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_28_7 : Correct (atWord R22_28 7) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_28_8 : Correct (atWord R22_28 8) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_28_9 : Correct (atWord R22_28 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_28_10 : Correct (atWord R22_28 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_28_11 : Correct (atWord R22_28 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_28_12 : Correct (atWord R22_28 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_28_13 : Correct (atWord R22_28 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_28_14 : Correct (atWord R22_28 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_28_15 : Correct (atWord R22_28 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_28_16 : Correct (atWord R22_28 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_28_17 : Correct (atWord R22_28 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_28_18 : Correct (atWord R22_28 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_28_19 : Correct (atWord R22_28 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_28_20 : Correct (atWord R22_28 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_28_21 : Correct (atWord R22_28 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_28_22 : Correct (atWord R22_28 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_28 : wt ((2^858800345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 858800345 (R22_28.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_28_0 (.step W22_28_1 (.step W22_28_2 (.step W22_28_3 (.step W22_28_4 (.step W22_28_5 (.step W22_28_6 (.step W22_28_7 (.step W22_28_8 (.step W22_28_9 (.step W22_28_10 (.step W22_28_11 (.step W22_28_12 (.step W22_28_13 (.step W22_28_14 (.step W22_28_15 (.step W22_28_16 (.step W22_28_17 (.step W22_28_18 (.step W22_28_19 (.step W22_28_20 (.step W22_28_21 (.step W22_28_22 (.nil _))))))))))))))))))))))))
private def R22_37 : RowInfo := ⟨2143861251406875,1134362345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1053079955026703,28,1223781609188092,[1060286469556875,306139762025625,574816136895000,722764633655625]⟩,⟨3536379000,1745844629866612,10,319978082996518,[445184373210851,1547679394778351,1237388619141476,449053688035226]⟩,⟨130977000,2151766255505568,1,770391856011050,[]⟩,⟨1178793000,1580342765920667,16,2119680555809037,[1095798774664659,43369769984034,1728797626864659,1098418265288409]⟩,⟨196465500,281296004032405,0,1048666795846811,[]⟩,⟨196465500,1894922270487577,1,2124805784251536,[]⟩,⟨1768189500,3596281701508186,27,475870866560626,[7625520242538,2038389946530663,623151902538,1552654808545038]⟩,⟨1768189500,1016096876545762,10,961983118277149,[1957966686291593,508335176605343,1710418162575968,1404882960096593]⟩,⟨589396500,231302995594087,0,629895167970275,[]⟩,⟨589396500,3586333326083350,0,732844385998374,[]⟩,⟨196465500,1563718712917374,1,1123241739481367,[]⟩,⟨196465500,3590788049103108,1,1460651906522016,[]⟩,⟨353637900,1073801309863109,0,1438836685642114,[74692405709614]⟩,⟨1768189500,1141758121772705,25,1775378077584022,[248642725480304,1534750124939054,1603426271963429,2091890386735304]⟩,⟨589396500,196321176267372,0,1782266153842328,[]⟩,⟨196465500,3450748757232454,0,250553611487673,[]⟩,⟨130977000,2591048933068951,1,873406168748828,[]⟩,⟨1746360,2392329837586499,1,1991377027396800,[]⟩,⟨83160,2333377208531251,1,1872673153477874,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_37_0 : Correct (atWord R22_37 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_37_1 : Correct (atWord R22_37 1) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_37_2 : Correct (atWord R22_37 2) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_37_3 : Correct (atWord R22_37 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_37_4 : Correct (atWord R22_37 4) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_37_5 : Correct (atWord R22_37 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_37_6 : Correct (atWord R22_37 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_37_7 : Correct (atWord R22_37 7) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_37_8 : Correct (atWord R22_37 8) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_37_9 : Correct (atWord R22_37 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_37_10 : Correct (atWord R22_37 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_37_11 : Correct (atWord R22_37 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_37_12 : Correct (atWord R22_37 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_37_13 : Correct (atWord R22_37 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W22_37_14 : Correct (atWord R22_37 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_37_15 : Correct (atWord R22_37 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_37_16 : Correct (atWord R22_37 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_37_17 : Correct (atWord R22_37 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_37_18 : Correct (atWord R22_37 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_37_19 : Correct (atWord R22_37 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_37_20 : Correct (atWord R22_37 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_37_21 : Correct (atWord R22_37 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_37_22 : Correct (atWord R22_37 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_37 : wt ((2^1134362345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 1134362345 (R22_37.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_37_0 (.step W22_37_1 (.step W22_37_2 (.step W22_37_3 (.step W22_37_4 (.step W22_37_5 (.step W22_37_6 (.step W22_37_7 (.step W22_37_8 (.step W22_37_9 (.step W22_37_10 (.step W22_37_11 (.step W22_37_12 (.step W22_37_13 (.step W22_37_14 (.step W22_37_15 (.step W22_37_16 (.step W22_37_17 (.step W22_37_18 (.step W22_37_19 (.step W22_37_20 (.step W22_37_21 (.step W22_37_22 (.nil _))))))))))))))))))))))))
private def R22_52 : RowInfo := ⟨2143861251406875,1593632345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2946360021204202,28,26560390869967,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625]⟩,⟨3536379000,2859538786441612,39,876825161284018,[779292620183351,656724069518351,40167400823351,783161935007726,1714583715486476,1401225763862726]⟩,⟨130977000,4156415737340568,0,1772716596928550,[]⟩,⟨1178793000,1357603934605667,10,2008311140151537,[963039959715912,1345103966325912,192526300532787]⟩,⟨196465500,4234910259873655,0,881612672360561,[]⟩,⟨196465500,2785877595747576,0,426422195474661,[]⟩,⟨1768189500,3373542870193186,29,364501450903126,[1678166755105038,1871335823044413,446100814532538,1079334792000663,664735515006288,1191718537382538]⟩,⟨1768189500,570619213915762,25,739244286962149,[1540331377575968,1622029333180343,1599048746918468,987247651380968,1647375197474093,1808703143119718]⟩,⟨589396500,2570060724401587,0,1799274032374025,[723492058897256]⟩,⟨589396500,579359103330851,0,1373218526028999,[2139616034319543]⟩,⟨196465500,2064881083376125,0,1373822924710742,[]⟩,⟨196465500,1920246814240608,1,625381289090766,[]⟩,⟨353637900,3301189623013108,0,408669590810239,[]⟩,⟨1768189500,2032713447032704,6,76994488807147,[137273309822804,1117114816223429,573259177131554,1980520971077804,514417558560929,708914255440304]⟩,⟨589396500,1699808287643622,2,390148458123578,[1506260674941977]⟩,⟨196465500,2002946353684955,1,1670513661120798,[]⟩,⟨130977000,3983166628787700,0,1569465016608203,[]⟩,⟨1746360,443365063580248,0,1016894640393675,[]⟩,⟨83160,1163998344127501,0,1287983721275999,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_52_0 : Correct (atWord R22_52 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_52_1 : Correct (atWord R22_52 1) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_52_2 : Correct (atWord R22_52 2) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_52_3 : Correct (atWord R22_52 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_52_4 : Correct (atWord R22_52 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_52_5 : Correct (atWord R22_52 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_52_6 : Correct (atWord R22_52 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_52_7 : Correct (atWord R22_52 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_52_8 : Correct (atWord R22_52 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_52_9 : Correct (atWord R22_52 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_52_10 : Correct (atWord R22_52 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_52_11 : Correct (atWord R22_52 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_52_12 : Correct (atWord R22_52 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_52_13 : Correct (atWord R22_52 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_52_14 : Correct (atWord R22_52 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_52_15 : Correct (atWord R22_52 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_52_16 : Correct (atWord R22_52 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_52_17 : Correct (atWord R22_52 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_52_18 : Correct (atWord R22_52 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_52_19 : Correct (atWord R22_52 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_52_20 : Correct (atWord R22_52 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_52_21 : Correct (atWord R22_52 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_52_22 : Correct (atWord R22_52 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_52 : wt ((2^1593632345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 1593632345 (R22_52.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_52_0 (.step W22_52_1 (.step W22_52_2 (.step W22_52_3 (.step W22_52_4 (.step W22_52_5 (.step W22_52_6 (.step W22_52_7 (.step W22_52_8 (.step W22_52_9 (.step W22_52_10 (.step W22_52_11 (.step W22_52_12 (.step W22_52_13 (.step W22_52_14 (.step W22_52_15 (.step W22_52_16 (.step W22_52_17 (.step W22_52_18 (.step W22_52_19 (.step W22_52_20 (.step W22_52_21 (.step W22_52_22 (.nil _))))))))))))))))))))))))
private def R22_55 : RowInfo := ⟨2143861251406875,1685486345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1609927033314202,28,1502205148331842,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625]⟩,⟨3536379000,3082277617756613,27,988194576941518,[417342019296476,907305254747726,1515812158285226,421211334120851,1965164900715851,733009269917726]⟩,⟨130977000,1984712132019319,1,686864794267925,[]⟩,⟨1178793000,3028145169468167,6,699720506175912,[879512897972787,1567842797640912]⟩,⟨196465500,2452999609353655,0,2134518598507436,[]⟩,⟨196465500,391435159111327,1,1373062228563411,[]⟩,⟨1768189500,756361602241937,89,1199772068334376,[2012275002077538,980380497784413,1392740847621288,1413443038973163,1917641441153163,2138358570471288]⟩,⟨1768189500,3911701683640763,41,265924270417774,[1456804315832843,1844768164495343,290458112942843,903720589637843,1870114028789093,500112509144093]⟩,⟨589396500,2180267769600337,4,1604377554973400,[556437935411006,1139217631749131]⟩,⟨589396500,1693053259905850,3,1930065604316499,[1944719556918918,890163940787043]⟩,⟨196465500,450024556342374,1,566394661193867,[]⟩,⟨196465500,1586138567268109,1,458327165604516,[]⟩,⟨353637900,3746667285643108,3,631408422125239,[520752473875929]⟩,⟨1768189500,3925993513210205,42,1023634521895897,[972543927254054,1033587754480304,795998008446554,671930337102179,430890496817804,931653086755304]⟩,⟨589396500,1142961209356122,5,111724918979828,[1840368921914477,93526983417602]⟩,⟨196465500,4286019374663705,1,668188920203298,[]⟩,⟨130977000,4261590167931450,1,1708676786180078,[]⟩,⟨1746360,53572108778999,0,821998162993050,[]⟩,⟨83160,3502756072935000,0,313501334272874,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_55_0 : Correct (atWord R22_55 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_55_1 : Correct (atWord R22_55 1) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_55_2 : Correct (atWord R22_55 2) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_55_3 : Correct (atWord R22_55 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_55_4 : Correct (atWord R22_55 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_55_5 : Correct (atWord R22_55 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_55_6 : Correct (atWord R22_55 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_55_7 : Correct (atWord R22_55 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_55_8 : Correct (atWord R22_55 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_55_9 : Correct (atWord R22_55 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_55_10 : Correct (atWord R22_55 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_55_11 : Correct (atWord R22_55 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_55_12 : Correct (atWord R22_55 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_55_13 : Correct (atWord R22_55 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))








private theorem W22_55_14 : Correct (atWord R22_55 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_55_15 : Correct (atWord R22_55 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_55_16 : Correct (atWord R22_55 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_55_17 : Correct (atWord R22_55 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_55_18 : Correct (atWord R22_55 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_55_19 : Correct (atWord R22_55 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_55_20 : Correct (atWord R22_55 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_55_21 : Correct (atWord R22_55 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_55_22 : Correct (atWord R22_55 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_55 : wt ((2^1685486345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 1685486345 (R22_55.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_55_0 (.step W22_55_1 (.step W22_55_2 (.step W22_55_3 (.step W22_55_4 (.step W22_55_5 (.step W22_55_6 (.step W22_55_7 (.step W22_55_8 (.step W22_55_9 (.step W22_55_10 (.step W22_55_11 (.step W22_55_12 (.step W22_55_13 (.step W22_55_14 (.step W22_55_15 (.step W22_55_16 (.step W22_55_17 (.step W22_55_18 (.step W22_55_19 (.step W22_55_20 (.step W22_55_21 (.step W22_55_22 (.nil _))))))))))))))))))))))))
private def R22_66 : RowInfo := ⟨2143861251406875,2022284345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3855876915740453,220,481318838138092,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250]⟩,⟨3536379000,1040504997369112,479,2111169518154643,[1234051067451476,1111482516786476,494925848091476,1237920382275851,25480911347726,1855984211130851,808825113173351,558237501338351]⟩,⟨130977000,4026484752406818,1,1707751104461675,[]⟩,⟨1178793000,3436499693545666,2,903897768214662,[2002487839185912]⟩,⟨196465500,207049726927404,0,1011543657294311,[]⟩,⟨196465500,187257897072576,1,1270973597544036,[]⟩,⟨1768189500,2593956960590686,91,2118569747508751,[376673009285626,904428370530001,695712617439376,402931761180001,1570874032912501,787734023165626]⟩,⟨1768189500,440688228982012,3,674278794495274,[1017395097709024,1599942934149649,1863733624183399,1290095979287149,293616762999649,897121674129649]⟩,⟨589396500,751026935329087,3,889757137837775,[713713767388400]⟩,⟨589396500,59635163595850,0,1113356556161499,[1285616910767124]⟩,⟨196465500,245847294303625,1,464306030174492,[]⟩,⟨196465500,1790315829306859,0,560415796623891,[]⟩,⟨353637900,3950844547681859,0,733497053144614,[]⟩,⟨1768189500,863334582628955,31,1636166308012147,[1484227688934022,486754887299647,139834887678397,466505232558397,1395086281895272,775358193595897]⟩,⟨589396500,530429423239872,3,1949320277328578,[518693480986703]⟩,⟨196465500,1223360444082455,1,1280720706319548,[]⟩,⟨130977000,2423994809582700,1,789879107005703,[]⟩,⟨1746360,53572108778999,0,821998162993050,[]⟩,⟨83160,3502756072935000,0,313501334272874,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_66_0 : Correct (atWord R22_66 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W22_66_1 : Correct (atWord R22_66 1) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))










private theorem W22_66_2 : Correct (atWord R22_66 2) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_66_3 : Correct (atWord R22_66 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_66_4 : Correct (atWord R22_66 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_66_5 : Correct (atWord R22_66 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_66_6 : Correct (atWord R22_66 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_66_7 : Correct (atWord R22_66 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_66_8 : Correct (atWord R22_66 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_66_9 : Correct (atWord R22_66 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_66_10 : Correct (atWord R22_66 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_66_11 : Correct (atWord R22_66 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_66_12 : Correct (atWord R22_66 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_66_13 : Correct (atWord R22_66 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_66_14 : Correct (atWord R22_66 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_66_15 : Correct (atWord R22_66 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_66_16 : Correct (atWord R22_66 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_66_17 : Correct (atWord R22_66 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_66_18 : Correct (atWord R22_66 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_66_19 : Correct (atWord R22_66 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_66_20 : Correct (atWord R22_66 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_66_21 : Correct (atWord R22_66 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_66_22 : Correct (atWord R22_66 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_66 : wt ((2^2022284345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 2022284345 (R22_66.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_66_0 (.step W22_66_1 (.step W22_66_2 (.step W22_66_3 (.step W22_66_4 (.step W22_66_5 (.step W22_66_6 (.step W22_66_7 (.step W22_66_8 (.step W22_66_9 (.step W22_66_10 (.step W22_66_11 (.step W22_66_12 (.step W22_66_13 (.step W22_66_14 (.step W22_66_15 (.step W22_66_16 (.step W22_66_17 (.step W22_66_18 (.step W22_66_19 (.step W22_66_20 (.step W22_66_21 (.step W22_66_22 (.nil _))))))))))))))))))))))))
private def R22_67 : RowInfo := ⟨2143861251406875,2052902345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,551917584567953,220,973200423958717,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250]⟩,⟨3536379000,3973232943016612,491,1433672239571518,[1113400867155851,1909629995665226,986807433912101,1117270181980226,823628390226476,204004545544601,688174912877726,1356384980217101]⟩,⟨130977000,1873342716361818,1,631180086439175,[]⟩,⟨1178793000,1134865103290666,0,1896941724494037,[545404651000287]⟩,⟨196465500,3900802012901154,1,714558548874311,[]⟩,⟨196465500,3676832921007576,1,871899858104661,[]⟩,⟨1768189500,3150804038878186,52,253132035245626,[348830655371251,264054230499376,974136156583126,375089407265626,930499892881876]⟩,⟨1768189500,125141551285762,28,516505455647149,[247089972744649,1748435488359649,1705960285335274,519790854322774,442109317209649]⟩,⟨589396500,621095950395336,3,824791645370900,[648748274921525]⟩,⟨589396500,1860107383392100,0,2013592666059624,[1267055341490874]⟩,⟨196465500,2566043453834875,0,1624404109940117,[]⟩,⟨196465500,249705579378109,1,1933971923066391,[]⟩,⟨353637900,1240855433349358,1,1522363747385239,[]⟩,⟨1768189500,2923668772292705,21,522472151437147,[1595597104591522,904390196015272,1170001982510272,577874648215897,1812721590610897]⟩,⟨589396500,3203295399019873,2,1141892013811703,[1242594682760453]⟩,⟨196465500,555143950137455,0,946612459347048,[]⟩,⟨130977000,1087561821692700,0,121662613060703,[]⟩,⟨1746360,2782122792387749,0,42412253390550,[]⟩,⟨83160,4282341982537501,0,703294289074124,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_67_0 : Correct (atWord R22_67 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W22_67_1 : Correct (atWord R22_67 1) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))










private theorem W22_67_2 : Correct (atWord R22_67 2) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_67_3 : Correct (atWord R22_67 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_67_4 : Correct (atWord R22_67 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_67_5 : Correct (atWord R22_67 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_67_6 : Correct (atWord R22_67 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_67_7 : Correct (atWord R22_67 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_67_8 : Correct (atWord R22_67 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_67_9 : Correct (atWord R22_67 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_67_10 : Correct (atWord R22_67 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_67_11 : Correct (atWord R22_67 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_67_12 : Correct (atWord R22_67 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_67_13 : Correct (atWord R22_67 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_67_14 : Correct (atWord R22_67 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_67_15 : Correct (atWord R22_67 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_67_16 : Correct (atWord R22_67 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_67_17 : Correct (atWord R22_67 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_67_18 : Correct (atWord R22_67 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_67_19 : Correct (atWord R22_67 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_67_20 : Correct (atWord R22_67 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_67_21 : Correct (atWord R22_67 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_67_22 : Correct (atWord R22_67 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_67 : wt ((2^2052902345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 2052902345 (R22_67.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_67_0 (.step W22_67_1 (.step W22_67_2 (.step W22_67_3 (.step W22_67_4 (.step W22_67_5 (.step W22_67_6 (.step W22_67_7 (.step W22_67_8 (.step W22_67_9 (.step W22_67_10 (.step W22_67_11 (.step W22_67_12 (.step W22_67_13 (.step W22_67_14 (.step W22_67_15 (.step W22_67_16 (.step W22_67_17 (.step W22_67_18 (.step W22_67_19 (.step W22_67_20 (.step W22_67_21 (.step W22_67_22 (.nil _))))))))))))))))))))))))
private def R22_71 : RowInfo := ⟨2143861251406875,2175374345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,199247768319202,476,796865515834342,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250]⟩,⟨3536379000,2840977217165362,74,867544376645893,[630800065973351,814497408366476,810472525787726,634669380797726,1872357054334601,27669637420226,205574111695226,261252392918351]⟩,⟨130977000,1836219577809319,0,612618517162925,[]⟩,⟨1178793000,503771747898166,1,1581395046797787,[]⟩,⟨196465500,1524921145541154,1,1670479366601186,[]⟩,⟨196465500,484243005492577,0,1419466151754036,[]⟩,⟨1768189500,1090469849214437,22,1366826191820626,[237461239713751,1990280173190626,2087830313158126,263719991608126,512864584166251]⟩,⟨1768189500,3150677343314513,29,2029273351661524,[1453591975700899,198544453792774,1074866929942774,1726292857279024,1036079534049649]⟩,⟨589396500,101372010660336,0,564929675503400,[]⟩,⟨589396500,486551256949601,0,1326814602838374,[]⟩,⟨196465500,3271383086332375,1,1977073926188867,[]⟩,⟨196465500,2662709585290609,1,996612674615766,[]⟩,⟨353637900,3264066484460608,1,390108021533989,[]⟩,⟨1768189500,2589560525320205,58,355418027950897,[2041074767221522,431070179470897,1002947859024022,1023352310845897,1339401574066522]⟩,⟨589396500,1031591793698623,0,56040211151078,[]⟩,⟨196465500,2170000477171204,1,1754040722863923,[]⟩,⟨130977000,29552372946450,1,1736519140094453,[]⟩,⟨1746360,833158018381499,1,1211791117794300,[]⟩,⟨83160,3112963118133751,0,118604856872249,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_71_0 : Correct (atWord R22_71 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W22_71_1 : Correct (atWord R22_71 1) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))










private theorem W22_71_2 : Correct (atWord R22_71 2) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_71_3 : Correct (atWord R22_71 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_4 : Correct (atWord R22_71 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_5 : Correct (atWord R22_71 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_6 : Correct (atWord R22_71 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_71_7 : Correct (atWord R22_71 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_71_8 : Correct (atWord R22_71 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_71_9 : Correct (atWord R22_71 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_10 : Correct (atWord R22_71 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_11 : Correct (atWord R22_71 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_12 : Correct (atWord R22_71 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_13 : Correct (atWord R22_71 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_71_14 : Correct (atWord R22_71 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_71_15 : Correct (atWord R22_71 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_16 : Correct (atWord R22_71 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_17 : Correct (atWord R22_71 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_18 : Correct (atWord R22_71 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_19 : Correct (atWord R22_71 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_20 : Correct (atWord R22_71 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_21 : Correct (atWord R22_71 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_22 : Correct (atWord R22_71 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_71 : wt ((2^2175374345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 2175374345 (R22_71.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_71_0 (.step W22_71_1 (.step W22_71_2 (.step W22_71_3 (.step W22_71_4 (.step W22_71_5 (.step W22_71_6 (.step W22_71_7 (.step W22_71_8 (.step W22_71_9 (.step W22_71_10 (.step W22_71_11 (.step W22_71_12 (.step W22_71_13 (.step W22_71_14 (.step W22_71_15 (.step W22_71_16 (.step W22_71_17 (.step W22_71_18 (.step W22_71_19 (.step W22_71_20 (.step W22_71_21 (.step W22_71_22 (.nil _))))))))))))))))))))))))
private def R22_75 : RowInfo := ⟨2143861251406875,2297846345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,4134300454884203,988,620530607709967,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875]⟩,⟨3536379000,1708721491314113,432,301416513720268,[148199264790851,1863226072474601,634137617663351,152068579615226,777224467035851,1995195980702726,1866834561919601,1309981057026476,842910522628976]⟩,⟨130977000,1799096439256818,0,594056947886675,[]⟩,⟨1178793000,4160400895319416,0,1265848369101537,[]⟩,⟨196465500,3436762780994905,1,482538932921186,[]⟩,⟨196465500,1579375592791327,0,1967032445403411,[]⟩,⟨1768189500,3317858162364437,17,336659096988751,[126091824056251,1572644864475001,1057663218326251,152350575950626]⟩,⟨1768189500,1888490632529513,27,1398179996269024,[516232727250274,792514670632774,443773574550274,788933608828399]⟩,⟨589396500,3869370573739086,0,305067705635900,[]⟩,⟨589396500,3400717633320850,1,640036539617124,[]⟩,⟨196465500,3976722718829875,0,185882491030742,[]⟩,⟨196465500,787991088389359,1,59253426165141,[]⟩,⟨353637900,999555032758108,0,1401713547089614,[]⟩,⟨1768189500,2255452278347704,25,188363904464647,[342691178444647,2101611414333397,835893735537772,1468829973475897]⟩,⟨589396500,3147610691191123,1,1114049659897328,[]⟩,⟨196465500,3784857004204955,0,417607734973923,[]⟩,⟨130977000,3259265427013951,1,1207514415721328,[]⟩,⟨1746360,3171915747188999,1,237308730791175,[]⟩,⟨83160,1943584253730000,1,1677776676077249,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_75_0 : Correct (atWord R22_75 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W22_75_1 : Correct (atWord R22_75 1) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W22_75_2 : Correct (atWord R22_75 2) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_75_3 : Correct (atWord R22_75 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_4 : Correct (atWord R22_75 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_5 : Correct (atWord R22_75 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_6 : Correct (atWord R22_75 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_75_7 : Correct (atWord R22_75 7) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_75_8 : Correct (atWord R22_75 8) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_75_9 : Correct (atWord R22_75 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_10 : Correct (atWord R22_75 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_11 : Correct (atWord R22_75 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_12 : Correct (atWord R22_75 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_13 : Correct (atWord R22_75 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_75_14 : Correct (atWord R22_75 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_75_15 : Correct (atWord R22_75 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_16 : Correct (atWord R22_75 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_17 : Correct (atWord R22_75 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_18 : Correct (atWord R22_75 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_19 : Correct (atWord R22_75 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_20 : Correct (atWord R22_75 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_21 : Correct (atWord R22_75 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_22 : Correct (atWord R22_75 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_75 : wt ((2^2297846345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 2297846345 (R22_75.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_75_0 (.step W22_75_1 (.step W22_75_2 (.step W22_75_3 (.step W22_75_4 (.step W22_75_5 (.step W22_75_6 (.step W22_75_7 (.step W22_75_8 (.step W22_75_9 (.step W22_75_10 (.step W22_75_11 (.step W22_75_12 (.step W22_75_13 (.step W22_75_14 (.step W22_75_15 (.step W22_75_16 (.step W22_75_17 (.step W22_75_18 (.step W22_75_19 (.step W22_75_20 (.step W22_75_21 (.step W22_75_22 (.nil _))))))))))))))))))))))))
private def R22_111 : RowInfo := ⟨2143861251406875,3400094345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,960272108645452,2524,1177377685997467,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875,195580324128750,492388359560625,368734704463125,1192772812295625]⟩,⟨3536379000,93864964280363,1494,1637849501610268,[92514556962101,582477792413351,1190984695950851,96383871786476,1640337438381476,408181807583351,1811149854090851,29232776965226,1399757600916476,694166928282101,509120855635226,1603944147855851,928680928002101]⟩,⟨130977000,1464988192284318,1,427002824400425,[]⟩,⟨1178793000,2768283199600666,28,569789521242162,[1058675636112159,618778417547784,1385408595254034,1061295126735909]⟩,⟨196465500,3492447488823654,0,510381286835561,[]⟩,⟨196465500,2860123872852577,0,463545334027161,[]⟩,⟨1768189500,1925740466645687,0,1784461500536251,[]⟩,⟨1768189500,3391977743905762,1,6062300550274,[]⟩,⟨589396500,3479577618937837,1,110171228235275,[]⟩,⟨589396500,3901880003779600,1,890617724846499,[]⟩,⟨196465500,1749334405679875,1,1216049585862617,[]⟩,⟨196465500,1066414627533108,1,198465195737016,[]⟩,⟨353637900,2057564481504358,0,1930718271462739,[]⟩,⟨1768189500,3536200558408954,0,828738044495272,[]⟩,⟨589396500,753168254554872,0,2060689692986078,[]⟩,⟨196465500,1167675736253704,1,1252878352405173,[]⟩,⟨130977000,2312625393925200,0,734194399176953,[]⟩,⟨1746360,2782122792387749,0,42412253390550,[]⟩,⟨83160,4282341982537501,0,703294289074124,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_111_0 : Correct (atWord R22_111 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))















private theorem W22_111_1 : Correct (atWord R22_111 1) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))















private theorem W22_111_2 : Correct (atWord R22_111 2) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_111_3 : Correct (atWord R22_111 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_111_4 : Correct (atWord R22_111 4) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_111_5 : Correct (atWord R22_111 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_6 : Correct (atWord R22_111 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_7 : Correct (atWord R22_111 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_8 : Correct (atWord R22_111 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_9 : Correct (atWord R22_111 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_10 : Correct (atWord R22_111 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_11 : Correct (atWord R22_111 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_12 : Correct (atWord R22_111 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_13 : Correct (atWord R22_111 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_14 : Correct (atWord R22_111 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_15 : Correct (atWord R22_111 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_16 : Correct (atWord R22_111 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_17 : Correct (atWord R22_111 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_18 : Correct (atWord R22_111 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_19 : Correct (atWord R22_111 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_20 : Correct (atWord R22_111 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_21 : Correct (atWord R22_111 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_22 : Correct (atWord R22_111 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_111 : wt ((2^3400094345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 3400094345 (R22_111.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_111_0 (.step W22_111_1 (.step W22_111_2 (.step W22_111_3 (.step W22_111_4 (.step W22_111_5 (.step W22_111_6 (.step W22_111_7 (.step W22_111_8 (.step W22_111_9 (.step W22_111_10 (.step W22_111_11 (.step W22_111_12 (.step W22_111_13 (.step W22_111_14 (.step W22_111_15 (.step W22_111_16 (.step W22_111_17 (.step W22_111_18 (.step W22_111_19 (.step W22_111_20 (.step W22_111_21 (.step W22_111_22 (.nil _))))))))))))))))))))))))
private def R22_113 : RowInfo := ⟨2143861251406875,3461330345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2927798451927952,2524,17279606231842,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875,195580324128750,492388359560625,368734704463125,1192772812295625]⟩,⟨3536379000,1671598352761612,16168,282854944444018,[1995075407777726,34911498763976,30886616185226,1998944722602101,1092771144732101,1391944979224601,1569849453499601,1625527734722726,239659521150851,452866527690851,2105415813392726,443846068090226,687380527410851]⟩,⟨130977000,1446426623008068,0,417722039762300,[]⟩,⟨1178793000,2452736521904416,5,412016182394037,[130597172299659,2140827098200284,1376127810615909,133216662923409]⟩,⟨196465500,2304507055143654,1,2060272321402436,[]⟩,⟨196465500,1263828915095076,0,1809259106555286,[]⟩,⟨1768189500,3039434623220686,1,197447327416876,[]⟩,⟨1768189500,2760884388513262,1,1834376874260899,[]⟩,⟨589396500,3219715649070336,0,2124101494708400,[]⟩,⟨589396500,3215101940558351,1,547228693235874,[]⟩,⟨196465500,2102004221928624,1,1392384493986992,[]⟩,⟨196465500,2272916630489358,1,801716197215141,[]⟩,⟨353637900,925308755653108,1,1364590408537114,[]⟩,⟨1768189500,3369146434922704,1,745210982752147,[]⟩,⟨589396500,1811177703301123,1,445833165952328,[]⟩,⟨196465500,4118965251177455,0,584661858460173,[]⟩,⟨130977000,3927481920958950,0,1541622662693828,[]⟩,⟨1746360,3951501656791498,0,627101685592425,[]⟩,⟨83160,1553791298928751,1,1482880198676624,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_113_0 : Correct (atWord R22_113 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))















private theorem W22_113_1 : Correct (atWord R22_113 1) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))















private theorem W22_113_2 : Correct (atWord R22_113 2) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_113_3 : Correct (atWord R22_113 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_113_4 : Correct (atWord R22_113 4) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_113_5 : Correct (atWord R22_113 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_6 : Correct (atWord R22_113 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_7 : Correct (atWord R22_113 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_8 : Correct (atWord R22_113 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_9 : Correct (atWord R22_113 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_10 : Correct (atWord R22_113 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_11 : Correct (atWord R22_113 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_12 : Correct (atWord R22_113 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_13 : Correct (atWord R22_113 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_14 : Correct (atWord R22_113 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_15 : Correct (atWord R22_113 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_16 : Correct (atWord R22_113 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_17 : Correct (atWord R22_113 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_18 : Correct (atWord R22_113 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_19 : Correct (atWord R22_113 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_20 : Correct (atWord R22_113 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_21 : Correct (atWord R22_113 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_22 : Correct (atWord R22_113 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_113 : wt ((2^3461330345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 3461330345 (R22_113.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_113_0 (.step W22_113_1 (.step W22_113_2 (.step W22_113_3 (.step W22_113_4 (.step W22_113_5 (.step W22_113_6 (.step W22_113_7 (.step W22_113_8 (.step W22_113_9 (.step W22_113_10 (.step W22_113_11 (.step W22_113_12 (.step W22_113_13 (.step W22_113_14 (.step W22_113_15 (.step W22_113_16 (.step W22_113_17 (.step W22_113_18 (.step W22_113_19 (.step W22_113_20 (.step W22_113_21 (.step W22_113_22 (.nil _))))))))))))))))))))))))
private def R22_115 : RowInfo := ⟨2143861251406875,3522566345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,607602292396702,10716,1001042777873092,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875,195580324128750,492388359560625,368734704463125,1192772812295625,1709552012891250]⟩,⟨3536379000,3249331741242863,26831,1071721638684643,[1753775007186476,1631206456521476,1014649787826476,1757644322010851,545204851082726,231846899458976,1328549052908351,1077961441073351,1223422692792101,211566127099601,1557849519743351,1427609239731476,446080126819601,350853981244601]⟩,⟨130977000,1427865053731818,1,408441255124175,[]⟩,⟨1178793000,2137189844208167,23,254242843545912,[1346379959894034,1519014527445909,1366847025977784,1348999450517784]⟩,⟨196465500,1116566621463654,0,1466302104562436,[]⟩,⟨196465500,3955256460151326,1,1011111627676536,[]⟩,⟨1768189500,4153128779795686,1,754294405704376,[]⟩,⟨1768189500,2129791033120762,0,1518830196564649,[]⟩,⟨589396500,2959853679202836,1,1994170509774650,[]⟩,⟨589396500,2528323877337100,1,203839661625249,[]⟩,⟨196465500,2454674038177375,1,1568719402111367,[]⟩,⟨196465500,3479418633445608,0,1404967198693266,[]⟩,⟨353637900,4080775532615609,0,798462545611489,[]⟩,⟨1768189500,3202092311436455,1,661683921009022,[]⟩,⟨589396500,2869187152047373,1,974837890325453,[]⟩,⟨196465500,2782532263287455,0,2060306615922048,[]⟩,⟨130977000,1254615945178950,0,205189674803828,[]⟩,⟨1746360,833158018381499,1,1211791117794300,[]⟩,⟨83160,3112963118133751,0,118604856872249,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_115_0 : Correct (atWord R22_115 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))
















private theorem W22_115_1 : Correct (atWord R22_115 1) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
















private theorem W22_115_2 : Correct (atWord R22_115 2) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_115_3 : Correct (atWord R22_115 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_115_4 : Correct (atWord R22_115 4) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_115_5 : Correct (atWord R22_115 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_6 : Correct (atWord R22_115 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_7 : Correct (atWord R22_115 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_8 : Correct (atWord R22_115 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_9 : Correct (atWord R22_115 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_10 : Correct (atWord R22_115 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_11 : Correct (atWord R22_115 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_12 : Correct (atWord R22_115 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_13 : Correct (atWord R22_115 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_14 : Correct (atWord R22_115 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_15 : Correct (atWord R22_115 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_16 : Correct (atWord R22_115 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_17 : Correct (atWord R22_115 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_18 : Correct (atWord R22_115 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_19 : Correct (atWord R22_115 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_20 : Correct (atWord R22_115 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_21 : Correct (atWord R22_115 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_22 : Correct (atWord R22_115 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_115 : wt ((2^3522566345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 3522566345 (R22_115.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_115_0 (.step W22_115_1 (.step W22_115_2 (.step W22_115_3 (.step W22_115_4 (.step W22_115_5 (.step W22_115_6 (.step W22_115_7 (.step W22_115_8 (.step W22_115_9 (.step W22_115_10 (.step W22_115_11 (.step W22_115_12 (.step W22_115_13 (.step W22_115_14 (.step W22_115_15 (.step W22_115_16 (.step W22_115_17 (.step W22_115_18 (.step W22_115_19 (.step W22_115_20 (.step W22_115_21 (.step W22_115_22 (.nil _))))))))))))))))))))))))
private def R22_125 : RowInfo := ⟨2143861251406875,3828746345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1869789003181702,5306,1632136133265592,[1196893264174342,2106064755919342,1975470125516842,533217469517467,575268933113092,208043728530592,1247506023246217,401343121678717,1578764801501842,364263387345592,840413437112467,542011744787467]⟩,⟨3536379000,2562553678021613,3768,728332607074018,[73168882247143,1176392344432768,1031114556544018,302856648054643,37967998624018,1893029105664643,1446499682338393,1867410735620893,697980458372143,1778143410379018,337613470374643,1223844971921518]⟩,⟨130977000,1335057207350569,1,362037331933550,[]⟩,⟨1178793000,559456455726917,12,1609237400712162,[1789029792509037,333498440770287,1937313812500287]⟩,⟨196465500,3752309458691154,0,640312271769311,[]⟩,⟨196465500,261504174177576,0,1308096736096536,[]⟩,⟨1768189500,1146154557043187,1,1394668545735001,[1947309509610663]⟩,⟨1768189500,3262046758972013,0,2084958059490274,[1651700793233468]⟩,⟨589396500,1660543829865336,2,1344515585105900,[231610473076631]⟩,⟨589396500,3382156064044601,3,630755754978999,[1684857587051418]⟩,⟨196465500,4218023119421125,0,306532691326367,[]⟩,⟨196465500,936483642599359,1,133499703270141,[]⟩,⟨353637900,2707219406173109,0,111684482390239,[195925011541554]⟩,⟨1768189500,2366821694005204,3,244048612293397,[452819987519054]⟩,⟨589396500,3871511892964873,3,1476000260784203,[1060783012311977]⟩,⟨196465500,388089826651204,1,863085397603923,[]⟩,⟨130977000,753453574720201,0,2098469740981328,[]⟩,⟨1746360,2392329837586499,1,1991377027396800,[]⟩,⟨83160,2333377208531251,1,1872673153477874,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_125_0 : Correct (atWord R22_125 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))














private theorem W22_125_1 : Correct (atWord R22_125 1) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))














private theorem W22_125_2 : Correct (atWord R22_125 2) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_125_3 : Correct (atWord R22_125 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_125_4 : Correct (atWord R22_125 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_125_5 : Correct (atWord R22_125 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_125_6 : Correct (atWord R22_125 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_125_7 : Correct (atWord R22_125 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_125_8 : Correct (atWord R22_125 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_125_9 : Correct (atWord R22_125 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_125_10 : Correct (atWord R22_125 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_125_11 : Correct (atWord R22_125 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_125_12 : Correct (atWord R22_125 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_125_13 : Correct (atWord R22_125 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_125_14 : Correct (atWord R22_125 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_125_15 : Correct (atWord R22_125 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_125_16 : Correct (atWord R22_125 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_125_17 : Correct (atWord R22_125 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_125_18 : Correct (atWord R22_125 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_125_19 : Correct (atWord R22_125 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_125_20 : Correct (atWord R22_125 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_125_21 : Correct (atWord R22_125 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_125_22 : Correct (atWord R22_125 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_125 : wt ((2^3828746345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 3828746345 (R22_125.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_125_0 (.step W22_125_1 (.step W22_125_2 (.step W22_125_3 (.step W22_125_4 (.step W22_125_5 (.step W22_125_6 (.step W22_125_7 (.step W22_125_8 (.step W22_125_9 (.step W22_125_10 (.step W22_125_11 (.step W22_125_12 (.step W22_125_13 (.step W22_125_14 (.step W22_125_15 (.step W22_125_16 (.step W22_125_17 (.step W22_125_18 (.step W22_125_19 (.step W22_125_20 (.step W22_125_21 (.step W22_125_22 (.nil _))))))))))))))))))))))))
private def R22_132 : RowInfo := ⟨2143861251406875,4043072345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,180686199042953,5031,787584731196217,[352341862104967,1261513353849967,1130918723447467,1832527318854967,1874578782450592,1507353577868092,402954621176842,1700652971016217,734213399432467,1663573236683092,2139723286449967,1841321594124967]⟩,⟨3536379000,1653036783485362,6010,273574159805893,[1762271686385893,721633897164643,576356109275893,1991959452193393,1727070802762768,1438270658396518,991741235070268,1412652288352768,243222011104018,1323384963110893,2026716274513393,769086524653393]⟩,⟨130977000,3413952966290569,0,1401485211403550,[]⟩,⟨1178793000,1598904335196917,1,2128961340447162,[164892480837162,853222380505287]⟩,⟨196465500,3882240443624905,1,705277764236186,[]⟩,⟨196465500,3249916827653827,0,658441811427786,[]⟩,⟨1768189500,756361602241936,1,1199772068334376,[1297654584941913,265760080648788]⟩,⟨1768189500,1053220015098262,1,980544687553399,[1456804315832843,1844768164495343]⟩,⟨589396500,751026935329086,1,889757137837775,[1271058352546631,1853838048884756]⟩,⟨589396500,3122294094177101,3,500824770045249,[1230099139783293,175543523651418]⟩,⟨196465500,3308506224884875,1,1995635495465117,[]⟩,⟨196465500,3015379401539358,1,1172947582740141,[]⟩,⟨353637900,888185617100609,1,1346028839260864,[]⟩,⟨1768189500,3925993513210205,6,1023634521895897,[1687164344389679,1748208171615929]⟩,⟨589396500,1142961209356122,5,111724918979828,[1840368921914477,93526983417602]⟩,⟨196465500,4286019374663705,1,668188920203298,[]⟩,⟨130977000,4261590167931450,1,1708676786180078,[]⟩,⟨1746360,53572108778999,0,821998162993050,[]⟩,⟨83160,3502756072935000,0,313501334272874,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_132_0 : Correct (atWord R22_132 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))














private theorem W22_132_1 : Correct (atWord R22_132 1) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))














private theorem W22_132_2 : Correct (atWord R22_132 2) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_132_3 : Correct (atWord R22_132 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_132_4 : Correct (atWord R22_132 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_132_5 : Correct (atWord R22_132 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_132_6 : Correct (atWord R22_132 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_132_7 : Correct (atWord R22_132 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_132_8 : Correct (atWord R22_132 8) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_132_9 : Correct (atWord R22_132 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_132_10 : Correct (atWord R22_132 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_132_11 : Correct (atWord R22_132 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_132_12 : Correct (atWord R22_132 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_132_13 : Correct (atWord R22_132 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_132_14 : Correct (atWord R22_132 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_132_15 : Correct (atWord R22_132 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_132_16 : Correct (atWord R22_132 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_132_17 : Correct (atWord R22_132 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_132_18 : Correct (atWord R22_132 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_132_19 : Correct (atWord R22_132 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_132_20 : Correct (atWord R22_132 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_132_21 : Correct (atWord R22_132 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_132_22 : Correct (atWord R22_132 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_132 : wt ((2^4043072345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4043072345 (R22_132.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_132_0 (.step W22_132_1 (.step W22_132_2 (.step W22_132_3 (.step W22_132_4 (.step W22_132_5 (.step W22_132_6 (.step W22_132_7 (.step W22_132_8 (.step W22_132_9 (.step W22_132_10 (.step W22_132_11 (.step W22_132_12 (.step W22_132_13 (.step W22_132_14 (.step W22_132_15 (.step W22_132_16 (.step W22_132_17 (.step W22_132_18 (.step W22_132_19 (.step W22_132_20 (.step W22_132_21 (.step W22_132_22 (.nil _))))))))))))))))))))))))
private def R22_133 : RowInfo := ⟨2143861251406875,4073690345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1164449370684203,2607,1279466317016842,[231691661809342,2059660832728717,1622800309268092,1711877118559342,528865009922467,1999235163688717,282304420881217,354939198488092,1226094985253092,1542923036387467,794009513921842]⟩,⟨3536379000,298042226319113,1099,1739938132629643,[472242621686518,350402511639643,2042720082099643,701930387494018,1355839417237768,760773379813393,1845573421777768,1041420902827768,1709585983927768,33355898411518,1655484888988393]⟩,⟨130977000,1260810930245569,0,324914193381050,[]⟩,⟨1178793000,3584992247755666,0,978144045319662,[851670544058412,927468657610287]⟩,⟨196465500,3288270226784905,1,408292655816186,[]⟩,⟨196465500,2451769348775077,0,259368071988411,[]⟩,⟨1768189500,1313208680529437,1,1478195607478126,[2123644417735038,1398015806500038]⟩,⟨1768189500,737673337402013,3,822771348705274,[1428961961918468,1204394024464718]⟩,⟨589396500,621095950395336,2,824791645370900,[500753227582256,2002330603094756]⟩,⟨589396500,635043811159600,4,1401060879943374,[1165133647316418,110578031184543]⟩,⟨196465500,1340979881602375,1,1011872323823867,[]⟩,⟨196465500,1474769151610608,0,402642457775766,[]⟩,⟨353637900,2465919005581859,0,2134895533501489,[]⟩,⟨1768189500,1698605200060205,2,2053801616727772,[1250967466397804,1005745400565929]⟩,⟨589396500,3815827185136122,5,1448157906869828,[1951738337571977,511162292133227]⟩,⟨196465500,3617802880718705,1,334080673230798,[]⟩,⟨130977000,2925157180041451,1,1040460292235078,[]⟩,⟨1746360,2782122792387749,1,42412253390550,[]⟩,⟨83160,4282341982537501,0,703294289074124,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_133_0 : Correct (atWord R22_133 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W22_133_1 : Correct (atWord R22_133 1) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))













private theorem W22_133_2 : Correct (atWord R22_133 2) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_133_3 : Correct (atWord R22_133 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_133_4 : Correct (atWord R22_133 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_133_5 : Correct (atWord R22_133 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_133_6 : Correct (atWord R22_133 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_133_7 : Correct (atWord R22_133 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_133_8 : Correct (atWord R22_133 8) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_133_9 : Correct (atWord R22_133 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_133_10 : Correct (atWord R22_133 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_133_11 : Correct (atWord R22_133 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_133_12 : Correct (atWord R22_133 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_133_13 : Correct (atWord R22_133 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_133_14 : Correct (atWord R22_133 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_133_15 : Correct (atWord R22_133 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_133_16 : Correct (atWord R22_133 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_133_17 : Correct (atWord R22_133 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_133_18 : Correct (atWord R22_133 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_133_19 : Correct (atWord R22_133 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_133_20 : Correct (atWord R22_133 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_133_21 : Correct (atWord R22_133 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_133_22 : Correct (atWord R22_133 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_133 : wt ((2^4073690345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4073690345 (R22_133.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_133_0 (.step W22_133_1 (.step W22_133_2 (.step W22_133_3 (.step W22_133_4 (.step W22_133_5 (.step W22_133_6 (.step W22_133_7 (.step W22_133_8 (.step W22_133_9 (.step W22_133_10 (.step W22_133_11 (.step W22_133_12 (.step W22_133_13 (.step W22_133_14 (.step W22_133_15 (.step W22_133_16 (.step W22_133_17 (.step W22_133_18 (.step W22_133_19 (.step W22_133_20 (.step W22_133_21 (.step W22_133_22 (.nil _))))))))))))))))))))))))
private def R22_150 : RowInfo := ⟨2143861251406875,4594196345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,737533277330453,119,1066008270339967,[324499508190592,621139213819342,1409342262591217,1804684964940592,1234204642419967,1785777117011842,375112267262467,1060278830985592,1012636938576217]⟩,⟨3536379000,2989469771375363,398,941790653750893,[2124222287272768,471052711935268,1244572603220893,210048801673393,1476489617533393,2106487152341518,1353691835957143,1162071103123393,911438505049018]⟩,⟨130977000,3246898842804318,0,1317958149660425,[]⟩,⟨1178793000,3046706738744416,1,709001290814037,[]⟩,⟨196465500,1766221546132405,1,1791129566896811,[]⟩,⟨196465500,1746429716277577,1,2050559507146536,[]⟩,⟨1768189500,2204164005789437,29,1923673270108126,[1158442815370038,1351611883309413,2070238126204413,559610852265663]⟩,⟨1768189500,3948824822193262,17,284485839694024,[955641945374093,1037339900978468,1014359314716593,402558219179093]⟩,⟨589396500,2699991709335337,0,1864239524840900,[]⟩,⟨589396500,1229014027999601,0,1698045988363374,[]⟩,⟨196465500,2194812068309875,1,1438788417177617,[]⟩,⟨196465500,1010729919704359,0,170622841822641,[]⟩,⟨353637900,3561051592880609,1,538600575743989,[1764377615384679]⟩,⟨1768189500,2422506401833954,28,271890966207772,[267204294756554,1247045801157179,703190162065304,2110451956011554]⟩,⟨589396500,2089601242444873,0,585044935524203,[]⟩,⟨196465500,833567489281204,0,1085824228918923,[]⟩,⟨130977000,1644408899980201,0,400086152204453,[]⟩,⟨1746360,2002536882785249,1,1796480549996175,[]⟩,⟨83160,384412434525001,0,898190766474749,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_150_0 : Correct (atWord R22_150 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W22_150_1 : Correct (atWord R22_150 1) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W22_150_2 : Correct (atWord R22_150 2) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_150_3 : Correct (atWord R22_150 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_4 : Correct (atWord R22_150 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_5 : Correct (atWord R22_150 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_6 : Correct (atWord R22_150 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_150_7 : Correct (atWord R22_150 7) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_150_8 : Correct (atWord R22_150 8) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_150_9 : Correct (atWord R22_150 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_10 : Correct (atWord R22_150 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_11 : Correct (atWord R22_150 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_12 : Correct (atWord R22_150 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_150_13 : Correct (atWord R22_150 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W22_150_14 : Correct (atWord R22_150 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_150_15 : Correct (atWord R22_150 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_16 : Correct (atWord R22_150 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_17 : Correct (atWord R22_150 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_18 : Correct (atWord R22_150 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_19 : Correct (atWord R22_150 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_20 : Correct (atWord R22_150 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_21 : Correct (atWord R22_150 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_22 : Correct (atWord R22_150 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_150 : wt ((2^4594196345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4594196345 (R22_150.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_150_0 (.step W22_150_1 (.step W22_150_2 (.step W22_150_3 (.step W22_150_4 (.step W22_150_5 (.step W22_150_6 (.step W22_150_7 (.step W22_150_8 (.step W22_150_9 (.step W22_150_10 (.step W22_150_11 (.step W22_150_12 (.step W22_150_13 (.step W22_150_14 (.step W22_150_15 (.step W22_150_16 (.step W22_150_17 (.step W22_150_18 (.step W22_150_19 (.step W22_150_20 (.step W22_150_21 (.step W22_150_22 (.nil _))))))))))))))))))))))))
private def R22_153 : RowInfo := ⟨2143861251406875,4686050345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3688822792254202,37,397791776394967,[2106410158710592,871720399048717,741125768646217,1442734364053717,1484785827649342,1117560623066842,13161666375592,1310860016214967,344420444631217]⟩,⟨3536379000,3212208602690362,45,1053160069408393,[397996344581518,1501219806767143,1355942018878393,627684110389018,362795460958393,73995316592143,1771327144672768,48376946548393,1022807920706518]⟩,⟨130977000,1075195237483068,0,232106346999800,[]⟩,⟨1178793000,429525470793167,0,1544271908245287,[]⟩,⟨196465500,4272033398426154,1,900174241636811,[]⟩,⟨196465500,3639709782455076,1,853338288828411,[]⟩,⟨1768189500,3874705240651937,14,615082636132501,[1492551062342538,460656558049413,873016907886288,893719099238163]⟩,⟨1768189500,3002184789104513,10,1955027074556524,[872114883630968,1260078732293468,1849629932147843,319031157435968]⟩,⟨589396500,2310198754534087,1,1669343047440275,[]⟩,⟨589396500,2342708184574601,1,111031815243999,[]⟩,⟨196465500,579955541276125,1,631360153660742,[]⟩,⟨196465500,676621672731858,0,3568718336391,[]⟩,⟨353637900,4006529255510609,0,761339407058989,[928524592417114]⟩,⟨1768189500,28063965197705,15,1218530999296522,[1102474912187804,1163518739414054,925928993380304,801861322035929]⟩,⟨589396500,1532754164157373,0,306621396380453,[]⟩,⟨196465500,3116640510259954,1,83499488001423,[]⟩,⟨130977000,1922832439123950,0,539297921776328,[]⟩,⟨1746360,1612743927983999,0,1601584072595550,[]⟩,⟨83160,2723170163332501,1,2067569630878499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_153_0 : Correct (atWord R22_153 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W22_153_1 : Correct (atWord R22_153 1) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W22_153_2 : Correct (atWord R22_153 2) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_153_3 : Correct (atWord R22_153 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_4 : Correct (atWord R22_153 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_5 : Correct (atWord R22_153 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_6 : Correct (atWord R22_153 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_153_7 : Correct (atWord R22_153 7) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_153_8 : Correct (atWord R22_153 8) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_153_9 : Correct (atWord R22_153 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_10 : Correct (atWord R22_153 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_11 : Correct (atWord R22_153 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_12 : Correct (atWord R22_153 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_153_13 : Correct (atWord R22_153 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W22_153_14 : Correct (atWord R22_153 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_153_15 : Correct (atWord R22_153 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_16 : Correct (atWord R22_153 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_17 : Correct (atWord R22_153 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_18 : Correct (atWord R22_153 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_19 : Correct (atWord R22_153 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_20 : Correct (atWord R22_153 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_21 : Correct (atWord R22_153 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_22 : Correct (atWord R22_153 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_153 : wt ((2^4686050345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4686050345 (R22_153.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_153_0 (.step W22_153_1 (.step W22_153_2 (.step W22_153_3 (.step W22_153_4 (.step W22_153_5 (.step W22_153_6 (.step W22_153_7 (.step W22_153_8 (.step W22_153_9 (.step W22_153_10 (.step W22_153_11 (.step W22_153_12 (.step W22_153_13 (.step W22_153_14 (.step W22_153_15 (.step W22_153_16 (.step W22_153_17 (.step W22_153_18 (.step W22_153_19 (.step W22_153_20 (.step W22_153_21 (.step W22_153_22 (.nil _))))))))))))))))))))))))
private def R22_157 : RowInfo := ⟨2143861251406875,4808522345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3336152976005453,643,221456868270592,[1623809357528092,1920449063156842,564790860521842,960133562871217,389653240350592,941225714942467,1674422116599967,215727428916217,168085536506842]⟩,⟨3536379000,2079952876839112,509,487032206482768,[1669463840004643,16294264667143,789814155952768,1899151605812143,1021731170265268,1651728705073393,898933388689018,707312655855268,456680057780893]⟩,⟨130977000,1038072098930569,1,213544777723550,[]⟩,⟨1178793000,4086154618214416,0,1228725230549037,[]⟩,⟨196465500,1896152531066154,0,1856095059363686,[]⟩,⟨196465500,447119866940077,1,1400904582477786,[]⟩,⟨1768189500,1814371050988187,59,1728776792707501,[508787890701288,701956958640663,1420583201535663,2053817179003788,1639217902009413]⟩,⟨1768189500,1739998078319513,43,1323933719164024,[760745467973468,842443423577843,819462837315968,207661741778468,867789287871593]⟩,⟨589396500,1790474814799086,0,1409481077572775,[]⟩,⟨589396500,969152058132100,1,1568115003429624,[]⟩,⟨196465500,1285295173773625,1,984029969909492,[]⟩,⟨196465500,3089625678644358,0,1210070721292641,[]⟩,⟨353637900,1742017803808109,0,1772944932614614,[]⟩,⟨1768189500,3981678221038955,43,1051476875810272,[1501548651627179,337528906620929,1937534518935929,1200935061475304,1878692900365304]⟩,⟨589396500,3648773061649872,1,1364630845126703,[]⟩,⟨196465500,443774534479954,1,890927751518298,[]⟩,⟨130977000,864822990377701,0,10293197403203,[]⟩,⟨1746360,3951501656791498,1,627101685592425,[]⟩,⟨83160,1553791298928751,1,1482880198676624,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_157_0 : Correct (atWord R22_157 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W22_157_1 : Correct (atWord R22_157 1) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W22_157_2 : Correct (atWord R22_157 2) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_157_3 : Correct (atWord R22_157 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_4 : Correct (atWord R22_157 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_5 : Correct (atWord R22_157 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_6 : Correct (atWord R22_157 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_157_7 : Correct (atWord R22_157 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_157_8 : Correct (atWord R22_157 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_157_9 : Correct (atWord R22_157 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_10 : Correct (atWord R22_157 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_11 : Correct (atWord R22_157 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_12 : Correct (atWord R22_157 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_13 : Correct (atWord R22_157 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_157_14 : Correct (atWord R22_157 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_157_15 : Correct (atWord R22_157 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_16 : Correct (atWord R22_157 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_17 : Correct (atWord R22_157 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_18 : Correct (atWord R22_157 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_19 : Correct (atWord R22_157 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_20 : Correct (atWord R22_157 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_21 : Correct (atWord R22_157 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_22 : Correct (atWord R22_157 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_157 : wt ((2^4808522345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4808522345 (R22_157.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_157_0 (.step W22_157_1 (.step W22_157_2 (.step W22_157_3 (.step W22_157_4 (.step W22_157_5 (.step W22_157_6 (.step W22_157_7 (.step W22_157_8 (.step W22_157_9 (.step W22_157_10 (.step W22_157_11 (.step W22_157_12 (.step W22_157_13 (.step W22_157_14 (.step W22_157_15 (.step W22_157_16 (.step W22_157_17 (.step W22_157_18 (.step W22_157_19 (.step W22_157_20 (.step W22_157_21 (.step W22_157_22 (.nil _))))))))))))))))))))))))
private def R22_164 : RowInfo := ⟨2143861251406875,5022848345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1647050171866703,236,1520766717608092,[779257955458717,1075897661087467,1864100709859342,115582160801842,1688963089688092,96674312873092,829870714530592,1515037278253717]⟩,⟨3536379000,1170435982302863,159,32273759214643,[1214705392736518,1705397068805893,335055708684643,1444393158544018,566972722997143,1196970257805268,444174941420893,252554208587143]⟩,⟨130977000,3116967857870569,0,1252992657193550,[]⟩,⟨1178793000,837879994870667,3,1748449170284037,[47070110556534]⟩,⟨196465500,2026083515999905,0,1921060551830561,[]⟩,⟨196465500,3435532520416326,0,751249657809036,[]⟩,⟨1768189500,1424578096186936,27,1533880315306876,[2002994217439413,52302033971913,770928276866913,1404162254335038,989562977340663]⟩,⟨1768189500,3818893837259513,48,219520347227149,[565848990572843,647546946177218,624566359915343,12765264377843,672892810470968]⟩,⟨589396500,880957920262837,3,954722630304650,[203768119162256]⟩,⟨589396500,709290088264601,3,1438184018495874,[1295064632250168]⟩,⟨196465500,375778279237374,0,529271522641367,[]⟩,⟨196465500,880798934770609,0,105657349355766,[]⟩,⟨353637900,4210706517549358,1,863428038078364,[]⟩,⟨1768189500,1253127537430205,55,1831062785412772,[592031757090929,1571873263491554,1028017624399679,291418166939054,969176005829054]⟩,⟨589396500,920222378041123,2,355503322328,[1116467720140727]⟩,⟨196465500,53981579678705,0,696031274117673,[]⟩,⟨130977000,85237080775200,1,1764361494008828,[]⟩,⟨1746360,1612743927983999,0,1601584072595550,[]⟩,⟨83160,2723170163332501,1,2067569630878499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_164_0 : Correct (atWord R22_164 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W22_164_1 : Correct (atWord R22_164 1) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))










private theorem W22_164_2 : Correct (atWord R22_164 2) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_164_3 : Correct (atWord R22_164 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_164_4 : Correct (atWord R22_164 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_164_5 : Correct (atWord R22_164 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_164_6 : Correct (atWord R22_164 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_164_7 : Correct (atWord R22_164 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_164_8 : Correct (atWord R22_164 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_164_9 : Correct (atWord R22_164 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_164_10 : Correct (atWord R22_164 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_164_11 : Correct (atWord R22_164 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_164_12 : Correct (atWord R22_164 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_164_13 : Correct (atWord R22_164 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_164_14 : Correct (atWord R22_164 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_164_15 : Correct (atWord R22_164 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_164_16 : Correct (atWord R22_164 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_164_17 : Correct (atWord R22_164 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_164_18 : Correct (atWord R22_164 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_164_19 : Correct (atWord R22_164 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_164_20 : Correct (atWord R22_164 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_164_21 : Correct (atWord R22_164 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_164_22 : Correct (atWord R22_164 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_164 : wt ((2^5022848345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 5022848345 (R22_164.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_164_0 (.step W22_164_1 (.step W22_164_2 (.step W22_164_3 (.step W22_164_4 (.step W22_164_5 (.step W22_164_6 (.step W22_164_7 (.step W22_164_8 (.step W22_164_9 (.step W22_164_10 (.step W22_164_11 (.step W22_164_12 (.step W22_164_13 (.step W22_164_14 (.step W22_164_15 (.step W22_164_16 (.step W22_164_17 (.step W22_164_18 (.step W22_164_19 (.step W22_164_20 (.step W22_164_21 (.step W22_164_22 (.nil _))))))))))))))))))))))))
private def R22_174 : RowInfo := ⟨2143861251406875,5329028345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2909236882651703,105,7998821593717,[1716617203909342,481927444247467,351332813844967,1052941409252467,1094992872848092,727767668265592]⟩,⟨3536379000,483657919081612,115,1832745979010893,[1177582254184018,136944464962768,2135527928480893,1407270019991518,1142381370560893,853581226194643]⟩,⟨130977000,3024160011489318,1,1206588734002925,[]⟩,⟨1178793000,3547869109203166,5,959582476043412,[1838261545714659,1398364327150284]⟩,⟨196465500,374103850413654,0,1095070719037436,[]⟩,⟨196465500,4029502737256327,0,1048234766229036,[]⟩,⟨1768189500,2705326376248186,8,30393203930626,[1657421289346876,347581292242501,751397325268126,1683680041241251,1014026954625001,843418730994376]⟩,⟨1768189500,663427060297012,85,785648210152774,[1435030406424649,486248777574649,1975103039840899,1707731288002774,1323783857831524,1008491089787149]⟩,⟨589396500,3869370573739086,4,305067705635900,[129024335186525,1880415654095900]⟩,⟨589396500,1563122274972101,6,1865100111849624,[1424828680338999,215073776034624]⟩,⟨196465500,2139127360481124,0,1410946063263242,[]⟩,⟨196465500,2625586446738108,0,978051105339516,[]⟩,⟨353637900,2837150391106858,0,176649974857114,[343835160215239]⟩,⟨1768189500,417856919998954,103,1413427476697147,[648957071502772,570281949042772,2060957307770272,1775095866534022,1478613343638397,552619362280897]⟩,⟨589396500,1922547118958622,1,501517873781078,[1521018221904203,1375266161810453]⟩,⟨196465500,1947261645856205,1,1642671307206423,[]⟩,⟨130977000,3871797213130200,1,1513780308779453,[]⟩,⟨1746360,3171915747188999,0,237308730791175,[]⟩,⟨83160,1943584253730000,1,1677776676077249,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_174_0 : Correct (atWord R22_174 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_174_1 : Correct (atWord R22_174 1) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_174_2 : Correct (atWord R22_174 2) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_174_3 : Correct (atWord R22_174 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_174_4 : Correct (atWord R22_174 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_174_5 : Correct (atWord R22_174 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_174_6 : Correct (atWord R22_174 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_174_7 : Correct (atWord R22_174 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_174_8 : Correct (atWord R22_174 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_174_9 : Correct (atWord R22_174 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_174_10 : Correct (atWord R22_174 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_174_11 : Correct (atWord R22_174 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_174_12 : Correct (atWord R22_174 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_174_13 : Correct (atWord R22_174 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))








private theorem W22_174_14 : Correct (atWord R22_174 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_174_15 : Correct (atWord R22_174 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_174_16 : Correct (atWord R22_174 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_174_17 : Correct (atWord R22_174 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_174_18 : Correct (atWord R22_174 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_174_19 : Correct (atWord R22_174 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_174_20 : Correct (atWord R22_174 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_174_21 : Correct (atWord R22_174 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_174_22 : Correct (atWord R22_174 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_174 : wt ((2^5329028345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 5329028345 (R22_174.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_174_0 (.step W22_174_1 (.step W22_174_2 (.step W22_174_3 (.step W22_174_4 (.step W22_174_5 (.step W22_174_6 (.step W22_174_7 (.step W22_174_8 (.step W22_174_9 (.step W22_174_10 (.step W22_174_11 (.step W22_174_12 (.step W22_174_13 (.step W22_174_14 (.step W22_174_15 (.step W22_174_16 (.step W22_174_17 (.step W22_174_18 (.step W22_174_19 (.step W22_174_20 (.step W22_174_21 (.step W22_174_22 (.nil _))))))))))))))))))))))))
private def R22_178 : RowInfo := ⟨2143861251406875,5451500345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2556567066402952,111,1975525164876217,[1234016402726842,1530656108355592,174997905720592,570340608069967,2143721536956217,551432760141217]⟩,⟨3536379000,3639124696044112,50,1266618116085268,[305188498200268,795880174269643,1569400065555268,534876264007768,1801317079867768,287453363269018]⟩,⟨130977000,2987036872936818,0,1188027164726675,[]⟩,⟨1178793000,2916775753810667,2,644035798347162,[2125965869496534,154739185641534]⟩,⟨196465500,2285945485867405,1,2050991536764311,[]⟩,⟨196465500,836912821741326,0,1595801059878411,[]⟩,⟨1768189500,644992186584436,91,1144087360505626,[1546051873689376,2073807234933751,1865091481843126,1572310625583751,596391645909376,1957112887569376]⟩,⟨1768189500,3688962852325762,78,154554854760274,[497671157974024,1080218994414649,1344009684448399,770372039552149,1917754074671524,377397734394649]⟩,⟨589396500,3349646634004086,2,45205735768400,[2013023616725900]⟩,⟨589396500,189566148529601,1,1178322048628374,[1350582403233999]⟩,⟨196465500,2844466992978625,0,1763615879511992,[]⟩,⟨196465500,750867949836858,0,40691856888891,[]⟩,⟨353637900,572638939404358,1,1188255500412739,[]⟩,⟨1768189500,83748673026455,36,1246373353210897,[1094434734132772,96961932498397,1893903184284022,76712277757147,1005293327094022,385565238794647]⟩,⟨589396500,4038566016451123,1,1559527322527328,[128900526185453]⟩,⟨196465500,3562118172889954,0,306238319316423,[]⟩,⟨130977000,2813787764383950,1,984775584406328,[]⟩,⟨1746360,1222950973182748,1,1406687595194925,[]⟩,⟨83160,774205389326251,1,1093087243875374,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_178_0 : Correct (atWord R22_178 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_178_1 : Correct (atWord R22_178 1) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_178_2 : Correct (atWord R22_178 2) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_178_3 : Correct (atWord R22_178 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_178_4 : Correct (atWord R22_178 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_178_5 : Correct (atWord R22_178 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_178_6 : Correct (atWord R22_178 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_178_7 : Correct (atWord R22_178 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_178_8 : Correct (atWord R22_178 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_178_9 : Correct (atWord R22_178 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_178_10 : Correct (atWord R22_178 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_178_11 : Correct (atWord R22_178 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_178_12 : Correct (atWord R22_178 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_178_13 : Correct (atWord R22_178 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_178_14 : Correct (atWord R22_178 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_178_15 : Correct (atWord R22_178 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_178_16 : Correct (atWord R22_178 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_178_17 : Correct (atWord R22_178 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_178_18 : Correct (atWord R22_178 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_178_19 : Correct (atWord R22_178 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_178_20 : Correct (atWord R22_178 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_178_21 : Correct (atWord R22_178 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_178_22 : Correct (atWord R22_178 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_178 : wt ((2^5451500345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 5451500345 (R22_178.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_178_0 (.step W22_178_1 (.step W22_178_2 (.step W22_178_3 (.step W22_178_4 (.step W22_178_5 (.step W22_178_6 (.step W22_178_7 (.step W22_178_8 (.step W22_178_9 (.step W22_178_10 (.step W22_178_11 (.step W22_178_12 (.step W22_178_13 (.step W22_178_14 (.step W22_178_15 (.step W22_178_16 (.step W22_178_17 (.step W22_178_18 (.step W22_178_19 (.step W22_178_20 (.step W22_178_21 (.step W22_178_22 (.nil _))))))))))))))))))))))))
private def R22_184 : RowInfo := ⟨2143861251406875,5635208345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,4171423593436703,22,639092176986217,[510115200953092,2031818478814342,982426169237467,1990300657703092,501022656008092]⟩,⟨3536379000,4084602358674113,55,1489356947400268,[1140459115631518,712353112526518,1792138896870268,1370146881439018,1717790018124643]⟩,⟨130977000,2931352165108069,1,1160184810812300,[]⟩,⟨1178793000,1970135720721916,8,170715781802787,[1485591729465909,433162724785284,2118590581665909]⟩,⟨196465500,3009846687641155,0,269080886244311,[]⟩,⟨196465500,335750451282576,0,1345219874649036,[]⟩,⟨1768189500,3986074656309436,34,670767343961251,[1378997750203126,375423646156876,1391771465298751,1405256502097501,1041869308539376]⟩,⟨1768189500,1795682786148263,15,1351776073078399,[163562911001524,1971174319674649,397369651359649,436263792579649,664848148524649]⟩,⟨589396500,2570060724401586,3,1799274032374025,[1623230661924650]⟩,⟨589396500,2416954461679600,0,148154953796499,[1239212987576499]⟩,⟨196465500,3902476441724874,0,148759352478242,[]⟩,⟨196465500,82651455891859,1,1850444861323266,[]⟩,⟨353637900,1463594264664358,0,1633733163042739,[]⟩,⟨1768189500,3870308805381455,25,995792167981522,[1762651228077772,458912533385272,1643321999054647,744928771702147,1367243927980897]⟩,⟨589396500,2924871859876123,0,1002680244239828,[184585234014203]⟩,⟨196465500,3840541712033705,0,445450088888298,[]⟩,⟨130977000,3370634842671450,1,1263199123550078,[]⟩,⟨1746360,443365063580248,0,1016894640393675,[]⟩,⟨83160,1163998344127501,0,1287983721275999,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_184_0 : Correct (atWord R22_184 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_184_1 : Correct (atWord R22_184 1) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_184_2 : Correct (atWord R22_184 2) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_184_3 : Correct (atWord R22_184 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_184_4 : Correct (atWord R22_184 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_184_5 : Correct (atWord R22_184 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_184_6 : Correct (atWord R22_184 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_184_7 : Correct (atWord R22_184 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_184_8 : Correct (atWord R22_184 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_184_9 : Correct (atWord R22_184 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_184_10 : Correct (atWord R22_184 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_184_11 : Correct (atWord R22_184 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_184_12 : Correct (atWord R22_184 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_184_13 : Correct (atWord R22_184 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_184_14 : Correct (atWord R22_184 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_184_15 : Correct (atWord R22_184 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_184_16 : Correct (atWord R22_184 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_184_17 : Correct (atWord R22_184 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_184_18 : Correct (atWord R22_184 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_184_19 : Correct (atWord R22_184 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_184_20 : Correct (atWord R22_184 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_184_21 : Correct (atWord R22_184 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_184_22 : Correct (atWord R22_184 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_184 : wt ((2^5635208345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 5635208345 (R22_184.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_184_0 (.step W22_184_1 (.step W22_184_2 (.step W22_184_3 (.step W22_184_4 (.step W22_184_5 (.step W22_184_6 (.step W22_184_7 (.step W22_184_8 (.step W22_184_9 (.step W22_184_10 (.step W22_184_11 (.step W22_184_12 (.step W22_184_13 (.step W22_184_14 (.step W22_184_15 (.step W22_184_16 (.step W22_184_17 (.step W22_184_18 (.step W22_184_19 (.step W22_184_20 (.step W22_184_21 (.step W22_184_22 (.nil _))))))))))))))))))))))))
private def R22_197 : RowInfo := ⟨2143861251406875,6033242345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,4097177316331702,11,601969038433717,[1085523848516842,1688429447203717,945303030684967,421848053859967]⟩,⟨3536379000,3620563126767863,4,1257337331447143,[1520971285794643,174067603515268,1560119280917143,1750659051602143]⟩,⟨130977000,666840713405568,0,27929084961050,[]⟩,⟨1178793000,2062943567103166,6,217119704993412,[1928241562080912,1391507889516537,545196116781537,1694456187758412]⟩,⟨196465500,3863678874348655,0,695996979598061,[]⟩,⟨196465500,2823000734300076,0,444983764750911,[]⟩,⟨1768189500,2649641668419436,29,2550850016251,[1017047149316251,626004831386251,723554971353751,1043305901210626]⟩,⟨1768189500,1981298478910762,15,1444583919459649,[868902543499024,1757716272997774,490177497740899,1141603425077149]⟩,⟨589396500,880957920262837,1,954722630304650,[]⟩,⟨589396500,96758302148351,0,1131918125437749,[]⟩,⟨196465500,4050968995934875,0,223005629583242,[]⟩,⟨196465500,1493330720886859,1,411923242413891,[]⟩,⟨353637900,535515800851858,1,1169693931136489,[1030613223436489]⟩,⟨1768189500,640595751313954,29,1524796892354647,[1066592380218397,1600449043874647,28465472020897,48869923842772]⟩,⟨589396500,3370349522506123,1,1225419075554828,[]⟩,⟨196465500,3729172296376205,0,389765381059548,[]⟩,⟨130977000,3147896011356451,0,1151829707892578,[]⟩,⟨1746360,1612743927983999,1,1601584072595550,[]⟩,⟨83160,2723170163332501,1,2067569630878499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_197_0 : Correct (atWord R22_197 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_197_1 : Correct (atWord R22_197 1) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_197_2 : Correct (atWord R22_197 2) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_197_3 : Correct (atWord R22_197 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_197_4 : Correct (atWord R22_197 4) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_197_5 : Correct (atWord R22_197 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_197_6 : Correct (atWord R22_197 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_197_7 : Correct (atWord R22_197 7) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_197_8 : Correct (atWord R22_197 8) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_197_9 : Correct (atWord R22_197 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_197_10 : Correct (atWord R22_197 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_197_11 : Correct (atWord R22_197 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_197_12 : Correct (atWord R22_197 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_197_13 : Correct (atWord R22_197 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W22_197_14 : Correct (atWord R22_197 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_197_15 : Correct (atWord R22_197 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_197_16 : Correct (atWord R22_197 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_197_17 : Correct (atWord R22_197 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_197_18 : Correct (atWord R22_197 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_197_19 : Correct (atWord R22_197 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_197_20 : Correct (atWord R22_197 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_197_21 : Correct (atWord R22_197 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_197_22 : Correct (atWord R22_197 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_197 : wt ((2^6033242345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6033242345 (R22_197.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_197_0 (.step W22_197_1 (.step W22_197_2 (.step W22_197_3 (.step W22_197_4 (.step W22_197_5 (.step W22_197_6 (.step W22_197_7 (.step W22_197_8 (.step W22_197_9 (.step W22_197_10 (.step W22_197_11 (.step W22_197_12 (.step W22_197_13 (.step W22_197_14 (.step W22_197_15 (.step W22_197_16 (.step W22_197_17 (.step W22_197_18 (.step W22_197_19 (.step W22_197_20 (.step W22_197_21 (.step W22_197_22 (.nil _))))))))))))))))))))))))
private def R22_209 : RowInfo := ⟨2143861251406875,6400658345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3039167867585452,1,72964314060592,[1781582696376217,546892936714342]⟩,⟨3536379000,223795949214113,0,1702814994077143,[1047651269250268,7013480029018]⟩,⟨130977000,555471297748068,0,2116105628539175,[]⟩,⟨1178793000,169663500925666,5,1414340923311537,[1594133315108412,138601963369662]⟩,⟨196465500,1023758775082405,1,1419898181371811,[]⟩,⟨196465500,1820675993382577,0,2087682645699036,[]⟩,⟨1768189500,756361602241937,3,1199772068334376,[682938902343751,1516960156646251]⟩,⟨1768189500,2482460849369513,2,1695165104689024,[200686049554024,1395765672110899]⟩,⟨589396500,3609508603871586,5,175136720702150,[1985678769682256,424597214613506]⟩,⟨589396500,263812425634600,3,1215445187180874,[515478722647668,1604784357922668]⟩,⟨196465500,1879265390613625,1,1281015078329492,[]⟩,⟨196465500,156897732996858,1,1887567999875766,[]⟩,⟨353637900,2317426451371858,0,2060649256396489,[]⟩,⟨1768189500,3925993513210205,7,1023634521895897,[259164116701522,180488994241522]⟩,⟨589396500,1142961209356122,5,111724918979828,[1840368921914477,93526983417602]⟩,⟨196465500,4286019374663705,1,668188920203298,[]⟩,⟨130977000,4261590167931450,1,1708676786180078,[]⟩,⟨1746360,53572108778999,0,821998162993050,[]⟩,⟨83160,3502756072935000,0,313501334272874,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_209_0 : Correct (atWord R22_209 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_209_1 : Correct (atWord R22_209 1) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_209_2 : Correct (atWord R22_209 2) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_209_3 : Correct (atWord R22_209 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_209_4 : Correct (atWord R22_209 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_209_5 : Correct (atWord R22_209 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_209_6 : Correct (atWord R22_209 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_209_7 : Correct (atWord R22_209 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_209_8 : Correct (atWord R22_209 8) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_209_9 : Correct (atWord R22_209 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_209_10 : Correct (atWord R22_209 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_209_11 : Correct (atWord R22_209 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_209_12 : Correct (atWord R22_209 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_209_13 : Correct (atWord R22_209 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_209_14 : Correct (atWord R22_209 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_209_15 : Correct (atWord R22_209 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_209_16 : Correct (atWord R22_209 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_209_17 : Correct (atWord R22_209 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_209_18 : Correct (atWord R22_209 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_209_19 : Correct (atWord R22_209 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_209_20 : Correct (atWord R22_209 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_209_21 : Correct (atWord R22_209 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_209_22 : Correct (atWord R22_209 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_209 : wt ((2^6400658345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6400658345 (R22_209.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_209_0 (.step W22_209_1 (.step W22_209_2 (.step W22_209_3 (.step W22_209_4 (.step W22_209_5 (.step W22_209_6 (.step W22_209_7 (.step W22_209_8 (.step W22_209_9 (.step W22_209_10 (.step W22_209_11 (.step W22_209_12 (.step W22_209_13 (.step W22_209_14 (.step W22_209_15 (.step W22_209_16 (.step W22_209_17 (.step W22_209_18 (.step W22_209_19 (.step W22_209_20 (.step W22_209_21 (.step W22_209_22 (.nil _))))))))))))))))))))))))
private def R22_216 : RowInfo := ⟨2143861251406875,6614984345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1350065063446702,3,1372274163398092,[937031294306842]⟩,⟨3536379000,3602001557491612,0,1248056546809018,[592892821982143]⟩,⟨130977000,2634367056688068,1,1011692256602300,[]⟩,⟨1178793000,1209111380395667,2,1934064863046537,[2113857254843412]⟩,⟨196465500,1153689760016155,0,1484863673838686,[]⟩,⟨196465500,521366144045077,1,1438027721030286,[]⟩,⟨1768189500,366568647440686,2,1004875590933751,[488042424943126]⟩,⟨1768189500,273634105495762,3,590751732752149,[1240133929024024]⟩,⟨589396500,2699991709335336,1,1864239524840900,[1688196154391525]⟩,⟨589396500,3950455767101,1,1085514202247124,[645242770736499]⟩,⟨196465500,969748496077375,1,826256631061367,[]⟩,⟨196465500,2235793491936859,0,783154627938891,[]⟩,⟨353637900,498392662299359,1,1151132361860239,[]⟩,⟨1768189500,1197442829601454,1,1803220431498397,[1038750026304022]⟩,⟨589396500,2702133028561122,1,891310828582328,[1910811176705453]⟩,⟨196465500,3896226419862454,1,473292442802673,[]⟩,⟨130977000,3482004258328950,0,1318883831378828,[]⟩,⟨1746360,2002536882785249,0,1796480549996175,[]⟩,⟨83160,384412434525001,0,898190766474749,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_216_0 : Correct (atWord R22_216 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_216_1 : Correct (atWord R22_216 1) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_216_2 : Correct (atWord R22_216 2) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_216_3 : Correct (atWord R22_216 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_216_4 : Correct (atWord R22_216 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_216_5 : Correct (atWord R22_216 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_216_6 : Correct (atWord R22_216 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_216_7 : Correct (atWord R22_216 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_216_8 : Correct (atWord R22_216 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_216_9 : Correct (atWord R22_216 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_216_10 : Correct (atWord R22_216 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_216_11 : Correct (atWord R22_216 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_216_12 : Correct (atWord R22_216 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_216_13 : Correct (atWord R22_216 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_216_14 : Correct (atWord R22_216 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_216_15 : Correct (atWord R22_216 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_216_16 : Correct (atWord R22_216 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_216_17 : Correct (atWord R22_216 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_216_18 : Correct (atWord R22_216 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_216_19 : Correct (atWord R22_216 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_216_20 : Correct (atWord R22_216 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_216_21 : Correct (atWord R22_216 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_216_22 : Correct (atWord R22_216 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_216 : wt ((2^6614984345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6614984345 (R22_216.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_216_0 (.step W22_216_1 (.step W22_216_2 (.step W22_216_3 (.step W22_216_4 (.step W22_216_5 (.step W22_216_6 (.step W22_216_7 (.step W22_216_8 (.step W22_216_9 (.step W22_216_10 (.step W22_216_11 (.step W22_216_12 (.step W22_216_13 (.step W22_216_14 (.step W22_216_15 (.step W22_216_16 (.step W22_216_17 (.step W22_216_18 (.step W22_216_19 (.step W22_216_20 (.step W22_216_21 (.step W22_216_22 (.nil _))))))))))))))))))))))))
private def R22_218 : RowInfo := ⟨2143861251406875,6676220345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3317591406729203,1,212176083632467,[695730893715592]⟩,⟨3536379000,892012443159113,2,2036923241049643,[156695943990268]⟩,⟨130977000,2615805487411819,0,1002411471964175,[]⟩,⟨1178793000,893564702699417,0,1776291524198412,[1343552129879037]⟩,⟨196465500,4253471829149905,1,890893456998686,[]⟩,⟨196465500,3212793689101326,0,639880242151536,[]⟩,⟨1768189500,1480262804015687,3,1561722669221251,[432357717114376]⟩,⟨1768189500,3930263252917012,1,275205055055899,[1843384930502149]⟩,⟨589396500,2440129739467837,3,1734308539907150,[1558265169457775]⟩,⟨589396500,3604894895359600,1,742125170636499,[608119632183999]⟩,⟨196465500,1322418312326124,1,1002591539185742,[]⟩,⟨196465500,3442295494893109,1,1386405629417016,[]⟩,⟨353637900,3653859439261859,0,585004498934614,[1142565044630304]⟩,⟨1768189500,1030388706115205,1,1719693369755272,[1261488857619022]⟩,⟨589396500,3760142477307372,1,1420315552955453,[1214752328846078]⟩,⟨196465500,2559793431972454,1,1948937200264548,[]⟩,⟨130977000,809138282548951,1,2126312094895703,[]⟩,⟨1746360,3171915747188999,1,237308730791175,[]⟩,⟨83160,1943584253730000,1,1677776676077249,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_218_0 : Correct (atWord R22_218 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_218_1 : Correct (atWord R22_218 1) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_218_2 : Correct (atWord R22_218 2) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_218_3 : Correct (atWord R22_218 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_218_4 : Correct (atWord R22_218 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_218_5 : Correct (atWord R22_218 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_218_6 : Correct (atWord R22_218 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_218_7 : Correct (atWord R22_218 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_218_8 : Correct (atWord R22_218 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_218_9 : Correct (atWord R22_218 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_218_10 : Correct (atWord R22_218 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_218_11 : Correct (atWord R22_218 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_218_12 : Correct (atWord R22_218 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_218_13 : Correct (atWord R22_218 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_218_14 : Correct (atWord R22_218 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_218_15 : Correct (atWord R22_218 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_218_16 : Correct (atWord R22_218 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_218_17 : Correct (atWord R22_218 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_218_18 : Correct (atWord R22_218 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_218_19 : Correct (atWord R22_218 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_218_20 : Correct (atWord R22_218 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_218_21 : Correct (atWord R22_218 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_218_22 : Correct (atWord R22_218 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_218 : wt ((2^6676220345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6676220345 (R22_218.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_218_0 (.step W22_218_1 (.step W22_218_2 (.step W22_218_3 (.step W22_218_4 (.step W22_218_5 (.step W22_218_6 (.step W22_218_7 (.step W22_218_8 (.step W22_218_9 (.step W22_218_10 (.step W22_218_11 (.step W22_218_12 (.step W22_218_13 (.step W22_218_14 (.step W22_218_15 (.step W22_218_16 (.step W22_218_17 (.step W22_218_18 (.step W22_218_19 (.step W22_218_20 (.step W22_218_21 (.step W22_218_22 (.nil _))))))))))))))))))))))))
private def R23_58 : RowInfo := ⟨49308808782358125,1777340345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,25999829062306659,53,35135768676896842,[7491870223777500,8881584767653125,9150261142522500,28592960901945000,42816264132489375,21956542362129375,17437758904005000]⟩,⟨3536379000,70179429997572919,70,34204483629853472,[13174730362075204,37300036703550829,13927975669532704,39898831329388954,37858665812713954,31547561146776454,21189246091920829]⟩,⟨707275800,12857096703397560,3,26863275188193904,[4273689598275834]⟩,⟨235758600,60265168850738170,1,27463595319501540,[]⟩,⟨1178793000,85959778187363959,3,31789596096096122,[5873319802963622,30185223619809872]⟩,⟨196465500,21822538153458438,1,19982396529752922,[]⟩,⟨353637900,97945732976417720,0,8885846717403709,[17359204127407459]⟩,⟨353637900,39615371793343171,3,27912947714863355,[39013861883754605]⟩,⟨1768189500,5162678547674779,139,1684464989544247,[31936833687599872,21790970283989872,39415559212241122,27340068532117372,44229065019296122,31253601557765497,6744111098816122]⟩,⟨196465500,23444416530293459,1,25074860261174802,[]⟩,⟨117879300,18553452420191130,1,30801337436664014,[]⟩,⟨39293100,78331003709270880,1,29176486058700045,[]⟩,⟨1768189500,62401927958044689,21,37323365354975887,[34443874588460887,9093927615808387,44167821933935887,7141881023364637,9502457117188387,41538997496321512,42799783670606512]⟩,⟨1768189500,7921979779281829,77,2473786241961242,[41827264466199992,13722406382754992,15398015947223117,41986296244104992,15434424225915617,8902984733927492,32764583483844992]⟩,⟨353637900,52646440502716590,1,37953988723635094,[41703606905360719]⟩,⟨117879300,66565864059966520,1,33347291342588310,[]⟩,⟨392931000,27241158612677419,0,2767292857243772,[]⟩,⟨130977000,97018712727755848,0,32864836006883187,[]⟩,⟨1746360,17526094917045750,1,26276145640967024,[]⟩,⟨83160,41826217609811249,0,1699917237805500,[]⟩,⟨3960,85754450056275000,0,47276602067165624,[]⟩,⟨11,0,1,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_58_0 : Correct (atWord R23_58 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))









private theorem W23_58_1 : Correct (atWord R23_58 1) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))









private theorem W23_58_2 : Correct (atWord R23_58 2) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_58_3 : Correct (atWord R23_58 3) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_58_4 : Correct (atWord R23_58 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_58_5 : Correct (atWord R23_58 5) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_58_6 : Correct (atWord R23_58 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_58_7 : Correct (atWord R23_58 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_58_8 : Correct (atWord R23_58 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))









private theorem W23_58_9 : Correct (atWord R23_58 9) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_58_10 : Correct (atWord R23_58 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_58_11 : Correct (atWord R23_58 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_58_12 : Correct (atWord R23_58 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))









private theorem W23_58_13 : Correct (atWord R23_58 13) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))









private theorem W23_58_14 : Correct (atWord R23_58 14) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_58_15 : Correct (atWord R23_58 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_58_16 : Correct (atWord R23_58 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_58_17 : Correct (atWord R23_58 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_58_18 : Correct (atWord R23_58 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_58_19 : Correct (atWord R23_58 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_58_20 : Correct (atWord R23_58 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_58_21 : Correct (atWord R23_58 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_58_22 : Correct (atWord R23_58 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_58_23 : Correct (atWord R23_58 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_58 : wt ((2^1777340345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 1777340345 (R23_58.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_58_0 (.step W23_58_1 (.step W23_58_2 (.step W23_58_3 (.step W23_58_4 (.step W23_58_5 (.step W23_58_6 (.step W23_58_7 (.step W23_58_8 (.step W23_58_9 (.step W23_58_10 (.step W23_58_11 (.step W23_58_12 (.step W23_58_13 (.step W23_58_14 (.step W23_58_15 (.step W23_58_16 (.step W23_58_17 (.step W23_58_18 (.step W23_58_19 (.step W23_58_20 (.step W23_58_21 (.step W23_58_22 (.step W23_58_23 (.nil _)))))))))))))))))))))))))
private def R23_62 : RowInfo := ⟨49308808782358125,1899812345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,68524384274195409,181,9233098751889967,[7491870223777500,8881584767653125,9150261142522500,28592960901945000,42816264132489375,21956542362129375,17437758904005000]⟩,⟨3536379000,29640962698242919,78,24654556237222847,[16979852063706454,16910152853590204,26614808269849579,17977618014137704,38907394476822079,9932613724583329,44289119056213954]⟩,⟨707275800,89182269567337560,1,11429330334992029,[37600987233782709]⟩,⟨235758600,90464842063196921,1,27556403165882790,[]⟩,⟨1178793000,58878448613315209,1,9673486303444247,[15302596995298622]⟩,⟨196465500,62323882314235939,0,8075149839038547,[]⟩,⟨353637900,7476644323975221,0,34398723687609334,[]⟩,⟨353637900,57954202238278170,1,26363056680296480,[]⟩,⟨1768189500,92439177284602278,63,4589350581277372,[24428678915356747,4176041040828622,33744999798346747,43414387525349872,48052748290203622,40590070903719247]⟩,⟨196465500,12066174563952209,1,6522571769562927,[]⟩,⟨117879300,6599801806286131,0,24824512129711514,[]⟩,⟨39293100,95240593319934631,0,39775142115438795,[]⟩,⟨1768189500,75654888421287188,14,5360343061273387,[28207187311640887,30727436607277762,1485493383199012,18056083757799637,33279827360064637,5288252699805262]⟩,⟨1768189500,44543955961323078,59,16497051830168117,[39924703615384367,48571752698914367,33709004038243742,3638094119372492,39564464285040617,44364862836203117]⟩,⟨353637900,19235615805466590,1,6241547615161969,[]⟩,⟨117879300,4477414830910271,1,43036430504790810,[]⟩,⟨392931000,46396698105767418,2,29495952615043772,[47077999284241385]⟩,⟨130977000,32591505769892098,0,22089845042020062,[]⟩,⟨1746360,84960276097662000,1,49273929974240774,[]⟩,⟨83160,84703442637948749,0,31713974757501750,[]⟩,⟨3960,21438612514068750,1,2255515787621249,[]⟩,⟨11,0,1,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_62_0 : Correct (atWord R23_62 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))









private theorem W23_62_1 : Correct (atWord R23_62 1) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))









private theorem W23_62_2 : Correct (atWord R23_62 2) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_62_3 : Correct (atWord R23_62 3) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_62_4 : Correct (atWord R23_62 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_62_5 : Correct (atWord R23_62 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_62_6 : Correct (atWord R23_62 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_62_7 : Correct (atWord R23_62 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_62_8 : Correct (atWord R23_62 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W23_62_9 : Correct (atWord R23_62 9) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_62_10 : Correct (atWord R23_62 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_62_11 : Correct (atWord R23_62 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_62_12 : Correct (atWord R23_62 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W23_62_13 : Correct (atWord R23_62 13) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W23_62_14 : Correct (atWord R23_62 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_62_15 : Correct (atWord R23_62 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_62_16 : Correct (atWord R23_62 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_62_17 : Correct (atWord R23_62 17) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_62_18 : Correct (atWord R23_62 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_62_19 : Correct (atWord R23_62 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_62_20 : Correct (atWord R23_62 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_62_21 : Correct (atWord R23_62 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_62_22 : Correct (atWord R23_62 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_62_23 : Correct (atWord R23_62 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_62 : wt ((2^1899812345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 1899812345 (R23_62.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_62_0 (.step W23_62_1 (.step W23_62_2 (.step W23_62_3 (.step W23_62_4 (.step W23_62_5 (.step W23_62_6 (.step W23_62_7 (.step W23_62_8 (.step W23_62_9 (.step W23_62_10 (.step W23_62_11 (.step W23_62_12 (.step W23_62_13 (.step W23_62_14 (.step W23_62_15 (.step W23_62_16 (.step W23_62_17 (.step W23_62_18 (.step W23_62_19 (.step W23_62_20 (.step W23_62_21 (.step W23_62_22 (.step W23_62_23 (.nil _)))))))))))))))))))))))))
private def R23_104 : RowInfo := ⟨49308808782358125,3185768345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,58389767449362909,6709,19172819099321842,[7491870223777500,8881584767653125,9150261142522500,28592960901945000,42816264132489375,21956542362129375,17437758904005000,41769501282856875,46622351722196250,40928944100859375,19787139622222500,4656457207276875]⟩,⟨3536379000,58485641353535418,7817,30501450559241597,[37638878668172704,16130566943987704,10828193600398954,6478725847500829,40271669818626454,577582809353329,2776169369880829,18812122820987704,42051613063885204,31537731222028954,46261520883949579,7199499560177704]⟩,⟨707275800,11613471561888810,2,47680075131508279,[9146101533291459]⟩,⟨235758600,66687471820320671,0,41394053061327165,[]⟩,⟨1178793000,16780809494780209,3,35789614275127997,[20408173328893460,18571113484314710,18556942791562835]⟩,⟨196465500,71678913229465938,1,40622861564942922,[]⟩,⟨353637900,86604614148628971,1,11790732309136834,[9851049355164334]⟩,⟨353637900,27550351763780670,3,6873408940233980,[46763317056588980]⟩,⟨1768189500,56968018397688528,1,14723967406109872,[32419434488782372]⟩,⟨196465500,96261452801022208,1,3599124608553552,[]⟩,⟨117879300,78321705489716131,1,11376655189068389,[]⟩,⟨39293100,13384072811672131,0,13853910621155670,[]⟩,⟨1768189500,77603853195293439,1,47068189225007137,[9886918435982137]⟩,⟨1768189500,92488489401876828,1,16886844784969367,[23163606558930617]⟩,⟨353637900,67180149246020340,3,6631340569963219,[886716066886969]⟩,⟨117879300,87893107158377771,0,33291606634759560,[]⟩,⟨392931000,28856015139711168,1,48595807400305022,[]⟩,⟨130977000,39997571911115848,1,12929710604190687,[]⟩,⟨1746360,27660711741878250,0,16336425293535149,[]⟩,⟨83160,76127997632321249,0,5987639740619250,[]⟩,⟨3960,42877225028137501,1,17262544547469374,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_104_0 : Correct (atWord R23_104 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))














private theorem W23_104_1 : Correct (atWord R23_104 1) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))














private theorem W23_104_2 : Correct (atWord R23_104 2) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_104_3 : Correct (atWord R23_104 3) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_104_4 : Correct (atWord R23_104 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_104_5 : Correct (atWord R23_104 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_104_6 : Correct (atWord R23_104 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_104_7 : Correct (atWord R23_104 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_104_8 : Correct (atWord R23_104 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_104_9 : Correct (atWord R23_104 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_104_10 : Correct (atWord R23_104 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_104_11 : Correct (atWord R23_104 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_104_12 : Correct (atWord R23_104 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_104_13 : Correct (atWord R23_104 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_104_14 : Correct (atWord R23_104 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_104_15 : Correct (atWord R23_104 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_104_16 : Correct (atWord R23_104 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_104_17 : Correct (atWord R23_104 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_104_18 : Correct (atWord R23_104 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_104_19 : Correct (atWord R23_104 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_104_20 : Correct (atWord R23_104 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_104_21 : Correct (atWord R23_104 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_104_22 : Correct (atWord R23_104 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_104_23 : Correct (atWord R23_104 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_104 : wt ((2^3185768345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 3185768345 (R23_104.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_104_0 (.step W23_104_1 (.step W23_104_2 (.step W23_104_3 (.step W23_104_4 (.step W23_104_5 (.step W23_104_6 (.step W23_104_7 (.step W23_104_8 (.step W23_104_9 (.step W23_104_10 (.step W23_104_11 (.step W23_104_12 (.step W23_104_13 (.step W23_104_14 (.step W23_104_15 (.step W23_104_16 (.step W23_104_17 (.step W23_104_18 (.step W23_104_19 (.step W23_104_20 (.step W23_104_21 (.step W23_104_22 (.step W23_104_23 (.nil _)))))))))))))))))))))))))
private def R23_146 : RowInfo := ⟨49308808782358125,4471724345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,35391983116089159,1445,39831845703788092,[2950961560779967,48881219332069342,42319040947446217,8718869520343717,10904782235346217,34120030796239342,7289296822665592,11550166877467,9764416852328092,4262192935358092]⟩,⟨3536379000,70179429997572918,904,34204483629853472,[19542189259558472,24226113668829722,5515305235727222,4358686988120972,26751139905062222,21678126753069722,36952929371323472,249031722512222,11765827014478472,20270269815260972]⟩,⟨707275800,92690406160548810,1,17471121134411404,[]⟩,⟨235758600,8608321554934421,0,1635171671599665,[]⟩,⟨1178793000,38999007918451458,1,8309210961639872,[]⟩,⟨196465500,12430384099675938,1,15286319502861672,[]⟩,⟨353637900,88553578922635221,0,4189769690512459,[]⟩,⟨353637900,44311448820234421,0,30260986228308980,[]⟩,⟨1768189500,94388142058608529,11,46297196745011122,[27040651699742835,34095255485354085,42337603608848460]⟩,⟨196465500,4660108422728459,0,15682706207392302,[]⟩,⟨117879300,51425991608429880,1,47237607030783389,[]⟩,⟨39293100,17282002359684631,0,47960794166265045,[]⟩,⟨1768189500,62401927958044689,5,37323365354975887,[49087305215129190,44715121698824190,45035857493282940]⟩,⟨1768189500,3225902752390579,2,125747728515617,[12708670312657969,30977368315927969,27322913403247969]⟩,⟨353637900,80822902664064090,0,2733411021950719,[]⟩,⟨117879300,38389401898619020,1,19259060261914560,[]⟩,⟨392931000,41329389693351169,1,9811408397580647,[]⟩,⟨130977000,68842250566408348,1,18776604926209437,[]⟩,⟨1746360,17526094917045750,1,26276145640967024,[]⟩,⟨83160,41826217609811249,0,1699917237805500,[]⟩,⟨3960,85754450056275000,0,47276602067165624,[]⟩,⟨11,0,1,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_146_0 : Correct (atWord R23_146 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W23_146_1 : Correct (atWord R23_146 1) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))












private theorem W23_146_2 : Correct (atWord R23_146 2) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_146_3 : Correct (atWord R23_146 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_4 : Correct (atWord R23_146 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_5 : Correct (atWord R23_146 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_6 : Correct (atWord R23_146 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_7 : Correct (atWord R23_146 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_8 : Correct (atWord R23_146 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_146_9 : Correct (atWord R23_146 9) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_146_10 : Correct (atWord R23_146 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_11 : Correct (atWord R23_146 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_12 : Correct (atWord R23_146 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_146_13 : Correct (atWord R23_146 13) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W23_146_14 : Correct (atWord R23_146 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_146_15 : Correct (atWord R23_146 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_16 : Correct (atWord R23_146 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_17 : Correct (atWord R23_146 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_18 : Correct (atWord R23_146 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_19 : Correct (atWord R23_146 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_20 : Correct (atWord R23_146 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_21 : Correct (atWord R23_146 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_22 : Correct (atWord R23_146 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_23 : Correct (atWord R23_146 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_146 : wt ((2^4471724345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 4471724345 (R23_146.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_146_0 (.step W23_146_1 (.step W23_146_2 (.step W23_146_3 (.step W23_146_4 (.step W23_146_5 (.step W23_146_6 (.step W23_146_7 (.step W23_146_8 (.step W23_146_9 (.step W23_146_10 (.step W23_146_11 (.step W23_146_12 (.step W23_146_13 (.step W23_146_14 (.step W23_146_15 (.step W23_146_16 (.step W23_146_17 (.step W23_146_18 (.step W23_146_19 (.step W23_146_20 (.step W23_146_21 (.step W23_146_22 (.step W23_146_23 (.nil _)))))))))))))))))))))))))
private def R23_175 : RowInfo := ⟨49308808782358125,5359646345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,16756167562734159,52,17650770418669342,[31610024523309967,39869577448449967,33001133170768717,26658626225839342,19044030362981842,26945984270968717]⟩,⟨3536379000,59265227263137919,115,37322827268263472,[33379839155002847,20912873553019097,58203868509722,41778810649040972,44876512303320347,31228054145700347]⟩,⟨707275800,32903591521747560,3,26167216340334529,[6156541663353904]⟩,⟨235758600,3522451573241921,0,20530849194822165,[]⟩,⟨1178793000,66692869278616459,7,39307031652977372,[7201616788841585,46404186614051585]⟩,⟨196465500,85247420370404689,1,43119392632598547,[]⟩,⟨353637900,35077697837758970,3,11753609170584334,[49015960528051834]⟩,⟨353637900,14334514439090670,2,10984796534923355,[48424577506813355]⟩,⟨1768189500,26100128691284779,59,22872496318383622,[15454160170289872,5002030873621747,575475501687997,28008285026062372,29583986860334872,48153910383791122]⟩,⟨196465500,54015321128277209,0,42504173811573552,[]⟩,⟨117879300,63379642222334880,0,3905623555377764,[]⟩,⟨39293100,10172921326880880,1,31543086141421920,[]⟩,⟨1768189500,96313915025753438,3,13545995112099637,[21385810602619012,28193782401069637,11815006685432137,17666290802998387,732115634160262,24193211007665887]⟩,⟨1768189500,25406978037509329,96,496979114040617,[7080006781059992,35634338913368117,24140515076336867,39396957330068117,35202495505121867,11213900108820617]⟩,⟨353637900,82994606269385340,3,25257875338680094,[24107239231475719]⟩,⟨117879300,58825689671770271,0,46628094159745185,[]⟩,⟨392931000,8698150905703669,1,34229152780487522,[]⟩,⟨130977000,31589181028974599,0,34451850180002562,[]⟩,⟨1746360,22983196284263251,0,24716973821762024,[]⟩,⟨83160,46113940112624999,0,14563084746246750,[]⟩,⟨3960,47164947530951250,1,30125712055910624,[]⟩,⟨11,0,1,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_175_0 : Correct (atWord R23_175 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W23_175_1 : Correct (atWord R23_175 1) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W23_175_2 : Correct (atWord R23_175 2) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_175_3 : Correct (atWord R23_175 3) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_175_4 : Correct (atWord R23_175 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_175_5 : Correct (atWord R23_175 5) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_175_6 : Correct (atWord R23_175 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_175_7 : Correct (atWord R23_175 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_175_8 : Correct (atWord R23_175 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))








private theorem W23_175_9 : Correct (atWord R23_175 9) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_175_10 : Correct (atWord R23_175 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_175_11 : Correct (atWord R23_175 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_175_12 : Correct (atWord R23_175 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W23_175_13 : Correct (atWord R23_175 13) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W23_175_14 : Correct (atWord R23_175 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_175_15 : Correct (atWord R23_175 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_175_16 : Correct (atWord R23_175 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_175_17 : Correct (atWord R23_175 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_175_18 : Correct (atWord R23_175 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_175_19 : Correct (atWord R23_175 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_175_20 : Correct (atWord R23_175 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_175_21 : Correct (atWord R23_175 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_175_22 : Correct (atWord R23_175 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_175_23 : Correct (atWord R23_175 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_175 : wt ((2^5359646345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 5359646345 (R23_175.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_175_0 (.step W23_175_1 (.step W23_175_2 (.step W23_175_3 (.step W23_175_4 (.step W23_175_5 (.step W23_175_6 (.step W23_175_7 (.step W23_175_8 (.step W23_175_9 (.step W23_175_10 (.step W23_175_11 (.step W23_175_12 (.step W23_175_13 (.step W23_175_14 (.step W23_175_15 (.step W23_175_16 (.step W23_175_17 (.step W23_175_18 (.step W23_175_19 (.step W23_175_20 (.step W23_175_21 (.step W23_175_22 (.step W23_175_23 (.nil _)))))))))))))))))))))))))
private def R23_187 : RowInfo := ⟨49308808782358125,5727062345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,32849048125242909,5,49279684465399342,[45169250879610592,34440318435146842,41047573452023092,18779240068071217,47916551372188717]⟩,⟨3536379000,53418332941119168,36,10816906341778472,[39031836999620972,24421010146230347,46443565489858472,19560612225369722,14082868874021597]⟩,⟨707275800,21766649955997561,1,48468941825748904,[]⟩,⟨235758600,59819691188108170,1,16521550231152165,[]⟩,⟨1178793000,62627885607117709,24,7260482297531747,[43619415708844085,37188367468393460,2259884967015335,5721994839410960]⟩,⟨196465500,52393442751442189,0,37411710080151672,[]⟩,⟨353637900,38084672060511470,1,23976402538994959,[]⟩,⟨353637900,60775560768268170,1,29917597196698355,[]⟩,⟨1768189500,64968054755752278,15,3716956825293622,[7936724613408622,46487138206040497,20009438533921747,37641739480436122,23904146661802372]⟩,⟨196465500,97059600279900959,1,21149088359247927,[]⟩,⟨117879300,27518690380619880,0,35283956416878389,[]⟩,⟨39293100,48038522650430880,1,24749551786314420,[]⟩,⟨1768189500,54606068862019688,39,18418407047115262,[9107332526379637,13771443073423387,40269892385923387,26826425240827762,1316805066362137]⟩,⟨1768189500,92395681555495579,3,12552718358964992,[9947769234240617,17982286531654367,8326058052971867,7962939760738742,13262720620594367]⟩,⟨353637900,47077969719841590,1,24450447075163219,[]⟩,⟨117879300,48356964599965270,0,11379674104146435,[]⟩,⟨392931000,10424376848394918,0,45811572008867522,[]⟩,⟨130977000,14104182770747099,1,36428657307923187,[]⟩,⟨1746360,19475059691052001,0,18675183022342649,[]⟩,⟨83160,50401662615438748,0,27426252254688000,[]⟩,⟨3960,30014057519696251,0,27981850804503749,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_187_0 : Correct (atWord R23_187 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W23_187_1 : Correct (atWord R23_187 1) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W23_187_2 : Correct (atWord R23_187 2) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_187_3 : Correct (atWord R23_187 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_4 : Correct (atWord R23_187 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W23_187_5 : Correct (atWord R23_187 5) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_187_6 : Correct (atWord R23_187 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_7 : Correct (atWord R23_187 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_8 : Correct (atWord R23_187 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W23_187_9 : Correct (atWord R23_187 9) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_187_10 : Correct (atWord R23_187 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_11 : Correct (atWord R23_187 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_12 : Correct (atWord R23_187 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W23_187_13 : Correct (atWord R23_187 13) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W23_187_14 : Correct (atWord R23_187 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_187_15 : Correct (atWord R23_187 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_16 : Correct (atWord R23_187 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_17 : Correct (atWord R23_187 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_18 : Correct (atWord R23_187 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_19 : Correct (atWord R23_187 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_20 : Correct (atWord R23_187 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_21 : Correct (atWord R23_187 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_22 : Correct (atWord R23_187 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_23 : Correct (atWord R23_187 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_187 : wt ((2^5727062345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 5727062345 (R23_187.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_187_0 (.step W23_187_1 (.step W23_187_2 (.step W23_187_3 (.step W23_187_4 (.step W23_187_5 (.step W23_187_6 (.step W23_187_7 (.step W23_187_8 (.step W23_187_9 (.step W23_187_10 (.step W23_187_11 (.step W23_187_12 (.step W23_187_13 (.step W23_187_14 (.step W23_187_15 (.step W23_187_16 (.step W23_187_17 (.step W23_187_18 (.step W23_187_19 (.step W23_187_20 (.step W23_187_21 (.step W23_187_22 (.step W23_187_23 (.nil _)))))))))))))))))))))))))
private def R23_213 : RowInfo := ⟨49308808782358125,6523130345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,41276000576660409,2,38486131931259967,[42032345671924342,40185124126146217]⟩,⟨3536379000,21455310647416669,0,26993313966030347,[33769632109804097,4151776496565347]⟩,⟨707275800,71957133278977560,6,15679929699253279,[25070780755852654,36195720675393904]⟩,⟨235758600,43875303179809420,1,21412523735444040,[]⟩,⟨1178793000,55964282236943958,5,1784819361037997,[4657537015369247,30807036190564247]⟩,⟨196465500,2648437091092188,0,31833958512638547,[]⟩,⟨353637900,41741301207932721,1,17229272107078084,[]⟩,⟨353637900,8469058547795670,1,23059097349123980,[]⟩,⟨1768189500,6257811134973528,1,42965395059924247,[20233764258924247,41327021947242997]⟩,⟨196465500,98136171297923459,1,2392622605597302,[]⟩,⟨117879300,48437578954953630,1,45743400704045264,[]⟩,⟨39293100,87203433823318381,1,29324978612910045,[]⟩,⟨1768189500,76434474330889688,1,12181719770295262,[30740841517849012,20397923305044637]⟩,⟨1768189500,32441812793208078,4,23309147754551867,[2940776832456242,14037953060451242]⟩,⟨353637900,61444624339659090,0,44496941893513219,[]⟩,⟨117879300,11382318601675270,1,40057298635952685,[]⟩,⟨392931000,19166875977508668,1,20168764053728147,[]⟩,⟨130977000,39106616585855848,0,40354429209850062,[]⟩,⟨1746360,39744293340717000,1,48104551109837024,[]⟩,⟨83160,97566610146389999,1,20994668500467375,[]⟩,⟨3960,81466727553461251,1,34413434558724374,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_213_0 : Correct (atWord R23_213 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_213_1 : Correct (atWord R23_213 1) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W23_213_2 : Correct (atWord R23_213 2) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W23_213_3 : Correct (atWord R23_213 3) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_213_4 : Correct (atWord R23_213 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_213_5 : Correct (atWord R23_213 5) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_213_6 : Correct (atWord R23_213 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_213_7 : Correct (atWord R23_213 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_213_8 : Correct (atWord R23_213 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_213_9 : Correct (atWord R23_213 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_213_10 : Correct (atWord R23_213 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_213_11 : Correct (atWord R23_213 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_213_12 : Correct (atWord R23_213 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_213_13 : Correct (atWord R23_213 13) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W23_213_14 : Correct (atWord R23_213 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_213_15 : Correct (atWord R23_213 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_213_16 : Correct (atWord R23_213 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_213_17 : Correct (atWord R23_213 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_213_18 : Correct (atWord R23_213 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_213_19 : Correct (atWord R23_213 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_213_20 : Correct (atWord R23_213 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_213_21 : Correct (atWord R23_213 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_213_22 : Correct (atWord R23_213 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_213_23 : Correct (atWord R23_213 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_213 : wt ((2^6523130345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 6523130345 (R23_213.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_213_0 (.step W23_213_1 (.step W23_213_2 (.step W23_213_3 (.step W23_213_4 (.step W23_213_5 (.step W23_213_6 (.step W23_213_7 (.step W23_213_8 (.step W23_213_9 (.step W23_213_10 (.step W23_213_11 (.step W23_213_12 (.step W23_213_13 (.step W23_213_14 (.step W23_213_15 (.step W23_213_16 (.step W23_213_17 (.step W23_213_18 (.step W23_213_19 (.step W23_213_20 (.step W23_213_21 (.step W23_213_22 (.step W23_213_23 (.nil _)))))))))))))))))))))))))
private def R24_46 : RowInfo := ⟨147926426347074375,1409924345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,271458021171436613,3,97836749692069342,[106109487788493750,107499202332369375,9150261142522500,127210578466661250,92125072914847500]⟩,⟨10609137000,131156194009947285,37,40080863101893583,[93141284033344556,44263526195892056,67695908038933931,9716018399008931,44690025425923931]⟩,⟨10609137000,144835590145334151,35,25314532086939048,[16040544626469892,65869861098872392,74649373029409267,118405149215591767,95123742650141767]⟩,⟨424365480,163866984512560541,2,40181897443806725,[9907778904079850]⟩,⟨1178793000,251738017099819753,5,98886459936630077,[107613157513383827,112598303113323827,53391065516529452]⟩,⟨3536379000,33638349363551154,0,120333585972351468,[22552829567348001,30656508229451751,103815768542361126,129390120398869251,98730803668601751]⟩,⟨757795500,85106144306784851,1,141135643690955878,[]⟩,⟨212182740,99226690632408110,0,51428140003737400,[]⟩,⟨5304568500,213327439366485573,9,35114331156510207,[40789614646184680,110325731486883430,100807943355789055,101537609855335930,1040049787314055]⟩,⟨5304568500,26708004786564815,21,43047040425238973,[92105494535533411,67575515594675911,36446439315007786,85835921097905911,65938344484100911]⟩,⟨1768189500,12123156728921550,25,65636855158890443,[76453175711356157,143172086449746782,63161592112669907,53332856821563032,22913786015599907]⟩,⟨70727580,36661352680681140,1,94262001464593950,[]⟩,⟨5304568500,245336144953635652,24,103418348241867352,[44047455744645570,81236458381881195,123783417818799945,29865556959216195,66405635498754945]⟩,⟨757795500,7561188075484004,0,118741508911955818,[]⟩,⟨5304568500,87889689650503251,46,76918129685719653,[19413312204425752,113732811259972627,63259148252822002,23785008401418877,127175795733641377]⟩,⟨212182740,68176560760687450,1,133245238821158000,[]⟩,⟨3536379000,106015503854781162,33,124284790093247642,[110764069781598725,5568810758197475,131019325611363725,41894061996269975,144770168701970600]⟩,⟨1178793000,183681802506805235,12,81421786565207658,[142631440114551408,28487174812650783,46857958983799533]⟩,⟨392931000,71563165594047450,1,125841241501825598,[]⟩,⟨5239080,136881430753756498,1,107356434666040800,[]⟩,⟨249480,187106625728426250,0,141097903184865374,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_46_0 : Correct (atWord R24_46 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W24_46_1 : Correct (atWord R24_46 1) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W24_46_2 : Correct (atWord R24_46 2) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W24_46_3 : Correct (atWord R24_46 3) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_46_4 : Correct (atWord R24_46 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))





private theorem W24_46_5 : Correct (atWord R24_46 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W24_46_6 : Correct (atWord R24_46 6) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_46_7 : Correct (atWord R24_46 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_46_8 : Correct (atWord R24_46 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W24_46_9 : Correct (atWord R24_46 9) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W24_46_10 : Correct (atWord R24_46 10) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W24_46_11 : Correct (atWord R24_46 11) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_46_12 : Correct (atWord R24_46 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W24_46_13 : Correct (atWord R24_46 13) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_46_14 : Correct (atWord R24_46 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W24_46_15 : Correct (atWord R24_46 15) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_46_16 : Correct (atWord R24_46 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W24_46_17 : Correct (atWord R24_46 17) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_46_18 : Correct (atWord R24_46 18) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_46_19 : Correct (atWord R24_46 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_46_20 : Correct (atWord R24_46 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_46_21 : Correct (atWord R24_46 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_46_22 : Correct (atWord R24_46 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_46_23 : Correct (atWord R24_46 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_46_24 : Correct (atWord R24_46 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_46 : wt ((2^1409924345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 1409924345 (R24_46.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_46_0 (.step W24_46_1 (.step W24_46_2 (.step W24_46_3 (.step W24_46_4 (.step W24_46_5 (.step W24_46_6 (.step W24_46_7 (.step W24_46_8 (.step W24_46_9 (.step W24_46_10 (.step W24_46_11 (.step W24_46_12 (.step W24_46_13 (.step W24_46_14 (.step W24_46_15 (.step W24_46_16 (.step W24_46_17 (.step W24_46_18 (.step W24_46_19 (.step W24_46_20 (.step W24_46_21 (.step W24_46_22 (.step W24_46_23 (.step W24_46_24 (.nil _))))))))))))))))))))))))))
private def R24_116 : RowInfo := ⟨147926426347074375,3553184345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,160237098068146612,1219,61521039403086217,[106109487788493750,107499202332369375,9150261142522500,127210578466661250,92125072914847500,120574159926845625,116055376468721250,41769501282856875,95931160504554375,139546561665575625,69095948404580625,4656457207276875,18343662823550625,143204394605745000]⟩,⟨10609137000,131805848934616035,24183,21110939301566083,[35386961230292681,29386428420977681,82832867783715806,16277533138163306,74834013930553931,63171335378826431,39751468712627681,128902682508227681,86160230711980181,40598610123368306,29507329600752056,105382659203496431,88145495966074556,61426280970057056]⟩,⟨10609137000,226172386713861650,11570,46688179108540923,[117126850904927392,74770133566834267,4226779195316767,7249191604768642,59002928838559267,132321326128794892,119122035435641767,125769374042768017,108944868418564267,11018025138859267,44581399786003642,95685201672613642,146746706769276142,42872177655137392]⟩,⟨424365480,99161354015553041,0,65713335983288600,[]⟩,⟨1178793000,159746879766724753,5,33596140007420702,[55186005092615702,98760653217879452,7395496849981952,9645721241053202]⟩,⟨3536379000,290901699532376155,5504,4565078396380218,[107118972454785843,42105762506361468,95742565529612718,63417553504221468,71222610889483968,46292465925707718,6712470800577093,97803163751472093,18897490685575218,93442909695051468,138446674290353343,24139036862942718,49696118019589593,34632781905025218]⟩,⟨757795500,229979192507916101,1,52782573936005878,[107151222483877452,106623099815246202]⟩,⟨212182740,216814231997451861,0,20179738127170525,[]⟩,⟨5304568500,6217449382088072,28109,47327843740282707,[142460610356844055,94084358370164680,75991125233442805,100303265498465305,119861935509228430,141302677145924680,8019076121710930,108036535217523430,32969892162376555,50740699999143430,74877264418494055,22506738126667180,50874515805642805,3855914049149680]⟩,⟨5304568500,267600050853737315,1201,79882474653957098,[24996140817251536,11185468133428411,61523119407221536,108768739938712786,131748388353045286,112337914375033411,143178733084991536,5813367064093411,124991594328322786,142560319266469036,11067742389667786,108151543741588411,123015442735914661,131706283817447161]⟩,⟨1768189500,290045533502212801,1,56671617198461693,[]⟩,⟨70727580,146582965934633641,0,20591133007157700,[]⟩,⟨5304568500,254951037838733153,19723,88931043421754227,[47555592337856820,78313011220871820,101565219395128695,97689531094633695,108503274617289945,18583973023980570,54502852580904945,57181371400956195,80361553059401820,110094718869613695,110115177492998070,93227468324104320,99743034277614945,37464378848824320]⟩,⟨757795500,79932746683582754,4,135632536953343318,[60764004448804076,78525178617907826]⟩,⟨5304568500,97894375490402001,26494,139804726393654653,[8434143977523877,10567609222575127,28697506260444502,96416428979385127,126915933763773877,31763501533410127,25525388074325752,13397344168738252,119155369372310752,98392320252365752,107982216672735127,69675105806452627,142877286319157002,4787049676563877]⟩,⟨212182740,164455420596596201,1,14163491129376125,[]⟩,⟨3536379000,175008856854602412,20129,62307710279848892,[109295874320063267,68351187834462017,82022700835108892,129910179195602642,23147484406453892,9883395879891392,1787716777652642,126382242506052017,34524511137400142,109745313093597017,7969846459107017,106837833030087017,127966206730793267,88119638741667017]⟩,⟨1178793000,253844534371030234,21,103639984988878908,[74807465979133908,134315962041190158,81939324915912033,26044903694447658]⟩,⟨392931000,132370866543042450,3,66202919417234348,[54039984616638098]⟩,⟨5239080,150913977126601498,0,82214789081360175,[]⟩,⟨249480,212832960745308750,0,70350481888438499,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_116_0 : Correct (atWord R24_116 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))
















private theorem W24_116_1 : Correct (atWord R24_116 1) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
















private theorem W24_116_2 : Correct (atWord R24_116 2) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
















private theorem W24_116_3 : Correct (atWord R24_116 3) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_116_4 : Correct (atWord R24_116 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_116_5 : Correct (atWord R24_116 5) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
















private theorem W24_116_6 : Correct (atWord R24_116 6) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_116_7 : Correct (atWord R24_116 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_116_8 : Correct (atWord R24_116 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))
















private theorem W24_116_9 : Correct (atWord R24_116 9) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
















private theorem W24_116_10 : Correct (atWord R24_116 10) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_116_11 : Correct (atWord R24_116 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_116_12 : Correct (atWord R24_116 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))
















private theorem W24_116_13 : Correct (atWord R24_116 13) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_116_14 : Correct (atWord R24_116 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
















private theorem W24_116_15 : Correct (atWord R24_116 15) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_116_16 : Correct (atWord R24_116 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))
















private theorem W24_116_17 : Correct (atWord R24_116 17) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_116_18 : Correct (atWord R24_116 18) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_116_19 : Correct (atWord R24_116 19) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_116_20 : Correct (atWord R24_116 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_116_21 : Correct (atWord R24_116 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_116_22 : Correct (atWord R24_116 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_116_23 : Correct (atWord R24_116 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_116_24 : Correct (atWord R24_116 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_116 : wt ((2^3553184345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 3553184345 (R24_116.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_116_0 (.step W24_116_1 (.step W24_116_2 (.step W24_116_3 (.step W24_116_4 (.step W24_116_5 (.step W24_116_6 (.step W24_116_7 (.step W24_116_8 (.step W24_116_9 (.step W24_116_10 (.step W24_116_11 (.step W24_116_12 (.step W24_116_13 (.step W24_116_14 (.step W24_116_15 (.step W24_116_16 (.step W24_116_17 (.step W24_116_18 (.step W24_116_19 (.step W24_116_20 (.step W24_116_21 (.step W24_116_22 (.step W24_116_23 (.step W24_116_24 (.nil _))))))))))))))))))))))))))
private def R24_192 : RowInfo := ⟨147926426347074375,5880152345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,67781921503145362,10732739,73177704908571217,[106109487788493750,107499202332369375,9150261142522500,127210578466661250,92125072914847500,120574159926845625,116055376468721250,41769501282856875,95931160504554375,139546561665575625,69095948404580625,4656457207276875,18343662823550625,143204394605745000,78065574648311250,95945072845936875,146838584541371250,133558369515821250,64077752607433125,4002189055837500,19752327246526875,17815471054445625,112567438756245000]⟩,⟨10609137000,77383327816651035,3323334,122531353826996083,[137698331080982681,77182469307321431,100921117043421431,15683562921323306,109766887308456431,42670082113208306,71315417266890806,112382885852365181,59227393692141431,52867807414969556,103029705503978306,52723487166775181,23235688207028306,51338068068415181,12886216424130806,107410767573531431,63055079014680806,103359477921499556,42947652554728931,74713251354244556,80491141949768306,145716925658100806,25929249372529556]⟩,⟨10609137000,225541293358469151,5310462,27077881168182798,[127280029299036142,13869624771458017,54194523686981767,101012958803745517,101007760110713017,47225811781826767,103548878812868017,135616286543818642,75302024105361142,1876452270306142,73723063549716142,119926611147396142,15405042570531142,1266420122423017,24643671289665517,39632906141066767,90428086123956142,119240079373343017,117345328541179267,35684848361618017,142962964479263017,135653179197274267,60182155919466142]⟩,⟨424365480,179959865075069291,1,22502002708178600,[]⟩,⟨1178793000,117203762985559752,19,147387840455471327,[26036657010091520,108542193394248395,90426636094209020,17794853326227770]⟩,⟨3536379000,263337769157144904,19,48667366996750218,[28102372045789593,122041160594532093,81960600341997093,106601044425417093]⟩,⟨757795500,25263644960154850,0,117645977771861503,[]⟩,⟨212182740,228712197903528110,1,141897228656179900,[]⟩,⟨5304568500,94848942676181823,379665,143096260421094582,[39308896885668957,76079168219343957,87381867424957707,129625251220125207,88464689809035207,51541059605891457,114203388894255207,143614734292944582,10729285034823957,40964668523814582,95399874033753957,95099399099310207,11050864000712082,2335401901247082,24499302948350832,117893371031972082,131643384169712082,54930268587174582]⟩,⟨5304568500,265261293124929814,330201,59418344526891473,[114641592144870848,6890447738395223,83979004588954598,77954459316274598,12279356296553348,49248126712885223,109102203585165848,8662442306488973,87777350610424598,53634875381378348,84986962834369598,37431422927123348,45207388043108348,119236705487745848,54758184750118973,80079476814002723,43480939971064598,94368791924382098]⟩,⟨1768189500,202954650458047801,28,13126175676379193,[6415117302180443,60997641051326693,131674896654566693,25412393558263568]⟩,⟨70727580,57543118116462391,1,33955462886057700,[]⟩,⟨5304568500,286338651484871902,70393,85330098982161727,[140310596866217977,109746774429357352,1901964887856727,42582542848874227,90426582730424227,125316806754422977,19552189572944227,147784173407686102,143318934827727352,131970630628489852,146401066947325477,75650260514487352,52474849899124852,67680416236748602,58084484003704852,76023379790886727,90411055696401727,31341543207257977]⟩,⟨757795500,78020905048129005,0,115381864872954568,[]⟩,⟨5304568500,48483478077024500,223900,31488688882097778,[113834356409029653,107034713604019653,36955867812435903,111386834588535903,146101109205377778,116434650856095903,56397033992805903,39708054539980278,106368901957890903,7129503485610903,112209637652063403,31034819966597778,33433165008499653,66992415695907153,32809030562880903,93187204618139028,79506148745224653,23170541490794028]⟩,⟨212182740,233337404180759950,0,35741315413016750,[]⟩,⟨3536379000,247343292324148663,13,8432755455533267,[143625496696487642,92574035739968267,118189918569882017,138513466555144517]⟩,⟨1178793000,10279622328077734,23,1152280230064533,[11645628111726831,25406065357364331,6339161400081831,22612767414846831]⟩,⟨392931000,150245657756071201,1,42982396252645598,[105338780281126367]⟩,⟨5239080,31637332957418998,1,74029137030533925,[]⟩,⟨249480,264285630779073750,1,76782065642659124,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_192_0 : Correct (atWord R24_192 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

























private theorem W24_192_1 : Correct (atWord R24_192 1) := valid_of_gate _ 24 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))

























private theorem W24_192_2 : Correct (atWord R24_192 2) := valid_of_gate _ 24 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))

























private theorem W24_192_3 : Correct (atWord R24_192 3) := valid_of_gate _ 24 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_192_4 : Correct (atWord R24_192 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_192_5 : Correct (atWord R24_192 5) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_192_6 : Correct (atWord R24_192 6) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_192_7 : Correct (atWord R24_192 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_192_8 : Correct (atWord R24_192 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




















private theorem W24_192_9 : Correct (atWord R24_192 9) := valid_of_gate _ 19 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




















private theorem W24_192_10 : Correct (atWord R24_192 10) := valid_of_gate _ 19 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_192_11 : Correct (atWord R24_192 11) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_192_12 : Correct (atWord R24_192 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




















private theorem W24_192_13 : Correct (atWord R24_192 13) := valid_of_gate _ 19 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_192_14 : Correct (atWord R24_192 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




















private theorem W24_192_15 : Correct (atWord R24_192 15) := valid_of_gate _ 19 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_192_16 : Correct (atWord R24_192 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_192_17 : Correct (atWord R24_192 17) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_192_18 : Correct (atWord R24_192 18) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_192_19 : Correct (atWord R24_192 19) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_192_20 : Correct (atWord R24_192 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_192_21 : Correct (atWord R24_192 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_192_22 : Correct (atWord R24_192 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_192_23 : Correct (atWord R24_192 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_192_24 : Correct (atWord R24_192 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_192 : wt ((2^5880152345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 5880152345 (R24_192.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_192_0 (.step W24_192_1 (.step W24_192_2 (.step W24_192_3 (.step W24_192_4 (.step W24_192_5 (.step W24_192_6 (.step W24_192_7 (.step W24_192_8 (.step W24_192_9 (.step W24_192_10 (.step W24_192_11 (.step W24_192_12 (.step W24_192_13 (.step W24_192_14 (.step W24_192_15 (.step W24_192_16 (.step W24_192_17 (.step W24_192_18 (.step W24_192_19 (.step W24_192_20 (.step W24_192_21 (.step W24_192_22 (.step W24_192_23 (.step W24_192_24 (.nil _))))))))))))))))))))))))))
private def R24_226 : RowInfo := ⟨147926426347074375,6921164345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,24050864288300362,144950467,141354348860237467,[106109487788493750,107499202332369375,9150261142522500,127210578466661250,92125072914847500,120574159926845625,116055376468721250,41769501282856875,95931160504554375,139546561665575625,69095948404580625,4656457207276875,18343662823550625,143204394605745000,78065574648311250,95945072845936875,146838584541371250,133558369515821250,64077752607433125,4002189055837500,19752327246526875,17815471054445625,112567438756245000,120177121303614375,66975744686915625,147323536911148125,121457072039428125]⟩,⟨10609137000,9707846235443534,101547274,107988364299054208,[129308501768117681,52866813555433931,14739750893792681,110199073675988306,98314399065010181,143004644835977681,133673009250452681,4456641295609556,18067113822057056,134520150661193306,52987714735208306,37289542313573306,34140610156825181,84906666104513306,100357611638458931,131178857031769556,135213179576102681,10746528017650181,118168412046732056,5376509322812681,7172943308580806,130895512591015181,130245268705054556,94371740158120181,142137717745195181,109615307859810806,52235651021728931]⟩,⟨10609137000,104074384014689150,110693826,133565604106029048,[27901387393993642,126426980862638017,91104204192804892,65950154440909267,110659776134363017,71272324779208642,29896571924708017,29499794991497392,47895867068978017,69718987974999892,96238247081807392,34636200323027392,57521243258342392,94529024950941142,3669098007503017,126770193108422392,22901097096958642,59676003565856767,88714107932563642,64631615647929892,76967304917556142,87727207325996767,31244669417792392,62020555551257392,15020025213431767,32750011977763642,108797892653378017]⟩,⟨424365480,155514278338248041,0,93889798144636100,[]⟩,⟨1178793000,230188035170093503,0,68816717709105077,[]⟩,⟨3536379000,248637006290354904,1,131359158122443968,[]⟩,⟨757795500,93792958728069851,3,132615883393157128,[118263366027335878,68071688488929628]⟩,⟨212182740,221510309024343110,1,22527776640616150,[]⟩,⟨5304568500,81354681812348072,21570,84896459955412707,[50631454144181457,112821794601680832,80634736993040832,147379392232858332,144502067454033957,102678182961960207,9757438576796457,128904690641516457,145476997195760832,39424058273885832,93552997890767082,120510187438496457,125278761326754582,51941195792025207]⟩,⟨5304568500,267600050853737315,13849,79882474653957098,[122242554763495223,123828334178770223,85148383453358348,27671168146913348,103490907720045848,121164926873715848,123134749958010848,144895080009525848,146830983262813973,29077919228899598,105451092961435223,45032385545747723,14218848136408973,120406084352149598]⟩,⟨1768189500,8280911888737800,1,63715732738798568,[]⟩,⟨70727580,62053579450591140,1,126252866112210825,[]⟩,⟨5304568500,62411879736191903,31974,140587890717557977,[126352296770477977,43110740727619852,37865005360591102,118666415312222977,145990640358878602,84100842176509852,12025473231424852,100442890968610477,89239802741372977,85854411761646727,131217703279352977,118044884741442352,147853473625135477,33202301306114227]⟩,⟨757795500,197334672355864004,2,46407073442409568,[141269533039458943,23041022385262693]⟩,⟨5304568500,144855145759314500,15096,15358685181036528,[119449231115095278,100398952587760278,85141701653580903,14096369227071528,126602180680677153,126030982171917153,139190913749519028,116682882328589028,109533649519491528,70628631979662153,131300211652686528,8473232511315903,19753288451903403,2472400891662153]⟩,⟨212182740,108102496273901200,1,133913455315103000,[]⟩,⟨3536379000,90479470370559912,0,20043017037827642,[]⟩,⟨1178793000,84785761402945235,0,19110598504836408,[]⟩,⟨392931000,5576786816978701,1,2805879554202473,[]⟩,⟨5239080,150913977126601498,1,82214789081360175,[]⟩,⟨249480,212832960745308750,0,70350481888438499,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_226_0 : Correct (atWord R24_226 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





























private theorem W24_226_1 : Correct (atWord R24_226 1) := valid_of_gate _ 28 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





























private theorem W24_226_2 : Correct (atWord R24_226 2) := valid_of_gate _ 28 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





























private theorem W24_226_3 : Correct (atWord R24_226 3) := valid_of_gate _ 28 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_226_4 : Correct (atWord R24_226 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_226_5 : Correct (atWord R24_226 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_226_6 : Correct (atWord R24_226 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W24_226_7 : Correct (atWord R24_226 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_226_8 : Correct (atWord R24_226 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))
















private theorem W24_226_9 : Correct (atWord R24_226 9) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
















private theorem W24_226_10 : Correct (atWord R24_226 10) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_226_11 : Correct (atWord R24_226 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_226_12 : Correct (atWord R24_226 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))
















private theorem W24_226_13 : Correct (atWord R24_226 13) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_226_14 : Correct (atWord R24_226 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
















private theorem W24_226_15 : Correct (atWord R24_226 15) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_226_16 : Correct (atWord R24_226 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_226_17 : Correct (atWord R24_226 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_226_18 : Correct (atWord R24_226 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_226_19 : Correct (atWord R24_226 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_226_20 : Correct (atWord R24_226 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_226_21 : Correct (atWord R24_226 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_226_22 : Correct (atWord R24_226 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_226_23 : Correct (atWord R24_226 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_226_24 : Correct (atWord R24_226 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_226 : wt ((2^6921164345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 6921164345 (R24_226.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_226_0 (.step W24_226_1 (.step W24_226_2 (.step W24_226_3 (.step W24_226_4 (.step W24_226_5 (.step W24_226_6 (.step W24_226_7 (.step W24_226_8 (.step W24_226_9 (.step W24_226_10 (.step W24_226_11 (.step W24_226_12 (.step W24_226_13 (.step W24_226_14 (.step W24_226_15 (.step W24_226_16 (.step W24_226_17 (.step W24_226_18 (.step W24_226_19 (.step W24_226_20 (.step W24_226_21 (.step W24_226_22 (.step W24_226_23 (.step W24_226_24 (.nil _))))))))))))))))))))))))))
private def R24_256 : RowInfo := ⟨147926426347074375,7839704345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,195058602030391612,3231958211,21047537596223092,[106109487788493750,107499202332369375,9150261142522500,127210578466661250,92125072914847500,120574159926845625,116055376468721250,41769501282856875,95931160504554375,139546561665575625,69095948404580625,4656457207276875,18343662823550625,143204394605745000,78065574648311250,95945072845936875,146838584541371250,133558369515821250,64077752607433125,4002189055837500,19752327246526875,17815471054445625,112567438756245000,120177121303614375,66975744686915625,147323536911148125,121457072039428125,4047013195665000,88014546901503750,88739651282782500,31296108097443750]⟩,⟨10609137000,120241991275512284,4215215917,92508015522661708,[9920488183277681,121832324201340806,35927782222632056,93716400158678306,32216650872283931,54855752343066431,85032416962039556,137737989483722681,84276231430440806,105174309635442056,96226890364232681,129224994938839556,81973774181721431,63830004191331431,147271977984180806,43948762218032681,4799593841170181,25502975592268931,82390987266760181,29320933689175181,41224142145861431,5075915251954556,31989601741225181,57675517698973931,99928709211002681,114264980963511431,28402596071023931,16605664876472681,47602268009173931,52771047777998306,15236972219265806]⟩,⟨10609137000,131582629682091651,4096392724,57277554380641548,[4151859505031767,34686424714772392,133508109204398017,3611124026623642,51077138757600517,62223559757036767,109052384103276142,98548832699147392,128889274605894892,123148465136685517,88108279738809892,32019019055076142,8045380352498017,73535890099502392,110388840561302392,109452248973681142,98381718558829267,12037736018361142,52101412535160517,82227983321814892,3602702353178017,121861933225020517,113156874633883642,33677039266423642,36291583604014267,76072714668531142,112612295139647392,13972271846771767,143533349296793017,33252130338855517,53495652452856142]⟩,⟨424365480,201287108173480540,0,71755126782707975,[]⟩,⟨1178793000,207301620252477253,7,5920840216531952,[18324324975809645,109099040472535895,94658673889194020]⟩,⟨3536379000,59364684380433654,2,49586164675924593,[90376803702765501,72754147347986751,68734402610248626]⟩,⟨757795500,159556598673823601,1,126908200840710253,[55698552450112452]⟩,⟨212182740,181862797050273111,0,34861939424684275,[]⟩,⟨5304568500,235155844835355573,817,78186452662048332,[29220683984027082,68441082462167082,9608892157470207,80947535793159582,112984522822961457,70241840651713332,59094089713068957,913389697134582,119472238639734582,108055460672820207,23445950734370832]⟩,⟨5304568500,3320427498489814,3801,134258591848731473,[2965910594312723,75299111306014598,100934998122808973,88478869095908348,3509014813525223,130519957788945848,16721273297269598,134955359662093973,130459679161161473,141338290211659598,11900783809135223]⟩,⟨1768189500,254184581660497801,9,38741141277604193,[135506808363745532,118615130297268032,83625722239735532]⟩,⟨70727580,31983837223066140,0,53333741210462700,[]⟩,⟨5304568500,261317656100486903,2025,21366931256204227,[19075707138391102,56196647067376102,137317893542738602,75705663222342352,56171206631104852,22764136503141727,78401644963294852,42781376011939852,124376853381314227,145798999739296102,54261437060020477]⟩,⟨757795500,263265366425104005,3,137256674265015193,[104680677356411576]⟩,⟨5304568500,53587909627993251,1591,72630407182905903,[51764468749249653,59359322917971528,39508083587920278,81474865699859028,46973048485564653,112555282877359653,7190313841467153,30622166379255903,76763198962272153,28670204630699028,19513160686470903]⟩,⟨212182740,292697302726207451,1,26831762160416750,[]⟩,⟨3536379000,158637552752949913,8,66985225737463892,[17213760629298725,34218592936089350,82490102738608100]⟩,⟨1178793000,34001307863125235,13,103055295556677033,[59172526243564956,31587067926355581,142070636732659956]⟩,⟨392931000,279712603457914951,1,24105280298699348,[]⟩,⟨5239080,230431739906056499,0,38363081666219550,[]⟩,⟨249480,109927620677778751,1,57487314379997249,[]⟩,⟨3960,98617617564716249,0,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_256_0 : Correct (atWord R24_256 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

































private theorem W24_256_1 : Correct (atWord R24_256 1) := valid_of_gate _ 32 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))

































private theorem W24_256_2 : Correct (atWord R24_256 2) := valid_of_gate _ 32 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))

































private theorem W24_256_3 : Correct (atWord R24_256 3) := valid_of_gate _ 32 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_256_4 : Correct (atWord R24_256 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W24_256_5 : Correct (atWord R24_256 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_256_6 : Correct (atWord R24_256 6) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_256_7 : Correct (atWord R24_256 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_256_8 : Correct (atWord R24_256 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W24_256_9 : Correct (atWord R24_256 9) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))













private theorem W24_256_10 : Correct (atWord R24_256 10) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_256_11 : Correct (atWord R24_256 11) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_256_12 : Correct (atWord R24_256 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W24_256_13 : Correct (atWord R24_256 13) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_256_14 : Correct (atWord R24_256 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))













private theorem W24_256_15 : Correct (atWord R24_256 15) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_256_16 : Correct (atWord R24_256 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W24_256_17 : Correct (atWord R24_256 17) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_256_18 : Correct (atWord R24_256 18) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_256_19 : Correct (atWord R24_256 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_256_20 : Correct (atWord R24_256 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_256_21 : Correct (atWord R24_256 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_256_22 : Correct (atWord R24_256 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_256_23 : Correct (atWord R24_256 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_256_24 : Correct (atWord R24_256 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_256 : wt ((2^7839704345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 7839704345 (R24_256.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_256_0 (.step W24_256_1 (.step W24_256_2 (.step W24_256_3 (.step W24_256_4 (.step W24_256_5 (.step W24_256_6 (.step W24_256_7 (.step W24_256_8 (.step W24_256_9 (.step W24_256_10 (.step W24_256_11 (.step W24_256_12 (.step W24_256_13 (.step W24_256_14 (.step W24_256_15 (.step W24_256_16 (.step W24_256_17 (.step W24_256_18 (.step W24_256_19 (.step W24_256_20 (.step W24_256_21 (.step W24_256_22 (.step W24_256_23 (.step W24_256_24 (.nil _))))))))))))))))))))))))))
private def R24_264 : RowInfo := ⟨147926426347074375,8084648345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,164339204878197863,5379441859,115024762841876842,[106109487788493750,107499202332369375,9150261142522500,127210578466661250,92125072914847500,120574159926845625,116055376468721250,41769501282856875,95931160504554375,139546561665575625,69095948404580625,4656457207276875,18343662823550625,143204394605745000,78065574648311250,95945072845936875,146838584541371250,133558369515821250,64077752607433125,4002189055837500,19752327246526875,17815471054445625,112567438756245000,120177121303614375,66975744686915625,147323536911148125,121457072039428125,4047013195665000,88014546901503750,88739651282782500,31296108097443750,111694990439505000]⟩,⟨10609137000,21086088201784784,5838404933,126540652790666083,[90422014134373931,102491169015488306,26999667400755806,45586251025362056,70759749474417056,71653972538072681,114081272879370806,111965250543649556,56053365345902681,147086333061214556,109043653949483306,68844210083198306,27412041294184556,83078351530802681,106185944391201431,47271283118481431,49774276197523931,61595947049937056,21397670625002681,29274529765984556,90180281111970806,130598527482595181,147711705394005806,10157900351773931,83956478848789556,101355409531879556,38769232511809556,26359769531142056,111871701628189556,146748273023652056,127896416941465181,76000020940221431]⟩,⟨10609137000,206664177404522901,1950391270,62660409470754048,[90862230379033642,121703061481832392,45340655142210517,122479413671728642,86641105490895517,115550948287703017,60699496138644892,76228545644456767,8563901772604267,145542998468481142,130103830226325517,104641158848404267,17576746175852392,76941938061694267,67242472778659267,67530944763270517,95356182766800517,97523043320130517,100222280883838642,53476112512903642,11909004604299892,86372212768830517,129426090104516767,29120174009104267,110138786969574892,124499848910267392,56602759848563017,81387891458111767,24739305928793017,67284767606859892,95184937047313642,36139020232896142]⟩,⟨424365480,150892447588461791,2,85147299015522350,[55791978154969850]⟩,⟨1178793000,67421634186657253,21,71044106022255077,[122677467446887145,73794935709108395,63029759842464020,75846161237699645]⟩,⟨3536379000,189833954823194904,10,18347043583995843,[61782706232702376,62536003461411126,50247079611103626,136462078293120501]⟩,⟨757795500,49319438742174850,1,116810707154430253,[18946645283137452,116729874286164327]⟩,⟨212182740,105259200647189361,0,86602313782231150,[]⟩,⟨5304568500,80649342179850572,501,71680622630722707,[88255755067140207,63466581896132082,80282067176792082,75666769334066457,62988935977382082,5851756832402082,92402825779299582,66686310427526457,106534824854188332,147795780493271457]⟩,⟨5304568500,279293839497774815,1630,34276698942210848,[12320941509542723,116812060992347723,90995277775377098,72107564994255848,115769385796285223,36969648636645848,45371055475161473,86426136789338348,146246293830612098,54219564813580223]⟩,⟨1768189500,260588323060804050,9,41943011977757318,[119135504262093032,82949074932953657,138001839434509907,89583601618079282]⟩,⟨70727580,204049584413903640,0,100777112280557700,[]⟩,⟨5304568500,264621615431659402,404,106629499726658602,[6333189830245477,38247609577242352,138969873208324852,107984232193741102,25359001632529852,133753039990478602,142838132705796727,108442927326674227,81007746767356102,43014309872061727]⟩,⟨757795500,151357665258592754,0,49144904910656443,[136959246327810326,16594502727699701]⟩,⟨5304568500,223055037120155750,1165,48027047107236528,[121184737842424653,44556471420162153,124241647334001528,35126627217062778,128643953301064653,42930836522145903,89473750443083403,54408817406770278,129338843937250278,33774636181667778]⟩,⟨212182740,148975071820203700,0,90033905546048000,[]⟩,⟨3536379000,81625601825788663,11,79931920307648267,[92360273844196850,43211673250432475,62081657319371225,139258773634839350]⟩,⟨1178793000,168813985516528984,4,67556294315848908,[3209394875671206,50046548571586206,45680407481093706,84923955475218081]⟩,⟨392931000,188166943787449951,0,68374623022555598,[]⟩,⟨5239080,194180995109540248,0,90985130564388300,[]⟩,⟨249480,251422463270632501,0,38192563117335374,[]⟩,⟨3960,98617617564716249,0,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_264_0 : Correct (atWord R24_264 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


































private theorem W24_264_1 : Correct (atWord R24_264 1) := valid_of_gate _ 33 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


































private theorem W24_264_2 : Correct (atWord R24_264 2) := valid_of_gate _ 33 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


































private theorem W24_264_3 : Correct (atWord R24_264 3) := valid_of_gate _ 33 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_264_4 : Correct (atWord R24_264 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W24_264_5 : Correct (atWord R24_264 5) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_264_6 : Correct (atWord R24_264 6) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_264_7 : Correct (atWord R24_264 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_264_8 : Correct (atWord R24_264 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W24_264_9 : Correct (atWord R24_264 9) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))












private theorem W24_264_10 : Correct (atWord R24_264 10) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_264_11 : Correct (atWord R24_264 11) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_264_12 : Correct (atWord R24_264 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W24_264_13 : Correct (atWord R24_264 13) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_264_14 : Correct (atWord R24_264 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))












private theorem W24_264_15 : Correct (atWord R24_264 15) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_264_16 : Correct (atWord R24_264 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_264_17 : Correct (atWord R24_264 17) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_264_18 : Correct (atWord R24_264 18) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_264_19 : Correct (atWord R24_264 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_264_20 : Correct (atWord R24_264 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_264_21 : Correct (atWord R24_264 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_264_22 : Correct (atWord R24_264 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_264_23 : Correct (atWord R24_264 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_264_24 : Correct (atWord R24_264 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_264 : wt ((2^8084648345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 8084648345 (R24_264.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_264_0 (.step W24_264_1 (.step W24_264_2 (.step W24_264_3 (.step W24_264_4 (.step W24_264_5 (.step W24_264_6 (.step W24_264_7 (.step W24_264_8 (.step W24_264_9 (.step W24_264_10 (.step W24_264_11 (.step W24_264_12 (.step W24_264_13 (.step W24_264_14 (.step W24_264_15 (.step W24_264_16 (.step W24_264_17 (.step W24_264_18 (.step W24_264_19 (.step W24_264_20 (.step W24_264_21 (.step W24_264_22 (.step W24_264_23 (.step W24_264_24 (.nil _))))))))))))))))))))))))))
private def R24_310 : RowInfo := ⟨147926426347074375,9493076345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,3781630638635363,1084474563,111924980772743092,[106109487788493750,107499202332369375,9150261142522500,127210578466661250,92125072914847500,120574159926845625,116055376468721250,41769501282856875,95931160504554375,139546561665575625,69095948404580625,4656457207276875,18343662823550625,143204394605745000,78065574648311250,95945072845936875,146838584541371250,133558369515821250,64077752607433125,4002189055837500,19752327246526875,17815471054445625,112567438756245000,120177121303614375,66975744686915625,147323536911148125,121457072039428125,4047013195665000,88014546901503750,88739651282782500,31296108097443750,111694990439505000,88263067288646250,95607090785270625,45368219643594375,16750043047237500,77366712257649375]⟩,⟨10609137000,74803269687252285,196404601993,11904400940546083,[22700128629975806,100616450518587056,81784139119607681,87201289342714556,101042949748618931,74985774223159556,1338301095428306,122953699555189556,1500913243003931,8617026260389556,42853097910375806,78607595522505806,81890247119978306,4024627983253931,77359827305185181,133907407715378306,67194308963284556,26338246209700181,88739043959237681,136736735090833931,29196245254851431,120760895766182681,23636895566912681,142121377121273306,61255679623935806,86617523526537056,54964201705337681,100132726619597681,90702231868626431,143648490954518306,143785120241935181,29104216163775806,74179049793398306,134976362051828306,101900476942892681,46645415953185806,117833218040710181]⟩,⟨10609137000,88482665822639151,147636907207,145064496272665923,[8996429086133017,101090438800556767,46472910868061767,111361033675254892,130344320351826142,13777863946024267,36717948633729892,81342257980063642,86875162549103017,70108780929801142,128785958807711767,15731242015166767,32184701196261142,49897731626198017,49079977241848642,146454737325885517,113333062610848642,66497380274878642,140556570921129892,103610911128054892,77357097872357392,120274919051901142,12339711109931767,36684013489176142,118315158235763017,78160891212109267,128482436870841142,134585349003844267,113463607069268017,100574942103814267,32613887017074892,73410651339606142,45193532733026767,59492273933706142,50860887583086142,103465293475847392,37188086418096142]⟩,⟨424365480,121602291270539291,0,19049550822796100,[]⟩,⟨1178793000,124943937373756003,1,35489420073598202,[]⟩,⟨3536379000,287226508815678654,574,99201239351340843,[43685176188358626,72921201471473001,40418728679329251,2596040672805501,140995496910623001,113213787015954876,121175514103348626,118568718459045501,109072425177591126]⟩,⟨757795500,113282606468132351,0,7297448424555253,[122770783029841827]⟩,⟨212182740,169667846035776861,0,86648717705421775,[]⟩,⟨5304568500,156974515043790572,24,6937868995162707,[49851868234578957,47726371149872082,118444653608762082,50126050009946457]⟩,⟨5304568500,26708004786564815,18,43047040425238973,[78975536780556473,61266564933169598,112628786766846473,29425236443518973]⟩,⟨1768189500,223446622939027801,3,23372161916869193,[143455183268734193,7846587428784818,141920882895056693,14526033177742943]⟩,⟨70727580,247984818890787391,1,51997308222572700,[]⟩,⟨5304568500,19924447662855652,7,138638925943551727,[111540164488030477,137635532266922977,16621289323922977,45970029241789852]⟩,⟨757795500,289325809688959005,2,111697393371618943,[74945043375859076]⟩,⟨5304568500,200595538295893250,17,133271054008414653,[128024676120722778,76816478822284653,113011897921870278,48398149249581528]⟩,⟨212182740,110441254002708701,1,6451159095094250,[]⟩,⟨3536379000,21486117370738663,949,82020096851226392,[5102336676545600,90098197242239975,4225245885299975,84158755238291225,81373128838938725,49602328464253100,64393577976461225,102432468286334975,48114361303573100]⟩,⟨1178793000,14623029538720234,0,144818826428239533,[]⟩,⟨392931000,240621938562132450,0,62444201638793723,[]⟩,⟨5239080,136881430753756498,1,107356434666040800,[]⟩,⟨249480,187106625728426250,0,141097903184865374,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_310_0 : Correct (atWord R24_310 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







































private theorem W24_310_1 : Correct (atWord R24_310 1) := valid_of_gate _ 38 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







































private theorem W24_310_2 : Correct (atWord R24_310 2) := valid_of_gate _ 38 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







































private theorem W24_310_3 : Correct (atWord R24_310 3) := valid_of_gate _ 38 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_310_4 : Correct (atWord R24_310 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_310_5 : Correct (atWord R24_310 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W24_310_6 : Correct (atWord R24_310 6) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_310_7 : Correct (atWord R24_310 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_310_8 : Correct (atWord R24_310 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_310_9 : Correct (atWord R24_310 9) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_310_10 : Correct (atWord R24_310 10) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_310_11 : Correct (atWord R24_310 11) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_310_12 : Correct (atWord R24_310 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_310_13 : Correct (atWord R24_310 13) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_310_14 : Correct (atWord R24_310 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W24_310_15 : Correct (atWord R24_310 15) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_310_16 : Correct (atWord R24_310 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W24_310_17 : Correct (atWord R24_310 17) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_310_18 : Correct (atWord R24_310 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_310_19 : Correct (atWord R24_310 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_310_20 : Correct (atWord R24_310 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_310_21 : Correct (atWord R24_310 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_310_22 : Correct (atWord R24_310 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_310_23 : Correct (atWord R24_310 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_310_24 : Correct (atWord R24_310 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_310 : wt ((2^9493076345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 9493076345 (R24_310.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_310_0 (.step W24_310_1 (.step W24_310_2 (.step W24_310_3 (.step W24_310_4 (.step W24_310_5 (.step W24_310_6 (.step W24_310_7 (.step W24_310_8 (.step W24_310_9 (.step W24_310_10 (.step W24_310_11 (.step W24_310_12 (.step W24_310_13 (.step W24_310_14 (.step W24_310_15 (.step W24_310_16 (.step W24_310_17 (.step W24_310_18 (.step W24_310_19 (.step W24_310_20 (.step W24_310_21 (.step W24_310_22 (.step W24_310_23 (.step W24_310_24 (.nil _))))))))))))))))))))))))))
private def R24_348 : RowInfo := ⟨147926426347074375,10656560345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,246975311296062862,3533675102202,98458562262823717,[132937631202358717,139359588769149967,49493087472716842,33656337842985592,32779591627406842,82027441098240592,6500430128424967,92633780855364967,72678855914177467,48494412520661842,56627209896881842,9470126566663717,46235129233776217,33616209895517467,134001460982276842,62266493500819342,70322747304934342,132086440560587467,63598952264079967,60953746921691842,116091812529330592,112625972353001842,740893564785592,85361463406106842,87519399379644967,73613273777918092,88021526078248717,105359967884779342,130900587329511217,58498263906720592,89190163356401842,144252045273084967,24005759677412467,99410037776156842,55340412743364967,144150931350814342,94454593080705592,77807940996534967,59651050845148717,102415516076981842,5363357219344342,102148498646081842]⟩,⟨10609137000,266265856771771035,896301075774,126930445745467333,[133916841300479833,18765937941841708,128934088054886083,101839963535047333,107951938136382958,142870491674774833,38682702880434208,94025568622451083,77849133492369208,20876011436017333,47011272145803583,116453440552437958,120864011605574833,77742078430732333,22160771050156708,127837859400864208,60624493932342958,74968598366150458,96789894407193583,50675932636544833,17968793006778583,14409788972066083,98701309228237333,75568882219694833,66503030617511083,134847522699104833,4664194042246708,119402168805031708,141240704487222958,118613691855022333,144789847122282958,25047065433230458,112291173808177333,120517011704827333,29417247234215458,139206299449331083,116583030897821083,57154515026199208,28205389341117958,31779265741085458,141912893482826083,50860918262142958]⟩,⟨10609137000,36714449111177900,5459116523690,54864550374729048,[43769608856223423,127861164266819673,65120049330931548,60794320992530298,80852951888817798,108542346843275298,7383383480097798,573729623075298,124054382113882173,79973829695885298,102817968110716548,49300299914210298,111298512295720923,14006351860484673,102281118138294048,103869050406496548,145852180611370923,78281072143994673,20441601001822173,62416104576809673,80021623061099673,90363348247797798,37564906190420298,98254496134514673,127486121147510298,114267749949211548,54751740555106548,79559047914721548,8799434916505923,114406793743462173,115901197676139048,12177633537177798,72880007066461548,106104791971428423,88048644006181548,107062918632389673,72954102813592173,79175079219845298,70989084407836548,42129495485077173,42893735219694048,144070019761512798]⟩,⟨424365480,39801455470105540,0,74622889235888600,[64562319637997975]⟩,⟨1178793000,232304054067586002,26,108464229683175077,[62063066509466327,91855749447114452,43674084000412577,48680701429006952]⟩,⟨3536379000,215560289840077404,4348,95526048634643343,[147546070338458343,142254709536368343,58071860683463343,13802478828805218,49171466589298968,85800766130205843,40707984930028968,30730933171742718,71268958398514593,18101500002752718,39216524939520843,127963174609647093,128712718428585843]⟩,⟨757795500,133124924024443600,1,36513358465372753,[]⟩,⟨212182740,233501082776800611,1,99270584813271775,[]⟩,⟨5304568500,79090170360645572,1,58037869212678957,[]⟩,⟨5304568500,154170301006573565,1,48893934747257723,[]⟩,⟨1768189500,179901181416945301,0,1599441155827943,[]⟩,⟨70727580,197033311227481141,1,39384721899360825,[]⟩,⟨5304568500,106365675782351903,0,53227864918887352,[]⟩,⟨757795500,88990792490392754,0,95140473577203943,[]⟩,⟨5304568500,201616424606087000,1,82328827129746528,[]⟩,⟨212182740,125587494532128701,0,33319030622466125,[]⟩,⟨3536379000,295621934011674912,13555,103319497595723267,[36376749418315142,76286258700058892,142329239413645142,114875308081840142,56808890288933267,147368939509075142,70363434468758267,115022562108987017,36946795927950767,68984106962952017,112378673638013267,12786361507328267,93636584354368892]⟩,⟨1178793000,162967091194510235,4,90359182171722033,[33043935107571408,112765980111463908,36500603327652033,35734042856650158]⟩,⟨392931000,11590735262483701,2,76560275073381848,[73585317064529348]⟩,⟨5239080,102969443686047748,0,32516187344200800,[]⟩,⟨249480,45611783135572501,1,12466228100452874,[]⟩,⟨3960,98617617564716249,0,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_348_0 : Correct (atWord R24_348 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












































private theorem W24_348_1 : Correct (atWord R24_348 1) := valid_of_gate _ 43 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))












































private theorem W24_348_2 : Correct (atWord R24_348 2) := valid_of_gate _ 43 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))












































private theorem W24_348_3 : Correct (atWord R24_348 3) := valid_of_gate _ 43 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_348_4 : Correct (atWord R24_348 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W24_348_5 : Correct (atWord R24_348 5) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))















private theorem W24_348_6 : Correct (atWord R24_348 6) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_348_7 : Correct (atWord R24_348 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_348_8 : Correct (atWord R24_348 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_348_9 : Correct (atWord R24_348 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_348_10 : Correct (atWord R24_348 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_348_11 : Correct (atWord R24_348 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_348_12 : Correct (atWord R24_348 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_348_13 : Correct (atWord R24_348 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_348_14 : Correct (atWord R24_348 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_348_15 : Correct (atWord R24_348 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_348_16 : Correct (atWord R24_348 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))















private theorem W24_348_17 : Correct (atWord R24_348 17) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_348_18 : Correct (atWord R24_348 18) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_348_19 : Correct (atWord R24_348 19) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_348_20 : Correct (atWord R24_348 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_348_21 : Correct (atWord R24_348 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_348_22 : Correct (atWord R24_348 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_348_23 : Correct (atWord R24_348 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_348_24 : Correct (atWord R24_348 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_348 : wt ((2^10656560345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 10656560345 (R24_348.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_348_0 (.step W24_348_1 (.step W24_348_2 (.step W24_348_3 (.step W24_348_4 (.step W24_348_5 (.step W24_348_6 (.step W24_348_7 (.step W24_348_8 (.step W24_348_9 (.step W24_348_10 (.step W24_348_11 (.step W24_348_12 (.step W24_348_13 (.step W24_348_14 (.step W24_348_15 (.step W24_348_16 (.step W24_348_17 (.step W24_348_18 (.step W24_348_19 (.step W24_348_20 (.step W24_348_21 (.step W24_348_22 (.step W24_348_23 (.step W24_348_24 (.nil _))))))))))))))))))))))))))
private def R24_424 : RowInfo := ⟨147926426347074375,12983528345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,193109637256385363,5189156069,77957308997205592,[16575153409547467,122839792113287467,22560250452878092,45925535134586842,106301967530633092,29368269061519342,89517048716453092,82545567953723092,65040770157000592,118647863600248717,7949494469916217,33989959580589967,64935910279598092,126433337061405592,139226542733541217,23083020758655592,137413539453939967,60132517261204342,88731317064122467,25139199003167467,31274721721506217,99168834627720592,145010690764438717,97018128911591842,67630677900143092,50661893367834967,41793937795748092,59744911388394967,30770201868780592,76586513166426217,88596193139561842,31258492303913092]⟩,⟨10609137000,263296005687571034,2330541656,86856017678043583,[105480517169264833,137949774264642958,127449162512786083,41245720632729208,130662018145874833,147817149886895458,145309637587852333,26693476072854208,108522126721372333,56755524847008583,63289768401074833,102105347501896708,21680266177932958,132610077211327333,123581185575586708,80106784006987333,121924076467158583,47757337807167958,106943072801302333,137701850188242958,67936537498443583,108173556171042958,140706140500391083,138399794219801083,50929873994737333,144694435200155458,118947776076117958,110260595936478583,22455941903861083,142855101329804833,13448182923537958,131367734247590458]⟩,⟨10609137000,61809690772667900,4206615761,112433257485018423,[106544836148500923,23108948056302798,77667670161676548,136432715793249048,14690238203624673,88932048902917173,134474448314581548,88769026039177173,123738835436185923,117022721971280298,68813173196626548,126163758287161548,84031567028909673,82906897013924673,44081317672612173,115191607665009048,34668380646633423,71533941712077798,38195742014555298,118453482221808423,131158746417168423,133843824277413423,22854862538992173,85075781948377173,125945510897581548,112420873806224673,80162528894292798,45860518893689673,58405228807284048,146249165836869048,101497419917769048,119667681215941548]⟩,⟨424365480,197778971580269291,0,115022144765646725,[42379856503154575]⟩,⟨1178793000,61129262202008502,13,132213757572136952,[5877196310257577,49451844435521327,106013114414698202,108263338805769452]⟩,⟨3536379000,290901699532376154,0,4565078396380218,[107118972454785843,42105762506361468,95742565529612718,63417553504221468]⟩,⟨757795500,262851731696154851,3,69218843530125253,[139395712648346503,110336381730950878]⟩,⟨212182740,52451536056258110,1,85924816503648025,[]⟩,⟨5304568500,39089988570326823,943,63764113334402082,[10970453603889055,61211819181925930,141736203609920305,116739535092584680,86989396320989680,59121329175327805,24455345715830305,75163996029284680,98714970538854055]⟩,⟨5304568500,267600050853737314,385,79882474653957098,[140050027976087161,76930546509905911,77959389001340911,75896200750474036,49567040382448411,128774183969152786,110306193896752786,71558445440570911,141427863922442161]⟩,⟨1768189500,92810298372780301,7,105980425980819818,[120401714227631693,69322504871724818,76602720611932943,139398990483714818]⟩,⟨70727580,146582965934633641,0,20591133007157700,[]⟩,⟨5304568500,189205959462255652,267,56058504233515477,[47555592337856820,78313011220871820,101565219395128695,97689531094633695,108503274617289945,18583973023980570,54502852580904945,57181371400956195,80361553059401820]⟩,⟨757795500,112805285871821504,0,4142380200388318,[56740146555416443,1908675764252068]⟩,⟨5304568500,229384532243357001,269,57623378423057778,[123488031136359502,76312687599052627,45133775854563877,63543889791146377,44734585793177002,48199771127529502,140579275233161377,79142422545215752,135591638966430127]⟩,⟨212182740,65837803031879951,1,112781108694092375,[]⟩,⟨3536379000,175008856854602412,1,62307710279848892,[109295874320063267,68351187834462017,82022700835108892,129910179195602642]⟩,⟨1178793000,253844534371030234,21,103639984988878908,[74807465979133908,134315962041190158,81939324915912033,26044903694447658]⟩,⟨392931000,132370866543042450,3,66202919417234348,[54039984616638098]⟩,⟨5239080,150913977126601498,0,82214789081360175,[]⟩,⟨249480,212832960745308750,0,70350481888438499,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_424_0 : Correct (atWord R24_424 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


































private theorem W24_424_1 : Correct (atWord R24_424 1) := valid_of_gate _ 33 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


































private theorem W24_424_2 : Correct (atWord R24_424 2) := valid_of_gate _ 33 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


































private theorem W24_424_3 : Correct (atWord R24_424 3) := valid_of_gate _ 33 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_424_4 : Correct (atWord R24_424 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W24_424_5 : Correct (atWord R24_424 5) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_424_6 : Correct (atWord R24_424 6) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_424_7 : Correct (atWord R24_424 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_424_8 : Correct (atWord R24_424 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W24_424_9 : Correct (atWord R24_424 9) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W24_424_10 : Correct (atWord R24_424 10) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_424_11 : Correct (atWord R24_424 11) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_424_12 : Correct (atWord R24_424 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W24_424_13 : Correct (atWord R24_424 13) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_424_14 : Correct (atWord R24_424 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W24_424_15 : Correct (atWord R24_424 15) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_424_16 : Correct (atWord R24_424 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_424_17 : Correct (atWord R24_424 17) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_424_18 : Correct (atWord R24_424 18) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_424_19 : Correct (atWord R24_424 19) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_424_20 : Correct (atWord R24_424 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_424_21 : Correct (atWord R24_424 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_424_22 : Correct (atWord R24_424 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_424_23 : Correct (atWord R24_424 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_424_24 : Correct (atWord R24_424 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_424 : wt ((2^12983528345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 12983528345 (R24_424.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_424_0 (.step W24_424_1 (.step W24_424_2 (.step W24_424_3 (.step W24_424_4 (.step W24_424_5 (.step W24_424_6 (.step W24_424_7 (.step W24_424_8 (.step W24_424_9 (.step W24_424_10 (.step W24_424_11 (.step W24_424_12 (.step W24_424_13 (.step W24_424_14 (.step W24_424_15 (.step W24_424_16 (.step W24_424_17 (.step W24_424_18 (.step W24_424_19 (.step W24_424_20 (.step W24_424_21 (.step W24_424_22 (.step W24_424_23 (.step W24_424_24 (.nil _))))))))))))))))))))))))))
private def R24_571 : RowInfo := ⟨147926426347074375,17484374345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,157638478369471613,26269,137400734604396217,[24565908982973092,124398963932492467,4824671009421217,118232128250218717,4955799282308092,146695948456695592,123234139306761217,13357318476501217,130915779518411842,145933370436336217,67392920077106842,41980715154015592,66495082098803092,108697757617948717]⟩,⟨10609137000,181049692224507285,24303,32869693438070458,[109378446717277333,19647612482463583,86326005781254208,83733152706065458,128128363939666708,10220236842054208,46302227068334833,43454573129307958,28809467464516708,131400875691447958,9303444161101708,106003277049909208,51304530742827958,91486920479795458]⟩,⟨10609137000,163155859020992901,11248,111653671575415923,[41449412696692173,60918864672024048,128340754285839048,77768876095660923,71794906082007798,49562960467990923,101536943633875923,75126272621133423,20053909459053423,39064131011030298,68033587287024048,61068334835352798,121841483644630923,133579981138087173]⟩,⟨424365480,218827791139536791,1,3346463215088600,[114567187268215475]⟩,⟨1178793000,140647024981463503,8,88362050156996327,[84978920246823395,53553544413357770,116292182880663395]⟩,⟨3536379000,213722694481728654,411,68880915938586468,[44186338558817376,135900606025789251,16112353712079876,54549873077029251,62480058872085501,108202163311367376,83087173948483626,65779615437390501,33313380176576751,57909934649396751,73158737179883001,53059762980849876,33166323278168001]⟩,⟨757795500,187621691419513601,3,76624909671349003,[18170103705157753,46995026575747753]⟩,⟨212182740,151458946575775610,1,64681100466979900,[]⟩,⟨5304568500,203582615496454323,23014,23810335467273957,[570901806135207,116970305334922707,141748703835093957,20139834844164582,65039989382407707,60886809736483332,17581140026735832,10853110044566457,135843542741387082,143721516037134582,116996259886670832,91581981721460832,23765538954943332,49658122771046457]⟩,⟨5304568500,45418066617024814,26979,58833655094689598,[139783237729551473,109211098373723348,121983817682076473,70938186129852098,18126250618572098,93684523560227723,121380681661405223,72393590416493348,10013656127575223,143092358508265223,84402273402167723,62573068511803973,147528038678436473,9315092233793348]⟩,⟨1768189500,173497440016639051,0,146323996802749193,[]⟩,⟨70727580,102146569087291140,0,75551939634133950,[]⟩,⟨5304568500,214542501524336903,25112,55863607756114852,[14982881112977977,84261739813066102,113930316254663602,45886502180046727,7057294326147352,63692396757272977,93603570200543602,128730722545615477,126715611110121727,45232417400573602,88758113559931102,91204855567984852,62210392984517977,3605879095133602]⟩,⟨757795500,106568598595001504,1,97497792875287693,[85779721688109568,133853590964475193]⟩,⟨5304568500,259398589763053251,9486,98356742199788403,[128943473799897153,142969911722839653,142413423655450278,94338033208300278,85562551010888403,80397364106256528,58642983875232153,37053750133476528,96057950224934028,86554458418684653,45239495703353403,123629208301170903,125721287450014653,38611776272520903]⟩,⟨212182740,37772710286189951,0,15137973516379250,[]⟩,⟨3536379000,205412707329099912,16085,32488549237553267,[24814723247923100,3230053029389975,83659481603011850,7397385496359350,936568380309350,404889097552475,45516462022514975,47722242844588100,76095926987519975,111402054160505600,44994533258111225,48115860575722475,54181493492609975]⟩,⟨1178793000,169649256133960234,10,106563432149888283,[88991687285860581,80700980231313081,101142376478528706]⟩,⟨392931000,141725897458272451,1,133013578422473,[]⟩,⟨5239080,10588513398151499,0,37778392234017675,[]⟩,⟨249480,71338118152455001,1,89645233151100374,[]⟩,⟨3960,98617617564716249,0,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_571_0 : Correct (atWord R24_571 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))
















private theorem W24_571_1 : Correct (atWord R24_571 1) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
















private theorem W24_571_2 : Correct (atWord R24_571 2) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
















private theorem W24_571_3 : Correct (atWord R24_571 3) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_571_4 : Correct (atWord R24_571 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))





private theorem W24_571_5 : Correct (atWord R24_571 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))















private theorem W24_571_6 : Correct (atWord R24_571 6) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_571_7 : Correct (atWord R24_571 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_571_8 : Correct (atWord R24_571 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))
















private theorem W24_571_9 : Correct (atWord R24_571 9) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
















private theorem W24_571_10 : Correct (atWord R24_571 10) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_571_11 : Correct (atWord R24_571 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_571_12 : Correct (atWord R24_571 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))
















private theorem W24_571_13 : Correct (atWord R24_571 13) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_571_14 : Correct (atWord R24_571 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
















private theorem W24_571_15 : Correct (atWord R24_571 15) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_571_16 : Correct (atWord R24_571 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))















private theorem W24_571_17 : Correct (atWord R24_571 17) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_571_18 : Correct (atWord R24_571 18) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_571_19 : Correct (atWord R24_571 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_571_20 : Correct (atWord R24_571 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_571_21 : Correct (atWord R24_571 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_571_22 : Correct (atWord R24_571 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_571_23 : Correct (atWord R24_571 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_571_24 : Correct (atWord R24_571 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_571 : wt ((2^17484374345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 17484374345 (R24_571.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_571_0 (.step W24_571_1 (.step W24_571_2 (.step W24_571_3 (.step W24_571_4 (.step W24_571_5 (.step W24_571_6 (.step W24_571_7 (.step W24_571_8 (.step W24_571_9 (.step W24_571_10 (.step W24_571_11 (.step W24_571_12 (.step W24_571_13 (.step W24_571_14 (.step W24_571_15 (.step W24_571_16 (.step W24_571_17 (.step W24_571_18 (.step W24_571_19 (.step W24_571_20 (.step W24_571_21 (.step W24_571_22 (.step W24_571_23 (.step W24_571_24 (.nil _))))))))))))))))))))))))))
private def R24_629 : RowInfo := ⟨147926426347074375,19260218345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,111791402257134113,209,18003440234918092,[103322647422101842,22765091360385592,129827559300326842,42630856588052467,31953601794613717,65888156612541217,21906532627712467]⟩,⟨10609137000,253254196709119785,92,101129864451479833,[135067658595607333,135991528705998583,122428258023560458,12948608271086083,102977437570347958,65617240347022333,33401936421341083]⟩,⟨10609137000,266933592844506651,187,86363533436525298,[95788406752914048,128733558022803423,32303194850521548,67792032609676548,94588513153242798,114314994888189048,130149602673215298]⟩,⟨424365480,107514060189865540,2,12005435282459225,[2863663363742975]⟩,⟨1178793000,181296861696451002,0,63665882234945702,[76180736409880895]⟩,⟨3536379000,75903042605572405,187,141465932593362093,[52909909383497718,133066732744624593,136169663413285218,15640074187153968,33551906043334593,144603817597365843,132587752847466468]⟩,⟨757795500,221292378086631100,3,61302334233804628,[59506718483366503]⟩,⟨212182740,94530613605516861,0,49080101490291775,[]⟩,⟨5304568500,138190206936225573,130,145472141288454582,[47503829721133332,10157754934742082,109052499554979582,47778011496500832,48269611541315832,2464270439486457,115966737975498957]⟩,⟨5304568500,26708004786564815,98,43047040425238973,[78975536780556473,61266564933169598,112628786766846473,29425236443518973,28065970966003973,110055827661880223,9120310678645223]⟩,⟨1768189500,293887778342396551,57,58592739618553568,[76453175711356157,143172086449746782,63161592112669907,53332856821563032,22913786015599907,91437833836399907]⟩,⟨70727580,121190739164723640,1,136526694706615200,[]⟩,⟨5304568500,142022450362028153,225,51761500946063602,[52839201651889852,85978684971119227,77670290673509227,135195492752723602,15205823238421102,46727122438780477,92870388214131727]⟩,⟨757795500,186012115097351505,2,60040546075815193,[106819260462738943]⟩,⟨5304568500,40928919381590750,178,53437744551263403,[34103135582897778,53336093687828403,33178588464719028,102403035058830903,8791900484318403,9752031440849028,34550066954659653]⟩,⟨212182740,124529485083382451,1,13495274635431125,[]⟩,⟨3536379000,190544890338823662,24,18623056988194517,[43560076728223892,42123690447120767,89790717577219517,70605965357983892,16214738281774517,75535666409987642,116136264303990767]⟩,⟨1178793000,56887722780741485,0,18024746702175783,[91664553261640581]⟩,⟨392931000,198357245320111201,1,41311855017783098,[131135462605542473]⟩,⟨5239080,136881430753756498,0,107356434666040800,[]⟩,⟨249480,187106625728426250,0,141097903184865374,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_629_0 : Correct (atWord R24_629 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))









private theorem W24_629_1 : Correct (atWord R24_629 1) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))









private theorem W24_629_2 : Correct (atWord R24_629 2) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))









private theorem W24_629_3 : Correct (atWord R24_629 3) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_629_4 : Correct (atWord R24_629 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_629_5 : Correct (atWord R24_629 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))









private theorem W24_629_6 : Correct (atWord R24_629 6) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_629_7 : Correct (atWord R24_629 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_629_8 : Correct (atWord R24_629 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))









private theorem W24_629_9 : Correct (atWord R24_629 9) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))









private theorem W24_629_10 : Correct (atWord R24_629 10) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W24_629_11 : Correct (atWord R24_629 11) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_629_12 : Correct (atWord R24_629 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))









private theorem W24_629_13 : Correct (atWord R24_629 13) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_629_14 : Correct (atWord R24_629 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))









private theorem W24_629_15 : Correct (atWord R24_629 15) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_629_16 : Correct (atWord R24_629 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))









private theorem W24_629_17 : Correct (atWord R24_629 17) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_629_18 : Correct (atWord R24_629 18) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_629_19 : Correct (atWord R24_629 19) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_629_20 : Correct (atWord R24_629 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_629_21 : Correct (atWord R24_629 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_629_22 : Correct (atWord R24_629 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_629_23 : Correct (atWord R24_629 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_629_24 : Correct (atWord R24_629 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_629 : wt ((2^19260218345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 19260218345 (R24_629.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_629_0 (.step W24_629_1 (.step W24_629_2 (.step W24_629_3 (.step W24_629_4 (.step W24_629_5 (.step W24_629_6 (.step W24_629_7 (.step W24_629_8 (.step W24_629_9 (.step W24_629_10 (.step W24_629_11 (.step W24_629_12 (.step W24_629_13 (.step W24_629_14 (.step W24_629_15 (.step W24_629_16 (.step W24_629_17 (.step W24_629_18 (.step W24_629_19 (.step W24_629_20 (.step W24_629_21 (.step W24_629_22 (.step W24_629_23 (.step W24_629_24 (.nil _))))))))))))))))))))))))))
private def R24_655 : RowInfo := ⟨147926426347074375,20056286345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,291727254821101613,14,127266117779563717,[65883962191905592,24222174548571217,71869059235236217,95234343916944967]⟩,⟨10609137000,66060770558138535,19,136164826460401708,[6862899604548583,39332156699926708,28831544948069833,90554529415087333]⟩,⟨10609137000,160427308337384151,2,13815639920302173,[7927218583784673,72417756838660923,126976478944034673,37815098228532798]⟩,⟨424365480,197778971580269291,1,115022144765646725,[46158523700596100]⟩,⟨1178793000,61129262202008502,13,132213757572136952,[5877196310257577,49451844435521327,106013114414698202,108263338805769452]⟩,⟨3536379000,290901699532376154,0,4565078396380218,[107118972454785843,42105762506361468,95742565529612718,63417553504221468]⟩,⟨757795500,65616496566722350,3,118527652312483378,[107151222483877452]⟩,⟨212182740,151069153620974361,0,135233625286006150,[]⟩,⟨5304568500,137707606135043073,25,113072922116760207,[57675569684518332,77601216899996457,108811199154388332,6497081426120832]⟩,⟨5304568500,267600050853737315,9,79882474653957098,[122242554763495223,123828334178770223,85148383453358348,27671168146913348]⟩,⟨1768189500,92810298372780300,7,105980425980819818,[120401714227631693,69322504871724818,76602720611932943,139398990483714818]⟩,⟨70727580,146582965934633640,0,20591133007157700,[]⟩,⟨5304568500,287823577026971902,27,105367313015873602,[6602332584751102,50154856267956727,2644427658906727,146842877473570477]⟩,⟨757795500,211422903436537754,0,53451188982746443,[27891465260565326]⟩,⟨5304568500,32149297113924500,11,106932187205415903,[105361000034421528,22913681644054653,28788777330885903,8138146397778]⟩,⟨212182740,65837803031879951,0,112781108694092375,[]⟩,⟨3536379000,175008856854602412,1,62307710279848892,[109295874320063267,68351187834462017,82022700835108892,129910179195602642]⟩,⟨1178793000,253844534371030234,21,103639984988878908,[74807465979133908,134315962041190158,81939324915912033,26044903694447658]⟩,⟨392931000,132370866543042450,3,66202919417234348,[54039984616638098]⟩,⟨5239080,150913977126601498,0,82214789081360175,[]⟩,⟨249480,212832960745308750,0,70350481888438499,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_655_0 : Correct (atWord R24_655 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_655_1 : Correct (atWord R24_655 1) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_655_2 : Correct (atWord R24_655 2) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_655_3 : Correct (atWord R24_655 3) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_655_4 : Correct (atWord R24_655 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W24_655_5 : Correct (atWord R24_655 5) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_655_6 : Correct (atWord R24_655 6) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_655_7 : Correct (atWord R24_655 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_655_8 : Correct (atWord R24_655 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_655_9 : Correct (atWord R24_655 9) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_655_10 : Correct (atWord R24_655 10) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_655_11 : Correct (atWord R24_655 11) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_655_12 : Correct (atWord R24_655 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_655_13 : Correct (atWord R24_655 13) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_655_14 : Correct (atWord R24_655 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W24_655_15 : Correct (atWord R24_655 15) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_655_16 : Correct (atWord R24_655 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_655_17 : Correct (atWord R24_655 17) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_655_18 : Correct (atWord R24_655 18) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_655_19 : Correct (atWord R24_655 19) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_655_20 : Correct (atWord R24_655 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_655_21 : Correct (atWord R24_655 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_655_22 : Correct (atWord R24_655 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_655_23 : Correct (atWord R24_655 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_655_24 : Correct (atWord R24_655 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_655 : wt ((2^20056286345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 20056286345 (R24_655.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_655_0 (.step W24_655_1 (.step W24_655_2 (.step W24_655_3 (.step W24_655_4 (.step W24_655_5 (.step W24_655_6 (.step W24_655_7 (.step W24_655_8 (.step W24_655_9 (.step W24_655_10 (.step W24_655_11 (.step W24_655_12 (.step W24_655_13 (.step W24_655_14 (.step W24_655_15 (.step W24_655_16 (.step W24_655_17 (.step W24_655_18 (.step W24_655_19 (.step W24_655_20 (.step W24_655_21 (.step W24_655_22 (.step W24_655_23 (.step W24_655_24 (.nil _))))))))))))))))))))))))))

set_option maxRecDepth 8192 in
theorem finite_I22 (r : ℕ) (hr : r ∈ ([185204345, 522002345, 736328345, 858800345, 1134362345, 1593632345, 1685486345, 2022284345, 2052902345, 2175374345, 2297846345, 3400094345, 3461330345, 3522566345, 3828746345, 4043072345, 4073690345, 4594196345, 4686050345, 4808522345, 5022848345, 5329028345, 5451500345, 5635208345, 6033242345, 6400658345, 6614984345, 6676220345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c22_6
  · exact c22_17
  · exact c22_24
  · exact c22_28
  · exact c22_37
  · exact c22_52
  · exact c22_55
  · exact c22_66
  · exact c22_67
  · exact c22_71
  · exact c22_75
  · exact c22_111
  · exact c22_113
  · exact c22_115
  · exact c22_125
  · exact c22_132
  · exact c22_133
  · exact c22_150
  · exact c22_153
  · exact c22_157
  · exact c22_164
  · exact c22_174
  · exact c22_178
  · exact c22_184
  · exact c22_197
  · exact c22_209
  · exact c22_216
  · exact c22_218

set_option maxRecDepth 8192 in
theorem finite_I23 (r : ℕ) (hr : r ∈ ([1777340345, 1899812345, 3185768345, 4471724345, 5359646345, 5727062345, 6523130345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c23_58
  · exact c23_62
  · exact c23_104
  · exact c23_146
  · exact c23_175
  · exact c23_187
  · exact c23_213

set_option maxRecDepth 8192 in
theorem finite_I24 (r : ℕ) (hr : r ∈ ([1409924345, 3553184345, 5880152345, 6921164345, 7839704345, 8084648345, 9493076345, 10656560345, 12983528345, 17484374345, 19260218345, 20056286345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c24_46
  · exact c24_116
  · exact c24_192
  · exact c24_226
  · exact c24_256
  · exact c24_264
  · exact c24_310
  · exact c24_348
  · exact c24_424
  · exact c24_571
  · exact c24_629
  · exact c24_655

end PascalCertI

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  exact ⟨PascalColumn21.cert21, PascalCertI.finite_I22, PascalCertI.finite_I23, PascalCertI.finite_I24⟩
