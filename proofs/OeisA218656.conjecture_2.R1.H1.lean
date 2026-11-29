import OMAReductions.R_OeisA218656_conjecture_2_R1

-- Step OeisA218656.conjecture_2.R1.H1: hypothesis H1 of reduction OeisA218656.conjecture_2.R1
-- Credit: @luciusacarr
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 1000 →     ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2)

/-! Finite check: for each `n ≤ 1000` an explicit `x ≤ n` (always `x ≤ 30`) with
`x^2 + (2n+1-x)^2` prime; primality is certified by `norm_num`. -/

def xp0 : ℕ := 0x621048110824290a119841194620848510883088222144108c220846110421

def xp1 : ℕ := 0x1075086351424088261844a10c25090a11046328841204810902208c6139443

def xp2 : ℕ := 0x24508881142808848284420a029088812084d0a422204e708c6210d0110423

def xp3 : ℕ := 0x2409085284236944220c8a214628106111605090c32a12130ca2284a310444

def xp4 : ℕ := 0x1ac0a06111c452884120521094c4109c3114240b02b204421142a28c6810443

def xp5 : ℕ := 0x64384aa2282818822284f63750409126118251a8221b48a410a480d4f11444

def xp6 : ℕ := 0x270908120463088a16c04211169384ba384233102120cba11504108831088a

def xp7 : ℕ := 0x1041110610824090a422c4b0b424108a1208430a4b022c85610c2085a512824

def xp8 : ℕ := 0xc2b20612e44451568ba1450902428866108c5308a62ac41110710894520863

def xp9 : ℕ := 0x1023094538448c9ce228c41114252894120489294247048a1a82529c6198444

def xp10 : ℕ := 0xa5084a313c4809c42204817142210503229052902498c45415e4510612b024

def xp11 : ℕ := 0xa212068488325882121587229620a0a150424094e32c18c0910258c8638465

def xp12 : ℕ := 0xa5285417096951c2120c8b1146210e65104243084450cea1950a2b48189845

def xp13 : ℕ := 0x287104652944d1882122c4110ca4285a11086808951716220dc290846820563

def xp14 : ℕ := 0x102284ab4a9a4314484144b38c220912311c4409681184a710c2e08a6120483

def xp15 : ℕ := 0x1641088a5046309c28184e10954e09c61204436c4a240c42091022908a1142e

def xp16 : ℕ := 0x2412148384285142122e660a03d304a310824088e21a04c228a5084907188a

def xp17 : ℕ := 0x642870120825194c150c81171620886322c64194231ad26110b1090a538865

def xp18 : ℕ := 0x14230483208256bc28f06821902280861230e319e0c29490091070906f208c5

def xp19 : ℕ := 0x10533501129250a8e1404810a942118a8228830a8ae294e21102558c8148a09

def xw (n : ℕ) : ℕ :=
  if n ≤ 50 then xp0 / 2^(5 * (n - 1)) % 32 else if n ≤ 100 then xp1 / 2^(5 * (n - 51)) % 32 else if n ≤ 150 then xp2 / 2^(5 * (n - 101)) % 32 else if n ≤ 200 then xp3 / 2^(5 * (n - 151)) % 32 else if n ≤ 250 then xp4 / 2^(5 * (n - 201)) % 32 else if n ≤ 300 then xp5 / 2^(5 * (n - 251)) % 32 else if n ≤ 350 then xp6 / 2^(5 * (n - 301)) % 32 else if n ≤ 400 then xp7 / 2^(5 * (n - 351)) % 32 else if n ≤ 450 then xp8 / 2^(5 * (n - 401)) % 32 else if n ≤ 500 then xp9 / 2^(5 * (n - 451)) % 32 else if n ≤ 550 then xp10 / 2^(5 * (n - 501)) % 32 else if n ≤ 600 then xp11 / 2^(5 * (n - 551)) % 32 else if n ≤ 650 then xp12 / 2^(5 * (n - 601)) % 32 else if n ≤ 700 then xp13 / 2^(5 * (n - 651)) % 32 else if n ≤ 750 then xp14 / 2^(5 * (n - 701)) % 32 else if n ≤ 800 then xp15 / 2^(5 * (n - 751)) % 32 else if n ≤ 850 then xp16 / 2^(5 * (n - 801)) % 32 else if n ≤ 900 then xp17 / 2^(5 * (n - 851)) % 32 else if n ≤ 950 then xp18 / 2^(5 * (n - 901)) % 32 else xp19 / 2^(5 * (n - 951)) % 32

def P (n : ℕ) : Prop :=
  ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2)

set_option maxHeartbeats 4000000 in
private theorem sol0 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 50) : P n := by
  refine ⟨xw n, ?_, ?_, ?_⟩ <;> interval_cases n <;> norm_num [xw, xp0]

set_option maxHeartbeats 4000000 in
private theorem sol1 (n : ℕ) (hlo : 51 ≤ n) (hhi : n ≤ 100) : P n := by
  refine ⟨xw n, ?_, ?_, ?_⟩ <;> interval_cases n <;> norm_num [xw, xp1]

set_option maxHeartbeats 4000000 in
private theorem sol2 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 150) : P n := by
  refine ⟨xw n, ?_, ?_, ?_⟩ <;> interval_cases n <;> norm_num [xw, xp2]

set_option maxHeartbeats 4000000 in
private theorem sol3 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 200) : P n := by
  refine ⟨xw n, ?_, ?_, ?_⟩ <;> interval_cases n <;> norm_num [xw, xp3]

set_option maxHeartbeats 4000000 in
private theorem sol4 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 250) : P n := by
  refine ⟨xw n, ?_, ?_, ?_⟩ <;> interval_cases n <;> norm_num [xw, xp4]

set_option maxHeartbeats 4000000 in
private theorem sol5 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 300) : P n := by
  refine ⟨xw n, ?_, ?_, ?_⟩ <;> interval_cases n <;> norm_num [xw, xp5]

set_option maxHeartbeats 4000000 in
private theorem sol6 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 350) : P n := by
  refine ⟨xw n, ?_, ?_, ?_⟩ <;> interval_cases n <;> norm_num [xw, xp6]

set_option maxHeartbeats 4000000 in
private theorem sol7 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 400) : P n := by
  refine ⟨xw n, ?_, ?_, ?_⟩ <;> interval_cases n <;> norm_num [xw, xp7]

set_option maxHeartbeats 4000000 in
private theorem sol8 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 450) : P n := by
  refine ⟨xw n, ?_, ?_, ?_⟩ <;> interval_cases n <;> norm_num [xw, xp8]

set_option maxHeartbeats 4000000 in
private theorem sol9 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 500) : P n := by
  refine ⟨xw n, ?_, ?_, ?_⟩ <;> interval_cases n <;> norm_num [xw, xp9]

set_option maxHeartbeats 4000000 in
private theorem sol10 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 550) : P n := by
  refine ⟨xw n, ?_, ?_, ?_⟩ <;> interval_cases n <;> norm_num [xw, xp10]

set_option maxHeartbeats 4000000 in
private theorem sol11 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 600) : P n := by
  refine ⟨xw n, ?_, ?_, ?_⟩ <;> interval_cases n <;> norm_num [xw, xp11]

set_option maxHeartbeats 4000000 in
private theorem sol12 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 650) : P n := by
  refine ⟨xw n, ?_, ?_, ?_⟩ <;> interval_cases n <;> norm_num [xw, xp12]

set_option maxHeartbeats 4000000 in
private theorem sol13 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 700) : P n := by
  refine ⟨xw n, ?_, ?_, ?_⟩ <;> interval_cases n <;> norm_num [xw, xp13]

set_option maxHeartbeats 4000000 in
private theorem sol14 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 750) : P n := by
  refine ⟨xw n, ?_, ?_, ?_⟩ <;> interval_cases n <;> norm_num [xw, xp14]

set_option maxHeartbeats 4000000 in
private theorem sol15 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 800) : P n := by
  refine ⟨xw n, ?_, ?_, ?_⟩ <;> interval_cases n <;> norm_num [xw, xp15]

set_option maxHeartbeats 4000000 in
private theorem sol16 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 850) : P n := by
  refine ⟨xw n, ?_, ?_, ?_⟩ <;> interval_cases n <;> norm_num [xw, xp16]

set_option maxHeartbeats 4000000 in
private theorem sol17 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 900) : P n := by
  refine ⟨xw n, ?_, ?_, ?_⟩ <;> interval_cases n <;> norm_num [xw, xp17]

set_option maxHeartbeats 4000000 in
private theorem sol18 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 950) : P n := by
  refine ⟨xw n, ?_, ?_, ?_⟩ <;> interval_cases n <;> norm_num [xw, xp18]

set_option maxHeartbeats 4000000 in
private theorem sol19 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 1000) : P n := by
  refine ⟨xw n, ?_, ?_, ?_⟩ <;> interval_cases n <;> norm_num [xw, xp19]

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA218656_conjecture_2_R1.H1 := by
  intro n h1 h2
  rcases (by omega : (n ≤ 50) ∨ (51 ≤ n ∧ n ≤ 100) ∨ (101 ≤ n ∧ n ≤ 150) ∨ (151 ≤ n ∧ n ≤ 200) ∨ (201 ≤ n ∧ n ≤ 250) ∨ (251 ≤ n ∧ n ≤ 300) ∨ (301 ≤ n ∧ n ≤ 350) ∨ (351 ≤ n ∧ n ≤ 400) ∨ (401 ≤ n ∧ n ≤ 450) ∨ (451 ≤ n ∧ n ≤ 500) ∨ (501 ≤ n ∧ n ≤ 550) ∨ (551 ≤ n ∧ n ≤ 600) ∨ (601 ≤ n ∧ n ≤ 650) ∨ (651 ≤ n ∧ n ≤ 700) ∨ (701 ≤ n ∧ n ≤ 750) ∨ (751 ≤ n ∧ n ≤ 800) ∨ (801 ≤ n ∧ n ≤ 850) ∨ (851 ≤ n ∧ n ≤ 900) ∨ (901 ≤ n ∧ n ≤ 950) ∨ (951 ≤ n ∧ n ≤ 1000)) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact sol0 n h1 h
  · exact sol1 n h.1 h.2
  · exact sol2 n h.1 h.2
  · exact sol3 n h.1 h.2
  · exact sol4 n h.1 h.2
  · exact sol5 n h.1 h.2
  · exact sol6 n h.1 h.2
  · exact sol7 n h.1 h.2
  · exact sol8 n h.1 h.2
  · exact sol9 n h.1 h.2
  · exact sol10 n h.1 h.2
  · exact sol11 n h.1 h.2
  · exact sol12 n h.1 h.2
  · exact sol13 n h.1 h.2
  · exact sol14 n h.1 h.2
  · exact sol15 n h.1 h.2
  · exact sol16 n h.1 h.2
  · exact sol17 n h.1 h.2
  · exact sol18 n h.1 h.2
  · exact sol19 n h.1 h.2
