import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

 /- Eight of the twenty-one lifts of q = 461 mod 9450 have column 21 as a witness.
 The reduction transports eight finite digit-parity certificates to all exponents
 in the corresponding infinite progressions via PanPapag's periodic_column.
 The falling-factorial word follows the merged column-20 reduction by volskew90. -/
namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem falling21 (x B : ℕ) (hx : 0 < x) (hB : B = 36893488147419103232) :
    ([(false, 0), (false, 2432902008176640000), (true, 28140540110657503232), (false, 13803759753640703999), (true, 24022556902268114432), (false, 8037811822645051775), (true, 33293508629471496032), (false, 1206647803780373359), (true, 36582154504257712592), (false, 63030812099294895), (true, 36883345847553591782), (false, 1307535010540394), (true, 36893352562236203702), (false, 11310276995380), (true, 36893487391307918732), (false, 40171771629), (true, 36893488145746822412), (false, 53327945), (true, 36893488147417846382), (false, 20614), (true, 36893488147419103022), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 21 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 36893488147419103022) 20614) 36893488147417846382) 53327945) 36893488145746822412) 40171771629) 36893487391307918732) 11310276995380) 36893352562236203702) 1307535010540394) 36883345847553591782) 63030812099294895) 36582154504257712592) 1206647803780373359) 33293508629471496032) 8037811822645051775) 24022556902268114432) 13803759753640703999) 28140540110657503232) 2432902008176640000) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      rw [hB]
      apply Int.ofNat_inj.mp
      norm_num [Nat.descFactorial]
      simp (disch := omega) only [Nat.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      ring


private lemma extend_pow_mod {n r d m s : ℕ} (b : ℕ) (h : 2^n ≡ r [MOD d])
    (hm : n+n+b = m) (hs : (r*r*2^b)%d = s) : 2^m ≡ s [MOD d] := by
  subst m s
  rw [pow_add, pow_add]
  exact ((h.mul h).mul (Nat.ModEq.refl _)).trans (Nat.mod_modEq _ _).symm


private lemma period21 : 2^321489000 ≡ 1 [MOD 194896477400625] := by
  have h1 : 2^1 ≡ 2 [MOD 194896477400625] := by decide
  have h2 : 2^2 ≡ 4 [MOD 194896477400625] := extend_pow_mod 0 h1 (by decide) (by decide)
  have h4 : 2^4 ≡ 16 [MOD 194896477400625] := extend_pow_mod 0 h2 (by decide) (by decide)
  have h9 : 2^9 ≡ 512 [MOD 194896477400625] := extend_pow_mod 1 h4 (by decide) (by decide)
  have h19 : 2^19 ≡ 524288 [MOD 194896477400625] := extend_pow_mod 1 h9 (by decide) (by decide)
  have h38 : 2^38 ≡ 274877906944 [MOD 194896477400625] := extend_pow_mod 0 h19 (by decide) (by decide)
  have h76 : 2^76 ≡ 168219080945386 [MOD 194896477400625] := extend_pow_mod 0 h38 (by decide) (by decide)
  have h153 : 2^153 ≡ 105260737835492 [MOD 194896477400625] := extend_pow_mod 1 h76 (by decide) (by decide)
  have h306 : 2^306 ≡ 134783495847064 [MOD 194896477400625] := extend_pow_mod 0 h153 (by decide) (by decide)
  have h613 : 2^613 ≡ 3368542810817 [MOD 194896477400625] := extend_pow_mod 1 h306 (by decide) (by decide)
  have h1226 : 2^1226 ≡ 49596330575614 [MOD 194896477400625] := extend_pow_mod 0 h613 (by decide) (by decide)
  have h2452 : 2^2452 ≡ 20462013665746 [MOD 194896477400625] := extend_pow_mod 0 h1226 (by decide) (by decide)
  have h4905 : 2^4905 ≡ 115658740263032 [MOD 194896477400625] := extend_pow_mod 1 h2452 (by decide) (by decide)
  have h9811 : 2^9811 ≡ 145749962096048 [MOD 194896477400625] := extend_pow_mod 1 h4905 (by decide) (by decide)
  have h19622 : 2^19622 ≡ 42226353719554 [MOD 194896477400625] := extend_pow_mod 0 h9811 (by decide) (by decide)
  have h39244 : 2^39244 ≡ 163962929280166 [MOD 194896477400625] := extend_pow_mod 0 h19622 (by decide) (by decide)
  have h78488 : 2^78488 ≡ 127945409892556 [MOD 194896477400625] := extend_pow_mod 0 h39244 (by decide) (by decide)
  have h156977 : 2^156977 ≡ 84852451765022 [MOD 194896477400625] := extend_pow_mod 1 h78488 (by decide) (by decide)
  have h313954 : 2^313954 ≡ 104503647004234 [MOD 194896477400625] := extend_pow_mod 0 h156977 (by decide) (by decide)
  have h627908 : 2^627908 ≡ 72717070301131 [MOD 194896477400625] := extend_pow_mod 0 h313954 (by decide) (by decide)
  have h1255816 : 2^1255816 ≡ 100889117644786 [MOD 194896477400625] := extend_pow_mod 0 h627908 (by decide) (by decide)
  have h2511632 : 2^2511632 ≡ 25391338273921 [MOD 194896477400625] := extend_pow_mod 0 h1255816 (by decide) (by decide)
  have h5023265 : 2^5023265 ≡ 160044683874107 [MOD 194896477400625] := extend_pow_mod 1 h2511632 (by decide) (by decide)
  have h10046531 : 2^10046531 ≡ 86251607669273 [MOD 194896477400625] := extend_pow_mod 1 h5023265 (by decide) (by decide)
  have h20093062 : 2^20093062 ≡ 60952880403529 [MOD 194896477400625] := extend_pow_mod 0 h10046531 (by decide) (by decide)
  have h40186125 : 2^40186125 ≡ 110505277848932 [MOD 194896477400625] := extend_pow_mod 1 h20093062 (by decide) (by decide)
  have h80372250 : 2^80372250 ≡ 63866781948124 [MOD 194896477400625] := extend_pow_mod 0 h40186125 (by decide) (by decide)
  have h160744500 : 2^160744500 ≡ 68786992023751 [MOD 194896477400625] := extend_pow_mod 0 h80372250 (by decide) (by decide)
  have h321489000 : 2^321489000 ≡ 1 [MOD 194896477400625] := extend_pow_mod 0 h160744500 (by decide) (by decide)
  exact h321489000


/-- Eight finite binary-weight checks, one representative for each progression. -/
def H1 : Prop := ∀ r ∈ ([1496345, 32114345, 62732345, 154586345, 277058345, 430148345, 460766345, 552620345] : List ℕ),
  (Nat.digits 2 ((2 ^ r).descFactorial 21 / 194896477400625)).count 1 % 2 = 0

/-- Only indices outside the eight column-21 progressions still need a witness. -/
def H2 : Prop := ∀ q : ℕ, q % 9450 = 461 → (q / 9450) % 21 ∉ ([0, 1, 2, 5, 9, 14, 15, 18] : List ℕ) →
  ∃ k ∈ List.range' 1 (2 ^ (3240*q+2705)),
    OeisA249609.isEvil ((2 ^ (3240*q+2705)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro hc rest q hq
  by_cases hi : q / 9450 % 21 ∈ ([0, 1, 2, 5, 9, 14, 15, 18] : List ℕ)
  · have ht : 65 ≤ 3240*q+2705 := by omega
    have hrow : 21 ≤ 2 ^ (3240*q+2705) := le_trans (by decide : 21 ≤ 2^5)
      (Nat.pow_le_pow_right (by decide) (by omega))
    apply witness _ 21 (by decide) hrow
    apply (periodic_column (t := 65) (l := 321489000) (d := 194896477400625)
      (z := 18) (ds := ([(false, 0), (false, 2432902008176640000), (true, 28140540110657503232), (false, 13803759753640703999), (true, 24022556902268114432), (false, 8037811822645051775), (true, 33293508629471496032), (false, 1206647803780373359), (true, 36582154504257712592), (false, 63030812099294895), (true, 36883345847553591782), (false, 1307535010540394), (true, 36893352562236203702), (false, 11310276995380), (true, 36893487391307918732), (false, 40171771629), (true, 36893488145746822412), (false, 53327945), (true, 36893488147417846382), (false, 20614), (true, 36893488147419103022), (false, 0)] : List (Bool × ℕ))) ht (by decide) period21 (by decide)
      (fun e => by rw [pow_add]; exact falling21 (2 ^ e) (2 ^ 65) (by positivity) (by decide))
      (by decide)).2
    apply hc
    have heq : (3240*q+2705-65) % 642978000 + 65 =
        1496345 + 30618000 * (q / 9450 % 21) := by omega
    rw [heq]
    generalize q / 9450 % 21 = i at hi ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact rest q hq hi

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
