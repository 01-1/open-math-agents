import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R1
import Mathlib

/-!
Finite exclusions for the odd exponent of the sole repeated odd prime 5.
The odd core already supplies 3, so an odd prime two modulo three other
than 5 cannot occur in the simple support. We certify either its presence
in the core or a one-step path from a prime in the core.
-/

open scoped BigOperators Classical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_prime_mod3 one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup mod_of_dvd_odd)

-- Fixed-depth modular powering adapted from the merged search certificates.
private def modPower (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, a, e => (modPower m f a (e / 16)) ^ 16 * a ^ (e % 16) % m

private theorem modPower_eq (m : ℕ) : ∀ f a e : ℕ, e < 16 ^ f → modPower m f a e = a ^ e % m
  | 0, a, e, h => by
    have he : e = 0 := by simpa using h
    rw [he, pow_zero]
    rfl
  | f + 1, a, e, h => by
    have hlt : e / 16 < 16 ^ f := by
      rw [pow_succ] at h
      omega
    unfold modPower
    rw [modPower_eq m f a (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

-- Lucas's criterion uses the same modular power routine as the divisor checks.
private theorem prime_of_cert {p a : ℕ} {L : List ℕ} (hp : 1 < p) (hprod : p-1=L.prod)
    (depth : p-1 < 16^9) (hfull : modPower p 9 a (p-1)=1)
    (hall : ∀ q ∈ L, modPower p 9 a ((p-1)/q) ≠ 1)
    (hprime : ∀ q ∈ L, q.Prime) : p.Prime := by
  have cast_power (n : ℕ) (hn : n < 16^9) :
      (modPower p 9 a n : ZMod p) = (a : ZMod p)^n := by
    rw [modPower_eq _ _ _ _ hn, ZMod.natCast_mod, Nat.cast_pow]
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull,Nat.cast_one] using (cast_power (p-1) depth).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have eq : q=x := (Nat.prime_dvd_prime_iff_eq hq (hprime x hx)).mp hqx
    subst x
    have small : (p-1)/q < 16^9 := (Nat.div_le_self ..).trans_lt depth
    have hc : (modPower p 9 a ((p-1)/q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power _ small,h,Nat.cast_one]
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hc
    have hlt : modPower p 9 a ((p-1)/q) < p := by
      rw [modPower_eq _ _ _ _ small]
      exact Nat.mod_lt _ (by omega)
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt hp] using hm)

private theorem divides_shift {w d : ℕ} (hsize : d < 16^3)
    (hmod : (modPower w 3 5 d + 1) % w = 0) : w ∣ 1 + (5 : ℕ)^d := by
  rw [modPower_eq _ _ _ _ hsize] at hmod
  apply Nat.dvd_of_mod_eq_zero
  simpa only [Nat.add_comm 1, Nat.mod_add_mod] using hmod

private def directRows : List (ℕ × ℕ) := [
  (859, 34361), (877, 566465879909), (883, 145105081829), (967, 441496573787),
  (997, 3989), (1033, 208667), (1063, 4947203), (1069, 568709),
  (1093, 21488381), (1117, 494873447), (1129, 4324147991321), (1153, 123624152681),
  (1237, 101441423), (1291, 16788429947), (1297, 2931221), (1321, 29063),
  (1327, 1518089), (1399, 4924481), (1423, 22769), (1429, 69292636556141452469),
  (1447, 5824860568343), (1471, 3236201), (1483, 1159968594593483), (1531, 5637143),
  (1543, 400794425903), (1549, 78859085027), (1597, 6389), (1627, 38917841),
  (1669, 3974175602863215762281), (1693, 478096353509), (1753, 8181763971625001), (1783, 3188349499043),
  (1789, 497536772009), (1867, 141477527), (1879, 5971463), (1951, 78041),
  (1987, 7949), (2017, 8069), (2143, 47147), (2221, 62189),
  (2287, 119527769), (2311, 6382861829), (2341, 2355047), (2383, 667241),
  (2437, 9749), (2467, 409523), (2593, 57047), (2647, 10589),
  (2671, 58763), (2677, 43153241), (2689, 57254189), (2707, 157007),
  (2713, 1110691349), (2731, 1420121), (2767, 11069), (2791, 1401083),
  (2803, 186943283), (2833, 45329), (2851, 348409307), (2887, 5485301),
  (2917, 186689), (2953, 100403), (2971, 243623)
]

private structure SuccessorRow where
  exponent : ℕ
  root : ℕ
  forbiddenDivisor : ℕ
  base : ℕ
  factors : List ℕ

private def successorRows : List SuccessorRow := [
  ⟨919, 1951680301, 11, 6, [2, 2, 3, 5, 5, 919, 7079]⟩,
  ⟨1087, 84787, 21197, 2, [2, 3, 13, 1087]⟩,
  ⟨1123, 40429, 4043, 14, [2, 2, 3, 3, 1123]⟩,
  ⟨1201, 7207, 17, 3, [2, 3, 1201]⟩,
  ⟨1249, 367207, 197, 3, [2, 3, 7, 7, 1249]⟩,
  ⟨1381, 1143469, 114347, 2, [2, 2, 3, 3, 23, 1381]⟩,
  ⟨1453, 5902087, 71, 3, [2, 3, 677, 1453]⟩,
  ⟨1567, 9403, 2351, 3, [2, 3, 1567]⟩,
  ⟨1621, 2120269, 212027, 2, [2, 2, 3, 109, 1621]⟩,
  ⟨1663, 12333895603, 1317161, 3, [2, 3, 7, 41, 59, 73, 1663]⟩,
  ⟨1699, 20389, 2039, 6, [2, 2, 3, 1699]⟩,
  ⟨1723, 652420843, 163105211, 2, [2, 3, 223, 283, 1723]⟩,
  ⟨1777, 47989663, 29, 3, [2, 3, 7, 643, 1777]⟩,
  ⟨1801, 108061, 71, 2, [2, 2, 3, 5, 1801]⟩,
  ⟨1873, 6259567, 391223, 3, [2, 3, 557, 1873]⟩,
  ⟨2029, 1916467603, 479116901, 2, [2, 3, 7, 43, 523, 2029]⟩,
  ⟨2083, 341157907, 85289477, 3, [2, 3, 3, 3, 3, 3, 337, 2083]⟩,
  ⟨2089, 168995923, 42248981, 2, [2, 3, 97, 139, 2089]⟩,
  ⟨2203, 275145889, 27514589, 11, [2, 2, 2, 2, 2, 3, 1301, 2203]⟩,
  ⟨2347, 63284509, 6328451, 2, [2, 2, 3, 3, 7, 107, 2347]⟩
]

/-- Exponent divisors with a certified obstruction. -/
private def excludedExponents : List ℕ := directRows.map Prod.fst ++ successorRows.map (·.exponent)

set_option maxRecDepth 14000 in
private theorem directChecks : directRows.all (fun row =>
    decide (row.2 % 6 = 5 ∧ row.2 % 5 ≠ 0 ∧ row.1 < 16^3) &&
      ((modPower row.2 3 5 row.1+1) % row.2 == 0)) = true := by
  decide +kernel

set_option maxRecDepth 14000 in
private theorem successorChecks : successorRows.all (fun row =>
    decide (row.forbiddenDivisor % 6 = 5 ∧ row.forbiddenDivisor % 5 ≠ 0 ∧
      row.root ≠ 2 ∧ row.root ≠ 5 ∧ row.exponent < 16^3 ∧
      row.forbiddenDivisor ∣ row.root+1) &&
      ((modPower row.root 3 5 row.exponent+1) % row.root == 0)) = true := by
  decide +kernel

set_option maxRecDepth 15000 in
private theorem successorPrimeChecks : successorRows.all (fun row =>
    let p := row.root
    let a := row.base
    let fs := row.factors
    decide (1 < p ∧ p-1 = fs.prod ∧ p-1 < 16^9) &&
      (modPower p 9 a (p-1) == 1) &&
      fs.all (fun q => modPower p 9 a ((p-1)/q) != 1)) = true := by
  decide +kernel

private def smallFactors : List ℕ := [2, 3, 5, 7, 13, 23, 41, 43, 59, 73, 97, 107, 109, 139, 223, 283, 337, 523, 557, 643, 677, 919, 1087, 1123, 1201, 1249, 1301, 1381, 1453, 1567, 1621, 1663, 1699, 1723, 1777, 1801, 1873, 2029, 2083, 2089, 2203, 2347, 7079]

private theorem factor_coverage : successorRows.all
    (fun row => row.factors.all smallFactors.contains) = true := by decide +kernel

private theorem smallFactor_prime {p : ℕ} (hp : p ∈ smallFactors) : p.Prime := by
  simp only [smallFactors, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Each certified divisor is incompatible with an odd exponent of the sole repeated odd prime 5. -/
theorem excluded_not_dvd {n d : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyFive : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (oddExp : Odd (n.factorization 5)) (listed : d ∈ excludedExponents) :
    ¬ d ∣ n.factorization 5 := by
  intro hd
  obtain ⟨hS, _, balance⟩ := setup perfect onlyFive
  obtain ⟨step, _, _, _, _, _, seed, disjoint⟩ :=
    facts hS (hK5 (n.factorization 5)) balance
  have three : 3 ∣ 1 + (5 : ℕ) ^ n.factorization 5 := (by decide : (3 : ℕ) ∣ 1+5).trans
    (by simpa only [one_pow] using oddExp.nat_add_dvd_pow_add_pow (1 : ℕ) 5)
  have lift : 1+(5 : ℕ)^d ∣ 1+5^n.factorization 5 :=
    one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd hd (Nat.odd_iff.mp oddExp))
  let S := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  have impossible {w : ℕ} (h6 : w%6=5) (h5 : w%5≠0)
      (member : ∀ q, q.Prime → q ≠ 2 → q ≠ 5 → q∣w → q ∈ S) : False := by
    obtain ⟨q,hq,hqd,hq3⟩ := exists_prime_mod3 w (by omega)
    have hq2 : q ≠ 2 := by
      rintro rfl
      have := Nat.mod_eq_zero_of_dvd hqd
      omega
    have hq5 : q ≠ 5 := by rintro rfl; exact h5 (Nat.mod_eq_zero_of_dvd hqd)
    exact disjoint 3 Nat.prime_three (by decide) (by decide) three q
      (member q hq hq2 hq5 hqd) (by omega)
  simp only [excludedExponents, List.mem_append, List.mem_map] at listed
  rcases listed with first | next
  · obtain ⟨⟨p,w⟩,hw,rfl⟩ := first
    have hcheck := List.all_eq_true.mp directChecks (p,w) hw
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
    obtain ⟨⟨h6,h5,hsize⟩, hmod⟩ := hcheck
    exact impossible h6 h5 (fun q hq hq2 hq5 hqw =>
      seed q hq hq2 (by simpa using hq5) (hqw.trans ((divides_shift hsize hmod).trans lift)))
  · obtain ⟨row,hrow,rfl⟩ := next
    have hcheck := List.all_eq_true.mp successorChecks row hrow
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
    obtain ⟨⟨h6,h5,hr2,hr5,hsize,hwD⟩,hmod⟩ := hcheck
    have hcert := List.all_eq_true.mp successorPrimeChecks row hrow
    dsimp only at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, bne_iff_ne, ne_eq] at hcert
    obtain ⟨⟨⟨hp, hprod, hdepth⟩, hfull⟩, hall⟩ := hcert
    have hr : row.root.Prime := prime_of_cert hp hprod hdepth hfull hall (fun q hq =>
      smallFactor_prime (List.contains_iff_mem.mp
        (List.all_eq_true.mp (List.all_eq_true.mp factor_coverage row hrow) q hq)))
    have hrMem := seed row.root hr hr2 (by simpa using hr5) ((divides_shift hsize hmod).trans lift)
    exact impossible h6 h5 (fun q hq hq2 hq5 hqw =>
      step q hq hq2 (by simpa using hq5) row.root hrMem (hqw.trans hwD))

/-- The surviving prime bases up to 3000. -/
private def remainingExponents : List ℕ := [
  907, 937, 991, 1009, 1021, 1039, 1051, 1171, 1213, 1231,
  1279, 1303, 1459, 1489, 1579, 1609, 1657, 1741, 1747, 1759,
  1831, 1861, 1933, 1993, 1999, 2011, 2053, 2113, 2131, 2137,
  2161, 2179, 2239, 2251, 2269, 2281, 2293, 2371, 2377, 2389,
  2473, 2503, 2521, 2539, 2551, 2557, 2617, 2659, 2683, 2719,
  2749, 2797, 2857
]

private def candidates : List (ℕ × ℕ) := [
  (0, 1), (1, 5), (2, 13), (3, 1), (4, 1), (5, 7), (6, 5), (7, 17), (8, 1), (9, 11),
  (10, 1), (11, 5), (12, 7), (13, 1), (14, 23), (15, 13), (16, 5), (17, 31), (18, 1), (19, 7),
  (20, 11), (21, 5), (22, 1), (23, 1), (24, 17), (25, 1), (26, 5), (27, 1), (28, 13), (29, 1),
  (30, 1), (31, 5), (32, 1), (33, 7), (34, 1), (35, 1), (36, 5), (37, 23), (38, 1), (39, 1),
  (40, 7), (41, 5), (42, 11), (43, 1), (44, 1), (45, 1), (46, 5), (47, 7), (48, 31), (49, 1),
  (50, 19), (51, 5), (52, 1), (53, 11), (54, 7), (55, 29), (56, 5), (57, 1), (58, 17), (59, 1),
  (60, 23), (61, 5), (62, 1), (63, 1), (64, 11), (65, 1), (66, 5), (67, 13), (68, 7), (69, 19),
  (70, 1), (71, 5), (72, 1), (73, 1), (74, 1), (75, 7), (76, 5), (77, 1), (78, 1), (79, 31),
  (80, 13), (81, 5), (82, 7), (83, 23), (84, 29), (85, 37), (86, 5), (87, 1), (88, 19), (89, 7),
  (90, 1), (91, 5), (92, 17), (93, 13), (94, 1), (95, 1), (96, 5), (97, 11), (98, 1), (99, 1),
  (100, 1), (101, 5), (102, 1), (103, 7), (104, 1), (105, 1), (106, 5), (107, 19), (108, 11), (109, 17),
  (110, 7), (111, 5), (112, 1), (113, 29), (114, 1), (115, 1), (116, 5), (117, 7), (118, 1), (119, 11),
  (120, 1), (121, 5), (122, 37), (123, 1), (124, 7), (125, 1), (126, 5), (127, 1), (128, 1), (129, 23),
  (130, 11), (131, 5), (132, 13), (133, 1), (134, 1), (135, 1), (136, 5), (137, 41), (138, 7), (139, 1),
  (140, 1), (141, 5), (142, 29), (143, 17), (144, 1), (145, 7), (146, 5), (147, 1), (148, 1), (149, 1),
  (150, 1), (151, 5), (152, 7), (153, 1), (154, 1), (155, 1), (156, 5), (157, 1), (158, 13), (159, 7),
  (160, 17), (161, 5), (162, 1), (163, 11), (164, 19), (165, 43), (166, 5), (167, 1), (168, 1), (169, 1),
  (170, 1), (171, 5), (172, 31), (173, 7), (174, 11), (175, 23), (176, 5), (177, 17), (178, 41), (179, 1),
  (180, 7), (181, 5), (182, 1), (183, 19), (184, 13), (185, 11), (186, 5), (187, 7), (188, 1), (189, 1),
  (190, 1), (191, 5), (192, 1), (193, 1), (194, 7), (195, 1), (196, 5), (197, 13), (198, 23), (199, 1),
  (200, 29), (201, 5), (202, 19), (203, 31), (204, 1), (205, 1), (206, 5), (207, 11), (208, 7), (209, 1),
  (210, 13), (211, 5), (212, 1), (213, 1), (214, 1), (215, 7), (216, 5), (217, 1), (218, 11), (219, 41),
  (220, 1), (221, 5), (222, 7), (223, 13), (224, 1), (225, 47), (226, 5), (227, 1), (228, 17), (229, 7),
  (230, 1), (231, 5), (232, 1), (233, 37), (234, 31), (235, 1), (236, 5), (237, 1), (238, 1), (239, 1),
  (240, 11), (241, 5), (242, 1), (243, 7), (244, 23), (245, 17), (246, 5), (247, 1), (248, 1), (249, 13),
  (250, 7), (251, 5), (252, 1), (253, 1), (254, 1), (255, 1), (256, 5), (257, 7), (258, 29), (259, 19),
  (260, 41), (261, 5), (262, 11), (263, 1), (264, 7), (265, 31), (266, 5), (267, 23), (268, 1), (269, 1),
  (270, 37), (271, 5), (272, 47), (273, 11), (274, 1), (275, 13), (276, 5), (277, 1), (278, 7), (279, 17),
  (280, 1), (281, 5), (282, 1), (283, 1), (284, 11), (285, 7), (286, 5), (287, 29), (288, 13), (289, 1),
  (290, 23), (291, 5), (292, 7), (293, 1), (294, 43), (295, 11), (296, 5), (297, 19), (298, 1), (299, 7),
  (300, 1), (301, 5), (302, 1), (303, 1), (304, 1), (305, 1), (306, 5), (307, 37), (308, 1), (309, 1),
  (310, 1), (311, 5), (312, 1), (313, 7), (314, 13), (315, 1), (316, 5), (317, 11), (318, 1), (319, 47),
  (320, 7), (321, 5), (322, 1), (323, 1), (324, 1), (325, 53), (326, 5), (327, 7), (328, 11), (329, 1),
  (330, 17), (331, 5), (332, 1), (333, 1), (334, 7), (335, 19), (336, 5), (337, 43), (338, 1), (339, 11),
  (340, 13), (341, 5), (342, 41), (343, 1), (344, 37), (345, 29), (346, 5), (347, 17), (348, 7), (349, 1),
  (350, 11), (351, 5), (352, 1), (353, 13), (354, 19), (355, 7), (356, 5)
]

set_option maxRecDepth 15000 in
private theorem candidate_domain : candidates.map Prod.fst = List.range 357 := by decide +kernel

set_option maxRecDepth 15000 in
private theorem candidate_checks : candidates.all (fun row =>
    let q := 859+6*row.1
    (decide (1 < row.2 ∧ row.2 < q) && q % row.2 == 0) ||
      (excludedExponents.contains q || remainingExponents.contains q)) = true := by
  decide +kernel

private theorem cover (i : Fin 357) : let q := 859+6*i.val
    q.Prime → q ∈ excludedExponents ∨ q ∈ remainingExponents := by
  intro q hp
  have hi : i.val ∈ candidates.map Prod.fst := by
    rw [candidate_domain]
    exact List.mem_range.mpr i.isLt
  obtain ⟨c, hc, hcj⟩ := List.mem_map.mp hi
  have h := List.all_eq_true.mp candidate_checks c hc
  dsimp only at h
  rw [hcj, Bool.or_eq_true] at h
  rcases h with bad | good
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at bad
    have he := (hp.dvd_iff_eq (ne_of_gt bad.1.1)).mp (Nat.dvd_of_mod_eq_zero bad.2)
    exact (bad.1.2.ne he.symm).elim
  · simpa only [Bool.or_eq_true, List.contains_iff_mem] using good

private def bounded (bases : ℕ → Prop) : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) →
    (∃ p k : ℕ, p.Prime ∧ 859 ≤ p ∧ p % 6 = 1 ∧ 0 < k ∧ p^k = n.factorization 5 ∧ bases p) →
    Even (padicValNat 2 n) →
    (∀ r ∈ ({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32} : Finset ℕ),
      padicValNat 2 n % 2^(r+1) ≠ 2^r) → padicValNat 2 n ≤ A

/-- Surviving prime bases in the finite range. -/
def H1 : Prop := bounded (· ∈ remainingExponents)

/-- Prime bases beyond the finite range. -/
def H2 : Prop := bounded (3000 < ·)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R1.H2 := by
  rintro ⟨A, finite⟩ ⟨B, tail⟩
  refine ⟨max A B, ?_⟩
  rintro n perfect onlyFive ⟨p,k,hp,hlo,hmod,hk,eq⟩ evenA avoid
  by_cases large : 3000 < p
  · exact (tail n perfect onlyFive ⟨p,k,hp,hlo,hmod,hk,eq,large⟩ evenA avoid).trans
      (le_max_right A B)
  let i : Fin 357 := ⟨(p-859)/6, by omega⟩
  have same : 859+6*i.val=p := by dsimp [i]; omega
  have cases := cover i
  dsimp only at cases
  rw [same] at cases
  have oddExp : Odd (n.factorization 5) := eq ▸ (hp.odd_of_ne_two (by omega)).pow
  have divExp : p ∣ n.factorization 5 := eq ▸ dvd_pow_self p hk.ne'
  rcases cases hp with excluded | remains
  · exact (excluded_not_dvd perfect onlyFive oddExp excluded divExp).elim
  · exact (finite n perfect onlyFive ⟨p,k,hp,hlo,hmod,hk,eq,remains⟩ evenA avoid).trans
      (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R1_H2_R1
