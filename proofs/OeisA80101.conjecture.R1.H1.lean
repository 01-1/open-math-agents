import OMAReductions.R_OeisA80101_conjecture_R1

namespace OeisA80101H1Proof

open Real

/-- The primes up to `1516 = ⌊√2300000⌋`. -/
def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
  313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
  509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
  617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
  727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
  829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
  947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049,
  1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
  1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283,
  1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
  1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511]

/-- Each prime power `p ^ k ≤ 2300000` with `k ≥ 2`, paired with the least prime above it. -/
def P : List (ℕ × ℕ) := [(4, 5), (8, 11), (9, 11), (16, 17), (25, 29), (27, 29),
  (32, 37), (49, 53), (64, 67), (81, 83), (121, 127), (125, 127),
  (128, 131), (169, 173), (243, 251), (256, 257), (289, 293), (343, 347),
  (361, 367), (512, 521), (529, 541), (625, 631), (729, 733), (841, 853),
  (961, 967), (1024, 1031), (1331, 1361), (1369, 1373), (1681, 1693), (1849, 1861),
  (2048, 2053), (2187, 2203), (2197, 2203), (2209, 2213), (2401, 2411), (2809, 2819),
  (3125, 3137), (3481, 3491), (3721, 3727), (4096, 4099), (4489, 4493), (4913, 4919),
  (5041, 5051), (5329, 5333), (6241, 6247), (6561, 6563), (6859, 6863), (6889, 6899),
  (7921, 7927), (8192, 8209), (9409, 9413), (10201, 10211), (10609, 10613), (11449, 11467),
  (11881, 11887), (12167, 12197), (12769, 12781), (14641, 14653), (15625, 15629), (16129, 16139),
  (16384, 16411), (16807, 16811), (17161, 17167), (18769, 18773), (19321, 19333), (19683, 19687),
  (22201, 22229), (22801, 22807), (24389, 24391), (24649, 24659), (26569, 26573), (27889, 27893),
  (28561, 28571), (29791, 29803), (29929, 29947), (32041, 32051), (32761, 32771), (32768, 32771),
  (36481, 36493), (37249, 37253), (38809, 38821), (39601, 39607), (44521, 44531), (49729, 49739),
  (50653, 50671), (51529, 51539), (52441, 52453), (54289, 54293), (57121, 57131), (58081, 58099),
  (59049, 59051), (63001, 63029), (65536, 65537), (66049, 66067), (68921, 68927), (69169, 69191),
  (72361, 72367), (73441, 73453), (76729, 76733), (78125, 78137), (78961, 78977), (79507, 79531),
  (80089, 80107), (83521, 83537), (85849, 85853), (94249, 94253), (96721, 96731), (97969, 97973),
  (100489, 100493), (103823, 103837), (109561, 109567), (113569, 113591), (117649, 117659), (120409, 120413),
  (121801, 121843), (124609, 124633), (128881, 128903), (130321, 130337), (131072, 131101), (134689, 134699),
  (139129, 139133), (143641, 143651), (146689, 146701), (148877, 148891), (151321, 151337), (157609, 157627),
  (160801, 160807), (161051, 161053), (167281, 167309), (175561, 175573), (177147, 177167), (177241, 177257),
  (185761, 185767), (187489, 187507), (192721, 192737), (196249, 196271), (201601, 201611), (205379, 205391),
  (208849, 208877), (212521, 212557), (214369, 214373), (218089, 218107), (226981, 226991), (229441, 229459),
  (237169, 237173), (241081, 241093), (249001, 249017), (253009, 253013), (259081, 259099), (262144, 262147),
  (271441, 271451), (273529, 273551), (279841, 279847), (292681, 292693), (299209, 299213), (300763, 300779),
  (310249, 310273), (316969, 316991), (323761, 323767), (326041, 326057), (332929, 332933), (344569, 344587),
  (351649, 351653), (357911, 357913), (358801, 358811), (361201, 361211), (368449, 368453), (371293, 371299),
  (375769, 375773), (380689, 380707), (383161, 383171), (389017, 389023), (390625, 390647), (398161, 398171),
  (410881, 410899), (413449, 413461), (418609, 418631), (426409, 426421), (434281, 434293), (436921, 436957),
  (452929, 452953), (458329, 458333), (466489, 466517), (477481, 477497), (491401, 491417), (493039, 493043),
  (502681, 502687), (516961, 516973), (524288, 524309), (528529, 528559), (531441, 531457), (537289, 537307),
  (546121, 546137), (552049, 552053), (564001, 564013), (571787, 571789), (573049, 573101), (579121, 579133),
  (591361, 591377), (597529, 597539), (619369, 619373), (635209, 635249), (654481, 654491), (657721, 657743),
  (674041, 674057), (677329, 677333), (683929, 683933), (687241, 687277), (703921, 703943), (704969, 704983),
  (707281, 707293), (727609, 727613), (734449, 734471), (737881, 737887), (744769, 744791), (769129, 769147),
  (776161, 776173), (779689, 779693), (786769, 786803), (822649, 822667), (823543, 823547), (829921, 829949),
  (844561, 844601), (863041, 863047), (877969, 877997), (885481, 885487), (896809, 896837), (908209, 908213),
  (912673, 912727), (923521, 923539), (935089, 935093), (942841, 942847), (954529, 954539), (966289, 966293),
  (982081, 982087), (994009, 994013), (1018081, 1018091), (1026169, 1026197), (1030301, 1030307), (1038361, 1038383),
  (1042441, 1042451), (1048576, 1048583), (1062961, 1062977), (1067089, 1067137), (1079521, 1079527), (1092727, 1092731),
  (1100401, 1100419), (1104601, 1104613), (1125721, 1125739), (1129969, 1129991), (1142761, 1142773), (1181569, 1181573),
  (1190281, 1190291), (1194649, 1194659), (1203409, 1203421), (1216609, 1216619), (1225043, 1225061), (1229881, 1229897),
  (1247689, 1247693), (1261129, 1261133), (1274641, 1274671), (1295029, 1295033), (1324801, 1324819), (1329409, 1329437),
  (1352569, 1352597), (1371241, 1371259), (1394761, 1394777), (1408969, 1408987), (1419857, 1419877), (1423249, 1423259),
  (1442401, 1442411), (1442897, 1442899), (1471369, 1471397), (1481089, 1481099), (1495729, 1495751), (1510441, 1510469),
  (1515361, 1515377), (1530169, 1530173), (1560001, 1560007), (1585081, 1585093), (1594323, 1594331), (1630729, 1630763),
  (1635841, 1635863), (1646089, 1646101), (1661521, 1661549), (1666681, 1666711), (1682209, 1682237), (1692601, 1692629),
  (1697809, 1697827), (1708249, 1708283), (1739761, 1739767), (1745041, 1745057), (1760929, 1760947), (1771561, 1771607),
  (1852321, 1852327), (1868689, 1868693), (1874161, 1874177), (1885129, 1885151), (1907161, 1907189), (1953125, 1953151),
  (1957201, 1957243), (1985281, 1985287), (2024929, 2024933), (2036329, 2036339), (2042041, 2042059), (2048383, 2048413),
  (2053489, 2053507), (2070721, 2070737), (2093809, 2093813), (2097152, 2097169), (2105401, 2105407), (2111209, 2111231),
  (2128681, 2128697), (2163841, 2163851), (2193361, 2193371), (2199289, 2199299), (2211169, 2211179), (2217121, 2217143),
  (2229049, 2229083), (2247001, 2247019), (2248091, 2248117), (2283121, 2283137)]

def W : List ℕ := [5, 11, 17, 29, 37, 53, 67, 83, 127, 131, 173, 251,
  257, 293, 347, 367, 521, 541, 631, 733, 853, 967, 1031, 1361,
  1373, 1693, 1861, 2053, 2203, 2213, 2411, 2819, 3137, 3491, 3727, 4099,
  4493, 4919, 5051, 5333, 6247, 6563, 6863, 6899, 7927, 8209, 9413, 10211,
  10613, 11467, 11887, 12197, 12781, 14653, 15629, 16139, 16411, 16811, 17167, 18773,
  19333, 19687, 22229, 22807, 24391, 24659, 26573, 27893, 28571, 29803, 29947, 32051,
  32771, 36493, 37253, 38821, 39607, 44531, 49739, 50671, 51539, 52453, 54293, 57131,
  58099, 59051, 63029, 65537, 66067, 68927, 69191, 72367, 73453, 76733, 78137, 78977,
  79531, 80107, 83537, 85853, 94253, 96731, 97973, 100493, 103837, 109567, 113591, 117659,
  120413, 121843, 124633, 128903, 130337, 131101, 134699, 139133, 143651, 146701, 148891, 151337,
  157627, 160807, 161053, 167309, 175573, 177167, 177257, 185767, 187507, 192737, 196271, 201611,
  205391, 208877, 212557, 214373, 218107, 226991, 229459, 237173, 241093, 249017, 253013, 259099,
  262147, 271451, 273551, 279847, 292693, 299213, 300779, 310273, 316991, 323767, 326057, 332933,
  344587, 351653, 357913, 358811, 361211, 368453, 371299, 375773, 380707, 383171, 389023, 390647,
  398171, 410899, 413461, 418631, 426421, 434293, 436957, 452953, 458333, 466517, 477497, 491417,
  493043, 502687, 516973, 524309, 528559, 531457, 537307, 546137, 552053, 564013, 571789, 573101,
  579133, 591377, 597539, 619373, 635249, 654491, 657743, 674057, 677333, 683933, 687277, 703943,
  704983, 707293, 727613, 734471, 737887, 744791, 769147, 776173, 779693, 786803, 822667, 823547,
  829949, 844601, 863047, 877997, 885487, 896837, 908213, 912727, 923539, 935093, 942847, 954539,
  966293, 982087, 994013, 1018091, 1026197, 1030307, 1038383, 1042451, 1048583, 1062977, 1067137, 1079527,
  1092731, 1100419, 1104613, 1125739, 1129991, 1142773, 1181573, 1190291, 1194659, 1203421, 1216619, 1225061,
  1229897, 1247693, 1261133, 1274671, 1295033, 1324819, 1329437, 1352597, 1371259, 1394777, 1408987, 1419877,
  1423259, 1442411, 1442899, 1471397, 1481099, 1495751, 1510469, 1515377, 1530173, 1560007, 1585093, 1594331,
  1630763, 1635863, 1646101, 1661549, 1666711, 1682237, 1692629, 1697827, 1708283, 1739767, 1745057, 1760947,
  1771607, 1852327, 1868693, 1874177, 1885151, 1907189, 1953151, 1957243, 1985287, 2024933, 2036339, 2042059,
  2048413, 2053507, 2070737, 2093813, 2097169, 2105407, 2111231, 2128697, 2163851, 2193371, 2199299, 2211179,
  2217143, 2229083, 2247019, 2248117, 2283137]

set_option maxRecDepth 100000 in
theorem W_prime : ∀ q ∈ W, q.Prime := by
  simp only [W, List.forall_mem_cons, List.forall_mem_nil, and_true]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem P_fst : ∀ e ∈ P, e.1 < e.2 ∧
    ((P.map Prod.fst).filter (fun y => decide (e.1 < y) && decide (y ≤ e.2))).length ≤ 1 := by
  decide +kernel

theorem P_snd : ∀ e ∈ P, e.2 ∈ W := by decide +kernel

theorem PL_complete : ∀ p, p < 1517 → p ∉ PL → p < 2 ∨ ∃ d, d < 39 ∧ 2 ≤ d ∧ d < p ∧ p % d = 0 := by
  decide +kernel

theorem PL_pow : ∀ p ∈ PL, ∀ k, k < 22 → 2 ≤ k → p ^ k ≤ 2300000 → p ^ k ∈ P.map Prod.fst := by
  decide +kernel

theorem mem_PL {p : ℕ} (hp : p.Prime) (h : p < 1517) : p ∈ PL := by
  by_contra hn
  rcases PL_complete p h hn with h2 | ⟨d, -, hd2, hdp, hmod⟩
  · exact absurd hp.two_le (by omega)
  · have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h1 <;> omega

/-- A prime power that is not prime and at most `2300000` is listed in `P`. -/
theorem mem_P {x : ℕ} (hx : IsPrimePow x) (hnp : ¬ x.Prime) (hX : x ≤ 2300000) :
    x ∈ P.map Prod.fst := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff x).mp hx
  have hk2 : 2 ≤ k := by
    by_contra h
    have : k = 1 := by omega
    subst this; exact hnp (by simpa using hp)
  have hp2 := hp.two_le
  have hsq : p ^ 2 ≤ 2300000 := le_trans (Nat.pow_le_pow_right (by omega) hk2) hX
  have hp1517 : p < 1517 := by
    by_contra h
    have : 1517 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hk22 : k < 22 := by
    by_contra h
    have h1 : 2 ^ 22 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
    omega
  exact PL_pow p (mem_PL hp hp1517) k hk22 hk2 hX

theorem two_le_length {l : List ℕ} {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    2 ≤ l.length := by
  rcases l with _ | ⟨c, _ | ⟨d, t⟩⟩
  · simp at ha
  · simp at ha hb; omega
  · simp

/-- Among three proper prime powers up to `2300000`, a prime lies strictly between the
smallest and the largest. -/
theorem key {x y z : ℕ} (hxy : x < y) (hyz : y < z) (hz : z ≤ 2300000)
    (hx : IsPrimePow x) (hx' : ¬ x.Prime) (hy : IsPrimePow y) (hy' : ¬ y.Prime)
    (hzp : IsPrimePow z) (hz' : ¬ z.Prime) : ∃ r, r.Prime ∧ x < r ∧ r < z := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (mem_P hx hx' (by omega))
  obtain ⟨hlt, hlen⟩ := P_fst e he
  refine ⟨e.2, W_prime _ (P_snd e he), hlt, ?_⟩
  by_contra hle
  push Not at hle
  have hyP := mem_P hy hy' (by omega)
  have hzP := mem_P hzp hz' hz
  have := two_le_length (l := (P.map Prod.fst).filter
      (fun y => decide (e.1 < y) && decide (y ≤ e.2)))
    (a := y) (b := z) (by simp only [List.mem_filter]; exact ⟨hyP, by simp; omega⟩)
    (by simp only [List.mem_filter]; exact ⟨hzP, by simp; omega⟩) (by omega)
  omega

theorem pi_big : 100001 ≤ Nat.primeCounting 2300000 := by
  have h := Chebyshev.pi_ge 2300000
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h22 : Real.log ((2 : ℝ) ^ 22) = 22 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hlog1 : Real.log ((2300000 : ℕ) : ℝ) ≤ 22 * Real.log 2 := by
    rw [← h22]; exact Real.log_le_log (by norm_num) (by norm_num)
  have hlog2 : Real.log ((2300000 : ℕ) + 1 : ℝ) ≤ 22 * Real.log 2 := by
    rw [← h22]; exact Real.log_le_log (by norm_num) (by norm_num)
  have hpos : 0 < Real.log ((2300000 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  have h2 : (100001 : ℝ) ≤ Nat.primeCounting 2300000 := by
    refine le_trans ?_ h
    rw [le_div_iff₀ hpos]
    push_cast at hlog1 hlog2 ⊢
    nlinarith
  exact_mod_cast h2

theorem nth_le (n : ℕ) (hn : n ≤ 100000) : Nat.nth Nat.Prime n ≤ 2300000 := by
  have : n < Nat.count Nat.Prime (2300000 + 1) := by
    have := pi_big
    rw [Nat.primeCounting, Nat.primeCounting'] at this
    omega
  have := Nat.nth_lt_of_lt_count this
  omega

theorem no_prime_between (n : ℕ) {r : ℕ} (h1 : Nat.nth Nat.Prime n < r)
    (h2 : r < Nat.nth Nat.Prime (n + 1)) : ¬ r.Prime := by
  intro hr
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  rw [← Nat.nth_count hr] at h1 h2
  have a1 := hmono.lt_iff_lt.mp h1
  have a2 := hmono.lt_iff_lt.mp h2
  omega

end OeisA80101H1Proof

open OeisA80101H1Proof in
theorem OMA.solution : OMA.R_OeisA80101_conjecture_R1.H1 := by
  intro n hn
  unfold OeisA80101.a
  split_ifs with h0
  · omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  by_contra hc
  push Not at hc
  obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hc
  simp only [Finset.mem_filter, Finset.mem_Ioo] at ha hb hc'
  have hq := nth_le (m + 1) hn
  have np : ∀ x, Nat.nth Nat.Prime m < x → x < Nat.nth Nat.Prime (m + 1) → ¬ x.Prime :=
    fun x h1 h2 => no_prime_between m h1 h2
  have tri : ∀ x y z, x < y → y < z →
      (Nat.nth Nat.Prime m < x ∧ x < Nat.nth Nat.Prime (m + 1)) ∧ IsPrimePow x →
      (Nat.nth Nat.Prime m < y ∧ y < Nat.nth Nat.Prime (m + 1)) ∧ IsPrimePow y →
      (Nat.nth Nat.Prime m < z ∧ z < Nat.nth Nat.Prime (m + 1)) ∧ IsPrimePow z → False := by
    intro x y z hxy hyz ⟨⟨x1, x2⟩, xp⟩ ⟨⟨y1, y2⟩, yp⟩ ⟨⟨z1, z2⟩, zp⟩
    obtain ⟨r, hr, hxr, hrz⟩ := key hxy hyz (by omega) xp (np x x1 x2) yp (np y y1 y2) zp
      (np z z1 z2)
    exact np r (by omega) (by omega) hr
  rcases lt_trichotomy a b with h1 | h1 | h1 <;> rcases lt_trichotomy b c with h2 | h2 | h2 <;>
    rcases lt_trichotomy a c with h3 | h3 | h3 <;>
    first
    | omega
    | exact tri a b c h1 h2 ha hb hc'
    | exact tri a c b h3 (by omega) ha hc' hb
    | exact tri b a c h1 h3 hb ha hc'
    | exact tri b c a h2 (by omega) hb hc' ha
    | exact tri c a b (by omega) h1 hc' ha hb
    | exact tri c b a (by omega) h1 hc' hb ha
    | exact tri c a b h3 h1 hc' ha hb
    | exact tri c b a h2 h1 hc' hb ha
    | exact tri a c b h3 h2 ha hc' hb
    | exact tri b a c h1 h3 hb ha hc'
    | exact tri b c a h2 h3 hb hc' ha
